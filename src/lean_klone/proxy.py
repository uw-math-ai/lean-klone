"""Client-side rollover HTTP/1.1 reverse proxy for preemption-resilient compile servers.

Watches a shared atomic active-server pointer file (`--pointer-file`) updated by sequential
Slurm compile-server jobs and transparently forwards local HTTP/1.1 requests over either a
direct local Unix socket or a managed SSH Unix-socket tunnel. During switchover or backend
unavailability, responds immediately with a structured retryable `503 backend_rollover` JSON
error matching `lean_klone`'s API error contract.
"""

from __future__ import annotations

import contextlib
from dataclasses import dataclass
import errno
import http.client
import http.server
import io
import json
import os
from pathlib import Path
import select
import shutil
import signal
import socket
import socketserver
import subprocess
import tempfile
import threading
import time
from typing import Any, Callable, Mapping

from .validation import ValidationError

_HOP_BY_HOP_HEADERS = frozenset(
    {
        "connection",
        "keep-alive",
        "proxy-authenticate",
        "proxy-authorization",
        "te",
        "trailers",
        "transfer-encoding",
        "upgrade",
    }
)


@dataclass(frozen=True)
class PointerTarget:
    """Parsed active-server pointer target."""

    schema: int
    state: str
    job_id: str
    host: str
    socket_path: str
    started_utc: str = ""
    walltime_s: int | None = None
    instance_id: str = ""

    @property
    def key(self) -> tuple[str, str, str, str]:
        return (self.host, self.socket_path, self.job_id, self.instance_id)

    @property
    def is_ready(self) -> bool:
        return self.state == "ready" and bool(self.socket_path)

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": self.schema,
            "state": self.state,
            "job_id": self.job_id,
            "instance_id": self.instance_id,
            "host": self.host,
            "socket_path": self.socket_path,
            "started_utc": self.started_utc,
            "walltime_s": self.walltime_s,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> PointerTarget:
        if not isinstance(data, Mapping):
            raise ValueError("pointer payload must be a JSON object")
        schema_raw = data.get("schema", 1)
        state = data.get("state")
        job_id = data.get("job_id")
        host = data.get("host", "")
        socket_path = data.get("socket_path")
        if not isinstance(schema_raw, int) or isinstance(schema_raw, bool):
            raise ValueError("pointer field 'schema' must be an integer")
        if not isinstance(state, str) or not state:
            raise ValueError("pointer field 'state' must be a non-empty string")
        if not isinstance(job_id, str) or not job_id:
            raise ValueError("pointer field 'job_id' must be a non-empty string")
        if not isinstance(host, str):
            raise ValueError("pointer field 'host' must be a string")
        if not isinstance(socket_path, str) or not socket_path:
            raise ValueError("pointer field 'socket_path' must be a non-empty string")
        started_utc = data.get("started_utc")
        walltime_s = data.get("walltime_s")
        instance_id = data.get("instance_id")
        return cls(
            schema=schema_raw,
            state=state,
            job_id=job_id,
            host=host,
            socket_path=socket_path,
            started_utc=started_utc if isinstance(started_utc, str) else "",
            walltime_s=walltime_s if isinstance(walltime_s, int) and not isinstance(walltime_s, bool) else None,
            instance_id=instance_id if isinstance(instance_id, str) else "",
        )


def read_pointer_file(path: Path | str) -> tuple[PointerTarget | None, str | None]:
    """Read and parse `pointer_file`. Returns `(target, error_reason)`."""
    p = Path(path)
    try:
        raw = p.read_text(encoding="utf-8")
    except FileNotFoundError:
        return None, f"pointer file not found: {p}"
    except OSError as exc:
        return None, f"unable to read pointer file {p}: {exc}"
    try:
        data = json.loads(raw)
        return PointerTarget.from_dict(data), None
    except (json.JSONDecodeError, ValueError) as exc:
        return None, f"invalid pointer file {p}: {exc}"


def _is_local_host(host: str) -> bool:
    if not host:
        return True
    hostname = socket.gethostname()
    short = hostname.split(".", 1)[0]
    local_names = {"localhost", "127.0.0.1", "::1", hostname, short, socket.getfqdn()}
    return host in local_names or host.split(".", 1)[0] == short


def build_ssh_tunnel_command(
    local_socket: Path,
    target: PointerTarget,
    *,
    ssh_target: str | None = None,
    ssh_binary: str = "ssh",
) -> list[str]:
    """Build the `ssh -N -L <local_sock>:<remote_sock>` command for a pointer target."""
    dest = (ssh_target or "").strip()
    if not dest or dest == "auto":
        dest = target.host.strip()
    elif "{host}" in dest:
        dest = dest.replace("{host}", target.host.strip())
    if not dest:
        raise ValidationError("SSH tunnel requires a non-empty ssh_target or pointer host")
    return [
        ssh_binary,
        "-N",
        "-o",
        "BatchMode=yes",
        "-o",
        "StrictHostKeyChecking=accept-new",
        "-o",
        "ExitOnForwardFailure=yes",
        "-o",
        "ServerAliveInterval=15",
        "-o",
        "ServerAliveCountMax=3",
        "-L",
        f"{local_socket}:{target.socket_path}",
        dest,
    ]


def _terminate_process_group(proc: Any, *, grace_s: float = 2.0) -> None:
    """Cleanly terminate a tunnel subprocess and its process group if it owns a session."""
    if proc is None:
        return
    pid = getattr(proc, "pid", None)
    if proc.poll() is None:
        sent_pg = False
        if isinstance(pid, int) and pid > 0 and hasattr(os, "killpg") and hasattr(os, "getpgid"):
            with contextlib.suppress(ProcessLookupError, PermissionError, OSError):
                pgid = os.getpgid(pid)
                if pgid == pid and pgid != os.getpgrp():
                    os.killpg(pgid, signal.SIGTERM)
                    sent_pg = True
        if not sent_pg:
            with contextlib.suppress(OSError):
                proc.terminate()
        try:
            proc.wait(timeout=grace_s)
        except Exception:
            if isinstance(pid, int) and pid > 0 and hasattr(os, "killpg") and hasattr(os, "getpgid"):
                with contextlib.suppress(ProcessLookupError, PermissionError, OSError):
                    pgid = os.getpgid(pid)
                    if pgid == pid and pgid != os.getpgrp():
                        os.killpg(pgid, signal.SIGKILL)
            with contextlib.suppress(OSError):
                proc.kill()
            with contextlib.suppress(Exception):
                proc.wait(timeout=1.0)


class _ClientDisconnectedError(Exception):
    """Raised internally when the upstream proxy client drops mid-request."""


def _client_socket_disconnected(sock: socket.socket | None) -> bool:
    """Return True iff the client socket has disconnected (non-blocking `select` + `MSG_PEEK`)."""
    if sock is None:
        return False
    try:
        if sock.fileno() < 0:
            return True
        ready, _, _ = select.select([sock], [], [], 0.0)
        if not ready:
            return False
        flags = socket.MSG_PEEK | getattr(socket, "MSG_DONTWAIT", 0)
        peeked = sock.recv(1, flags)
        return peeked == b""
    except (BlockingIOError, InterruptedError):
        return False
    except OSError as exc:
        if exc.errno in (errno.EAGAIN, errno.EWOULDBLOCK, errno.EINTR):
            return False
        return True


class _ClientWatchingSocketIO(io.RawIOBase):
    """Raw stream wrapper that aborts immediately if the proxy client disconnects."""

    def __init__(
        self,
        backend_raw: Any,
        client_sock: socket.socket | None,
        deadline: float,
    ) -> None:
        self._backend_raw = backend_raw
        self._client = client_sock
        self._deadline = deadline
        self._watch_client_in_select = client_sock is not None

    def readable(self) -> bool:
        return True

    def close(self) -> None:
        try:
            self._backend_raw.close()
        finally:
            super().close()

    def readinto(self, b: bytearray | memoryview) -> int:
        while True:
            if _client_socket_disconnected(self._client):
                raise _ClientDisconnectedError("proxy client disconnected")
            remaining = self._deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError("timed out waiting for backend response")
            backend_fd = self._backend_raw.fileno()
            if backend_fd < 0:
                return 0
            watch_list: list[Any] = [backend_fd]
            if self._watch_client_in_select and self._client is not None:
                watch_list.append(self._client)
            poll_s = min(remaining, 0.25)
            try:
                ready, _, _ = select.select(watch_list, [], [], poll_s)
            except InterruptedError:
                continue
            except (OSError, ValueError) as exc:
                if _client_socket_disconnected(self._client):
                    raise _ClientDisconnectedError("proxy client disconnected") from exc
                raise
            if self._client is not None and self._client in ready:
                if _client_socket_disconnected(self._client):
                    raise _ClientDisconnectedError("proxy client disconnected")
                self._watch_client_in_select = False
            if backend_fd in ready:
                n = self._backend_raw.readinto(b)
                return 0 if n is None else int(n)


class _ClientWatchingHTTPResponse(http.client.HTTPResponse):
    """`HTTPResponse` subclass whose reads monitor both backend and client sockets."""

    def __init__(
        self,
        sock: socket.socket,
        *,
        client_sock: socket.socket | None = None,
        deadline: float,
        debuglevel: int = 0,
        method: str | None = None,
        url: str | None = None,
    ) -> None:
        super().__init__(sock, debuglevel=debuglevel, method=method, url=url)
        # Detach the SocketIO raw stream so `sock._io_refs` remains 1 across `HTTPConnection.close()`.
        raw_io = self.fp.detach()
        self.fp = io.BufferedReader(_ClientWatchingSocketIO(raw_io, client_sock, deadline))


class _UnixBackendConnection(http.client.HTTPConnection):
    """`http.client.HTTPConnection` over a local `AF_UNIX` socket."""

    def __init__(
        self,
        socket_path: Path | str,
        timeout: float = 300.0,
        *,
        client_sock: socket.socket | None = None,
    ) -> None:
        super().__init__("localhost", timeout=timeout)
        self._socket_path = str(socket_path)
        self._client_sock = client_sock
        self._response_deadline = 0.0

    def response_class(  # type: ignore[override]
        self,
        sock: socket.socket,
        debuglevel: int = 0,
        method: str | None = None,
        url: str | None = None,
    ) -> http.client.HTTPResponse:
        deadline = self._response_deadline or (time.monotonic() + (self.timeout or 300.0))
        return _ClientWatchingHTTPResponse(
            sock,
            client_sock=self._client_sock,
            deadline=deadline,
            debuglevel=debuglevel,
            method=method,
            url=url,
        )

    def connect(self) -> None:
        sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        try:
            sock.settimeout(self.timeout)
            sock.connect(self._socket_path)
        except BaseException:
            sock.close()
            raise
        self.sock = sock


def _rollover_error_payload(message: str, details: Mapping[str, Any] | None = None) -> dict[str, Any]:
    return {
        "ok": False,
        "error": {
            "code": "backend_rollover",
            "blame": "host_fault",
            "retryable": True,
            "message": message,
            "details": dict(details or {}),
        },
    }


def _connection_header_tokens(headers: Mapping[str, str]) -> set[str]:
    raw = headers.get("Connection") or headers.get("connection") or ""
    return {tok.strip().lower() for tok in raw.split(",") if tok.strip()}


class _ProxyRequestHandler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    timeout = 300.0

    def address_string(self) -> str:
        addr = self.client_address
        if isinstance(addr, tuple) and addr:
            return str(addr[0])
        return "unix"

    def log_message(self, format: str, *args: Any) -> None:
        _ = (format, args)

    def _send_json(self, status: int, payload: Mapping[str, Any]) -> None:
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Connection", "close")
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def _read_request_body(self) -> bytes | None:
        transfer_enc = (self.headers.get("Transfer-Encoding") or "").lower()
        if "chunked" in transfer_enc:
            chunks: list[bytes] = []
            while True:
                line = self.rfile.readline()
                if not line:
                    break
                size_token = line.split(b";", 1)[0].strip()
                if not size_token:
                    break
                chunk_len = int(size_token, 16)
                if chunk_len == 0:
                    while True:
                        trailer = self.rfile.readline()
                        if not trailer or trailer in (b"\r\n", b"\n"):
                            break
                    break
                chunks.append(self.rfile.read(chunk_len))
                self.rfile.read(2)
            return b"".join(chunks)
        raw_len = self.headers.get("Content-Length")
        if raw_len is None:
            return None
        length = int(raw_len)
        if length < 0:
            raise ValueError("negative Content-Length")
        return self.rfile.read(length) if length > 0 else b""

    def _forward(self, method: str) -> None:
        proxy: RolloverProxyServer = self.server.proxy  # type: ignore[attr-defined]
        if method == "GET" and self.path.split("?", 1)[0] == "/_proxy/status":
            self._send_json(200, proxy.status())
            return

        try:
            body = self._read_request_body()
        except ValueError as exc:
            self._send_json(
                400,
                {
                    "ok": False,
                    "error": {
                        "code": "invalid_request",
                        "blame": "client_contract",
                        "retryable": False,
                        "message": str(exc),
                        "details": {},
                    },
                },
            )
            return

        backend_sock, target, reason = proxy.resolve_backend_for_request()
        if backend_sock is None:
            details: dict[str, Any] = {}
            if target is not None:
                details["job_id"] = target.job_id
                details["state"] = target.state
            self._send_json(503, _rollover_error_payload(reason or "backend rollover in progress", details))
            return

        drop_headers = _HOP_BY_HOP_HEADERS | _connection_header_tokens(self.headers) | {"host", "content-length"}
        fwd_headers: dict[str, str] = {"Host": "localhost", "Connection": "close"}
        for key, val in self.headers.items():
            if key.lower() not in drop_headers:
                fwd_headers[key] = val
        if body is not None:
            fwd_headers["Content-Length"] = str(len(body))

        if _client_socket_disconnected(self.connection):
            self.close_connection = True
            return

        conn = _UnixBackendConnection(
            backend_sock,
            timeout=proxy.backend_timeout_s,
            client_sock=self.connection,
        )
        resp: http.client.HTTPResponse | None = None
        try:
            conn.request(method, self.path, body=body, headers=fwd_headers)
            conn._response_deadline = time.monotonic() + proxy.backend_timeout_s
            resp = conn.getresponse()
            resp_body = resp.read()
            resp_status = resp.status
            resp_reason = resp.reason
            resp_headers = resp.getheaders()
        except _ClientDisconnectedError:
            # Propagate client disconnect by closing the backend socket in `finally`
            # without marking the healthy backend unavailable for other callers.
            self.close_connection = True
            return
        except (OSError, http.client.HTTPException) as exc:
            proxy.notify_backend_failure(backend_sock)
            details = {"backend_error": f"{type(exc).__name__}: {exc}"}
            if target is not None:
                details["job_id"] = target.job_id
            with contextlib.suppress(BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                self._send_json(
                    503,
                    _rollover_error_payload(f"backend connection failed during rollover: {exc}", details),
                )
            return
        finally:
            if resp is not None:
                with contextlib.suppress(Exception):
                    resp.close()
            with contextlib.suppress(Exception):
                conn.close()

        resp_drop = _HOP_BY_HOP_HEADERS | {"content-length"}
        for k, v in resp_headers:
            if k.lower() == "connection":
                resp_drop |= {tok.strip().lower() for tok in v.split(",") if tok.strip()}
        try:
            self.send_response(resp_status, resp_reason)
            for k, v in resp_headers:
                if k.lower() not in resp_drop:
                    self.send_header(k, v)
            self.send_header("Content-Length", str(len(resp_body)))
            self.send_header("Connection", "close")
            self.end_headers()
            if method != "HEAD" and resp_body:
                self.wfile.write(resp_body)
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            self.close_connection = True

    def do_GET(self) -> None:
        self._forward("GET")

    def do_POST(self) -> None:
        self._forward("POST")

    def do_DELETE(self) -> None:
        self._forward("DELETE")

    def do_PUT(self) -> None:
        self._forward("PUT")

    def do_PATCH(self) -> None:
        self._forward("PATCH")

    def do_HEAD(self) -> None:
        self._forward("HEAD")

    def do_OPTIONS(self) -> None:
        self._forward("OPTIONS")


class _ThreadingUnixProxyServer(socketserver.ThreadingMixIn, socketserver.UnixStreamServer):
    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = 128

    def __init__(self, socket_path: Path, proxy: RolloverProxyServer) -> None:
        self.proxy = proxy
        socket_path.parent.mkdir(parents=True, exist_ok=True)
        os.chmod(socket_path.parent, 0o700)
        socket_path.unlink(missing_ok=True)
        super().__init__(str(socket_path), _ProxyRequestHandler)
        os.chmod(socket_path, 0o600)


class _ThreadingTcpProxyServer(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = 128

    def __init__(self, host: str, port: int, proxy: RolloverProxyServer) -> None:
        self.proxy = proxy
        super().__init__((host, port), _ProxyRequestHandler)


class RolloverProxyServer:
    """Local HTTP/1.1 reverse proxy that follows an atomic active-server pointer file."""

    def __init__(
        self,
        pointer_file: Path | str,
        *,
        listen_socket: Path | str | None = None,
        listen_host: str = "127.0.0.1",
        listen_port: int | None = None,
        ssh_target: str | None = None,
        poll_interval_s: float = 1.0,
        backend_timeout_s: float = 300.0,
        tunnel_connect_timeout_s: float = 5.0,
        ssh_binary: str = "ssh",
        tunnel_launcher: Callable[[list[str]], Any] | None = None,
    ) -> None:
        if (listen_socket is None) == (listen_port is None):
            raise ValidationError("RolloverProxyServer requires exactly one of listen_socket or listen_port")
        if listen_port is not None and not (0 <= listen_port <= 65535):
            raise ValidationError(f"listen_port must be between 0 and 65535, got {listen_port}")
        if poll_interval_s <= 0:
            raise ValidationError(f"poll_interval_s must be positive, got {poll_interval_s}")
        if backend_timeout_s <= 0:
            raise ValidationError(f"backend_timeout_s must be positive, got {backend_timeout_s}")
        if tunnel_connect_timeout_s <= 0:
            raise ValidationError(f"tunnel_connect_timeout_s must be positive, got {tunnel_connect_timeout_s}")

        self.pointer_file = Path(pointer_file)
        self.listen_socket = Path(listen_socket) if listen_socket is not None else None
        self.listen_host = listen_host
        self.ssh_target = ssh_target
        self.poll_interval_s = float(poll_interval_s)
        self.backend_timeout_s = float(backend_timeout_s)
        self.tunnel_connect_timeout_s = float(tunnel_connect_timeout_s)
        self.ssh_binary = ssh_binary
        self._tunnel_launcher = tunnel_launcher

        self._state_lock = threading.Lock()
        self._reconcile_lock = threading.Lock()
        self._stop_event = threading.Event()
        self._wake_event = threading.Event()
        self._closed = False
        self._serving = False

        self._last_stat: tuple[int, int, int] | None = None
        self._active_target: PointerTarget | None = None
        self._active_socket: Path | None = None
        self._transport_mode: str = "none"
        self._unavailable_reason: str = "initializing rollover proxy"

        self._tunnel_dir: Path | None = None
        self._tunnel_seq = 0
        self._tunnel_proc: Any = None
        self._tunnel_sock: Path | None = None
        self._tunnel_stderr: Any = None
        self._tunnel_target_key: tuple[str, str, str, str] | None = None

        self._httpd: _ThreadingUnixProxyServer | _ThreadingTcpProxyServer | None
        if self.listen_socket is not None:
            self._httpd = _ThreadingUnixProxyServer(self.listen_socket, self)
            self.listen_port: int | None = None
        else:
            assert listen_port is not None
            self._httpd = _ThreadingTcpProxyServer(self.listen_host, listen_port, self)
            self.listen_port = int(self._httpd.server_address[1])

        self.refresh()
        self._watcher_thread = threading.Thread(
            target=self._watch_loop, name="lean-klone-rollover-watcher", daemon=True
        )
        self._watcher_thread.start()

    @property
    def url(self) -> str | None:
        if self.listen_port is None:
            return None
        return f"http://{self.listen_host}:{self.listen_port}"

    def _pointer_stat(self) -> tuple[int, int, int] | None:
        try:
            st = self.pointer_file.stat()
            return (st.st_mtime_ns, st.st_ino, st.st_size)
        except OSError:
            return None

    def _should_use_direct_socket(self, target: PointerTarget) -> bool:
        if self.ssh_target is None:
            return True
        return _is_local_host(target.host) and Path(target.socket_path).exists()

    def _ensure_tunnel_dir(self) -> Path:
        if self._tunnel_dir is None or not self._tunnel_dir.is_dir():
            self._tunnel_dir = Path(tempfile.mkdtemp(prefix="lk-px-"))
            os.chmod(self._tunnel_dir, 0o700)
        return self._tunnel_dir

    def _teardown_tunnel_locked(self) -> None:
        """Tear down active SSH tunnel process group. Must be called under `_reconcile_lock`."""
        with self._state_lock:
            proc = self._tunnel_proc
            sock = self._tunnel_sock
            stderr_fh = self._tunnel_stderr
            self._tunnel_proc = None
            self._tunnel_sock = None
            self._tunnel_stderr = None
            self._tunnel_target_key = None
            if self._transport_mode == "ssh_tunnel":
                self._active_socket = None
                self._transport_mode = "none"
        if proc is not None:
            _terminate_process_group(proc)
        if stderr_fh is not None:
            with contextlib.suppress(Exception):
                stderr_fh.close()
        if sock is not None:
            sock.unlink(missing_ok=True)

    @staticmethod
    def _read_tunnel_stderr_snippet(stderr_fh: Any, proc: Any, *, limit: int = 2048) -> str:
        try:
            if stderr_fh is not None:
                stderr_fh.flush()
                stderr_fh.seek(0, os.SEEK_END)
                size = stderr_fh.tell()
                stderr_fh.seek(max(0, size - limit))
                return stderr_fh.read(limit).decode("utf-8", errors="replace").strip()
            proc_stderr = getattr(proc, "stderr", None)
            if proc_stderr is not None and proc.poll() is not None:
                return proc_stderr.read(limit).decode("utf-8", errors="replace").strip()
        except Exception:
            pass
        return ""

    def _start_tunnel_locked(self, target: PointerTarget) -> tuple[Path | None, str | None]:
        """Start a managed SSH tunnel for `target`. Must be called under `_reconcile_lock`."""
        self._teardown_tunnel_locked()
        tunnel_dir = self._ensure_tunnel_dir()
        self._tunnel_seq += 1
        local_sock = tunnel_dir / f"t-{self._tunnel_seq}.sock"
        local_sock.unlink(missing_ok=True)
        try:
            cmd = build_ssh_tunnel_command(
                local_sock,
                target,
                ssh_target=self.ssh_target,
                ssh_binary=self.ssh_binary,
            )
        except ValidationError as exc:
            return None, str(exc)

        stderr_fh: Any = None
        try:
            if self._tunnel_launcher is not None:
                proc = self._tunnel_launcher(cmd)
            else:
                stderr_fh = tempfile.TemporaryFile(mode="w+b")
                proc = subprocess.Popen(
                    cmd,
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.DEVNULL,
                    stderr=stderr_fh,
                    start_new_session=True,
                )
        except OSError as exc:
            if stderr_fh is not None:
                with contextlib.suppress(Exception):
                    stderr_fh.close()
            return None, f"failed to launch SSH tunnel: {exc}"

        deadline = time.monotonic() + self.tunnel_connect_timeout_s
        while not self._stop_event.is_set() and time.monotonic() < deadline:
            if proc.poll() is not None:
                rc = proc.returncode
                snippet = self._read_tunnel_stderr_snippet(stderr_fh, proc)
                if stderr_fh is not None:
                    with contextlib.suppress(Exception):
                        stderr_fh.close()
                local_sock.unlink(missing_ok=True)
                detail = f": {snippet}" if snippet else ""
                return None, f"SSH tunnel exited early (code={rc}) for job {target.job_id}{detail}"
            if local_sock.exists():
                with self._state_lock:
                    self._tunnel_proc = proc
                    self._tunnel_sock = local_sock
                    self._tunnel_stderr = stderr_fh
                    self._tunnel_target_key = target.key
                return local_sock, None
            self._stop_event.wait(0.02)

        _terminate_process_group(proc)
        snippet = self._read_tunnel_stderr_snippet(stderr_fh, proc)
        if stderr_fh is not None:
            with contextlib.suppress(Exception):
                stderr_fh.close()
        local_sock.unlink(missing_ok=True)
        if self._stop_event.is_set():
            return None, "rollover proxy is shutting down"
        detail = f": {snippet}" if snippet else ""
        return None, f"timed out waiting for SSH tunnel to {target.host}:{target.socket_path}{detail}"

    def _reconcile_once(self, *, allow_tunnel_spawn: bool = True) -> PointerTarget | None:
        with self._reconcile_lock:
            return self._reconcile_once_locked(allow_tunnel_spawn=allow_tunnel_spawn)

    def _reconcile_once_locked(self, *, allow_tunnel_spawn: bool = True) -> PointerTarget | None:
        if self._stop_event.is_set():
            return None
        cur_stat = self._pointer_stat()
        target, read_err = read_pointer_file(self.pointer_file)
        with self._state_lock:
            self._last_stat = cur_stat
            has_tunnel = self._tunnel_proc is not None

        if target is None:
            if allow_tunnel_spawn or not has_tunnel:
                self._teardown_tunnel_locked()
            else:
                self._wake_event.set()
            with self._state_lock:
                self._active_target = None
                self._active_socket = None
                self._transport_mode = "none"
                self._unavailable_reason = read_err or "active-server pointer unavailable"
            return None

        if not target.is_ready:
            if allow_tunnel_spawn or not has_tunnel:
                self._teardown_tunnel_locked()
            else:
                self._wake_event.set()
            with self._state_lock:
                self._active_target = target
                self._active_socket = None
                self._transport_mode = "none"
                self._unavailable_reason = (
                    f"backend job {target.job_id} is in state {target.state!r}; waiting for rollover"
                )
            return target

        if self._should_use_direct_socket(target):
            if allow_tunnel_spawn or not has_tunnel:
                self._teardown_tunnel_locked()
            else:
                self._wake_event.set()
            sock_path = Path(target.socket_path)
            if not sock_path.exists():
                with self._state_lock:
                    self._active_target = target
                    self._active_socket = None
                    self._transport_mode = "none"
                    self._unavailable_reason = f"backend socket does not exist yet: {sock_path}"
                return target
            with self._state_lock:
                self._active_target = target
                self._active_socket = sock_path
                self._transport_mode = "direct"
                self._unavailable_reason = ""
            return target

        # Managed SSH tunnel mode.
        with self._state_lock:
            cur_proc = self._tunnel_proc
            cur_sock = self._tunnel_sock
            cur_key = self._tunnel_target_key

        if (
            cur_key == target.key
            and cur_proc is not None
            and cur_proc.poll() is None
            and cur_sock is not None
            and cur_sock.exists()
        ):
            with self._state_lock:
                self._active_target = target
                self._active_socket = cur_sock
                self._transport_mode = "ssh_tunnel"
                self._unavailable_reason = ""
            return target

        # Target changed or previous tunnel died: mark unavailable immediately.
        with self._state_lock:
            self._active_target = target
            self._active_socket = None
            self._transport_mode = "none"
            self._unavailable_reason = f"reconnecting SSH tunnel to job {target.job_id} ({target.host})"

        if not allow_tunnel_spawn:
            self._wake_event.set()
            return target

        sock, err = self._start_tunnel_locked(target)
        if sock is None:
            with self._state_lock:
                self._active_target = target
                self._active_socket = None
                self._transport_mode = "none"
                self._unavailable_reason = err or "SSH tunnel unavailable"
            return target

        with self._state_lock:
            self._active_target = target
            self._active_socket = sock
            self._transport_mode = "ssh_tunnel"
            self._unavailable_reason = ""
        return target

    def refresh(self) -> PointerTarget | None:
        """Immediately re-read `pointer_file` and reconcile the active backend."""
        return self._reconcile_once(allow_tunnel_spawn=True)

    def resolve_backend_for_request(self) -> tuple[Path | None, PointerTarget | None, str]:
        """Return `(backend_unix_socket, target, unavailable_reason)` without blocking on SSH."""
        cur_stat = self._pointer_stat()
        with self._state_lock:
            stat_changed = cur_stat != self._last_stat
            cur_sock = self._active_socket
            cur_proc = self._tunnel_proc
            cur_mode = self._transport_mode

        need_quick_refresh = (
            stat_changed
            or (cur_mode == "ssh_tunnel" and (cur_proc is None or cur_proc.poll() is not None))
            or (cur_sock is not None and not cur_sock.exists())
        )

        if need_quick_refresh:
            if self._reconcile_lock.acquire(blocking=False):
                try:
                    self._reconcile_once_locked(allow_tunnel_spawn=False)
                finally:
                    self._reconcile_lock.release()
            else:
                self._wake_event.set()

        with self._state_lock:
            return self._active_socket, self._active_target, self._unavailable_reason

    def notify_backend_failure(self, failed_socket: Path) -> None:
        """Mark a failed backend socket unavailable and wake the watcher for immediate reconcile."""
        with self._state_lock:
            if self._active_socket == failed_socket:
                self._active_socket = None
                self._unavailable_reason = "backend socket unreachable; awaiting rollover"
        self._wake_event.set()

    def status(self) -> dict[str, Any]:
        with self._state_lock:
            target = self._active_target
            active_sock = self._active_socket
            mode = self._transport_mode
            reason = self._unavailable_reason
        return {
            "ok": True,
            "pointer_file": str(self.pointer_file),
            "backend_ready": active_sock is not None,
            "transport": mode,
            "backend_socket": str(active_sock) if active_sock is not None else None,
            "unavailable_reason": reason or None,
            "target": target.to_dict() if target is not None else None,
        }

    def _watch_loop(self) -> None:
        while not self._stop_event.is_set():
            self._wake_event.wait(timeout=self.poll_interval_s)
            self._wake_event.clear()
            if self._stop_event.is_set():
                break
            with contextlib.suppress(Exception):
                self._reconcile_once(allow_tunnel_spawn=True)

    def _request_shutdown(self) -> None:
        self._stop_event.set()
        self._wake_event.set()
        httpd = self._httpd
        if httpd is not None and self._serving:
            threading.Thread(target=httpd.shutdown, daemon=True).start()

    def serve_forever(self) -> None:
        assert self._httpd is not None
        prev_term = None
        prev_int = None
        if threading.current_thread() is threading.main_thread():
            prev_term = signal.signal(signal.SIGTERM, lambda *_: self._request_shutdown())
            prev_int = signal.signal(signal.SIGINT, lambda *_: self._request_shutdown())
        self._serving = True
        try:
            self._httpd.serve_forever(poll_interval=0.2)
        finally:
            self._serving = False
            if prev_term is not None:
                signal.signal(signal.SIGTERM, prev_term)
            if prev_int is not None:
                signal.signal(signal.SIGINT, prev_int)
            self.close()

    def close(self) -> None:
        if self._closed:
            return
        self._closed = True
        self._stop_event.set()
        self._wake_event.set()
        if self._watcher_thread.is_alive() and threading.current_thread() is not self._watcher_thread:
            self._watcher_thread.join(timeout=5.0)
        httpd = self._httpd
        self._httpd = None
        if httpd is not None:
            if self._serving:
                with contextlib.suppress(Exception):
                    httpd.shutdown()
            with contextlib.suppress(Exception):
                httpd.server_close()
        with self._reconcile_lock:
            self._teardown_tunnel_locked()
        if self._tunnel_dir is not None:
            shutil.rmtree(self._tunnel_dir, ignore_errors=True)
            self._tunnel_dir = None
        if self.listen_socket is not None:
            self.listen_socket.unlink(missing_ok=True)
