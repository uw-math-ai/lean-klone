"""Stdlib-only persistent Lean 4 LSP session (`lake serve`) for incremental checks and goals.

Keeps one `lake serve` process warm inside `inbox` on a Klone compute node so
workspaces reuse mapped `.olean`s and Lean 4 incremental elaboration (~0.2-1s
per edit instead of ~10-16s for cold `lake build` + container startup).
"""

from __future__ import annotations

from collections import OrderedDict
import contextlib
import json
import os
import select
import shutil
import signal
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Mapping, NoReturn, Sequence

from .runtime import read_process_tree_pss_bytes, scrub_container_env
from .validation import ValidationError, validate_non_negative_int, validate_positive_int

_SEVERITY_NAMES = {1: "error", 2: "warning", 3: "info", 4: "hint"}
_DEPENDENCY_BUILD_MODES = frozenset({"always", "once", "never"})
WATCHED_FILE_CREATED = 1
WATCHED_FILE_CHANGED = 2
WATCHED_FILE_DELETED = 3
MAX_LSP_STDERR_BYTES = 4 * 1024 * 1024


def _utf16_len(text: str) -> int:
    return len(text.encode("utf-16-le")) // 2


def _incremental_text_change(old_text: str, new_text: str) -> dict[str, Any]:
    """Compute a line-aligned ranged LSP edit so unchanged import headers stay cached."""
    old_lines, new_lines = old_text.splitlines(keepends=True), new_text.splitlines(keepends=True)
    prefix = 0
    for a, b in zip(old_lines, new_lines):
        if a != b:
            break
        prefix += 1
    if prefix == 0:
        return {"text": new_text}
    if old_lines and old_lines[-1].endswith(("\n", "\r")):
        end_line, end_char = len(old_lines), 0
    elif old_lines:
        end_line, end_char = len(old_lines) - 1, _utf16_len(old_lines[-1])
    else:
        end_line, end_char = 0, 0
    return {
        "range": {"start": {"line": prefix, "character": 0}, "end": {"line": end_line, "character": end_char}},
        "text": "".join(new_lines[prefix:]),
    }


class LspCancelledError(Exception):
    """Raised when an in-flight LSP request is cancelled by the caller (e.g. client disconnect).

    Inherits directly from `Exception` (not `RuntimeError`) so pool managers keep the
    warm LSP session alive rather than marking it crashed.
    """


class LspProtocolError(RuntimeError):
    """Raised when the LSP framing stream is corrupted or exceeds safety limits.

    Inherits from `RuntimeError` so pool managers mark the session broken and
    recycle it, while `check()` never retries against the corrupted stream.
    """


@dataclass(frozen=True)
class LspDiagnostic:
    """One diagnostic reported by Lean's LSP server (`textDocument/publishDiagnostics`)."""

    file: str
    line: int
    col: int
    end_line: int
    end_col: int
    severity: str
    message: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "file": self.file,
            "line": self.line,
            "col": self.col,
            "end_line": self.end_line,
            "end_col": self.end_col,
            "severity": self.severity,
            "message": self.message,
        }


@dataclass(frozen=True)
class LspCheckResult:
    """Result of checking one file through a persistent Lean LSP session."""

    file: str
    ok: bool
    diagnostics: tuple[LspDiagnostic, ...]
    elapsed_s: float
    recovered: bool = False
    cache_hit: bool = False

    @property
    def error_count(self) -> int:
        return sum(1 for d in self.diagnostics if d.severity == "error")

    @property
    def warning_count(self) -> int:
        return sum(1 for d in self.diagnostics if d.severity == "warning")

    @property
    def lsp_elapsed_ms(self) -> float:
        """Per-file LSP `check()` duration in milliseconds (excludes lock wait / startup)."""
        return round(self.elapsed_s * 1000.0, 2)

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "file": self.file,
            "ok": self.ok,
            "error_count": self.error_count,
            "warning_count": self.warning_count,
            "elapsed_s": round(self.elapsed_s, 3),
            "lsp_elapsed_ms": self.lsp_elapsed_ms,
            "diagnostics": [d.to_dict() for d in self.diagnostics],
        }
        if self.recovered:
            out["recovered"] = True
        if self.cache_hit:
            out["cache_hit"] = True
        return out


def summarize_check_results(
    results: Sequence[LspCheckResult],
    *,
    elapsed_s: float | None = None,
) -> dict[str, Any]:
    """Build a structured JSON summary across one or more `LspCheckResult`s.

    Schema notes:
    - `results` is the canonical per-file payload (preserving per-file `ok`,
      counts, `lsp_elapsed_ms`, `recovered`, and `diagnostics`).
    - Top-level `diagnostics` is a derived flat convenience projection that
      duplicates every entry from `results[].diagnostics` in file order (each
      entry already carries `"file"`). This avoids unpacking `results[0]` for
      single-file callers, at the cost of ~2x diagnostic payload size on verbose
      outputs; callers must not double-count by reading both fields.
    - Timing fields are kept distinct: `lsp_elapsed_ms` sums per-file LSP
      `check()` durations (excluding workspace lock/busy-wait and LSP startup),
      whereas `elapsed_ms` (emitted only when the caller passes wall-clock
      `elapsed_s`, e.g. from the HTTP handler) measures total end-to-end call
      wall time and matches the `elapsed_ms` field on `/goal`.
    - Deliberately omits Python-side `sorry` heuristics; authoritative `sorry`
      detection belongs in kernel axiom checks (`sorryAx`), not LSP diagnostic
      string matching.
    """
    serialized_results = [r.to_dict() for r in results]
    summary: dict[str, Any] = {
        "ok": all(r.ok for r in results),
        "error_count": sum(r.error_count for r in results),
        "warning_count": sum(r.warning_count for r in results),
        "lsp_elapsed_ms": round(sum(r.elapsed_s for r in results) * 1000.0, 2),
        # Convenience flat projection duplicating `results[].diagnostics`; see docstring.
        "diagnostics": [diag for item in serialized_results for diag in item["diagnostics"]],
        "results": serialized_results,
    }
    if elapsed_s is not None:
        summary["elapsed_ms"] = round(elapsed_s * 1000.0, 2)
    return summary


def _encode_lsp(msg: Mapping[str, Any]) -> bytes:
    body = json.dumps(msg, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body


def _kill_pg(proc: subprocess.Popen[bytes]) -> None:
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    try:
        proc.wait(timeout=5)
    except subprocess.TimeoutExpired:
        pass


def _parse_plain_goal_result(res: Any) -> list[str]:
    if not isinstance(res, Mapping):
        return []
    goals = res.get("goals")
    if isinstance(goals, list):
        return [str(g) for g in goals]
    rendered = res.get("rendered")
    return [str(rendered)] if rendered else []


def _parse_diagnostics(rel_file: str, raw: Sequence[Mapping[str, Any]]) -> tuple[LspDiagnostic, ...]:
    out: list[LspDiagnostic] = []
    for d in raw:
        rng = d.get("range") or {}
        start = rng.get("start") or {}
        end = rng.get("end") or {}
        out.append(
            LspDiagnostic(
                file=rel_file,
                line=int(start.get("line", 0)) + 1,
                col=int(start.get("character", 0)) + 1,
                end_line=int(end.get("line", 0)) + 1,
                end_col=int(end.get("character", 0)) + 1,
                severity=_SEVERITY_NAMES.get(int(d.get("severity", 1)), "error"),
                message=str(d.get("message", "")),
            )
        )
    return tuple(out)


class LeanLspSession:
    """Persistent, process-group-safe Lean 4 LSP client (`lake serve`)."""

    def __init__(
        self,
        project_dir: Path | str,
        *,
        inbox: Path | str | None = None,
        isolated: bool = False,
        rw_lake: bool = False,
        server_argv: Sequence[str | Path] | None = None,
        init_timeout: float = 180.0,
        extra_env: Mapping[str, str] | None = None,
        lean_num_threads: int | None = None,
        cpus: Sequence[int] | None = None,
        max_open_files: int | None = None,
        old: bool = True,
        report_delay_ms: int | None = 0,
        max_memory_mb: int | None = None,
        max_heartbeats: int | None = None,
        max_frame_bytes: int = 64 * 1024 * 1024,
        dependency_build_mode: str | None = None,
    ) -> None:
        self.project_dir = Path(project_dir).resolve()
        if not self.project_dir.is_dir():
            raise ValidationError(f"project directory does not exist: {self.project_dir}")
        if max_open_files is not None:
            validate_positive_int(max_open_files, "max_open_files")
        if lean_num_threads is not None:
            validate_positive_int(lean_num_threads, "lean_num_threads")
        if report_delay_ms is not None:
            validate_non_negative_int(report_delay_ms, "report_delay_ms")
        if max_memory_mb is not None:
            validate_positive_int(max_memory_mb, "max_memory_mb")
        if max_heartbeats is not None:
            validate_positive_int(max_heartbeats, "max_heartbeats")
        validate_positive_int(max_frame_bytes, "max_frame_bytes")
        if dependency_build_mode is not None:
            if not isinstance(dependency_build_mode, str) or dependency_build_mode not in _DEPENDENCY_BUILD_MODES:
                raise ValidationError(
                    f"dependency_build_mode must be one of {sorted(_DEPENDENCY_BUILD_MODES)}, got {dependency_build_mode!r}"
                )
            eff_dep_build_mode: str | None = dependency_build_mode
        else:
            eff_dep_build_mode = "never" if (isolated and not rw_lake) else None
        self.max_open_files = max_open_files
        self._max_frame_bytes = max_frame_bytes
        self._dependency_build_mode = eff_dep_build_mode

        lake_cmd = ["lake", "--old", "serve"] if old else ["lake", "serve"]
        extra_server_args: list[str] = []
        if report_delay_ms is not None:
            extra_server_args.append(f"-Dweak.server.reportDelayMs={report_delay_ms}")
        if max_memory_mb is not None:
            extra_server_args.extend(["-M", str(max_memory_mb)])
        if max_heartbeats is not None:
            extra_server_args.append(f"-Dweak.maxHeartbeats={max_heartbeats}")
        if extra_server_args:
            lake_cmd = [*lake_cmd, "--", *extra_server_args]
        if server_argv is not None:
            cmd = [str(a) for a in server_argv]
        elif inbox is not None:
            flags = ["--isolated"] if isolated else []
            cmd = [str(inbox), *flags, str(self.project_dir), *lake_cmd]
        else:
            if isolated:
                raise ValidationError("--isolated requires --inbox")
            cmd = lake_cmd

        if cpus:
            taskset = shutil.which("taskset")
            if taskset:
                cmd = [taskset, "-c", ",".join(str(int(c)) for c in cpus), *cmd]

        env = os.environ.copy()
        if extra_env:
            env.update(extra_env)
        if isolated:
            env = scrub_container_env(env)
            env["INBOX_RW_LAKE"] = "1" if rw_lake else "0"
        if lean_num_threads is not None:
            env["LEAN_NUM_THREADS"] = str(lean_num_threads)
        env.setdefault("TZ", "UTC")

        self._stderr_file = tempfile.TemporaryFile(mode="w+b")
        try:
            self._proc = subprocess.Popen(
                cmd,
                cwd=str(self.project_dir),
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=self._stderr_file,
                start_new_session=True,
                env=env,
            )
        except Exception:
            self._stderr_file.close()
            raise
        self._buf = bytearray()
        self._next_id = 1
        self._versions: OrderedDict[str, int] = OrderedDict()
        self._uri_last_used: dict[str, float] = {}
        self._texts: dict[str, str] = {}
        self._from_disk: dict[str, bool] = {}
        self._diagnostics: dict[str, tuple[LspDiagnostic, ...]] = {}
        self._setup_failed_uris: set[str] = set()
        self._fatal_progress_uris: set[str] = set()
        self._needs_recycle = False
        self._protocol_broken = False
        self._closed = False
        try:
            self._initialize(timeout=init_timeout)
        except Exception:
            self.close()
            raise

    @property
    def pid(self) -> int:
        return self._proc.pid

    @property
    def open_files(self) -> tuple[str, ...]:
        return tuple(self._rel_from_uri(uri) for uri in self._versions.keys())

    @property
    def needs_recycle(self) -> bool:
        """True if the session exited or failed to cleanly close an aborted document."""
        return self._needs_recycle or self._protocol_broken or not self.is_alive()

    def is_alive(self) -> bool:
        return not self._closed and self._proc.poll() is None

    def force_kill(self) -> None:
        """Immediately SIGKILL the LSP process group without closing Python stream handles.

        Safe to call from a watchdog thread while another thread is blocked on stdout:
        killing the process group delivers EOF to the reader, which then calls `close()`.
        """
        if self._closed:
            return
        self._needs_recycle = True
        with contextlib.suppress(ProcessLookupError, OSError):
            os.killpg(self._proc.pid, signal.SIGKILL)

    def memory_pss_bytes(self) -> int:
        if not self.is_alive():
            return 0
        return read_process_tree_pss_bytes(self._proc.pid)

    def __enter__(self) -> "LeanLspSession":
        return self

    def __exit__(self, *_: object) -> None:
        self.close()

    def _abort_protocol(self, message: str) -> NoReturn:
        """Tear down a protocol-corrupted LSP process immediately without graceful shutdown."""
        self._protocol_broken = True
        self._closed = True
        self._buf.clear()
        if self._proc.poll() is None:
            _kill_pg(self._proc)
        for stream in (self._proc.stdin, self._proc.stdout, self._stderr_file):
            if stream is not None:
                with contextlib.suppress(Exception):
                    stream.close()
        raise LspProtocolError(message)

    def _send(self, msg: Mapping[str, Any]) -> None:
        if self._protocol_broken:
            raise LspProtocolError("Lean LSP session protocol stream is broken")
        assert self._proc.stdin is not None
        self._proc.stdin.write(_encode_lsp(msg))
        self._proc.stdin.flush()

    def _read_message(
        self,
        deadline: float,
        *,
        cancel_check: Callable[[], bool] | None = None,
    ) -> dict[str, Any]:
        assert self._proc.stdout is not None
        fd = self._proc.stdout.fileno()
        while True:
            hdr_end = self._buf.find(b"\r\n\r\n")
            if hdr_end != -1:
                length: int | None = None
                for line in self._buf[:hdr_end].decode("ascii", errors="replace").split("\r\n"):
                    if line.lower().startswith("content-length:"):
                        try:
                            length = int(line.split(":", 1)[1].strip())
                        except ValueError:
                            self._abort_protocol(f"LSP frame has invalid Content-Length header: {line!r}")
                        break
                if length is None:
                    self._abort_protocol("LSP frame missing Content-Length header")
                if length < 0:
                    self._abort_protocol(f"LSP frame has negative Content-Length: {length}")
                if length > self._max_frame_bytes:
                    self._abort_protocol(f"LSP frame size {length} exceeds limit {self._max_frame_bytes}")
                total = hdr_end + 4 + length
                if len(self._buf) >= total:
                    payload = bytes(self._buf[hdr_end + 4 : total])
                    del self._buf[:total]
                    return json.loads(payload.decode("utf-8"))
            if cancel_check is not None and cancel_check():
                raise LspCancelledError("LSP request cancelled by caller")
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError("timed out waiting for Lean LSP response")
            poll_s = min(remaining, 0.1) if cancel_check is not None else remaining
            ready, _, _ = select.select([fd], [], [], poll_s)
            if not ready:
                if cancel_check is not None:
                    if cancel_check():
                        raise LspCancelledError("LSP request cancelled by caller")
                    continue
                raise TimeoutError("timed out waiting for Lean LSP response")
            chunk = os.read(fd, 65536)
            if not chunk:
                rc = self._proc.poll()
                tail = self._stderr_tail()
                detail = f": {tail}" if tail else ""
                raise RuntimeError(f"Lean LSP server exited unexpectedly (rc={rc}){detail}")
            self._buf.extend(chunk)
            self._cap_stderr_file()

    def _cap_stderr_file(self) -> None:
        """Reset `_stderr_file` once it grows past `MAX_LSP_STDERR_BYTES` to bound scratch usage."""
        try:
            size = os.fstat(self._stderr_file.fileno()).st_size
            if size > MAX_LSP_STDERR_BYTES:
                self._stderr_file.seek(0)
                self._stderr_file.truncate(0)
        except Exception:
            pass

    def _stderr_tail(self, limit: int = 1024) -> str:
        try:
            self._stderr_file.flush()
            self._stderr_file.seek(0, os.SEEK_END)
            size = self._stderr_file.tell()
            self._stderr_file.seek(max(0, size - limit))
            return self._stderr_file.read(limit).decode("utf-8", errors="replace").strip()
        except Exception:
            return ""

    def _request(
        self,
        method: str,
        params: Mapping[str, Any],
        *,
        timeout: float,
        cancel_check: Callable[[], bool] | None = None,
    ) -> Any:
        req_id = self._next_id
        self._next_id += 1
        self._send({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params})
        deadline = time.monotonic() + timeout
        try:
            while True:
                if cancel_check is not None and cancel_check():
                    raise LspCancelledError("LSP request cancelled by caller")
                msg = self._read_message(deadline, cancel_check=cancel_check)
                if "method" not in msg and msg.get("id") == req_id:
                    if "error" in msg:
                        raise RuntimeError(f"LSP {method} failed: {msg['error']}")
                    return msg.get("result")
                self._handle_notification(msg)
        except (TimeoutError, LspCancelledError):
            try:
                self._send({"jsonrpc": "2.0", "method": "$/cancelRequest", "params": {"id": req_id}})
            except Exception:
                self._needs_recycle = True
            raise

    def _handle_notification(self, msg: Mapping[str, Any]) -> None:
        if "id" in msg and "method" in msg:
            self._send({"jsonrpc": "2.0", "id": msg["id"], "result": None})
            return
        method = msg.get("method")
        if method == "textDocument/publishDiagnostics":
            params = msg.get("params") or {}
            uri = str(params.get("uri", ""))
            version = params.get("version")
            if version is not None and uri in self._versions and int(version) != self._versions[uri]:
                return
            rel = self._rel_from_uri(uri)
            self._diagnostics[uri] = _parse_diagnostics(rel, params.get("diagnostics") or ())
        elif method == "$/lean/fileProgress":
            params = msg.get("params") or {}
            td = params.get("textDocument") or {}
            uri = str(td.get("uri", ""))
            version = td.get("version")
            if version is not None and uri in self._versions and int(version) != self._versions[uri]:
                return
            processing = params.get("processing") or ()
            if any(isinstance(item, Mapping) and item.get("kind") == 2 for item in processing):
                self._fatal_progress_uris.add(uri)
                self._setup_failed_uris.add(uri)

    def _resolve_file(self, file_path: Path | str) -> tuple[Path, str, str]:
        p = Path(file_path)
        full = (p if p.is_absolute() else (self.project_dir / p)).resolve()
        if not full.is_relative_to(self.project_dir):
            raise ValidationError(f"file outside project root {self.project_dir}: {file_path}")
        rel = full.relative_to(self.project_dir).as_posix()
        return full, rel, full.as_uri()

    def _rel_from_uri(self, uri: str) -> str:
        prefix = self.project_dir.as_uri().rstrip("/") + "/"
        return uri[len(prefix) :] if uri.startswith(prefix) else uri

    def _initialize(self, *, timeout: float) -> None:
        self._request(
            "initialize",
            {
                "processId": os.getpid(),
                "rootUri": self.project_dir.as_uri(),
                "capabilities": {},
                "initializationOptions": {
                    "editDelay": 0,
                    "hasWidgets": False,
                },
            },
            timeout=timeout,
        )
        self._send({"jsonrpc": "2.0", "method": "initialized", "params": {}})

    def _evict_lru_if_needed(self, incoming_uri: str) -> None:
        if self.max_open_files is None or incoming_uri in self._versions:
            return
        while len(self._versions) >= self.max_open_files:
            oldest_uri = next(iter(self._versions))
            self._close_uri(oldest_uri)

    def _sync_file(self, file_path: Path | str, content: str | None = None) -> tuple[str, str]:
        full, rel, uri = self._resolve_file(file_path)
        from_disk = content is None
        text = full.read_text(encoding="utf-8") if from_disk else content
        if uri not in self._versions:
            self._evict_lru_if_needed(uri)
            self._versions[uri] = 1
            self._diagnostics[uri] = ()
            did_open_params: dict[str, Any] = {
                "textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text},
            }
            if self._dependency_build_mode is not None:
                did_open_params["dependencyBuildMode"] = self._dependency_build_mode
            self._send(
                {
                    "jsonrpc": "2.0",
                    "method": "textDocument/didOpen",
                    "params": did_open_params,
                }
            )
        else:
            ver = self._versions[uri] + 1
            self._versions[uri] = ver
            self._versions.move_to_end(uri)
            self._diagnostics[uri] = ()
            change = _incremental_text_change(self._texts.get(uri, ""), text)
            self._send(
                {
                    "jsonrpc": "2.0",
                    "method": "textDocument/didChange",
                    "params": {
                        "textDocument": {"uri": uri, "version": ver},
                        "contentChanges": [change],
                    },
                }
            )
        self._texts[uri] = text
        self._from_disk[uri] = from_disk
        self._uri_last_used[uri] = time.monotonic()
        return rel, uri

    def notify_watched_files(self, changes: Sequence[tuple[Path | str, int]]) -> None:
        """Send `workspace/didChangeWatchedFiles` so `lake serve` refreshes `.olean`/source changes."""
        payload: list[dict[str, Any]] = []
        for path, change_type in changes:
            if change_type not in (WATCHED_FILE_CREATED, WATCHED_FILE_CHANGED, WATCHED_FILE_DELETED):
                raise ValidationError(f"invalid watched file change type: {change_type!r}")
            _, _, uri = self._resolve_file(path)
            if change_type == WATCHED_FILE_DELETED and uri in self._versions:
                self._close_uri(uri)
            payload.append({"uri": uri, "type": change_type})
        if payload:
            self._send({"jsonrpc": "2.0", "method": "workspace/didChangeWatchedFiles", "params": {"changes": payload}})

    def _close_uri(self, uri: str) -> None:
        if uri in self._versions:
            self._send({"jsonrpc": "2.0", "method": "textDocument/didClose", "params": {"textDocument": {"uri": uri}}})
            self._versions.pop(uri, None)
            self._uri_last_used.pop(uri, None)
            self._texts.pop(uri, None)
            self._from_disk.pop(uri, None)
            self._diagnostics.pop(uri, None)
            self._setup_failed_uris.discard(uri)
            self._fatal_progress_uris.discard(uri)

    def _close_uri_on_abort(self, uri: str) -> None:
        """Send `textDocument/didClose` so Lean's watchdog terminates any runaway FileWorker."""
        try:
            self._close_uri(uri)
        except Exception:
            self._needs_recycle = True
            self._versions.pop(uri, None)
            self._uri_last_used.pop(uri, None)
            self._texts.pop(uri, None)
            self._from_disk.pop(uri, None)
            self._diagnostics.pop(uri, None)
            self._setup_failed_uris.discard(uri)
            self._fatal_progress_uris.discard(uri)

    def close_idle_files(self, max_idle_s: float, *, now: float | None = None) -> list[str]:
        """Close open documents idle for at least `max_idle_s` seconds while keeping `lake serve` warm."""
        if max_idle_s <= 0:
            return []
        cur = time.monotonic() if now is None else now
        closed: list[str] = []
        for uri in list(self._versions.keys()):
            if (cur - self._uri_last_used.get(uri, 0.0)) >= max_idle_s:
                self._close_uri(uri)
                closed.append(self._rel_from_uri(uri))
        return closed

    def close_all_files(self) -> int:
        """Close all open documents (`textDocument/didClose`) while keeping `lake serve` warm.

        Forces the next `check()` to reopen with fresh `.olean`s and re-run `lake setup-file`.
        """
        uris = list(self._versions.keys())
        for uri in uris:
            self._close_uri(uri)
        return len(uris)

    @staticmethod
    def _has_setup_file_error(diags: Sequence[LspDiagnostic]) -> bool:
        markers = (
            "setup-file",
            "unknown module",
            "unknown package",
            "bad import",
            "object file",
            "failed to read file",
            "invalid header",
            "file worker",
        )
        for d in diags:
            if d.severity != "error":
                continue
            msg = d.message.lower()
            if any(m in msg for m in markers):
                return True
        return False

    def check(
        self,
        file_path: Path | str,
        content: str | None = None,
        *,
        timeout: float = 120.0,
        retry_on_crash: bool = True,
        cancel_check: Callable[[], bool] | None = None,
    ) -> LspCheckResult:
        """Send open/change for `file_path` and wait for Lean's `textDocument/waitForDiagnostics`.

        When `retry_on_crash=True` and a single file worker crashes while the parent
        `lake serve` watchdog stays alive, automatically closes and reopens that URI once
        within the remaining deadline (never retrying on `TimeoutError`). On cancellation
        or timeout, sends `textDocument/didClose` so Lean's watchdog terminates the
        underlying FileWorker process rather than leaving elaboration running at 100% CPU.
        Also reopens a URI whose previous check failed `lake setup-file`/import resolution,
        since `didChange` alone does not re-run `lake setup-file` in Lean 4's LSP watchdog.
        """
        t0 = time.monotonic()
        deadline = t0 + timeout
        self._cap_stderr_file()
        _, _, pre_uri = self._resolve_file(file_path)
        if pre_uri in self._setup_failed_uris:
            self._close_uri(pre_uri)
        self._fatal_progress_uris.discard(pre_uri)
        rel, uri = self._sync_file(file_path, content)
        recovered = False
        try:
            self._request(
                "textDocument/waitForDiagnostics",
                {"uri": uri, "version": self._versions[uri]},
                timeout=max(0.0, deadline - time.monotonic()),
                cancel_check=cancel_check,
            )
        except LspProtocolError:
            raise
        except (LspCancelledError, TimeoutError):
            self._close_uri_on_abort(uri)
            raise
        except RuntimeError:
            if self._protocol_broken or not retry_on_crash or self._proc.poll() is not None:
                raise
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                self._close_uri_on_abort(uri)
                raise TimeoutError("timed out waiting for Lean LSP response")
            # Single recovery attempt: close and reopen only the affected file worker,
            # keeping the original deadline rather than doubling the timeout.
            self._close_uri(uri)
            rel, uri = self._sync_file(file_path, content)
            try:
                self._request(
                    "textDocument/waitForDiagnostics",
                    {"uri": uri, "version": self._versions[uri]},
                    timeout=max(0.0, deadline - time.monotonic()),
                    cancel_check=cancel_check,
                )
            except LspProtocolError:
                raise
            except (LspCancelledError, TimeoutError):
                self._close_uri_on_abort(uri)
                raise
            recovered = True
        self._cap_stderr_file()
        diags = self._diagnostics.get(uri, ())
        if uri in self._fatal_progress_uris or self._has_setup_file_error(diags):
            self._setup_failed_uris.add(uri)
        else:
            self._setup_failed_uris.discard(uri)
        self._uri_last_used[uri] = time.monotonic()
        ok = not any(d.severity == "error" for d in diags)
        return LspCheckResult(
            file=rel,
            ok=ok,
            diagnostics=diags,
            elapsed_s=time.monotonic() - t0,
            recovered=recovered,
        )

    def _ensure_open(
        self,
        file_path: Path | str,
        *,
        content: str | None = None,
        timeout: float = 30.0,
        cancel_check: Callable[[], bool] | None = None,
    ) -> tuple[Path, str, str]:
        full, rel, uri = self._resolve_file(file_path)
        if content is not None:
            if uri not in self._versions or content != self._texts.get(uri):
                self.check(file_path, content=content, timeout=timeout, cancel_check=cancel_check)
            else:
                self._versions.move_to_end(uri)
                self._uri_last_used[uri] = time.monotonic()
        elif uri not in self._versions:
            self.check(file_path, timeout=timeout, cancel_check=cancel_check)
        elif self._from_disk.get(uri, False) and full.is_file():
            disk_text = full.read_text(encoding="utf-8")
            if disk_text != self._texts.get(uri):
                self.check(file_path, timeout=timeout, cancel_check=cancel_check)
            else:
                self._versions.move_to_end(uri)
                self._uri_last_used[uri] = time.monotonic()
        else:
            self._versions.move_to_end(uri)
            self._uri_last_used[uri] = time.monotonic()
        return full, rel, uri

    def goal(
        self,
        file_path: Path | str,
        line: int,
        col: int,
        *,
        content: str | None = None,
        timeout: float = 30.0,
        cancel_check: Callable[[], bool] | None = None,
    ) -> list[str]:
        """Query Lean's `$/lean/plainGoal` at 1-indexed `(line, col)`."""
        if isinstance(line, bool) or isinstance(col, bool) or line < 1 or col < 1:
            raise ValidationError(f"line and col must be >= 1, got ({line}, {col})")
        deadline = time.monotonic() + timeout
        self._cap_stderr_file()
        _, _, uri = self._ensure_open(
            file_path,
            content=content,
            timeout=max(0.0, deadline - time.monotonic()),
            cancel_check=cancel_check,
        )
        rem = deadline - time.monotonic()
        if rem <= 0:
            raise TimeoutError("timed out waiting for Lean LSP response")
        res = self._request(
            "$/lean/plainGoal",
            {"textDocument": {"uri": uri}, "position": {"line": line - 1, "character": col - 1}},
            timeout=rem,
            cancel_check=cancel_check,
        )
        self._cap_stderr_file()
        self._uri_last_used[uri] = time.monotonic()
        return _parse_plain_goal_result(res)

    def goal_for_line(
        self,
        file_path: Path | str,
        line: int,
        *,
        content: str | None = None,
        timeout: float = 30.0,
        cancel_check: Callable[[], bool] | None = None,
    ) -> dict[str, list[str]]:
        """Query `$/lean/plainGoal` at the start and UTF-16 end of 1-indexed `line`."""
        if isinstance(line, bool) or line < 1:
            raise ValidationError(f"line must be >= 1, got {line}")
        deadline = time.monotonic() + timeout
        self._cap_stderr_file()
        _, _, uri = self._ensure_open(
            file_path,
            content=content,
            timeout=max(0.0, deadline - time.monotonic()),
            cancel_check=cancel_check,
        )
        lines = self._texts.get(uri, "").splitlines()
        line_text = lines[line - 1] if 1 <= line <= len(lines) else ""
        end_char = len(line_text.encode("utf-16-le")) // 2
        rem_before = deadline - time.monotonic()
        if rem_before <= 0:
            raise TimeoutError("timed out waiting for Lean LSP response")
        res_before = self._request(
            "$/lean/plainGoal",
            {"textDocument": {"uri": uri}, "position": {"line": line - 1, "character": 0}},
            timeout=rem_before,
            cancel_check=cancel_check,
        )
        rem_after = deadline - time.monotonic()
        if rem_after <= 0:
            raise TimeoutError("timed out waiting for Lean LSP response")
        res_after = self._request(
            "$/lean/plainGoal",
            {"textDocument": {"uri": uri}, "position": {"line": line - 1, "character": end_char}},
            timeout=rem_after,
            cancel_check=cancel_check,
        )
        self._cap_stderr_file()
        self._uri_last_used[uri] = time.monotonic()
        return {
            "before": _parse_plain_goal_result(res_before),
            "after": _parse_plain_goal_result(res_after),
        }

    def close_file(self, file_path: Path | str) -> None:
        _, _, uri = self._resolve_file(file_path)
        self._close_uri(uri)

    def close(self) -> None:
        if self._closed:
            return
        self._closed = True
        try:
            if self._proc.poll() is None:
                self._send({"jsonrpc": "2.0", "id": self._next_id, "method": "shutdown", "params": None})
                self._send({"jsonrpc": "2.0", "method": "exit", "params": None})
                self._proc.wait(timeout=3)
        except Exception:
            pass
        if self._proc.poll() is None:
            _kill_pg(self._proc)
        for stream in (self._proc.stdin, self._proc.stdout, self._stderr_file):
            if stream is not None:
                try:
                    stream.close()
                except Exception:
                    pass
