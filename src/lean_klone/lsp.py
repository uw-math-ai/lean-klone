"""Stdlib-only persistent Lean 4 LSP session (`lake serve`) for incremental checks and goals.

Keeps one `lake serve` process warm inside `inbox` on a Klone compute node so
workspaces reuse mapped `.olean`s and Lean 4 incremental elaboration (~0.2-1s
per edit instead of ~10-16s for cold `lake build` + container startup).
"""

from __future__ import annotations

import json
import os
import select
import signal
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Mapping, Sequence

from .runtime import scrub_container_env
from .validation import ValidationError

_SEVERITY_NAMES = {1: "error", 2: "warning", 3: "info", 4: "hint"}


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
    has_sorry: bool
    diagnostics: tuple[LspDiagnostic, ...]
    elapsed_s: float

    def to_dict(self) -> dict[str, Any]:
        return {
            "file": self.file,
            "ok": self.ok,
            "has_sorry": self.has_sorry,
            "elapsed_s": round(self.elapsed_s, 3),
            "diagnostics": [d.to_dict() for d in self.diagnostics],
        }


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
        server_argv: Sequence[str | Path] | None = None,
        init_timeout: float = 60.0,
        extra_env: Mapping[str, str] | None = None,
    ) -> None:
        self.project_dir = Path(project_dir).resolve()
        if not self.project_dir.is_dir():
            raise ValidationError(f"project directory does not exist: {self.project_dir}")

        if server_argv is not None:
            cmd = [str(a) for a in server_argv]
        elif inbox is not None:
            flags = ["--isolated"] if isolated else []
            cmd = [str(inbox), *flags, str(self.project_dir), "lake", "serve"]
        else:
            if isolated:
                raise ValidationError("--isolated requires --inbox")
            cmd = ["lake", "serve"]

        env = os.environ.copy()
        if extra_env:
            env.update(extra_env)
        if isolated:
            env = scrub_container_env(env)
            env["INBOX_RW_LAKE"] = "0"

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
        self._versions: dict[str, int] = {}
        self._texts: dict[str, str] = {}
        self._from_disk: dict[str, bool] = {}
        self._diagnostics: dict[str, tuple[LspDiagnostic, ...]] = {}
        self._closed = False
        try:
            self._initialize(timeout=init_timeout)
        except Exception:
            self.close()
            raise

    def __enter__(self) -> "LeanLspSession":
        return self

    def __exit__(self, *_: object) -> None:
        self.close()

    def _send(self, msg: Mapping[str, Any]) -> None:
        assert self._proc.stdin is not None
        self._proc.stdin.write(_encode_lsp(msg))
        self._proc.stdin.flush()

    def _read_message(self, deadline: float) -> dict[str, Any]:
        assert self._proc.stdout is not None
        fd = self._proc.stdout.fileno()
        while True:
            hdr_end = self._buf.find(b"\r\n\r\n")
            if hdr_end != -1:
                length: int | None = None
                for line in self._buf[:hdr_end].decode("ascii", errors="replace").split("\r\n"):
                    if line.lower().startswith("content-length:"):
                        length = int(line.split(":", 1)[1].strip())
                        break
                if length is None:
                    raise RuntimeError("LSP frame missing Content-Length header")
                total = hdr_end + 4 + length
                if len(self._buf) >= total:
                    payload = bytes(self._buf[hdr_end + 4 : total])
                    del self._buf[:total]
                    return json.loads(payload.decode("utf-8"))
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError("timed out waiting for Lean LSP response")
            ready, _, _ = select.select([fd], [], [], remaining)
            if not ready:
                raise TimeoutError("timed out waiting for Lean LSP response")
            chunk = os.read(fd, 65536)
            if not chunk:
                rc = self._proc.poll()
                tail = self._stderr_tail()
                detail = f": {tail}" if tail else ""
                raise RuntimeError(f"Lean LSP server exited unexpectedly (rc={rc}){detail}")
            self._buf.extend(chunk)

    def _stderr_tail(self, limit: int = 1024) -> str:
        try:
            self._stderr_file.flush()
            self._stderr_file.seek(0, os.SEEK_END)
            size = self._stderr_file.tell()
            self._stderr_file.seek(max(0, size - limit))
            return self._stderr_file.read(limit).decode("utf-8", errors="replace").strip()
        except Exception:
            return ""

    def _request(self, method: str, params: Mapping[str, Any], *, timeout: float) -> Any:
        req_id = self._next_id
        self._next_id += 1
        self._send({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params})
        deadline = time.monotonic() + timeout
        while True:
            msg = self._read_message(deadline)
            if msg.get("id") == req_id:
                if "error" in msg:
                    raise RuntimeError(f"LSP {method} failed: {msg['error']}")
                return msg.get("result")
            self._handle_notification(msg)

    def _handle_notification(self, msg: Mapping[str, Any]) -> None:
        if "id" in msg and "method" in msg:
            self._send({"jsonrpc": "2.0", "id": msg["id"], "result": None})
            return
        if msg.get("method") == "textDocument/publishDiagnostics":
            params = msg.get("params") or {}
            uri = str(params.get("uri", ""))
            version = params.get("version")
            if version is not None and uri in self._versions and int(version) != self._versions[uri]:
                return
            rel = self._rel_from_uri(uri)
            self._diagnostics[uri] = _parse_diagnostics(rel, params.get("diagnostics") or ())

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
            },
            timeout=timeout,
        )
        self._send({"jsonrpc": "2.0", "method": "initialized", "params": {}})

    def _sync_file(self, file_path: Path | str, content: str | None = None) -> tuple[str, str]:
        full, rel, uri = self._resolve_file(file_path)
        from_disk = content is None
        text = full.read_text(encoding="utf-8") if from_disk else content
        if uri not in self._versions:
            self._versions[uri] = 1
            self._diagnostics[uri] = ()
            self._send(
                {
                    "jsonrpc": "2.0",
                    "method": "textDocument/didOpen",
                    "params": {
                        "textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text},
                    },
                }
            )
        else:
            ver = self._versions[uri] + 1
            self._versions[uri] = ver
            self._diagnostics[uri] = ()
            self._send(
                {
                    "jsonrpc": "2.0",
                    "method": "textDocument/didChange",
                    "params": {
                        "textDocument": {"uri": uri, "version": ver},
                        "contentChanges": [{"text": text}],
                    },
                }
            )
        self._texts[uri] = text
        self._from_disk[uri] = from_disk
        return rel, uri

    def check(self, file_path: Path | str, content: str | None = None, *, timeout: float = 120.0) -> LspCheckResult:
        """Send open/change for `file_path` and wait for Lean's `$/lean/fileProgress` completion."""
        t0 = time.monotonic()
        rel, uri = self._sync_file(file_path, content)
        deadline = t0 + timeout
        while True:
            msg = self._read_message(deadline)
            self._handle_notification(msg)
            if msg.get("method") == "$/lean/fileProgress":
                params = msg.get("params") or {}
                td = params.get("textDocument") or {}
                ver = td.get("version")
                if td.get("uri") == uri and (ver is None or int(ver) == self._versions[uri]):
                    if not params.get("processing"):
                        break
        diags = self._diagnostics.get(uri, ())
        ok = not any(d.severity == "error" for d in diags)
        has_sorry = any("sorry" in d.message and d.severity == "warning" for d in diags)
        return LspCheckResult(file=rel, ok=ok, has_sorry=has_sorry, diagnostics=diags, elapsed_s=time.monotonic() - t0)

    def goal(self, file_path: Path | str, line: int, col: int, *, timeout: float = 30.0) -> list[str]:
        """Query Lean's `$/lean/plainGoal` at 1-indexed `(line, col)`."""
        if line < 1 or col < 1:
            raise ValidationError(f"line and col must be >= 1, got ({line}, {col})")
        full, _, uri = self._resolve_file(file_path)
        if uri not in self._versions:
            self.check(file_path, timeout=timeout)
        elif self._from_disk.get(uri, False) and full.is_file():
            disk_text = full.read_text(encoding="utf-8")
            if disk_text != self._texts.get(uri):
                self.check(file_path, timeout=timeout)
        res = self._request(
            "$/lean/plainGoal",
            {"textDocument": {"uri": uri}, "position": {"line": line - 1, "character": col - 1}},
            timeout=timeout,
        )
        if not isinstance(res, Mapping):
            return []
        goals = res.get("goals")
        if isinstance(goals, list):
            return [str(g) for g in goals]
        rendered = res.get("rendered")
        return [str(rendered)] if rendered else []

    def close_file(self, file_path: Path | str) -> None:
        _, _, uri = self._resolve_file(file_path)
        if uri in self._versions:
            self._send({"jsonrpc": "2.0", "method": "textDocument/didClose", "params": {"textDocument": {"uri": uri}}})
            self._versions.pop(uri, None)
            self._texts.pop(uri, None)
            self._from_disk.pop(uri, None)
            self._diagnostics.pop(uri, None)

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
