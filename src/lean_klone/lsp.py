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
from typing import Any, Callable, Mapping, Sequence
from urllib.parse import unquote, urlparse

from .runtime import read_process_tree_pss_bytes, scrub_container_env
from .validation import ValidationError, validate_positive_int

_SEVERITY_NAMES = {1: "error", 2: "warning", 3: "info", 4: "hint"}
_VALID_SEVERITIES = frozenset(_SEVERITY_NAMES.values())
_SYMBOL_KIND_NAMES = {
    1: "file",
    2: "module",
    3: "namespace",
    4: "package",
    5: "class",
    6: "method",
    7: "property",
    8: "field",
    9: "constructor",
    10: "enum",
    11: "interface",
    12: "function",
    13: "variable",
    14: "constant",
    15: "string",
    16: "number",
    17: "boolean",
    18: "array",
    19: "object",
    20: "key",
    21: "null",
    22: "enum_member",
    23: "struct",
    24: "event",
    25: "operator",
    26: "type_parameter",
}
WATCHED_FILE_CREATED = 1
WATCHED_FILE_CHANGED = 2
WATCHED_FILE_DELETED = 3


class LspCancelledError(Exception):
    """Raised when an in-flight LSP request is cancelled by the caller (e.g. client disconnect).

    Inherits directly from `Exception` (not `RuntimeError`) so pool managers keep the
    warm LSP session alive rather than marking it crashed.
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
        return out


def validate_diagnostic_filters(
    *,
    start_line: int | None = None,
    end_line: int | None = None,
    severities: Sequence[str] | None = None,
) -> tuple[int | None, int | None, frozenset[str] | None]:
    """Validate optional diagnostic line-range and severity filters."""
    if start_line is not None:
        if isinstance(start_line, bool) or not isinstance(start_line, int) or start_line < 1:
            raise ValidationError(f"start_line must be an integer >= 1, got {start_line!r}")
    if end_line is not None:
        if isinstance(end_line, bool) or not isinstance(end_line, int) or end_line < 1:
            raise ValidationError(f"end_line must be an integer >= 1, got {end_line!r}")
    if start_line is not None and end_line is not None and end_line < start_line:
        raise ValidationError(f"end_line ({end_line}) must be >= start_line ({start_line})")
    norm_severities: frozenset[str] | None = None
    if severities is not None:
        if isinstance(severities, (str, bytes)):
            raise ValidationError("severities must be a sequence of severity names, not a string")
        parsed: set[str] = set()
        for item in severities:
            if not isinstance(item, str):
                raise ValidationError(f"invalid severity {item!r}; expected one of {sorted(_VALID_SEVERITIES)}")
            name = item.strip().lower()
            if name not in _VALID_SEVERITIES:
                raise ValidationError(f"invalid severity {item!r}; expected one of {sorted(_VALID_SEVERITIES)}")
            parsed.add(name)
        if parsed:
            norm_severities = frozenset(parsed)
    return start_line, end_line, norm_severities


def _diagnostic_matches_filters(
    diag: LspDiagnostic,
    start_line: int | None,
    end_line: int | None,
    severities: frozenset[str] | None,
) -> bool:
    if start_line is not None and diag.end_line < start_line:
        return False
    if end_line is not None and diag.line > end_line:
        return False
    if severities is not None and diag.severity not in severities:
        return False
    return True


def summarize_check_results(
    results: Sequence[LspCheckResult],
    *,
    elapsed_s: float | None = None,
    start_line: int | None = None,
    end_line: int | None = None,
    severities: Sequence[str] | None = None,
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
    - When any optional filter (`start_line`, `end_line`, `severities`) is
      provided, `diagnostics` and each `results[].diagnostics` list contain only
      matching entries, while `ok`, `error_count`, and `warning_count` still
      reflect the full unfiltered check results so callers are never misled
      about file validity. Filtered responses also emit `"filtered": True` and
      `"total_diagnostics"` (the unfiltered diagnostic count). When all filters
      are omitted, the output shape is identical to the unfiltered default.
    - Timing fields are kept distinct: `lsp_elapsed_ms` sums per-file LSP
      `check()` durations (excluding workspace lock/busy-wait and LSP startup),
      whereas `elapsed_ms` (emitted only when the caller passes wall-clock
      `elapsed_s`, e.g. from the HTTP handler) measures total end-to-end call
      wall time and matches the `elapsed_ms` field on `/goal`.
    - Deliberately omits Python-side `sorry` heuristics; authoritative `sorry`
      detection belongs in kernel axiom checks (`sorryAx`), not LSP diagnostic
      string matching.
    """
    eff_start, eff_end, eff_sevs = validate_diagnostic_filters(
        start_line=start_line,
        end_line=end_line,
        severities=severities,
    )
    is_filtered = eff_start is not None or eff_end is not None or eff_sevs is not None
    serialized_results: list[dict[str, Any]] = []
    for r in results:
        item = r.to_dict()
        if is_filtered:
            item["diagnostics"] = [
                d.to_dict()
                for d in r.diagnostics
                if _diagnostic_matches_filters(d, eff_start, eff_end, eff_sevs)
            ]
        serialized_results.append(item)

    summary: dict[str, Any] = {
        "ok": all(r.ok for r in results),
        "error_count": sum(r.error_count for r in results),
        "warning_count": sum(r.warning_count for r in results),
        "lsp_elapsed_ms": round(sum(r.elapsed_s for r in results) * 1000.0, 2),
        # Convenience flat projection duplicating `results[].diagnostics`; see docstring.
        "diagnostics": [diag for item in serialized_results for diag in item["diagnostics"]],
        "results": serialized_results,
    }
    if is_filtered:
        summary["filtered"] = True
        summary["total_diagnostics"] = sum(len(r.diagnostics) for r in results)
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


def _extract_hover_contents(res: Any) -> str | None:
    if not isinstance(res, Mapping):
        return None
    contents = res.get("contents")
    if isinstance(contents, str):
        return contents if contents else None
    if isinstance(contents, Mapping):
        val = contents.get("value")
        if not isinstance(val, str) or not val:
            return None
        if "kind" not in contents and isinstance(contents.get("language"), str) and contents["language"]:
            return f"```{contents['language']}\n{val}\n```"
        return val
    if isinstance(contents, list):
        parts: list[str] = []
        for item in contents:
            if isinstance(item, str) and item:
                parts.append(item)
            elif isinstance(item, Mapping):
                val = item.get("value")
                if isinstance(val, str) and val:
                    lang = item.get("language")
                    if "kind" not in item and isinstance(lang, str) and lang:
                        parts.append(f"```{lang}\n{val}\n```")
                    else:
                        parts.append(val)
        return "\n\n".join(parts) if parts else None
    return None


def _symbol_kind_name(kind: Any) -> str:
    if isinstance(kind, int) and not isinstance(kind, bool):
        return _SYMBOL_KIND_NAMES.get(kind, str(kind))
    if isinstance(kind, str) and kind:
        return kind
    return "unknown"


def _normalize_document_symbol(item: Mapping[str, Any]) -> dict[str, Any]:
    loc = item.get("location")
    if isinstance(loc, Mapping):
        rng = loc.get("range") or {}
        detail = item.get("containerName")
        raw_children: Sequence[Any] = ()
    else:
        rng = item.get("range") or item.get("selectionRange") or {}
        detail = item.get("detail")
        raw_children = item.get("children") or ()
    start = rng.get("start") or {}
    end = rng.get("end") or {}
    children = [_normalize_document_symbol(c) for c in raw_children if isinstance(c, Mapping)]
    return {
        "name": str(item.get("name", "")),
        "kind": _symbol_kind_name(item.get("kind")),
        "line": int(start.get("line", 0)) + 1,
        "col": int(start.get("character", 0)) + 1,
        "end_line": int(end.get("line", 0)) + 1,
        "end_col": int(end.get("character", 0)) + 1,
        "detail": str(detail) if detail is not None else None,
        "children": children,
    }


def _lsp_ranges_overlap(r1: Mapping[str, Any], r2: Mapping[str, Any]) -> bool:
    s1 = r1.get("start") or {}
    e1 = r1.get("end") or {}
    s2 = r2.get("start") or {}
    e2 = r2.get("end") or {}
    a_start = (int(s1.get("line", 0)), int(s1.get("character", 0)))
    a_end = (int(e1.get("line", 0)), int(e1.get("character", 0)))
    b_start = (int(s2.get("line", 0)), int(s2.get("character", 0)))
    b_end = (int(e2.get("line", 0)), int(e2.get("character", 0)))
    return a_start <= b_end and b_start <= a_end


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
    ) -> None:
        self.project_dir = Path(project_dir).resolve()
        if not self.project_dir.is_dir():
            raise ValidationError(f"project directory does not exist: {self.project_dir}")
        if max_open_files is not None:
            validate_positive_int(max_open_files, "max_open_files")
        if lean_num_threads is not None:
            validate_positive_int(lean_num_threads, "lean_num_threads")
        self.max_open_files = max_open_files

        lake_cmd = ["lake", "--old", "serve"] if old else ["lake", "serve"]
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
        self._texts: dict[str, str] = {}
        self._from_disk: dict[str, bool] = {}
        self._diagnostics: dict[str, tuple[LspDiagnostic, ...]] = {}
        self._raw_diagnostics: dict[str, tuple[dict[str, Any], ...]] = {}
        self._setup_failed_uris: set[str] = set()
        self._fatal_progress_uris: set[str] = set()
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

    def is_alive(self) -> bool:
        return not self._closed and self._proc.poll() is None

    def memory_pss_bytes(self) -> int:
        if not self.is_alive():
            return 0
        return read_process_tree_pss_bytes(self._proc.pid)

    def __enter__(self) -> "LeanLspSession":
        return self

    def __exit__(self, *_: object) -> None:
        self.close()

    def _send(self, msg: Mapping[str, Any]) -> None:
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
                        length = int(line.split(":", 1)[1].strip())
                        break
                if length is None:
                    raise RuntimeError("LSP frame missing Content-Length header")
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
            with contextlib.suppress(Exception):
                self._send({"jsonrpc": "2.0", "method": "$/cancelRequest", "params": {"id": req_id}})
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
            raw_diags = params.get("diagnostics") or ()
            self._diagnostics[uri] = _parse_diagnostics(rel, raw_diags)
            self._raw_diagnostics[uri] = tuple(dict(d) for d in raw_diags if isinstance(d, Mapping))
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
        if uri.startswith(prefix):
            return unquote(uri[len(prefix) :])
        parsed = urlparse(uri)
        if parsed.scheme == "file" and parsed.netloc in ("", "localhost") and parsed.path:
            try:
                resolved = Path(unquote(parsed.path)).resolve()
            except OSError:
                return uri
            if resolved.is_relative_to(self.project_dir):
                return resolved.relative_to(self.project_dir).as_posix()
            lake_pkgs = self.project_dir / ".lake" / "packages"
            if lake_pkgs.exists() or lake_pkgs.is_symlink():
                try:
                    resolved_pkgs = lake_pkgs.resolve()
                except OSError:
                    resolved_pkgs = None
                if resolved_pkgs is not None and resolved.is_relative_to(resolved_pkgs):
                    rel_pkg = resolved.relative_to(resolved_pkgs).as_posix()
                    return ".lake/packages" if rel_pkg == "." else f".lake/packages/{rel_pkg}"
        return uri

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

    def _evict_lru_if_needed(self, incoming_uri: str) -> None:
        if self.max_open_files is None or incoming_uri in self._versions:
            return
        while len(self._versions) >= self.max_open_files:
            oldest_uri, _ = self._versions.popitem(last=False)
            self._send({"jsonrpc": "2.0", "method": "textDocument/didClose", "params": {"textDocument": {"uri": oldest_uri}}})
            self._texts.pop(oldest_uri, None)
            self._from_disk.pop(oldest_uri, None)
            self._diagnostics.pop(oldest_uri, None)
            self._raw_diagnostics.pop(oldest_uri, None)
            self._setup_failed_uris.discard(oldest_uri)

    def _sync_file(self, file_path: Path | str, content: str | None = None) -> tuple[str, str]:
        full, rel, uri = self._resolve_file(file_path)
        from_disk = content is None
        text = full.read_text(encoding="utf-8") if from_disk else content
        if uri not in self._versions:
            self._evict_lru_if_needed(uri)
            self._versions[uri] = 1
            self._diagnostics[uri] = ()
            self._raw_diagnostics[uri] = ()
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
            self._versions.move_to_end(uri)
            self._diagnostics[uri] = ()
            self._raw_diagnostics[uri] = ()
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
            self._texts.pop(uri, None)
            self._from_disk.pop(uri, None)
            self._diagnostics.pop(uri, None)
            self._raw_diagnostics.pop(uri, None)
            self._setup_failed_uris.discard(uri)
            self._fatal_progress_uris.discard(uri)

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

        When `retry_on_crash=True` and a single file worker crashes or wedges while the parent
        `lake serve` watchdog stays alive, automatically closes and reopens that URI once.
        Also reopens a URI whose previous check failed `lake setup-file`/import resolution,
        since `didChange` alone does not re-run `lake setup-file` in Lean 4's LSP watchdog.
        """
        t0 = time.monotonic()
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
                timeout=timeout,
                cancel_check=cancel_check,
            )
        except (TimeoutError, RuntimeError):
            if not retry_on_crash or self._proc.poll() is not None:
                raise
            # Single recovery attempt: close and reopen only the affected file worker.
            self._close_uri(uri)
            rel, uri = self._sync_file(file_path, content)
            self._request(
                "textDocument/waitForDiagnostics",
                {"uri": uri, "version": self._versions[uri]},
                timeout=timeout,
                cancel_check=cancel_check,
            )
            recovered = True
        diags = self._diagnostics.get(uri, ())
        if uri in self._fatal_progress_uris or self._has_setup_file_error(diags):
            self._setup_failed_uris.add(uri)
        else:
            self._setup_failed_uris.discard(uri)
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
        elif uri not in self._versions:
            self.check(file_path, timeout=timeout, cancel_check=cancel_check)
        elif self._from_disk.get(uri, False) and full.is_file():
            disk_text = full.read_text(encoding="utf-8")
            if disk_text != self._texts.get(uri):
                self.check(file_path, timeout=timeout, cancel_check=cancel_check)
        else:
            self._versions.move_to_end(uri)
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
        deadline = time.monotonic() + max(0.1, timeout)
        _, _, uri = self._ensure_open(
            file_path,
            content=content,
            timeout=max(0.1, deadline - time.monotonic()),
            cancel_check=cancel_check,
        )
        res = self._request(
            "$/lean/plainGoal",
            {"textDocument": {"uri": uri}, "position": {"line": line - 1, "character": col - 1}},
            timeout=max(0.1, deadline - time.monotonic()),
            cancel_check=cancel_check,
        )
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
        """Query `$/lean/plainGoal` at the start and end of 1-indexed `line`."""
        if isinstance(line, bool) or line < 1:
            raise ValidationError(f"line must be >= 1, got {line}")
        deadline = time.monotonic() + max(0.1, timeout)
        _, _, uri = self._ensure_open(
            file_path,
            content=content,
            timeout=max(0.1, deadline - time.monotonic()),
            cancel_check=cancel_check,
        )
        lines = self._texts.get(uri, "").splitlines()
        line_text = lines[line - 1] if 1 <= line <= len(lines) else ""
        end_char = len(line_text.encode("utf-16-le")) // 2
        rem_before = max(0.1, deadline - time.monotonic())
        res_before = self._request(
            "$/lean/plainGoal",
            {"textDocument": {"uri": uri}, "position": {"line": line - 1, "character": 0}},
            timeout=rem_before,
            cancel_check=cancel_check,
        )
        rem_after = max(0.1, deadline - time.monotonic())
        res_after = self._request(
            "$/lean/plainGoal",
            {"textDocument": {"uri": uri}, "position": {"line": line - 1, "character": end_char}},
            timeout=rem_after,
            cancel_check=cancel_check,
        )
        return {
            "before": _parse_plain_goal_result(res_before),
            "after": _parse_plain_goal_result(res_after),
        }

    def term_goal(
        self,
        file_path: Path | str,
        line: int,
        col: int,
        *,
        content: str | None = None,
        timeout: float = 30.0,
        cancel_check: Callable[[], bool] | None = None,
    ) -> str | None:
        """Query Lean's `$/lean/plainTermGoal` at 1-indexed `(line, col)`."""
        if isinstance(line, bool) or isinstance(col, bool) or line < 1 or col < 1:
            raise ValidationError(f"line and col must be >= 1, got ({line}, {col})")
        deadline = time.monotonic() + max(0.1, timeout)
        _, _, uri = self._ensure_open(
            file_path,
            content=content,
            timeout=max(0.1, deadline - time.monotonic()),
            cancel_check=cancel_check,
        )
        res = self._request(
            "$/lean/plainTermGoal",
            {"textDocument": {"uri": uri}, "position": {"line": line - 1, "character": col - 1}},
            timeout=max(0.1, deadline - time.monotonic()),
            cancel_check=cancel_check,
        )
        if not isinstance(res, Mapping):
            return None
        for key in ("goal", "rendered"):
            val = res.get(key)
            if isinstance(val, str) and val:
                return val
        return None

    def hover(
        self,
        file_path: Path | str,
        line: int,
        col: int,
        *,
        content: str | None = None,
        timeout: float = 30.0,
        cancel_check: Callable[[], bool] | None = None,
    ) -> str | None:
        """Query `textDocument/hover` at 1-indexed `(line, col)`."""
        if isinstance(line, bool) or isinstance(col, bool) or line < 1 or col < 1:
            raise ValidationError(f"line and col must be >= 1, got ({line}, {col})")
        deadline = time.monotonic() + max(0.1, timeout)
        _, _, uri = self._ensure_open(
            file_path,
            content=content,
            timeout=max(0.1, deadline - time.monotonic()),
            cancel_check=cancel_check,
        )
        res = self._request(
            "textDocument/hover",
            {"textDocument": {"uri": uri}, "position": {"line": line - 1, "character": col - 1}},
            timeout=max(0.1, deadline - time.monotonic()),
            cancel_check=cancel_check,
        )
        return _extract_hover_contents(res)

    def document_symbols(
        self,
        file_path: Path | str,
        *,
        content: str | None = None,
        timeout: float = 30.0,
        cancel_check: Callable[[], bool] | None = None,
    ) -> list[dict[str, Any]]:
        """Query `textDocument/documentSymbol` and normalize entries to 1-indexed dicts."""
        deadline = time.monotonic() + max(0.1, timeout)
        _, _, uri = self._ensure_open(
            file_path,
            content=content,
            timeout=max(0.1, deadline - time.monotonic()),
            cancel_check=cancel_check,
        )
        res = self._request(
            "textDocument/documentSymbol",
            {"textDocument": {"uri": uri}},
            timeout=max(0.1, deadline - time.monotonic()),
            cancel_check=cancel_check,
        )
        if not isinstance(res, list):
            return []
        return [_normalize_document_symbol(item) for item in res if isinstance(item, Mapping)]

    def definition(
        self,
        file_path: Path | str,
        line: int,
        col: int,
        *,
        content: str | None = None,
        timeout: float = 30.0,
        cancel_check: Callable[[], bool] | None = None,
    ) -> list[dict[str, Any]]:
        """Query `textDocument/definition` and normalize `Location`/`LocationLink` entries."""
        if isinstance(line, bool) or isinstance(col, bool) or line < 1 or col < 1:
            raise ValidationError(f"line and col must be >= 1, got ({line}, {col})")
        deadline = time.monotonic() + max(0.1, timeout)
        _, _, uri = self._ensure_open(
            file_path,
            content=content,
            timeout=max(0.1, deadline - time.monotonic()),
            cancel_check=cancel_check,
        )
        res = self._request(
            "textDocument/definition",
            {"textDocument": {"uri": uri}, "position": {"line": line - 1, "character": col - 1}},
            timeout=max(0.1, deadline - time.monotonic()),
            cancel_check=cancel_check,
        )
        if res is None:
            return []
        items = [res] if isinstance(res, Mapping) else (res if isinstance(res, list) else [])
        out: list[dict[str, Any]] = []
        for item in items:
            if not isinstance(item, Mapping):
                continue
            if "targetUri" in item:
                loc_uri = str(item.get("targetUri", ""))
                rng = item.get("targetSelectionRange") or item.get("targetRange") or {}
            else:
                loc_uri = str(item.get("uri", ""))
                rng = item.get("range") or {}
            if not loc_uri:
                continue
            start = rng.get("start") or {}
            end = rng.get("end") or {}
            out.append(
                {
                    "file": self._rel_from_uri(loc_uri),
                    "uri": loc_uri,
                    "line": int(start.get("line", 0)) + 1,
                    "col": int(start.get("character", 0)) + 1,
                    "end_line": int(end.get("line", 0)) + 1,
                    "end_col": int(end.get("character", 0)) + 1,
                }
            )
        return out

    def _normalize_workspace_edit(self, edit: Any) -> list[dict[str, Any]]:
        if not isinstance(edit, Mapping):
            return []
        out: list[dict[str, Any]] = []

        def _append_text_edits(edit_uri: str, text_edits: Any) -> None:
            if not edit_uri or not isinstance(text_edits, list):
                return
            rel_file = self._rel_from_uri(edit_uri)
            for te in text_edits:
                if not isinstance(te, Mapping):
                    continue
                rng = te.get("range") or {}
                start = rng.get("start") or {}
                end = rng.get("end") or {}
                out.append(
                    {
                        "file": rel_file,
                        "uri": edit_uri,
                        "line": int(start.get("line", 0)) + 1,
                        "col": int(start.get("character", 0)) + 1,
                        "end_line": int(end.get("line", 0)) + 1,
                        "end_col": int(end.get("character", 0)) + 1,
                        "new_text": str(te.get("newText", "")),
                    }
                )

        changes = edit.get("changes")
        if isinstance(changes, Mapping):
            for edit_uri, text_edits in changes.items():
                _append_text_edits(str(edit_uri), text_edits)

        doc_changes = edit.get("documentChanges")
        if isinstance(doc_changes, list):
            for entry in doc_changes:
                if not isinstance(entry, Mapping):
                    continue
                td = entry.get("textDocument")
                if isinstance(td, Mapping) and "uri" in td:
                    _append_text_edits(str(td["uri"]), entry.get("edits"))
        return out

    def code_actions(
        self,
        file_path: Path | str,
        line: int,
        col: int,
        *,
        end_line: int | None = None,
        end_col: int | None = None,
        content: str | None = None,
        timeout: float = 30.0,
        cancel_check: Callable[[], bool] | None = None,
    ) -> list[dict[str, Any]]:
        """Query `textDocument/codeAction` passing overlapping diagnostics for the range."""
        if isinstance(line, bool) or isinstance(col, bool) or line < 1 or col < 1:
            raise ValidationError(f"line and col must be >= 1, got ({line}, {col})")
        eff_end_line = line if end_line is None else end_line
        if isinstance(eff_end_line, bool) or eff_end_line < 1:
            raise ValidationError(f"end_line must be >= 1, got {end_line}")
        eff_end_col = (col if eff_end_line == line else 1) if end_col is None else end_col
        if isinstance(eff_end_col, bool) or eff_end_col < 1:
            raise ValidationError(f"end_col must be >= 1, got {end_col}")
        if (eff_end_line, eff_end_col) < (line, col):
            raise ValidationError(
                f"end position ({eff_end_line}, {eff_end_col}) must be >= start position ({line}, {col})"
            )

        deadline = time.monotonic() + max(0.1, timeout)
        _, _, uri = self._ensure_open(
            file_path,
            content=content,
            timeout=max(0.1, deadline - time.monotonic()),
            cancel_check=cancel_check,
        )
        req_range = {
            "start": {"line": line - 1, "character": col - 1},
            "end": {"line": eff_end_line - 1, "character": eff_end_col - 1},
        }
        relevant_diags = [
            d
            for d in self._raw_diagnostics.get(uri, ())
            if isinstance(d.get("range"), Mapping) and _lsp_ranges_overlap(d["range"], req_range)
        ]
        res = self._request(
            "textDocument/codeAction",
            {
                "textDocument": {"uri": uri},
                "range": req_range,
                "context": {"diagnostics": relevant_diags},
            },
            timeout=max(0.1, deadline - time.monotonic()),
            cancel_check=cancel_check,
        )
        if not isinstance(res, list):
            return []
        actions: list[dict[str, Any]] = []
        for item in res:
            if not isinstance(item, Mapping):
                continue
            kind = item.get("kind")
            actions.append(
                {
                    "title": str(item.get("title", "")),
                    "kind": str(kind) if kind is not None else None,
                    "is_preferred": bool(item.get("isPreferred", False)),
                    "edits": self._normalize_workspace_edit(item.get("edit")),
                }
            )
        return actions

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
