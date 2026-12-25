"""HTTP/1.1 Unix-socket wire transport and `.ready.json` lifecycle wrapper for `CompileServerEngine`.

Separates the HTTP/1.1 Unix-socket request handler (`_ThreadingUnixHTTPServer`,
`_CompileRequestHandler`, `CompileHttpServer`, `write_ready_metadata`) from the core state
machine in `server.py`. See `ARCHITECTURE.md` §4.
"""

from __future__ import annotations

import contextlib
import errno
import http.server
import json
import os
from pathlib import Path
import select
import signal
import socket
import socketserver
import threading
import time
from typing import Any, Callable, Mapping, Sequence
from urllib.parse import parse_qs, unquote, urlparse
import uuid

from .lsp import (
    LeanLspSession,
    LspCancelledError,
    summarize_check_results,
    validate_diagnostic_filters,
)
from .runtime import HostResourceLimits
from .scratch import atomic_publish_file
from .server import TRACE_INLINE_MANIFEST_MAX_FILES, CompileServerEngine, ServerConfig
from .store import ApiError, sha256_bytes
from .validation import ValidationError


def _parse_int_arg(value: Any, field_name: str) -> int:
    if isinstance(value, bool):
        raise ApiError(400, "invalid_request", f"{field_name} must be an integer, got boolean")
    try:
        return int(value)
    except (TypeError, ValueError) as exc:
        raise ApiError(400, "invalid_request", f"invalid integer for {field_name}: {value!r}") from exc


def _parse_check_filters(
    body: Mapping[str, Any],
    qs: Mapping[str, list[str]],
) -> tuple[int | None, int | None, list[str] | None]:
    raw_start = body.get("start_line")
    if raw_start is None and "start_line" in qs:
        raw_start = qs["start_line"][0]
    start_line = _parse_int_arg(raw_start, "start_line") if raw_start is not None else None

    raw_end = body.get("end_line")
    if raw_end is None and "end_line" in qs:
        raw_end = qs["end_line"][0]
    end_line = _parse_int_arg(raw_end, "end_line") if raw_end is not None else None

    raw_sevs = body.get("severities")
    severities: list[str] | None
    if raw_sevs is not None:
        if isinstance(raw_sevs, (str, bytes)) or not isinstance(raw_sevs, Sequence):
            raise ApiError(400, "invalid_request", "severities must be a list of severity names")
        severities = list(raw_sevs)
    elif "severities" in qs or "severity" in qs:
        qs_vals = [*(qs.get("severities") or ()), *(qs.get("severity") or ())]
        severities = [part.strip() for item in qs_vals for part in item.split(",") if part.strip()]
    else:
        severities = None

    validate_diagnostic_filters(start_line=start_line, end_line=end_line, severities=severities)
    return start_line, end_line, severities


def _client_disconnected(sock: socket.socket | None) -> bool:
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


class _ThreadingUnixHTTPServer(socketserver.ThreadingMixIn, socketserver.UnixStreamServer):
    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = 64

    def __init__(self, socket_path: Path, engine: CompileServerEngine) -> None:
        self.engine = engine
        socket_path.parent.mkdir(parents=True, exist_ok=True)
        os.chmod(socket_path.parent, 0o700)
        socket_path.unlink(missing_ok=True)
        super().__init__(str(socket_path), _CompileRequestHandler)
        os.chmod(socket_path, 0o600)


class _CompileRequestHandler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    timeout = 300.0

    def address_string(self) -> str:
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
        self.wfile.write(body)

    def _read_json_body(self) -> dict[str, Any]:
        raw_len = self.headers.get("Content-Length")
        if not raw_len:
            return {}
        try:
            length = int(raw_len)
        except ValueError as exc:
            raise ApiError(400, "invalid_request", "invalid Content-Length header") from exc
        if length < 0:
            raise ApiError(400, "invalid_request", "negative Content-Length")
        raw = self.rfile.read(length) if length else b""
        if not raw:
            return {}
        try:
            obj = json.loads(raw.decode("utf-8"))
        except Exception as exc:
            raise ApiError(400, "invalid_request", f"invalid JSON body: {exc}") from exc
        if not isinstance(obj, dict):
            raise ApiError(400, "invalid_request", "request body must be a JSON object")
        return obj

    def _dispatch(self, method: str) -> None:
        server: _ThreadingUnixHTTPServer = self.server  # type: ignore[assignment]
        engine = server.engine
        parsed = urlparse(self.path)
        parts = [unquote(p) for p in parsed.path.strip("/").split("/") if p]
        qs = parse_qs(parsed.query)
        t0 = time.monotonic()
        trace_ws: str | None = parts[2] if len(parts) >= 3 and parts[:2] == ["v1", "workspaces"] else None
        trace_action: str = parts[3] if len(parts) == 4 and parts[:2] == ["v1", "workspaces"] else "/".join(parts[1:])
        trace_meta: dict[str, Any] = {}
        resp_status = 500
        resp_ok = False
        resp_err_code: str | None = None

        def _record_trace() -> None:
            if engine.trace_enabled and not (
                method == "GET"
                and (parts in (["v1", "health"], ["v1", "status"]) or (len(parts) == 3 and parts[:2] == ["v1", "builds"]))
            ):
                engine.record_http_trace(
                    method=method,
                    path=parsed.path,
                    workspace_id=trace_ws,
                    action=trace_action,
                    status=resp_status,
                    ok=resp_ok,
                    error_code=resp_err_code,
                    duration_ms=round((time.monotonic() - t0) * 1000.0, 2),
                    meta=trace_meta,
                )

        def _reply(status: int, payload: Mapping[str, Any]) -> None:
            nonlocal resp_status, resp_ok, resp_err_code
            resp_status = status
            resp_ok = bool(payload.get("ok", status < 400))
            err = payload.get("error")
            if isinstance(err, Mapping):
                resp_err_code = str(err.get("code"))
            _record_trace()
            try:
                self._send_json(status, payload)
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                self.close_connection = True

        cancel_check = lambda: _client_disconnected(self.connection)

        try:
            if method == "GET" and parts in (["v1", "health"], ["v1", "status"]):
                _reply(200, engine.health().to_dict())
                return
            if method == "GET" and parts == ["v1", "layers"]:
                _reply(200, {"ok": True, "layers": engine.layers()})
                return
            if method == "GET" and parts == ["v1", "workspaces"]:
                _reply(200, {"ok": True, "workspaces": [w.to_dict() for w in engine.list_workspaces()]})
                return
            if method == "POST" and parts == ["v1", "blobs"]:
                body = self._read_json_body()
                if "blobs" not in body:
                    raise ApiError(400, "invalid_request", "missing required field 'blobs'")
                res_blobs = engine.store_blobs(body["blobs"])
                trace_meta = {"stored": res_blobs["stored"], "bytes": res_blobs["bytes"]}
                _reply(200, res_blobs)
                return
            if method == "POST" and parts == ["v1", "environments", "ensure"]:
                body = self._read_json_body()
                if "toolchain" not in body:
                    raise ApiError(400, "invalid_request", "missing required field 'toolchain'")
                res_env = engine.ensure_environment(
                    toolchain=str(body["toolchain"]),
                    packages=body.get("packages") or (),
                    name=body.get("name"),
                    force=bool(body.get("force", False)),
                    fetch_mathlib_cache=bool(body.get("fetch_mathlib_cache", True)),
                )
                trace_meta = {
                    "toolchain": str(body["toolchain"]),
                    "reused": bool(res_env.get("reused", False)),
                    "layer": (res_env.get("layer") or {}).get("name"),
                }
                _reply(200 if res_env.get("reused") else 201, res_env)
                return
            if method == "POST" and parts == ["v1", "ephemeral", "check"]:
                body = self._read_json_body()
                for req_key in ("base_layer", "content"):
                    if req_key not in body:
                        raise ApiError(400, "invalid_request", f"missing required field {req_key!r}")
                start_line, end_line, severities = _parse_check_filters(body, qs)
                req_layer = str(body["base_layer"])
                req_tc = str(body["toolchain"]) if body.get("toolchain") is not None else None
                req_file = str(body.get("file") or "Scratch.lean")
                trace_meta = {"base_layer": req_layer, "file": req_file}
                t_check = time.monotonic()
                layer, res = engine.check_ephemeral(
                    req_layer,
                    str(body["content"]),
                    toolchain=req_tc,
                    file_name=req_file,
                    timeout_s=float(body.get("timeout_s", 120.0)),
                    busy_wait_s=body.get("busy_wait_s"),
                    cancel_check=cancel_check,
                )
                trace_meta["toolchain"] = layer.toolchain
                trace_meta["recovered"] = res.recovered
                payload = summarize_check_results(
                    [res],
                    elapsed_s=time.monotonic() - t_check,
                    start_line=start_line,
                    end_line=end_line,
                    severities=severities,
                )
                payload["base_layer"] = layer.name
                payload["toolchain"] = layer.toolchain
                payload["file"] = res.file
                _reply(200, payload)
                return
            if method == "POST" and parts == ["v1", "ephemeral", "goal"]:
                body = self._read_json_body()
                for req_key in ("base_layer", "content", "line", "col"):
                    if req_key not in body:
                        raise ApiError(400, "invalid_request", f"missing required field {req_key!r}")
                req_layer = str(body["base_layer"])
                req_tc = str(body["toolchain"]) if body.get("toolchain") is not None else None
                req_file = str(body.get("file") or "Scratch.lean")
                req_line = int(body["line"])
                req_col = int(body["col"])
                trace_meta = {"base_layer": req_layer, "file": req_file, "line": req_line, "col": req_col}
                t_goal = time.monotonic()
                layer, goals = engine.query_goal_ephemeral(
                    req_layer,
                    str(body["content"]),
                    req_line,
                    req_col,
                    toolchain=req_tc,
                    file_name=req_file,
                    timeout_s=float(body.get("timeout_s", 30.0)),
                    busy_wait_s=body.get("busy_wait_s"),
                    cancel_check=cancel_check,
                )
                trace_meta["toolchain"] = layer.toolchain
                _reply(
                    200,
                    {
                        "ok": True,
                        "base_layer": layer.name,
                        "toolchain": layer.toolchain,
                        "file": req_file,
                        "line": req_line,
                        "col": req_col,
                        "goals": goals,
                        "goal_count": len(goals),
                        "elapsed_ms": round((time.monotonic() - t_goal) * 1000.0, 2),
                    },
                )
                return
            if method == "POST" and parts == ["v1", "work", "close"]:
                body = self._read_json_body()
                raw_ws = body.get("workspace_id")
                if not isinstance(raw_ws, str) or not raw_ws.strip():
                    raise ApiError(400, "invalid_request", "missing required field 'workspace_id'")
                ws_id = raw_ws.strip()
                trace_ws = ws_id
                _reply(200, engine.delete_workspace(ws_id))
                return
            if method == "POST" and parts == ["v1", "admin", "drain"]:
                _reply(200, engine.drain())
                return
            if method == "POST" and parts == ["v1", "admin", "shutdown"]:
                _reply(200, {"ok": True, "shutting_down": True})
                threading.Thread(target=engine.shutdown, daemon=True).start()
                return

            if len(parts) == 4 and parts[:2] == ["v1", "workspaces"]:
                ws_id, action = parts[2], parts[3]
                body = self._read_json_body()
                if method == "POST" and action == "sync":
                    for req_key in ("toolchain", "base_layer"):
                        if req_key not in body:
                            raise ApiError(400, "invalid_request", f"missing required field {req_key!r}")
                    has_manifest = "manifest" in body and body["manifest"] is not None
                    has_base_sha = "base_manifest_sha256" in body and body["base_manifest_sha256"] is not None
                    if not has_manifest and not has_base_sha:
                        raise ApiError(
                            400,
                            "invalid_request",
                            "missing required field 'manifest' (or 'base_manifest_sha256' for delta sync)",
                        )
                    allow_overlay = bool(body.get("allow_metadata_overlay", False))
                    res = engine.sync_workspace(
                        ws_id,
                        toolchain=str(body["toolchain"]),
                        base_layer=str(body["base_layer"]),
                        manifest=body.get("manifest"),
                        base_manifest_sha256=body.get("base_manifest_sha256"),
                        delta_manifest=body.get("delta_manifest"),
                        deleted_files=body.get("deleted_files") or (),
                        blobs=body.get("blobs"),
                        keep_dirs=body.get("keep_dirs") or (),
                        busy_wait_s=body.get("busy_wait_s"),
                        cancel_active_builds=bool(body.get("cancel_active_builds", False)),
                        allow_metadata_overlay=allow_overlay,
                    )
                    if res.applied:
                        trace_meta = {
                            "toolchain": str(body["toolchain"]),
                            "base_layer": str(body["base_layer"]),
                            "manifest_sha256": res.manifest_sha256,
                            "delta_applied": res.delta_applied,
                            "allow_metadata_overlay": allow_overlay,
                            "keep_dirs": list(body.get("keep_dirs") or ()),
                            "written_count": len(res.written),
                            "written": list(res.written[:50]),
                            "deleted_count": len(res.deleted),
                            "deleted": list(res.deleted[:50]),
                            "materialized_imports": list(res.materialized_imports),
                        }
                        if res.delta_applied:
                            delta_obj = dict(body.get("delta_manifest") or {})
                            deleted_obj = list(body.get("deleted_files") or ())
                            trace_meta["base_manifest_sha256"] = str(body.get("base_manifest_sha256", ""))
                            trace_meta["delta_count"] = len(delta_obj)
                            trace_meta["deleted_files"] = deleted_obj
                            if len(delta_obj) <= TRACE_INLINE_MANIFEST_MAX_FILES:
                                trace_meta["delta_manifest"] = delta_obj
                            else:
                                dbytes = json.dumps(delta_obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
                                dsha = sha256_bytes(dbytes)
                                engine.save_trace_blob(dsha, dbytes)
                                trace_meta["delta_manifest_blob_sha256"] = dsha
                        else:
                            manifest_obj = body["manifest"]
                            trace_meta["file_count"] = len(manifest_obj)
                            if len(manifest_obj) <= TRACE_INLINE_MANIFEST_MAX_FILES:
                                trace_meta["manifest"] = dict(manifest_obj)
                            else:
                                mbytes = json.dumps(manifest_obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
                                msha = sha256_bytes(mbytes)
                                engine.save_trace_blob(msha, mbytes)
                                trace_meta["manifest_blob_sha256"] = msha
                    else:
                        trace_meta = {"applied": False, "need_blobs": len(res.need_blobs)}
                    _reply(200, res.to_dict())
                    return
                if method == "POST" and action == "analyze":
                    analysis = engine.analyze_workspace(
                        ws_id,
                        files=body.get("files"),
                        busy_wait_s=body.get("busy_wait_s"),
                    )
                    trace_meta = {
                        "files": list(analysis.files),
                        "ready_count": analysis.ready_count,
                        "missing_local_count": len(analysis.missing_local),
                        "missing_upstream_count": len(analysis.missing_upstream),
                        "cold_local_closure": analysis.cold_local_closure,
                        "interface_warnings_count": len(analysis.interface_warnings),
                    }
                    _reply(200, analysis.to_dict())
                    return
                if method == "POST" and action == "promote-layer":
                    promoted = engine.promote_workspace_layer(
                        ws_id,
                        name=body.get("name"),
                        busy_wait_s=body.get("busy_wait_s"),
                    )
                    trace_meta = {"layer": (promoted.get("layer") or {}).get("name")}
                    _reply(201, promoted)
                    return
                if method == "POST" and action == "materialize":
                    res_mat = engine.materialize_workspace_imports(
                        ws_id,
                        modules=body.get("modules"),
                        busy_wait_s=body.get("busy_wait_s"),
                    )
                    trace_meta = {"materialized_imports": res_mat["materialized_imports"]}
                    _reply(200, res_mat)
                    return
                if method == "POST" and action == "check":
                    start_line, end_line, severities = _parse_check_filters(body, qs)
                    req_files = list(body.get("files") or ())
                    trace_meta = {"files": req_files}
                    t_check = time.monotonic()
                    results = engine.check_files(
                        ws_id,
                        req_files,
                        timeout_s=float(body.get("timeout_s", 120.0)),
                        busy_wait_s=body.get("busy_wait_s"),
                        cancel_check=cancel_check,
                    )
                    trace_meta["recovered"] = any(r.recovered for r in results)
                    # `elapsed_ms` is handler wall time (matching `/goal`); `lsp_elapsed_ms`
                    # is summed per-file LSP time. Top-level `diagnostics` duplicates
                    # `results[].diagnostics` as a flat convenience view.
                    _reply(
                        200,
                        summarize_check_results(
                            results,
                            elapsed_s=time.monotonic() - t_check,
                            start_line=start_line,
                            end_line=end_line,
                            severities=severities,
                        ),
                    )
                    return
                if method == "POST" and action == "goal":
                    for req_key in ("file", "line"):
                        if req_key not in body:
                            raise ApiError(400, "invalid_request", f"missing required field {req_key!r}")
                    req_file = str(body["file"])
                    req_line = _parse_int_arg(body["line"], "line")
                    raw_col = body.get("col")
                    if raw_col is None:
                        trace_meta = {"file": req_file, "line": req_line}
                        t_goal = time.monotonic()
                        line_goals = engine.query_goal_for_line(
                            ws_id,
                            req_file,
                            req_line,
                            timeout_s=float(body.get("timeout_s", 30.0)),
                            busy_wait_s=body.get("busy_wait_s"),
                            cancel_check=cancel_check,
                        )
                        _reply(
                            200,
                            {
                                "ok": True,
                                "file": req_file,
                                "line": req_line,
                                "goals_before": line_goals["before"],
                                "goals_after": line_goals["after"],
                                "elapsed_ms": round((time.monotonic() - t_goal) * 1000.0, 2),
                            },
                        )
                        return
                    req_col = _parse_int_arg(raw_col, "col")
                    trace_meta = {"file": req_file, "line": req_line, "col": req_col}
                    t_goal = time.monotonic()
                    goals = engine.query_goal(
                        ws_id,
                        req_file,
                        req_line,
                        req_col,
                        timeout_s=float(body.get("timeout_s", 30.0)),
                        busy_wait_s=body.get("busy_wait_s"),
                        cancel_check=cancel_check,
                    )
                    _reply(
                        200,
                        {
                            "ok": True,
                            "file": req_file,
                            "line": req_line,
                            "col": req_col,
                            "goals": goals,
                            "goal_count": len(goals),
                            "elapsed_ms": round((time.monotonic() - t_goal) * 1000.0, 2),
                        },
                    )
                    return
                if method == "POST" and action == "term-goal":
                    for req_key in ("file", "line", "col"):
                        if req_key not in body:
                            raise ApiError(400, "invalid_request", f"missing required field {req_key!r}")
                    req_file = str(body["file"])
                    req_line = _parse_int_arg(body["line"], "line")
                    req_col = _parse_int_arg(body["col"], "col")
                    trace_meta = {"file": req_file, "line": req_line, "col": req_col}
                    t_op = time.monotonic()
                    goal_str = engine.query_term_goal(
                        ws_id,
                        req_file,
                        req_line,
                        req_col,
                        timeout_s=float(body.get("timeout_s", 30.0)),
                        busy_wait_s=body.get("busy_wait_s"),
                        cancel_check=cancel_check,
                    )
                    _reply(
                        200,
                        {
                            "ok": True,
                            "file": req_file,
                            "line": req_line,
                            "col": req_col,
                            "goal": goal_str,
                            "elapsed_ms": round((time.monotonic() - t_op) * 1000.0, 2),
                        },
                    )
                    return
                if method == "POST" and action == "hover":
                    for req_key in ("file", "line", "col"):
                        if req_key not in body:
                            raise ApiError(400, "invalid_request", f"missing required field {req_key!r}")
                    req_file = str(body["file"])
                    req_line = _parse_int_arg(body["line"], "line")
                    req_col = _parse_int_arg(body["col"], "col")
                    trace_meta = {"file": req_file, "line": req_line, "col": req_col}
                    t_op = time.monotonic()
                    contents = engine.query_hover(
                        ws_id,
                        req_file,
                        req_line,
                        req_col,
                        timeout_s=float(body.get("timeout_s", 30.0)),
                        busy_wait_s=body.get("busy_wait_s"),
                        cancel_check=cancel_check,
                    )
                    _reply(
                        200,
                        {
                            "ok": True,
                            "file": req_file,
                            "line": req_line,
                            "col": req_col,
                            "contents": contents,
                            "elapsed_ms": round((time.monotonic() - t_op) * 1000.0, 2),
                        },
                    )
                    return
                if method == "POST" and action == "outline":
                    if "file" not in body:
                        raise ApiError(400, "invalid_request", "missing required field 'file'")
                    req_file = str(body["file"])
                    trace_meta = {"file": req_file}
                    t_op = time.monotonic()
                    symbols = engine.query_outline(
                        ws_id,
                        req_file,
                        timeout_s=float(body.get("timeout_s", 30.0)),
                        busy_wait_s=body.get("busy_wait_s"),
                        cancel_check=cancel_check,
                    )
                    _reply(
                        200,
                        {
                            "ok": True,
                            "file": req_file,
                            "symbols": symbols,
                            "symbol_count": len(symbols),
                            "elapsed_ms": round((time.monotonic() - t_op) * 1000.0, 2),
                        },
                    )
                    return
                if method == "POST" and action == "definition":
                    for req_key in ("file", "line", "col"):
                        if req_key not in body:
                            raise ApiError(400, "invalid_request", f"missing required field {req_key!r}")
                    req_file = str(body["file"])
                    req_line = _parse_int_arg(body["line"], "line")
                    req_col = _parse_int_arg(body["col"], "col")
                    trace_meta = {"file": req_file, "line": req_line, "col": req_col}
                    t_op = time.monotonic()
                    locations = engine.query_definition(
                        ws_id,
                        req_file,
                        req_line,
                        req_col,
                        timeout_s=float(body.get("timeout_s", 30.0)),
                        busy_wait_s=body.get("busy_wait_s"),
                        cancel_check=cancel_check,
                    )
                    _reply(
                        200,
                        {
                            "ok": True,
                            "file": req_file,
                            "line": req_line,
                            "col": req_col,
                            "locations": locations,
                            "elapsed_ms": round((time.monotonic() - t_op) * 1000.0, 2),
                        },
                    )
                    return
                if method == "POST" and action == "code-actions":
                    for req_key in ("file", "line", "col"):
                        if req_key not in body:
                            raise ApiError(400, "invalid_request", f"missing required field {req_key!r}")
                    req_file = str(body["file"])
                    req_line = _parse_int_arg(body["line"], "line")
                    req_col = _parse_int_arg(body["col"], "col")
                    req_end_line = _parse_int_arg(body["end_line"], "end_line") if body.get("end_line") is not None else None
                    req_end_col = _parse_int_arg(body["end_col"], "end_col") if body.get("end_col") is not None else None
                    trace_meta = {"file": req_file, "line": req_line, "col": req_col}
                    t_op = time.monotonic()
                    actions = engine.query_code_actions(
                        ws_id,
                        req_file,
                        req_line,
                        req_col,
                        end_line=req_end_line,
                        end_col=req_end_col,
                        timeout_s=float(body.get("timeout_s", 30.0)),
                        busy_wait_s=body.get("busy_wait_s"),
                        cancel_check=cancel_check,
                    )
                    _reply(
                        200,
                        {
                            "ok": True,
                            "file": req_file,
                            "line": req_line,
                            "col": req_col,
                            "actions": actions,
                            "elapsed_ms": round((time.monotonic() - t_op) * 1000.0, 2),
                        },
                    )
                    return
                if method == "POST" and action == "builds":
                    info = engine.submit_build(
                        ws_id,
                        targets=body.get("targets") or (),
                        argv=body.get("argv"),
                        old=bool(body.get("old", True)),
                        timeout_s=body.get("timeout_s"),
                        supersede=bool(body.get("supersede", False)),
                    )
                    trace_meta = {
                        "build_id": info.build_id,
                        "targets": list(info.targets),
                        "argv": list(info.argv),
                        "old": bool(body.get("old", True)),
                        "supersede": bool(body.get("supersede", False)),
                    }
                    _reply(202, info.to_dict())
                    return

            if method == "DELETE" and len(parts) == 3 and parts[:2] == ["v1", "workspaces"]:
                _reply(200, engine.delete_workspace(parts[2]))
                return

            if len(parts) == 3 and parts[:2] == ["v1", "builds"]:
                build_id = parts[2]
                trace_meta = {"build_id": build_id}
                if method == "GET":
                    offset = int(qs.get("offset", ["0"])[0])
                    max_bytes = int(qs.get("max_bytes", ["65536"])[0])
                    _reply(200, engine.get_build(build_id, log_offset=offset, max_log_bytes=max_bytes))
                    return
                if method == "DELETE":
                    _reply(200, engine.cancel_build(build_id).to_dict())
                    return

            raise ApiError(404, "not_found", f"unknown endpoint: {method} {parsed.path}")
        except LspCancelledError as exc:
            _reply(499, ApiError(499, "client_disconnected", str(exc), retryable=True).to_dict())
        except ApiError as exc:
            _reply(exc.status, exc.to_dict())
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            self.close_connection = True
        except (ValidationError, ValueError, TypeError) as exc:
            _reply(400, ApiError(400, "invalid_request", str(exc)).to_dict())
        except Exception as exc:
            _reply(500, ApiError(500, "internal_error", f"{type(exc).__name__}: {exc}").to_dict())

    def do_GET(self) -> None:
        self._dispatch("GET")

    def do_POST(self) -> None:
        self._dispatch("POST")

    def do_DELETE(self) -> None:
        self._dispatch("DELETE")


def write_ready_metadata(config: ServerConfig, engine: CompileServerEngine) -> Path | None:
    """Atomically write a zero-secret `0600` `.ready.json` discovery file (no tokens/credentials)."""
    if config.ready_file is None:
        return None
    payload = {
        "schema": 1,
        "job_id": config.job_id,
        "host": engine.health().host,
        "socket_path": str(config.socket_path),
        "started_utc": engine.started_utc,
        "walltime_s": config.walltime_s,
        "cpus": len(engine.lsp_cpu_slice) + sum(len(s) for s in engine.build_cpu_slices),
        "mem_gb": config.mem_gb,
        "toolchains": engine.registered_toolchains(),
        "layers": engine.layers(),
    }
    tmp = config.work_root / f".ready-{uuid.uuid4().hex[:8]}.json"
    try:
        tmp.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        os.chmod(tmp, 0o600)
        published = atomic_publish_file(tmp, config.ready_file)
        os.chmod(published, 0o600)
        return published
    finally:
        tmp.unlink(missing_ok=True)


def _pointer_matches_owner(pointer_file: Path, *, job_id: str, socket_path: str) -> bool:
    """Return True if `pointer_file` currently points to `(job_id, socket_path)`."""
    try:
        data = json.loads(pointer_file.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return False
    if not isinstance(data, dict):
        return False
    return data.get("job_id") == job_id and data.get("socket_path") == socket_path


def write_pointer_metadata(
    config: ServerConfig,
    engine: CompileServerEngine,
    *,
    state: str = "ready",
    only_if_owner: bool = False,
) -> Path | None:
    """Atomically write a zero-secret `0600` active-server pointer file.

    When `only_if_owner=True` (used on drain/shutdown), the file is updated only if its
    current `job_id` and `socket_path` match this server so an exiting server never
    clobbers a newer replacement server's pointer.
    """
    if config.pointer_file is None:
        return None
    sock_str = str(config.socket_path)
    if only_if_owner and not _pointer_matches_owner(
        config.pointer_file, job_id=config.job_id, socket_path=sock_str
    ):
        return None
    payload = {
        "schema": 1,
        "state": state,
        "job_id": config.job_id,
        "host": engine.health().host,
        "socket_path": sock_str,
        "started_utc": engine.started_utc,
        "walltime_s": config.walltime_s,
        "layers": engine.layers(),
        "toolchains": engine.registered_toolchains(),
    }
    tmp = config.work_root / f".pointer-{uuid.uuid4().hex[:8]}.json"
    try:
        tmp.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        os.chmod(tmp, 0o600)
        published = atomic_publish_file(tmp, config.pointer_file)
        os.chmod(published, 0o600)
        return published
    finally:
        tmp.unlink(missing_ok=True)


class CompileHttpServer:
    """Lifecycle wrapper combining `CompileServerEngine`, Unix-socket HTTP server, and discovery files."""

    def __init__(
        self,
        config: ServerConfig,
        *,
        memory_reader: Callable[[], int] | None = None,
        limits_reader: Callable[[], HostResourceLimits] | None = None,
        session_pss_reader: Callable[[str, LeanLspSession], int] | None = None,
        env_builder: Callable[[Path, str, Sequence[Mapping[str, str]], Path, bool], None] | None = None,
        on_shutdown: Callable[[], None] | None = None,
    ) -> None:
        self.config = config
        self._httpd: _ThreadingUnixHTTPServer | None = None
        self._user_on_shutdown = on_shutdown
        self._pointer_lock = threading.Lock()
        self._pointer_stopped = False
        self.engine = CompileServerEngine(
            config,
            memory_reader=memory_reader,
            limits_reader=limits_reader,
            session_pss_reader=session_pss_reader,
            env_builder=env_builder,
            on_drain=self._on_engine_drain,
            on_shutdown=self._on_engine_shutdown,
        )
        self._httpd = _ThreadingUnixHTTPServer(config.socket_path, self.engine)
        self._ready_published = write_ready_metadata(config, self.engine)
        self._pointer_published = write_pointer_metadata(config, self.engine, state="ready")

    def _on_engine_drain(self) -> None:
        with self._pointer_lock:
            if self._pointer_stopped:
                return
            with contextlib.suppress(Exception):
                write_pointer_metadata(self.config, self.engine, state="draining", only_if_owner=True)

    def _mark_pointer_stopped(self) -> None:
        with self._pointer_lock:
            if self._pointer_stopped:
                return
            self._pointer_stopped = True
            with contextlib.suppress(Exception):
                write_pointer_metadata(self.config, self.engine, state="stopped", only_if_owner=True)

    def _on_engine_shutdown(self) -> None:
        self._mark_pointer_stopped()
        if self._user_on_shutdown is not None:
            self._user_on_shutdown()
        else:
            self._request_http_shutdown()

    def _request_http_shutdown(self) -> None:
        httpd = self._httpd
        if httpd is not None:
            threading.Thread(target=httpd.shutdown, daemon=True).start()

    def serve_forever(self) -> None:
        assert self._httpd is not None
        prev_term = None
        prev_int = None
        if threading.current_thread() is threading.main_thread():
            prev_term = signal.signal(signal.SIGTERM, lambda *_: self.engine.shutdown())
            prev_int = signal.signal(signal.SIGINT, lambda *_: self.engine.shutdown())
        try:
            self._httpd.serve_forever(poll_interval=0.2)
        finally:
            if prev_term is not None:
                signal.signal(signal.SIGTERM, prev_term)
            if prev_int is not None:
                signal.signal(signal.SIGINT, prev_int)
            self.close()

    def close(self) -> None:
        self._mark_pointer_stopped()
        self.engine.shutdown()
        if self._httpd is not None:
            with contextlib.suppress(Exception):
                self._httpd.shutdown()
            with contextlib.suppress(Exception):
                self._httpd.server_close()
            self._httpd = None
        self.config.socket_path.unlink(missing_ok=True)
        if self.config.ready_file is not None:
            self.config.ready_file.unlink(missing_ok=True)
