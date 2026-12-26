"""HTTP/1.1 Unix-socket wire transport and `.ready.json` lifecycle wrapper for `CompileServerEngine`.

Separates the HTTP/1.1 Unix-socket request handler (`_ThreadingUnixHTTPServer`,
`_CompileRequestHandler`, `CompileHttpServer`, `write_ready_metadata`) from the core state
machine in `server.py`. See `ARCHITECTURE.md` §4.
"""

from __future__ import annotations

import contextlib
from dataclasses import dataclass, field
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

from .lsp import LeanLspSession, LspCancelledError, summarize_check_results
from .runtime import HostResourceLimits
from .scratch import atomic_publish_file
from .server import TRACE_INLINE_MANIFEST_MAX_FILES, CompileServerEngine, ServerConfig
from .store import ApiError, LayerSpec, sha256_bytes
from .validation import ValidationError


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
        return sock.recv(1, flags) == b""
    except (BlockingIOError, InterruptedError):
        return False
    except OSError as exc:
        return exc.errno not in (errno.EAGAIN, errno.EWOULDBLOCK, errno.EINTR)


def _require_fields(body: Mapping[str, Any], *keys: str) -> None:
    """Raise 400 `invalid_request` if any required key is missing from `body`."""
    for req_key in keys:
        if req_key not in body:
            raise ApiError(400, "invalid_request", f"missing required field {req_key!r}")


def _parse_int_arg(value: Any, field_name: str) -> int:
    if isinstance(value, bool):
        raise ApiError(400, "invalid_request", f"{field_name} must be an integer, got boolean")
    try:
        return int(value)
    except (TypeError, ValueError) as exc:
        raise ApiError(400, "invalid_request", f"invalid integer for {field_name}: {value!r}") from exc


def _attach_trace_mapping(
    engine: CompileServerEngine,
    meta: dict[str, Any],
    inline_key: str,
    blob_key: str,
    mapping: Mapping[str, Any],
) -> None:
    if len(mapping) <= TRACE_INLINE_MANIFEST_MAX_FILES:
        meta[inline_key] = dict(mapping)
    else:
        raw = json.dumps(mapping, sort_keys=True, separators=(",", ":")).encode("utf-8")
        sha = sha256_bytes(raw)
        engine.save_trace_blob(sha, raw)
        meta[blob_key] = sha


def _goal_payload(
    file_name: str,
    line: int,
    col: int | None,
    goals: list[str] | Mapping[str, list[str]],
    started_mono: float,
    *,
    layer: LayerSpec | None = None,
) -> dict[str, Any]:
    payload: dict[str, Any] = {"ok": True}
    if layer is not None:
        payload["base_layer"] = layer.name
        payload["toolchain"] = layer.toolchain
    if col is None:
        assert isinstance(goals, Mapping)
        payload.update(
            {
                "file": file_name,
                "line": line,
                "goals_before": goals["before"],
                "goals_after": goals["after"],
                "elapsed_ms": round((time.monotonic() - started_mono) * 1000.0, 2),
            }
        )
    else:
        assert isinstance(goals, list)
        payload.update(
            {
                "file": file_name,
                "line": line,
                "col": col,
                "goals": goals,
                "goal_count": len(goals),
                "elapsed_ms": round((time.monotonic() - started_mono) * 1000.0, 2),
            }
        )
    return payload


@dataclass
class _RequestContext:
    engine: CompileServerEngine
    qs: dict[str, list[str]]
    trace_ws: str | None
    trace_meta: dict[str, Any] = field(default_factory=dict)
    cancel_check: Callable[[], bool] = lambda: False
    after_reply: Callable[[], None] | None = None


class _ThreadingUnixHTTPServer(socketserver.ThreadingMixIn, socketserver.UnixStreamServer):
    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = 128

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

    def _handle_health(self, ctx: _RequestContext) -> tuple[int, Mapping[str, Any]]:
        return 200, ctx.engine.health().to_dict()

    def _handle_layers(self, ctx: _RequestContext) -> tuple[int, Mapping[str, Any]]:
        return 200, {"ok": True, "layers": ctx.engine.layers()}

    def _handle_layer_export(
        self, ctx: _RequestContext, layer_name: str, body: dict[str, Any]
    ) -> tuple[int, Mapping[str, Any]]:
        req_tc = str(body["toolchain"]) if body.get("toolchain") is not None else None
        req_dir = Path(str(body["export_dir"])) if body.get("export_dir") is not None else None
        exported = ctx.engine.export_promoted_layer(layer_name, toolchain=req_tc, export_dir=req_dir)
        ctx.trace_meta = {"layer": layer_name, "toolchain": exported.get("toolchain")}
        return 200, exported

    def _handle_list_workspaces(self, ctx: _RequestContext) -> tuple[int, Mapping[str, Any]]:
        return 200, {"ok": True, "workspaces": [w.to_dict() for w in ctx.engine.list_workspaces()]}

    def _handle_store_blobs(self, ctx: _RequestContext) -> tuple[int, Mapping[str, Any]]:
        body = self._read_json_body()
        _require_fields(body, "blobs")
        res_blobs = ctx.engine.store_blobs(body["blobs"])
        ctx.trace_meta = {"stored": res_blobs["stored"], "bytes": res_blobs["bytes"]}
        return 200, res_blobs

    def _handle_ensure_environment(self, ctx: _RequestContext) -> tuple[int, Mapping[str, Any]]:
        body = self._read_json_body()
        _require_fields(body, "toolchain")
        res_env = ctx.engine.ensure_environment(
            toolchain=str(body["toolchain"]),
            packages=body.get("packages") or (),
            name=body.get("name"),
            force=bool(body.get("force", False)),
            fetch_mathlib_cache=bool(body.get("fetch_mathlib_cache", True)),
        )
        ctx.trace_meta = {
            "toolchain": str(body["toolchain"]),
            "reused": bool(res_env.get("reused", False)),
            "layer": (res_env.get("layer") or {}).get("name"),
        }
        return (200 if res_env.get("reused") else 201), res_env

    def _handle_ephemeral_check(self, ctx: _RequestContext) -> tuple[int, Mapping[str, Any]]:
        body = self._read_json_body()
        _require_fields(body, "base_layer", "content")
        req_layer = str(body["base_layer"])
        req_tc = str(body["toolchain"]) if body.get("toolchain") is not None else None
        req_file = str(body.get("file") or "Scratch.lean")
        ctx.trace_meta = {"base_layer": req_layer, "file": req_file}
        t_check = time.monotonic()
        layer, res = ctx.engine.check_ephemeral(
            req_layer, str(body["content"]), toolchain=req_tc, file_name=req_file,
            timeout_s=float(body.get("timeout_s", 120.0)), busy_wait_s=body.get("busy_wait_s"),
            cancel_check=ctx.cancel_check,
        )
        ctx.trace_meta.update({"toolchain": layer.toolchain, "recovered": res.recovered, "cache_hit": res.cache_hit})
        payload = summarize_check_results([res], elapsed_s=time.monotonic() - t_check)
        payload.update({"base_layer": layer.name, "toolchain": layer.toolchain, "file": res.file, "cache_hit": res.cache_hit})
        return 200, payload

    def _handle_ephemeral_goal(self, ctx: _RequestContext) -> tuple[int, Mapping[str, Any]]:
        body = self._read_json_body()
        _require_fields(body, "base_layer", "content", "line")
        req_layer = str(body["base_layer"])
        req_tc = str(body["toolchain"]) if body.get("toolchain") is not None else None
        req_file = str(body.get("file") or "Scratch.lean")
        req_line = _parse_int_arg(body["line"], "line")
        raw_col = body.get("col")
        req_col = _parse_int_arg(raw_col, "col") if raw_col is not None else None
        ctx.trace_meta = {"base_layer": req_layer, "file": req_file, "line": req_line}
        if req_col is not None:
            ctx.trace_meta["col"] = req_col
        t_goal = time.monotonic()
        layer, goals = ctx.engine.query_goal_ephemeral(
            req_layer, str(body["content"]), req_line, req_col, toolchain=req_tc, file_name=req_file,
            timeout_s=float(body.get("timeout_s", 30.0)), busy_wait_s=body.get("busy_wait_s"),
            cancel_check=ctx.cancel_check,
        )
        ctx.trace_meta["toolchain"] = layer.toolchain
        return 200, _goal_payload(req_file, req_line, req_col, goals, t_goal, layer=layer)

    def _handle_work_close(self, ctx: _RequestContext) -> tuple[int, Mapping[str, Any]]:
        body = self._read_json_body()
        raw_ws = body.get("workspace_id")
        if not isinstance(raw_ws, str) or not raw_ws.strip():
            raise ApiError(400, "invalid_request", "missing required field 'workspace_id'")
        ws_id = raw_ws.strip()
        ctx.trace_ws = ws_id
        return 200, ctx.engine.delete_workspace(ws_id)

    def _handle_admin_drain(self, ctx: _RequestContext) -> tuple[int, Mapping[str, Any]]:
        return 200, ctx.engine.drain()

    def _handle_admin_shutdown(self, ctx: _RequestContext) -> tuple[int, Mapping[str, Any]]:
        ctx.after_reply = lambda: threading.Thread(target=ctx.engine.shutdown, daemon=True).start()
        return 200, {"ok": True, "shutting_down": True}

    def _handle_workspace_sync(
        self, ctx: _RequestContext, ws_id: str, body: dict[str, Any]
    ) -> tuple[int, Mapping[str, Any]]:
        _require_fields(body, "toolchain", "base_layer")
        has_manifest = "manifest" in body and body["manifest"] is not None
        has_base_sha = "base_manifest_sha256" in body and body["base_manifest_sha256"] is not None
        if not has_manifest and not has_base_sha:
            raise ApiError(
                400, "invalid_request",
                "missing required field 'manifest' (or 'base_manifest_sha256' for delta sync)",
            )
        allow_overlay = bool(body.get("allow_metadata_overlay", False))
        res = ctx.engine.sync_workspace(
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
            meta: dict[str, Any] = {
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
                meta["base_manifest_sha256"] = str(body.get("base_manifest_sha256", ""))
                meta["delta_count"] = len(delta_obj)
                meta["deleted_files"] = list(body.get("deleted_files") or ())
                _attach_trace_mapping(ctx.engine, meta, "delta_manifest", "delta_manifest_blob_sha256", delta_obj)
            else:
                manifest_obj = body["manifest"]
                meta["file_count"] = len(manifest_obj)
                _attach_trace_mapping(ctx.engine, meta, "manifest", "manifest_blob_sha256", manifest_obj)
            ctx.trace_meta = meta
        else:
            ctx.trace_meta = {"applied": False, "need_blobs": len(res.need_blobs)}
        return 200, res.to_dict()

    def _handle_workspace_analyze(
        self, ctx: _RequestContext, ws_id: str, body: dict[str, Any]
    ) -> tuple[int, Mapping[str, Any]]:
        analysis = ctx.engine.analyze_workspace(ws_id, files=body.get("files"), busy_wait_s=body.get("busy_wait_s"))
        ctx.trace_meta = {
            "files": list(analysis.files),
            "ready_count": analysis.ready_count,
            "missing_local_count": len(analysis.missing_local),
            "missing_upstream_count": len(analysis.missing_upstream),
            "cold_local_closure": analysis.cold_local_closure,
            "interface_warnings_count": len(analysis.interface_warnings),
        }
        return 200, analysis.to_dict()

    def _handle_workspace_promote_layer(
        self, ctx: _RequestContext, ws_id: str, body: dict[str, Any]
    ) -> tuple[int, Mapping[str, Any]]:
        export = bool(body.get("export", False))
        promoted = ctx.engine.promote_workspace_layer(
            ws_id, name=body.get("name"), busy_wait_s=body.get("busy_wait_s"), export=export
        )
        ctx.trace_meta = {"layer": (promoted.get("layer") or {}).get("name"), "export": export}
        return 201, promoted

    def _handle_workspace_axioms(
        self, ctx: _RequestContext, ws_id: str, body: dict[str, Any]
    ) -> tuple[int, Mapping[str, Any]]:
        _require_fields(body, "module", "declarations")
        res_ax = ctx.engine.inspect_axioms(
            ws_id,
            str(body["module"]),
            body["declarations"],
            timeout_s=float(body.get("timeout_s", 60.0)),
            busy_wait_s=body.get("busy_wait_s"),
        )
        ctx.trace_meta = {"module": res_ax["module"], "declaration_count": len(res_ax["declarations"])}
        return 200, res_ax

    def _handle_workspace_materialize(
        self, ctx: _RequestContext, ws_id: str, body: dict[str, Any]
    ) -> tuple[int, Mapping[str, Any]]:
        res_mat = ctx.engine.materialize_workspace_imports(
            ws_id, modules=body.get("modules"), busy_wait_s=body.get("busy_wait_s")
        )
        ctx.trace_meta = {"materialized_imports": res_mat["materialized_imports"]}
        return 200, res_mat

    def _handle_workspace_check(
        self, ctx: _RequestContext, ws_id: str, body: dict[str, Any]
    ) -> tuple[int, Mapping[str, Any]]:
        req_files = list(body.get("files") or ())
        ctx.trace_meta = {"files": req_files}
        t_check = time.monotonic()
        results = ctx.engine.check_files(
            ws_id, req_files, timeout_s=float(body.get("timeout_s", 120.0)),
            busy_wait_s=body.get("busy_wait_s"), cancel_check=ctx.cancel_check,
        )
        ctx.trace_meta["recovered"] = any(r.recovered for r in results)
        # `elapsed_ms` is handler wall time (matching `/goal`); `lsp_elapsed_ms`
        # is summed per-file LSP time. Top-level `diagnostics` duplicates
        # `results[].diagnostics` as a flat convenience view.
        return 200, summarize_check_results(results, elapsed_s=time.monotonic() - t_check)

    def _handle_workspace_goal(
        self, ctx: _RequestContext, ws_id: str, body: dict[str, Any]
    ) -> tuple[int, Mapping[str, Any]]:
        _require_fields(body, "file", "line")
        req_file = str(body["file"])
        req_line = _parse_int_arg(body["line"], "line")
        raw_col = body.get("col")
        req_col = _parse_int_arg(raw_col, "col") if raw_col is not None else None
        ctx.trace_meta = {"file": req_file, "line": req_line}
        if req_col is not None:
            ctx.trace_meta["col"] = req_col
        t_goal = time.monotonic()
        goals = ctx.engine.query_goal(
            ws_id, req_file, req_line, req_col,
            timeout_s=float(body.get("timeout_s", 30.0)), busy_wait_s=body.get("busy_wait_s"),
            cancel_check=ctx.cancel_check,
        )
        return 200, _goal_payload(req_file, req_line, req_col, goals, t_goal)

    def _handle_workspace_builds(
        self, ctx: _RequestContext, ws_id: str, body: dict[str, Any]
    ) -> tuple[int, Mapping[str, Any]]:
        old = bool(body.get("old", True))
        supersede = bool(body.get("supersede", False))
        inv_of = body.get("invalidate_dependents_of")
        info = ctx.engine.submit_build(
            ws_id, targets=body.get("targets") or (), argv=body.get("argv"),
            old=old, timeout_s=body.get("timeout_s"), supersede=supersede,
            invalidate_dependents_of=inv_of,
        )
        ctx.trace_meta = {
            "build_id": info.build_id,
            "targets": list(info.targets),
            "argv": list(info.argv),
            "old": old,
            "supersede": supersede,
        }
        if inv_of is not None:
            ctx.trace_meta["invalidate_dependents_of"] = list(inv_of)
        return 202, info.to_dict()

    def _handle_build_request(
        self, ctx: _RequestContext, method: str, build_id: str
    ) -> tuple[int, Mapping[str, Any]] | None:
        ctx.trace_meta = {"build_id": build_id}
        if method == "GET":
            offset = int(ctx.qs.get("offset", ["0"])[0])
            max_bytes = int(ctx.qs.get("max_bytes", ["65536"])[0])
            return 200, ctx.engine.get_build(build_id, log_offset=offset, max_log_bytes=max_bytes)
        if method == "DELETE":
            return 200, ctx.engine.cancel_build(build_id).to_dict()
        return None

    _STATIC_ROUTES: Mapping[tuple[str, tuple[str, ...]], Callable[..., tuple[int, Mapping[str, Any]]]] = {
        ("GET", ("v1", "health")): _handle_health,
        ("GET", ("v1", "status")): _handle_health,
        ("GET", ("v1", "layers")): _handle_layers,
        ("GET", ("v1", "workspaces")): _handle_list_workspaces,
        ("POST", ("v1", "blobs")): _handle_store_blobs,
        ("POST", ("v1", "environments", "ensure")): _handle_ensure_environment,
        ("POST", ("v1", "ephemeral", "check")): _handle_ephemeral_check,
        ("POST", ("v1", "ephemeral", "goal")): _handle_ephemeral_goal,
        ("POST", ("v1", "work", "close")): _handle_work_close,
        ("POST", ("v1", "admin", "drain")): _handle_admin_drain,
        ("POST", ("v1", "admin", "shutdown")): _handle_admin_shutdown,
    }

    _WORKSPACE_POST_ROUTES: Mapping[str, Callable[..., tuple[int, Mapping[str, Any]]]] = {
        "sync": _handle_workspace_sync,
        "analyze": _handle_workspace_analyze,
        "axioms": _handle_workspace_axioms,
        "promote-layer": _handle_workspace_promote_layer,
        "materialize": _handle_workspace_materialize,
        "check": _handle_workspace_check,
        "goal": _handle_workspace_goal,
        "builds": _handle_workspace_builds,
    }

    def _dispatch(self, method: str) -> None:
        server: _ThreadingUnixHTTPServer = self.server  # type: ignore[assignment]
        engine = server.engine
        parsed = urlparse(self.path)
        parts = [unquote(p) for p in parsed.path.strip("/").split("/") if p]
        t0 = time.monotonic()
        trace_action = parts[3] if len(parts) == 4 and parts[:2] == ["v1", "workspaces"] else "/".join(parts[1:])
        ctx = _RequestContext(
            engine=engine,
            qs=parse_qs(parsed.query),
            trace_ws=parts[2] if len(parts) >= 3 and parts[:2] == ["v1", "workspaces"] else None,
            cancel_check=lambda: _client_disconnected(self.connection),
        )

        def _reply(status: int, payload: Mapping[str, Any]) -> None:
            if engine.trace_enabled and not (
                method == "GET"
                and (parts in (["v1", "health"], ["v1", "status"]) or (len(parts) == 3 and parts[:2] == ["v1", "builds"]))
            ):
                err = payload.get("error")
                engine.record_http_trace(
                    method=method, path=parsed.path, workspace_id=ctx.trace_ws, action=trace_action,
                    status=status, ok=bool(payload.get("ok", status < 400)),
                    error_code=str(err.get("code")) if isinstance(err, Mapping) else None,
                    duration_ms=round((time.monotonic() - t0) * 1000.0, 2), meta=ctx.trace_meta,
                )
            try:
                self._send_json(status, payload)
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                self.close_connection = True

        try:
            static_handler = self._STATIC_ROUTES.get((method, tuple(parts)))
            if static_handler is not None:
                status, payload = static_handler(self, ctx)
            elif method == "POST" and len(parts) == 4 and parts[:2] == ["v1", "layers"] and parts[3] == "export":
                status, payload = self._handle_layer_export(ctx, parts[2], self._read_json_body())
            elif method == "POST" and len(parts) == 4 and parts[:2] == ["v1", "workspaces"] and parts[3] in self._WORKSPACE_POST_ROUTES:
                status, payload = self._WORKSPACE_POST_ROUTES[parts[3]](self, ctx, parts[2], self._read_json_body())
            elif method == "DELETE" and len(parts) == 3 and parts[:2] == ["v1", "layers"]:
                tc_vals = ctx.qs.get("toolchain")
                tc_arg = tc_vals[0] if tc_vals and tc_vals[0] else None
                res_del_layer = engine.delete_layer(parts[2], toolchain=tc_arg)
                ctx.trace_meta = {"layer": parts[2], "toolchain": res_del_layer.get("toolchain")}
                status, payload = 200, res_del_layer
            elif method == "DELETE" and len(parts) == 3 and parts[:2] == ["v1", "workspaces"]:
                status, payload = 200, engine.delete_workspace(parts[2])
            elif len(parts) == 3 and parts[:2] == ["v1", "builds"]:
                res = self._handle_build_request(ctx, method, parts[2])
                if res is None:
                    raise ApiError(404, "not_found", f"unknown endpoint: {method} {parsed.path}")
                status, payload = res
            else:
                raise ApiError(404, "not_found", f"unknown endpoint: {method} {parsed.path}")
            _reply(status, payload)
            if ctx.after_reply is not None:
                ctx.after_reply()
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


def _pointer_matches_owner(
    pointer_file: Path,
    *,
    job_id: str,
    socket_path: str,
    instance_id: str | None = None,
) -> bool:
    """Return True if `pointer_file` currently points to this server instance."""
    try:
        data = json.loads(pointer_file.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return False
    if not isinstance(data, dict):
        return False
    if data.get("job_id") != job_id or data.get("socket_path") != socket_path:
        return False
    file_instance_id = data.get("instance_id")
    if instance_id is not None and file_instance_id is not None:
        return file_instance_id == instance_id
    return True


def write_pointer_metadata(
    config: ServerConfig,
    engine: CompileServerEngine,
    *,
    state: str = "ready",
    only_if_owner: bool = False,
) -> Path | None:
    """Atomically write a zero-secret `0600` active-server pointer file.

    When `only_if_owner=True` (used on drain/shutdown), the file is updated only if its
    current `(job_id, socket_path, instance_id)` match this server so an exiting server
    (including a requeued Slurm job sharing `SLURM_JOB_ID`) never clobbers a newer
    replacement server's pointer.
    """
    if config.pointer_file is None:
        return None
    sock_str = str(config.socket_path)
    if only_if_owner and not _pointer_matches_owner(
        config.pointer_file,
        job_id=config.job_id,
        socket_path=sock_str,
        instance_id=engine.instance_id,
    ):
        return None
    payload = {
        "schema": 1,
        "state": state,
        "job_id": config.job_id,
        "instance_id": engine.instance_id,
        "host": engine.health().host,
        "socket_path": sock_str,
        "started_utc": engine.started_utc,
        "walltime_s": config.walltime_s,
        "layers": engine.layers(),
        "toolchains": engine.registered_toolchains(),
    }
    config.pointer_file.parent.mkdir(parents=True, exist_ok=True)
    tmp = config.pointer_file.parent / f".pointer-{uuid.uuid4().hex[:8]}.json"
    try:
        tmp.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        os.chmod(tmp, 0o600)
        os.replace(tmp, config.pointer_file)
        os.chmod(config.pointer_file, 0o600)
        return config.pointer_file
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
        axioms_runner: Callable[[Path, str, Path, float, tuple[int, ...]], tuple[int, str, str]] | None = None,
        on_shutdown: Callable[[], None] | None = None,
    ) -> None:
        self.config = config
        self._httpd: _ThreadingUnixHTTPServer | None = None
        self._serving = False
        self._user_on_shutdown = on_shutdown
        self._pointer_lock = threading.Lock()
        self._pointer_stopped = False
        self.engine = CompileServerEngine(
            config,
            memory_reader=memory_reader,
            limits_reader=limits_reader,
            session_pss_reader=session_pss_reader,
            env_builder=env_builder,
            axioms_runner=axioms_runner,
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
        if httpd is not None and self._serving:
            threading.Thread(target=httpd.shutdown, daemon=True).start()

    def serve_forever(self) -> None:
        assert self._httpd is not None
        prev_term = None
        prev_int = None
        wake_r: int | None = None
        wake_w: int | None = None
        stop_sig_watcher: threading.Event | None = None
        sig_thread: threading.Thread | None = None
        if threading.current_thread() is threading.main_thread():
            wake_r, wake_w = os.pipe()
            os.set_blocking(wake_w, False)
            stop_sig_watcher = threading.Event()

            def _signal_watcher() -> None:
                assert wake_r is not None and stop_sig_watcher is not None
                try:
                    while not stop_sig_watcher.is_set():
                        ready, _, _ = select.select([wake_r], [], [], 0.2)
                        if ready:
                            with contextlib.suppress(OSError):
                                os.read(wake_r, 64)
                            if not stop_sig_watcher.is_set():
                                self._request_http_shutdown()
                            return
                except OSError:
                    return

            sig_thread = threading.Thread(target=_signal_watcher, name="lk-signal-shutdown", daemon=True)
            sig_thread.start()

            def _on_signal(_signum: int, _frame: Any) -> None:
                if wake_w is not None:
                    with contextlib.suppress(OSError):
                        os.write(wake_w, b"\x01")

            prev_term = signal.signal(signal.SIGTERM, _on_signal)
            prev_int = signal.signal(signal.SIGINT, _on_signal)
        self._serving = True
        try:
            self._httpd.serve_forever(poll_interval=0.2)
        finally:
            self._serving = False
            if prev_term is not None:
                signal.signal(signal.SIGTERM, prev_term)
            if prev_int is not None:
                signal.signal(signal.SIGINT, prev_int)
            if stop_sig_watcher is not None and wake_r is not None and wake_w is not None:
                stop_sig_watcher.set()
                with contextlib.suppress(OSError):
                    os.write(wake_w, b"\x01")
                if sig_thread is not None:
                    sig_thread.join(timeout=2.0)
                with contextlib.suppress(OSError):
                    os.close(wake_r)
                with contextlib.suppress(OSError):
                    os.close(wake_w)
            self.close()

    def close(self) -> None:
        self._mark_pointer_stopped()
        httpd = self._httpd
        self._httpd = None
        if httpd is not None:
            if self._serving:
                with contextlib.suppress(Exception):
                    httpd.shutdown()
            with contextlib.suppress(Exception):
                httpd.server_close()
        self.engine.shutdown()
        self.config.socket_path.unlink(missing_ok=True)
        if self.config.ready_file is not None:
            self.config.ready_file.unlink(missing_ok=True)
