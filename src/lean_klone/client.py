"""Zero-dependency HTTP/1.1 client for `lean_klone.server` over Unix socket or SSH-forwarded TCP.

Supports:
  - Direct `AF_UNIX` connections to a compute-node `0700` `api.sock`
  - Standard TCP `http://127.0.0.1:<port>` connections (e.g. via `ssh -L 127.0.0.1:8740:/scr/.../api.sock`)
  - Local project scanning + two-step manifest-addressed sync (uploads only missing blobs)
  - Incremental LSP `check` / `goal` queries
  - Asynchronous `submit_build` / `get_build` / `wait_build` (with incremental log streaming & Ctrl-C cancel)
"""

from __future__ import annotations

import base64
from dataclasses import dataclass
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import socket
import sys
import tempfile
import threading
import time
import tomllib
from typing import Any, Callable, Mapping, Sequence
from urllib.parse import urlencode, urlparse

from .packs import lean_file_to_module, manifest_pins_are_subset, read_manifest_package_pins
from .validation import ValidationError

MAX_BLOB_CHUNK_FILES = 256
MAX_BLOB_CHUNK_BYTES = 12 * 1024 * 1024

DEFAULT_SYNC_EXCLUDES = frozenset(
    {
        ".git",
        ".lake",
        ".venv",
        "__pycache__",
        ".mypy_cache",
        ".pytest_cache",
        "node_modules",
    }
)


class ClientApiError(RuntimeError):
    """Structured error returned by `lean_klone.server`."""

    def __init__(
        self,
        status: int,
        code: str,
        message: str,
        *,
        retryable: bool = False,
        details: Mapping[str, Any] | None = None,
    ) -> None:
        super().__init__(f"[{status} {code}] {message}")
        self.status = status
        self.code = code
        self.message = message
        self.retryable = retryable
        self.details = dict(details or {})


class _UnixHTTPConnection(http.client.HTTPConnection):
    """`http.client.HTTPConnection` subclass communicating over an `AF_UNIX` domain socket."""

    def __init__(self, socket_path: Path | str, timeout: float = 120.0) -> None:
        super().__init__("localhost", timeout=timeout)
        self._socket_path = str(socket_path)

    def connect(self) -> None:
        sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sock.settimeout(self.timeout)
        sock.connect(self._socket_path)
        self.sock = sock


def _default_stat_cache_path(root: Path) -> Path:
    uid = os.getuid() if hasattr(os, "getuid") else 0
    cache_dir = Path(tempfile.gettempdir()) / f"lean-klone-scan-cache-{uid}"
    digest = hashlib.sha256(str(root).encode("utf-8")).hexdigest()[:16]
    return cache_dir / f"{digest}.json"


def _load_stat_cache(cache_path: Path | None) -> dict[str, list[Any]]:
    if cache_path is None or not cache_path.is_file():
        return {}
    try:
        data = json.loads(cache_path.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            return data
    except Exception:
        pass
    return {}


def _save_stat_cache(cache_path: Path | None, entries: Mapping[str, list[Any]]) -> None:
    if cache_path is None:
        return
    try:
        cache_path.parent.mkdir(parents=True, exist_ok=True)
        tmp = cache_path.with_suffix(f".{os.getpid()}.tmp")
        tmp.write_text(json.dumps(entries, separators=(",", ":")), encoding="utf-8")
        os.replace(tmp, cache_path)
    except OSError:
        pass


def _delta_state_path(
    stat_cache_path: Path,
    endpoint_key: str,
    workspace_id: str,
    toolchain: str,
    base_layer: str,
) -> Path:
    key = hashlib.sha256(
        f"{endpoint_key}\0{workspace_id}\0{toolchain}\0{base_layer}".encode("utf-8")
    ).hexdigest()[:16]
    return stat_cache_path.parent / f"{stat_cache_path.stem}.delta-{key}.json"


def _load_delta_state(path: Path | None) -> tuple[str, dict[str, str]] | None:
    if path is None or not path.is_file():
        return None
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(data, dict):
            return None
        sha = data.get("manifest_sha256")
        mf = data.get("manifest")
        if isinstance(sha, str) and sha and isinstance(mf, dict):
            if all(isinstance(k, str) and isinstance(v, str) for k, v in mf.items()):
                return sha, mf
    except Exception:
        pass
    return None


def _save_delta_state(path: Path | None, manifest_sha256: str, manifest: Mapping[str, str]) -> None:
    if path is None or not manifest_sha256:
        return
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_suffix(f".{os.getpid()}.tmp")
        payload = json.dumps(
            {"manifest_sha256": manifest_sha256, "manifest": dict(manifest)},
            separators=(",", ":"),
        )
        tmp.write_text(payload, encoding="utf-8")
        os.chmod(tmp, 0o600)
        os.replace(tmp, path)
    except OSError:
        pass


def _clear_delta_state(path: Path | None) -> None:
    if path is None:
        return
    try:
        path.unlink(missing_ok=True)
    except OSError:
        pass


def scan_workspace_manifest(
    project_dir: Path | str,
    *,
    exclude: Sequence[str] = (),
    stat_cache_path: Path | str | None = None,
    use_stat_cache: bool = False,
) -> tuple[dict[str, str], dict[str, Path], list[str]]:
    """Walk `project_dir` and return `(manifest_rel_to_sha256, sha256_to_path, keep_dirs)`.

    Skips `.git`, `.lake`, and excluded top-level directories; records empty project
    subdirectories in `keep_dirs` so Lake 5 globs never fail on empty directories.
    When `use_stat_cache=True` or `stat_cache_path` is provided, caches `(mtime_ns, size) -> sha256`
    outside the project checkout so warm scans of 64k-file repos skip re-hashing unchanged files.
    """
    root = Path(project_dir).resolve()
    if not root.is_dir():
        raise ValidationError(f"project directory does not exist: {root}")
    excluded = set(DEFAULT_SYNC_EXCLUDES) | {e.strip("/") for e in exclude if e.strip("/")}
    eff_cache_path = (
        Path(stat_cache_path)
        if stat_cache_path is not None
        else (_default_stat_cache_path(root) if use_stat_cache else None)
    )
    prev_cache = _load_stat_cache(eff_cache_path)
    next_cache: dict[str, list[Any]] = {}
    cache_dirty = False

    manifest: dict[str, str] = {}
    blobs_by_sha: dict[str, Path] = {}
    keep_dirs: list[str] = []

    for dirpath, dirnames, filenames in os.walk(root):
        cur = Path(dirpath)
        rel_dir = cur.relative_to(root)
        # Prune excluded directories in-place.
        pruned: list[str] = []
        for d in sorted(dirnames):
            rel_child = (rel_dir / d).as_posix() if rel_dir != Path(".") else d
            if d in excluded or rel_child in excluded:
                continue
            child_path = cur / d
            if child_path.is_symlink():
                continue
            pruned.append(d)
        dirnames[:] = pruned

        if rel_dir != Path(".") and not filenames and not dirnames:
            keep_dirs.append(rel_dir.as_posix())

        for fname in sorted(filenames):
            fpath = cur / fname
            if fpath.is_symlink() or not fpath.is_file():
                continue
            rel = (rel_dir / fname).as_posix() if rel_dir != Path(".") else fname
            if rel in excluded or fname in excluded:
                continue
            sha: str | None = None
            st_key: list[Any] | None = None
            if eff_cache_path is not None:
                try:
                    st = fpath.stat()
                    cached = prev_cache.get(rel)
                    if (
                        isinstance(cached, list)
                        and len(cached) == 3
                        and cached[0] == st.st_mtime_ns
                        and cached[1] == st.st_size
                        and isinstance(cached[2], str)
                    ):
                        sha = cached[2]
                        st_key = cached
                    else:
                        st_key = [st.st_mtime_ns, st.st_size, ""]
                except OSError:
                    st_key = None
            if sha is None:
                h = hashlib.sha256()
                with fpath.open("rb") as stream:
                    for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                        h.update(chunk)
                sha = h.hexdigest()
                if st_key is not None:
                    st_key[2] = sha
                    cache_dirty = True
            if st_key is not None:
                next_cache[rel] = st_key
            manifest[rel] = sha
            blobs_by_sha.setdefault(sha, fpath)

    if eff_cache_path is not None and (cache_dirty or len(next_cache) != len(prev_cache)):
        _save_stat_cache(eff_cache_path, next_cache)

    return manifest, blobs_by_sha, sorted(keep_dirs)


class CompileServerClient:
    """Thin stdlib HTTP/1.1 client for `lean_klone.server`."""

    def __init__(
        self,
        *,
        socket_path: Path | str | None = None,
        url: str | None = None,
        timeout: float = 150.0,
    ) -> None:
        if (socket_path is None) == (url is None):
            raise ValidationError("CompileServerClient requires exactly one of socket_path or url")
        self.socket_path = Path(socket_path) if socket_path is not None else None
        self.url = url.rstrip("/") if url is not None else None
        self.timeout = timeout
        if self.url is not None:
            parsed = urlparse(self.url)
            if parsed.scheme != "http" or not parsed.hostname:
                raise ValidationError(f"unsupported server url (expected http://host:port): {url!r}")
            self._host = parsed.hostname
            self._port = parsed.port or 80
            self._base_path = parsed.path.rstrip("/")
        else:
            self._host = "localhost"
            self._port = 80
            self._base_path = ""
        self._sync_state_lock = threading.Lock()
        self._last_synced: dict[tuple[str, str, str], tuple[str, dict[str, str]]] = {}

    def _endpoint_key(self) -> str:
        if self.socket_path is not None:
            return f"unix:{self.socket_path.resolve()}"
        return f"http:{self.url}"

    def _open_conn(self, timeout: float | None = None) -> http.client.HTTPConnection:
        eff_timeout = self.timeout if timeout is None else timeout
        if self.socket_path is not None:
            return _UnixHTTPConnection(self.socket_path, timeout=eff_timeout)
        return http.client.HTTPConnection(self._host, self._port, timeout=eff_timeout)

    def _request(
        self,
        method: str,
        path: str,
        payload: Mapping[str, Any] | None = None,
        *,
        timeout: float | None = None,
    ) -> dict[str, Any]:
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8") if payload is not None else b""
        headers = {"Accept": "application/json"}
        if payload is not None:
            headers["Content-Type"] = "application/json; charset=utf-8"
            headers["Content-Length"] = str(len(body))
        full_path = f"{self._base_path}{path}"
        conn = self._open_conn(timeout=timeout)
        try:
            conn.request(method, full_path, body=body if payload is not None else None, headers=headers)
            resp = conn.getresponse()
            raw = resp.read()
        finally:
            conn.close()

        try:
            data = json.loads(raw.decode("utf-8")) if raw else {}
        except Exception as exc:
            raise ClientApiError(resp.status, "invalid_response", f"non-JSON server response: {exc}") from exc

        if resp.status >= 400:
            err = data.get("error") if isinstance(data, dict) else None
            if isinstance(err, dict):
                raise ClientApiError(
                    resp.status,
                    str(err.get("code", "server_error")),
                    str(err.get("message", f"HTTP {resp.status}")),
                    retryable=bool(err.get("retryable", False)),
                    details=err.get("details") if isinstance(err.get("details"), dict) else None,
                )
            raise ClientApiError(resp.status, "server_error", f"HTTP {resp.status}: {data}")
        return data

    def health(self) -> dict[str, Any]:
        return self._request("GET", "/v1/health")

    def layers(self) -> list[dict[str, Any]]:
        return list(self._request("GET", "/v1/layers").get("layers", []))

    def list_workspaces(self) -> list[dict[str, Any]]:
        return list(self._request("GET", "/v1/workspaces").get("workspaces", []))

    def upload_blobs(self, blobs: Mapping[str, str]) -> dict[str, Any]:
        """Stage a bounded chunk of base64-encoded blobs on the server via `POST /v1/blobs`."""
        return self._request("POST", "/v1/blobs", {"blobs": dict(blobs)})

    def _run_sync_handshake(
        self,
        workspace_id: str,
        payload: Mapping[str, Any],
        blob_lookup: Callable[[str], bytes],
        *,
        chunk_files: int,
        chunk_bytes: int,
    ) -> dict[str, Any]:
        first = self._request("POST", f"/v1/workspaces/{workspace_id}/sync", payload)
        if first.get("applied"):
            return first
        need = list(first.get("need_blobs") or ())

        # Fast single-shot path for small diffs; bounded chunked `POST /v1/blobs` for large repos.
        chunk_map: dict[str, str] = {}
        chunk_raw_bytes = 0
        used_chunked = False
        for sha in need:
            raw = blob_lookup(sha)
            b64 = base64.b64encode(raw).decode("ascii")
            # Flush before adding if adding this blob would exceed chunk limits (unless chunk is empty).
            if chunk_map and (len(chunk_map) >= chunk_files or chunk_raw_bytes + len(raw) > chunk_bytes):
                self.upload_blobs(chunk_map)
                used_chunked = True
                chunk_map = {}
                chunk_raw_bytes = 0
            chunk_map[sha] = b64
            chunk_raw_bytes += len(raw)
            if used_chunked and (len(chunk_map) >= chunk_files or chunk_raw_bytes >= chunk_bytes):
                self.upload_blobs(chunk_map)
                chunk_map = {}
                chunk_raw_bytes = 0

        if used_chunked:
            if chunk_map:
                self.upload_blobs(chunk_map)
            return self._request("POST", f"/v1/workspaces/{workspace_id}/sync", payload)

        return self._request(
            "POST",
            f"/v1/workspaces/{workspace_id}/sync",
            {**payload, "blobs": chunk_map},
        )

    def sync_manifest(
        self,
        workspace_id: str,
        *,
        toolchain: str,
        base_layer: str,
        manifest: Mapping[str, str],
        blob_lookup: Callable[[str], bytes],
        keep_dirs: Sequence[str] = (),
        busy_wait_s: float | None = None,
        cancel_active_builds: bool = False,
        allow_metadata_overlay: bool = False,
        chunk_files: int = MAX_BLOB_CHUNK_FILES,
        chunk_bytes: int = MAX_BLOB_CHUNK_BYTES,
        previous_manifest: Mapping[str, str] | None = None,
        previous_manifest_sha256: str | None = None,
        use_delta: bool = True,
        delta_state_path: Path | None = None,
    ) -> dict[str, Any]:
        """Two-step manifest-addressed sync with automatic delta fast-path and bounded chunking."""
        sync_key = (workspace_id, toolchain, base_layer)
        common_fields: dict[str, Any] = {
            "toolchain": toolchain,
            "base_layer": base_layer,
            "keep_dirs": list(keep_dirs),
            "cancel_active_builds": cancel_active_builds,
            "allow_metadata_overlay": allow_metadata_overlay,
        }
        if busy_wait_s is not None:
            common_fields["busy_wait_s"] = busy_wait_s

        prev_state: tuple[str, Mapping[str, str]] | None = None
        if previous_manifest is not None and previous_manifest_sha256 is not None:
            prev_state = (previous_manifest_sha256, previous_manifest)
        elif use_delta:
            with self._sync_state_lock:
                prev_state = self._last_synced.get(sync_key)
            if prev_state is None and delta_state_path is not None:
                prev_state = _load_delta_state(delta_state_path)

        if prev_state is not None:
            prev_sha, prev_manifest = prev_state
            if prev_sha and len(prev_manifest) > 0:
                delta_manifest = {
                    rel: sha for rel, sha in manifest.items() if prev_manifest.get(rel) != sha
                }
                deleted_files = sorted(rel for rel in prev_manifest if rel not in manifest)
                if len(delta_manifest) + len(deleted_files) < len(manifest):
                    delta_payload: dict[str, Any] = {
                        **common_fields,
                        "base_manifest_sha256": prev_sha,
                        "delta_manifest": delta_manifest,
                        "deleted_files": deleted_files,
                    }
                    try:
                        res = self._run_sync_handshake(
                            workspace_id,
                            delta_payload,
                            blob_lookup,
                            chunk_files=chunk_files,
                            chunk_bytes=chunk_bytes,
                        )
                        if res.get("applied") and res.get("manifest_sha256"):
                            new_sha = str(res["manifest_sha256"])
                            with self._sync_state_lock:
                                self._last_synced[sync_key] = (new_sha, dict(manifest))
                            _save_delta_state(delta_state_path, new_sha, manifest)
                        return res
                    except ClientApiError as exc:
                        if exc.status == 409 and exc.code == "manifest_base_mismatch":
                            with self._sync_state_lock:
                                self._last_synced.pop(sync_key, None)
                            _clear_delta_state(delta_state_path)
                        else:
                            raise

        full_payload: dict[str, Any] = {
            **common_fields,
            "manifest": dict(manifest),
        }
        res = self._run_sync_handshake(
            workspace_id,
            full_payload,
            blob_lookup,
            chunk_files=chunk_files,
            chunk_bytes=chunk_bytes,
        )
        if res.get("applied") and res.get("manifest_sha256"):
            new_sha = str(res["manifest_sha256"])
            with self._sync_state_lock:
                self._last_synced[sync_key] = (new_sha, dict(manifest))
            _save_delta_state(delta_state_path, new_sha, manifest)
        return res

    def sync(
        self,
        workspace_id: str,
        project_dir: Path | str,
        *,
        toolchain: str,
        base_layer: str,
        exclude: Sequence[str] = (),
        busy_wait_s: float | None = None,
        cancel_active_builds: bool = False,
        allow_metadata_overlay: bool = False,
        use_stat_cache: bool = False,
        stat_cache_path: Path | str | None = None,
        use_delta: bool = True,
    ) -> dict[str, Any]:
        """Two-step manifest-addressed sync uploading only missing file blobs (delta/chunked when large)."""
        root = Path(project_dir).resolve()
        eff_cache_path = (
            Path(stat_cache_path)
            if stat_cache_path is not None
            else (_default_stat_cache_path(root) if use_stat_cache else None)
        )
        delta_path = (
            _delta_state_path(eff_cache_path, self._endpoint_key(), workspace_id, toolchain, base_layer)
            if (use_delta and eff_cache_path is not None)
            else None
        )
        manifest, blobs_by_sha, keep_dirs = scan_workspace_manifest(
            root,
            exclude=exclude,
            use_stat_cache=use_stat_cache,
            stat_cache_path=eff_cache_path,
        )

        def _load(sha: str) -> bytes:
            src = blobs_by_sha.get(sha)
            if src is None:
                raise RuntimeError(f"server requested unknown blob sha256 {sha}")
            return src.read_bytes()

        return self.sync_manifest(
            workspace_id,
            toolchain=toolchain,
            base_layer=base_layer,
            manifest=manifest,
            blob_lookup=_load,
            keep_dirs=keep_dirs,
            busy_wait_s=busy_wait_s,
            cancel_active_builds=cancel_active_builds,
            allow_metadata_overlay=allow_metadata_overlay,
            use_delta=use_delta,
            delta_state_path=delta_path,
        )

    def ephemeral_check(
        self,
        base_layer: str,
        content: str,
        *,
        toolchain: str | None = None,
        file_name: str = "Scratch.lean",
        timeout_s: float = 120.0,
        busy_wait_s: float | None = None,
        start_line: int | None = None,
        end_line: int | None = None,
        severities: Sequence[str] | None = None,
    ) -> dict[str, Any]:
        """Statelessly check raw Lean file content against a warm base layer without workspace sync."""
        payload: dict[str, Any] = {
            "base_layer": base_layer,
            "content": content,
            "file": file_name,
            "timeout_s": timeout_s,
        }
        if toolchain is not None:
            payload["toolchain"] = toolchain
        if busy_wait_s is not None:
            payload["busy_wait_s"] = busy_wait_s
        if start_line is not None:
            payload["start_line"] = start_line
        if end_line is not None:
            payload["end_line"] = end_line
        if severities is not None:
            payload["severities"] = list(severities)
        return self._request("POST", "/v1/ephemeral/check", payload, timeout=timeout_s + 30.0)

    def ephemeral_goal(
        self,
        base_layer: str,
        content: str,
        line: int,
        col: int,
        *,
        toolchain: str | None = None,
        file_name: str = "Scratch.lean",
        timeout_s: float = 30.0,
        busy_wait_s: float | None = None,
    ) -> dict[str, Any]:
        """Statelessly query tactic goals at 1-indexed `(line, col)` against a warm base layer."""
        payload: dict[str, Any] = {
            "base_layer": base_layer,
            "content": content,
            "line": line,
            "col": col,
            "file": file_name,
            "timeout_s": timeout_s,
        }
        if toolchain is not None:
            payload["toolchain"] = toolchain
        if busy_wait_s is not None:
            payload["busy_wait_s"] = busy_wait_s
        return self._request("POST", "/v1/ephemeral/goal", payload, timeout=timeout_s + 30.0)

    def analyze(
        self,
        workspace_id: str,
        *,
        files: Sequence[str] | None = None,
        busy_wait_s: float | None = None,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {}
        if files is not None:
            payload["files"] = list(files)
        if busy_wait_s is not None:
            payload["busy_wait_s"] = busy_wait_s
        return self._request("POST", f"/v1/workspaces/{workspace_id}/analyze", payload)

    def ensure_environment(
        self,
        *,
        toolchain: str,
        packages: Sequence[Mapping[str, str]],
        name: str | None = None,
        force: bool = False,
        fetch_mathlib_cache: bool = True,
        timeout_s: float = 1800.0,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {
            "toolchain": toolchain,
            "packages": [dict(p) for p in packages],
            "force": force,
            "fetch_mathlib_cache": fetch_mathlib_cache,
        }
        if name is not None:
            payload["name"] = name
        return self._request("POST", "/v1/environments/ensure", payload, timeout=timeout_s + 30.0)

    def promote_layer(
        self,
        workspace_id: str,
        *,
        name: str | None = None,
        busy_wait_s: float | None = None,
        timeout_s: float = 300.0,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {}
        if name is not None:
            payload["name"] = name
        if busy_wait_s is not None:
            payload["busy_wait_s"] = busy_wait_s
        return self._request(
            "POST",
            f"/v1/workspaces/{workspace_id}/promote-layer",
            payload,
            timeout=timeout_s + 30.0,
        )

    def materialize(
        self,
        workspace_id: str,
        *,
        modules: Sequence[str] | None = None,
        busy_wait_s: float | None = None,
        timeout_s: float = 600.0,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {}
        if modules is not None:
            payload["modules"] = list(modules)
        if busy_wait_s is not None:
            payload["busy_wait_s"] = busy_wait_s
        return self._request(
            "POST",
            f"/v1/workspaces/{workspace_id}/materialize",
            payload,
            timeout=timeout_s + 30.0,
        )

    def check(
        self,
        workspace_id: str,
        files: Sequence[str],
        *,
        timeout_s: float = 120.0,
        busy_wait_s: float | None = None,
        start_line: int | None = None,
        end_line: int | None = None,
        severities: Sequence[str] | None = None,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {"files": list(files), "timeout_s": timeout_s}
        if busy_wait_s is not None:
            payload["busy_wait_s"] = busy_wait_s
        if start_line is not None:
            payload["start_line"] = start_line
        if end_line is not None:
            payload["end_line"] = end_line
        if severities is not None:
            payload["severities"] = list(severities)
        return self._request(
            "POST",
            f"/v1/workspaces/{workspace_id}/check",
            payload,
            timeout=timeout_s + 30.0,
        )

    def goal(
        self,
        workspace_id: str,
        file_path: str,
        line: int,
        col: int | None = None,
        *,
        timeout_s: float = 30.0,
        busy_wait_s: float | None = None,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {"file": file_path, "line": line, "timeout_s": timeout_s}
        if col is not None:
            payload["col"] = col
        if busy_wait_s is not None:
            payload["busy_wait_s"] = busy_wait_s
        return self._request(
            "POST",
            f"/v1/workspaces/{workspace_id}/goal",
            payload,
            timeout=timeout_s + 15.0,
        )

    def term_goal(
        self,
        workspace_id: str,
        file_path: str,
        line: int,
        col: int,
        *,
        timeout_s: float = 30.0,
        busy_wait_s: float | None = None,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {"file": file_path, "line": line, "col": col, "timeout_s": timeout_s}
        if busy_wait_s is not None:
            payload["busy_wait_s"] = busy_wait_s
        return self._request(
            "POST",
            f"/v1/workspaces/{workspace_id}/term-goal",
            payload,
            timeout=timeout_s + 15.0,
        )

    def hover(
        self,
        workspace_id: str,
        file_path: str,
        line: int,
        col: int,
        *,
        timeout_s: float = 30.0,
        busy_wait_s: float | None = None,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {"file": file_path, "line": line, "col": col, "timeout_s": timeout_s}
        if busy_wait_s is not None:
            payload["busy_wait_s"] = busy_wait_s
        return self._request(
            "POST",
            f"/v1/workspaces/{workspace_id}/hover",
            payload,
            timeout=timeout_s + 15.0,
        )

    def outline(
        self,
        workspace_id: str,
        file_path: str,
        *,
        timeout_s: float = 30.0,
        busy_wait_s: float | None = None,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {"file": file_path, "timeout_s": timeout_s}
        if busy_wait_s is not None:
            payload["busy_wait_s"] = busy_wait_s
        return self._request(
            "POST",
            f"/v1/workspaces/{workspace_id}/outline",
            payload,
            timeout=timeout_s + 15.0,
        )

    def definition(
        self,
        workspace_id: str,
        file_path: str,
        line: int,
        col: int,
        *,
        timeout_s: float = 30.0,
        busy_wait_s: float | None = None,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {"file": file_path, "line": line, "col": col, "timeout_s": timeout_s}
        if busy_wait_s is not None:
            payload["busy_wait_s"] = busy_wait_s
        return self._request(
            "POST",
            f"/v1/workspaces/{workspace_id}/definition",
            payload,
            timeout=timeout_s + 15.0,
        )

    def code_actions(
        self,
        workspace_id: str,
        file_path: str,
        line: int,
        col: int,
        *,
        end_line: int | None = None,
        end_col: int | None = None,
        timeout_s: float = 30.0,
        busy_wait_s: float | None = None,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {"file": file_path, "line": line, "col": col, "timeout_s": timeout_s}
        if end_line is not None:
            payload["end_line"] = end_line
        if end_col is not None:
            payload["end_col"] = end_col
        if busy_wait_s is not None:
            payload["busy_wait_s"] = busy_wait_s
        return self._request(
            "POST",
            f"/v1/workspaces/{workspace_id}/code-actions",
            payload,
            timeout=timeout_s + 15.0,
        )

    def submit_build(
        self,
        workspace_id: str,
        *,
        targets: Sequence[str] = (),
        argv: Sequence[str] | None = None,
        old: bool = True,
        timeout_s: float | None = None,
        supersede: bool = False,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {"targets": list(targets), "old": old, "supersede": supersede}
        if argv is not None:
            payload["argv"] = list(argv)
        if timeout_s is not None:
            payload["timeout_s"] = timeout_s
        return self._request("POST", f"/v1/workspaces/{workspace_id}/builds", payload)

    def get_build(self, build_id: str, *, offset: int = 0, max_bytes: int = 65536) -> dict[str, Any]:
        qs = urlencode({"offset": offset, "max_bytes": max_bytes})
        return self._request("GET", f"/v1/builds/{build_id}?{qs}")

    def cancel_build(self, build_id: str) -> dict[str, Any]:
        return self._request("DELETE", f"/v1/builds/{build_id}")

    def wait_build(
        self,
        build_id: str,
        *,
        poll_interval_s: float = 0.5,
        on_log: Callable[[str], None] | None = None,
        cancel_on_interrupt: bool = True,
    ) -> dict[str, Any]:
        """Poll an async build until terminal state, streaming log chunks via `on_log`."""
        offset = 0
        try:
            while True:
                status = self.get_build(build_id, offset=offset)
                chunk = status.get("log", "")
                if chunk and on_log is not None:
                    on_log(chunk)
                offset = int(status.get("log_offset", offset))
                if status.get("state") in ("succeeded", "failed", "cancelled"):
                    return status
                time.sleep(poll_interval_s)
        except KeyboardInterrupt:
            if cancel_on_interrupt:
                try:
                    self.cancel_build(build_id)
                except Exception:
                    pass
            raise

    def delete_workspace(self, workspace_id: str) -> dict[str, Any]:
        with self._sync_state_lock:
            for key in [k for k in self._last_synced if k[0] == workspace_id]:
                self._last_synced.pop(key, None)
        return self._request("DELETE", f"/v1/workspaces/{workspace_id}")

    def drain(self) -> dict[str, Any]:
        return self._request("POST", "/v1/admin/drain", {})

    def shutdown(self) -> dict[str, Any]:
        return self._request("POST", "/v1/admin/shutdown", {})


_WS_SANITIZE_RE = re.compile(r"[^A-Za-z0-9._-]+")


def resolve_connection_args(
    *,
    socket_path: Path | str | None = None,
    url: str | None = None,
    env: Mapping[str, str] | None = None,
) -> tuple[Path | None, str | None]:
    """Resolve compile-server connection from explicit args or `LEAN_KLONE_SOCKET`/`LEAN_KLONE_URL`."""
    if socket_path is not None and url is not None:
        raise ValidationError("specify at most one of --socket or --url")
    if socket_path is not None:
        return Path(socket_path), None
    if url is not None:
        return None, url
    src = os.environ if env is None else env
    env_sock = (src.get("LEAN_KLONE_SOCKET") or "").strip()
    env_url = (src.get("LEAN_KLONE_URL") or "").strip()
    if env_sock and env_url:
        raise ValidationError("both LEAN_KLONE_SOCKET and LEAN_KLONE_URL are set; pass --socket or --url explicitly")
    if env_sock:
        return Path(env_sock), None
    if env_url:
        return None, env_url
    raise ValidationError(
        "compile-server endpoint required: pass --socket/--url or set LEAN_KLONE_SOCKET / LEAN_KLONE_URL"
    )


def find_project_root(start: Path | str | None = None) -> Path:
    """Walk upward from `start` (default CWD) to find the enclosing Lean 4 project root."""
    cur = Path.cwd().resolve() if start is None else Path(start).resolve()
    if cur.is_file():
        cur = cur.parent
    for candidate in (cur, *cur.parents):
        if (candidate / "lean-toolchain").is_file() and (
            (candidate / "lakefile.toml").is_file()
            or (candidate / "lakefile.lean").is_file()
            or (candidate / "lake-manifest.json").is_file()
        ):
            return candidate
    raise ValidationError(
        f"no Lean 4 project root (lean-toolchain + lakefile/lake-manifest.json) found at or above {cur}; "
        "pass --project explicitly"
    )


def read_toolchain_tag(project_dir: Path | str) -> str:
    """Parse `lean-toolchain` inside `project_dir` into a normalized tag (e.g. `v4.36.0`)."""
    tc_file = Path(project_dir) / "lean-toolchain"
    if not tc_file.is_file():
        raise ValidationError(f"missing lean-toolchain in {project_dir}")
    raw = tc_file.read_text(encoding="utf-8").strip().splitlines()
    if not raw or not raw[0].strip():
        raise ValidationError(f"empty lean-toolchain in {project_dir}")
    line = raw[0].strip()
    return line.split(":", 1)[1].strip() if ":" in line else line


def _read_project_package_name(project_dir: Path) -> str | None:
    manifest = project_dir / "lake-manifest.json"
    if manifest.is_file():
        try:
            data = json.loads(manifest.read_text(encoding="utf-8"))
            name = data.get("name")
            if isinstance(name, str) and name.strip():
                return name.strip().strip("«»")
        except Exception:
            pass
    lake_toml = project_dir / "lakefile.toml"
    if lake_toml.is_file():
        try:
            data = tomllib.loads(lake_toml.read_text(encoding="utf-8"))
            name = data.get("name")
            if isinstance(name, str) and name.strip():
                return name.strip().strip("«»")
        except Exception:
            pass
    return None


def _norm_token(text: str) -> str:
    return re.sub(r"[^a-z0-9]+", "", text.lower())


def derive_workspace_id(
    project_dir: Path | str,
    *,
    explicit: str | None = None,
    env: Mapping[str, str] | None = None,
) -> str:
    """Return explicit/`LEAN_KLONE_WORKSPACE` or a deterministic collision-free ID for `project_dir`."""
    if explicit:
        return explicit.strip()
    src = os.environ if env is None else env
    env_ws = (src.get("LEAN_KLONE_WORKSPACE") or "").strip()
    if env_ws:
        return env_ws
    resolved = Path(project_dir).resolve()
    raw_name = _read_project_package_name(resolved) or resolved.name or "ws"
    prefix = _WS_SANITIZE_RE.sub("-", raw_name).strip("-._")[:40] or "ws"
    digest = hashlib.sha256(f"{socket.gethostname()}:{resolved.as_posix()}".encode("utf-8")).hexdigest()[:8]
    return f"{prefix}-{digest}"


def select_base_layer(
    client: CompileServerClient,
    project_dir: Path | str,
    toolchain: str,
    *,
    explicit: str | None = None,
    env: Mapping[str, str] | None = None,
) -> str:
    """Resolve the registered base layer for `project_dir` and `toolchain`."""
    if explicit:
        return explicit.strip()
    src = os.environ if env is None else env
    env_layer = (src.get("LEAN_KLONE_LAYER") or "").strip()
    if env_layer:
        return env_layer

    all_layers = client.layers()
    matching = [row for row in all_layers if str(row.get("toolchain", "")) == toolchain]
    if len(matching) == 1:
        return str(matching[0]["name"])
    if not matching:
        avail = ", ".join(f"{r.get('name')}:{r.get('toolchain')}" for r in all_layers) or "(none)"
        raise ValidationError(
            f"no server base layer matches toolchain {toolchain!r} (available: {avail}); "
            "set LEAN_KLONE_LAYER or pass --layer"
        )

    resolved = Path(project_dir).resolve()
    candidates = [_read_project_package_name(resolved) or "", resolved.name]
    norm_candidates = [_norm_token(c) for c in candidates if _norm_token(c)]
    for cand in norm_candidates:
        narrowed = [
            row
            for row in matching
            if _norm_token(str(row.get("name", ""))).startswith(cand)
            or cand in _norm_token(str(row.get("name", "")))
        ]
        if len(narrowed) == 1:
            return str(narrowed[0]["name"])

    # Manifest-pin subset fallback: match any layer on this toolchain whose pinned packages
    # satisfy all `{pkg: rev}` pins in `project_dir/lake-manifest.json`.
    proj_pins = read_manifest_package_pins(resolved)
    if proj_pins:
        pin_matches = [
            row
            for row in matching
            if isinstance(row.get("packages"), Mapping)
            and manifest_pins_are_subset(proj_pins, row["packages"])
        ]
        if len(pin_matches) == 1:
            return str(pin_matches[0]["name"])
        if len(pin_matches) > 1:
            # Prefer a layer with the closest package count (fewest extra deps).
            pin_matches.sort(key=lambda r: len(r.get("packages") or {}))
            if len(pin_matches[0].get("packages") or {}) < len(pin_matches[1].get("packages") or {}):
                return str(pin_matches[0]["name"])

    names = ", ".join(str(r.get("name", "")) for r in matching)
    raise ValidationError(
        f"multiple server base layers match toolchain {toolchain!r} ({names}); "
        "set LEAN_KLONE_LAYER or pass --layer"
    )


def resolve_project_file(project_dir: Path | str, raw_path: str | Path) -> str:
    """Resolve a CWD-relative, project-relative, or absolute `.lean` path to a project-relative POSIX path."""
    root = Path(project_dir).resolve()
    p = Path(raw_path)
    if p.is_absolute():
        cand = p.resolve()
    else:
        by_root = (root / p).resolve()
        by_cwd = (Path.cwd() / p).resolve()
        if by_root.is_relative_to(root) and by_root.exists():
            cand = by_root
        elif by_cwd.is_relative_to(root) and by_cwd.exists():
            cand = by_cwd
        elif by_root.is_relative_to(root):
            cand = by_root
        else:
            cand = by_cwd
    if not cand.is_relative_to(root):
        raise ValidationError(f"path {raw_path!r} is outside project root {root}")
    return cand.relative_to(root).as_posix()


def resolve_build_target(project_dir: Path | str, raw_target: str) -> str:
    """Accept either a Lake module/target name (`Foo.Bar`) or a `.lean` file path (`src/Foo/Bar.lean`).

    Uses `lakefile.toml` source roots (`srcDir`) when resolving `.lean` paths so repos with moved
    library source roots map cleanly to Lake module names.
    """
    t = raw_target.strip()
    if not t:
        raise ValidationError("build target must be non-empty")
    if t.endswith(".lean") or "/" in t:
        rel = resolve_project_file(project_dir, t)
        mod = lean_file_to_module(project_dir, rel)
        if not mod:
            raise ValidationError(f"build target path must be a .lean file or Lake target name: {raw_target!r}")
        return mod
    return t


def parse_line_col(pos: str, col: int | None = None) -> tuple[int, int]:
    """Parse either `LINE:COL` (with `col=None`) or separate `LINE` and `COL` (1-indexed)."""
    if ":" in pos:
        if col is not None:
            raise ValidationError(f"unexpected extra column argument {col!r} when position {pos!r} already has ':'")
        left, right = pos.split(":", 1)
        try:
            line_num, col_num = int(left), int(right)
        except ValueError as exc:
            raise ValidationError(f"invalid LINE:COL position: {pos!r}") from exc
    else:
        if col is None:
            raise ValidationError(f"goal position requires LINE:COL or LINE COL, got {pos!r}")
        try:
            line_num, col_num = int(pos), int(col)
        except ValueError as exc:
            raise ValidationError(f"invalid LINE COL position: {pos!r} {col!r}") from exc
    if line_num < 1 or col_num < 1:
        raise ValidationError(f"line and col must be >= 1, got {line_num}:{col_num}")
    return line_num, col_num


def parse_line_or_line_col(pos: str, col: int | None = None) -> tuple[int, int | None]:
    """Parse `LINE:COL`, `LINE COL`, or `LINE` alone (returning `(line, None)`)."""
    if ":" in pos or col is not None:
        return parse_line_col(pos, col)
    try:
        line_num = int(pos)
    except ValueError as exc:
        raise ValidationError(f"invalid line position: {pos!r}") from exc
    if line_num < 1:
        raise ValidationError(f"line must be >= 1, got {line_num}")
    return line_num, None


@dataclass(frozen=True)
class WorkContext:
    """Resolved project + workspace + layer context for ergonomic `lean-klone work` commands."""

    project_dir: Path
    workspace_id: str
    toolchain: str
    base_layer: str
    excludes: tuple[str, ...] = ()
    allow_metadata_overlay: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "project_dir": str(self.project_dir),
            "workspace_id": self.workspace_id,
            "toolchain": self.toolchain,
            "base_layer": self.base_layer,
            "excludes": list(self.excludes),
            "allow_metadata_overlay": self.allow_metadata_overlay,
        }


class WorkClient:
    """Ergonomic, auto-syncing, retry-resilient wrapper over `CompileServerClient`."""

    def __init__(
        self,
        client: CompileServerClient,
        context: WorkContext,
        *,
        max_retries: int = 12,
    ) -> None:
        self.client = client
        self.context = context
        self.max_retries = max_retries

    @classmethod
    def discover(
        cls,
        client: CompileServerClient,
        *,
        project_dir: Path | str | None = None,
        workspace_id: str | None = None,
        toolchain: str | None = None,
        base_layer: str | None = None,
        exclude: Sequence[str] = (),
        allow_metadata_overlay: bool | None = None,
        env: Mapping[str, str] | None = None,
    ) -> WorkClient:
        root = find_project_root(project_dir)
        tc = toolchain.strip() if toolchain else read_toolchain_tag(root)
        ws = derive_workspace_id(root, explicit=workspace_id, env=env)
        layer = select_base_layer(client, root, tc, explicit=base_layer, env=env)
        overlay = bool(allow_metadata_overlay) if allow_metadata_overlay is not None else False
        if allow_metadata_overlay is None:
            for row in client.layers():
                if row.get("name") == layer and row.get("toolchain") == tc:
                    overlay = bool(row.get("allow_metadata_overlay", False))
                    break
        ctx = WorkContext(
            project_dir=root,
            workspace_id=ws,
            toolchain=tc,
            base_layer=layer,
            excludes=tuple(exclude),
            allow_metadata_overlay=overlay,
        )
        return cls(client, ctx)

    def _call_with_retry(
        self,
        op_fn: Callable[[], dict[str, Any]],
        *,
        allow_resync: bool = True,
    ) -> dict[str, Any]:
        resynced = False
        for attempt in range(self.max_retries):
            try:
                return op_fn()
            except ClientApiError as exc:
                if allow_resync and exc.status == 404 and exc.code == "workspace_not_found" and not resynced:
                    resynced = True
                    self.sync()
                    continue
                if exc.retryable and attempt + 1 < self.max_retries:
                    time.sleep(min(2.0, 0.25 * (attempt + 1)))
                    continue
                raise
        raise RuntimeError("unreachable retry exhaustion")

    def sync(self, *, cancel_active_builds: bool = False) -> dict[str, Any]:
        return self._call_with_retry(
            lambda: self.client.sync(
                self.context.workspace_id,
                self.context.project_dir,
                toolchain=self.context.toolchain,
                base_layer=self.context.base_layer,
                exclude=self.context.excludes,
                cancel_active_builds=cancel_active_builds,
                allow_metadata_overlay=self.context.allow_metadata_overlay,
                use_stat_cache=True,
            ),
            allow_resync=False,
        )

    def analyze(
        self,
        files: Sequence[str | Path] | None = None,
        *,
        auto_sync: bool = True,
    ) -> dict[str, Any]:
        rel_files = [resolve_project_file(self.context.project_dir, f) for f in files] if files else None
        if auto_sync:
            self.sync()
        return self._call_with_retry(
            lambda: self.client.analyze(self.context.workspace_id, files=rel_files),
            allow_resync=True,
        )

    def promote_layer(self, *, name: str | None = None) -> dict[str, Any]:
        return self._call_with_retry(
            lambda: self.client.promote_layer(self.context.workspace_id, name=name),
            allow_resync=False,
        )

    def check(
        self,
        files: Sequence[str | Path],
        *,
        timeout_s: float = 120.0,
        auto_sync: bool = True,
        start_line: int | None = None,
        end_line: int | None = None,
        severities: Sequence[str] | None = None,
    ) -> dict[str, Any]:
        rel_files = [resolve_project_file(self.context.project_dir, f) for f in files]
        if auto_sync:
            self.sync()
        return self._call_with_retry(
            lambda: self.client.check(
                self.context.workspace_id,
                rel_files,
                timeout_s=timeout_s,
                start_line=start_line,
                end_line=end_line,
                severities=severities,
            ),
            allow_resync=True,
        )

    def goal(
        self,
        file_path: str | Path,
        line: int,
        col: int | None = None,
        *,
        timeout_s: float = 30.0,
        auto_sync: bool = True,
    ) -> dict[str, Any]:
        rel = resolve_project_file(self.context.project_dir, file_path)
        if auto_sync:
            self.sync()
        return self._call_with_retry(
            lambda: self.client.goal(self.context.workspace_id, rel, line, col, timeout_s=timeout_s),
            allow_resync=True,
        )

    def term_goal(
        self,
        file_path: str | Path,
        line: int,
        col: int,
        *,
        timeout_s: float = 30.0,
        auto_sync: bool = True,
    ) -> dict[str, Any]:
        rel = resolve_project_file(self.context.project_dir, file_path)
        if auto_sync:
            self.sync()
        return self._call_with_retry(
            lambda: self.client.term_goal(self.context.workspace_id, rel, line, col, timeout_s=timeout_s),
            allow_resync=True,
        )

    def hover(
        self,
        file_path: str | Path,
        line: int,
        col: int,
        *,
        timeout_s: float = 30.0,
        auto_sync: bool = True,
    ) -> dict[str, Any]:
        rel = resolve_project_file(self.context.project_dir, file_path)
        if auto_sync:
            self.sync()
        return self._call_with_retry(
            lambda: self.client.hover(self.context.workspace_id, rel, line, col, timeout_s=timeout_s),
            allow_resync=True,
        )

    def outline(
        self,
        file_path: str | Path,
        *,
        timeout_s: float = 30.0,
        auto_sync: bool = True,
    ) -> dict[str, Any]:
        rel = resolve_project_file(self.context.project_dir, file_path)
        if auto_sync:
            self.sync()
        return self._call_with_retry(
            lambda: self.client.outline(self.context.workspace_id, rel, timeout_s=timeout_s),
            allow_resync=True,
        )

    def definition(
        self,
        file_path: str | Path,
        line: int,
        col: int,
        *,
        timeout_s: float = 30.0,
        auto_sync: bool = True,
    ) -> dict[str, Any]:
        rel = resolve_project_file(self.context.project_dir, file_path)
        if auto_sync:
            self.sync()
        return self._call_with_retry(
            lambda: self.client.definition(self.context.workspace_id, rel, line, col, timeout_s=timeout_s),
            allow_resync=True,
        )

    def code_actions(
        self,
        file_path: str | Path,
        line: int,
        col: int,
        *,
        end_line: int | None = None,
        end_col: int | None = None,
        timeout_s: float = 30.0,
        auto_sync: bool = True,
    ) -> dict[str, Any]:
        rel = resolve_project_file(self.context.project_dir, file_path)
        if auto_sync:
            self.sync()
        return self._call_with_retry(
            lambda: self.client.code_actions(
                self.context.workspace_id,
                rel,
                line,
                col,
                end_line=end_line,
                end_col=end_col,
                timeout_s=timeout_s,
            ),
            allow_resync=True,
        )

    def build(
        self,
        targets: Sequence[str] = (),
        *,
        old: bool = True,
        supersede: bool = True,
        timeout_s: float | None = None,
        wait: bool = True,
        poll_interval_s: float = 0.3,
        on_log: Callable[[str], None] | None = None,
        auto_sync: bool = True,
    ) -> dict[str, Any]:
        norm_targets = [resolve_build_target(self.context.project_dir, t) for t in targets]
        if auto_sync:
            self.sync(cancel_active_builds=supersede)
        info = self._call_with_retry(
            lambda: self.client.submit_build(
                self.context.workspace_id,
                targets=norm_targets,
                old=old,
                timeout_s=timeout_s,
                supersede=supersede,
            ),
            allow_resync=True,
        )
        if not wait:
            return info
        return self.client.wait_build(
            info["build_id"],
            poll_interval_s=poll_interval_s,
            on_log=on_log,
        )

    def clean(self) -> dict[str, Any]:
        try:
            return self.client.delete_workspace(self.context.workspace_id)
        except ClientApiError as exc:
            if exc.status == 404 and exc.code == "workspace_not_found":
                return {"ok": True, "deleted": self.context.workspace_id, "already_absent": True}
            raise

    def close(self) -> dict[str, Any]:
        return self.clean()

    def status(self) -> dict[str, Any]:
        health = self.client.health()
        workspaces = self.client.list_workspaces()
        mine = next((w for w in workspaces if w.get("workspace_id") == self.context.workspace_id), None)
        return {
            "ok": True,
            "context": self.context.to_dict(),
            "workspace": mine,
            "server": health,
        }
