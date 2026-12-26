"""Stateless ephemeral Lean checking and goal queries over pooled scratch workspaces.

Extracted from `CompileServerEngine` to encapsulate per-layer ephemeral slot pooling,
scratch file preparation, and stateless `check_ephemeral` / `query_goal_ephemeral` execution.
"""

from __future__ import annotations

from collections import OrderedDict
import contextlib
from pathlib import Path
import re
import threading
import time
from typing import Any, Callable

from .custodian import WorkspaceCustodian, purge_module_artifacts, validate_workspace_relpath
from .layer_manager import _LAZY_LAYER_OK_SENTINEL
from .lsp import LspCheckResult
from .packs import lean_file_to_module
from .scratch import _reflink_copy
from .store import PROTECTED_METADATA_FILES, ApiError, LayerSpec, sha256_bytes


class EphemeralRunner:
    """Runs stateless Lean checks and goal queries using bounded per-layer scratch workspace pools."""

    def __init__(self, engine: Any) -> None:
        self._engine = engine
        self._ephemeral_cond = threading.Condition()
        self._ephemeral_busy_slots: dict[tuple[str, str], set[int]] = {}
        self._cache_lock = threading.Lock()
        self._cache: OrderedDict[tuple[str, str, str, str, str], LspCheckResult] = OrderedDict()

    def invalidate_cache_for_layer(self, key: tuple[str, str]) -> None:
        with self._cache_lock:
            stale_keys = [ck for ck in self._cache if (ck[0], ck[1]) == key]
            for ck in stale_keys:
                self._cache.pop(ck, None)

    @staticmethod
    def ephemeral_ws_id(toolchain: str, layer_name: str, slot: int) -> str:
        tc_slug = re.sub(r"[^A-Za-z0-9_-]+", "_", toolchain)
        return f"ephemeral-{layer_name}-{tc_slug}-{slot}"

    @staticmethod
    def parse_ephemeral_slot(ws_id: str, layer_key: tuple[str, str]) -> int | None:
        if not ws_id.startswith("ephemeral-"):
            return None
        tc_slug = re.sub(r"[^A-Za-z0-9_-]+", "_", layer_key[0])
        prefix = f"ephemeral-{layer_key[1]}-{tc_slug}-"
        if not ws_id.startswith(prefix):
            return None
        suffix = ws_id[len(prefix) :]
        if not suffix.isdigit():
            return None
        return int(suffix)

    def busy_slots_snapshot(self) -> dict[tuple[str, str], set[int]]:
        with self._ephemeral_cond:
            return {k: set(slots) for k, slots in self._ephemeral_busy_slots.items() if slots}

    def clear_idle_slot_bucket(self, key: tuple[str, str]) -> None:
        with self._ephemeral_cond:
            if not self._ephemeral_busy_slots.get(key):
                self._ephemeral_busy_slots.pop(key, None)

    def _resolve_layer_for_ephemeral(self, base_layer: str, toolchain: str | None = None) -> LayerSpec:
        return self._engine._layer_manager.resolve_layer_by_name(base_layer, toolchain)

    @staticmethod
    def _validate_ephemeral_relpath(file_name: str) -> str:
        rel = validate_workspace_relpath(file_name)
        if not rel.endswith(".lean"):
            raise ApiError(400, "invalid_request", f"ephemeral file must end with '.lean': {file_name!r}")
        if rel in PROTECTED_METADATA_FILES or Path(rel).name in PROTECTED_METADATA_FILES:
            raise ApiError(400, "invalid_request", f"cannot overwrite protected project metadata file: {rel!r}")
        return rel

    @staticmethod
    def _ephemeral_layer_identity(layer: LayerSpec) -> str:
        if layer.sha256:
            return layer.sha256
        sentinel = layer.path / _LAZY_LAYER_OK_SENTINEL
        target = sentinel if sentinel.is_file() else layer.path
        try:
            st = target.stat()
            return f"{layer.path}:{st.st_ino}:{st.st_mtime_ns}"
        except OSError:
            return str(layer.path)

    @staticmethod
    def _check_ephemeral_shadows_base_module(layer: LayerSpec, rel: str) -> None:
        stems: list[str] = []
        mod = lean_file_to_module(layer.path, rel)
        if mod:
            stems.append(mod.replace(".", "/"))
        raw_stem = rel[:-5]
        if raw_stem not in stems:
            stems.append(raw_stem)
        build_dir = layer.path / ".lake" / "build"
        for stem in stems:
            for sub in ("lib/lean", "lib"):
                cand = build_dir / sub / f"{stem}.olean"
                if cand.is_file() or cand.is_symlink():
                    raise ApiError(
                        400,
                        "invalid_request",
                        f"ephemeral file {rel!r} would shadow a prebuilt base-layer module; use a workspace instead",
                    )

    def _prepare_ephemeral_file(self, rec: WorkspaceCustodian, file_name: str, content: str) -> str:
        rel = self._validate_ephemeral_relpath(file_name)
        self._check_ephemeral_shadows_base_module(rec.layer, rel)
        target = rec.path / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content, encoding="utf-8")
        purge_module_artifacts(rec.path, rel)
        return rel

    def _ephemeral_slot_limit(self) -> int:
        cfg = self._engine.config
        if cfg.ephemeral_slots_per_layer is None:
            return cfg.max_lsp_sessions
        return min(cfg.max_lsp_sessions, cfg.ephemeral_slots_per_layer)

    def _seed_ephemeral_layer_sources(self, rec: WorkspaceCustodian, layer: LayerSpec) -> None:
        """Seed immutable base-layer root source files into a freshly created ephemeral slot.

        Lake `setup-file --no-build` requires root-package `.lean` sources alongside
        `.lake/build/lib/lean/*.olean` to verify module traces (e.g. promoted layers or
        root Mathlib layers).
        """
        if getattr(rec, "_ephemeral_sources_seeded", False):
            return
        lock = getattr(rec, "fs_lock", None) or contextlib.nullcontext()
        with lock:
            if getattr(rec, "_ephemeral_sources_seeded", False):
                return
            layer_root = layer.path
            if layer_root.is_dir():
                for entry in sorted(layer_root.iterdir(), key=lambda p: p.name):
                    name = entry.name
                    if name in (".lake", ".git", "Scratch.lean") or name.startswith(".lk-"):
                        continue
                    if entry.is_symlink():
                        continue
                    dst = rec.path / name
                    if dst.exists() or dst.is_symlink():
                        continue
                    _reflink_copy(entry, dst)
            setattr(rec, "_ephemeral_sources_seeded", True)

    @contextlib.contextmanager
    def _acquire_ephemeral_slot(self, layer: LayerSpec, *, timeout_s: float) -> Any:
        """Lease one exclusive ephemeral scratch workspace from the bounded per-layer pool.

        Picks the lowest-numbered idle slot so sequential callers stay on slot 0 (1 warm
        LSP session), while concurrent callers fan out across up to `K` parallel slots
        without clobbering each other's virtual files or single-threading on one lock.
        """
        key = (layer.toolchain, layer.name)
        slot_cap = self._ephemeral_slot_limit()
        deadline = time.monotonic() + max(0.0, timeout_s)
        slot: int | None = None
        with self._ephemeral_cond:
            busy = self._ephemeral_busy_slots.setdefault(key, set())
            while slot is None:
                for candidate in range(slot_cap):
                    if candidate not in busy:
                        busy.add(candidate)
                        slot = candidate
                        break
                if slot is not None:
                    break
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise ApiError(
                        503,
                        "server_overloaded",
                        f"all {slot_cap} ephemeral slots for layer {layer.name!r} are busy; retry shortly",
                        retryable=True,
                    )
                self._ephemeral_cond.wait(timeout=min(remaining, 0.25))
        try:
            ws_id = self.ephemeral_ws_id(layer.toolchain, layer.name, slot)
            rec = self._engine._get_or_create_workspace(ws_id, layer.toolchain, layer.name)
            self._seed_ephemeral_layer_sources(rec, layer)
            yield rec
        finally:
            with self._ephemeral_cond:
                busy = self._ephemeral_busy_slots.get(key)
                if busy is not None:
                    busy.discard(slot)
                self._ephemeral_cond.notify()

    def check_ephemeral(
        self,
        base_layer: str,
        content: str,
        *,
        toolchain: str | None = None,
        file_name: str = "Scratch.lean",
        timeout_s: float = 120.0,
        busy_wait_s: float | None = None,
        cancel_check: Callable[[], bool] | None = None,
    ) -> tuple[LayerSpec, LspCheckResult]:
        """Statelessly check raw Lean file content against a warm base layer without workspace sync."""
        self._engine._require_not_draining()
        self._engine._touch_activity()
        rel = self._validate_ephemeral_relpath(file_name)
        layer = self._resolve_layer_for_ephemeral(base_layer, toolchain)
        self._check_ephemeral_shadows_base_module(layer, rel)
        cache_cap = self._engine.config.ephemeral_cache_size
        content_sha: str | None = None
        if cache_cap > 0:
            content_sha = sha256_bytes(content.encode("utf-8"))
            cache_key = (
                layer.toolchain,
                layer.name,
                self._ephemeral_layer_identity(layer),
                rel,
                content_sha,
            )
            with self._cache_lock:
                cached = self._cache.get(cache_key)
                if cached is not None:
                    self._cache.move_to_end(cache_key)
                    return layer, LspCheckResult(
                        file=cached.file,
                        ok=cached.ok,
                        diagnostics=cached.diagnostics,
                        elapsed_s=0.0,
                        recovered=False,
                        cache_hit=True,
                    )

        eff_wait = self._engine.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        deadline = time.monotonic() + max(0.0, timeout_s)

        with self._engine._check_gate.acquire(deadline=deadline):
            rem_slot = max(0.0, deadline - time.monotonic())
            with self._acquire_ephemeral_slot(layer, timeout_s=rem_slot) as rec:
                with rec.fs_lock, self._engine._scheduler.acquire_non_build_access(rec.workspace_id, wait_s=eff_wait):
                    rel = self._prepare_ephemeral_file(rec, file_name, content)
                    try:
                        rem_acquire = max(0.1, deadline - time.monotonic())
                        with self._engine._lsp_pool.acquire(rec, timeout_s=rem_acquire) as sess:
                            try:
                                rem_call = max(0.1, deadline - time.monotonic())
                                res = self._engine._run_lsp_call(
                                    rec,
                                    "ephemeral-check",
                                    rel,
                                    lambda: sess.check(
                                        rel,
                                        content=content,
                                        timeout=rem_call,
                                        retry_on_crash=True,
                                        cancel_check=cancel_check,
                                    ),
                                )
                                if res.recovered:
                                    self._engine._record_lsp_recovery(rec)
                            finally:
                                if rel != "Scratch.lean" and sess.is_alive():
                                    with contextlib.suppress(Exception):
                                        sess.close_file(rel)
                    finally:
                        if rel != "Scratch.lean":
                            (rec.path / rel).unlink(missing_ok=True)
                            purge_module_artifacts(rec.path, rel)
                    rec.touch()
                    if content_sha is not None and cache_cap > 0 and not res.recovered:
                        store_key = (
                            rec.layer.toolchain,
                            rec.layer.name,
                            self._ephemeral_layer_identity(rec.layer),
                            rel,
                            content_sha,
                        )
                        with self._cache_lock:
                            self._cache[store_key] = res
                            self._cache.move_to_end(store_key)
                            while len(self._cache) > cache_cap:
                                self._cache.popitem(last=False)
                    return rec.layer, res

    def query_goal_ephemeral(
        self,
        base_layer: str,
        content: str,
        line: int,
        col: int | None = None,
        *,
        toolchain: str | None = None,
        file_name: str = "Scratch.lean",
        timeout_s: float = 30.0,
        busy_wait_s: float | None = None,
        cancel_check: Callable[[], bool] | None = None,
    ) -> tuple[LayerSpec, list[str] | dict[str, list[str]]]:
        """Statelessly query tactic goals at 1-indexed `(line, col)` or line-only against a warm base layer."""
        self._engine._require_not_draining()
        self._engine._touch_activity()
        if col is None:
            if isinstance(line, bool) or not isinstance(line, int) or line < 1:
                raise ApiError(400, "invalid_request", f"line must be >= 1, got {line}")
        elif isinstance(line, bool) or isinstance(col, bool) or not isinstance(line, int) or not isinstance(col, int) or line < 1 or col < 1:
            raise ApiError(400, "invalid_request", f"line and col must be >= 1, got ({line}, {col})")
        rel = self._validate_ephemeral_relpath(file_name)
        layer = self._resolve_layer_for_ephemeral(base_layer, toolchain)
        self._check_ephemeral_shadows_base_module(layer, rel)
        eff_wait = self._engine.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        deadline = time.monotonic() + max(0.0, timeout_s)

        with self._engine._check_gate.acquire(deadline=deadline):
            rem_slot = max(0.0, deadline - time.monotonic())
            with self._acquire_ephemeral_slot(layer, timeout_s=rem_slot) as rec:
                with rec.fs_lock, self._engine._scheduler.acquire_non_build_access(rec.workspace_id, wait_s=eff_wait):
                    rel = self._prepare_ephemeral_file(rec, file_name, content)
                    try:
                        rem_acquire = max(0.1, deadline - time.monotonic())
                        with self._engine._lsp_pool.acquire(rec, timeout_s=rem_acquire) as sess:
                            try:
                                rem_call = max(0.1, deadline - time.monotonic())
                                if col is None:
                                    goals: list[str] | dict[str, list[str]] = self._engine._run_lsp_call(
                                        rec,
                                        "ephemeral-goal",
                                        rel,
                                        lambda: sess.goal_for_line(
                                            rel,
                                            line,
                                            content=content,
                                            timeout=rem_call,
                                            cancel_check=cancel_check,
                                        ),
                                    )
                                else:
                                    goals = self._engine._run_lsp_call(
                                        rec,
                                        "ephemeral-goal",
                                        rel,
                                        lambda: sess.goal(
                                            rel,
                                            line,
                                            col,
                                            content=content,
                                            timeout=rem_call,
                                            cancel_check=cancel_check,
                                        ),
                                    )
                            finally:
                                if rel != "Scratch.lean" and sess.is_alive():
                                    with contextlib.suppress(Exception):
                                        sess.close_file(rel)
                    finally:
                        if rel != "Scratch.lean":
                            (rec.path / rel).unlink(missing_ok=True)
                            purge_module_artifacts(rec.path, rel)
                    rec.touch()
                    return rec.layer, goals
