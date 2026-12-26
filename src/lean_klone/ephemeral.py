"""Stateless ephemeral Lean checking and goal queries over pooled scratch workspaces.

Extracted from `CompileServerEngine` to encapsulate per-layer ephemeral slot pooling,
scratch file preparation, and stateless `check_ephemeral` / `query_goal_ephemeral` execution.
"""

from __future__ import annotations

import contextlib
from pathlib import Path
import re
import threading
import time
from typing import Any, Callable

from .custodian import WorkspaceCustodian, purge_module_artifacts, validate_workspace_relpath
from .lsp import LspCheckResult
from .store import PROTECTED_METADATA_FILES, ApiError, LayerSpec


class EphemeralRunner:
    """Runs stateless Lean checks and goal queries using bounded per-layer scratch workspace pools."""

    def __init__(self, engine: Any) -> None:
        self._engine = engine
        self._ephemeral_cond = threading.Condition()
        self._ephemeral_busy_slots: dict[tuple[str, str], set[int]] = {}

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

    def _prepare_ephemeral_file(self, rec: WorkspaceCustodian, file_name: str, content: str) -> str:
        rel = validate_workspace_relpath(file_name)
        if not rel.endswith(".lean"):
            raise ApiError(400, "invalid_request", f"ephemeral file must end with '.lean': {file_name!r}")
        if rel in PROTECTED_METADATA_FILES or Path(rel).name in PROTECTED_METADATA_FILES:
            raise ApiError(400, "invalid_request", f"cannot overwrite protected project metadata file: {rel!r}")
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
        layer = self._resolve_layer_for_ephemeral(base_layer, toolchain)
        eff_wait = self._engine.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        deadline = time.monotonic() + max(0.0, timeout_s)

        with self._engine._check_gate.acquire(deadline=deadline):
            rem_slot = max(0.0, deadline - time.monotonic())
            with self._acquire_ephemeral_slot(layer, timeout_s=rem_slot) as rec:
                with rec.fs_lock, self._engine._scheduler.acquire_non_build_access(rec.workspace_id, wait_s=eff_wait):
                    rel = self._prepare_ephemeral_file(rec, file_name, content)
                    rem_acquire = max(0.1, deadline - time.monotonic())
                    with self._engine._lsp_pool.acquire(rec, timeout_s=rem_acquire) as sess:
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
                    rec.touch()
                    return layer, res

    def query_goal_ephemeral(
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
        cancel_check: Callable[[], bool] | None = None,
    ) -> tuple[LayerSpec, list[str]]:
        """Statelessly query tactic goals at 1-indexed `(line, col)` against a warm base layer."""
        self._engine._require_not_draining()
        self._engine._touch_activity()
        if line < 1 or col < 1:
            raise ApiError(400, "invalid_request", f"line and col must be >= 1, got ({line}, {col})")
        layer = self._resolve_layer_for_ephemeral(base_layer, toolchain)
        eff_wait = self._engine.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        deadline = time.monotonic() + max(0.0, timeout_s)

        with self._engine._check_gate.acquire(deadline=deadline):
            rem_slot = max(0.0, deadline - time.monotonic())
            with self._acquire_ephemeral_slot(layer, timeout_s=rem_slot) as rec:
                with rec.fs_lock, self._engine._scheduler.acquire_non_build_access(rec.workspace_id, wait_s=eff_wait):
                    rel = self._prepare_ephemeral_file(rec, file_name, content)
                    rem_acquire = max(0.1, deadline - time.monotonic())
                    with self._engine._lsp_pool.acquire(rec, timeout_s=rem_acquire) as sess:
                        rem_call = max(0.1, deadline - time.monotonic())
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
                    rec.touch()
                    return layer, goals
