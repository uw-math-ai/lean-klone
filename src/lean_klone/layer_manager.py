"""Layer, toolchain, shared-packages, and synthetic-environment lifecycle manager.

Extracted from `CompileServerEngine` to keep layer/toolchain registration, lazy layer
unpacking + LRU eviction, shared-packages staging, synthetic environment provisioning,
and workspace layer promotion cleanly encapsulated behind `LayerManager`.
"""

from __future__ import annotations

import contextlib
import errno
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import threading
import time
from typing import Any, Callable, Mapping, Sequence
from urllib.parse import urlparse
import uuid

from .env_provisioner import EnvironmentProvisioner, _GIT_REV_RE
from .packs import (
    copy_tree_skipping_symlinks,
    discover_exported_promoted_layers,
    export_promoted_layer_archive,
    extract_archive_portable,
    manifest_pins_are_subset,
    read_manifest_package_pins,
)
from .store import (
    ApiError,
    LayerSpec,
    LazyLayerSpec,
    TrustedBaseLayer,
    UntrustedDerivedLayer,
    populate_shared_packages_dir,
    refresh_packages_git_index,
    run_trusted_command,
)
from .validation import ValidationError, validate_identifier, validate_version_tag

_LAZY_LAYER_OK_SENTINEL = ".lk-layer.ok"


def validate_layer_config(
    layers: Sequence[LayerSpec],
    lazy_layers: Sequence[LazyLayerSpec],
    toolchains: Mapping[str, Path],
) -> None:
    """Validate `ServerConfig` toolchains, eager layers, and lazy layers for consistency."""
    if not layers and not lazy_layers:
        raise ValidationError("ServerConfig requires at least one registered base layer or lazy layer")
    if not toolchains:
        raise ValidationError("ServerConfig requires at least one registered toolchain")
    for tag, tc_path in toolchains.items():
        validate_version_tag(tag)
        if not Path(tc_path).is_dir():
            raise ValidationError(f"toolchain directory does not exist for {tag}: {tc_path}")
    eager_keys: set[tuple[str, str]] = set()
    for layer in layers:
        if layer.toolchain not in toolchains:
            raise ValidationError(
                f"layer {layer.name!r} requires toolchain {layer.toolchain!r}, which is not registered"
            )
        eager_keys.add((layer.toolchain, layer.name))
    seen_lazy: set[tuple[str, str]] = set()
    for lazy in lazy_layers:
        if not isinstance(lazy, LazyLayerSpec):
            raise ValidationError(f"lazy_layers entries must be LazyLayerSpec, got {type(lazy).__name__}")
        if lazy.toolchain not in toolchains:
            raise ValidationError(
                f"lazy layer {lazy.name!r} requires toolchain {lazy.toolchain!r}, which is not registered"
            )
        if not lazy.archive_path.is_file():
            raise ValidationError(f"lazy layer archive does not exist: {lazy.archive_path}")
        key = (lazy.toolchain, lazy.name)
        if key in eager_keys:
            raise ValidationError(f"layer ({lazy.toolchain}, {lazy.name}) cannot be registered as both eager and lazy")
        if key in seen_lazy:
            raise ValidationError(f"duplicate lazy layer ({lazy.toolchain}, {lazy.name})")
        seen_lazy.add(key)


class LayerManager:
    """Thread-safe registry and lifecycle manager for toolchains, base layers, and derived layers."""

    def __init__(
        self,
        engine: Any,
        *,
        env_builder: Callable[[Path, str, Sequence[Mapping[str, str]], Path, bool], None] | None = None,
        extract_archive_fn: Callable[..., Path] | None = None,
        run_trusted_fn: Callable[..., int] | None = None,
    ) -> None:
        self._engine = engine
        self._env_builder = env_builder
        self._extract_archive_fn = extract_archive_fn or extract_archive_portable
        self._run_trusted_fn = run_trusted_fn or run_trusted_command

        cfg = engine.config
        self._toolchains: dict[str, Path] = {k: Path(v).resolve() for k, v in cfg.toolchains.items()}
        self._layers: dict[tuple[str, str], LayerSpec] = {(l.toolchain, l.name): l for l in cfg.layers}
        self._lazy_layers: dict[tuple[str, str], LazyLayerSpec] = {
            (l.toolchain, l.name): l for l in cfg.lazy_layers
        }
        if cfg.promoted_layers_export_dir is not None:
            export_dir = Path(cfg.promoted_layers_export_dir).resolve()
            if export_dir.is_dir():
                for tar_path, receipt in discover_exported_promoted_layers(export_dir):
                    if receipt.toolchain not in self._toolchains:
                        continue
                    key = (receipt.toolchain, receipt.name)
                    if key in self._layers or key in self._lazy_layers:
                        continue
                    self._lazy_layers[key] = LazyLayerSpec(
                        name=receipt.name,
                        toolchain=receipt.toolchain,
                        archive_path=tar_path,
                        sha256=receipt.sha256,
                        packages=receipt.packages,
                        allow_metadata_overlay=True,
                        layer_kind="untrusted_derived",
                        parent_layer=receipt.parent_layer,
                        source_workspace=receipt.source_workspace,
                        artifact_mode=receipt.artifact_mode,  # type: ignore[arg-type]
                    )
        self._lazy_unpack_dirs: dict[tuple[str, str], Path] = {}
        for key, lazy_spec in self._lazy_layers.items():
            if lazy_spec.unpack_dir is not None:
                self._lazy_unpack_dirs[key] = lazy_spec.unpack_dir.resolve()
            else:
                tc_slug = re.sub(r"[^A-Za-z0-9_-]+", "_", lazy_spec.toolchain)
                self._lazy_unpack_dirs[key] = engine.lazy_layers_dir / f"{lazy_spec.name}-{tc_slug}"
        self._lazy_locks: dict[tuple[str, str], threading.Lock] = {}
        self._lazy_last_used: dict[tuple[str, str], float] = {}
        self._lazy_pins: dict[tuple[str, str], int] = {}
        self._promoted_last_used: dict[tuple[str, str], float] = {
            (lyr.toolchain, lyr.name): engine._started_mono
            for lyr in cfg.layers
            if isinstance(lyr, UntrustedDerivedLayer)
        }
        self._promoted_pins: dict[tuple[str, str], int] = {}
        self._promoting_layer_names: set[str] = set()

        self._ensure_lock = threading.Lock()
        self._shared_packages: dict[tuple[str, str], Path] = {}
        self._shared_packages_locks: dict[tuple[str, str], threading.Lock] = {}
        self._env_provisioner = EnvironmentProvisioner(self)

    def registered_toolchains(self) -> list[str]:
        with self._engine._guard:
            return sorted(self._toolchains.keys())

    def get_toolchain_path(self, tag: str) -> Path:
        with self._engine._guard:
            tc = self._toolchains.get(tag)
        if tc is None:
            raise ApiError(404, "unknown_toolchain", f"toolchain {tag!r} is not registered on this server")
        return tc

    def register_toolchain(self, tag: str, path: Path) -> Path:
        validate_version_tag(tag)
        resolved = Path(path).resolve()
        if not resolved.is_dir():
            raise ValidationError(f"toolchain directory does not exist for {tag}: {resolved}")
        with self._engine._guard:
            self._toolchains[tag] = resolved
        return resolved

    def register_layer(self, spec: LayerSpec) -> LayerSpec:
        with self._engine._guard:
            if spec.toolchain not in self._toolchains:
                raise ValidationError(
                    f"layer {spec.name!r} requires unregistered toolchain {spec.toolchain!r}"
                )
            key = (spec.toolchain, spec.name)
            prev = self._layers.get(key)
            self._layers[key] = spec
            if isinstance(spec, UntrustedDerivedLayer):
                self._promoted_last_used.setdefault(key, time.monotonic())
        if prev is not None and prev.path != spec.path:
            self._engine._materializer.evict_stage_dir(key[0], key[1], only_if_idle=True)
        self._engine.invalidate_ephemeral_cache_for_layer(key)
        return spec

    def active_layer_keys(self) -> list[tuple[str, str]]:
        with self._engine._guard:
            return list(self._layers.keys())

    def get_layer_optional(self, key: tuple[str, str]) -> LayerSpec | None:
        with self._engine._guard:
            return self._layers.get(key)

    def mounted_layer_names_locked(self) -> tuple[str, ...]:
        return tuple(sorted({l.name for l in self._layers.values()}))

    def layer_inventory_locked(self) -> tuple[list[dict[str, Any]], list[str]]:
        items: list[dict[str, Any]] = []
        names: set[str] = set()
        for key, spec in self._layers.items():
            if key in self._lazy_layers:
                continue
            row = spec.to_dict()
            row["mounted"] = True
            row["lazy"] = False
            items.append(row)
            names.add(spec.name)
        for key, lazy_spec in self._lazy_layers.items():
            mat = self._layers.get(key)
            unpack_dir = self._lazy_unpack_dirs[key]
            items.append(lazy_spec.to_dict(mounted=mat is not None, unpack_dir=unpack_dir, materialized=mat))
            names.add(lazy_spec.name)
        return items, sorted(names)

    def layers(self) -> list[dict[str, Any]]:
        with self._engine._guard:
            items, _ = self.layer_inventory_locked()
            return items

    def _lazy_layer_in_use_keys_locked(self) -> set[tuple[str, str]]:
        in_use: set[tuple[str, str]] = {k for k, cnt in self._lazy_pins.items() if cnt > 0}
        for ws in self._engine._workspaces.values():
            in_use.add((ws.layer.toolchain, ws.layer.name))
            if isinstance(ws.layer, UntrustedDerivedLayer) and ws.layer.parent_layer is not None:
                in_use.add(ws.layer.parent_layer)
        for lyr in self._layers.values():
            if isinstance(lyr, UntrustedDerivedLayer) and lyr.parent_layer is not None:
                in_use.add(lyr.parent_layer)
        return in_use

    def _evict_lazy_layers_if_needed(self, *, exclude_key: tuple[str, str] | None = None) -> list[tuple[str, str]]:
        cap = self._engine.config.max_lazy_layers
        if cap is None:
            return []
        evicted: list[tuple[str, str]] = []
        skipped: set[tuple[str, str]] = set()
        while True:
            with self._engine._guard:
                mounted_lazy = [k for k in self._lazy_layers if k in self._layers]
                if len(mounted_lazy) <= cap:
                    break
                in_use = self._lazy_layer_in_use_keys_locked()
                if exclude_key is not None:
                    in_use.add(exclude_key)
                candidates = [k for k in mounted_lazy if k not in in_use and k not in skipped]
                if not candidates:
                    break
                victim = min(candidates, key=lambda k: self._lazy_last_used.get(k, 0.0))
                victim_lock = self._lazy_locks.setdefault(victim, threading.Lock())
                unpack_dir = self._lazy_unpack_dirs[victim]

            did_evict = False
            shared_parent: Path | None = None
            shared_lock: threading.Lock | None = None
            with victim_lock:
                with self._engine._guard:
                    mounted_lazy = [k for k in self._lazy_layers if k in self._layers]
                    in_use = self._lazy_layer_in_use_keys_locked()
                    if exclude_key is not None:
                        in_use.add(exclude_key)
                    if len(mounted_lazy) > cap and victim in self._layers and victim not in in_use:
                        self._layers.pop(victim, None)
                        self._lazy_last_used.pop(victim, None)
                        shared_dir = self._shared_packages.pop(victim, None)
                        if shared_dir is not None:
                            shared_parent = shared_dir.parent
                            shared_lock = self._shared_packages_locks.get(victim)
                        did_evict = True

                if did_evict:
                    unpack_dir.parent.mkdir(parents=True, exist_ok=True)
                    lock_path = unpack_dir.parent / f"{unpack_dir.name}.lock"
                    with lock_path.open("a+") as lock_fh:
                        fcntl.flock(lock_fh.fileno(), fcntl.LOCK_EX)
                        try:
                            if unpack_dir.exists():
                                shutil.rmtree(unpack_dir, ignore_errors=True)
                        finally:
                            fcntl.flock(lock_fh.fileno(), fcntl.LOCK_UN)
                    if shared_parent is not None:
                        if shared_lock is not None:
                            with shared_lock:
                                shutil.rmtree(shared_parent, ignore_errors=True)
                        else:
                            shutil.rmtree(shared_parent, ignore_errors=True)
                    self._engine._materializer.evict_stage_dir(victim[0], victim[1], only_if_idle=True)
                    self._engine.invalidate_ephemeral_cache_for_layer(victim)
                    evicted.append(victim)
                else:
                    skipped.add(victim)
        return evicted

    def _materialize_lazy_layer(self, key: tuple[str, str], *, pin: bool = False) -> LayerSpec:
        with self._engine._guard:
            existing = self._layers.get(key)
            if existing is not None:
                now_mono = time.monotonic()
                if key in self._lazy_layers:
                    self._lazy_last_used[key] = now_mono
                    if pin:
                        self._lazy_pins[key] = self._lazy_pins.get(key, 0) + 1
                if isinstance(existing, UntrustedDerivedLayer):
                    self._promoted_last_used[key] = now_mono
                    if pin:
                        self._promoted_pins[key] = self._promoted_pins.get(key, 0) + 1
                return existing
            lazy_spec = self._lazy_layers.get(key)
            if lazy_spec is None:
                avail, avail_names = self.layer_inventory_locked()
                raise ApiError(
                    404,
                    "unknown_layer",
                    f"layer ({key[0]}, {key[1]}) is not registered on this server",
                    details={"available_layers": avail_names, "available": avail},
                )
            layer_lock = self._lazy_locks.setdefault(key, threading.Lock())
            unpack_dir = self._lazy_unpack_dirs[key]

        did_materialize = False
        with contextlib.ExitStack() as stack:
            parent_shared_pkgs: Path | None = None
            if lazy_spec.parent_layer is not None:
                if lazy_spec.parent_layer == key:
                    raise ApiError(
                        400,
                        "invalid_layer_archive",
                        f"lazy layer {lazy_spec.name!r} references itself as parent_layer",
                    )
                parent_tc, parent_name = lazy_spec.parent_layer
                parent_spec = stack.enter_context(self.pinned_layer(parent_tc, parent_name))
                parent_shared_pkgs = self.ensure_shared_packages(parent_spec)

            with layer_lock:
                with self._engine._guard:
                    existing = self._layers.get(key)
                    if existing is not None:
                        now_mono = time.monotonic()
                        self._lazy_last_used[key] = now_mono
                        if pin:
                            self._lazy_pins[key] = self._lazy_pins.get(key, 0) + 1
                        if isinstance(existing, UntrustedDerivedLayer):
                            self._promoted_last_used[key] = now_mono
                            if pin:
                                self._promoted_pins[key] = self._promoted_pins.get(key, 0) + 1
                        return existing

                unpack_dir.parent.mkdir(parents=True, exist_ok=True)
                lock_path = unpack_dir.parent / f"{unpack_dir.name}.lock"
                sentinel = unpack_dir / _LAZY_LAYER_OK_SENTINEL
                with lock_path.open("a+") as lock_fh:
                    fcntl.flock(lock_fh.fileno(), fcntl.LOCK_EX)
                    try:
                        if not sentinel.is_file():
                            self._engine._require_scratch_headroom()
                            tmp_dir = Path(
                                tempfile.mkdtemp(prefix=f".{unpack_dir.name}.unpack-", dir=unpack_dir.parent)
                            )
                            try:
                                try:
                                    self._extract_archive_fn(lazy_spec.archive_path, tmp_dir)
                                except ValidationError as exc:
                                    raise ApiError(400, "invalid_layer_archive", str(exc)) from exc
                                except OSError as exc:
                                    if exc.errno == errno.ENOSPC:
                                        raise ApiError(
                                            507,
                                            "scratch_full",
                                            f"no space left on device while unpacking lazy layer {lazy_spec.name!r}: {exc}",
                                            retryable=True,
                                        ) from exc
                                    raise ApiError(
                                        500,
                                        "lazy_layer_unpack_failed",
                                        f"failed to unpack lazy layer {lazy_spec.name!r}: {exc}",
                                        retryable=True,
                                    ) from exc

                                entries = list(tmp_dir.iterdir())
                                if (
                                    not (tmp_dir / "lean-toolchain").is_file()
                                    and len(entries) == 1
                                    and entries[0].is_dir()
                                    and not entries[0].is_symlink()
                                ):
                                    extracted_root = entries[0]
                                else:
                                    extracted_root = tmp_dir
                                (extracted_root / _LAZY_LAYER_OK_SENTINEL).write_text("ok\n", encoding="utf-8")
                                if unpack_dir.exists():
                                    shutil.rmtree(unpack_dir)
                                extracted_root.rename(unpack_dir)
                            finally:
                                if tmp_dir.exists():
                                    shutil.rmtree(tmp_dir, ignore_errors=True)

                        if parent_shared_pkgs is not None:
                            (unpack_dir / ".lake").mkdir(exist_ok=True)
                            pkgs_link = unpack_dir / ".lake" / "packages"
                            if pkgs_link.is_symlink():
                                try:
                                    same_target = (
                                        pkgs_link.exists() and pkgs_link.resolve() == parent_shared_pkgs.resolve()
                                    )
                                except OSError:
                                    same_target = False
                                if not same_target:
                                    pkgs_link.unlink(missing_ok=True)
                                    os.symlink(parent_shared_pkgs, pkgs_link)
                            elif not pkgs_link.exists():
                                os.symlink(parent_shared_pkgs, pkgs_link)

                        if lazy_spec.layer_kind == "untrusted_derived":
                            materialized: LayerSpec = UntrustedDerivedLayer(
                                name=lazy_spec.name,
                                toolchain=lazy_spec.toolchain,
                                path=unpack_dir,
                                sha256=lazy_spec.sha256,
                                packages=lazy_spec.packages,
                                allow_metadata_overlay=True,
                                parent_layer=lazy_spec.parent_layer,
                                source_workspace=lazy_spec.source_workspace,
                                artifact_mode=lazy_spec.artifact_mode,
                            )
                        else:
                            materialized = TrustedBaseLayer(
                                name=lazy_spec.name,
                                toolchain=lazy_spec.toolchain,
                                path=unpack_dir,
                                sha256=lazy_spec.sha256,
                                packages=lazy_spec.packages,
                                allow_metadata_overlay=lazy_spec.allow_metadata_overlay,
                                lake_config_file=lazy_spec.lake_config_file,
                            )
                        with self._engine._guard:
                            self._layers[key] = materialized
                            now_mono = time.monotonic()
                            self._lazy_last_used[key] = now_mono
                            if pin:
                                self._lazy_pins[key] = self._lazy_pins.get(key, 0) + 1
                            if isinstance(materialized, UntrustedDerivedLayer):
                                self._promoted_last_used[key] = now_mono
                                if pin:
                                    self._promoted_pins[key] = self._promoted_pins.get(key, 0) + 1
                        did_materialize = True
                    finally:
                        fcntl.flock(lock_fh.fileno(), fcntl.LOCK_UN)

        if did_materialize:
            self._evict_lazy_layers_if_needed(exclude_key=key)
        return materialized

    @staticmethod
    def _dec_pin(pins: dict[tuple[str, str], int], key: tuple[str, str]) -> None:
        cur = pins.get(key, 0)
        if cur <= 1:
            pins.pop(key, None)
        else:
            pins[key] = cur - 1

    @contextlib.contextmanager
    def pinned_layer(self, toolchain: str, base_layer: str) -> Any:
        key = (toolchain, base_layer)
        spec = self._materialize_lazy_layer(key, pin=True)
        is_lazy = key in self._lazy_layers
        is_promoted = isinstance(spec, UntrustedDerivedLayer)
        try:
            yield spec
        finally:
            if is_lazy or is_promoted:
                with self._engine._guard:
                    if is_lazy:
                        self._dec_pin(self._lazy_pins, key)
                    if is_promoted:
                        self._dec_pin(self._promoted_pins, key)

    def pin_promoted_for_delete_locked(self, rec: Any) -> tuple[str, str] | None:
        """Pin a workspace's promoted layer while the workspace is being reclaimed (caller holds `_guard`)."""
        if not isinstance(rec.layer, UntrustedDerivedLayer):
            return None
        key = (rec.layer.toolchain, rec.layer.name)
        self._promoted_pins[key] = self._promoted_pins.get(key, 0) + 1
        with rec.meta_lock:
            ws_last_mono = rec.last_used_mono
        self._promoted_last_used[key] = max(self._promoted_last_used.get(key, 0.0), ws_last_mono)
        return key

    def unpin_promoted_locked(self, key: tuple[str, str]) -> None:
        self._dec_pin(self._promoted_pins, key)

    def _is_idle_ephemeral_ws_locked(self, ws: Any, busy_slots: Mapping[tuple[str, str], set[int]]) -> bool:
        ws_key = (ws.layer.toolchain, ws.layer.name)
        slot = self._engine._ephemeral.parse_ephemeral_slot(ws.workspace_id, ws_key)
        return (
            slot is not None
            and slot not in busy_slots.get(ws_key, ())
            and ws.workspace_id not in self._engine._deleting_workspaces
        )

    def _classify_promoted_layer_refs_locked(
        self, key: tuple[str, str]
    ) -> tuple[list[str], list[str], list[str], int]:
        """Return `(blocking_ws_refs, idle_ephemeral_ws_refs, derived_refs, active_pins)`.

        Must be called with `self._engine._guard` held (lock order: `_guard` -> `_ephemeral_cond`).
        """
        eph = self._engine._ephemeral
        busy_slots = eph.busy_slots_snapshot()
        blocking_ws: set[str] = set()
        idle_ephemeral_ws: list[str] = []
        for ws in self._engine._workspaces.values():
            ws_key = (ws.layer.toolchain, ws.layer.name)
            matches_direct = ws_key == key
            matches_parent = isinstance(ws.layer, UntrustedDerivedLayer) and ws.layer.parent_layer == key
            if not (matches_direct or matches_parent):
                continue
            if matches_direct and self._is_idle_ephemeral_ws_locked(ws, busy_slots):
                idle_ephemeral_ws.append(ws.workspace_id)
            else:
                blocking_ws.add(ws.workspace_id)
        for slot in sorted(busy_slots.get(key, ())):
            blocking_ws.add(eph.ephemeral_ws_id(key[0], key[1], slot))
        derived_refs = sorted(
            other.name
            for k2, other in self._layers.items()
            if k2 != key and isinstance(other, UntrustedDerivedLayer) and other.parent_layer == key
        )
        return sorted(blocking_ws), sorted(idle_ephemeral_ws), derived_refs, self._promoted_pins.get(key, 0)

    def _promoted_layer_in_use_keys_locked(self) -> set[tuple[str, str]]:
        busy_slots = self._engine._ephemeral.busy_slots_snapshot()
        in_use: set[tuple[str, str]] = {k for k, cnt in self._promoted_pins.items() if cnt > 0}
        in_use.update(busy_slots.keys())
        for ws in self._engine._workspaces.values():
            if not self._is_idle_ephemeral_ws_locked(ws, busy_slots):
                in_use.add((ws.layer.toolchain, ws.layer.name))
            if isinstance(ws.layer, UntrustedDerivedLayer) and ws.layer.parent_layer is not None:
                in_use.add(ws.layer.parent_layer)
        for lyr in self._layers.values():
            if isinstance(lyr, UntrustedDerivedLayer) and lyr.parent_layer is not None:
                in_use.add(lyr.parent_layer)
        return in_use

    def _pop_promoted_layer_locked(
        self, key: tuple[str, str]
    ) -> tuple[UntrustedDerivedLayer, Path | None, threading.Lock | None]:
        spec = self._layers.pop(key)
        assert isinstance(spec, UntrustedDerivedLayer)
        self._promoted_last_used.pop(key, None)
        shared_dir = self._shared_packages.pop(key, None)
        own_shared_parent: Path | None = None
        shared_lock: threading.Lock | None = None
        expected_parent = (self._engine.work_root / "shared-packages" / f"{spec.name}-{spec.toolchain}").resolve()
        if shared_dir is not None:
            with contextlib.suppress(OSError):
                if shared_dir.parent.resolve() == expected_parent:
                    own_shared_parent = shared_dir.parent
                    shared_lock = self._shared_packages_locks.get(key)
        return spec, own_shared_parent, shared_lock

    def _pop_promoted_layer_with_idle_ephemerals_locked(
        self, key: tuple[str, str], idle_ws_ids: Sequence[str]
    ) -> tuple[UntrustedDerivedLayer, Path | None, threading.Lock | None, list[Any]]:
        reap_recs: list[Any] = []
        for ws_id in idle_ws_ids:
            rec = self._engine._workspaces.pop(ws_id, None)
            if rec is not None:
                self._engine._deleting_workspaces.add(ws_id)
                reap_recs.append(rec)
        self._engine._ephemeral.clear_idle_slot_bucket(key)
        spec, own_shared_parent, shared_lock = self._pop_promoted_layer_locked(key)
        return spec, own_shared_parent, shared_lock, reap_recs

    def _reclaim_detached_workspaces(self, recs: Sequence[Any], *, reason: str) -> None:
        for rec in recs:
            try:
                rec.reclaim(
                    cancel_builds=lambda ws, r: self._engine._cancel_workspace_builds(ws, reason=r),
                    evict_lsp=lambda ws: self._engine._lsp_pool.evict(ws, only_if_idle=False),
                    acquire_non_build=lambda ws, wait_s: self._engine._scheduler.acquire_non_build_access(
                        ws, wait_s=wait_s
                    ),
                    reason=reason,
                )
            except Exception:
                with contextlib.suppress(Exception):
                    self._engine._lsp_pool.evict(rec.workspace_id, only_if_idle=False)
                with contextlib.suppress(OSError):
                    shutil.rmtree(rec.path, ignore_errors=True)
            finally:
                with self._engine._guard:
                    self._engine._deleting_workspaces.discard(rec.workspace_id)

    def _cleanup_promoted_layer_files(
        self, spec: UntrustedDerivedLayer, own_shared_parent: Path | None, shared_lock: threading.Lock | None
    ) -> None:
        promoted_root = self._engine.promoted_layers_dir.resolve()
        try:
            resolved_layer = spec.path.resolve()
        except OSError:
            resolved_layer = spec.path
        if resolved_layer != promoted_root and resolved_layer.is_relative_to(promoted_root):
            shutil.rmtree(spec.path, ignore_errors=True)
        if own_shared_parent is not None:
            lock_ctx = shared_lock if shared_lock is not None else contextlib.nullcontext()
            with lock_ctx:
                shutil.rmtree(own_shared_parent, ignore_errors=True)

    def _resolve_registered_key_locked(self, name: str, toolchain: str | None) -> tuple[str, str]:
        if toolchain is not None:
            key = (toolchain, name)
            if key in self._layers or key in self._lazy_layers:
                return key
            avail, avail_names = self.layer_inventory_locked()
            raise ApiError(
                404, "unknown_layer", f"layer ({toolchain}, {name}) is not registered on this server",
                details={"available_layers": avail_names, "available": avail},
            )
        matched = sorted({*(k for k in self._layers if k[1] == name), *(k for k in self._lazy_layers if k[1] == name)})
        if not matched:
            avail, avail_names = self.layer_inventory_locked()
            raise ApiError(
                404, "unknown_layer", f"no registered layer named {name!r}",
                details={"available_layers": avail_names, "available": avail},
            )
        if len(matched) > 1:
            tcs = ", ".join(sorted(tc for tc, _ in matched))
            raise ApiError(
                400, "ambiguous_layer",
                f"layer {name!r} is registered for multiple toolchains ({tcs}); pass toolchain explicitly",
            )
        return matched[0]

    def evict_promoted_layers_if_needed(
        self, *, exclude_key: tuple[str, str] | None = None
    ) -> list[tuple[str, str]]:
        cap = self._engine.config.max_promoted_layers
        if cap is None:
            return []
        evicted: list[tuple[str, str]] = []
        while True:
            with self._engine._guard:
                promoted_keys = [
                    k
                    for k, lyr in self._layers.items()
                    if isinstance(lyr, UntrustedDerivedLayer) and k not in self._lazy_layers
                ]
                if len(promoted_keys) <= cap:
                    break
                in_use = self._promoted_layer_in_use_keys_locked()
                if exclude_key is not None:
                    in_use.add(exclude_key)
                candidates = [k for k in promoted_keys if k not in in_use]
                if not candidates:
                    break
                victim = min(candidates, key=lambda k: (self._promoted_last_used.get(k, 0.0), k))
                blocking_ws, idle_eph_ws, derived_refs, pins = self._classify_promoted_layer_refs_locked(victim)
                if blocking_ws or derived_refs or pins > 0:
                    break
                spec, own_shared_parent, shared_lock, reap_recs = (
                    self._pop_promoted_layer_with_idle_ephemerals_locked(victim, idle_eph_ws)
                )
            self._reclaim_detached_workspaces(reap_recs, reason="layer_evicted")
            self._cleanup_promoted_layer_files(spec, own_shared_parent, shared_lock)
            self._engine._materializer.evict_stage_dir(victim[0], victim[1], only_if_idle=True)
            self._engine.invalidate_ephemeral_cache_for_layer(victim)
            evicted.append(victim)
        if evicted:
            self._evict_lazy_layers_if_needed()
        return evicted

    def delete_layer(self, name: str, *, toolchain: str | None = None) -> dict[str, Any]:
        """Delete an unreferenced promoted (`UntrustedDerivedLayer`) layer from memory and scratch."""
        self._engine._touch_activity()
        try:
            validate_identifier(name, "layer.name")
            if toolchain is not None:
                validate_version_tag(toolchain)
        except ValidationError as exc:
            raise ApiError(400, "invalid_request", str(exc)) from exc

        with self._engine._guard:
            key = self._resolve_registered_key_locked(name, toolchain)
            spec = self._layers.get(key)
            if not isinstance(spec, UntrustedDerivedLayer):
                raise ApiError(
                    403, "cannot_delete_base_layer",
                    f"layer {name!r} is a trusted base layer and cannot be deleted",
                    details={"layer": name, "toolchain": key[0]},
                )
            ws_refs, idle_eph_ws, derived_refs, pins = self._classify_promoted_layer_refs_locked(key)
            if ws_refs or derived_refs or pins > 0:
                raise ApiError(
                    409, "layer_in_use",
                    f"layer {spec.name!r} is still referenced and cannot be deleted",
                    details={
                        "layer": spec.name,
                        "toolchain": spec.toolchain,
                        "workspaces": ws_refs,
                        "derived_layers": derived_refs,
                        "active_pins": pins,
                    },
                )
            popped, own_shared_parent, shared_lock, reap_recs = (
                self._pop_promoted_layer_with_idle_ephemerals_locked(key, idle_eph_ws)
            )

        self._reclaim_detached_workspaces(reap_recs, reason="layer_deleted")
        self._cleanup_promoted_layer_files(popped, own_shared_parent, shared_lock)
        self._engine._materializer.evict_stage_dir(key[0], key[1], only_if_idle=True)
        self._engine.invalidate_ephemeral_cache_for_layer(key)
        self._evict_lazy_layers_if_needed()
        return {"ok": True, "deleted": popped.name, "toolchain": popped.toolchain}

    def resolve_layer(self, toolchain: str, base_layer: str) -> LayerSpec:
        return self._materialize_lazy_layer((toolchain, base_layer), pin=False)

    def resolve_layer_by_name(self, base_layer: str, toolchain: str | None = None) -> LayerSpec:
        validate_identifier(base_layer, "base_layer")
        if toolchain is not None:
            return self.resolve_layer(toolchain, base_layer)
        with self._engine._guard:
            tc, name = self._resolve_registered_key_locked(base_layer, None)
        return self.resolve_layer(tc, name)

    def ensure_shared_packages(self, layer: LayerSpec) -> Path | None:
        src_pkgs = layer.path / ".lake" / "packages"
        if not src_pkgs.is_dir():
            return None
        if src_pkgs.is_symlink():
            resolved = src_pkgs.resolve()
            if resolved.is_dir():
                return resolved
        key = (layer.toolchain, layer.name)
        with self._engine._guard:
            existing = self._shared_packages.get(key)
            if existing is not None and existing.is_dir():
                return existing
            lock = self._shared_packages_locks.setdefault(key, threading.Lock())
        with lock:
            with self._engine._guard:
                existing = self._shared_packages.get(key)
            if existing is not None and existing.is_dir():
                return existing
            target_parent = self._engine.work_root / "shared-packages" / f"{layer.name}-{layer.toolchain}"
            target_parent.mkdir(parents=True, exist_ok=True)
            target = target_parent / "packages"
            if target.is_dir() and not target.is_symlink():
                with self._engine._guard:
                    self._shared_packages[key] = target
                return target
            if target.exists() or target.is_symlink():
                if target.is_symlink() or target.is_file():
                    target.unlink(missing_ok=True)
                else:
                    shutil.rmtree(target, ignore_errors=True)
            stage = target_parent / f".packages-stage-{uuid.uuid4().hex[:8]}"
            try:
                copied_across_fs = populate_shared_packages_dir(src_pkgs, stage)
                refresh_packages_git_index(
                    stage,
                    detach_hardlinks=not copied_across_fs,
                    skip_if_trustctime_false=not copied_across_fs,
                )
                stage.rename(target)
            finally:
                if stage.exists():
                    shutil.rmtree(stage, ignore_errors=True)
            with self._engine._guard:
                self._shared_packages[key] = target
            return target

    def _validate_ensure_packages(self, packages: Sequence[Mapping[str, Any]]) -> list[dict[str, str]]:
        return self._env_provisioner.validate_ensure_packages(packages)

    def _ensure_toolchain_loaded(self, toolchain: str) -> Path:
        return self._env_provisioner.ensure_toolchain_loaded(toolchain)

    def default_build_synthetic_env(
        self,
        env_dir: Path,
        toolchain: str,
        packages: Sequence[Mapping[str, str]],
        lean_home: Path,
        fetch_mathlib_cache: bool,
    ) -> None:
        self._env_provisioner.default_build_synthetic_env(
            env_dir, toolchain, packages, lean_home, fetch_mathlib_cache
        )

    def ensure_environment(
        self,
        *,
        toolchain: str,
        packages: Sequence[Mapping[str, Any]],
        name: str | None = None,
        force: bool = False,
        fetch_mathlib_cache: bool = True,
    ) -> dict[str, Any]:
        """Ensure a dependency base layer exists for `(toolchain, packages)` with HPC headroom advisory."""
        return self._env_provisioner.ensure_environment(
            toolchain=toolchain,
            packages=packages,
            name=name,
            force=force,
            fetch_mathlib_cache=fetch_mathlib_cache,
        )

    def promote_workspace_layer(
        self,
        workspace_id: str,
        *,
        name: str | None = None,
        busy_wait_s: float | None = None,
        export: bool = False,
    ) -> dict[str, Any]:
        """Promote a warm workspace's built `.lake/build` into a strictly immutable `UntrustedDerivedLayer`."""
        self._engine._require_not_draining()
        self._engine._require_scratch_headroom()
        self._engine._touch_activity()
        if export and self._engine.config.promoted_layers_export_dir is None:
            raise ApiError(
                400,
                "invalid_request",
                "cannot export promoted layer: no promoted_layers_export_dir is configured on this server",
            )
        rec = self._engine._require_workspace(workspace_id)
        eff_wait = self._engine.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        t0 = time.monotonic()

        with rec.fs_lock, self._engine._scheduler.acquire_non_build_access(workspace_id, wait_s=eff_wait):
            with rec.meta_lock:
                if rec.reclaimed:
                    raise ApiError(
                        404,
                        "workspace_not_found",
                        f"workspace {workspace_id!r} does not exist on this server; sync it first",
                        retryable=True,
                    )
                if rec.dirty:
                    raise ApiError(
                        409,
                        "workspace_dirty",
                        f"workspace {workspace_id!r} suffered an interrupted sync; run a full sync to repair it",
                        retryable=True,
                        details={"workspace_id": workspace_id},
                    )
            manifest_sha = rec.current_manifest_digest()
            layer_name = name.strip() if name else f"promoted-{workspace_id[:28]}-{manifest_sha[:8]}"
            try:
                validate_identifier(layer_name, "name")
            except ValidationError as exc:
                raise ApiError(400, "invalid_request", str(exc)) from exc

            key = (rec.layer.toolchain, layer_name)
            dst = self._engine.promoted_layers_dir / layer_name

            def _dup_error() -> ApiError:
                return ApiError(
                    409,
                    "layer_already_exists",
                    f"layer {layer_name!r} already exists; layers are immutable — choose a new snapshot name",
                    details={"layer": layer_name, "toolchain": rec.layer.toolchain},
                )

            with self._engine._guard:
                if key in self._layers or key in self._lazy_layers or layer_name in self._promoting_layer_names or dst.exists():
                    raise _dup_error()
                self._promoting_layer_names.add(layer_name)

            try:
                trusted_parent = self._engine._materializer.resolve_trusted_layer(rec.layer)
                parent_key = (trusted_parent.toolchain, trusted_parent.name) if trusted_parent is not None else None
                shared_pkgs = self.ensure_shared_packages(rec.layer)

                stage = self._engine.promoted_layers_dir / f".stage-{layer_name}-{uuid.uuid4().hex[:8]}"
                stage.mkdir(parents=True, exist_ok=True)
                try:
                    for entry in sorted(rec.path.iterdir()):
                        if entry.name in (".git", ".lake") or entry.is_symlink():
                            continue
                        target = stage / entry.name
                        if entry.is_dir():
                            copy_tree_skipping_symlinks(entry, target)
                        elif entry.is_file():
                            shutil.copy2(entry, target, follow_symlinks=False)
                    dst_lake = stage / ".lake"
                    dst_lake.mkdir(exist_ok=True)
                    src_build = rec.path / ".lake" / "build"
                    if src_build.is_dir() and not src_build.is_symlink():
                        copy_tree_skipping_symlinks(src_build, dst_lake / "build")
                    src_config = rec.path / ".lake" / "config"
                    if src_config.is_dir() and not src_config.is_symlink():
                        copy_tree_skipping_symlinks(src_config, dst_lake / "config")
                    if shared_pkgs is not None:
                        os.symlink(shared_pkgs, dst_lake / "packages")
                    elif (rec.path / ".lake" / "packages").is_dir():
                        populate_shared_packages_dir(rec.path / ".lake" / "packages", dst_lake / "packages")

                    if dst.exists():
                        raise _dup_error()
                    try:
                        os.rename(stage, dst)
                    except OSError as exc:
                        if exc.errno in (errno.EEXIST, errno.ENOTEMPTY):
                            raise _dup_error() from exc
                        raise
                finally:
                    if stage.exists():
                        shutil.rmtree(stage, ignore_errors=True)

                pins = read_manifest_package_pins(dst) or dict(rec.layer.packages)
                spec = UntrustedDerivedLayer(
                    name=layer_name,
                    toolchain=rec.layer.toolchain,
                    path=dst,
                    sha256=manifest_sha,
                    packages=pins,
                    allow_metadata_overlay=True,
                    parent_layer=parent_key,
                    source_workspace=workspace_id,
                    artifact_mode=rec.layer.artifact_mode,
                )
                with self._engine._guard:
                    self._layers[key] = spec
                    now_mono = time.monotonic()
                    self._promoted_last_used[key] = now_mono
                    if isinstance(rec.layer, UntrustedDerivedLayer):
                        self._promoted_last_used[(rec.layer.toolchain, rec.layer.name)] = now_mono
            finally:
                with self._engine._guard:
                    self._promoting_layer_names.discard(layer_name)

        self._engine.invalidate_ephemeral_cache_for_layer(key)
        self.evict_promoted_layers_if_needed(exclude_key=key)
        result: dict[str, Any] = {
            "ok": True,
            "layer": spec.to_dict(),
            "elapsed_s": round(time.monotonic() - t0, 3),
        }
        if export:
            result["export"] = self.export_promoted_layer(spec.name, toolchain=spec.toolchain)
        return result

    def export_promoted_layer(
        self,
        layer_name: str,
        *,
        toolchain: str | None = None,
        export_dir: Path | None = None,
    ) -> dict[str, Any]:
        """Export a promoted layer as a sanitized, relocatable `.tar` + `.tar.ok` receipt."""
        self._engine._require_not_draining()
        self._engine._touch_activity()
        target_dir = Path(export_dir) if export_dir is not None else self._engine.config.promoted_layers_export_dir
        if target_dir is None:
            raise ApiError(
                400,
                "invalid_request",
                "cannot export promoted layer: no export_dir provided and promoted_layers_export_dir is not configured",
            )
        layer = self.resolve_layer_by_name(layer_name, toolchain)
        if not isinstance(layer, UntrustedDerivedLayer):
            raise ApiError(
                400,
                "invalid_request",
                f"layer {layer_name!r} is not a promoted layer and cannot be exported via promoted-layer export",
            )
        self._engine._require_scratch_headroom()
        t0 = time.monotonic()

        rewrite_roots: list[Path] = [layer.path, self._engine.work_root]
        if layer.source_workspace:
            rewrite_roots.append(self._engine.workspaces_dir / layer.source_workspace)

        try:
            with self.pinned_layer(layer.toolchain, layer.name):
                exported = export_promoted_layer_archive(
                    layer.path,
                    layer_name=layer.name,
                    toolchain=layer.toolchain,
                    export_dir=target_dir,
                    parent_layer=layer.parent_layer,
                    packages=layer.packages,
                    artifact_mode=layer.artifact_mode,
                    source_workspace=layer.source_workspace,
                    rewrite_roots=rewrite_roots,
                    stage_parent=self._engine.work_root,
                )
        except ValidationError as exc:
            raise ApiError(400, "invalid_request", str(exc)) from exc
        except OSError as exc:
            if exc.errno == errno.ENOSPC:
                raise ApiError(
                    507,
                    "scratch_full",
                    f"no space left on device while exporting promoted layer {layer.name!r}: {exc}",
                    retryable=True,
                ) from exc
            raise ApiError(
                500,
                "promoted_layer_export_failed",
                f"failed to export promoted layer {layer.name!r}: {exc}",
                retryable=True,
            ) from exc

        exported["layer"] = layer.name
        exported["toolchain"] = layer.toolchain
        exported["elapsed_s"] = round(time.monotonic() - t0, 3)
        return exported
