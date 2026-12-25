"""Zero-dependency compute-node Lean 4 compile & incremental LSP server engine for Hyak Klone.

Core state machine (`CompileServerEngine`) and runtime configuration (`ServerConfig`) built over
the immutable snapshot/blob store (`store.py`) and per-workspace resource custodian (`custodian.py`).
The HTTP/1.1 Unix-socket wire transport lives in `http_api.py` and the Slurm capacity advisor
lives in `slurm.py`.

See `ARCHITECTURE.md` for the algebraic model, durability tiers, blame model, and `Note [...]`
invariants.
"""

from __future__ import annotations

import base64
from collections import OrderedDict, deque
import contextlib
from dataclasses import dataclass, field
import errno
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import socket
import subprocess
import tempfile
import threading
import time
from typing import Any, Callable, Mapping, Sequence
from urllib.parse import urlparse
import uuid

from .custodian import (
    BuildJobInfo,
    ServerHealth,
    SyncResult,
    WorkspaceAnalysis,
    WorkspaceCustodian,
    WorkspaceInfo,
    _BuildRecord,
    _BuildScheduler,
    _CheckGate,
    _LspEntry,
    _LspPool,
    allocate_server_cpu_slices,
    assert_within_workspace,
    classify_worker_failure,
    extract_lean_imports,
    file_uses_module_system,
    manifest_digest,
    purge_module_artifacts,
    validate_workspace_relpath,
)
from .lsp import (
    WATCHED_FILE_CHANGED,
    WATCHED_FILE_CREATED,
    WATCHED_FILE_DELETED,
    LeanLspSession,
    LspCancelledError,
    LspCheckResult,
)
from .packs import (
    compose_layered_workspace,
    extract_archive_portable,
    lean_file_to_module,
    manifest_pins_are_subset,
    module_to_local_lean_path,
    parse_manifest_package_pins_bytes,
    project_source_roots,
    read_manifest_package_pins,
)
from .runtime import (
    HostResourceLimits,
    Runner,
    read_cgroup_memory_bytes,
    read_host_resource_limits,
    read_process_tree_pss_bytes,
)
from .scratch import _reflink_copy, replace_file
from .store import (
    IMMUTABLE_METADATA_FILES,
    OVERLAY_ALLOWED_METADATA_FILES,
    PROTECTED_METADATA_FILES,
    ApiError,
    ArtifactMode,
    BlobStore,
    LayerSpec,
    LazyLayerSpec,
    TraceRecorder,
    TrustedBaseLayer,
    UntrustedDerivedLayer,
    UpstreamMaterializer,
    classify_error_blame,
    detect_layer_artifact_mode,
    find_missing_upstream_imports,
    olean_exists_in_tree,
    populate_shared_packages_dir,
    publish_package_build_artifacts,
    refresh_packages_git_index,
    run_trusted_command,
    sha256_bytes,
    sha256_file,
    upstream_package_has_source,
    utc_now,
    validate_hermetic_project_closure,
)
from .validation import (
    ValidationError,
    validate_build_target,
    validate_identifier,
    validate_positive_int,
    validate_version_tag,
)

DEFAULT_ALLOWED_UPSTREAM_HOSTS = ("github.com", "raw.githubusercontent.com")
MAX_SYNC_AUTO_MATERIALIZE_FILES = 256
TRACE_INLINE_MANIFEST_MAX_FILES = 500
BLOB_PRUNE_INTERVAL_S = 60.0
_GIT_REV_RE = re.compile(r"^[0-9a-fA-F]{7,40}$")
_ALLOWED_BUILD_BINARIES = frozenset({"lake", "lean"})
_LEAN_MODULE_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$")
_LAZY_LAYER_OK_SENTINEL = ".lk-layer.ok"


@dataclass(frozen=True)
class ServerConfig:
    """Validated runtime configuration for a compute-node compile server."""

    work_root: Path
    socket_path: Path
    layers: tuple[LayerSpec, ...] = ()
    toolchains: Mapping[str, Path] = field(default_factory=dict)
    inbox: Path | None = None
    isolated: bool = True
    lsp_server_argv: tuple[str, ...] | None = None
    ready_file: Path | None = None
    pointer_file: Path | None = None
    job_id: str = "local"
    host: str = ""
    walltime_s: int | None = None
    cpus: tuple[int, ...] = ()
    mem_gb: int | None = None
    lsp_cpus: int | None = None
    build_slots: int = 1
    build_cpus_per_slot: int | None = None
    max_lsp_sessions: int = 2
    lsp_threads_per_session: int | None = None
    max_concurrent_checks: int | None = None
    ephemeral_slots_per_layer: int | None = None
    max_open_files: int = 12
    max_queued_builds: int = 128
    max_retained_builds: int = 500
    default_build_timeout_s: float = 900.0
    default_busy_wait_s: float = 2.0
    memory_soft_limit_pct: int = 80
    max_lsp_session_mem_pct: int = 35
    max_lsp_session_mem_bytes: int | None = None
    min_scratch_free_bytes: int = 0
    idle_timeout_s: float = 0.0
    workspace_ttl_s: float = 1800.0
    lsp_idle_ttl_s: float = 0.0
    lsp_init_timeout_s: float = 180.0
    watchdog_interval_s: float = 2.0
    auto_materialize_imports: bool = False
    materialize_timeout_s: float = 600.0
    lake_config_file: Path | None = None
    trace_jsonl: Path | None = None
    trace_blob_dir: Path | None = None
    toolchain_packs_dir: Path | None = None
    allowed_upstream_hosts: tuple[str, ...] = DEFAULT_ALLOWED_UPSTREAM_HOSTS
    ensure_timeout_s: float = 1800.0
    max_ensure_mem_pct: int = 75
    min_ensure_scratch_free_bytes: int = 0
    lazy_layers: tuple[LazyLayerSpec, ...] = ()
    max_lazy_layers: int | None = None
    max_promoted_layers: int | None = None
    blob_ttl_s: float = 0.0
    max_blob_store_bytes: int = 0

    def __post_init__(self) -> None:
        if not self.layers and not self.lazy_layers:
            raise ValidationError("ServerConfig requires at least one registered base layer or lazy layer")
        if not self.toolchains:
            raise ValidationError("ServerConfig requires at least one registered toolchain")
        validate_positive_int(self.build_slots, "build_slots")
        validate_positive_int(self.max_lsp_sessions, "max_lsp_sessions")
        if self.lsp_threads_per_session is not None:
            validate_positive_int(self.lsp_threads_per_session, "lsp_threads_per_session")
        if self.max_concurrent_checks is not None:
            validate_positive_int(self.max_concurrent_checks, "max_concurrent_checks")
        if self.ephemeral_slots_per_layer is not None:
            validate_positive_int(self.ephemeral_slots_per_layer, "ephemeral_slots_per_layer")
        if self.max_lazy_layers is not None:
            validate_positive_int(self.max_lazy_layers, "max_lazy_layers")
        if self.max_promoted_layers is not None:
            validate_positive_int(self.max_promoted_layers, "max_promoted_layers")
        if self.blob_ttl_s < 0:
            raise ValidationError("blob_ttl_s must be non-negative")
        if self.max_blob_store_bytes < 0:
            raise ValidationError("max_blob_store_bytes must be non-negative")
        validate_positive_int(self.max_open_files, "max_open_files")
        validate_positive_int(self.max_queued_builds, "max_queued_builds")
        validate_positive_int(self.max_retained_builds, "max_retained_builds")
        if self.mem_gb is not None:
            validate_positive_int(self.mem_gb, "mem_gb")
        if self.walltime_s is not None:
            validate_positive_int(self.walltime_s, "walltime_s")
        if self.lsp_cpus is not None:
            validate_positive_int(self.lsp_cpus, "lsp_cpus")
        if self.build_cpus_per_slot is not None:
            validate_positive_int(self.build_cpus_per_slot, "build_cpus_per_slot")
        if not (1 <= self.memory_soft_limit_pct <= 99):
            raise ValidationError("memory_soft_limit_pct must be between 1 and 99")
        if not (1 <= self.max_lsp_session_mem_pct <= 99):
            raise ValidationError("max_lsp_session_mem_pct must be between 1 and 99")
        if self.max_lsp_session_mem_bytes is not None and self.max_lsp_session_mem_bytes <= 0:
            raise ValidationError("max_lsp_session_mem_bytes must be positive")
        if self.min_scratch_free_bytes < 0:
            raise ValidationError("min_scratch_free_bytes must be non-negative")
        if (
            self.idle_timeout_s < 0
            or self.workspace_ttl_s < 0
            or self.lsp_idle_ttl_s < 0
            or self.default_busy_wait_s < 0
            or self.default_build_timeout_s <= 0
            or self.materialize_timeout_s <= 0
        ):
            raise ValidationError("server timeouts must be non-negative (build/materialize timeouts > 0)")
        if self.isolated and self.inbox is None and self.lsp_server_argv is None:
            raise ValidationError("isolated server mode requires --inbox")
        for tag, tc_path in self.toolchains.items():
            validate_version_tag(tag)
            if not Path(tc_path).is_dir():
                raise ValidationError(f"toolchain directory does not exist for {tag}: {tc_path}")
        eager_keys: set[tuple[str, str]] = set()
        for layer in self.layers:
            if layer.toolchain not in self.toolchains:
                raise ValidationError(
                    f"layer {layer.name!r} requires toolchain {layer.toolchain!r}, which is not registered"
                )
            eager_keys.add((layer.toolchain, layer.name))
        seen_lazy: set[tuple[str, str]] = set()
        for lazy in self.lazy_layers:
            if not isinstance(lazy, LazyLayerSpec):
                raise ValidationError(f"lazy_layers entries must be LazyLayerSpec, got {type(lazy).__name__}")
            if lazy.toolchain not in self.toolchains:
                raise ValidationError(
                    f"lazy layer {lazy.name!r} requires toolchain {lazy.toolchain!r}, which is not registered"
                )
            if not lazy.archive_path.is_file():
                raise ValidationError(f"lazy layer archive does not exist: {lazy.archive_path}")
            key = (lazy.toolchain, lazy.name)
            if key in eager_keys:
                raise ValidationError(
                    f"layer ({lazy.toolchain}, {lazy.name}) cannot be registered as both eager and lazy"
                )
            if key in seen_lazy:
                raise ValidationError(f"duplicate lazy layer ({lazy.toolchain}, {lazy.name})")
            seen_lazy.add(key)


class CompileServerEngine:
    """Core thread-safe state machine for the Klone compute-node compile server."""

    def __init__(
        self,
        config: ServerConfig,
        *,
        memory_reader: Callable[[], int] | None = None,
        limits_reader: Callable[[], HostResourceLimits] | None = None,
        session_pss_reader: Callable[[str, LeanLspSession], int] | None = None,
        env_builder: Callable[[Path, str, Sequence[Mapping[str, str]], Path, bool], None] | None = None,
        on_drain: Callable[[], None] | None = None,
        on_shutdown: Callable[[], None] | None = None,
    ) -> None:
        self.config = config
        self._toolchains: dict[str, Path] = {k: Path(v).resolve() for k, v in config.toolchains.items()}
        self._layers: dict[tuple[str, str], LayerSpec] = {(l.toolchain, l.name): l for l in config.layers}
        self._lazy_layers: dict[tuple[str, str], LazyLayerSpec] = {
            (l.toolchain, l.name): l for l in config.lazy_layers
        }
        requested_cpus: Sequence[int] | None = config.cpus or None
        if requested_cpus is not None and hasattr(os, "sched_getaffinity"):
            allowed = os.sched_getaffinity(0)
            valid = [c for c in requested_cpus if c in allowed]
            requested_cpus = valid if valid else sorted(allowed)
        self.lsp_cpu_slice, self.build_cpu_slices = allocate_server_cpu_slices(
            requested_cpus,
            build_slots=config.build_slots,
            lsp_cpus=config.lsp_cpus,
            build_cpus_per_slot=config.build_cpus_per_slot,
        )
        self.work_root = config.work_root.resolve()
        self.workspaces_dir = self.work_root / "workspaces"
        self.builds_dir = self.work_root / "builds"
        self.blob_store_dir = self.work_root / "blobs"
        self.envs_dir = self.work_root / "envs"
        self.promoted_layers_dir = self.work_root / "promoted-layers"
        self.dynamic_toolchains_dir = self.work_root / "toolchains"
        self.lazy_layers_dir = self.work_root / "lazy-layers"
        for d in (
            self.workspaces_dir,
            self.builds_dir,
            self.blob_store_dir,
            self.envs_dir,
            self.promoted_layers_dir,
            self.dynamic_toolchains_dir,
            self.lazy_layers_dir,
        ):
            d.mkdir(parents=True, exist_ok=True)
        os.chmod(self.work_root, 0o700)

        self._lazy_unpack_dirs: dict[tuple[str, str], Path] = {}
        for key, lazy_spec in self._lazy_layers.items():
            if lazy_spec.unpack_dir is not None:
                self._lazy_unpack_dirs[key] = lazy_spec.unpack_dir.resolve()
            else:
                tc_slug = re.sub(r"[^A-Za-z0-9_-]+", "_", lazy_spec.toolchain)
                self._lazy_unpack_dirs[key] = self.lazy_layers_dir / f"{lazy_spec.name}-{tc_slug}"
        self._lazy_locks: dict[tuple[str, str], threading.Lock] = {}
        self._lazy_last_used: dict[tuple[str, str], float] = {}
        self._lazy_pins: dict[tuple[str, str], int] = {}
        self._layer_aliases: dict[str, tuple[str, str]] = {}
        self._promoted_last_used: dict[tuple[str, str], float] = {}
        self._promoted_pins: dict[tuple[str, str], int] = {}
        self._promoting_layer_names: set[str] = set()

        self._host = config.host or socket.gethostname()
        self._started_mono = time.monotonic()
        self._started_utc = utc_now()
        self._last_activity_mono = self._started_mono
        for lyr in config.layers:
            if isinstance(lyr, UntrustedDerivedLayer):
                self._promoted_last_used[(lyr.toolchain, lyr.name)] = self._started_mono
        self._draining = False
        self._stopped = False
        self._memory_reader = memory_reader
        self._limits_reader = limits_reader
        self._env_builder = env_builder
        self._on_drain = on_drain
        self._on_shutdown = on_shutdown
        self._memory_soft_limit_bytes: int | None = (
            int(config.mem_gb * (1024**3) * config.memory_soft_limit_pct / 100) if config.mem_gb is not None else None
        )
        self._lsp_session_mem_limit_bytes: int | None = (
            config.max_lsp_session_mem_bytes
            if config.max_lsp_session_mem_bytes is not None
            else (
                int(config.mem_gb * (1024**3) * config.max_lsp_session_mem_pct / 100)
                if config.mem_gb is not None
                else None
            )
        )
        self._lsp_crashes_total = 0
        self._lsp_recoveries_total = 0
        self._lsp_memory_recycles_total = 0
        self._worker_oom_kills_total = 0

        self._guard = threading.RLock()
        self._ensure_lock = threading.Lock()
        self._ephemeral_cond = threading.Condition()
        self._ephemeral_busy_slots: dict[tuple[str, str], set[int]] = {}
        self._workspaces: dict[str, WorkspaceCustodian] = {}
        self._creating_workspaces: set[str] = set()
        self._deleting_workspaces: set[str] = set()
        self._builds: OrderedDict[str, _BuildRecord] = OrderedDict()
        self._shared_packages: dict[tuple[str, str], Path] = {}
        self._shared_packages_locks: dict[tuple[str, str], threading.Lock] = {}
        self._blob_store = BlobStore(self.blob_store_dir)
        self._blob_prune_interval_s = BLOB_PRUNE_INTERVAL_S
        self._last_blob_prune_mono: float | None = None
        self._lsp_threads_per_session: int = (
            config.lsp_threads_per_session
            if config.lsp_threads_per_session is not None
            else max(1, len(self.lsp_cpu_slice) // config.max_lsp_sessions)
        )
        eff_max_checks = (
            config.max_concurrent_checks
            if config.max_concurrent_checks is not None
            else config.max_lsp_sessions
        )
        self._check_gate = _CheckGate(eff_max_checks)
        self._scheduler = _BuildScheduler(max_queued=config.max_queued_builds)
        self._lsp_pool = _LspPool(config.max_lsp_sessions, self._spawn_lsp_session, pss_reader=session_pss_reader)
        self._materializer = UpstreamMaterializer(
            self.work_root,
            inbox=config.inbox,
            default_lake_config_file=config.lake_config_file,
            toolchain_resolver=self.get_toolchain_path,
            layer_resolver=self._get_layer_optional,
        )
        self._tracer = TraceRecorder(config.trace_jsonl, config.trace_blob_dir, self._started_mono)
        self._stop_event = threading.Event()
        self._workers: list[threading.Thread] = []

        for idx, cpu_slice in enumerate(self.build_cpu_slices):
            t = threading.Thread(
                target=self._build_worker_loop,
                args=(idx, cpu_slice),
                name=f"lk-build-{idx}",
                daemon=True,
            )
            t.start()
            self._workers.append(t)

        self._watchdog_thread = threading.Thread(
            target=self._watchdog_loop,
            name="lk-watchdog",
            daemon=True,
        )
        self._watchdog_thread.start()

    def _touch_activity(self) -> None:
        self._last_activity_mono = time.monotonic()

    @property
    def started_utc(self) -> str:
        return self._started_utc

    @property
    def trace_enabled(self) -> bool:
        return self._tracer.enabled

    def registered_toolchains(self) -> list[str]:
        with self._guard:
            return sorted(self._toolchains.keys())

    def save_trace_blob(self, sha: str, data: bytes) -> None:
        self._tracer.save_blob(sha, data)

    def record_http_trace(
        self,
        *,
        method: str,
        path: str,
        workspace_id: str | None,
        action: str,
        status: int,
        ok: bool,
        error_code: str | None,
        duration_ms: float,
        meta: Mapping[str, Any],
    ) -> None:
        if not self._tracer.enabled:
            return
        active_b, queued_b, _ = self._scheduler.stats()
        warm_l, busy_l = self._lsp_pool.stats()
        self._tracer.record(
            {
                "kind": "http",
                "method": method,
                "path": path,
                "workspace_id": workspace_id,
                "action": action,
                "status": status,
                "ok": ok,
                "error_code": error_code,
                "duration_ms": duration_ms,
                "meta": dict(meta),
                "server": {
                    "active_builds": active_b,
                    "queued_builds": queued_b,
                    "warm_lsp": warm_l,
                    "busy_lsp": busy_l,
                    "memory_bytes": self._current_memory_bytes(),
                },
            }
        )

    def get_toolchain_path(self, tag: str) -> Path:
        with self._guard:
            tc = self._toolchains.get(tag)
        if tc is None:
            raise ApiError(404, "unknown_toolchain", f"toolchain {tag!r} is not registered on this server")
        return tc

    def register_toolchain(self, tag: str, path: Path) -> Path:
        validate_version_tag(tag)
        resolved = Path(path).resolve()
        if not resolved.is_dir():
            raise ValidationError(f"toolchain directory does not exist for {tag}: {resolved}")
        with self._guard:
            self._toolchains[tag] = resolved
        return resolved

    def register_layer(self, spec: LayerSpec) -> LayerSpec:
        with self._guard:
            if spec.toolchain not in self._toolchains:
                raise ValidationError(
                    f"layer {spec.name!r} requires unregistered toolchain {spec.toolchain!r}"
                )
            key = (spec.toolchain, spec.name)
            self._layers[key] = spec
            if isinstance(spec, UntrustedDerivedLayer):
                self._promoted_last_used.setdefault(key, time.monotonic())
        return spec

    def _get_layer_optional(self, key: tuple[str, str]) -> LayerSpec | None:
        with self._guard:
            return self._layers.get(key)

    def _layer_inventory_locked(self) -> tuple[list[dict[str, Any]], list[str]]:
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
            items.append(
                lazy_spec.to_dict(
                    mounted=mat is not None,
                    unpack_dir=unpack_dir,
                    materialized=mat,
                )
            )
            names.add(lazy_spec.name)
        return items, sorted(names)

    def _lazy_layer_in_use_keys_locked(self) -> set[tuple[str, str]]:
        in_use: set[tuple[str, str]] = {k for k, cnt in self._lazy_pins.items() if cnt > 0}
        for ws in self._workspaces.values():
            in_use.add((ws.layer.toolchain, ws.layer.name))
            if isinstance(ws.layer, UntrustedDerivedLayer) and ws.layer.parent_layer is not None:
                in_use.add(ws.layer.parent_layer)
        for lyr in self._layers.values():
            if isinstance(lyr, UntrustedDerivedLayer) and lyr.parent_layer is not None:
                in_use.add(lyr.parent_layer)
        return in_use

    def _evict_lazy_layers_if_needed(self, *, exclude_key: tuple[str, str] | None = None) -> list[tuple[str, str]]:
        cap = self.config.max_lazy_layers
        if cap is None:
            return []
        evicted: list[tuple[str, str]] = []
        skipped: set[tuple[str, str]] = set()
        while True:
            with self._guard:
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
                with self._guard:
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
                    evicted.append(victim)
                else:
                    skipped.add(victim)
        return evicted

    def _materialize_lazy_layer(self, key: tuple[str, str], *, pin: bool = False) -> LayerSpec:
        with self._guard:
            existing = self._layers.get(key)
            if existing is not None:
                if key in self._lazy_layers:
                    self._lazy_last_used[key] = time.monotonic()
                    if pin:
                        self._lazy_pins[key] = self._lazy_pins.get(key, 0) + 1
                return existing
            lazy_spec = self._lazy_layers.get(key)
            if lazy_spec is None:
                avail, avail_names = self._layer_inventory_locked()
                raise ApiError(
                    404,
                    "unknown_layer",
                    f"layer ({key[0]}, {key[1]}) is not registered on this server",
                    details={"available_layers": avail_names, "available": avail},
                )
            layer_lock = self._lazy_locks.setdefault(key, threading.Lock())
            unpack_dir = self._lazy_unpack_dirs[key]

        did_materialize = False
        with layer_lock:
            with self._guard:
                existing = self._layers.get(key)
                if existing is not None:
                    self._lazy_last_used[key] = time.monotonic()
                    if pin:
                        self._lazy_pins[key] = self._lazy_pins.get(key, 0) + 1
                    return existing

            unpack_dir.parent.mkdir(parents=True, exist_ok=True)
            lock_path = unpack_dir.parent / f"{unpack_dir.name}.lock"
            sentinel = unpack_dir / _LAZY_LAYER_OK_SENTINEL
            with lock_path.open("a+") as lock_fh:
                fcntl.flock(lock_fh.fileno(), fcntl.LOCK_EX)
                try:
                    if not sentinel.is_file():
                        self._require_scratch_headroom()
                        tmp_dir = Path(
                            tempfile.mkdtemp(prefix=f".{unpack_dir.name}.unpack-", dir=unpack_dir.parent)
                        )
                        try:
                            try:
                                extract_archive_portable(lazy_spec.archive_path, tmp_dir)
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

                    materialized = TrustedBaseLayer(
                        name=lazy_spec.name,
                        toolchain=lazy_spec.toolchain,
                        path=unpack_dir,
                        sha256=lazy_spec.sha256,
                        packages=lazy_spec.packages,
                        allow_metadata_overlay=lazy_spec.allow_metadata_overlay,
                        lake_config_file=lazy_spec.lake_config_file,
                    )
                    with self._guard:
                        self._layers[key] = materialized
                        self._lazy_last_used[key] = time.monotonic()
                        if pin:
                            self._lazy_pins[key] = self._lazy_pins.get(key, 0) + 1
                    did_materialize = True
                finally:
                    fcntl.flock(lock_fh.fileno(), fcntl.LOCK_UN)

        if did_materialize:
            self._evict_lazy_layers_if_needed(exclude_key=key)
        return materialized

    def _resolve_alias_key_locked(self, toolchain: str, base_layer: str) -> tuple[str, str]:
        target = self._layer_aliases.get(base_layer)
        if target is not None:
            target_tc, target_name = target
            if target_tc != toolchain:
                raise ApiError(
                    404,
                    "unknown_layer",
                    f"layer alias {base_layer!r} targets toolchain {target_tc!r}, not {toolchain!r}",
                    details={
                        "alias": base_layer,
                        "target_toolchain": target_tc,
                        "target_layer": target_name,
                    },
                )
            return target
        return (toolchain, base_layer)

    def list_layer_aliases(self) -> list[dict[str, Any]]:
        """List registered moving layer aliases sorted by alias name."""
        with self._guard:
            return [
                {"alias": alias, "layer": target_name, "toolchain": target_tc}
                for alias, (target_tc, target_name) in sorted(self._layer_aliases.items())
            ]

    def set_layer_alias(
        self,
        alias: str,
        target_layer: str,
        *,
        toolchain: str | None = None,
    ) -> dict[str, Any]:
        """Create or atomically repoint a moving alias to an existing concrete snapshot layer."""
        self._require_not_draining()
        self._touch_activity()
        try:
            validate_identifier(alias, "alias")
            validate_identifier(target_layer, "layer")
            if toolchain is not None:
                validate_version_tag(toolchain)
        except ValidationError as exc:
            raise ApiError(400, "invalid_request", str(exc)) from exc

        with self._guard:
            if (
                any(name == alias for _, name in self._layers)
                or any(name == alias for _, name in self._lazy_layers)
                or alias in self._promoting_layer_names
            ):
                raise ApiError(
                    409,
                    "alias_conflicts_with_layer",
                    f"alias {alias!r} conflicts with an existing concrete layer",
                    details={"alias": alias},
                )
            avail, avail_names = self._layer_inventory_locked()
            if toolchain is not None:
                target_key = (toolchain, target_layer)
                if target_key not in self._layers and target_key not in self._lazy_layers:
                    raise ApiError(
                        404,
                        "unknown_layer",
                        f"layer ({toolchain}, {target_layer}) is not registered on this server",
                        details={"available_layers": avail_names, "available": avail},
                    )
                resolved_tc, resolved_name = target_key
            else:
                matched_keys = sorted(
                    {
                        *(k for k in self._layers if k[1] == target_layer),
                        *(k for k in self._lazy_layers if k[1] == target_layer),
                    }
                )
                if not matched_keys:
                    raise ApiError(
                        404,
                        "unknown_layer",
                        f"no registered layer named {target_layer!r}",
                        details={"available_layers": avail_names, "available": avail},
                    )
                if len(matched_keys) > 1:
                    tcs = ", ".join(sorted(tc for tc, _ in matched_keys))
                    raise ApiError(
                        400,
                        "ambiguous_layer",
                        f"layer {target_layer!r} is registered for multiple toolchains ({tcs}); pass toolchain explicitly",
                    )
                resolved_tc, resolved_name = matched_keys[0]

            self._layer_aliases[alias] = (resolved_tc, resolved_name)
            target_spec = self._layers.get((resolved_tc, resolved_name))
            if isinstance(target_spec, UntrustedDerivedLayer):
                self._promoted_last_used[(resolved_tc, resolved_name)] = time.monotonic()

        self._evict_promoted_layers_if_needed()
        return {
            "ok": True,
            "alias": alias,
            "layer": resolved_name,
            "toolchain": resolved_tc,
        }

    def delete_layer_alias(self, alias: str) -> dict[str, Any]:
        """Remove a layer alias without deleting its target snapshot layer."""
        self._touch_activity()
        try:
            validate_identifier(alias, "alias")
        except ValidationError as exc:
            raise ApiError(400, "invalid_request", str(exc)) from exc
        with self._guard:
            if alias not in self._layer_aliases:
                raise ApiError(
                    404,
                    "unknown_layer_alias",
                    f"layer alias {alias!r} is not registered on this server",
                )
            del self._layer_aliases[alias]
        self._evict_promoted_layers_if_needed()
        return {"ok": True, "deleted": alias}

    @staticmethod
    def _ephemeral_ws_id(toolchain: str, layer_name: str, slot: int) -> str:
        tc_slug = re.sub(r"[^A-Za-z0-9_-]+", "_", toolchain)
        return f"ephemeral-{layer_name}-{tc_slug}-{slot}"

    @staticmethod
    def _parse_ephemeral_slot(ws_id: str, layer_key: tuple[str, str]) -> int | None:
        if not ws_id.startswith("ephemeral-"):
            return None
        tc_slug = re.sub(r"[^A-Za-z0-9_-]+", "_", layer_key[0])
        prefix = f"ephemeral-{layer_key[1]}-{tc_slug}-"
        if not ws_id.startswith(prefix):
            return None
        suffix = ws_id[len(prefix):]
        if not suffix.isdigit():
            return None
        return int(suffix)

    def _classify_promoted_layer_refs_locked(
        self,
        key: tuple[str, str],
    ) -> tuple[list[str], list[str], list[str], list[str], int]:
        """Return `(blocking_ws_refs, idle_ephemeral_ws_refs, alias_refs, derived_refs, active_pins)`.

        Must be called with `self._guard` held (lock order: `_guard` -> `_ephemeral_cond`).
        """
        with self._ephemeral_cond:
            busy_slots_snapshot = {k: set(slots) for k, slots in self._ephemeral_busy_slots.items() if slots}

        blocking_ws: set[str] = set()
        idle_ephemeral_ws: list[str] = []
        for ws in self._workspaces.values():
            ws_key = (ws.layer.toolchain, ws.layer.name)
            matches_direct = ws_key == key
            matches_parent = isinstance(ws.layer, UntrustedDerivedLayer) and ws.layer.parent_layer == key
            if not (matches_direct or matches_parent):
                continue
            slot = self._parse_ephemeral_slot(ws.workspace_id, ws_key)
            if (
                matches_direct
                and slot is not None
                and slot not in busy_slots_snapshot.get(ws_key, ())
                and ws.workspace_id not in self._creating_workspaces
                and ws.workspace_id not in self._deleting_workspaces
            ):
                idle_ephemeral_ws.append(ws.workspace_id)
            else:
                blocking_ws.add(ws.workspace_id)

        for slot in sorted(busy_slots_snapshot.get(key, ())):
            blocking_ws.add(self._ephemeral_ws_id(key[0], key[1], slot))

        alias_refs = sorted(alias for alias, target in self._layer_aliases.items() if target == key)
        derived_refs = sorted(
            other.name
            for k2, other in self._layers.items()
            if k2 != key and isinstance(other, UntrustedDerivedLayer) and other.parent_layer == key
        )
        pins = self._promoted_pins.get(key, 0)
        return sorted(blocking_ws), sorted(idle_ephemeral_ws), alias_refs, derived_refs, pins

    def _promoted_layer_in_use_keys_locked(self) -> set[tuple[str, str]]:
        with self._ephemeral_cond:
            busy_slots_snapshot = {k: set(slots) for k, slots in self._ephemeral_busy_slots.items() if slots}

        in_use: set[tuple[str, str]] = {k for k, cnt in self._promoted_pins.items() if cnt > 0}
        in_use.update(busy_slots_snapshot.keys())
        for ws in self._workspaces.values():
            ws_key = (ws.layer.toolchain, ws.layer.name)
            slot = self._parse_ephemeral_slot(ws.workspace_id, ws_key)
            is_idle_ephemeral = (
                slot is not None
                and slot not in busy_slots_snapshot.get(ws_key, ())
                and ws.workspace_id not in self._creating_workspaces
                and ws.workspace_id not in self._deleting_workspaces
            )
            if not is_idle_ephemeral:
                in_use.add(ws_key)
            if isinstance(ws.layer, UntrustedDerivedLayer) and ws.layer.parent_layer is not None:
                in_use.add(ws.layer.parent_layer)
        for target_key in self._layer_aliases.values():
            in_use.add(target_key)
        for lyr in self._layers.values():
            if isinstance(lyr, UntrustedDerivedLayer) and lyr.parent_layer is not None:
                in_use.add(lyr.parent_layer)
        return in_use

    def _pop_promoted_layer_with_idle_ephemerals_locked(
        self,
        key: tuple[str, str],
        idle_ws_ids: Sequence[str],
    ) -> tuple[UntrustedDerivedLayer, Path | None, threading.Lock | None, list[WorkspaceCustodian]]:
        reap_recs: list[WorkspaceCustodian] = []
        for ws_id in idle_ws_ids:
            rec = self._workspaces.pop(ws_id, None)
            if rec is not None:
                self._deleting_workspaces.add(ws_id)
                reap_recs.append(rec)
        with self._ephemeral_cond:
            if not self._ephemeral_busy_slots.get(key):
                self._ephemeral_busy_slots.pop(key, None)
        spec, own_shared_parent, shared_lock = self._pop_promoted_layer_locked(key)
        return spec, own_shared_parent, shared_lock, reap_recs

    def _reclaim_detached_workspaces(self, recs: Sequence[WorkspaceCustodian], *, reason: str) -> None:
        for rec in recs:
            try:
                rec.reclaim(
                    cancel_builds=lambda ws, r: self._cancel_workspace_builds(ws, reason=r),
                    evict_lsp=lambda ws: self._lsp_pool.evict(ws, only_if_idle=False),
                    acquire_non_build=lambda ws, wait_s: self._scheduler.acquire_non_build_access(ws, wait_s=wait_s),
                    reason=reason,
                )
            except Exception:
                with contextlib.suppress(Exception):
                    self._lsp_pool.evict(rec.workspace_id, only_if_idle=False)
                with contextlib.suppress(OSError):
                    shutil.rmtree(rec.path, ignore_errors=True)
            finally:
                with self._guard:
                    self._deleting_workspaces.discard(rec.workspace_id)

    def _cleanup_promoted_layer_files(
        self,
        spec: UntrustedDerivedLayer,
        own_shared_parent: Path | None,
        shared_lock: threading.Lock | None,
    ) -> None:
        promoted_root = self.promoted_layers_dir.resolve()
        try:
            resolved_layer = spec.path.resolve()
        except OSError:
            resolved_layer = spec.path
        if resolved_layer != promoted_root and resolved_layer.is_relative_to(promoted_root):
            shutil.rmtree(spec.path, ignore_errors=True)
        if own_shared_parent is not None:
            if shared_lock is not None:
                with shared_lock:
                    shutil.rmtree(own_shared_parent, ignore_errors=True)
            else:
                shutil.rmtree(own_shared_parent, ignore_errors=True)

    def _pop_promoted_layer_locked(
        self,
        key: tuple[str, str],
    ) -> tuple[UntrustedDerivedLayer, Path | None, threading.Lock | None]:
        spec = self._layers.pop(key)
        assert isinstance(spec, UntrustedDerivedLayer)
        self._promoted_last_used.pop(key, None)
        shared_dir = self._shared_packages.pop(key, None)
        own_shared_parent: Path | None = None
        shared_lock: threading.Lock | None = None
        expected_parent = (self.work_root / "shared-packages" / f"{spec.name}-{spec.toolchain}").resolve()
        if shared_dir is not None:
            try:
                if shared_dir.parent.resolve() == expected_parent:
                    own_shared_parent = shared_dir.parent
                    shared_lock = self._shared_packages_locks.get(key)
            except OSError:
                pass
        return spec, own_shared_parent, shared_lock

    def _evict_promoted_layers_if_needed(
        self,
        *,
        exclude_key: tuple[str, str] | None = None,
    ) -> list[tuple[str, str]]:
        cap = self.config.max_promoted_layers
        if cap is None:
            return []
        evicted: list[tuple[str, str]] = []
        while True:
            with self._guard:
                promoted_keys = [
                    k for k, lyr in self._layers.items() if isinstance(lyr, UntrustedDerivedLayer)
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
                blocking_ws, idle_eph_ws, alias_refs, derived_refs, pins = self._classify_promoted_layer_refs_locked(
                    victim
                )
                if blocking_ws or alias_refs or derived_refs or pins > 0:
                    break
                spec, own_shared_parent, shared_lock, reap_recs = self._pop_promoted_layer_with_idle_ephemerals_locked(
                    victim, idle_eph_ws
                )
            self._reclaim_detached_workspaces(reap_recs, reason="layer_evicted")
            self._cleanup_promoted_layer_files(spec, own_shared_parent, shared_lock)
            evicted.append(victim)
        if evicted:
            self._evict_lazy_layers_if_needed()
        return evicted

    def delete_layer(self, name: str, *, toolchain: str | None = None) -> dict[str, Any]:
        """Delete an unreferenced promoted (`UntrustedDerivedLayer`) layer from memory and scratch."""
        self._touch_activity()
        try:
            validate_identifier(name, "layer.name")
            if toolchain is not None:
                validate_version_tag(toolchain)
        except ValidationError as exc:
            raise ApiError(400, "invalid_request", str(exc)) from exc

        with self._guard:
            if toolchain is not None:
                key = (toolchain, name)
                if key in self._lazy_layers and key not in self._layers:
                    raise ApiError(
                        403,
                        "cannot_delete_base_layer",
                        f"layer {name!r} is a trusted base layer and cannot be deleted",
                        details={"layer": name, "toolchain": toolchain},
                    )
                spec = self._layers.get(key)
                if spec is None:
                    avail, avail_names = self._layer_inventory_locked()
                    raise ApiError(
                        404,
                        "unknown_layer",
                        f"layer ({toolchain}, {name}) is not registered on this server",
                        details={"available_layers": avail_names, "available": avail},
                    )
            else:
                matched_keys = sorted(
                    {
                        *(k for k in self._layers if k[1] == name),
                        *(k for k in self._lazy_layers if k[1] == name),
                    }
                )
                if not matched_keys:
                    avail, avail_names = self._layer_inventory_locked()
                    raise ApiError(
                        404,
                        "unknown_layer",
                        f"no registered layer named {name!r}",
                        details={"available_layers": avail_names, "available": avail},
                    )
                if len(matched_keys) > 1:
                    tcs = ", ".join(sorted(tc for tc, _ in matched_keys))
                    raise ApiError(
                        400,
                        "ambiguous_layer",
                        f"layer {name!r} is registered for multiple toolchains ({tcs}); pass toolchain explicitly",
                    )
                key = matched_keys[0]
                if key in self._lazy_layers and key not in self._layers:
                    raise ApiError(
                        403,
                        "cannot_delete_base_layer",
                        f"layer {name!r} is a trusted base layer and cannot be deleted",
                        details={"layer": name, "toolchain": key[0]},
                    )
                spec = self._layers[key]

            if not isinstance(spec, UntrustedDerivedLayer):
                raise ApiError(
                    403,
                    "cannot_delete_base_layer",
                    f"layer {spec.name!r} is a trusted base layer and cannot be deleted",
                    details={"layer": spec.name, "toolchain": spec.toolchain},
                )

            ws_refs, idle_eph_ws, alias_refs, derived_refs, pins = self._classify_promoted_layer_refs_locked(key)
            if ws_refs or alias_refs or derived_refs or pins > 0:
                raise ApiError(
                    409,
                    "layer_in_use",
                    f"layer {spec.name!r} is still referenced and cannot be deleted",
                    details={
                        "layer": spec.name,
                        "toolchain": spec.toolchain,
                        "workspaces": ws_refs,
                        "aliases": alias_refs,
                        "derived_layers": derived_refs,
                        "active_pins": pins,
                    },
                )

            popped, own_shared_parent, shared_lock, reap_recs = self._pop_promoted_layer_with_idle_ephemerals_locked(
                key, idle_eph_ws
            )

        self._reclaim_detached_workspaces(reap_recs, reason="layer_deleted")
        self._cleanup_promoted_layer_files(popped, own_shared_parent, shared_lock)
        self._evict_lazy_layers_if_needed()
        return {"ok": True, "deleted": popped.name, "toolchain": popped.toolchain}

    @contextlib.contextmanager
    def _pinned_layer(self, toolchain: str, base_layer: str) -> Any:
        with self._guard:
            key = self._resolve_alias_key_locked(toolchain, base_layer)
        spec = self._materialize_lazy_layer(key, pin=True)
        is_lazy = key in self._lazy_layers
        is_promoted = isinstance(spec, UntrustedDerivedLayer)
        if is_promoted:
            with self._guard:
                self._promoted_last_used[key] = time.monotonic()
                self._promoted_pins[key] = self._promoted_pins.get(key, 0) + 1
        try:
            yield spec
        finally:
            with self._guard:
                if is_lazy:
                    cur = self._lazy_pins.get(key, 0)
                    if cur <= 1:
                        self._lazy_pins.pop(key, None)
                    else:
                        self._lazy_pins[key] = cur - 1
                if is_promoted:
                    cur_p = self._promoted_pins.get(key, 0)
                    if cur_p <= 1:
                        self._promoted_pins.pop(key, None)
                    else:
                        self._promoted_pins[key] = cur_p - 1

    def _resolve_layer(self, toolchain: str, base_layer: str) -> LayerSpec:
        with self._guard:
            key = self._resolve_alias_key_locked(toolchain, base_layer)
        spec = self._materialize_lazy_layer(key, pin=False)
        if isinstance(spec, UntrustedDerivedLayer):
            with self._guard:
                self._promoted_last_used[key] = time.monotonic()
        return spec

    def store_blobs(self, blobs: Mapping[str, str]) -> dict[str, Any]:
        """Stage base64-encoded content-addressed blobs for subsequent chunked workspace syncs."""
        self._require_not_draining()
        self._require_scratch_headroom()
        self._touch_activity()
        stored, total_bytes = self._blob_store.store_base64_blobs(blobs, on_blob=self._tracer.save_blob)
        return {"ok": True, "stored": stored, "bytes": total_bytes}

    def _spawn_lsp_session(self, rec: WorkspaceCustodian) -> LeanLspSession:
        lean_home = self.get_toolchain_path(rec.layer.toolchain)
        extra_env = {"LEAN_HOME": str(lean_home), "TZ": "UTC"}
        return LeanLspSession(
            rec.path,
            inbox=None if self.config.lsp_server_argv else self.config.inbox,
            isolated=False if self.config.lsp_server_argv else self.config.isolated,
            rw_lake=True,
            server_argv=self.config.lsp_server_argv,
            init_timeout=self.config.lsp_init_timeout_s,
            extra_env=extra_env,
            lean_num_threads=self._lsp_threads_per_session,
            cpus=self.lsp_cpu_slice,
            max_open_files=self.config.max_open_files,
        )

    def _current_memory_bytes(self) -> int:
        if self._memory_reader is not None:
            return self._memory_reader()
        cg = read_cgroup_memory_bytes()
        if cg is not None:
            return cg
        total = self._lsp_pool.total_pss_bytes()
        with self._guard:
            running_builds = [b for b in self._builds.values() if b.state == "running"]
        for build in running_builds:
            proc = build.proc
            if proc is not None and proc.poll() is None:
                total += read_process_tree_pss_bytes(proc.pid)
        return total

    def _read_host_limits(self) -> HostResourceLimits:
        if self._limits_reader is not None:
            return self._limits_reader()
        return read_host_resource_limits()

    def _current_oom_kills(self) -> int:
        val = self._read_host_limits().cgroup_oom_kills
        return 0 if val is None else val

    def _require_scratch_headroom(self) -> None:
        if self.config.min_scratch_free_bytes <= 0:
            return
        try:
            free_bytes = shutil.disk_usage(self.work_root).free
        except OSError:
            return
        if free_bytes < self.config.min_scratch_free_bytes:
            raise ApiError(
                507,
                "scratch_full",
                f"node scratch free space ({free_bytes} B) is below safety floor ({self.config.min_scratch_free_bytes} B)",
                retryable=True,
                details={
                    "scratch_free_bytes": free_bytes,
                    "min_scratch_free_bytes": self.config.min_scratch_free_bytes,
                },
            )

    def health(self) -> ServerHealth:
        with self._guard:
            state = "draining" if self._draining else "ready"
            ws_count = len(self._workspaces)
            mounted_layers = tuple(sorted({l.name for l in self._layers.values()}))
            crashes = self._lsp_crashes_total
            recoveries = self._lsp_recoveries_total
            mem_recycles = self._lsp_memory_recycles_total
            oom_kills = self._worker_oom_kills_total
        warm_lsp, busy_lsp = self._lsp_pool.stats()
        active_builds, queued_builds, peak_builds = self._scheduler.stats()
        in_flight_checks, queued_checks, max_concurrent_checks = self._check_gate.stats()
        uptime = time.monotonic() - self._started_mono
        remaining = None if self.config.walltime_s is None else max(0.0, self.config.walltime_s - uptime)
        try:
            free_bytes = shutil.disk_usage(self.work_root).free
        except OSError:
            free_bytes = 0
        mem_used = self._current_memory_bytes()
        pss_gb = round(mem_used / (1024**3), 3)
        load_1m: float | None = None
        if hasattr(os, "getloadavg"):
            try:
                load_1m = round(os.getloadavg()[0], 2)
            except OSError:
                load_1m = None
        limits = self._read_host_limits()
        return ServerHealth(
            state=state,
            job_id=self.config.job_id,
            host=self._host,
            socket_path=self.config.socket_path,
            uptime_s=uptime,
            walltime_remaining_s=remaining,
            workspaces=ws_count,
            warm_lsp_sessions=warm_lsp,
            busy_lsp_sessions=busy_lsp,
            max_lsp_sessions=self.config.max_lsp_sessions,
            active_builds=active_builds,
            queued_builds=queued_builds,
            max_queued_builds=self.config.max_queued_builds,
            build_slots=self.config.build_slots,
            peak_concurrent_builds=peak_builds,
            lsp_cpus=self.lsp_cpu_slice,
            build_cpu_slices=self.build_cpu_slices,
            scratch_free_bytes=free_bytes,
            memory_used_bytes=mem_used,
            memory_soft_limit_bytes=self._memory_soft_limit_bytes,
            lsp_session_mem_limit_bytes=self._lsp_session_mem_limit_bytes,
            lsp_crashes=crashes,
            lsp_recoveries=recoveries,
            lsp_evictions=self._lsp_pool.evictions,
            lsp_memory_recycles=mem_recycles,
            worker_oom_kills=oom_kills,
            host_limits=limits.to_dict(),
            mounted_layers=mounted_layers,
            in_flight_checks=in_flight_checks,
            queued_checks=queued_checks,
            max_concurrent_checks=max_concurrent_checks,
            lsp_threads_per_session=self._lsp_threads_per_session,
            pss_gb=pss_gb,
            load_1m=load_1m,
        )

    def layers(self) -> list[dict[str, Any]]:
        with self._guard:
            items, _ = self._layer_inventory_locked()
            return items

    def list_workspaces(self) -> list[WorkspaceInfo]:
        """Non-blocking workspace inventory (never waits on running builds or LSP checks)."""
        with self._guard:
            items = list(self._workspaces.values())
        pss_map = self._lsp_pool.session_pss_map()
        running_map, queued_map = self._scheduler.workspace_counts()
        return [
            rec.snapshot_info(
                lsp_warm=rec.workspace_id in pss_map,
                active_build_id=running_map.get(rec.workspace_id),
                queued_builds=queued_map.get(rec.workspace_id, 0),
                lsp_pss_bytes=pss_map.get(rec.workspace_id, 0),
            )
            for rec in items
        ]

    def _require_not_draining(self) -> None:
        if self._draining:
            raise ApiError(
                503,
                "backend_draining",
                "server is draining and not accepting new work",
                retryable=True,
            )

    def _ensure_shared_packages(self, layer: LayerSpec) -> Path | None:
        src_pkgs = layer.path / ".lake" / "packages"
        if not src_pkgs.is_dir():
            return None
        if src_pkgs.is_symlink():
            resolved = src_pkgs.resolve()
            if resolved.is_dir():
                return resolved
        key = (layer.toolchain, layer.name)
        with self._guard:
            existing = self._shared_packages.get(key)
            if existing is not None and existing.is_dir():
                return existing
            lock = self._shared_packages_locks.setdefault(key, threading.Lock())
        with lock:
            with self._guard:
                existing = self._shared_packages.get(key)
            if existing is not None and existing.is_dir():
                return existing
            target_parent = self.work_root / "shared-packages" / f"{layer.name}-{layer.toolchain}"
            target_parent.mkdir(parents=True, exist_ok=True)
            target = target_parent / "packages"
            if target.is_dir() and not target.is_symlink():
                with self._guard:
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
            with self._guard:
                self._shared_packages[key] = target
            return target

    def _lookup_existing_workspace_locked(self, workspace_id: str, layer: LayerSpec) -> WorkspaceCustodian | None:
        if workspace_id in self._deleting_workspaces:
            raise ApiError(
                409,
                "workspace_busy",
                f"workspace {workspace_id!r} is currently being deleted; retry shortly",
                retryable=True,
                details={"workspace_id": workspace_id},
            )
        if workspace_id in self._creating_workspaces:
            raise ApiError(
                409,
                "workspace_busy",
                f"workspace {workspace_id!r} is currently being created; retry shortly",
                retryable=True,
                details={"workspace_id": workspace_id},
            )
        existing = self._workspaces.get(workspace_id)
        if existing is not None and existing.layer != layer:
            raise ApiError(
                409,
                "metadata_change_requires_layer_rebuild",
                f"workspace {workspace_id!r} is bound to ({existing.layer.toolchain}, {existing.layer.name}), "
                f"not ({layer.toolchain}, {layer.name}); delete and recreate workspace",
            )
        return existing

    def _get_or_create_workspace(self, workspace_id: str, toolchain: str, base_layer: str) -> WorkspaceCustodian:
        try:
            validate_identifier(workspace_id, "workspace_id")
        except ValidationError as exc:
            raise ApiError(400, "invalid_workspace_id", str(exc)) from exc
        with self._pinned_layer(toolchain, base_layer) as layer:
            with self._guard:
                existing = self._lookup_existing_workspace_locked(workspace_id, layer)
                if existing is not None:
                    return existing

            shared_pkgs = self._ensure_shared_packages(layer)
            self._require_scratch_headroom()
            with self._guard:
                existing = self._lookup_existing_workspace_locked(workspace_id, layer)
                if existing is not None:
                    return existing

                ws_dir = self.workspaces_dir / workspace_id
                if ws_dir.exists():
                    shutil.rmtree(ws_dir)
                empty_proj = self.work_root / f".empty-init-{uuid.uuid4().hex[:8]}"
                empty_proj.mkdir(parents=True, exist_ok=True)
                try:
                    for meta_name in PROTECTED_METADATA_FILES:
                        src_meta = layer.path / meta_name
                        if src_meta.is_file():
                            shutil.copy2(src_meta, empty_proj / meta_name)
                    compose_layered_workspace(
                        layer.path,
                        empty_proj,
                        ws_dir,
                        strict_manifest=False,
                        private_lake=True,
                        shared_packages_dir=shared_pkgs,
                    )
                finally:
                    shutil.rmtree(empty_proj, ignore_errors=True)

                base_meta: dict[str, str] = {}
                for meta_name in PROTECTED_METADATA_FILES:
                    p = ws_dir / meta_name
                    if p.is_file():
                        base_meta[meta_name] = sha256_file(p)

                rec = WorkspaceCustodian(
                    workspace_id=workspace_id,
                    layer=layer,
                    path=ws_dir,
                    base_metadata_hashes=base_meta,
                )
                self._workspaces[workspace_id] = rec
                return rec

    def _require_workspace(self, workspace_id: str, *, allow_dirty: bool = False) -> WorkspaceCustodian:
        with self._guard:
            if workspace_id in self._deleting_workspaces:
                raise ApiError(
                    409,
                    "workspace_busy",
                    f"workspace {workspace_id!r} is currently being deleted; retry shortly",
                    retryable=True,
                    details={"workspace_id": workspace_id},
                )
            rec = self._workspaces.get(workspace_id)
        if rec is None:
            raise ApiError(
                404,
                "workspace_not_found",
                f"workspace {workspace_id!r} does not exist on this server; sync it first",
                retryable=True,
            )
        if not allow_dirty:
            with rec.meta_lock:
                is_dirty = rec.dirty
            if is_dirty:
                raise ApiError(
                    409,
                    "workspace_dirty",
                    f"workspace {workspace_id!r} suffered an interrupted sync; run a full sync to repair it",
                    retryable=True,
                    details={"workspace_id": workspace_id},
                )
        return rec

    def _cancel_workspace_builds(self, workspace_id: str, *, reason: str) -> list[str]:
        active_id, queued_ids = self._scheduler.workspace_build_ids(workspace_id)
        cancelled: list[str] = []
        for bid in queued_ids:
            with contextlib.suppress(ApiError):
                self.cancel_build(bid, reason=reason)
                cancelled.append(bid)
        if active_id is not None:
            with contextlib.suppress(ApiError):
                self.cancel_build(active_id, reason=reason)
                cancelled.append(active_id)
        return cancelled

    def _resolve_sync_file_bytes(
        self,
        rec: WorkspaceCustodian,
        rel: str,
        sha: str,
        decoded_blobs: Mapping[str, bytes],
    ) -> bytes | None:
        raw = decoded_blobs.get(sha)
        if raw is not None:
            return raw
        raw = self._blob_store.read_blob(sha)
        if raw is not None:
            return raw
        ws_file = rec.path / rel
        if ws_file.is_file():
            return ws_file.read_bytes()
        base_file = rec.layer.path / rel
        if base_file.is_file():
            return base_file.read_bytes()
        return None

    @staticmethod
    def _validate_sha256_hex(value: Any, label: str) -> str:
        if not isinstance(value, str) or len(value) != 64 or any(c not in "0123456789abcdef" for c in value.lower()):
            raise ApiError(400, "invalid_request", f"invalid sha256 for {label}: {value!r}")
        return value.lower()

    def _preflight_sync_metadata_and_dirs(
        self,
        rec: WorkspaceCustodian,
        *,
        is_delta: bool,
        effective_overlay: bool,
        cur_files: Mapping[str, str],
        was_dirty: bool,
        expected_base_sha: str | None,
        normalized_manifest: dict[str, str],
        normalized_delta: Mapping[str, str],
        normalized_deleted: Sequence[str],
        normalized_keep_dirs: Sequence[str],
    ) -> dict[str, str]:
        """Validate delta base digest, metadata immutability/deletion rules, and `keep_dirs` collisions."""
        strict_meta = IMMUTABLE_METADATA_FILES if effective_overlay else PROTECTED_METADATA_FILES
        if is_delta:
            actual_digest = manifest_digest(cur_files)
            if was_dirty or actual_digest != expected_base_sha:
                raise ApiError(
                    409,
                    "manifest_base_mismatch",
                    f"workspace {rec.workspace_id!r} requires full resync (dirty={was_dirty}, "
                    f"digest={actual_digest[:12]} vs expected={expected_base_sha[:12] if expected_base_sha else ''})",
                    retryable=True,
                    details={
                        "expected_manifest_sha256": expected_base_sha,
                        "actual_manifest_sha256": None if was_dirty else actual_digest,
                        "dirty": was_dirty,
                    },
                    blame="client_contract",
                )
            for rel in normalized_deleted:
                if rel in strict_meta:
                    raise ApiError(
                        409,
                        "metadata_change_requires_layer_rebuild",
                        f"cannot mutate {rel!r} inside a live workspace; rebuild the base layer",
                        details={"file": rel},
                    )
            resolved_manifest = dict(cur_files)
            for rel in normalized_deleted:
                resolved_manifest.pop(rel, None)
            resolved_manifest.update(normalized_delta)
        else:
            resolved_manifest = normalized_manifest

        # Preflight: forbid deleting required overlay metadata (lake-manifest.json or the sole lakefile)
        # instead of silently ignoring the deletion while returning applied=True.
        if effective_overlay:
            mf_deleted = (
                ("lake-manifest.json" in normalized_deleted)
                if is_delta
                else ("lake-manifest.json" in cur_files and "lake-manifest.json" not in resolved_manifest)
            )
            if mf_deleted:
                raise ApiError(
                    409,
                    "metadata_change_requires_layer_rebuild",
                    "cannot delete 'lake-manifest.json' from a live overlay workspace; rebuild or recreate workspace",
                    details={"file": "lake-manifest.json"},
                )
            lf_deleted = (
                any(k in normalized_deleted for k in ("lakefile.toml", "lakefile.lean"))
                if is_delta
                else any(k in cur_files and k not in resolved_manifest for k in ("lakefile.toml", "lakefile.lean"))
            )
            if lf_deleted and ("lakefile.toml" not in resolved_manifest and "lakefile.lean" not in resolved_manifest):
                raise ApiError(
                    409,
                    "metadata_change_requires_layer_rebuild",
                    "cannot delete the sole lakefile from a live overlay workspace; replace it or recreate workspace",
                    details={"file": "lakefile"},
                )

        # Preflight: reject keep_dirs colliding with any desired file path (or parent/child path conflict).
        desired_file_set = set(resolved_manifest.keys())
        desired_parent_dirs: set[str] = set()
        for rel in desired_file_set:
            parts = rel.split("/")
            for idx in range(1, len(parts)):
                desired_parent_dirs.add("/".join(parts[:idx]))
        for rel in desired_file_set:
            if rel in desired_parent_dirs:
                raise ApiError(400, "invalid_path", f"file path collides with directory prefix: {rel!r}")
        for d in normalized_keep_dirs:
            if d in desired_file_set:
                raise ApiError(400, "invalid_path", f"keep_dir {d!r} collides with file in manifest")
            d_parts = d.split("/")
            for idx in range(1, len(d_parts)):
                prefix = "/".join(d_parts[:idx])
                if prefix in desired_file_set:
                    raise ApiError(400, "invalid_path", f"keep_dir {d!r} traverses file {prefix!r} in manifest")
            existing_d = rec.path / d
            assert_within_workspace(rec.path, existing_d)
            if existing_d.exists() and not existing_d.is_dir():
                will_delete = (d in cur_files) and (d not in desired_file_set) and (d not in PROTECTED_METADATA_FILES)
                if not will_delete:
                    raise ApiError(400, "invalid_path", f"keep_dir {d!r} collides with existing non-directory file")

        strict_check_source = normalized_delta if is_delta else resolved_manifest
        for meta_name in strict_meta:
            if meta_name in strict_check_source:
                expected = rec.base_metadata_hashes.get(meta_name)
                if expected is None or strict_check_source[meta_name] != expected:
                    raise ApiError(
                        409,
                        "metadata_change_requires_layer_rebuild",
                        f"cannot mutate {meta_name!r} inside a live workspace; rebuild the base layer",
                        details={"file": meta_name},
                    )
        return resolved_manifest

    def _validate_overlay_metadata_and_closure(
        self,
        rec: WorkspaceCustodian,
        normalized_manifest: Mapping[str, str],
        decoded_blobs: Mapping[str, bytes],
    ) -> None:
        """Validate overlaid `lake-manifest.json` pins and hermetic closure (Note [Hermetic Closure & Metadata Overlay])."""
        toml_bytes = (
            self._resolve_sync_file_bytes(rec, "lakefile.toml", normalized_manifest["lakefile.toml"], decoded_blobs)
            if "lakefile.toml" in normalized_manifest
            else None
        )
        mf_bytes: bytes | None = None
        if "lake-manifest.json" in normalized_manifest:
            mf_sha = normalized_manifest["lake-manifest.json"]
            mf_bytes = self._resolve_sync_file_bytes(rec, "lake-manifest.json", mf_sha, decoded_blobs)
            if mf_sha != rec.base_metadata_hashes.get("lake-manifest.json"):
                if mf_bytes is None:
                    raise ApiError(
                        409,
                        "metadata_change_requires_layer_rebuild",
                        "unable to validate overlaid lake-manifest.json",
                        details={"file": "lake-manifest.json"},
                    )
                try:
                    new_pins = parse_manifest_package_pins_bytes(mf_bytes)
                except Exception as exc:
                    raise ApiError(
                        409,
                        "metadata_change_requires_layer_rebuild",
                        f"invalid lake-manifest.json: {exc}",
                        details={"file": "lake-manifest.json"},
                    ) from exc
                if not manifest_pins_are_subset(new_pins, rec.layer.packages):
                    mismatched = {
                        k: {"requested": v, "layer": rec.layer.packages.get(k)}
                        for k, v in new_pins.items()
                        if rec.layer.packages.get(k) != v
                    }
                    raise ApiError(
                        409,
                        "metadata_change_requires_layer_rebuild",
                        "overlaid lake-manifest.json requires package pins not satisfied by base layer",
                        details={"file": "lake-manifest.json", "mismatched_packages": mismatched},
                    )
        escapes = validate_hermetic_project_closure(toml_bytes=toml_bytes, manifest_bytes=mf_bytes)
        if escapes:
            raise ApiError(
                400,
                "non_hermetic_path_dependency",
                "overlaid project declares parent-escaping relative path dependency(ies) that cannot mount hermetically: "
                + ", ".join(escapes),
                details={"escaping_paths": escapes},
            )

    def _apply_workspace_mutations(
        self,
        rec: WorkspaceCustodian,
        *,
        cur_files: dict[str, str],
        matched_on_disk: Sequence[tuple[str, str]],
        to_copy_from_base: Sequence[tuple[str, str]],
        to_write: Sequence[tuple[str, str]],
        decoded_blobs: Mapping[str, bytes],
        normalized_manifest: Mapping[str, str],
        normalized_deleted: Sequence[str],
        normalized_keep_dirs: Sequence[str],
        is_delta: bool,
        was_dirty: bool,
        effective_overlay: bool,
        overlay_meta_touched: bool,
    ) -> tuple[list[str], list[str], list[str], list[tuple[str, int]], bool]:
        """Apply ALL disk writes & deletions BEFORE touching LSP (Note [Write-Before-LSP & Ghost-.olean Soundness]).

        If any disk mutation fails mid-apply, invalidates `rec.dirty = True` and clears `rec.files`
        so no future delta sync or check/build can trust a stale digest over a half-written tree.
        """
        written_paths: list[str] = []
        watched_changes: list[tuple[str, int]] = []
        deleted_paths: list[str] = []
        purged_artifacts: list[str] = []
        metadata_changed = False
        try:
            for rel, sha in matched_on_disk:
                cur_files[rel] = sha
            for rel, sha in to_copy_from_base:
                target = rec.path / rel
                assert_within_workspace(rec.path, target)
                existed = target.is_file()
                target.parent.mkdir(parents=True, exist_ok=True)
                target.unlink(missing_ok=True)
                shutil.copy2(rec.layer.path / rel, target)
                cur_files[rel] = sha
                written_paths.append(rel)
                if rel in OVERLAY_ALLOWED_METADATA_FILES:
                    metadata_changed = True
                watched_changes.append((rel, WATCHED_FILE_CHANGED if existed else WATCHED_FILE_CREATED))
            for rel, sha in to_write:
                target = rec.path / rel
                assert_within_workspace(rec.path, target)
                existed = target.is_file()
                tmp_file = self.work_root / f".blob-{uuid.uuid4().hex}"
                try:
                    if sha in decoded_blobs:
                        tmp_file.write_bytes(decoded_blobs[sha])
                    else:
                        self._blob_store.touch_blob(sha)
                        shutil.copyfile(self._blob_store.path_for(sha), tmp_file)
                    replace_file(tmp_file, target)
                finally:
                    tmp_file.unlink(missing_ok=True)
                cur_files[rel] = sha
                written_paths.append(rel)
                if rel in OVERLAY_ALLOWED_METADATA_FILES:
                    metadata_changed = True
                watched_changes.append((rel, WATCHED_FILE_CHANGED if existed else WATCHED_FILE_CREATED))

            if effective_overlay and overlay_meta_touched:
                has_toml = "lakefile.toml" in normalized_manifest
                has_lean = "lakefile.lean" in normalized_manifest
                drop_name = "lakefile.toml" if (has_lean and not has_toml) else ("lakefile.lean" if (has_toml and not has_lean) else None)
                if drop_name and (rec.path / drop_name).is_file():
                    (rec.path / drop_name).unlink(missing_ok=True)
                    cur_files.pop(drop_name, None)
                    deleted_paths.append(drop_name)
                    metadata_changed = True

            desired = set(normalized_manifest.keys())
            delete_candidates = normalized_deleted if is_delta else sorted(list(cur_files.keys()))
            for rel in delete_candidates:
                if rel in PROTECTED_METADATA_FILES or rel in desired or rel not in cur_files:
                    continue
                target = rec.path / rel
                assert_within_workspace(rec.path, target)
                target.unlink(missing_ok=True)
                del cur_files[rel]
                deleted_paths.append(rel)
                purged_artifacts.extend(purge_module_artifacts(rec.path, rel))
                watched_changes.append((rel, WATCHED_FILE_DELETED))

            # When recovering from a dirty/interrupted prior sync, also remove any untracked
            # workspace files left behind on disk outside `.lake`/`.git`/protected metadata.
            if was_dirty and not is_delta:
                for dirpath, dirnames, filenames in os.walk(rec.path):
                    cur_dir = Path(dirpath)
                    if cur_dir == rec.path:
                        dirnames[:] = [dn for dn in dirnames if dn not in (".git", ".lake")]
                    for fname in filenames:
                        fpath = cur_dir / fname
                        rel_disk = fpath.relative_to(rec.path).as_posix()
                        if rel_disk in desired or rel_disk in PROTECTED_METADATA_FILES:
                            continue
                        fpath.unlink(missing_ok=True)
                        deleted_paths.append(rel_disk)
                        purged_artifacts.extend(purge_module_artifacts(rec.path, rel_disk))
                        watched_changes.append((rel_disk, WATCHED_FILE_DELETED))

            for d in normalized_keep_dirs:
                dir_path = rec.path / d
                assert_within_workspace(rec.path, dir_path)
                dir_path.mkdir(parents=True, exist_ok=True)
        except BaseException:
            with rec.meta_lock:
                rec.dirty = True
                rec.files.clear()
            self._lsp_pool.evict(rec.workspace_id, only_if_idle=False)
            raise
        return written_paths, deleted_paths, purged_artifacts, watched_changes, metadata_changed

    def sync_workspace(
        self,
        workspace_id: str,
        *,
        toolchain: str,
        base_layer: str,
        manifest: Mapping[str, str] | None = None,
        base_manifest_sha256: str | None = None,
        delta_manifest: Mapping[str, str] | None = None,
        deleted_files: Sequence[str] = (),
        blobs: Mapping[str, str] | None = None,
        keep_dirs: Sequence[str] = (),
        busy_wait_s: float | None = None,
        cancel_active_builds: bool = False,
        allow_metadata_overlay: bool = False,
    ) -> SyncResult:
        """Two-step manifest handshake: full manifest or delta fast-path (`base_manifest_sha256`)."""
        self._require_not_draining()
        self._touch_activity()

        is_delta = base_manifest_sha256 is not None
        if manifest is not None and is_delta:
            raise ApiError(
                400,
                "invalid_request",
                "specify either 'manifest' or 'base_manifest_sha256' delta sync, not both",
            )
        if manifest is None and not is_delta:
            raise ApiError(400, "invalid_request", "sync requires either 'manifest' or 'base_manifest_sha256'")
        if not is_delta and (delta_manifest is not None or deleted_files):
            raise ApiError(400, "invalid_request", "'delta_manifest' and 'deleted_files' require 'base_manifest_sha256'")

        normalized_manifest: dict[str, str] = {}
        normalized_delta: dict[str, str] = {}
        normalized_deleted: list[str] = []
        expected_base_sha: str | None = None

        if is_delta:
            expected_base_sha = self._validate_sha256_hex(base_manifest_sha256, "base_manifest_sha256")
            if delta_manifest is not None:
                if not isinstance(delta_manifest, Mapping):
                    raise ApiError(400, "invalid_request", "delta_manifest must be a JSON object mapping rel_path -> sha256")
                for raw_path, sha in delta_manifest.items():
                    rel = validate_workspace_relpath(raw_path)
                    normalized_delta[rel] = self._validate_sha256_hex(sha, repr(rel))
            if isinstance(deleted_files, (str, bytes)) or not isinstance(deleted_files, Sequence):
                raise ApiError(400, "invalid_request", "deleted_files must be a list of workspace-relative paths")
            normalized_deleted = sorted({validate_workspace_relpath(raw_path) for raw_path in deleted_files})
            overlap = sorted(set(normalized_delta) & set(normalized_deleted))
            if overlap:
                raise ApiError(
                    400,
                    "invalid_request",
                    f"paths cannot appear in both delta_manifest and deleted_files: {', '.join(overlap[:5])}",
                )
        else:
            if not isinstance(manifest, Mapping):
                raise ApiError(400, "invalid_request", "manifest must be a JSON object mapping rel_path -> sha256")
            for raw_path, sha in manifest.items():
                rel = validate_workspace_relpath(raw_path)
                normalized_manifest[rel] = self._validate_sha256_hex(sha, repr(rel))

        normalized_keep_dirs = [validate_workspace_relpath(d) for d in keep_dirs]
        if is_delta:
            try:
                validate_identifier(workspace_id, "workspace_id")
            except ValidationError as exc:
                raise ApiError(400, "invalid_workspace_id", str(exc)) from exc
            layer = self._resolve_layer(toolchain, base_layer)
            with self._guard:
                rec = self._lookup_existing_workspace_locked(workspace_id, layer)
            if rec is None:
                raise ApiError(
                    409,
                    "manifest_base_mismatch",
                    f"workspace {workspace_id!r} does not exist on this server; retry with full manifest",
                    retryable=True,
                    details={"expected_manifest_sha256": expected_base_sha, "actual_manifest_sha256": None},
                    blame="client_contract",
                )
        else:
            rec = self._get_or_create_workspace(workspace_id, toolchain, base_layer)
        effective_overlay = bool(allow_metadata_overlay or rec.layer.allow_metadata_overlay)

        if cancel_active_builds:
            self._cancel_workspace_builds(workspace_id, reason="superseded_by_sync")

        eff_wait = self.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        with rec.fs_lock, self._scheduler.acquire_non_build_access(workspace_id, wait_s=eff_wait):
            skip_meta = IMMUTABLE_METADATA_FILES if effective_overlay else PROTECTED_METADATA_FILES
            with rec.meta_lock:
                cur_files = dict(rec.files)
                was_dirty = rec.dirty

            normalized_manifest = self._preflight_sync_metadata_and_dirs(
                rec,
                is_delta=is_delta,
                effective_overlay=effective_overlay,
                cur_files=cur_files,
                was_dirty=was_dirty,
                expected_base_sha=expected_base_sha,
                normalized_manifest=normalized_manifest,
                normalized_delta=normalized_delta,
                normalized_deleted=normalized_deleted,
                normalized_keep_dirs=normalized_keep_dirs,
            )

            decoded_blobs: dict[str, bytes] = {}
            if blobs:
                for sha, b64_payload in blobs.items():
                    key = sha.lower()
                    try:
                        raw = base64.b64decode(b64_payload.encode("ascii"), validate=True)
                    except Exception as exc:
                        raise ApiError(400, "invalid_request", f"invalid base64 blob for {sha!r}") from exc
                    if sha256_bytes(raw) != key:
                        raise ApiError(400, "invalid_request", f"blob content digest mismatch for {sha!r}")
                    decoded_blobs[key] = raw
                    self._tracer.save_blob(key, raw)

            need_blobs: list[str] = []
            need_blobs_set: set[str] = set()
            to_write: list[tuple[str, str]] = []
            to_copy_from_base: list[tuple[str, str]] = []
            matched_on_disk: list[tuple[str, str]] = []

            scan_items = sorted(normalized_delta.items()) if is_delta else sorted(normalized_manifest.items())
            candidate_blob_shas: set[str] = {
                sha for rel, sha in scan_items if rel not in skip_meta and sha not in decoded_blobs
            }
            if effective_overlay:
                for meta_name in ("lakefile.toml", "lake-manifest.json"):
                    meta_sha = normalized_manifest.get(meta_name)
                    if meta_sha and meta_sha not in decoded_blobs:
                        candidate_blob_shas.add(meta_sha)

            with self._blob_store.pin_blobs(candidate_blob_shas):
                for rel, sha in scan_items:
                    if rel in skip_meta:
                        continue
                    target = rec.path / rel
                    if not was_dirty and cur_files.get(rel) == sha and target.is_file():
                        continue
                    if target.is_file() and not target.is_symlink() and sha256_file(target) == sha:
                        matched_on_disk.append((rel, sha))
                        continue
                    base_candidate = rec.layer.path / rel
                    if base_candidate.is_file() and not base_candidate.is_symlink() and sha256_file(base_candidate) == sha:
                        to_copy_from_base.append((rel, sha))
                        continue
                    if sha in decoded_blobs:
                        to_write.append((rel, sha))
                    elif self._blob_store.has_blob(sha):
                        self._blob_store.touch_blob(sha)
                        to_write.append((rel, sha))
                    elif sha not in need_blobs_set:
                        need_blobs_set.add(sha)
                        need_blobs.append(sha)

                if need_blobs:
                    with rec.meta_lock:
                        if not is_delta and not was_dirty:
                            for rel, sha in matched_on_disk:
                                cur_files[rel] = sha
                            rec.files = cur_files
                        digest = manifest_digest(rec.files)
                    return SyncResult(
                        workspace_id=workspace_id,
                        applied=False,
                        need_blobs=tuple(need_blobs),
                        written=(),
                        deleted=(),
                        purged_artifacts=(),
                        manifest_sha256=digest,
                        delta_applied=False,
                    )

                overlay_meta_touched = (not is_delta) or bool(
                    (set(normalized_delta) | set(normalized_deleted)) & OVERLAY_ALLOWED_METADATA_FILES
                )
                if effective_overlay and overlay_meta_touched:
                    self._validate_overlay_metadata_and_closure(rec, normalized_manifest, decoded_blobs)

                written_paths, deleted_paths, purged_artifacts, watched_changes, metadata_changed = (
                    self._apply_workspace_mutations(
                        rec,
                        cur_files=cur_files,
                        matched_on_disk=matched_on_disk,
                        to_copy_from_base=to_copy_from_base,
                        to_write=to_write,
                        decoded_blobs=decoded_blobs,
                        normalized_manifest=normalized_manifest,
                        normalized_deleted=normalized_deleted,
                        normalized_keep_dirs=normalized_keep_dirs,
                        is_delta=is_delta,
                        was_dirty=was_dirty,
                        effective_overlay=effective_overlay,
                        overlay_meta_touched=overlay_meta_touched,
                    )
                )

            with rec.meta_lock:
                rec.files = cur_files
                rec.dirty = False
                rec.last_used_utc = utc_now()
                rec.last_used_mono = time.monotonic()
                digest = manifest_digest(rec.files)
                first_scan = not rec.scanned_initial_imports
                scan_candidates = (
                    [p for p in sorted(rec.files) if p.endswith(".lean")]
                    if first_scan
                    else [p for p in written_paths if p.endswith(".lean")]
                )
                scan_lean_paths = scan_candidates if len(scan_candidates) <= MAX_SYNC_AUTO_MATERIALIZE_FILES else []

            materialized = self._auto_materialize_for_files(rec, scan_lean_paths, notify_lsp=False)
            if self.config.auto_materialize_imports and first_scan:
                with rec.meta_lock:
                    rec.scanned_initial_imports = True

            if metadata_changed:
                self._lsp_pool.evict(workspace_id, only_if_idle=False)
            else:
                self._lsp_pool.notify_if_warm(
                    workspace_id,
                    watched_changes,
                    close_open_files=bool(materialized or purged_artifacts),
                )

            return SyncResult(
                workspace_id=workspace_id,
                applied=True,
                need_blobs=(),
                written=tuple(written_paths),
                deleted=tuple(deleted_paths),
                purged_artifacts=tuple(purged_artifacts),
                manifest_sha256=digest,
                materialized_imports=tuple(materialized),
                delta_applied=is_delta,
            )

    def materialize_workspace_imports(
        self,
        workspace_id: str,
        *,
        modules: Sequence[str] | None = None,
        busy_wait_s: float | None = None,
    ) -> dict[str, Any]:
        """Explicitly materialize missing upstream `.olean`s for `modules` (or all workspace `.lean` imports)."""
        self._require_not_draining()
        self._require_scratch_headroom()
        self._touch_activity()
        rec = self._require_workspace(workspace_id)
        eff_wait = self.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)

        with rec.fs_lock, self._scheduler.acquire_non_build_access(workspace_id, wait_s=eff_wait):
            if modules is not None:
                requested = []
                for m in modules:
                    if not isinstance(m, str) or not _LEAN_MODULE_RE.fullmatch(m):
                        raise ApiError(400, "invalid_request", f"invalid Lean module name: {m!r}")
                    requested.append(m)
            else:
                requested = []
                with rec.meta_lock:
                    lean_paths = [p for p in sorted(rec.files) if p.endswith(".lean")]
                for rel in lean_paths:
                    p = rec.path / rel
                    if p.is_file():
                        requested.extend(extract_lean_imports(p.read_text(encoding="utf-8", errors="replace")))
            mat_cpus = self.build_cpu_slices[0] if self.build_cpu_slices else self.lsp_cpu_slice
            shared_pkgs = self._ensure_shared_packages(rec.layer)
            materialized = self._materializer.ensure_modules(
                rec,
                requested,
                cpu_slice=mat_cpus,
                timeout_s=self.config.materialize_timeout_s,
                shared_packages_dir=shared_pkgs,
            )
            rec.touch()
            with rec.meta_lock:
                lean_files = [(p, WATCHED_FILE_CHANGED) for p in sorted(rec.files) if p.endswith(".lean")]
            if materialized:
                self._lsp_pool.notify_if_warm(workspace_id, lean_files, close_open_files=True)
            return {
                "ok": True,
                "workspace_id": workspace_id,
                "materialized_imports": materialized,
            }

    def _auto_materialize_for_files(
        self,
        rec: WorkspaceCustodian,
        rel_files: Sequence[str],
        *,
        notify_lsp: bool = True,
    ) -> list[str]:
        if not self.config.auto_materialize_imports or not rel_files:
            return []
        imports: list[str] = []
        for rel in rel_files:
            if not rel.endswith(".lean"):
                continue
            p = rec.path / rel
            if p.is_file():
                imports.extend(extract_lean_imports(p.read_text(encoding="utf-8", errors="replace")))
        if not imports:
            return []
        mat_cpus = self.build_cpu_slices[0] if self.build_cpu_slices else self.lsp_cpu_slice
        shared_pkgs = self._ensure_shared_packages(rec.layer)
        materialized = self._materializer.ensure_modules(
            rec,
            imports,
            cpu_slice=mat_cpus,
            timeout_s=self.config.materialize_timeout_s,
            shared_packages_dir=shared_pkgs,
            allow_untrusted_skip=True,
        )
        if notify_lsp and materialized:
            self._lsp_pool.notify_if_warm(rec.workspace_id, (), close_open_files=True)
        return materialized

    def analyze_workspace(
        self,
        workspace_id: str,
        *,
        files: Sequence[str] | None = None,
        busy_wait_s: float | None = None,
        max_nodes: int = 50000,
    ) -> WorkspaceAnalysis:
        """Walk the transitive import DAG of `files` and report missing `.olean`s + interface compatibility."""
        self._require_not_draining()
        self._touch_activity()
        rec = self._require_workspace(workspace_id)
        eff_wait = self.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        t0 = time.monotonic()

        with rec.fs_lock, self._scheduler.acquire_non_build_access(workspace_id, wait_s=eff_wait):
            if files:
                target_files = [validate_workspace_relpath(f) for f in files]
                for rel in target_files:
                    if not (rec.path / rel).is_file():
                        raise ApiError(404, "file_not_found", f"file not found in workspace {workspace_id!r}: {rel}")
            else:
                with rec.meta_lock:
                    target_files = [p for p in sorted(rec.files) if p.endswith(".lean")][:200]

            lean_home = self.get_toolchain_path(rec.layer.toolchain)
            ws_roots = project_source_roots(rec.path)

            ready: set[str] = set()
            missing_local: list[str] = []
            missing_local_set: set[str] = set()
            missing_upstream: list[str] = []
            missing_upstream_set: set[str] = set()
            unknown_imports: list[str] = []
            unknown_set: set[str] = set()
            interface_warnings: list[str] = []
            visited_mods: set[str] = set()
            queue: deque[str] = deque()
            target_modules: list[str] = []

            for rel in target_files:
                tmod = lean_file_to_module(rec.path, rel, source_roots=ws_roots)
                if tmod and tmod not in target_modules:
                    target_modules.append(tmod)
                p = rec.path / rel
                if p.is_file():
                    text = p.read_text(encoding="utf-8", errors="replace")
                    direct_imports = extract_lean_imports(text)
                    if (
                        rec.layer.artifact_mode == "public_only"
                        and not file_uses_module_system(text)
                        and any(module_to_local_lean_path(rec.path, imp, source_roots=ws_roots) is None for imp in direct_imports)
                    ):
                        interface_warnings.append(
                            f"{rel}: non-module file on public_only layer {rec.layer.name!r} imports upstream modules "
                            "without .olean.private artifacts; add a `module` header or use a full-artifact layer"
                        )
                    for imp in direct_imports:
                        if imp not in visited_mods:
                            visited_mods.add(imp)
                            queue.append(imp)

            while queue and len(visited_mods) <= max_nodes:
                mod = queue.popleft()
                if not _LEAN_MODULE_RE.fullmatch(mod):
                    continue
                if olean_exists_in_tree(rec.path, lean_home, mod):
                    ready.add(mod)
                    continue
                local_src = module_to_local_lean_path(rec.path, mod, source_roots=ws_roots)
                if local_src is not None:
                    if mod not in missing_local_set:
                        missing_local_set.add(mod)
                        missing_local.append(mod)
                    try:
                        sub_imports = extract_lean_imports(local_src.read_text(encoding="utf-8", errors="replace"))
                    except OSError:
                        sub_imports = []
                    for sub in sub_imports:
                        if sub not in visited_mods:
                            visited_mods.add(sub)
                            queue.append(sub)
                elif upstream_package_has_source(rec.path, mod):
                    if mod not in missing_upstream_set:
                        missing_upstream_set.add(mod)
                        missing_upstream.append(mod)
                else:
                    if mod not in unknown_set:
                        unknown_set.add(mod)
                        unknown_imports.append(mod)

            rec_targets = tuple(target_modules) if (missing_local and target_modules) else tuple(missing_local[:32])
            return WorkspaceAnalysis(
                workspace_id=workspace_id,
                files=tuple(target_files),
                ready_count=len(ready),
                missing_local=tuple(missing_local),
                missing_upstream=tuple(missing_upstream),
                unknown_imports=tuple(unknown_imports),
                recommended_build_targets=rec_targets,
                cold_local_closure=len(missing_local) > 0,
                elapsed_s=time.monotonic() - t0,
                interface_warnings=tuple(interface_warnings),
            )

    def _validate_ensure_packages(self, packages: Sequence[Mapping[str, Any]]) -> list[dict[str, str]]:
        if not isinstance(packages, Sequence) or isinstance(packages, (str, bytes)):
            raise ApiError(400, "invalid_request", "packages must be a list of {name, url, rev} objects")
        allowed_hosts = {h.lower() for h in self.config.allowed_upstream_hosts}
        cleaned: list[dict[str, str]] = []
        seen: set[str] = set()
        for entry in packages:
            if not isinstance(entry, Mapping):
                raise ApiError(400, "invalid_request", "each package entry must be a JSON object")
            raw_name = str(entry.get("name", "")).strip()
            raw_url = str(entry.get("url", "")).strip()
            raw_rev = str(entry.get("rev", "")).strip()
            try:
                validate_identifier(raw_name, "package.name")
            except ValidationError as exc:
                raise ApiError(400, "invalid_request", str(exc)) from exc
            if raw_name in seen:
                raise ApiError(400, "invalid_request", f"duplicate package name: {raw_name!r}")
            seen.add(raw_name)
            if not _GIT_REV_RE.fullmatch(raw_rev):
                raise ApiError(400, "invalid_request", f"invalid git rev for {raw_name!r}: {raw_rev!r}")
            parsed = urlparse(raw_url)
            host = (parsed.hostname or "").lower()
            if parsed.scheme != "https" or not host or host not in allowed_hosts:
                raise ApiError(
                    400,
                    "untrusted_upstream_url",
                    f"package {raw_name!r} URL {raw_url!r} must use https:// on allowlisted host {sorted(allowed_hosts)}",
                    details={"package": raw_name, "url": raw_url, "allowed_hosts": sorted(allowed_hosts)},
                )
            if any(ch in raw_url for ch in ('"', "'", "\n", "\r", "\x00", " ")):
                raise ApiError(400, "invalid_request", f"illegal character in package URL: {raw_url!r}")
            cleaned.append({"name": raw_name, "url": raw_url, "rev": raw_rev})
        return cleaned

    def _ensure_toolchain_loaded(self, toolchain: str) -> Path:
        with self._guard:
            existing = self._toolchains.get(toolchain)
        if existing is not None and existing.is_dir():
            return existing
        packs_dir = self.config.toolchain_packs_dir
        if packs_dir is None or not packs_dir.is_dir():
            raise ApiError(
                404,
                "toolchain_not_available",
                f"toolchain {toolchain!r} is not loaded and no toolchain_packs_dir is configured",
                details={"toolchain": toolchain},
            )
        archive = packs_dir / f"toolchain-{toolchain}.tar"
        if not archive.is_file():
            raise ApiError(
                404,
                "toolchain_not_available",
                f"toolchain pack {archive.name!r} not found in {packs_dir}; run pack-toolchain {toolchain}",
                details={"toolchain": toolchain, "expected_pack": str(archive)},
            )
        dst = self.dynamic_toolchains_dir / toolchain
        if not dst.is_dir():
            stage = self.dynamic_toolchains_dir / f".stage-{toolchain}-{uuid.uuid4().hex[:8]}"
            stage.mkdir(parents=True, exist_ok=True)
            try:
                try:
                    extract_archive_portable(archive, stage)
                except ValidationError as exc:
                    raise ApiError(400, "invalid_toolchain_pack", str(exc)) from exc
                if (stage / "bin" / "lean").is_file():
                    extracted_root = stage
                else:
                    subdirs = [p for p in stage.iterdir() if p.is_dir()]
                    if len(subdirs) == 1 and (subdirs[0] / "bin" / "lean").is_file():
                        extracted_root = subdirs[0]
                    else:
                        raise ApiError(500, "invalid_toolchain_pack", f"unpacked {archive.name} missing bin/lean")
                os.replace(extracted_root, dst) if extracted_root == stage else shutil.move(str(extracted_root), str(dst))
            finally:
                if stage.exists():
                    shutil.rmtree(stage, ignore_errors=True)
        return self.register_toolchain(toolchain, dst)

    def _default_build_synthetic_env(
        self,
        env_dir: Path,
        toolchain: str,
        packages: Sequence[Mapping[str, str]],
        lean_home: Path,
        fetch_mathlib_cache: bool,
    ) -> None:
        (env_dir / "lean-toolchain").write_text(f"leanprover/lean4:{toolchain}\n", encoding="utf-8")
        toml_lines = [
            'name = "lk_env"',
            'version = "0.1.0"',
            "",
        ]
        for pkg in packages:
            toml_lines.extend(
                [
                    "[[require]]",
                    f'name = "{pkg["name"]}"',
                    f'git = "{pkg["url"]}"',
                    f'rev = "{pkg["rev"]}"',
                    "",
                ]
            )
        (env_dir / "lakefile.toml").write_text("\n".join(toml_lines), encoding="utf-8")

        log_path = env_dir / ".ensure.log"
        cpu_slice = self.build_cpu_slices[0] if self.build_cpu_slices else self.lsp_cpu_slice
        # Lexical hygiene (Note [Lexical Layer Hygiene]): explicitly scrub any ambient
        # LAKE_CONFIG or LAKE_ARTIFACT_CACHE so unrelated layer configs never leak in.
        extra_env: dict[str, str] = {
            "LEAN_HOME": str(lean_home),
            "LEAN_NUM_THREADS": str(max(1, len(cpu_slice))),
            "MATHLIB_NO_CACHE_ON_UPDATE": "1",
            "TZ": "UTC",
        }
        unset_env = (
            "LAKE_CONFIG",
            "LAKE_ARTIFACT_CACHE",
            "APPTAINERENV_LAKE_CONFIG",
            "APPTAINERENV_LAKE_ARTIFACT_CACHE",
            "SINGULARITYENV_LAKE_CONFIG",
            "SINGULARITYENV_LAKE_ARTIFACT_CACHE",
        )

        def _run_trusted(argv: Sequence[str]) -> int:
            return run_trusted_command(
                env_dir,
                log_path,
                argv,
                inbox=self.config.inbox,
                timeout_s=self.config.ensure_timeout_s,
                extra_env=extra_env,
                unset_env=unset_env,
                cpu_slice=cpu_slice,
            )

        rc = _run_trusted(["lake", "update"])
        if rc != 0:
            raise ApiError(
                502,
                "environment_ensure_failed",
                f"lake update failed while provisioning synthetic environment (exit {rc})",
                retryable=True,
                details={"exit_code": rc, "log_path": str(log_path)},
            )
        if fetch_mathlib_cache and any(p["name"] == "mathlib" for p in packages):
            rc_cache = _run_trusted(["lake", "exe", "mathlib/cache", "get"])
            if rc_cache != 0:
                raise ApiError(
                    502,
                    "environment_ensure_failed",
                    f"lake exe mathlib/cache get failed (exit {rc_cache})",
                    retryable=True,
                    details={"exit_code": rc_cache, "log_path": str(log_path)},
                )
        if (env_dir / ".lake" / "packages" / "proofwidgets").is_dir():
            with contextlib.suppress(subprocess.TimeoutExpired, OSError):
                rc_pw = _run_trusted(["lake", "--old", "build", "proofwidgets/widgetPackageLock"])
                if rc_pw != 0:
                    with log_path.open("a", encoding="utf-8") as lf:
                        lf.write(f"warning: proofwidgets/widgetPackageLock pre-close exited {rc_pw}\n")
        refresh_packages_git_index(env_dir / ".lake" / "packages")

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
        self._require_not_draining()
        self._touch_activity()
        try:
            validate_version_tag(toolchain)
        except ValidationError as exc:
            raise ApiError(400, "invalid_request", str(exc)) from exc
        cleaned_pkgs = self._validate_ensure_packages(packages)
        req_pins = {p["name"]: p["rev"] for p in cleaned_pkgs}

        with self._guard:
            existing_layers = list(self._layers.values())
        for layer in existing_layers:
            if layer.toolchain == toolchain and manifest_pins_are_subset(req_pins, layer.packages):
                return {"ok": True, "reused": True, "layer": layer.to_dict(), "elapsed_s": 0.0}

        health = self.health()
        min_scratch = max(self.config.min_scratch_free_bytes, self.config.min_ensure_scratch_free_bytes)
        advisory_reasons: list[str] = []
        if min_scratch > 0 and health.scratch_free_bytes < min_scratch:
            advisory_reasons.append(
                f"scratch free {health.scratch_free_bytes / (1024**3):.1f} GiB < ensure floor {min_scratch / (1024**3):.1f} GiB"
            )
        if self.config.mem_gb is not None:
            mem_pct = (health.memory_used_bytes / (self.config.mem_gb * (1024**3))) * 100.0
            if mem_pct >= self.config.max_ensure_mem_pct:
                advisory_reasons.append(
                    f"node working-set memory {mem_pct:.1f}% >= ensure threshold {self.config.max_ensure_mem_pct}%"
                )
        if advisory_reasons and not force:
            raise ApiError(
                409,
                "capacity_advisory",
                "node headroom is tight for provisioning a new cold environment: " + "; ".join(advisory_reasons),
                retryable=False,
                details={
                    "reasons": advisory_reasons,
                    "scratch_free_bytes": health.scratch_free_bytes,
                    "memory_used_bytes": health.memory_used_bytes,
                    "mem_gb": self.config.mem_gb,
                    "active_workspaces": health.workspaces,
                    "warm_lsp_sessions": health.warm_lsp_sessions,
                    "busy_lsp_sessions": health.busy_lsp_sessions,
                    "active_builds": health.active_builds,
                    "registered_layers": len(existing_layers),
                    "options": [
                        "Run `lean-klone server advise` to inspect live Klone partitions before booting a second node.",
                        "Clean idle workspaces (`DELETE /v1/workspaces/<id>`) to reclaim RAM/scratch.",
                        "Retry with `force: true` to provision on this node anyway.",
                    ],
                },
            )

        self._require_scratch_headroom()
        t0 = time.monotonic()
        with self._ensure_lock:
            with self._guard:
                for layer in self._layers.values():
                    if layer.toolchain == toolchain and manifest_pins_are_subset(req_pins, layer.packages):
                        return {"ok": True, "reused": True, "layer": layer.to_dict(), "elapsed_s": 0.0}

            lean_home = self._ensure_toolchain_loaded(toolchain)
            pin_digest = hashlib.sha256(
                json.dumps(sorted(req_pins.items()), separators=(",", ":")).encode("utf-8")
            ).hexdigest()[:10]
            env_name = name.strip() if name else f"env-{toolchain}-{pin_digest}"
            try:
                validate_identifier(env_name, "name")
            except ValidationError as exc:
                raise ApiError(400, "invalid_request", str(exc)) from exc

            env_dir = self.envs_dir / env_name
            if env_dir.exists():
                shutil.rmtree(env_dir)
            stage_dir = self.envs_dir / f".stage-{env_name}-{uuid.uuid4().hex[:8]}"
            stage_dir.mkdir(parents=True, exist_ok=True)
            try:
                if self._env_builder is not None:
                    self._env_builder(stage_dir, toolchain, cleaned_pkgs, lean_home, fetch_mathlib_cache)
                else:
                    self._default_build_synthetic_env(
                        stage_dir,
                        toolchain,
                        cleaned_pkgs,
                        lean_home,
                        fetch_mathlib_cache,
                    )
                os.replace(stage_dir, env_dir)
            finally:
                if stage_dir.exists():
                    shutil.rmtree(stage_dir, ignore_errors=True)

            actual_pins = read_manifest_package_pins(env_dir) or req_pins
            spec = TrustedBaseLayer(
                name=env_name,
                toolchain=toolchain,
                path=env_dir,
                packages=actual_pins,
                allow_metadata_overlay=True,
                lake_config_file=None,
            )
            self.register_layer(spec)
            return {
                "ok": True,
                "reused": False,
                "layer": spec.to_dict(),
                "elapsed_s": round(time.monotonic() - t0, 3),
            }

    def promote_workspace_layer(
        self,
        workspace_id: str,
        *,
        name: str | None = None,
        busy_wait_s: float | None = None,
    ) -> dict[str, Any]:
        """Promote a warm workspace's built `.lake/build` into a strictly immutable `UntrustedDerivedLayer`."""
        self._require_not_draining()
        self._require_scratch_headroom()
        self._touch_activity()
        rec = self._require_workspace(workspace_id)
        eff_wait = self.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        t0 = time.monotonic()

        with rec.fs_lock, self._scheduler.acquire_non_build_access(workspace_id, wait_s=eff_wait):
            manifest_sha = rec.current_manifest_digest()
            layer_name = name.strip() if name else f"promoted-{workspace_id[:28]}-{manifest_sha[:8]}"
            try:
                validate_identifier(layer_name, "name")
            except ValidationError as exc:
                raise ApiError(400, "invalid_request", str(exc)) from exc

            key = (rec.layer.toolchain, layer_name)
            dst = self.promoted_layers_dir / layer_name
            with self._guard:
                if (
                    key in self._layers
                    or key in self._lazy_layers
                    or layer_name in self._promoting_layer_names
                    or dst.exists()
                ):
                    raise ApiError(
                        409,
                        "layer_already_exists",
                        f"layer {layer_name!r} already exists; layers are immutable — choose a new snapshot name and update an alias instead",
                        details={"layer": layer_name, "toolchain": rec.layer.toolchain},
                    )
                if layer_name in self._layer_aliases:
                    raise ApiError(
                        409,
                        "alias_conflicts_with_layer",
                        f"layer name {layer_name!r} conflicts with an existing layer alias",
                        details={"layer": layer_name},
                    )
                self._promoting_layer_names.add(layer_name)

            try:
                trusted_parent = self._materializer.resolve_trusted_layer(rec.layer)
                parent_key = (trusted_parent.toolchain, trusted_parent.name) if trusted_parent is not None else None
                shared_pkgs = self._ensure_shared_packages(rec.layer)

                stage = self.promoted_layers_dir / f".stage-{layer_name}-{uuid.uuid4().hex[:8]}"
                stage.mkdir(parents=True, exist_ok=True)
                try:
                    for entry in sorted(rec.path.iterdir()):
                        if entry.name in (".git", ".lake"):
                            continue
                        target = stage / entry.name
                        if entry.is_dir():
                            _reflink_copy(entry, target)
                        elif entry.is_file():
                            shutil.copy2(entry, target)
                    dst_lake = stage / ".lake"
                    dst_lake.mkdir(exist_ok=True)
                    src_build = rec.path / ".lake" / "build"
                    if src_build.is_dir():
                        _reflink_copy(src_build, dst_lake / "build")
                    if shared_pkgs is not None:
                        os.symlink(shared_pkgs, dst_lake / "packages")
                    elif (rec.path / ".lake" / "packages").is_dir():
                        populate_shared_packages_dir(rec.path / ".lake" / "packages", dst_lake / "packages")

                    if dst.exists():
                        raise ApiError(
                            409,
                            "layer_already_exists",
                            f"layer {layer_name!r} already exists; layers are immutable — choose a new snapshot name and update an alias instead",
                            details={"layer": layer_name, "toolchain": rec.layer.toolchain},
                        )
                    try:
                        os.rename(stage, dst)
                    except OSError as exc:
                        if exc.errno in (errno.EEXIST, errno.ENOTEMPTY):
                            raise ApiError(
                                409,
                                "layer_already_exists",
                                f"layer {layer_name!r} already exists; layers are immutable — choose a new snapshot name and update an alias instead",
                                details={"layer": layer_name, "toolchain": rec.layer.toolchain},
                            ) from exc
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
                with self._guard:
                    self._layers[key] = spec
                    now_mono = time.monotonic()
                    self._promoted_last_used[key] = now_mono
                    if isinstance(rec.layer, UntrustedDerivedLayer):
                        self._promoted_last_used[(rec.layer.toolchain, rec.layer.name)] = now_mono
            finally:
                with self._guard:
                    self._promoting_layer_names.discard(layer_name)

        self._evict_promoted_layers_if_needed(exclude_key=key)
        return {
            "ok": True,
            "layer": spec.to_dict(),
            "elapsed_s": round(time.monotonic() - t0, 3),
        }

    def fork_workspace(
        self,
        source_workspace_id: str,
        target_workspace_id: str,
        *,
        busy_wait_s: float | None = None,
    ) -> dict[str, Any]:
        """Create an independent copy-on-write workspace fork sharing `.lake/packages` and cloning `.lake/build`."""
        self._require_not_draining()
        self._require_scratch_headroom()
        self._touch_activity()
        try:
            validate_identifier(target_workspace_id, "target_workspace_id")
        except ValidationError as exc:
            raise ApiError(400, "invalid_workspace_id", str(exc)) from exc

        src = self._require_workspace(source_workspace_id)
        layer_key = (src.layer.toolchain, src.layer.name)
        is_lazy = layer_key in self._lazy_layers
        is_promoted = isinstance(src.layer, UntrustedDerivedLayer)

        with self._guard:
            if target_workspace_id in self._workspaces or target_workspace_id in self._creating_workspaces:
                raise ApiError(
                    409,
                    "workspace_exists",
                    f"workspace {target_workspace_id!r} already exists",
                    details={"workspace_id": target_workspace_id},
                )
            if target_workspace_id in self._deleting_workspaces:
                raise ApiError(
                    409,
                    "workspace_busy",
                    f"workspace {target_workspace_id!r} is currently being deleted; retry shortly",
                    retryable=True,
                    details={"workspace_id": target_workspace_id},
                )
            self._creating_workspaces.add(target_workspace_id)
            if is_lazy:
                self._lazy_pins[layer_key] = self._lazy_pins.get(layer_key, 0) + 1
            if is_promoted:
                self._promoted_pins[layer_key] = self._promoted_pins.get(layer_key, 0) + 1

        t0 = time.monotonic()
        eff_wait = self.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        try:
            with src.fs_lock, self._scheduler.acquire_non_build_access(source_workspace_id, wait_s=eff_wait):
                with src.meta_lock:
                    if src.reclaimed:
                        raise ApiError(
                            404,
                            "workspace_not_found",
                            f"workspace {source_workspace_id!r} was deleted during fork",
                            retryable=True,
                        )
                    if src.dirty:
                        raise ApiError(
                            409,
                            "workspace_dirty",
                            f"workspace {source_workspace_id!r} suffered an interrupted sync; run a full sync to repair it",
                            retryable=True,
                            details={"workspace_id": source_workspace_id},
                        )
                    copied_files = dict(src.files)
                    copied_base_meta = dict(src.base_metadata_hashes)
                    copied_scanned_initial = src.scanned_initial_imports

                shared_pkgs = self._ensure_shared_packages(src.layer)
                self._require_scratch_headroom()

                dst = self.workspaces_dir / target_workspace_id
                stage = self.workspaces_dir / f".fork-{target_workspace_id}-{uuid.uuid4().hex[:8]}"
                stage.mkdir(parents=True, exist_ok=True)
                try:
                    for entry in sorted(src.path.iterdir()):
                        if entry.name in (".git", ".lake"):
                            continue
                        target_entry = stage / entry.name
                        if entry.is_symlink():
                            os.symlink(os.readlink(entry), target_entry)
                        elif entry.is_dir():
                            _reflink_copy(entry, target_entry)
                        elif entry.is_file():
                            shutil.copy2(entry, target_entry)

                    dst_lake = stage / ".lake"
                    dst_lake.mkdir(exist_ok=True)
                    src_lake = src.path / ".lake"
                    if src_lake.is_dir():
                        src_build = src_lake / "build"
                        if src_build.is_dir():
                            _reflink_copy(src_build, dst_lake / "build")
                        for sub in sorted(src_lake.iterdir()):
                            if sub.name in ("build", "packages"):
                                continue
                            dst_sub = dst_lake / sub.name
                            if sub.is_symlink():
                                os.symlink(os.readlink(sub), dst_sub)
                            elif sub.is_dir():
                                _reflink_copy(sub, dst_sub)
                            elif sub.is_file():
                                shutil.copy2(sub, dst_sub)

                    if shared_pkgs is not None:
                        os.symlink(shared_pkgs, dst_lake / "packages")
                    elif (src.path / ".lake" / "packages").is_symlink():
                        os.symlink(os.readlink(src.path / ".lake" / "packages"), dst_lake / "packages")
                    elif (src.path / ".lake" / "packages").is_dir():
                        populate_shared_packages_dir(src.path / ".lake" / "packages", dst_lake / "packages")

                    if dst.exists():
                        shutil.rmtree(dst)
                    stage.rename(dst)
                finally:
                    if stage.exists():
                        shutil.rmtree(stage, ignore_errors=True)

                fork_rec = WorkspaceCustodian(
                    workspace_id=target_workspace_id,
                    layer=src.layer,
                    path=dst,
                    files=copied_files,
                    base_metadata_hashes=copied_base_meta,
                    scanned_initial_imports=copied_scanned_initial,
                )
                with self._guard:
                    self._workspaces[target_workspace_id] = fork_rec
                    if is_promoted:
                        self._promoted_last_used[layer_key] = time.monotonic()
                src.touch()
        finally:
            with self._guard:
                self._creating_workspaces.discard(target_workspace_id)
                if is_lazy:
                    cur = self._lazy_pins.get(layer_key, 0)
                    if cur <= 1:
                        self._lazy_pins.pop(layer_key, None)
                    else:
                        self._lazy_pins[layer_key] = cur - 1
                if is_promoted:
                    cur_p = self._promoted_pins.get(layer_key, 0)
                    if cur_p <= 1:
                        self._promoted_pins.pop(layer_key, None)
                    else:
                        self._promoted_pins[layer_key] = cur_p - 1

        return {
            "ok": True,
            "source_workspace_id": source_workspace_id,
            "workspace_id": target_workspace_id,
            "workspace": fork_rec.snapshot_info(lsp_warm=False).to_dict(),
            "elapsed_s": round(time.monotonic() - t0, 3),
        }

    def _run_lsp_call(self, rec: WorkspaceCustodian, op_label: str, rel: str, fn: Callable[[], Any]) -> Any:
        oom_before = self._current_oom_kills()
        try:
            return fn()
        except LspCancelledError as exc:
            raise ApiError(
                499,
                "client_disconnected",
                f"LSP {op_label} cancelled for {rel}: {exc}",
                retryable=True,
                details={"file": rel},
            ) from exc
        except TimeoutError as exc:
            raise ApiError(504, "timeout", f"LSP {op_label} timed out for {rel}: {exc}", retryable=True) from exc
        except RuntimeError as exc:
            oom_delta = max(0, self._current_oom_kills() - oom_before)
            status_code, err_code, reason = classify_worker_failure(str(exc), oom_kill_delta=oom_delta)
            with rec.meta_lock:
                rec.lsp_crashes += 1
            with self._guard:
                self._lsp_crashes_total += 1
                if reason == "cgroup_oom_kill":
                    self._worker_oom_kills_total += 1
            raise ApiError(
                status_code,
                err_code,
                f"LSP worker failed for {rel}: {exc}",
                retryable=True,
                details={"cause": reason, "file": rel},
            ) from exc

    def check_files(
        self,
        workspace_id: str,
        files: Sequence[str],
        *,
        timeout_s: float = 120.0,
        busy_wait_s: float | None = None,
        cancel_check: Callable[[], bool] | None = None,
    ) -> list[LspCheckResult]:
        self._require_not_draining()
        self._touch_activity()
        if not files:
            raise ApiError(400, "invalid_request", "files must be a non-empty list of workspace-relative paths")
        rel_files = [validate_workspace_relpath(f) for f in files]
        rec = self._require_workspace(workspace_id)
        eff_wait = self.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        deadline = time.monotonic() + max(0.0, timeout_s)

        with self._check_gate.acquire(deadline=deadline):
            with self._scheduler.acquire_non_build_access(workspace_id, wait_s=eff_wait):
                for rel in rel_files:
                    if not (rec.path / rel).is_file():
                        raise ApiError(404, "file_not_found", f"file not found in workspace {workspace_id!r}: {rel}")
                self._auto_materialize_for_files(rec, rel_files)
                rem_acquire = max(0.1, deadline - time.monotonic())
                with self._lsp_pool.acquire(rec, timeout_s=rem_acquire) as sess:
                    results: list[LspCheckResult] = []
                    for rel in rel_files:
                        rem_call = max(0.1, deadline - time.monotonic())
                        res = self._run_lsp_call(
                            rec,
                            "check",
                            rel,
                            lambda r=rel, t=rem_call: sess.check(
                                r,
                                timeout=t,
                                retry_on_crash=True,
                                cancel_check=cancel_check,
                            ),
                        )
                        if res.recovered:
                            with rec.meta_lock:
                                rec.lsp_recoveries += 1
                            with self._guard:
                                self._lsp_recoveries_total += 1
                        results.append(res)
                rec.touch()
                return results

    def query_goal(
        self,
        workspace_id: str,
        file_path: str,
        line: int,
        col: int,
        *,
        timeout_s: float = 30.0,
        busy_wait_s: float | None = None,
        cancel_check: Callable[[], bool] | None = None,
    ) -> list[str]:
        self._require_not_draining()
        self._touch_activity()
        rel = validate_workspace_relpath(file_path)
        if line < 1 or col < 1:
            raise ApiError(400, "invalid_request", f"line and col must be >= 1, got ({line}, {col})")
        rec = self._require_workspace(workspace_id)
        eff_wait = self.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        deadline = time.monotonic() + max(0.0, timeout_s)

        with self._check_gate.acquire(deadline=deadline):
            with self._scheduler.acquire_non_build_access(workspace_id, wait_s=eff_wait):
                if not (rec.path / rel).is_file():
                    raise ApiError(404, "file_not_found", f"file not found in workspace {workspace_id!r}: {rel}")
                self._auto_materialize_for_files(rec, (rel,))
                rem_acquire = max(0.1, deadline - time.monotonic())
                with self._lsp_pool.acquire(rec, timeout_s=rem_acquire) as sess:
                    rem_call = max(0.1, deadline - time.monotonic())
                    goals = self._run_lsp_call(
                        rec,
                        "goal",
                        rel,
                        lambda: sess.goal(rel, line, col, timeout=rem_call, cancel_check=cancel_check),
                    )
                rec.touch()
                return goals

    def _resolve_layer_for_ephemeral(self, base_layer: str, toolchain: str | None = None) -> LayerSpec:
        validate_identifier(base_layer, "base_layer")
        with self._guard:
            alias_target = self._layer_aliases.get(base_layer)
        if alias_target is not None:
            target_tc, target_name = alias_target
            if toolchain is not None and toolchain != target_tc:
                raise ApiError(
                    404,
                    "unknown_layer",
                    f"layer alias {base_layer!r} targets toolchain {target_tc!r}, not {toolchain!r}",
                    details={
                        "alias": base_layer,
                        "target_toolchain": target_tc,
                        "target_layer": target_name,
                    },
                )
            return self._resolve_layer(target_tc, target_name)
        if toolchain is not None:
            return self._resolve_layer(toolchain, base_layer)
        with self._guard:
            matched_keys = sorted(
                {
                    *(k for k in self._layers if k[1] == base_layer),
                    *(k for k in self._lazy_layers if k[1] == base_layer),
                }
            )
            avail, avail_names = self._layer_inventory_locked()
        if not matched_keys:
            raise ApiError(
                404,
                "unknown_layer",
                f"no registered layer named {base_layer!r}",
                details={"available_layers": avail_names, "available": avail},
            )
        if len(matched_keys) > 1:
            tcs = ", ".join(sorted(tc for tc, _ in matched_keys))
            raise ApiError(
                400,
                "ambiguous_layer",
                f"layer {base_layer!r} is registered for multiple toolchains ({tcs}); pass toolchain explicitly",
            )
        tc, name = matched_keys[0]
        return self._resolve_layer(tc, name)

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
        configured = self.config.ephemeral_slots_per_layer
        if configured is None:
            return self.config.max_lsp_sessions
        return min(self.config.max_lsp_sessions, configured)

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
            ws_id = self._ephemeral_ws_id(layer.toolchain, layer.name, slot)
            rec = self._get_or_create_workspace(ws_id, layer.toolchain, layer.name)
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
        self._require_not_draining()
        self._touch_activity()
        layer = self._resolve_layer_for_ephemeral(base_layer, toolchain)
        eff_wait = self.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        deadline = time.monotonic() + max(0.0, timeout_s)

        with self._check_gate.acquire(deadline=deadline):
            rem_slot = max(0.0, deadline - time.monotonic())
            with self._acquire_ephemeral_slot(layer, timeout_s=rem_slot) as rec:
                with rec.fs_lock, self._scheduler.acquire_non_build_access(rec.workspace_id, wait_s=eff_wait):
                    rel = self._prepare_ephemeral_file(rec, file_name, content)
                    rem_acquire = max(0.1, deadline - time.monotonic())
                    with self._lsp_pool.acquire(rec, timeout_s=rem_acquire) as sess:
                        rem_call = max(0.1, deadline - time.monotonic())
                        res = self._run_lsp_call(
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
                            with rec.meta_lock:
                                rec.lsp_recoveries += 1
                            with self._guard:
                                self._lsp_recoveries_total += 1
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
        self._require_not_draining()
        self._touch_activity()
        if line < 1 or col < 1:
            raise ApiError(400, "invalid_request", f"line and col must be >= 1, got ({line}, {col})")
        layer = self._resolve_layer_for_ephemeral(base_layer, toolchain)
        eff_wait = self.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        deadline = time.monotonic() + max(0.0, timeout_s)

        with self._check_gate.acquire(deadline=deadline):
            rem_slot = max(0.0, deadline - time.monotonic())
            with self._acquire_ephemeral_slot(layer, timeout_s=rem_slot) as rec:
                with rec.fs_lock, self._scheduler.acquire_non_build_access(rec.workspace_id, wait_s=eff_wait):
                    rel = self._prepare_ephemeral_file(rec, file_name, content)
                    rem_acquire = max(0.1, deadline - time.monotonic())
                    with self._lsp_pool.acquire(rec, timeout_s=rem_acquire) as sess:
                        rem_call = max(0.1, deadline - time.monotonic())
                        goals = self._run_lsp_call(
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

    def _prune_old_builds_locked(self) -> None:
        while len(self._builds) > self.config.max_retained_builds:
            victim_id = next(
                (bid for bid, b in self._builds.items() if b.state in ("succeeded", "failed", "cancelled")),
                None,
            )
            if victim_id is None:
                break
            old = self._builds.pop(victim_id)
            old.log_path.unlink(missing_ok=True)

    def submit_build(
        self,
        workspace_id: str,
        *,
        targets: Sequence[str] = (),
        argv: Sequence[str] | None = None,
        old: bool = True,
        timeout_s: float | None = None,
        supersede: bool = False,
    ) -> BuildJobInfo:
        """Enqueue an asynchronous isolated build in the fair per-workspace scheduler."""
        self._require_not_draining()
        self._require_scratch_headroom()
        self._touch_activity()
        rec = self._require_workspace(workspace_id)

        eff_timeout = self.config.default_build_timeout_s if timeout_s is None else float(timeout_s)
        if eff_timeout <= 0:
            raise ApiError(400, "invalid_request", "timeout_s must be positive")

        if argv is not None:
            cmd = tuple(str(a) for a in argv)
            if not cmd or cmd[0] not in _ALLOWED_BUILD_BINARIES:
                raise ApiError(
                    400,
                    "invalid_request",
                    f"custom argv must start with one of {sorted(_ALLOWED_BUILD_BINARIES)}, got {cmd[:1]!r}",
                )
            norm_targets: tuple[str, ...] = ()
        else:
            try:
                norm_targets = tuple(validate_build_target(t) for t in targets)
            except ValidationError as exc:
                raise ApiError(400, "invalid_request", str(exc)) from exc
            base_cmd = ["lake", "--old", "build", "--no-ansi"] if old else ["lake", "build", "--no-ansi"]
            cmd = tuple([*base_cmd, *norm_targets])

        if supersede:
            self._cancel_workspace_builds(workspace_id, reason="superseded")

        build_id = f"b-{uuid.uuid4().hex[:12]}"
        log_path = self.builds_dir / f"{build_id}.log"
        log_path.touch()
        job = _BuildRecord(
            build_id=build_id,
            workspace_id=rec.workspace_id,
            targets=norm_targets,
            argv=cmd,
            log_path=log_path,
            timeout_s=eff_timeout,
            old=old,
        )
        with self._guard:
            self._builds[build_id] = job
            self._prune_old_builds_locked()
        try:
            self._scheduler.enqueue(rec.workspace_id, build_id)
        except ApiError:
            with self._guard:
                self._builds.pop(build_id, None)
            log_path.unlink(missing_ok=True)
            raise
        return job.info()

    def get_build(self, build_id: str, *, log_offset: int = 0, max_log_bytes: int = 65536) -> dict[str, Any]:
        with self._guard:
            job = self._builds.get(build_id)
        if job is None:
            raise ApiError(404, "build_not_found", f"unknown build_id {build_id!r}")
        if log_offset < 0 or max_log_bytes < 0:
            raise ApiError(400, "invalid_request", "log_offset and max_log_bytes must be >= 0")
        info = job.info().to_dict()
        log_chunk = ""
        next_offset = log_offset
        if max_log_bytes > 0 and job.log_path.is_file():
            with job.log_path.open("rb") as stream:
                stream.seek(log_offset)
                raw = stream.read(max_log_bytes)
                next_offset = stream.tell()
                log_chunk = raw.decode("utf-8", errors="replace")
        info["log"] = log_chunk
        info["log_offset"] = next_offset
        return info

    def cancel_build(self, build_id: str, *, reason: str = "cancelled") -> BuildJobInfo:
        with self._guard:
            job = self._builds.get(build_id)
        if job is None:
            raise ApiError(404, "build_not_found", f"unknown build_id {build_id!r}")
        proc_to_kill: subprocess.Popen[bytes] | None = None
        already_terminal = False
        with job.lock:
            if job.state in ("succeeded", "failed", "cancelled"):
                already_terminal = True
            else:
                job.cancel_requested = True
                job.reason = reason
                if job.state == "queued":
                    self._scheduler.remove_queued(job.workspace_id, build_id)
                    job.state = "cancelled" if reason in ("cancelled", "superseded", "superseded_by_sync") else "failed"
                    job.finished_utc = utc_now()
                    job.finished_mono = time.monotonic()
                else:
                    proc_to_kill = job.proc
        if not already_terminal and proc_to_kill is not None:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(proc_to_kill.pid, signal.SIGKILL)
        return job.info()

    def delete_workspace(self, workspace_id: str) -> dict[str, Any]:
        self._touch_activity()
        with self._guard:
            if workspace_id in self._deleting_workspaces:
                raise ApiError(
                    409,
                    "workspace_busy",
                    f"workspace {workspace_id!r} is already being deleted; retry shortly",
                    retryable=True,
                    details={"workspace_id": workspace_id},
                )
            rec = self._workspaces.pop(workspace_id, None)
            if rec is None:
                raise ApiError(404, "workspace_not_found", f"workspace {workspace_id!r} not found")
            self._deleting_workspaces.add(workspace_id)
            layer_key = (rec.layer.toolchain, rec.layer.name)
            is_promoted = isinstance(rec.layer, UntrustedDerivedLayer)
            if is_promoted:
                self._promoted_pins[layer_key] = self._promoted_pins.get(layer_key, 0) + 1
                with rec.meta_lock:
                    ws_last_mono = rec.last_used_mono
                self._promoted_last_used[layer_key] = max(
                    self._promoted_last_used.get(layer_key, 0.0),
                    ws_last_mono,
                )
        try:
            rec.reclaim(
                cancel_builds=lambda ws, r: self._cancel_workspace_builds(ws, reason=r),
                evict_lsp=lambda ws: self._lsp_pool.evict(ws, only_if_idle=False),
                acquire_non_build=lambda ws, wait_s: self._scheduler.acquire_non_build_access(ws, wait_s=wait_s),
                reason="workspace_deleted",
            )
        except BaseException:
            # Re-register on retryable teardown failure so the directory is never orphaned.
            with self._guard:
                self._workspaces[workspace_id] = rec
            raise
        finally:
            with self._guard:
                self._deleting_workspaces.discard(workspace_id)
                if is_promoted:
                    cur_p = self._promoted_pins.get(layer_key, 0)
                    if cur_p <= 1:
                        self._promoted_pins.pop(layer_key, None)
                    else:
                        self._promoted_pins[layer_key] = cur_p - 1
        self._evict_promoted_layers_if_needed()
        self._evict_lazy_layers_if_needed()
        return {"ok": True, "deleted": workspace_id}

    def drain(self) -> dict[str, Any]:
        with self._guard:
            self._draining = True
        if self._on_drain is not None:
            with contextlib.suppress(Exception):
                self._on_drain()
        return {"ok": True, "state": "draining"}

    def shutdown(self) -> None:
        with self._guard:
            if self._stopped:
                return
            self._draining = True
            self._stopped = True
            running_ids = [bid for bid, b in self._builds.items() if b.state in ("queued", "running")]
        self._stop_event.set()
        self._scheduler.close()
        for bid in running_ids:
            with contextlib.suppress(Exception):
                self.cancel_build(bid, reason="server_shutdown")
        self._lsp_pool.evict_all()
        for t in self._workers:
            t.join(timeout=5.0)
        if self._on_shutdown is not None:
            with contextlib.suppress(Exception):
                self._on_shutdown()

    def _build_worker_loop(self, slot_idx: int, cpu_slice: tuple[int, ...]) -> None:
        _ = slot_idx
        while not self._stop_event.is_set():
            item = self._scheduler.pop_next(timeout=0.5)
            if item is None:
                continue
            ws_id, build_id = item
            try:
                with self._guard:
                    job = self._builds.get(build_id)
                    rec = self._workspaces.get(ws_id)
                if job is None:
                    continue
                with job.lock:
                    if job.cancel_requested or job.state != "queued":
                        continue
                    if rec is None:
                        job.state = "failed"
                        job.reason = "workspace_not_found"
                        job.finished_utc = utc_now()
                        job.finished_mono = time.monotonic()
                        continue
                    job.state = "running"
                    job.started_utc = utc_now()
                    job.started_mono = time.monotonic()
                self._execute_build(job, rec, cpu_slice)
            finally:
                self._scheduler.mark_finished(ws_id, build_id)

    def _execute_build(self, job: _BuildRecord, rec: WorkspaceCustodian, cpu_slice: tuple[int, ...]) -> None:
        lean_home = self.get_toolchain_path(rec.layer.toolchain)
        extra_env = {
            "LEAN_HOME": str(lean_home),
            "LEAN_NUM_THREADS": str(max(1, len(cpu_slice))),
            "TZ": "UTC",
        }
        with job.log_path.open("ab") as log_stream:
            log_stream.write(f"$ {' '.join(job.argv)}\n".encode("utf-8"))
            log_stream.flush()
            if self.config.inbox is not None:
                runner = Runner(self.config.inbox, default_timeout=int(job.timeout_s))
                proc = runner.popen(
                    rec.path,
                    log_stream,
                    *job.argv,
                    isolated=self.config.isolated,
                    rw_lake=True,
                    extra_env=extra_env,
                    cpus=cpu_slice,
                )
            else:
                env = os.environ.copy()
                env.update(extra_env)
                proc = subprocess.Popen(
                    list(job.argv),
                    cwd=str(rec.path),
                    stdout=log_stream,
                    stderr=subprocess.STDOUT,
                    start_new_session=True,
                    env=env,
                )
            with job.lock:
                job.proc = proc
                was_cancelled = job.cancel_requested
            if was_cancelled:
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(proc.pid, signal.SIGKILL)

            rc: int | None = None
            timed_out = False
            oom_before = self._current_oom_kills()
            try:
                rc = proc.wait(timeout=job.timeout_s)
            except subprocess.TimeoutExpired:
                timed_out = True
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(proc.pid, signal.SIGKILL)
                rc = proc.wait()
            oom_delta = max(0, self._current_oom_kills() - oom_before)

        fail_reason: str | None = None
        if not timed_out and rc != 0:
            tail = ""
            try:
                with job.log_path.open("rb") as lf:
                    lf.seek(0, os.SEEK_END)
                    size = lf.tell()
                    lf.seek(max(0, size - 4096))
                    tail = lf.read(4096).decode("utf-8", errors="replace")
            except OSError:
                pass
            _, _, fail_reason = classify_worker_failure(tail, oom_kill_delta=oom_delta, exit_code=rc)
            if fail_reason == "cgroup_oom_kill":
                with self._guard:
                    self._worker_oom_kills_total += 1

        with job.lock:
            job.proc = None
            job.exit_code = rc
            job.finished_utc = utc_now()
            job.finished_mono = time.monotonic()
            if job.cancel_requested:
                job.state = "cancelled" if job.reason in ("cancelled", "superseded", "superseded_by_sync") else "failed"
            elif timed_out:
                job.state = "failed"
                job.reason = "timeout"
            elif rc == 0:
                job.state = "succeeded"
            else:
                job.state = "failed"
                job.reason = fail_reason or f"exit_{rc}"

        rec.touch()
        with rec.meta_lock:
            lean_files = [(p, WATCHED_FILE_CHANGED) for p in sorted(rec.files) if p.endswith(".lean")]

        if job.state == "succeeded":
            self._lsp_pool.notify_if_warm(rec.workspace_id, lean_files, close_open_files=True)

        if self._tracer.enabled:
            binfo = job.info()
            self._tracer.record(
                {
                    "kind": "build_completed",
                    "workspace_id": binfo.workspace_id,
                    "build_id": binfo.build_id,
                    "state": binfo.state,
                    "exit_code": binfo.exit_code,
                    "reason": binfo.reason,
                    "targets": list(binfo.targets),
                    "elapsed_ms": round(binfo.elapsed_s * 1000.0, 2),
                }
            )

    def _watchdog_loop(self) -> None:
        while not self._stop_event.wait(self.config.watchdog_interval_s):
            self.run_watchdog_tick()

    def run_watchdog_tick(self, *, force_blob_prune: bool = False) -> None:
        """One housekeeping pass: per-session PSS cap, node soft-cap guard, workspace TTL GC, and idle shutdown."""
        if self._lsp_session_mem_limit_bytes is not None:
            pss_map = self._lsp_pool.session_pss_map()
            for ws_id, pss in sorted(pss_map.items(), key=lambda kv: kv[1], reverse=True):
                if pss >= self._lsp_session_mem_limit_bytes:
                    if self._lsp_pool.evict(ws_id, only_if_idle=False):
                        with self._guard:
                            self._lsp_memory_recycles_total += 1
                            rec = self._workspaces.get(ws_id)
                        if rec is not None:
                            with rec.meta_lock:
                                rec.lsp_memory_recycles += 1

        if self._memory_soft_limit_bytes is not None:
            if self._current_memory_bytes() >= self._memory_soft_limit_bytes:
                pss_map = self._lsp_pool.session_pss_map()
                ordered_ws = sorted(pss_map.keys(), key=lambda k: pss_map[k], reverse=True)
                for ws_id in ordered_ws:
                    self._lsp_pool.evict(ws_id, only_if_idle=True)
                    if self._current_memory_bytes() < self._memory_soft_limit_bytes:
                        break
                if self._current_memory_bytes() >= self._memory_soft_limit_bytes:
                    with self._guard:
                        running = [b for b in self._builds.values() if b.state == "running"]
                    if running:
                        victim = max(running, key=lambda b: b.started_mono or 0.0)
                        self.cancel_build(victim.build_id, reason="memory_limit_exceeded")

        now = time.monotonic()
        if self.config.lsp_idle_ttl_s > 0:
            self._lsp_pool.evict_idle_older_than(self.config.lsp_idle_ttl_s, now=now)

        if self.config.workspace_ttl_s > 0:
            running_map, queued_map = self._scheduler.workspace_counts()
            busy_ws = set(running_map.keys()) | set(queued_map.keys())
            with self._guard:
                candidates = list(self._workspaces.items())
            expired = [
                ws_id
                for ws_id, rec in candidates
                if ws_id not in busy_ws and rec.idle_seconds(now_mono=now) >= self.config.workspace_ttl_s
            ]
            for ws_id in expired:
                with contextlib.suppress(ApiError):
                    self.delete_workspace(ws_id)

        self._evict_promoted_layers_if_needed()
        self._prune_blob_store_if_needed(now_mono=now, force=force_blob_prune)

        if self.config.idle_timeout_s > 0:
            active_builds, queued_builds, _ = self._scheduler.stats()
            _, busy_lsp = self._lsp_pool.stats()
            if active_builds == 0 and queued_builds == 0 and busy_lsp == 0:
                if (now - self._last_activity_mono) >= self.config.idle_timeout_s:
                    self.shutdown()

    def _prune_blob_store_if_needed(
        self,
        *,
        now_mono: float | None = None,
        force: bool = False,
    ) -> tuple[int, int]:
        max_age = self.config.blob_ttl_s if self.config.blob_ttl_s > 0 else None
        max_bytes = self.config.max_blob_store_bytes if self.config.max_blob_store_bytes > 0 else None
        if max_age is None and max_bytes is None:
            return 0, 0
        eff_mono = time.monotonic() if now_mono is None else float(now_mono)
        with self._guard:
            if (
                not force
                and self._last_blob_prune_mono is not None
                and (eff_mono - self._last_blob_prune_mono) < self._blob_prune_interval_s
            ):
                return 0, 0
            self._last_blob_prune_mono = eff_mono
        return self._blob_store.prune(max_age_s=max_age, max_bytes=max_bytes)
