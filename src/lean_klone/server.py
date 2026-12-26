"""Zero-dependency compute-node Lean 4 compile & incremental LSP server engine for Hyak Klone.

Core state machine (`CompileServerEngine`) and runtime configuration (`ServerConfig`) built over
the immutable snapshot/blob store (`store.py`), per-workspace resource custodian (`custodian.py`),
and focused collaborator modules (`layer_manager.py`, `workspace_sync.py`, `ephemeral.py`).
The HTTP/1.1 Unix-socket wire transport lives in `http_api.py` and the Slurm capacity advisor
lives in `slurm.py`. See `ARCHITECTURE.md` for invariants.
"""

from __future__ import annotations

from collections import OrderedDict
import contextlib
from dataclasses import dataclass, field
import os
from pathlib import Path
import shutil
import signal
import socket
import subprocess
import threading
import time
from typing import Any, Callable, Mapping, Sequence
import uuid

from .build_runner import (
    MAX_BUILD_LOG_BYTES,
    BuildRunner,
    _ALLOWED_BUILD_BINARIES,
    _build_num_threads,
    _is_lake_build_argv,
)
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
    _LspPool,
    allocate_server_cpu_slices,
    classify_worker_failure,
    validate_workspace_relpath,
)
from .ephemeral import EphemeralRunner
from .layer_manager import LayerManager, validate_layer_config
from .lsp import WATCHED_FILE_CHANGED, LeanLspSession, LspCancelledError, LspCheckResult
from .metrics import MetricsHeartbeatWriter, peak_process_tree_vmas, read_open_fd_count as _read_open_fd_count, validate_metrics_config
from .packs import extract_archive_portable
from .runtime import (
    HostResourceLimits,
    Runner,
    read_cgroup_memory_bytes,
    read_host_resource_limits,
    read_process_tree_pss_bytes,
)
from .scratch import acquire_server_dir_lock, release_server_dir_lock, replace_file, sweep_dead_server_dirs
from .soundness import (
    execute_axioms_inspection,
    parse_axioms_output,
    purge_reverse_import_closure_locked,
    render_axioms_driver,
)
from .store import (
    ApiError,
    BlobStore,
    LayerSpec,
    LazyLayerSpec,
    TraceRecorder,
    UpstreamMaterializer,
    run_trusted_command,
    sha256_bytes,
    utc_now,
)
from .validation import ValidationError, validate_build_target, validate_non_negative_int, validate_positive_int
from .workspace_sync import MAX_SYNC_AUTO_MATERIALIZE_FILES, WorkspaceSyncService

DEFAULT_ALLOWED_UPSTREAM_HOSTS = ("github.com", "raw.githubusercontent.com")
TRACE_INLINE_MANIFEST_MAX_FILES = 500
BLOB_PRUNE_INTERVAL_S = 60.0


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
    file_idle_ttl_s: float = 0.0
    lsp_max_memory_mb: int | None = None
    lsp_max_heartbeats: int | None = None
    lsp_dependency_build_mode: str | None = None
    max_pending_checks_per_workspace: int | None = None
    ephemeral_cache_size: int = 256
    lsp_init_timeout_s: float = 180.0
    watchdog_interval_s: float = 2.0
    auto_materialize_imports: bool = False
    materialize_timeout_s: float = 600.0
    lake_config_file: Path | None = None
    trace_jsonl: Path | None = None
    trace_blob_dir: Path | None = None
    metrics_jsonl: Path | None = None
    metrics_interval_s: float = 60.0
    metrics_max_bytes: int = 10 * 1024 * 1024
    toolchain_packs_dir: Path | None = None
    allowed_upstream_hosts: tuple[str, ...] = DEFAULT_ALLOWED_UPSTREAM_HOSTS
    ensure_timeout_s: float = 1800.0
    max_ensure_mem_pct: int = 75
    min_ensure_scratch_free_bytes: int = 0
    lazy_layers: tuple[LazyLayerSpec, ...] = ()
    max_lazy_layers: int | None = None
    sweep_dead_servers: bool = False
    blob_ttl_s: float = 0.0
    max_blob_store_bytes: int = 0
    max_promoted_layers: int | None = None
    promoted_layers_export_dir: Path | None = None

    def __post_init__(self) -> None:
        validate_layer_config(self.layers, self.lazy_layers, self.toolchains)
        for field_name in (
            "build_slots", "max_lsp_sessions", "max_open_files", "max_queued_builds", "max_retained_builds"
        ):
            validate_positive_int(getattr(self, field_name), field_name)
        for opt_name in (
            "lsp_threads_per_session", "max_concurrent_checks", "ephemeral_slots_per_layer",
            "max_lazy_layers", "max_promoted_layers", "mem_gb", "walltime_s", "lsp_cpus", "build_cpus_per_slot",
            "lsp_max_memory_mb", "lsp_max_heartbeats", "max_pending_checks_per_workspace",
        ):
            val = getattr(self, opt_name)
            if val is not None:
                validate_positive_int(val, opt_name)
        if self.blob_ttl_s < 0:
            raise ValidationError("blob_ttl_s must be non-negative")
        if self.max_blob_store_bytes < 0:
            raise ValidationError("max_blob_store_bytes must be non-negative")
        if self.lsp_dependency_build_mode is not None and (
            not isinstance(self.lsp_dependency_build_mode, str)
            or self.lsp_dependency_build_mode not in ("always", "once", "never")
        ):
            raise ValidationError(
                f"lsp_dependency_build_mode must be one of ['always', 'never', 'once'], got {self.lsp_dependency_build_mode!r}"
            )
        validate_non_negative_int(self.ephemeral_cache_size, "ephemeral_cache_size")
        if not (1 <= self.memory_soft_limit_pct <= 99):
            raise ValidationError("memory_soft_limit_pct must be between 1 and 99")
        if not (1 <= self.max_lsp_session_mem_pct <= 99):
            raise ValidationError("max_lsp_session_mem_pct must be between 1 and 99")
        if self.max_lsp_session_mem_bytes is not None and self.max_lsp_session_mem_bytes <= 0:
            raise ValidationError("max_lsp_session_mem_bytes must be positive")
        if self.min_scratch_free_bytes < 0:
            raise ValidationError("min_scratch_free_bytes must be non-negative")
        if (
            self.idle_timeout_s < 0 or self.workspace_ttl_s < 0 or self.lsp_idle_ttl_s < 0
            or self.file_idle_ttl_s < 0
            or self.default_busy_wait_s < 0 or self.default_build_timeout_s <= 0 or self.materialize_timeout_s <= 0
        ):
            raise ValidationError("server timeouts must be non-negative (build/materialize timeouts > 0)")
        validate_metrics_config(self.metrics_interval_s, self.metrics_max_bytes)
        if self.isolated and self.inbox is None and self.lsp_server_argv is None:
            raise ValidationError("isolated server mode requires --inbox")


class CompileServerEngine:
    """Core thread-safe state machine and lifecycle facade for the Klone compile server."""

    def __init__(
        self,
        config: ServerConfig,
        *,
        memory_reader: Callable[[], int] | None = None,
        limits_reader: Callable[[], HostResourceLimits] | None = None,
        session_pss_reader: Callable[[str, LeanLspSession], int] | None = None,
        env_builder: Callable[[Path, str, Sequence[Mapping[str, str]], Path, bool], None] | None = None,
        axioms_runner: Callable[[Path, str, Path, float, tuple[int, ...]], tuple[int, str, str]] | None = None,
        on_drain: Callable[[], None] | None = None,
        on_shutdown: Callable[[], None] | None = None,
    ) -> None:
        self.config = config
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
            self.workspaces_dir, self.builds_dir, self.blob_store_dir, self.envs_dir,
            self.promoted_layers_dir, self.dynamic_toolchains_dir, self.lazy_layers_dir,
        ):
            d.mkdir(parents=True, exist_ok=True)
        os.chmod(self.work_root, 0o700)

        self._server_lock_fh = acquire_server_dir_lock(self.work_root)
        try:
            self._swept_dead_server_dirs: list[Path] = (
                sweep_dead_server_dirs(self.work_root.parent, exclude=self.work_root) if config.sweep_dead_servers else []
            )
            self._instance_id = uuid.uuid4().hex
            self._host = config.host or socket.gethostname()
            self._started_mono = time.monotonic()
            self._started_utc = utc_now()
            self._last_activity_mono = self._started_mono
            self._draining = False
            self._stopped = False
            self._memory_reader = memory_reader
            self._limits_reader = limits_reader
            self._axioms_runner = axioms_runner
            self._on_drain = on_drain
            self._on_shutdown = on_shutdown
            self._memory_soft_limit_bytes: int | None = (
                int(config.mem_gb * (1024**3) * config.memory_soft_limit_pct / 100) if config.mem_gb is not None else None
            )
            critical_ratio = min(0.95, max(0.88, config.memory_soft_limit_pct / 100.0 + 0.08))
            self._memory_critical_limit_bytes: int | None = (
                int(config.mem_gb * (1024**3) * critical_ratio) if config.mem_gb is not None else None
            )
            self._max_build_log_bytes: int | None = None
            self._lsp_session_mem_limit_bytes: int | None = (
                config.max_lsp_session_mem_bytes
                if config.max_lsp_session_mem_bytes is not None
                else (int(config.mem_gb * (1024**3) * config.max_lsp_session_mem_pct / 100) if config.mem_gb is not None else None)
            )
            self._lsp_crashes_total = 0
            self._lsp_recoveries_total = 0
            self._lsp_memory_recycles_total = 0
            self._worker_oom_kills_total = 0

            self._guard = threading.RLock()
            self._ws_create_cond = threading.Condition(self._guard)
            self._ws_pending_lock = threading.Lock()
            self._ws_pending_checks: dict[str, int] = {}
            self._workspaces: dict[str, WorkspaceCustodian] = {}
            self._creating_workspaces: set[str] = set()
            self._deleting_workspaces: set[str] = set()
            self._builds: OrderedDict[str, _BuildRecord] = OrderedDict()
            self._blob_store = BlobStore(self.blob_store_dir)
            self._blob_prune_interval_s = BLOB_PRUNE_INTERVAL_S
            self._last_blob_prune_mono: float | None = None
            self._lsp_threads_per_session: int = (
                config.lsp_threads_per_session
                if config.lsp_threads_per_session is not None
                else max(1, len(self.lsp_cpu_slice) // config.max_lsp_sessions)
            )
            eff_max_checks = config.max_concurrent_checks if config.max_concurrent_checks is not None else config.max_lsp_sessions
            self._check_gate = _CheckGate(eff_max_checks)
            self._scheduler = _BuildScheduler(max_queued=config.max_queued_builds)
            self._lsp_pool = _LspPool(config.max_lsp_sessions, self._spawn_lsp_session, pss_reader=session_pss_reader)
            self._tracer = TraceRecorder(config.trace_jsonl, config.trace_blob_dir, self._started_mono)
            self._metrics = MetricsHeartbeatWriter(
                config.metrics_jsonl, interval_s=config.metrics_interval_s,
                max_bytes=config.metrics_max_bytes, started_mono=self._started_mono,
            )

            self._layer_manager = LayerManager(
                self,
                env_builder=env_builder,
                extract_archive_fn=lambda *a, **kw: extract_archive_portable(*a, **kw),
                run_trusted_fn=lambda *a, **kw: run_trusted_command(*a, **kw),
            )
            self._materializer = UpstreamMaterializer(
                self.work_root,
                inbox=config.inbox,
                default_lake_config_file=config.lake_config_file,
                toolchain_resolver=self.get_toolchain_path,
                layer_resolver=self._get_layer_optional,
            )
            self._workspace_sync = WorkspaceSyncService(self, replace_file_fn=lambda src, dst: replace_file(src, dst))
            self._ephemeral = EphemeralRunner(self)
            self._build_runner = BuildRunner(self)

            self._stop_event = threading.Event()
            self._workers: list[threading.Thread] = []
            for idx, cpu_slice in enumerate(self.build_cpu_slices):
                t = threading.Thread(target=self._build_worker_loop, args=(idx, cpu_slice), name=f"lk-build-{idx}", daemon=True)
                t.start()
                self._workers.append(t)
            if self._metrics.enabled:
                self._metrics.emit(self.health(), now=self._started_mono)
            self._watchdog_thread = threading.Thread(target=self._watchdog_loop, name="lk-watchdog", daemon=True)
            self._watchdog_thread.start()
        except BaseException:
            release_server_dir_lock(self._server_lock_fh)
            self._server_lock_fh = None
            raise

    @property
    def _last_metrics_mono(self) -> float:
        return self._metrics.last_emit_mono

    @_last_metrics_mono.setter
    def _last_metrics_mono(self, value: float) -> None:
        self._metrics.last_emit_mono = value

    def _touch_activity(self) -> None:
        self._last_activity_mono = time.monotonic()

    @property
    def instance_id(self) -> str:
        return self._instance_id

    @property
    def started_utc(self) -> str:
        return self._started_utc

    @property
    def trace_enabled(self) -> bool:
        return self._tracer.enabled

    def save_trace_blob(self, sha: str, data: bytes) -> None:
        self._tracer.save_blob(sha, data)

    def record_http_trace(
        self, *, method: str, path: str, workspace_id: str | None, action: str,
        status: int, ok: bool, error_code: str | None, duration_ms: float, meta: Mapping[str, Any],
    ) -> None:
        if not self._tracer.enabled:
            return
        active_b, queued_b, _ = self._scheduler.stats()
        warm_l, busy_l = self._lsp_pool.stats()
        self._tracer.record(
            {
                "kind": "http", "method": method, "path": path, "workspace_id": workspace_id,
                "action": action, "status": status, "ok": ok, "error_code": error_code,
                "duration_ms": duration_ms, "meta": dict(meta),
                "server": {
                    "active_builds": active_b, "queued_builds": queued_b, "warm_lsp": warm_l,
                    "busy_lsp": busy_l, "memory_bytes": self._current_memory_bytes(),
                },
            }
        )

    # -- Layer & toolchain facade (delegated to LayerManager) --

    def registered_toolchains(self) -> list[str]:
        return self._layer_manager.registered_toolchains()

    def get_toolchain_path(self, tag: str) -> Path:
        return self._layer_manager.get_toolchain_path(tag)

    def register_toolchain(self, tag: str, path: Path) -> Path:
        return self._layer_manager.register_toolchain(tag, path)

    def register_layer(self, spec: LayerSpec) -> LayerSpec:
        return self._layer_manager.register_layer(spec)

    def _get_layer_optional(self, key: tuple[str, str]) -> LayerSpec | None:
        return self._layer_manager.get_layer_optional(key)

    def layers(self) -> list[dict[str, Any]]:
        return self._layer_manager.layers()

    def _default_build_synthetic_env(
        self, env_dir: Path, toolchain: str, packages: Sequence[Mapping[str, str]],
        lean_home: Path, fetch_mathlib_cache: bool,
    ) -> None:
        self._layer_manager.default_build_synthetic_env(env_dir, toolchain, packages, lean_home, fetch_mathlib_cache)

    def ensure_environment(
        self, *, toolchain: str, packages: Sequence[Mapping[str, Any]],
        name: str | None = None, force: bool = False, fetch_mathlib_cache: bool = True,
    ) -> dict[str, Any]:
        return self._layer_manager.ensure_environment(
            toolchain=toolchain, packages=packages, name=name, force=force, fetch_mathlib_cache=fetch_mathlib_cache
        )

    def promote_workspace_layer(
        self,
        workspace_id: str,
        *,
        name: str | None = None,
        busy_wait_s: float | None = None,
        export: bool = False,
    ) -> dict[str, Any]:
        return self._layer_manager.promote_workspace_layer(
            workspace_id, name=name, busy_wait_s=busy_wait_s, export=export
        )

    def export_promoted_layer(
        self,
        layer_name: str,
        *,
        toolchain: str | None = None,
        export_dir: Path | None = None,
    ) -> dict[str, Any]:
        return self._layer_manager.export_promoted_layer(layer_name, toolchain=toolchain, export_dir=export_dir)

    def delete_layer(self, name: str, *, toolchain: str | None = None) -> dict[str, Any]:
        return self._layer_manager.delete_layer(name, toolchain=toolchain)

    # -- Workspace sync & analysis facade (delegated to WorkspaceSyncService) --

    def store_blobs(self, blobs: Mapping[str, str]) -> dict[str, Any]:
        """Stage base64-encoded content-addressed blobs for subsequent chunked workspace syncs."""
        self._require_not_draining()
        self._require_scratch_headroom()
        self._touch_activity()
        stored, total_bytes = self._blob_store.store_base64_blobs(blobs, on_blob=self._tracer.save_blob)
        return {"ok": True, "stored": stored, "bytes": total_bytes}

    def _get_or_create_workspace(self, workspace_id: str, toolchain: str, base_layer: str) -> WorkspaceCustodian:
        return self._workspace_sync.get_or_create_workspace(workspace_id, toolchain, base_layer)

    def _require_workspace(self, workspace_id: str, *, allow_dirty: bool = False) -> WorkspaceCustodian:
        return self._workspace_sync.require_workspace(workspace_id, allow_dirty=allow_dirty)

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
        return self._workspace_sync.sync_workspace(
            workspace_id, toolchain=toolchain, base_layer=base_layer, manifest=manifest,
            base_manifest_sha256=base_manifest_sha256, delta_manifest=delta_manifest,
            deleted_files=deleted_files, blobs=blobs, keep_dirs=keep_dirs,
            busy_wait_s=busy_wait_s, cancel_active_builds=cancel_active_builds,
            allow_metadata_overlay=allow_metadata_overlay,
        )

    def materialize_workspace_imports(
        self, workspace_id: str, *, modules: Sequence[str] | None = None, busy_wait_s: float | None = None
    ) -> dict[str, Any]:
        return self._workspace_sync.materialize_workspace_imports(workspace_id, modules=modules, busy_wait_s=busy_wait_s)

    def analyze_workspace(
        self, workspace_id: str, *, files: Sequence[str] | None = None,
        busy_wait_s: float | None = None, max_nodes: int = 50000,
    ) -> WorkspaceAnalysis:
        return self._workspace_sync.analyze_workspace(workspace_id, files=files, busy_wait_s=busy_wait_s, max_nodes=max_nodes)

    # -- Ephemeral runner facade (delegated to EphemeralRunner) --

    def invalidate_ephemeral_cache_for_layer(self, key: tuple[str, str]) -> None:
        self._ephemeral.invalidate_cache_for_layer(key)

    def check_ephemeral(
        self, base_layer: str, content: str, *, toolchain: str | None = None,
        file_name: str = "Scratch.lean", timeout_s: float = 120.0,
        busy_wait_s: float | None = None, cancel_check: Callable[[], bool] | None = None,
    ) -> tuple[LayerSpec, LspCheckResult]:
        return self._ephemeral.check_ephemeral(
            base_layer, content, toolchain=toolchain, file_name=file_name,
            timeout_s=timeout_s, busy_wait_s=busy_wait_s, cancel_check=cancel_check,
        )

    def query_goal_ephemeral(
        self, base_layer: str, content: str, line: int, col: int | None = None, *, toolchain: str | None = None,
        file_name: str = "Scratch.lean", timeout_s: float = 30.0,
        busy_wait_s: float | None = None, cancel_check: Callable[[], bool] | None = None,
    ) -> tuple[LayerSpec, list[str] | dict[str, list[str]]]:
        return self._ephemeral.query_goal_ephemeral(
            base_layer, content, line, col, toolchain=toolchain, file_name=file_name,
            timeout_s=timeout_s, busy_wait_s=busy_wait_s, cancel_check=cancel_check,
        )

    # -- Host telemetry, health, and workspace inventory --

    def _spawn_lsp_session(self, rec: WorkspaceCustodian) -> LeanLspSession:
        lean_home = self.get_toolchain_path(rec.layer.toolchain)
        dep_build_mode = (
            "never"
            if rec.workspace_id.startswith("ephemeral-")
            else self.config.lsp_dependency_build_mode
        )
        return LeanLspSession(
            rec.path,
            inbox=None if self.config.lsp_server_argv else self.config.inbox,
            isolated=False if self.config.lsp_server_argv else self.config.isolated,
            rw_lake=True,
            server_argv=self.config.lsp_server_argv,
            init_timeout=self.config.lsp_init_timeout_s,
            extra_env={"LEAN_HOME": str(lean_home), "TZ": "UTC"},
            lean_num_threads=self._lsp_threads_per_session,
            cpus=self.lsp_cpu_slice,
            max_open_files=self.config.max_open_files,
            max_memory_mb=self.config.lsp_max_memory_mb,
            max_heartbeats=self.config.lsp_max_heartbeats,
            dependency_build_mode=dep_build_mode,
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
        return self._limits_reader() if self._limits_reader is not None else read_host_resource_limits()

    def _peak_child_vmas(self) -> int | None:
        pids = self._lsp_pool.active_pids()
        with self._guard:
            running_builds = [b for b in self._builds.values() if b.state == "running"]
        pids.extend(b.proc.pid for b in running_builds if b.proc is not None and b.proc.poll() is None)
        return peak_process_tree_vmas(pids)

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

    def _require_not_draining(self) -> None:
        if self._draining:
            raise ApiError(503, "backend_draining", "server is draining and not accepting new work", retryable=True)

    def health(self) -> ServerHealth:
        with self._guard:
            state = "draining" if self._draining else "ready"
            ws_count = len(self._workspaces)
            mounted_layers = self._layer_manager.mounted_layer_names_locked()
            crashes, recoveries = self._lsp_crashes_total, self._lsp_recoveries_total
            mem_recycles, oom_kills = self._lsp_memory_recycles_total, self._worker_oom_kills_total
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
        load_1m: float | None = None
        if hasattr(os, "getloadavg"):
            with contextlib.suppress(OSError):
                load_1m = round(os.getloadavg()[0], 2)
        return ServerHealth(
            state=state, job_id=self.config.job_id, host=self._host, socket_path=self.config.socket_path,
            uptime_s=uptime, walltime_remaining_s=remaining, workspaces=ws_count,
            warm_lsp_sessions=warm_lsp, busy_lsp_sessions=busy_lsp, max_lsp_sessions=self.config.max_lsp_sessions,
            active_builds=active_builds, queued_builds=queued_builds, max_queued_builds=self.config.max_queued_builds,
            build_slots=self.config.build_slots, peak_concurrent_builds=peak_builds,
            lsp_cpus=self.lsp_cpu_slice, build_cpu_slices=self.build_cpu_slices,
            scratch_free_bytes=free_bytes, memory_used_bytes=mem_used,
            memory_soft_limit_bytes=self._memory_soft_limit_bytes,
            lsp_session_mem_limit_bytes=self._lsp_session_mem_limit_bytes,
            lsp_crashes=crashes, lsp_recoveries=recoveries, lsp_evictions=self._lsp_pool.evictions,
            lsp_memory_recycles=mem_recycles, worker_oom_kills=oom_kills,
            host_limits=self._read_host_limits().to_dict(), mounted_layers=mounted_layers,
            in_flight_checks=in_flight_checks, queued_checks=queued_checks,
            max_concurrent_checks=max_concurrent_checks, lsp_threads_per_session=self._lsp_threads_per_session,
            pss_gb=round(mem_used / (1024**3), 3), load_1m=load_1m,
            open_fds=_read_open_fd_count(), peak_child_vmas=self._peak_child_vmas(),
        )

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

    # -- LSP check & goal dispatch --

    def _record_lsp_recovery(self, rec: WorkspaceCustodian) -> None:
        with rec.meta_lock:
            rec.lsp_recoveries += 1
        with self._guard:
            self._lsp_recoveries_total += 1

    def _run_lsp_call(self, rec: WorkspaceCustodian, op_label: str, rel: str, fn: Callable[[], Any]) -> Any:
        oom_before = self._current_oom_kills()
        try:
            return fn()
        except LspCancelledError as exc:
            raise ApiError(
                499, "client_disconnected", f"LSP {op_label} cancelled for {rel}: {exc}",
                retryable=True, details={"file": rel},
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
                status_code, err_code, f"LSP worker failed for {rel}: {exc}",
                retryable=True, details={"cause": reason, "file": rel},
            ) from exc

    @contextlib.contextmanager
    def _acquire_workspace_check_mailbox(self, workspace_id: str) -> Any:
        cap = self.config.max_pending_checks_per_workspace
        if cap is None:
            yield
            return
        with self._ws_pending_lock:
            cur = self._ws_pending_checks.get(workspace_id, 0)
            if cur >= cap:
                raise ApiError(
                    503,
                    "server_overloaded",
                    f"workspace {workspace_id!r} already has {cur} pending check/goal requests (limit {cap}); retry shortly",
                    retryable=True,
                    details={
                        "workspace_id": workspace_id,
                        "pending_checks": cur,
                        "max_pending_checks_per_workspace": cap,
                    },
                )
            self._ws_pending_checks[workspace_id] = cur + 1
        try:
            yield
        finally:
            with self._ws_pending_lock:
                rem = self._ws_pending_checks.get(workspace_id, 0) - 1
                if rem <= 0:
                    self._ws_pending_checks.pop(workspace_id, None)
                else:
                    self._ws_pending_checks[workspace_id] = rem

    @contextlib.contextmanager
    def _acquire_workspace_lsp(
        self, workspace_id: str, rel_files: Sequence[str], *, timeout_s: float, busy_wait_s: float | None
    ) -> Any:
        rec = self._require_workspace(workspace_id)
        eff_wait = self.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        deadline = time.monotonic() + max(0.0, timeout_s)
        with self._acquire_workspace_check_mailbox(workspace_id):
            with self._check_gate.acquire(deadline=deadline):
                with rec.fs_lock, self._scheduler.acquire_non_build_access(workspace_id, wait_s=eff_wait):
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
                    for rel in rel_files:
                        if not (rec.path / rel).is_file():
                            raise ApiError(404, "file_not_found", f"file not found in workspace {workspace_id!r}: {rel}")
                    self._workspace_sync.auto_materialize_for_files(rec, rel_files)
                    with self._lsp_pool.acquire(rec, timeout_s=max(0.1, deadline - time.monotonic())) as sess:
                        yield rec, sess, deadline
                    rec.touch()

    def check_files(
        self, workspace_id: str, files: Sequence[str], *, timeout_s: float = 120.0,
        busy_wait_s: float | None = None, cancel_check: Callable[[], bool] | None = None,
    ) -> list[LspCheckResult]:
        self._require_not_draining()
        self._touch_activity()
        if not files:
            raise ApiError(400, "invalid_request", "files must be a non-empty list of workspace-relative paths")
        rel_files = [validate_workspace_relpath(f) for f in files]
        results: list[LspCheckResult] = []
        with self._acquire_workspace_lsp(workspace_id, rel_files, timeout_s=timeout_s, busy_wait_s=busy_wait_s) as (rec, sess, deadline):
            for rel in rel_files:
                rem_call = max(0.1, deadline - time.monotonic())
                res = self._run_lsp_call(
                    rec, "check", rel,
                    lambda r=rel, t=rem_call: sess.check(r, timeout=t, retry_on_crash=True, cancel_check=cancel_check),
                )
                if res.recovered:
                    self._record_lsp_recovery(rec)
                results.append(res)
        return results

    def query_goal(
        self, workspace_id: str, file_path: str, line: int, col: int | None = None, *, timeout_s: float = 30.0,
        busy_wait_s: float | None = None, cancel_check: Callable[[], bool] | None = None,
    ) -> list[str] | dict[str, list[str]]:
        self._require_not_draining()
        self._touch_activity()
        rel = validate_workspace_relpath(file_path)
        if col is None:
            if isinstance(line, bool) or not isinstance(line, int) or line < 1:
                raise ApiError(400, "invalid_request", f"line must be >= 1, got {line}")
        elif isinstance(line, bool) or isinstance(col, bool) or not isinstance(line, int) or not isinstance(col, int) or line < 1 or col < 1:
            raise ApiError(400, "invalid_request", f"line and col must be >= 1, got ({line}, {col})")
        with self._acquire_workspace_lsp(workspace_id, (rel,), timeout_s=timeout_s, busy_wait_s=busy_wait_s) as (rec, sess, deadline):
            rem_call = max(0.1, deadline - time.monotonic())
            if col is None:
                return self._run_lsp_call(
                    rec, "goal", rel, lambda: sess.goal_for_line(rel, line, timeout=rem_call, cancel_check=cancel_check)
                )
            return self._run_lsp_call(
                rec, "goal", rel, lambda: sess.goal(rel, line, col, timeout=rem_call, cancel_check=cancel_check)
            )

    # -- Build queue, cancellation, and worker loop --

    def _cancel_workspace_builds(self, workspace_id: str, *, reason: str) -> list[str]:
        return self._build_runner.cancel_workspace_builds(workspace_id, reason=reason)

    def _prune_old_builds_locked(self) -> None:
        self._build_runner.prune_old_builds_locked()

    def inspect_axioms(
        self,
        workspace_id: str,
        module: str,
        declarations: Sequence[str],
        *,
        timeout_s: float = 60.0,
        busy_wait_s: float | None = None,
    ) -> dict[str, Any]:
        """Inspect raw kernel axioms for declarations in a prebuilt module without policy decisions."""
        self._require_not_draining()
        self._touch_activity()
        if timeout_s <= 0:
            raise ApiError(400, "invalid_request", "timeout_s must be positive")
        driver_source = render_axioms_driver(module, declarations)
        norm_decls = list(dict.fromkeys(declarations))
        rec = self._require_workspace(workspace_id)
        eff_wait = self.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        t0 = time.monotonic()

        def _inc_oom() -> None:
            with self._guard:
                self._worker_oom_kills_total += 1

        with rec.fs_lock, self._scheduler.acquire_non_build_access(workspace_id, wait_s=eff_wait):
            lean_home = self.get_toolchain_path(rec.layer.toolchain)
            cpu_slice = self.lsp_cpu_slice[:1] if self.lsp_cpu_slice else (0,)
            decl_results = execute_axioms_inspection(
                rec.path, module, driver_source, norm_decls,
                lean_home=lean_home, timeout_s=float(timeout_s), cpu_slice=cpu_slice,
                inbox=self.config.inbox, isolated=self.config.isolated,
                axioms_runner=self._axioms_runner, oom_reader=self._current_oom_kills, on_oom_kill=_inc_oom,
            )
            rec.touch()
            return {
                "ok": True,
                "workspace_id": workspace_id,
                "module": module,
                "declarations": decl_results,
                "elapsed_s": round(time.monotonic() - t0, 4),
            }

    def submit_build(
        self,
        workspace_id: str,
        *,
        targets: Sequence[str] = (),
        argv: Sequence[str] | None = None,
        old: bool = True,
        timeout_s: float | None = None,
        supersede: bool = False,
        invalidate_dependents_of: Sequence[str] | None = None,
    ) -> BuildJobInfo:
        """Enqueue an asynchronous isolated build in the fair per-workspace scheduler."""
        return self._build_runner.submit_build(
            workspace_id,
            targets=targets,
            argv=argv,
            old=old,
            timeout_s=timeout_s,
            supersede=supersede,
            invalidate_dependents_of=invalidate_dependents_of,
        )

    def get_build(self, build_id: str, *, log_offset: int = 0, max_log_bytes: int = 65536) -> dict[str, Any]:
        return self._build_runner.get_build(build_id, log_offset=log_offset, max_log_bytes=max_log_bytes)

    def cancel_build(self, build_id: str, *, reason: str = "cancelled") -> BuildJobInfo:
        return self._build_runner.cancel_build(build_id, reason=reason)

    def _build_worker_loop(self, slot_idx: int, cpu_slice: tuple[int, ...]) -> None:
        self._build_runner.worker_loop(slot_idx, cpu_slice)

    def _execute_build(self, job: _BuildRecord, rec: WorkspaceCustodian, cpu_slice: tuple[int, ...]) -> None:
        self._build_runner.execute_build(job, rec, cpu_slice)

    # -- Workspace deletion, lifecycle, and watchdog --

    def delete_workspace(self, workspace_id: str) -> dict[str, Any]:
        self._touch_activity()
        with self._guard:
            if workspace_id in self._deleting_workspaces:
                raise ApiError(
                    409, "workspace_busy", f"workspace {workspace_id!r} is already being deleted; retry shortly",
                    retryable=True, details={"workspace_id": workspace_id},
                )
            if workspace_id in self._creating_workspaces:
                raise ApiError(
                    409, "workspace_busy", f"workspace {workspace_id!r} is currently being created; retry shortly",
                    retryable=True, details={"workspace_id": workspace_id},
                )
            rec = self._workspaces.pop(workspace_id, None)
            if rec is None:
                raise ApiError(404, "workspace_not_found", f"workspace {workspace_id!r} not found")
            self._deleting_workspaces.add(workspace_id)
            promoted_pin_key = self._layer_manager.pin_promoted_for_delete_locked(rec)
        try:
            rec.reclaim(
                cancel_builds=lambda ws, r: self._cancel_workspace_builds(ws, reason=r),
                evict_lsp=lambda ws: self._lsp_pool.evict(ws, only_if_idle=False),
                acquire_non_build=lambda ws, wait_s: self._scheduler.acquire_non_build_access(ws, wait_s=wait_s),
                reason="workspace_deleted",
            )
        except BaseException:
            with self._guard:
                self._workspaces[workspace_id] = rec
            raise
        finally:
            with self._guard:
                self._deleting_workspaces.discard(workspace_id)
                if promoted_pin_key is not None:
                    self._layer_manager.unpin_promoted_locked(promoted_pin_key)
        self._layer_manager.evict_promoted_layers_if_needed()
        self._layer_manager._evict_lazy_layers_if_needed()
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
        if self._metrics.enabled:
            with contextlib.suppress(Exception):
                self._metrics.emit(self.health())
        release_server_dir_lock(self._server_lock_fh)
        self._server_lock_fh = None
        if self._on_shutdown is not None:
            with contextlib.suppress(Exception):
                self._on_shutdown()

    def _watchdog_loop(self) -> None:
        while not self._stop_event.wait(self.config.watchdog_interval_s):
            self.run_watchdog_tick()

    def run_watchdog_tick(self, *, force_blob_prune: bool = False) -> None:
        """One housekeeping pass: per-session PSS cap, node soft/critical-cap guard, TTL GC, and idle shutdown."""
        if self._lsp_session_mem_limit_bytes is not None:
            pss_map = self._lsp_pool.session_pss_map()
            for ws_id, pss in sorted(pss_map.items(), key=lambda kv: kv[1], reverse=True):
                if pss >= self._lsp_session_mem_limit_bytes and self._lsp_pool.evict(ws_id, only_if_idle=False):
                    with self._guard:
                        self._lsp_memory_recycles_total += 1
                        rec = self._workspaces.get(ws_id)
                    if rec is not None:
                        with rec.meta_lock:
                            rec.lsp_memory_recycles += 1

        if self._memory_soft_limit_bytes is not None and self._current_memory_bytes() >= self._memory_soft_limit_bytes:
            pss_map = self._lsp_pool.session_pss_map()
            for ws_id in sorted(pss_map.keys(), key=lambda k: pss_map[k], reverse=True):
                self._lsp_pool.evict(ws_id, only_if_idle=True)
                if self._current_memory_bytes() < self._memory_soft_limit_bytes:
                    break
            if self._current_memory_bytes() >= self._memory_soft_limit_bytes:
                with self._guard:
                    running = [b for b in self._builds.values() if b.state == "running"]
                if running:
                    victim = max(running, key=lambda b: b.started_mono or 0.0)
                    self.cancel_build(victim.build_id, reason="memory_limit_exceeded")
                if (
                    self._memory_critical_limit_bytes is not None
                    and self._current_memory_bytes() >= self._memory_critical_limit_bytes
                ):
                    pss_map = self._lsp_pool.session_pss_map()
                    for ws_id in sorted(pss_map.keys(), key=lambda k: pss_map[k], reverse=True):
                        if self._lsp_pool.evict(ws_id, only_if_idle=False, force_kill=True):
                            with self._guard:
                                self._lsp_memory_recycles_total += 1
                                rec = self._workspaces.get(ws_id)
                            if rec is not None:
                                with rec.meta_lock:
                                    rec.lsp_memory_recycles += 1
                            break

        now = time.monotonic()
        if self.config.lsp_idle_ttl_s > 0:
            self._lsp_pool.evict_idle_older_than(self.config.lsp_idle_ttl_s, now=now)
        if self.config.file_idle_ttl_s > 0:
            self._lsp_pool.close_idle_files_older_than(self.config.file_idle_ttl_s, now=now)

        if self.config.workspace_ttl_s > 0:
            running_map, queued_map = self._scheduler.workspace_counts()
            busy_ws = set(running_map.keys()) | set(queued_map.keys())
            with self._guard:
                candidates = list(self._workspaces.items())
            for ws_id, rec in candidates:
                if ws_id not in busy_ws and rec.idle_seconds(now_mono=now) >= self.config.workspace_ttl_s:
                    with contextlib.suppress(ApiError):
                        self.delete_workspace(ws_id)

        self._metrics.emit_if_due(now, self.health)
        self._prune_blob_store_if_needed(now_mono=now, force=force_blob_prune)
        self._layer_manager.evict_promoted_layers_if_needed()
        self._materializer.gc_stage_dirs(self._layer_manager.active_layer_keys())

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
