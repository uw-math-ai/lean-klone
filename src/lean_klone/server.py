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
from .packs import extract_archive_portable
from .runtime import (
    HostResourceLimits,
    Runner,
    read_cgroup_memory_bytes,
    read_host_resource_limits,
    read_process_tree_pss_bytes,
)
from .scratch import replace_file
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
from .validation import ValidationError, validate_build_target, validate_positive_int
from .workspace_sync import MAX_SYNC_AUTO_MATERIALIZE_FILES, WorkspaceSyncService

DEFAULT_ALLOWED_UPSTREAM_HOSTS = ("github.com", "raw.githubusercontent.com")
TRACE_INLINE_MANIFEST_MAX_FILES = 500
MAX_BUILD_LOG_BYTES = 64 * 1024 * 1024
BLOB_PRUNE_INTERVAL_S = 60.0
_ALLOWED_BUILD_BINARIES = frozenset({"lake", "lean"})


def _is_lake_build_argv(argv: Sequence[str]) -> bool:
    return bool(argv) and argv[0] == "lake" and "build" in argv[1:]


def _build_num_threads(argv: Sequence[str], cpu_slice: Sequence[int]) -> int:
    """Bound per-worker Lean threads within the build CPU slice (`lake` has no `-j` flag)."""
    n = max(1, len(cpu_slice))
    if _is_lake_build_argv(argv):
        return min(2, n) if n > 1 else 1
    return n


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
    blob_ttl_s: float = 0.0
    max_blob_store_bytes: int = 0

    def __post_init__(self) -> None:
        validate_layer_config(self.layers, self.lazy_layers, self.toolchains)
        for field_name in (
            "build_slots", "max_lsp_sessions", "max_open_files", "max_queued_builds", "max_retained_builds"
        ):
            validate_positive_int(getattr(self, field_name), field_name)
        for opt_name in (
            "lsp_threads_per_session", "max_concurrent_checks", "ephemeral_slots_per_layer",
            "max_lazy_layers", "mem_gb", "walltime_s", "lsp_cpus", "build_cpus_per_slot",
        ):
            val = getattr(self, opt_name)
            if val is not None:
                validate_positive_int(val, opt_name)
        if self.blob_ttl_s < 0:
            raise ValidationError("blob_ttl_s must be non-negative")
        if self.max_blob_store_bytes < 0:
            raise ValidationError("max_blob_store_bytes must be non-negative")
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
            or self.default_busy_wait_s < 0 or self.default_build_timeout_s <= 0 or self.materialize_timeout_s <= 0
        ):
            raise ValidationError("server timeouts must be non-negative (build/materialize timeouts > 0)")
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

        self._instance_id = uuid.uuid4().hex
        self._host = config.host or socket.gethostname()
        self._started_mono = time.monotonic()
        self._started_utc = utc_now()
        self._last_activity_mono = self._started_mono
        self._draining = False
        self._stopped = False
        self._memory_reader = memory_reader
        self._limits_reader = limits_reader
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

        self._stop_event = threading.Event()
        self._workers: list[threading.Thread] = []
        for idx, cpu_slice in enumerate(self.build_cpu_slices):
            t = threading.Thread(target=self._build_worker_loop, args=(idx, cpu_slice), name=f"lk-build-{idx}", daemon=True)
            t.start()
            self._workers.append(t)
        self._watchdog_thread = threading.Thread(target=self._watchdog_loop, name="lk-watchdog", daemon=True)
        self._watchdog_thread.start()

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
        self, workspace_id: str, *, name: str | None = None, busy_wait_s: float | None = None
    ) -> dict[str, Any]:
        return self._layer_manager.promote_workspace_layer(workspace_id, name=name, busy_wait_s=busy_wait_s)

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
        self, base_layer: str, content: str, line: int, col: int, *, toolchain: str | None = None,
        file_name: str = "Scratch.lean", timeout_s: float = 30.0,
        busy_wait_s: float | None = None, cancel_check: Callable[[], bool] | None = None,
    ) -> tuple[LayerSpec, list[str]]:
        return self._ephemeral.query_goal_ephemeral(
            base_layer, content, line, col, toolchain=toolchain, file_name=file_name,
            timeout_s=timeout_s, busy_wait_s=busy_wait_s, cancel_check=cancel_check,
        )

    # -- Host telemetry, health, and workspace inventory --

    def _spawn_lsp_session(self, rec: WorkspaceCustodian) -> LeanLspSession:
        lean_home = self.get_toolchain_path(rec.layer.toolchain)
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
    def _acquire_workspace_lsp(
        self, workspace_id: str, rel_files: Sequence[str], *, timeout_s: float, busy_wait_s: float | None
    ) -> Any:
        rec = self._require_workspace(workspace_id)
        eff_wait = self.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        deadline = time.monotonic() + max(0.0, timeout_s)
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
        self, workspace_id: str, file_path: str, line: int, col: int, *, timeout_s: float = 30.0,
        busy_wait_s: float | None = None, cancel_check: Callable[[], bool] | None = None,
    ) -> list[str]:
        self._require_not_draining()
        self._touch_activity()
        rel = validate_workspace_relpath(file_path)
        if line < 1 or col < 1:
            raise ApiError(400, "invalid_request", f"line and col must be >= 1, got ({line}, {col})")
        with self._acquire_workspace_lsp(workspace_id, (rel,), timeout_s=timeout_s, busy_wait_s=busy_wait_s) as (rec, sess, deadline):
            rem_call = max(0.1, deadline - time.monotonic())
            return self._run_lsp_call(
                rec, "goal", rel, lambda: sess.goal(rel, line, col, timeout=rem_call, cancel_check=cancel_check)
            )

    # -- Build queue, cancellation, and worker loop --

    def _cancel_workspace_builds(self, workspace_id: str, *, reason: str) -> list[str]:
        active_id, queued_ids = self._scheduler.workspace_build_ids(workspace_id)
        cancelled: list[str] = []
        for bid in (*queued_ids, *([active_id] if active_id is not None else [])):
            with contextlib.suppress(ApiError):
                self.cancel_build(bid, reason=reason)
                cancelled.append(bid)
        return cancelled

    def _prune_old_builds_locked(self) -> None:
        while len(self._builds) > self.config.max_retained_builds:
            victim_id = next(
                (bid for bid, b in self._builds.items() if b.state in ("succeeded", "failed", "cancelled")),
                None,
            )
            if victim_id is None:
                break
            self._builds.pop(victim_id).log_path.unlink(missing_ok=True)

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
                    400, "invalid_request",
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
            build_id=build_id, workspace_id=rec.workspace_id, targets=norm_targets,
            argv=cmd, log_path=log_path, timeout_s=eff_timeout, old=old,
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
        log_chunk, next_offset = "", log_offset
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
                        job.state, job.reason = "failed", "workspace_not_found"
                        job.finished_utc, job.finished_mono = utc_now(), time.monotonic()
                        continue
                    job.state = "running"
                    job.started_utc, job.started_mono = utc_now(), time.monotonic()
                self._execute_build(job, rec, cpu_slice)
            finally:
                self._scheduler.mark_finished(ws_id, build_id)

    def _execute_build(self, job: _BuildRecord, rec: WorkspaceCustodian, cpu_slice: tuple[int, ...]) -> None:
        lean_home = self.get_toolchain_path(rec.layer.toolchain)
        exec_argv = list(job.argv)
        lean_threads = _build_num_threads(exec_argv, cpu_slice)
        max_log_bytes = self._max_build_log_bytes if self._max_build_log_bytes is not None else MAX_BUILD_LOG_BYTES
        extra_env = {"LEAN_HOME": str(lean_home), "LEAN_NUM_THREADS": str(lean_threads), "TZ": "UTC"}
        with job.log_path.open("ab") as log_stream:
            header = f"$ {' '.join(exec_argv)}\n".encode("utf-8")
            log_stream.write(header)
            log_stream.flush()
            if self.config.inbox is not None:
                runner = Runner(self.config.inbox, default_timeout=int(job.timeout_s))
                proc = runner.popen(
                    rec.path, subprocess.PIPE, *exec_argv,
                    isolated=self.config.isolated, rw_lake=True, extra_env=extra_env, cpus=cpu_slice,
                )
            else:
                env = {**os.environ, **extra_env}
                proc = subprocess.Popen(
                    exec_argv, cwd=str(rec.path), stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT, start_new_session=True, env=env,
                )

            def _pump_build_log() -> None:
                assert proc.stdout is not None
                written = len(header)
                truncated = False
                fd = proc.stdout.fileno()
                notice = f"\n[lean-klone: build log truncated at {max_log_bytes} bytes]\n".encode("utf-8")
                try:
                    while True:
                        chunk = os.read(fd, 65536)
                        if not chunk:
                            break
                        if truncated:
                            continue
                        remaining = max_log_bytes - written
                        if remaining > 0 and len(chunk) <= remaining:
                            log_stream.write(chunk)
                            log_stream.flush()
                            written += len(chunk)
                        else:
                            if remaining > 0:
                                log_stream.write(chunk[:remaining])
                            log_stream.write(notice)
                            log_stream.flush()
                            written += max(0, remaining) + len(notice)
                            truncated = True
                except OSError:
                    pass

            pump_thread = threading.Thread(
                target=_pump_build_log, name=f"lk-build-log-{job.build_id}", daemon=True
            )
            pump_thread.start()

            with job.lock:
                job.proc = proc
                was_cancelled = job.cancel_requested
            if was_cancelled:
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(proc.pid, signal.SIGKILL)

            timed_out = False
            oom_before = self._current_oom_kills()
            try:
                rc: int | None = proc.wait(timeout=job.timeout_s)
            except subprocess.TimeoutExpired:
                timed_out = True
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(proc.pid, signal.SIGKILL)
                rc = proc.wait()
            finally:
                pump_thread.join(timeout=5.0)
                if proc.stdout is not None:
                    with contextlib.suppress(Exception):
                        proc.stdout.close()
            oom_delta = max(0, self._current_oom_kills() - oom_before)

        fail_reason: str | None = None
        if not timed_out and rc != 0:
            tail = ""
            with contextlib.suppress(OSError):
                with job.log_path.open("rb") as lf:
                    lf.seek(0, os.SEEK_END)
                    lf.seek(max(0, lf.tell() - 4096))
                    tail = lf.read(4096).decode("utf-8", errors="replace")
            _, _, fail_reason = classify_worker_failure(tail, oom_kill_delta=oom_delta, exit_code=rc)
            if fail_reason == "cgroup_oom_kill":
                with self._guard:
                    self._worker_oom_kills_total += 1

        with job.lock:
            job.proc = None
            job.exit_code = rc
            job.finished_utc, job.finished_mono = utc_now(), time.monotonic()
            if job.cancel_requested:
                job.state = "cancelled" if job.reason in ("cancelled", "superseded", "superseded_by_sync") else "failed"
            elif timed_out:
                job.state, job.reason = "failed", "timeout"
            elif rc == 0:
                job.state = "succeeded"
            else:
                job.state, job.reason = "failed", fail_reason or f"exit_{rc}"

        rec.touch()
        with rec.meta_lock:
            lean_files = [(p, WATCHED_FILE_CHANGED) for p in sorted(rec.files) if p.endswith(".lean")]
        if job.state == "succeeded":
            self._lsp_pool.notify_if_warm(rec.workspace_id, lean_files, close_open_files=True)
        if self._tracer.enabled:
            binfo = job.info()
            self._tracer.record(
                {
                    "kind": "build_completed", "workspace_id": binfo.workspace_id, "build_id": binfo.build_id,
                    "state": binfo.state, "exit_code": binfo.exit_code, "reason": binfo.reason,
                    "targets": list(binfo.targets), "elapsed_ms": round(binfo.elapsed_s * 1000.0, 2),
                }
            )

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

        if self.config.workspace_ttl_s > 0:
            running_map, queued_map = self._scheduler.workspace_counts()
            busy_ws = set(running_map.keys()) | set(queued_map.keys())
            with self._guard:
                candidates = list(self._workspaces.items())
            for ws_id, rec in candidates:
                if ws_id not in busy_ws and rec.idle_seconds(now_mono=now) >= self.config.workspace_ttl_s:
                    with contextlib.suppress(ApiError):
                        self.delete_workspace(ws_id)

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
