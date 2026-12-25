"""Workspace custodian, fair per-workspace build scheduler, refcounted LSP pool, and pure workspace helpers.

See `ARCHITECTURE.md` §2, §4, `Note [Write-Before-LSP & Ghost-.olean Soundness]`,
`Note [Process-Group & Memory Blast-Radius Containment]`, and `Note [Analysis Phase Before Execution]`.
"""

from __future__ import annotations

from collections import OrderedDict, deque
import contextlib
from dataclasses import dataclass, field
import hashlib
import heapq
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import threading
import time
from typing import Any, Callable, Mapping, Sequence

from .lsp import LeanLspSession
from .packs import lean_file_to_module, project_source_roots
from .store import ApiError, LayerSpec, utc_now
from .validation import validate_positive_int

_FORBIDDEN_TOP_DIRS = frozenset({".git", ".lake"})
_IMPORT_HEADER_RE = re.compile(
    r"^(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)\s*$"
)

_MODULE_LIB_SUFFIXES = (
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ilean",
    ".trace",
    ".hash",
)
_MODULE_IR_SUFFIXES = (
    ".c",
    ".ir",
    ".o",
    ".c.o.export",
    ".c.o.noexport",
    ".setup.json",
    ".irsetup.json",
    ".hash",
)


@dataclass(frozen=True)
class WorkspaceAnalysis:
    """Transitive import-readiness report for workspace files (pure metadata/filesystem scan)."""

    workspace_id: str
    files: tuple[str, ...]
    ready_count: int
    missing_local: tuple[str, ...]
    missing_upstream: tuple[str, ...]
    unknown_imports: tuple[str, ...]
    recommended_build_targets: tuple[str, ...]
    cold_local_closure: bool
    elapsed_s: float
    interface_warnings: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": True,
            "workspace_id": self.workspace_id,
            "files": list(self.files),
            "ready_count": self.ready_count,
            "missing_local_count": len(self.missing_local),
            "missing_local": list(self.missing_local),
            "missing_upstream_count": len(self.missing_upstream),
            "missing_upstream": list(self.missing_upstream),
            "unknown_imports": list(self.unknown_imports),
            "recommended_build_targets": list(self.recommended_build_targets),
            "cold_local_closure": self.cold_local_closure,
            "interface_warnings": list(self.interface_warnings),
            "elapsed_s": round(self.elapsed_s, 4),
        }


@dataclass(frozen=True)
class WorkspaceInfo:
    """Public metadata for one active workspace on `/scr`."""

    workspace_id: str
    toolchain: str
    base_layer: str
    path: Path
    manifest_sha256: str
    file_count: int
    created_utc: str
    last_used_utc: str
    lsp_warm: bool
    active_build_id: str | None = None
    queued_builds: int = 0
    lsp_pss_bytes: int = 0
    lsp_crashes: int = 0
    lsp_recoveries: int = 0
    lsp_memory_recycles: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "workspace_id": self.workspace_id,
            "toolchain": self.toolchain,
            "base_layer": self.base_layer,
            "path": str(self.path),
            "manifest_sha256": self.manifest_sha256,
            "file_count": self.file_count,
            "created_utc": self.created_utc,
            "last_used_utc": self.last_used_utc,
            "lsp_warm": self.lsp_warm,
            "active_build_id": self.active_build_id,
            "queued_builds": self.queued_builds,
            "lsp_pss_bytes": self.lsp_pss_bytes,
            "lsp_crashes": self.lsp_crashes,
            "lsp_recoveries": self.lsp_recoveries,
            "lsp_memory_recycles": self.lsp_memory_recycles,
        }


@dataclass(frozen=True)
class SyncResult:
    """Result of a manifest-addressed workspace sync request."""

    workspace_id: str
    applied: bool
    need_blobs: tuple[str, ...]
    written: tuple[str, ...]
    deleted: tuple[str, ...]
    purged_artifacts: tuple[str, ...]
    manifest_sha256: str
    materialized_imports: tuple[str, ...] = ()
    delta_applied: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": True,
            "workspace_id": self.workspace_id,
            "applied": self.applied,
            "need_blobs": list(self.need_blobs),
            "written": list(self.written),
            "deleted": list(self.deleted),
            "purged_artifacts": list(self.purged_artifacts),
            "manifest_sha256": self.manifest_sha256,
            "materialized_imports": list(self.materialized_imports),
            "delta_applied": self.delta_applied,
        }


@dataclass(frozen=True)
class BuildJobInfo:
    """Public snapshot of one asynchronous workspace build job."""

    build_id: str
    workspace_id: str
    state: str
    targets: tuple[str, ...]
    argv: tuple[str, ...]
    exit_code: int | None
    reason: str | None
    started_utc: str | None
    finished_utc: str | None
    elapsed_s: float
    log_size: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": True,
            "build_id": self.build_id,
            "workspace_id": self.workspace_id,
            "state": self.state,
            "targets": list(self.targets),
            "argv": list(self.argv),
            "exit_code": self.exit_code,
            "reason": self.reason,
            "started_utc": self.started_utc,
            "finished_utc": self.finished_utc,
            "elapsed_s": round(self.elapsed_s, 3),
            "log_size": self.log_size,
        }


@dataclass(frozen=True)
class ServerHealth:
    """Non-blocking runtime health & capacity snapshot."""

    state: str
    job_id: str
    host: str
    socket_path: Path
    uptime_s: float
    walltime_remaining_s: float | None
    workspaces: int
    warm_lsp_sessions: int
    busy_lsp_sessions: int
    max_lsp_sessions: int
    active_builds: int
    queued_builds: int
    max_queued_builds: int
    build_slots: int
    peak_concurrent_builds: int
    lsp_cpus: tuple[int, ...]
    build_cpu_slices: tuple[tuple[int, ...], ...]
    scratch_free_bytes: int
    memory_used_bytes: int
    memory_soft_limit_bytes: int | None
    lsp_session_mem_limit_bytes: int | None = None
    lsp_crashes: int = 0
    lsp_recoveries: int = 0
    lsp_evictions: int = 0
    lsp_memory_recycles: int = 0
    worker_oom_kills: int = 0
    host_limits: Mapping[str, Any] = field(default_factory=dict)
    mounted_layers: tuple[str, ...] = ()
    in_flight_checks: int = 0
    queued_checks: int = 0
    max_concurrent_checks: int = 0
    lsp_threads_per_session: int = 1
    pss_gb: float = 0.0
    load_1m: float | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": True,
            "state": self.state,
            "job_id": self.job_id,
            "host": self.host,
            "socket_path": str(self.socket_path),
            "uptime_s": round(self.uptime_s, 3),
            "walltime_remaining_s": None if self.walltime_remaining_s is None else round(self.walltime_remaining_s, 1),
            "workspaces": self.workspaces,
            "warm_lsp_sessions": self.warm_lsp_sessions,
            "busy_lsp_sessions": self.busy_lsp_sessions,
            "max_lsp_sessions": self.max_lsp_sessions,
            "active_builds": self.active_builds,
            "queued_builds": self.queued_builds,
            "max_queued_builds": self.max_queued_builds,
            "build_slots": self.build_slots,
            "peak_concurrent_builds": self.peak_concurrent_builds,
            "lsp_cpus": list(self.lsp_cpus),
            "build_cpu_slices": [list(s) for s in self.build_cpu_slices],
            "scratch_free_bytes": self.scratch_free_bytes,
            "memory_used_bytes": self.memory_used_bytes,
            "memory_soft_limit_bytes": self.memory_soft_limit_bytes,
            "lsp_session_mem_limit_bytes": self.lsp_session_mem_limit_bytes,
            "lsp_crashes": self.lsp_crashes,
            "lsp_recoveries": self.lsp_recoveries,
            "lsp_evictions": self.lsp_evictions,
            "lsp_memory_recycles": self.lsp_memory_recycles,
            "worker_oom_kills": self.worker_oom_kills,
            "host_limits": dict(self.host_limits),
            "mounted_layers": list(self.mounted_layers),
            "in_flight_checks": self.in_flight_checks,
            "queued_checks": self.queued_checks,
            "max_concurrent_checks": self.max_concurrent_checks,
            "lsp_threads_per_session": self.lsp_threads_per_session,
            "pss_gb": round(self.pss_gb, 3),
            "load_1m": None if self.load_1m is None else round(self.load_1m, 2),
        }


def allocate_server_cpu_slices(
    available_cpus: Sequence[int] | None,
    *,
    build_slots: int,
    lsp_cpus: int | None = None,
    build_cpus_per_slot: int | None = None,
) -> tuple[tuple[int, ...], tuple[tuple[int, ...], ...]]:
    """Partition node CPUs into disjoint `(lsp_cpus, build_slot_slices)`."""
    validate_positive_int(build_slots, "build_slots")
    if available_cpus:
        avail = sorted(int(c) for c in available_cpus)
    elif hasattr(os, "sched_getaffinity"):
        avail = sorted(os.sched_getaffinity(0))
    else:
        avail = list(range(max(1, os.cpu_count() or 1)))
    total = len(avail)
    if total == 0:
        avail = [0]
        total = 1

    if total <= build_slots:
        slices = tuple((avail[i % total],) for i in range(build_slots))
        return tuple(avail), slices

    if lsp_cpus is not None:
        lsp_count = min(lsp_cpus, max(1, total - build_slots))
    elif total >= 8:
        lsp_count = min(total // 2, max(1, total - build_slots))
    else:
        lsp_count = max(1, min(total // 4 or 1, total - build_slots))

    remaining = total - lsp_count
    if build_cpus_per_slot is not None:
        per_slot = min(build_cpus_per_slot, max(1, remaining // build_slots))
    else:
        per_slot = max(1, remaining // build_slots)

    build_slices: list[tuple[int, ...]] = []
    cursor = 0
    for _ in range(build_slots):
        build_slices.append(tuple(avail[cursor : cursor + per_slot]))
        cursor += per_slot
    lsp_slice = tuple(avail[cursor:]) if cursor < total else tuple(avail[-lsp_count:])
    return lsp_slice, tuple(build_slices)


def validate_workspace_relpath(rel_path: str) -> str:
    """Validate and normalize a workspace-relative POSIX path, rejecting escapes and `.lake`/`.git`."""
    if not isinstance(rel_path, str) or not rel_path or "\x00" in rel_path or "\\" in rel_path:
        raise ApiError(400, "invalid_path", f"invalid relative path: {rel_path!r}")
    if rel_path.startswith("/") or rel_path.endswith("/"):
        raise ApiError(400, "invalid_path", f"path must be relative and non-trailing-slash: {rel_path!r}")
    parts = rel_path.split("/")
    if any(p in ("", ".", "..") for p in parts):
        raise ApiError(400, "invalid_path", f"path traversal or empty component rejected: {rel_path!r}")
    if parts[0] in _FORBIDDEN_TOP_DIRS:
        raise ApiError(400, "invalid_path", f"writes under {parts[0]}/ are forbidden: {rel_path!r}")
    return "/".join(parts)


def assert_within_workspace(workspace_dir: Path, target: Path) -> None:
    """Reject any symlink component inside `workspace_dir` that escapes the workspace root."""
    root = workspace_dir.resolve()
    cur = root
    rel_parts = target.relative_to(root).parts
    for part in rel_parts:
        cur = cur / part
        if cur.is_symlink():
            resolved = cur.resolve()
            if not resolved.is_relative_to(root):
                raise ApiError(400, "invalid_path", f"symlink escapes workspace root: {target}")


def classify_worker_failure(
    detail: str,
    *,
    oom_kill_delta: int = 0,
    exit_code: int | None = None,
) -> tuple[int, str, str]:
    """Classify a subprocess/worker failure against OS & cgroup ceilings."""
    low = detail.lower()
    if oom_kill_delta > 0:
        return 503, "worker_oom_killed", "cgroup_oom_kill"
    if "no space left on device" in low or "enospc" in low:
        return 507, "scratch_full", "enospc"
    if "too many open files" in low or "emfile" in low:
        return 503, "fd_limit_exceeded", "emfile"
    if (
        "max_map_count" in low
        or "cannot allocate memory" in low
        or "enomem" in low
        or "std::bad_alloc" in low
        or "out of memory" in low
    ):
        return 503, "vma_or_memory_exhausted", "enomem_or_vma_limit"
    if exit_code in (-9, 137):
        return 502, "worker_crashed", "sigkill"
    return 502, "worker_crashed", f"exit_{exit_code}" if exit_code is not None else "worker_exit"


def purge_module_artifacts(workspace_dir: Path, rel_lean_path: str) -> list[str]:
    """Delete all Lean 4 `module`-system build artifacts corresponding to a removed `.lean` file."""
    if not rel_lean_path.endswith(".lean"):
        return []
    stems: list[str] = []
    mod = lean_file_to_module(workspace_dir, rel_lean_path)
    if mod:
        stems.append(mod.replace(".", "/"))
    raw_stem = rel_lean_path[:-5]
    if raw_stem not in stems:
        stems.append(raw_stem)
    purged: list[str] = []
    lib_base = workspace_dir / ".lake" / "build" / "lib" / "lean"
    ir_base = workspace_dir / ".lake" / "build" / "ir"

    for stem in stems:
        for base, suffixes in ((lib_base, _MODULE_LIB_SUFFIXES), (ir_base, _MODULE_IR_SUFFIXES)):
            for suffix in suffixes:
                candidate = base / f"{stem}{suffix}"
                if candidate.is_file() or candidate.is_symlink():
                    candidate.unlink(missing_ok=True)
                    purged.append(candidate.relative_to(workspace_dir).as_posix())
    return purged


def _strip_lean_comments(text: str) -> str:
    """Strip Lean 4 nested `/- ... -/` block comments and `--` line comments for header scanning."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_line_comment = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            i += 1
            continue
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            in_line_comment = True
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def file_uses_module_system(text: str) -> bool:
    """Return True iff the Lean 4 file's header begins with the `module` keyword."""
    cleaned = _strip_lean_comments(text)
    for raw_line in cleaned.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        return line == "module"
    return False


def extract_lean_imports(text: str) -> list[str]:
    """Extract validated Lean 4 module names from a file's header (supports `module`/`public`/`meta`/`all`)."""
    cleaned = _strip_lean_comments(text)
    seen: set[str] = set()
    imports: list[str] = []
    for raw_line in cleaned.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line in ("module", "prelude"):
            continue
        match = _IMPORT_HEADER_RE.match(line)
        if match:
            mod = match.group(1)
            if mod not in seen:
                seen.add(mod)
                imports.append(mod)
            continue
        break
    return imports


def _normalize_closure_source_roots(
    workspace_root: Path,
    source_roots: Sequence[Path | PurePosixPath] | None,
) -> tuple[PurePosixPath, ...]:
    if source_roots is None:
        return project_source_roots(workspace_root)
    roots: list[PurePosixPath] = []
    seen: set[PurePosixPath] = set()
    for raw_root in source_roots:
        if isinstance(raw_root, Path) and raw_root.is_absolute():
            resolved = raw_root.resolve()
            if resolved.is_relative_to(workspace_root):
                rel_posix = resolved.relative_to(workspace_root).as_posix()
                norm = PurePosixPath("." if not rel_posix else rel_posix)
            else:
                continue
        else:
            raw_str = raw_root.as_posix().strip()
            norm = PurePosixPath("." if raw_str in ("", ".") else raw_str)
            if norm.is_absolute() or ".." in norm.parts:
                continue
        if norm not in seen:
            seen.add(norm)
            roots.append(norm)
    if PurePosixPath(".") not in seen:
        roots.append(PurePosixPath("."))
    return tuple(sorted(roots, key=lambda p: (0 if p == PurePosixPath(".") else len(p.parts)), reverse=True))


def compute_reverse_import_closure(
    workspace_root: Path,
    changed_files: Sequence[str],
    *,
    source_roots: Sequence[Path] | None = None,
) -> dict[str, Any]:
    """Compute the transitive reverse-import closure of local Lean modules affected by `changed_files`.

    Scans `.lean` files under `workspace_root` (excluding `.git` and `.lake`), extracts their
    imports with `extract_lean_imports`, builds the module -> reverse-dependents adjacency
    graph, and returns topologically/lexicographically ordered affected local modules and
    relative `.lean` paths. Works for both modified files and deleted module files.
    """
    root = Path(workspace_root).resolve()
    roots = _normalize_closure_source_roots(root, source_roots)

    norm_changed: list[str] = []
    seen_changed: set[str] = set()
    for raw_path in changed_files:
        rel = validate_workspace_relpath(raw_path)
        if rel not in seen_changed:
            seen_changed.add(rel)
            norm_changed.append(rel)

    mod_to_rel: dict[str, str] = {}
    imports_by_mod: dict[str, tuple[str, ...]] = {}
    rev_adj: dict[str, set[str]] = {}

    if root.is_dir():
        for dirpath, dirnames, filenames in os.walk(root):
            cur = Path(dirpath)
            if cur == root:
                dirnames[:] = [
                    d
                    for d in sorted(dirnames)
                    if d not in _FORBIDDEN_TOP_DIRS and not (cur / d).is_symlink()
                ]
            else:
                dirnames[:] = [d for d in sorted(dirnames) if not (cur / d).is_symlink()]
            for fname in sorted(filenames):
                if not fname.endswith(".lean"):
                    continue
                fpath = cur / fname
                if fpath.is_symlink() or not fpath.is_file():
                    continue
                rel = fpath.relative_to(root).as_posix()
                mod = lean_file_to_module(root, rel, source_roots=roots)
                if not mod:
                    continue
                if mod not in mod_to_rel:
                    mod_to_rel[mod] = rel
                try:
                    text = fpath.read_text(encoding="utf-8", errors="replace")
                except OSError:
                    continue
                imps = tuple(extract_lean_imports(text))
                imports_by_mod[mod] = imps
                for imp in imps:
                    rev_adj.setdefault(imp, set()).add(mod)

    changed_modules: list[str] = []
    seen_seed: set[str] = set()
    for rel in norm_changed:
        mod = lean_file_to_module(root, rel, source_roots=roots)
        if mod and mod not in seen_seed:
            seen_seed.add(mod)
            changed_modules.append(mod)

    visited: set[str] = set(changed_modules)
    queue: deque[str] = deque(changed_modules)
    while queue:
        cur_mod = queue.popleft()
        for dep in sorted(rev_adj.get(cur_mod, ())):
            if dep not in visited:
                visited.add(dep)
                queue.append(dep)

    local_closure = {m for m in visited if m in mod_to_rel}
    in_degree: dict[str, int] = {m: 0 for m in local_closure}
    fwd_edges: dict[str, list[str]] = {m: [] for m in local_closure}
    for m in local_closure:
        for imp in imports_by_mod.get(m, ()):
            if imp in local_closure and imp != m:
                in_degree[m] += 1
                fwd_edges[imp].append(m)

    heap = [m for m, deg in in_degree.items() if deg == 0]
    heapq.heapify(heap)
    ordered_modules: list[str] = []
    while heap:
        u = heapq.heappop(heap)
        ordered_modules.append(u)
        for v in fwd_edges.get(u, ()):
            in_degree[v] -= 1
            if in_degree[v] == 0:
                heapq.heappush(heap, v)

    if len(ordered_modules) < len(local_closure):
        remaining = sorted(local_closure - set(ordered_modules))
        ordered_modules.extend(remaining)

    affected_files = [mod_to_rel[m] for m in ordered_modules]
    return {
        "changed_files": norm_changed,
        "changed_modules": changed_modules,
        "affected_modules": ordered_modules,
        "affected_files": affected_files,
    }


def manifest_digest(manifest: Mapping[str, str]) -> str:
    h = hashlib.sha256()
    for path in sorted(manifest):
        h.update(path.encode("utf-8"))
        h.update(b"\x00")
        h.update(manifest[path].encode("ascii"))
        h.update(b"\n")
    return h.hexdigest()


@dataclass
class WorkspaceCustodian:
    """Kill-safe resource owner for one logical workspace on `/scr` (Racket Custodian model).

    Owns the workspace's `/scr` overlay directory, file-manifest digest state, synchronization
    locks, fault counters, and atomic `reclaim()` teardown (cancelling builds, evicting LSP,
    and removing `/scr` files identically for explicit delete, TTL GC, and server shutdown).
    """

    workspace_id: str
    layer: LayerSpec
    path: Path
    fs_lock: threading.RLock = field(default_factory=threading.RLock)
    meta_lock: threading.Lock = field(default_factory=threading.Lock)
    files: dict[str, str] = field(default_factory=dict)  # rel_path -> sha256
    base_metadata_hashes: dict[str, str] = field(default_factory=dict)
    scanned_initial_imports: bool = False
    created_utc: str = field(default_factory=utc_now)
    last_used_utc: str = field(default_factory=utc_now)
    last_used_mono: float = field(default_factory=time.monotonic)
    lsp_crashes: int = 0
    lsp_recoveries: int = 0
    lsp_memory_recycles: int = 0
    reclaimed: bool = False
    dirty: bool = False

    def touch(self) -> None:
        with self.meta_lock:
            self.last_used_utc = utc_now()
            self.last_used_mono = time.monotonic()

    def idle_seconds(self, *, now_mono: float | None = None) -> float:
        cur = time.monotonic() if now_mono is None else now_mono
        with self.meta_lock:
            return max(0.0, cur - self.last_used_mono)

    def current_manifest_digest(self) -> str:
        with self.meta_lock:
            return manifest_digest(self.files)

    def snapshot_info(
        self,
        *,
        lsp_warm: bool,
        active_build_id: str | None = None,
        queued_builds: int = 0,
        lsp_pss_bytes: int = 0,
    ) -> WorkspaceInfo:
        with self.meta_lock:
            return WorkspaceInfo(
                workspace_id=self.workspace_id,
                toolchain=self.layer.toolchain,
                base_layer=self.layer.name,
                path=self.path,
                manifest_sha256=manifest_digest(self.files),
                file_count=len(self.files),
                created_utc=self.created_utc,
                last_used_utc=self.last_used_utc,
                lsp_warm=lsp_warm,
                active_build_id=active_build_id,
                queued_builds=queued_builds,
                lsp_pss_bytes=lsp_pss_bytes,
                lsp_crashes=self.lsp_crashes,
                lsp_recoveries=self.lsp_recoveries,
                lsp_memory_recycles=self.lsp_memory_recycles,
            )

    def reclaim(
        self,
        *,
        cancel_builds: Callable[[str, str], Sequence[str]],
        evict_lsp: Callable[[str], bool],
        acquire_non_build: Callable[[str, float], Any],
        reason: str = "workspace_deleted",
        wait_s: float = 5.0,
    ) -> list[str]:
        """Atomically tear down all resources owned by this workspace (idempotent).

        Never removes `self.path` outside `fs_lock` + `acquire_non_build` so an active
        operation can never have its workspace directory deleted out from under it.
        """
        with self.meta_lock:
            if self.reclaimed:
                return []
            self.reclaimed = True
        cancelled = list(cancel_builds(self.workspace_id, reason))
        evict_lsp(self.workspace_id)
        try:
            with self.fs_lock, acquire_non_build(self.workspace_id, wait_s):
                shutil.rmtree(self.path, ignore_errors=True)
        except ApiError:
            # Allow caller to retry teardown later rather than deleting underneath an active worker.
            with self.meta_lock:
                self.reclaimed = False
            raise
        return cancelled


@dataclass
class _LspEntry:
    workspace_id: str
    session: LeanLspSession
    op_lock: threading.Lock = field(default_factory=threading.Lock)
    in_use: int = 0
    evicted: bool = False
    last_used_mono: float = field(default_factory=time.monotonic)


@dataclass
class _BuildRecord:
    build_id: str
    workspace_id: str
    targets: tuple[str, ...]
    argv: tuple[str, ...]
    log_path: Path
    timeout_s: float
    old: bool
    state: str = "queued"  # queued | running | succeeded | failed | cancelled
    exit_code: int | None = None
    reason: str | None = None
    started_utc: str | None = None
    finished_utc: str | None = None
    started_mono: float | None = None
    finished_mono: float | None = None
    proc: subprocess.Popen[bytes] | None = None
    cancel_requested: bool = False
    lock: threading.Lock = field(default_factory=threading.Lock)

    def info(self) -> BuildJobInfo:
        with self.lock:
            if self.started_mono is None:
                elapsed = 0.0
            elif self.finished_mono is not None:
                elapsed = max(0.0, self.finished_mono - self.started_mono)
            else:
                elapsed = max(0.0, time.monotonic() - self.started_mono)
            try:
                log_size = self.log_path.stat().st_size
            except OSError:
                log_size = 0
            return BuildJobInfo(
                build_id=self.build_id,
                workspace_id=self.workspace_id,
                state=self.state,
                targets=self.targets,
                argv=self.argv,
                exit_code=self.exit_code,
                reason=self.reason,
                started_utc=self.started_utc,
                finished_utc=self.finished_utc,
                elapsed_s=elapsed,
                log_size=log_size,
            )


class _BuildScheduler:
    """Fair per-workspace round-robin build scheduler with workspace-busy coordination."""

    def __init__(self, *, max_queued: int) -> None:
        self.max_queued = max_queued
        self._cond = threading.Condition()
        self._ws_queues: dict[str, deque[str]] = {}
        self._ready_ring: deque[str] = deque()
        self._running: dict[str, str] = {}  # workspace_id -> build_id
        self._mutating: dict[str, int] = {}  # workspace_id -> active sync/check count
        self._total_queued = 0
        self._peak_concurrent = 0
        self._closed = False

    def enqueue(self, workspace_id: str, build_id: str) -> None:
        with self._cond:
            if self._total_queued >= self.max_queued:
                raise ApiError(
                    503,
                    "server_overloaded",
                    f"build queue is full ({self.max_queued} queued builds); retry shortly",
                    retryable=True,
                )
            q = self._ws_queues.setdefault(workspace_id, deque())
            was_empty = not q
            q.append(build_id)
            self._total_queued += 1
            if was_empty and workspace_id not in self._running:
                self._ready_ring.append(workspace_id)
            self._cond.notify_all()

    def pop_next(self, *, timeout: float = 0.5) -> tuple[str, str] | None:
        """Wait for the next dispatchable `(workspace_id, build_id)` in round-robin order."""
        deadline = time.monotonic() + timeout
        with self._cond:
            while not self._closed:
                for _ in range(len(self._ready_ring)):
                    ws_id = self._ready_ring.popleft()
                    q = self._ws_queues.get(ws_id)
                    if not q:
                        self._ws_queues.pop(ws_id, None)
                        continue
                    if ws_id in self._running:
                        continue
                    if self._mutating.get(ws_id, 0) > 0:
                        self._ready_ring.append(ws_id)
                        continue
                    build_id = q.popleft()
                    self._total_queued -= 1
                    if not q:
                        self._ws_queues.pop(ws_id, None)
                    self._running[ws_id] = build_id
                    if len(self._running) > self._peak_concurrent:
                        self._peak_concurrent = len(self._running)
                    return ws_id, build_id
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    return None
                self._cond.wait(timeout=remaining)
            return None

    def mark_finished(self, workspace_id: str, build_id: str) -> None:
        with self._cond:
            if self._running.get(workspace_id) == build_id:
                del self._running[workspace_id]
            if self._ws_queues.get(workspace_id):
                if workspace_id not in self._ready_ring:
                    self._ready_ring.append(workspace_id)
            self._cond.notify_all()

    def remove_queued(self, workspace_id: str, build_id: str) -> bool:
        with self._cond:
            q = self._ws_queues.get(workspace_id)
            if not q:
                return False
            try:
                q.remove(build_id)
            except ValueError:
                return False
            self._total_queued -= 1
            if not q:
                self._ws_queues.pop(workspace_id, None)
            self._cond.notify_all()
            return True

    def workspace_build_ids(self, workspace_id: str) -> tuple[str | None, list[str]]:
        with self._cond:
            active = self._running.get(workspace_id)
            queued = list(self._ws_queues.get(workspace_id, ()))
            return active, queued

    def workspace_counts(self) -> tuple[dict[str, str], dict[str, int]]:
        with self._cond:
            return dict(self._running), {ws: len(q) for ws, q in self._ws_queues.items() if q}

    def stats(self) -> tuple[int, int, int]:
        with self._cond:
            return len(self._running), self._total_queued, self._peak_concurrent

    @contextlib.contextmanager
    def acquire_non_build_access(self, workspace_id: str, *, wait_s: float) -> Any:
        """Wait up to `wait_s` for any active build on `workspace_id` to finish, then block new builds."""
        deadline = time.monotonic() + max(0.0, wait_s)
        with self._cond:
            while workspace_id in self._running:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    active_id = self._running.get(workspace_id)
                    raise ApiError(
                        409,
                        "workspace_busy",
                        f"workspace {workspace_id!r} has an active build ({active_id}); retry shortly or cancel/supersede it",
                        retryable=True,
                        details={"workspace_id": workspace_id, "active_build_id": active_id},
                    )
                self._cond.wait(timeout=remaining)
            self._mutating[workspace_id] = self._mutating.get(workspace_id, 0) + 1
        try:
            yield
        finally:
            with self._cond:
                cur = self._mutating.get(workspace_id, 0) - 1
                if cur <= 0:
                    self._mutating.pop(workspace_id, None)
                else:
                    self._mutating[workspace_id] = cur
                self._cond.notify_all()

    def close(self) -> None:
        with self._cond:
            self._closed = True
            self._cond.notify_all()


class _CheckGate:
    """Thread-safe concurrency gate for LSP check/goal requests with live queue counts."""

    def __init__(self, max_concurrent: int) -> None:
        validate_positive_int(max_concurrent, "max_concurrent_checks")
        self.max_concurrent = max_concurrent
        self._cond = threading.Condition()
        self._in_flight = 0
        self._queued = 0

    def stats(self) -> tuple[int, int, int]:
        with self._cond:
            return self._in_flight, self._queued, self.max_concurrent

    @contextlib.contextmanager
    def acquire(self, *, deadline: float) -> Any:
        with self._cond:
            if self._in_flight >= self.max_concurrent:
                self._queued += 1
                try:
                    while self._in_flight >= self.max_concurrent:
                        remaining = deadline - time.monotonic()
                        if remaining <= 0:
                            raise ApiError(
                                503,
                                "server_overloaded",
                                f"all {self.max_concurrent} concurrent check slots are busy; retry shortly",
                                retryable=True,
                                details={
                                    "in_flight_checks": self._in_flight,
                                    "queued_checks": max(0, self._queued - 1),
                                    "max_concurrent_checks": self.max_concurrent,
                                },
                            )
                        self._cond.wait(timeout=remaining)
                finally:
                    self._queued -= 1
            self._in_flight += 1
        try:
            yield
        finally:
            with self._cond:
                self._in_flight -= 1
                self._cond.notify()


class _LspPool:
    """Refcounted workspace LRU pool of `LeanLspSession`s."""

    def __init__(
        self,
        max_sessions: int,
        spawn_fn: Callable[[WorkspaceCustodian], LeanLspSession],
        *,
        pss_reader: Callable[[str, LeanLspSession], int] | None = None,
    ) -> None:
        self.max_sessions = max_sessions
        self._spawn_fn = spawn_fn
        self._pss_reader = pss_reader
        self._cond = threading.Condition()
        self._entries: OrderedDict[str, _LspEntry] = OrderedDict()
        self._spawning_ws: set[str] = set()
        self._evicted_while_spawning: set[str] = set()
        self._spawning_count = 0
        self.evictions = 0

    def stats(self) -> tuple[int, int]:
        with self._cond:
            warm = len(self._entries)
            busy = sum(1 for e in self._entries.values() if e.in_use > 0) + self._spawning_count
            return warm, busy

    def warm_workspace_ids(self) -> set[str]:
        with self._cond:
            return set(self._entries.keys())

    def session_pss_map(self) -> dict[str, int]:
        with self._cond:
            items = [(ws_id, e.session) for ws_id, e in self._entries.items()]
        out: dict[str, int] = {}
        for ws_id, sess in items:
            if self._pss_reader is not None:
                out[ws_id] = int(self._pss_reader(ws_id, sess))
            else:
                out[ws_id] = sess.memory_pss_bytes()
        return out

    def total_pss_bytes(self) -> int:
        return sum(self.session_pss_map().values())

    @contextlib.contextmanager
    def acquire(self, rec: WorkspaceCustodian, *, timeout_s: float) -> Any:
        ws_id = rec.workspace_id
        deadline = time.monotonic() + max(0.1, timeout_s)
        entry: _LspEntry | None = None

        while entry is None:
            to_close: list[LeanLspSession] = []
            need_spawn = False
            with self._cond:
                existing = self._entries.get(ws_id)
                if existing is not None:
                    if existing.session.is_alive() and not existing.evicted:
                        existing.in_use += 1
                        existing.last_used_mono = time.monotonic()
                        self._entries.move_to_end(ws_id)
                        entry = existing
                    elif existing.in_use == 0:
                        self._entries.pop(ws_id, None)
                        to_close.append(existing.session)
                    else:
                        remaining = deadline - time.monotonic()
                        if remaining <= 0:
                            raise ApiError(503, "server_overloaded", "LSP session slot busy; retry shortly", retryable=True)
                        self._cond.wait(timeout=min(remaining, 0.25))
                        continue
                elif ws_id in self._spawning_ws:
                    remaining = deadline - time.monotonic()
                    if remaining <= 0:
                        raise ApiError(503, "server_overloaded", "LSP session startup busy; retry shortly", retryable=True)
                    self._cond.wait(timeout=min(remaining, 0.25))
                    continue
                else:
                    if len(self._entries) + self._spawning_count < self.max_sessions:
                        self._spawning_ws.add(ws_id)
                        self._spawning_count += 1
                        need_spawn = True
                    else:
                        victim_key = next((k for k, e in self._entries.items() if e.in_use == 0), None)
                        if victim_key is not None:
                            victim = self._entries.pop(victim_key)
                            victim.evicted = True
                            self.evictions += 1
                            to_close.append(victim.session)
                            self._spawning_ws.add(ws_id)
                            self._spawning_count += 1
                            need_spawn = True
                        else:
                            remaining = deadline - time.monotonic()
                            if remaining <= 0:
                                raise ApiError(
                                    503,
                                    "server_overloaded",
                                    f"all {self.max_sessions} LSP session slots are actively in use; retry shortly",
                                    retryable=True,
                                )
                            self._cond.wait(timeout=min(remaining, 0.25))
                            continue

            for dead in to_close:
                with contextlib.suppress(Exception):
                    dead.close()

            if need_spawn:
                try:
                    sess = self._spawn_fn(rec)
                except Exception as exc:
                    with self._cond:
                        self._spawning_ws.discard(ws_id)
                        self._evicted_while_spawning.discard(ws_id)
                        self._spawning_count -= 1
                        self._cond.notify_all()
                    raise ApiError(502, "worker_crashed", f"failed to start Lean LSP session: {exc}", retryable=True) from exc
                new_entry = _LspEntry(workspace_id=ws_id, session=sess, in_use=1)
                aborted_reclaimed = False
                with self._cond:
                    self._spawning_ws.discard(ws_id)
                    was_evicted = ws_id in self._evicted_while_spawning
                    self._evicted_while_spawning.discard(ws_id)
                    self._spawning_count -= 1
                    if was_evicted or rec.reclaimed:
                        aborted_reclaimed = True
                    else:
                        self._entries[ws_id] = new_entry
                        self._entries.move_to_end(ws_id)
                    self._cond.notify_all()
                if aborted_reclaimed:
                    with contextlib.suppress(Exception):
                        sess.close()
                    raise ApiError(
                        404,
                        "workspace_not_found",
                        f"workspace {ws_id!r} was deleted or evicted while starting LSP session",
                        retryable=True,
                    )
                entry = new_entry

        broken = False
        try:
            with entry.op_lock:
                yield entry.session
        except RuntimeError:
            broken = True
            raise
        finally:
            close_now: LeanLspSession | None = None
            with self._cond:
                entry.in_use -= 1
                entry.last_used_mono = time.monotonic()
                if broken:
                    entry.evicted = True
                if entry.evicted and entry.in_use == 0:
                    if self._entries.get(ws_id) is entry:
                        self._entries.pop(ws_id, None)
                    close_now = entry.session
                self._cond.notify_all()
            if close_now is not None:
                with contextlib.suppress(Exception):
                    close_now.close()

    def notify_if_warm(
        self,
        ws_id: str,
        changes: Sequence[tuple[str, int]],
        *,
        close_open_files: bool = False,
    ) -> None:
        if not changes and not close_open_files:
            return
        with self._cond:
            entry = self._entries.get(ws_id)
            if entry is None or entry.evicted or not entry.session.is_alive():
                return
            entry.in_use += 1
        failed = False
        try:
            with entry.op_lock:
                if close_open_files:
                    entry.session.close_all_files()
                if changes:
                    entry.session.notify_watched_files(changes)
        except Exception:
            failed = True
        finally:
            close_now: LeanLspSession | None = None
            with self._cond:
                entry.in_use -= 1
                if failed:
                    entry.evicted = True
                if entry.evicted and entry.in_use == 0:
                    if self._entries.get(ws_id) is entry:
                        self._entries.pop(ws_id, None)
                    close_now = entry.session
                self._cond.notify_all()
            if close_now is not None:
                with contextlib.suppress(Exception):
                    close_now.close()

    def evict(self, ws_id: str, *, only_if_idle: bool = False) -> bool:
        close_now: LeanLspSession | None = None
        with self._cond:
            if ws_id in self._spawning_ws and not only_if_idle:
                self._evicted_while_spawning.add(ws_id)
            entry = self._entries.get(ws_id)
            if entry is None:
                return ws_id in self._spawning_ws and not only_if_idle
            if only_if_idle and entry.in_use > 0:
                return False
            entry.evicted = True
            self.evictions += 1
            if entry.in_use == 0:
                self._entries.pop(ws_id, None)
                close_now = entry.session
            self._cond.notify_all()
        if close_now is not None:
            with contextlib.suppress(Exception):
                close_now.close()
        return True

    def evict_idle_older_than(self, max_idle_s: float, now: float | None = None) -> list[str]:
        """Evict idle (`in_use == 0`) LSP sessions unused for at least `max_idle_s` seconds."""
        if max_idle_s <= 0:
            return []
        cur = time.monotonic() if now is None else now
        evicted_ids: list[str] = []
        to_close: list[LeanLspSession] = []
        with self._cond:
            for ws_id, entry in list(self._entries.items()):
                if entry.in_use == 0 and (cur - entry.last_used_mono) >= max_idle_s:
                    self._entries.pop(ws_id, None)
                    entry.evicted = True
                    self.evictions += 1
                    evicted_ids.append(ws_id)
                    to_close.append(entry.session)
            if evicted_ids:
                self._cond.notify_all()
        for sess in to_close:
            with contextlib.suppress(Exception):
                sess.close()
        return evicted_ids

    def evict_all(self) -> None:
        with self._cond:
            keys = list(self._entries.keys())
        for k in keys:
            self.evict(k, only_if_idle=False)
