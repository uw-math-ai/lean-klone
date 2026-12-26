"""Process-group-safe Runner, container env scrubbing, and host/cgroup resource probes."""

from __future__ import annotations

import contextlib
from dataclasses import asdict, dataclass
import os
import resource
import shutil
import signal
import subprocess
from pathlib import Path
from typing import Any, Mapping, Sequence

_AUTO_TASKSET = object()

SCRUBBED_ENV_PREFIXES = ("APPTAINER_", "APPTAINERENV_", "SINGULARITY_", "SINGULARITYENV_")


def scrub_container_env(env: Mapping[str, str]) -> dict[str, str]:
    """Return a copy of `env` with all Apptainer/Singularity pass-through variables removed."""
    return {
        k: v
        for k, v in env.items()
        if not any(k.startswith(prefix) for prefix in SCRUBBED_ENV_PREFIXES)
    }


def _format_cmd_for_log(argv: Sequence[str | Path]) -> str:
    parts = [str(a) for a in argv]
    if len(parts) > 25:
        parts = parts[:12] + [f"... ({len(parts) - 15} args omitted) ..."] + parts[-3:]
    return "\n$ " + " ".join(parts) + "\n"


def _with_affinity(
    cmd: Sequence[str | Path],
    taskset_bin: str | None = None,
    cpus: Sequence[int] | None = None,
) -> list[str]:
    effective_cpus = tuple(int(c) for c in cpus) if cpus else None
    str_cmd = [str(c) for c in cmd]
    if effective_cpus and taskset_bin:
        return [taskset_bin, "-c", ",".join(map(str, effective_cpus)), *str_cmd]
    return str_cmd


class Runner:
    """Process-group-safe subprocess runner for containerized Lean commands.

    Guarantees:
      - Every invocation starts in a new session (`start_new_session=True`) and kills the
        entire process group (`os.killpg(..., SIGKILL)`) on timeout or exception so `lake`
        and `lean` grandchildren are never orphaned.
      - Applies `taskset -c` CPU affinity from an explicit `cpus=` argument.
    """

    def __init__(
        self,
        inbox: Path | str,
        *,
        default_timeout: int = 900,
        taskset_bin: str | None | object = _AUTO_TASKSET,
    ) -> None:
        self.inbox = Path(inbox)
        self.default_timeout = default_timeout
        self.taskset_bin: str | None = (
            shutil.which("taskset") if taskset_bin is _AUTO_TASKSET else taskset_bin  # type: ignore[assignment]
        )

    def _build_env(
        self,
        *,
        project: Path,
        isolated: bool,
        rw_lake: bool,
        ro: Sequence[Path | str],
        readonly_packages: bool,
        extra_env: Mapping[str, str] | None = None,
        unset_env: Sequence[str] = (),
    ) -> dict[str, str]:
        env = os.environ.copy()
        for key in unset_env:
            env.pop(key, None)
        if extra_env:
            env.update(extra_env)
        if isolated:
            env = scrub_container_env(env)
        env["INBOX_RW_LAKE"] = "1" if rw_lake else "0"
        env["INBOX_RO"] = "\n".join(str(p) for p in ro if str(p))
        if readonly_packages and not isolated:
            packages = project / ".lake/packages"
            if packages.is_dir():
                pkg_bind = packages.resolve() if packages.is_symlink() else packages
                existing = env.get("INBOX_BIND", "")
                env["INBOX_BIND"] = ",".join(filter(None, (existing, f"{pkg_bind}:{pkg_bind}:ro")))
        return env

    def run(
        self,
        project: Path | str,
        log: Path | str,
        *argv: str | Path,
        timeout: int | float | None = None,
        isolated: bool = False,
        rw_lake: bool = False,
        ro: Sequence[Path | str] = (),
        readonly_packages: bool = False,
        extra_env: Mapping[str, str] | None = None,
        unset_env: Sequence[str] = (),
        cpus: Sequence[int] | None = None,
    ) -> int:
        """Execute a command via `inbox`, appending stdout+stderr to `log`."""
        proj = Path(project)
        log_path = Path(log)
        log_path.parent.mkdir(parents=True, exist_ok=True)
        env = self._build_env(
            project=proj,
            isolated=isolated,
            rw_lake=rw_lake,
            ro=ro,
            readonly_packages=readonly_packages,
            extra_env=extra_env,
            unset_env=unset_env,
        )
        flags = ["--isolated"] if isolated else []
        cmd = _with_affinity([self.inbox, *flags, proj, *argv], self.taskset_bin, cpus=cpus)
        eff_timeout = self.default_timeout if timeout is None else timeout

        with log_path.open("ab") as stream:
            stream.write(_format_cmd_for_log(argv).encode("utf-8"))
            stream.flush()
            with subprocess.Popen(
                cmd,
                stdout=stream,
                stderr=subprocess.STDOUT,
                start_new_session=True,
                env=env,
            ) as proc:
                try:
                    return proc.wait(timeout=eff_timeout)
                except BaseException:
                    with contextlib.suppress(ProcessLookupError):
                        os.killpg(proc.pid, signal.SIGKILL)
                    proc.wait()
                    raise

    def popen(
        self,
        project: Path | str,
        log_stream: object,
        *argv: str | Path,
        isolated: bool = False,
        rw_lake: bool = False,
        ro: Sequence[Path | str] = (),
        readonly_packages: bool = False,
        extra_env: Mapping[str, str] | None = None,
        unset_env: Sequence[str] = (),
        cpus: Sequence[int] | None = None,
    ) -> subprocess.Popen[bytes]:
        """Start a process-group-isolated `inbox` command and return its `Popen` handle."""
        proj = Path(project)
        env = self._build_env(
            project=proj,
            isolated=isolated,
            rw_lake=rw_lake,
            ro=ro,
            readonly_packages=readonly_packages,
            extra_env=extra_env,
            unset_env=unset_env,
        )
        flags = ["--isolated"] if isolated else []
        cmd = _with_affinity([self.inbox, *flags, proj, *argv], self.taskset_bin, cpus=cpus)
        return subprocess.Popen(
            cmd,
            stdout=log_stream,  # type: ignore[arg-type]
            stderr=subprocess.STDOUT,
            start_new_session=True,
            env=env,
        )

    def capture(
        self,
        project: Path | str,
        *argv: str | Path,
        stdin_bytes: bytes | None = None,
        timeout: int | float | None = None,
        isolated: bool = False,
        rw_lake: bool = False,
        ro: Sequence[Path | str] = (),
        readonly_packages: bool = False,
        extra_env: Mapping[str, str] | None = None,
        unset_env: Sequence[str] = (),
        cpus: Sequence[int] | None = None,
    ) -> tuple[int, bytes, bytes]:
        """Run an inbox command with optional stdin and capture `(returncode, stdout, stderr)`."""
        proj = Path(project)
        env = self._build_env(
            project=proj,
            isolated=isolated,
            rw_lake=rw_lake,
            ro=ro,
            readonly_packages=readonly_packages,
            extra_env=extra_env,
            unset_env=unset_env,
        )
        flags = ["--isolated"] if isolated else []
        cmd = _with_affinity([self.inbox, *flags, proj, *argv], self.taskset_bin, cpus=cpus)
        eff_timeout = self.default_timeout if timeout is None else timeout

        with subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE if stdin_bytes is not None else None,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            start_new_session=True,
            env=env,
        ) as proc:
            try:
                stdout, stderr = proc.communicate(input=stdin_bytes, timeout=eff_timeout)
            except BaseException:
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(proc.pid, signal.SIGKILL)
                proc.communicate()
                raise
            return int(proc.returncode), stdout, stderr

    def output(
        self,
        project: Path | str,
        log: Path | str,
        *argv: str | Path,
        timeout: int | float | None = None,
        extra_env: Mapping[str, str] | None = None,
        cpus: Sequence[int] | None = None,
    ) -> bytes | None:
        """Capture stdout of a trusted inbox command; stderr goes to `log`. Returns None on failure."""
        proj = Path(project)
        log_path = Path(log)
        log_path.parent.mkdir(parents=True, exist_ok=True)
        env = self._build_env(
            project=proj,
            isolated=False,
            rw_lake=False,
            ro=(),
            readonly_packages=False,
            extra_env=extra_env,
        )
        cmd = _with_affinity([self.inbox, proj, *argv], self.taskset_bin, cpus=cpus)
        eff_timeout = self.default_timeout if timeout is None else timeout

        with log_path.open("ab") as stream:
            stream.write(_format_cmd_for_log(argv).encode("utf-8"))
            stream.flush()
            with subprocess.Popen(
                cmd,
                stdout=subprocess.PIPE,
                stderr=stream,
                start_new_session=True,
                env=env,
            ) as proc:
                try:
                    stdout, _ = proc.communicate(timeout=eff_timeout)
                except subprocess.TimeoutExpired:
                    with contextlib.suppress(ProcessLookupError):
                        os.killpg(proc.pid, signal.SIGKILL)
                    proc.communicate()
                    return None
                except BaseException:
                    with contextlib.suppress(ProcessLookupError):
                        os.killpg(proc.pid, signal.SIGKILL)
                    proc.communicate()
                    raise
                return stdout if proc.returncode == 0 else None

    def checked(
        self,
        project: Path | str,
        log: Path | str,
        *argv: str | Path,
        timeout: int | float | None = None,
        readonly_packages: bool = False,
        cpus: Sequence[int] | None = None,
    ) -> None:
        code = self.run(
            project,
            log,
            *argv,
            timeout=timeout,
            readonly_packages=readonly_packages,
            cpus=cpus,
        )
        if code != 0:
            raise RuntimeError(f"{argv[0]} exited with status {code}")


def _descendant_pids(root_pid: int, *, proc_root: Path = Path("/proc")) -> list[int]:
    """Walk `/proc/<pid>/task/*/children` to collect `root_pid` and all live descendants."""
    seen: set[int] = set()
    stack = [root_pid]
    while stack:
        pid = stack.pop()
        if pid in seen or pid <= 0:
            continue
        seen.add(pid)
        task_dir = proc_root / str(pid) / "task"
        try:
            entries = list(task_dir.iterdir())
        except OSError:
            continue
        for tid_dir in entries:
            try:
                raw = (tid_dir / "children").read_text(encoding="ascii")
            except OSError:
                continue
            for tok in raw.split():
                try:
                    child = int(tok)
                except ValueError:
                    continue
                if child not in seen:
                    stack.append(child)
    return sorted(seen)


def _read_pid_pss_bytes(pid: int) -> int:
    """Read Proportional Set Size (`Pss`) from `/proc/<pid>/smaps_rollup` (falls back to `VmRSS`)."""
    rollup = Path(f"/proc/{pid}/smaps_rollup")
    try:
        for line in rollup.read_text(encoding="ascii", errors="replace").splitlines():
            if line.startswith("Pss:"):
                parts = line.split()
                if len(parts) >= 2:
                    return int(parts[1]) * 1024
    except (OSError, ValueError):
        pass
    status = Path(f"/proc/{pid}/status")
    try:
        for line in status.read_text(encoding="ascii", errors="replace").splitlines():
            if line.startswith("VmRSS:"):
                parts = line.split()
                if len(parts) >= 2:
                    return int(parts[1]) * 1024
    except (OSError, ValueError):
        pass
    return 0


def read_process_tree_pss_bytes(root_pid: int) -> int:
    """Sum `Pss` across `root_pid` and its descendants (avoids double-counting shared `.olean` mmaps)."""
    return sum(_read_pid_pss_bytes(pid) for pid in _descendant_pids(root_pid))


def _read_pid_vma_count(pid: int, *, proc_root: Path = Path("/proc")) -> int | None:
    """Count virtual memory areas (lines in `/proc/<pid>/maps`) for one process, or return None."""
    maps_path = proc_root / str(pid) / "maps"
    try:
        with maps_path.open("rb") as fh:
            count = 0
            trailing = False
            while True:
                chunk = fh.read(65536)
                if not chunk:
                    break
                count += chunk.count(b"\n")
                trailing = not chunk.endswith(b"\n")
            return count + (1 if trailing else 0)
    except OSError:
        return None


def read_process_tree_max_vmas(root_pid: int, *, proc_root: Path = Path("/proc")) -> int | None:
    """Return peak VMA count (`/proc/<pid>/maps` lines) across `root_pid` and its descendants."""
    if root_pid <= 0:
        return None
    peak: int | None = None
    for pid in _descendant_pids(root_pid, proc_root=proc_root):
        count = _read_pid_vma_count(pid, proc_root=proc_root)
        if count is not None and (peak is None or count > peak):
            peak = count
    return peak


def _read_cgroup_stat_field(stat_path: Path, *keys: str) -> int:
    """Return the first matching integer field from a Linux cgroup `memory.stat` file, or 0."""
    try:
        text = stat_path.read_text(encoding="ascii", errors="replace")
    except OSError:
        return 0
    wanted = set(keys)
    found: dict[str, int] = {}
    for line in text.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0] in wanted:
            try:
                found[parts[0]] = int(parts[1])
            except ValueError:
                pass
    for key in keys:
        if key in found:
            return found[key]
    return 0


def _read_cgroup_v2_working_set(cg_dir: Path) -> int | None:
    """Read cgroup v2 working-set bytes (`memory.current - inactive_file`).

    Subtracting `inactive_file` excludes clean reclaimable page cache (e.g., untarred layer
    archives) that the kernel reclaims before OOM, matching Kubernetes/cadvisor working-set
    accounting.
    """
    try:
        current = int((cg_dir / "memory.current").read_text(encoding="ascii").strip())
    except (OSError, ValueError):
        return None
    inactive_file = _read_cgroup_stat_field(cg_dir / "memory.stat", "inactive_file")
    return max(0, current - inactive_file)


def _read_cgroup_v1_working_set(cg_dir: Path) -> int | None:
    """Read cgroup v1 working-set bytes (`memory.usage_in_bytes - total_inactive_file`)."""
    try:
        current = int((cg_dir / "memory.usage_in_bytes").read_text(encoding="ascii").strip())
    except (OSError, ValueError):
        return None
    inactive_file = _read_cgroup_stat_field(cg_dir / "memory.stat", "total_inactive_file", "inactive_file")
    return max(0, current - inactive_file)


def _find_cgroup_v2_dir() -> Path | None:
    try:
        cg_text = Path("/proc/self/cgroup").read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None
    for line in cg_text.splitlines():
        parts = line.split(":", 2)
        if len(parts) == 3 and parts[0] == "0" and parts[1] == "":
            cand = Path("/sys/fs/cgroup") / parts[2].lstrip("/")
            if cand.is_dir():
                return cand
    return None


def _read_optional_int(path: Path) -> int | None:
    try:
        raw = path.read_text(encoding="ascii").strip()
    except OSError:
        return None
    if not raw or raw == "max":
        return None
    try:
        return int(raw)
    except ValueError:
        return None


@dataclass(frozen=True)
class HostResourceLimits:
    """Snapshot of host kernel and cgroup resource ceilings relevant to Lean 4 workers."""

    vm_max_map_count: int | None
    cgroup_memory_max_bytes: int | None
    cgroup_oom_kills: int | None
    cgroup_pids_current: int | None
    cgroup_pids_max: int | None
    open_fds: int | None
    fd_soft_limit: int | None

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def read_host_resource_limits(
    *,
    cgroup_dir: Path | None = None,
    vm_max_map_count_path: Path | None = None,
) -> HostResourceLimits:
    """Read host kernel & cgroup v2 ceilings (`vm.max_map_count`, memory, OOM kills, PIDs, FDs)."""
    cg = cgroup_dir if cgroup_dir is not None else _find_cgroup_v2_dir()
    map_path = vm_max_map_count_path if vm_max_map_count_path is not None else Path("/proc/sys/vm/max_map_count")
    vm_max_maps = _read_optional_int(map_path)

    mem_max: int | None = None
    oom_kills: int | None = None
    pids_cur: int | None = None
    pids_max: int | None = None
    if cg is not None and cg.is_dir():
        mem_max = _read_optional_int(cg / "memory.max")
        events_path = cg / "memory.events"
        if events_path.is_file():
            oom_kills = _read_cgroup_stat_field(events_path, "oom_kill")
        pids_cur = _read_optional_int(cg / "pids.current")
        pids_max = _read_optional_int(cg / "pids.max")

    open_fds: int | None = None
    try:
        open_fds = len(os.listdir("/proc/self/fd"))
    except OSError:
        pass
    fd_soft: int | None = None
    try:
        soft, _ = resource.getrlimit(resource.RLIMIT_NOFILE)
        if soft >= 0:
            fd_soft = int(soft)
    except (OSError, ValueError):
        pass

    return HostResourceLimits(
        vm_max_map_count=vm_max_maps,
        cgroup_memory_max_bytes=mem_max,
        cgroup_oom_kills=oom_kills,
        cgroup_pids_current=pids_cur,
        cgroup_pids_max=pids_max,
        open_fds=open_fds,
        fd_soft_limit=fd_soft,
    )


def read_cgroup_memory_bytes() -> int | None:
    """Read current cgroup v2/v1 working-set memory (excluding reclaimable `inactive_file`)."""
    try:
        cg_text = Path("/proc/self/cgroup").read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None
    for line in cg_text.splitlines():
        parts = line.split(":", 2)
        if len(parts) != 3:
            continue
        hier, controllers, rel_path = parts
        rel = rel_path.lstrip("/")
        if hier == "0" and controllers == "":
            val = _read_cgroup_v2_working_set(Path("/sys/fs/cgroup") / rel)
            if val is not None:
                return val
        elif "memory" in controllers.split(","):
            val = _read_cgroup_v1_working_set(Path("/sys/fs/cgroup/memory") / rel)
            if val is not None:
                return val
    return None
