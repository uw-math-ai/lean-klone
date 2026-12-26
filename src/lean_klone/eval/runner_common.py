"""Shared process-execution, locking, toolchain resolution, and verifier-cache helpers."""

from __future__ import annotations

import contextlib
from dataclasses import dataclass
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import signal
import subprocess
import threading
import time
from typing import Any, Mapping, Protocol, Sequence

from .host_runtime import (
    read_cgroup_memory_bytes,
    read_process_tree_pss_bytes,
)
from .project import flatten_options, read_lean_options

VERIFIER_PACKAGE_DIR = Path(__file__).resolve().parent / "verifier"
VERIFIER_SOURCE_DIR = VERIFIER_PACKAGE_DIR
VERIFIER_BIN_NAME = "lean-eval-verifier"


@dataclass(frozen=True)
class RunResult:
    """Captured wall time, child rusage CPU/RSS, optional PSS/cgroup peaks, exit status, and logs."""

    returncode: int
    timed_out: bool
    wall_seconds: float
    cpu_seconds: float
    max_rss_kb: int
    cpu_affinity: tuple[int, ...]
    command: tuple[str, ...]
    stdout_path: str
    stderr_path: str
    peak_tree_pss_bytes: int | None = None
    peak_cgroup_bytes: int | None = None

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "returncode": self.returncode,
            "timed_out": self.timed_out,
            "wall_seconds": self.wall_seconds,
            "cpu_seconds": self.cpu_seconds,
            "max_rss_kb": self.max_rss_kb,
            "cpu_affinity": list(self.cpu_affinity),
            "command": list(self.command),
            "stdout": self.stdout_path,
            "stderr": self.stderr_path,
        }
        if self.peak_tree_pss_bytes is not None:
            out["peak_tree_pss_bytes"] = self.peak_tree_pss_bytes
        if self.peak_cgroup_bytes is not None:
            out["peak_cgroup_bytes"] = self.peak_cgroup_bytes
        return out


class FileLock:
    """Optional process-reentrant `flock` lock for serializing eval runs on a shared node."""

    _local_lock = threading.Lock()
    _held_counts: dict[Path, int] = {}
    _held_fds: dict[Path, int] = {}

    def __init__(self, path: Path | str | None, *, wait: bool = True) -> None:
        self.path = Path(path).resolve() if path is not None else None
        self.wait = wait
        self.waited_seconds: float = 0.0

    def __enter__(self) -> float:
        if self.path is None:
            self.waited_seconds = 0.0
            return 0.0
        start = time.monotonic()
        with self._local_lock:
            count = self._held_counts.get(self.path, 0)
            if count > 0:
                self._held_counts[self.path] = count + 1
                self.waited_seconds = 0.0
                return 0.0
        self.path.parent.mkdir(parents=True, exist_ok=True)
        fd = os.open(str(self.path), os.O_CREAT | os.O_RDWR, 0o600)
        flags = fcntl.LOCK_EX if self.wait else (fcntl.LOCK_EX | fcntl.LOCK_NB)
        try:
            fcntl.flock(fd, flags)
        except BaseException:
            os.close(fd)
            raise
        self.waited_seconds = time.monotonic() - start
        with self._local_lock:
            self._held_counts[self.path] = 1
            self._held_fds[self.path] = fd
        return self.waited_seconds

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        if self.path is None:
            return
        with self._local_lock:
            count = self._held_counts.get(self.path, 0)
            if count <= 1:
                self._held_counts.pop(self.path, None)
                fd = self._held_fds.pop(self.path, None)
                if fd is not None:
                    with contextlib.suppress(OSError):
                        fcntl.flock(fd, fcntl.LOCK_UN)
                    with contextlib.suppress(OSError):
                        os.close(fd)
            else:
                self._held_counts[self.path] = count - 1


def verifier_source_hash() -> str:
    """Content hash of the packaged `lean-eval-verifier` Lean sources."""
    h = hashlib.sha256()
    for path in sorted(VERIFIER_SOURCE_DIR.rglob("*")):
        if not path.is_file() or ".lake" in path.parts:
            continue
        rel = path.relative_to(VERIFIER_SOURCE_DIR).as_posix()
        h.update(rel.encode("utf-8"))
        h.update(b"\x00")
        h.update(path.read_bytes())
        h.update(b"\x00")
    return h.hexdigest()


def default_verifier_cache_dir() -> Path:
    env_dir = os.environ.get("LEAN_EVAL_VERIFIER_CACHE")
    if env_dir:
        return Path(env_dir).expanduser().resolve()
    xdg = os.environ.get("XDG_CACHE_HOME")
    base = Path(xdg).expanduser() if xdg else (Path.home() / ".cache")
    return (base / "lean-eval" / "verifier").resolve()


def resolve_lean_home(project: Path | str, lean_home: Path | str | None = None) -> Path:
    """Locate the Lean toolchain root directory containing `bin/lean`."""
    if lean_home is not None:
        home = Path(lean_home).resolve()
        if (home / "bin" / "lean").is_file():
            return home
        raise FileNotFoundError(f"lean binary not found under --lean-home: {home}")

    env_home = os.environ.get("LEAN_HOME")
    if env_home:
        home = Path(env_home).resolve()
        if (home / "bin" / "lean").is_file():
            return home

    tc_file = Path(project) / "lean-toolchain"
    if tc_file.is_file():
        pin = tc_file.read_text(encoding="utf-8").strip()
        if pin:
            elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
            cand = elan_home / "toolchains" / pin.replace("/", "--").replace(":", "---")
            if (cand / "bin" / "lean").is_file():
                return cand.resolve()

    which_lean = shutil.which("lean")
    if which_lean:
        return Path(which_lean).resolve().parent.parent

    raise FileNotFoundError(
        f"Cannot locate Lean toolchain for {project}. Pass --lean-home, set LEAN_HOME, or install via elan."
    )


def _toolchain_cache_slug(project: Path, lean_home: Path) -> str:
    tc_file = project / "lean-toolchain"
    raw = tc_file.read_text(encoding="utf-8").strip() if tc_file.is_file() else lean_home.name
    slug = re.sub(r"[^A-Za-z0-9._-]+", "_", raw).strip("_") or "lean"
    home_digest = hashlib.sha256(str(lean_home.resolve()).encode("utf-8")).hexdigest()[:8]
    return f"{slug}-{home_digest}"


def machine_info() -> dict[str, Any]:
    """Capture host CPU model, affinity, kernel, and load average for measurement metadata."""
    model = None
    try:
        for line in Path("/proc/cpuinfo").read_text(encoding="utf-8", errors="replace").splitlines():
            if line.lower().startswith("model name"):
                model = line.split(":", 1)[1].strip()
                break
    except OSError:
        pass
    try:
        allowed = sorted(os.sched_getaffinity(0))
    except (AttributeError, OSError):
        allowed = []
    try:
        load_avg = list(os.getloadavg())
    except OSError:
        load_avg = []
    return {
        "cpu_model": model,
        "cpus_online": os.cpu_count(),
        "cpus_allowed": allowed,
        "kernel": platform.release(),
        "architecture": platform.machine(),
        "load_average": load_avg,
    }


def _select_cpu(explicit_cpu: int | None, pin_cpu: bool) -> int | None:
    if not pin_cpu:
        return None
    if explicit_cpu is not None:
        return int(explicit_cpu)
    try:
        allowed = os.sched_getaffinity(0)
        if allowed:
            return min(allowed)
    except (AttributeError, OSError):
        pass
    return None


def _execute_measured(
    argv: Sequence[str],
    *,
    cwd: Path,
    env: Mapping[str, str],
    stdout: Path,
    stderr: Path,
    timeout: float,
    cpu: int | Sequence[int] | None,
    taskset_bin: str | None,
    sample_memory: bool = False,
    sample_interval_s: float = 0.025,
) -> RunResult:
    stdout.parent.mkdir(parents=True, exist_ok=True)
    stderr.parent.mkdir(parents=True, exist_ok=True)
    if isinstance(cpu, int):
        affinity: tuple[int, ...] = (cpu,)
    elif cpu:
        affinity = tuple(int(c) for c in cpu)
    else:
        affinity = ()
    if affinity and taskset_bin:
        command = [taskset_bin, "-c", ",".join(map(str, affinity)), *argv]
    else:
        command = list(argv)
        affinity = ()
    peak_pss: list[int] = [0]
    peak_cg: list[int] = [0]
    saw_cg: list[bool] = [False]

    with stdout.open("wb") as out_fh, stderr.open("wb") as err_fh:
        start = time.monotonic()
        child = subprocess.Popen(
            command,
            cwd=cwd,
            env=dict(env),
            stdout=out_fh,
            stderr=err_fh,
            start_new_session=True,
        )
        expired: list[bool] = []
        stop_sample = threading.Event()
        sampler: threading.Thread | None = None

        if sample_memory:
            def _sample() -> None:
                while not stop_sample.is_set():
                    pss = read_process_tree_pss_bytes(child.pid)
                    if pss > peak_pss[0]:
                        peak_pss[0] = pss
                    cg = read_cgroup_memory_bytes()
                    if cg is not None:
                        saw_cg[0] = True
                        if cg > peak_cg[0]:
                            peak_cg[0] = cg
                    stop_sample.wait(sample_interval_s)

            sampler = threading.Thread(target=_sample, daemon=True)
            sampler.start()

        def _kill() -> None:
            expired.append(True)
            with contextlib.suppress(ProcessLookupError):
                os.killpg(child.pid, signal.SIGKILL)

        timer = threading.Timer(timeout, _kill)
        timer.start()
        try:
            _, status, usage = os.wait4(child.pid, 0)
        except BaseException:
            _kill()
            with contextlib.suppress(ChildProcessError):
                os.wait4(child.pid, 0)
            raise
        finally:
            timer.cancel()
            stop_sample.set()
            if sampler is not None:
                sampler.join(timeout=1.0)
        wall = time.monotonic() - start

    rc = os.waitstatus_to_exitcode(status)
    return RunResult(
        returncode=rc,
        timed_out=bool(expired),
        wall_seconds=wall,
        cpu_seconds=float(usage.ru_utime + usage.ru_stime),
        max_rss_kb=int(usage.ru_maxrss),
        cpu_affinity=affinity,
        command=tuple(command),
        stdout_path=str(stdout),
        stderr_path=str(stderr),
        peak_tree_pss_bytes=peak_pss[0] if sample_memory else None,
        peak_cgroup_bytes=peak_cg[0] if (sample_memory and saw_cg[0]) else None,
    )


def _sync_verifier_sources(dst: Path, toolchain_pin: str) -> None:
    dst.mkdir(parents=True, exist_ok=True)
    for src_file in sorted(VERIFIER_SOURCE_DIR.rglob("*")):
        if not src_file.is_file() or ".lake" in src_file.parts:
            continue
        rel = src_file.relative_to(VERIFIER_SOURCE_DIR)
        target = dst / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        if not target.is_file() or target.read_bytes() != src_file.read_bytes():
            shutil.copyfile(src_file, target)
    if toolchain_pin:
        tc = dst / "lean-toolchain"
        if not tc.is_file() or tc.read_text(encoding="utf-8").strip() != toolchain_pin:
            tc.write_text(toolchain_pin + "\n", encoding="utf-8")


class EvalRunner(Protocol):
    """Protocol for running Lean, Lake, and the compiled `lean-eval-verifier` binary."""

    pin_cpu: bool
    cpu: int | None

    def run_lean(
        self,
        project: Path,
        lean_args: Sequence[str | Path],
        *,
        lean_paths: Sequence[Path] = (),
        cwd: Path | None = None,
        stdout: Path,
        stderr: Path,
        timeout: float = 900.0,
        isolated: bool = False,
        ro_binds: Sequence[Path] = (),
        rw_binds: Sequence[Path] = (),
        rw_lake: bool = False,
        allow_multi_cpu: bool = False,
    ) -> RunResult: ...

    def run_lake(
        self,
        project: Path,
        lake_args: Sequence[str | Path],
        *,
        stdout: Path,
        stderr: Path,
        timeout: float = 1800.0,
        isolated: bool = False,
        rw_lake: bool = True,
        sample_memory: bool = False,
        allow_multi_cpu: bool = False,
        jobs: int | None = None,
    ) -> RunResult: ...

    def run_verifier(
        self,
        project: Path,
        subcommand: str,
        args: Sequence[str | Path],
        *,
        lean_paths: Sequence[Path] = (),
        cwd: Path | None = None,
        stdout: Path,
        stderr: Path,
        timeout: float = 900.0,
        isolated: bool = False,
        ro_binds: Sequence[Path] = (),
        rw_binds: Sequence[Path] = (),
        rw_lake: bool = False,
    ) -> RunResult: ...


def resolve_project_lean_options(
    runner: EvalRunner,
    project: Path,
    sample_file: Path | None,
    log_dir: Path,
    *,
    extra: Mapping[str, str] | None = None,
    isolated: bool = False,
) -> tuple[dict[str, str], str]:
    """Resolve package `leanOptions` from `lakefile.toml` or `lake setup-file` for `lakefile.lean`."""
    proj = Path(project).resolve()
    if (proj / "lakefile.toml").is_file():
        opts = read_lean_options(proj)
        source = "lakefile.toml"
    elif (proj / "lakefile.lean").is_file() and sample_file is not None:
        opts = {}
        source = "lakefile.lean(fallback)"
        rel = sample_file.resolve().relative_to(proj) if sample_file.resolve().is_relative_to(proj) else sample_file
        stdout = log_dir / "setup-file.stdout"
        stderr = log_dir / "setup-file.stderr"
        try:
            res = runner.run_lake(
                proj,
                ["setup-file", str(rel)],
                stdout=stdout,
                stderr=stderr,
                timeout=120.0,
                isolated=isolated,
                rw_lake=True,
            )
            if res.returncode == 0 and stdout.is_file():
                payload = json.loads(stdout.read_text(encoding="utf-8"))
                raw_opts = payload.get("options") or {}
                if isinstance(raw_opts, dict):
                    flat = flatten_options(raw_opts)
                    opts = {k: (str(v).lower() if isinstance(v, bool) else str(v)) for k, v in flat.items()}
                    source = "lake-setup-file"
        except Exception:
            pass
    else:
        opts = {}
        source = "none"

    if extra:
        opts.update(extra)
        source = f"{source}+explicit"
    return opts, source


class _BaseVerifierRunner:
    """Shared toolchain-keyed compilation cache for `lean-eval-verifier`."""

    verifier_cache_dir: Path

    def _ensure_verifier_binary(self, project: Path, home: Path, *, timeout: float) -> Path:
        slug = _toolchain_cache_slug(project, home)
        src_hash = verifier_source_hash()[:12]
        pkg_dir = self.verifier_cache_dir / f"{slug}-{src_hash}"
        bin_path = pkg_dir / ".lake" / "build" / "bin" / VERIFIER_BIN_NAME
        if bin_path.is_file():
            return bin_path

        tc_file = project / "lean-toolchain"
        pin = tc_file.read_text(encoding="utf-8").strip() if tc_file.is_file() else ""
        lock_file = self.verifier_cache_dir / f"{slug}-{src_hash}.lock"
        with FileLock(lock_file):
            if bin_path.is_file():
                return bin_path
            _sync_verifier_sources(pkg_dir, pin)
            build_out = pkg_dir / "build.stdout"
            build_err = pkg_dir / "build.stderr"
            res = self.run_lake(  # type: ignore[attr-defined]
                pkg_dir,
                ["build", VERIFIER_BIN_NAME],
                stdout=build_out,
                stderr=build_err,
                timeout=max(timeout, 300.0),
                isolated=False,
                rw_lake=True,
                allow_multi_cpu=True,
                jobs=2,
            )
            if res.returncode != 0 or not bin_path.is_file():
                err_tail = (
                    build_err.read_text(encoding="utf-8", errors="replace")[-3000:]
                    if build_err.is_file()
                    else ""
                )
                out_tail = (
                    build_out.read_text(encoding="utf-8", errors="replace")[-3000:]
                    if build_out.is_file()
                    else ""
                )
                details = "\n".join(part for part in (out_tail.strip(), err_tail.strip()) if part)
                raise RuntimeError(
                    f"Failed to compile lean-eval-verifier (rc={res.returncode}):\n{details}"
                )
            return bin_path
