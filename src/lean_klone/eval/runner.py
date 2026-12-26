"""Single-CPU, process-group-safe execution backends and compiled verifier cache."""

from __future__ import annotations

import os
from pathlib import Path
import shutil
from typing import Sequence

from .host_runtime import scrub_container_env
from .runner_common import (
    VERIFIER_BIN_NAME,
    VERIFIER_PACKAGE_DIR,
    VERIFIER_SOURCE_DIR,
    EvalRunner,
    FileLock,
    RunResult,
    _BaseVerifierRunner,
    _execute_measured,
    _select_cpu,
    _sync_verifier_sources,
    _toolchain_cache_slug,
    default_verifier_cache_dir,
    machine_info,
    resolve_lean_home,
    resolve_project_lean_options,
    verifier_source_hash,
)
from .verifier_client import VerifierSession


class LocalEvalRunner(_BaseVerifierRunner):
    """Direct host/compute-node runner with single-CPU pinning and `wait4` rusage."""

    def __init__(
        self,
        *,
        lean_home: Path | str | None = None,
        pin_cpu: bool = True,
        cpu: int | None = None,
        taskset_bin: str | None = None,
        verifier_cache_dir: Path | str | None = None,
    ) -> None:
        self.lean_home = Path(lean_home).resolve() if lean_home is not None else None
        self.pin_cpu = pin_cpu
        self.cpu = _select_cpu(cpu, pin_cpu)
        self.taskset_bin = taskset_bin if taskset_bin is not None else shutil.which("taskset")
        self.verifier_cache_dir = (
            Path(verifier_cache_dir).resolve() if verifier_cache_dir is not None else default_verifier_cache_dir()
        )

    def _base_env(self, home: Path, lean_paths: Sequence[Path]) -> dict[str, str]:
        env = os.environ.copy()
        path_str = os.pathsep.join(str(Path(p).resolve()) for p in lean_paths)
        lib_dirs = [str(home / "lib" / "lean"), str(home / "lib")]
        if env.get("LD_LIBRARY_PATH"):
            lib_dirs.append(env["LD_LIBRARY_PATH"])
        env.update(
            {
                "LEAN_HOME": str(home),
                "LEAN_SYSROOT": str(home),
                "PATH": f"{home / 'bin'}{os.pathsep}{env.get('PATH', '')}",
                "LD_LIBRARY_PATH": os.pathsep.join(lib_dirs),
                "LEAN_NUM_THREADS": "1",
                "LEAN_IMPORT_WORKERS": "1",
                "OMP_NUM_THREADS": "1",
                "OPENBLAS_NUM_THREADS": "1",
            }
        )
        if path_str:
            env["LEAN_PATH"] = path_str
            env["LEAN_EVAL_PATH"] = path_str
            env["PORTENV_PATH"] = path_str
        return env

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
    ) -> RunResult:
        if isolated:
            raise ValueError("isolated=True requires InboxEvalRunner (--inbox)")
        del ro_binds, rw_binds, rw_lake
        proj = Path(project).resolve()
        home = resolve_lean_home(proj, self.lean_home)
        lean_bin = home / "bin" / "lean"
        env = self._base_env(home, lean_paths)
        argv = [str(lean_bin), *(str(a) for a in lean_args)]
        return _execute_measured(
            argv,
            cwd=Path(cwd).resolve() if cwd is not None else proj,
            env=env,
            stdout=Path(stdout),
            stderr=Path(stderr),
            timeout=timeout,
            cpu=None if allow_multi_cpu else self.cpu,
            taskset_bin=self.taskset_bin,
        )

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
    ) -> RunResult:
        if isolated:
            raise ValueError("isolated=True requires InboxEvalRunner (--inbox)")
        del ro_binds, rw_binds, rw_lake
        proj = Path(project).resolve()
        home = resolve_lean_home(proj, self.lean_home)
        bin_path = self._ensure_verifier_binary(proj, home, timeout=timeout)
        env = self._base_env(home, lean_paths)
        single_thread = subcommand == "per-decl"
        if single_thread:
            env["LEAN_NUM_THREADS"] = "1"
        else:
            try:
                avail = max(1, min(16, len(os.sched_getaffinity(0))))
            except (AttributeError, OSError):
                avail = max(1, min(16, os.cpu_count() or 1))
            env["LEAN_NUM_THREADS"] = str(avail)
        argv = [str(bin_path), subcommand, *(str(a) for a in args)]
        return _execute_measured(
            argv,
            cwd=Path(cwd).resolve() if cwd is not None else proj,
            env=env,
            stdout=Path(stdout),
            stderr=Path(stderr),
            timeout=timeout,
            cpu=self.cpu if single_thread else None,
            taskset_bin=self.taskset_bin,
        )

    def open_verifier_session(
        self,
        project: Path,
        *,
        stderr_path: Path,
        timeout: float = 900.0,
    ) -> VerifierSession:
        proj = Path(project).resolve()
        home = resolve_lean_home(proj, self.lean_home)
        bin_path = self._ensure_verifier_binary(proj, home, timeout=timeout)
        env = self._base_env(home, ())
        try:
            avail = max(1, min(16, len(os.sched_getaffinity(0))))
        except (AttributeError, OSError):
            avail = max(1, min(16, os.cpu_count() or 1))
        env["LEAN_NUM_THREADS"] = str(avail)
        return VerifierSession(
            [str(bin_path), "serve"],
            cwd=proj,
            env=env,
            stderr_path=stderr_path,
            default_timeout=timeout,
        )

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
    ) -> RunResult:
        if isolated:
            raise ValueError("isolated=True requires InboxEvalRunner (--inbox)")
        del rw_lake
        proj = Path(project).resolve()
        home = resolve_lean_home(proj, self.lean_home)
        lake_bin = home / "bin" / "lake"
        env = self._base_env(home, ())
        eff_cpus: int | list[int] | None = self.cpu
        if allow_multi_cpu or (jobs is not None and jobs > 1):
            eff_jobs = max(1, int(jobs)) if jobs is not None else 2
            env["LEAN_NUM_THREADS"] = str(eff_jobs)
            try:
                allowed = sorted(os.sched_getaffinity(0))
                eff_cpus = allowed[:eff_jobs] if len(allowed) >= eff_jobs else None
            except (AttributeError, OSError):
                eff_cpus = None
        argv = [str(lake_bin), *(str(a) for a in lake_args)]
        return _execute_measured(
            argv,
            cwd=proj,
            env=env,
            stdout=Path(stdout),
            stderr=Path(stderr),
            timeout=timeout,
            cpu=eff_cpus,
            taskset_bin=self.taskset_bin,
            sample_memory=sample_memory,
        )


class InboxEvalRunner(_BaseVerifierRunner):
    """Apptainer inbox runner with explicit trust-boundary modes.

    Callers choose isolation per invocation:
      - `isolated=True`: untrusted candidate build/frontend (`--containall --cleanenv
        --net --network none`). `cwd` must be the project root; when `rw_lake=False`,
        the project and `.lake/` stay read-only and only explicit `rw_binds` are writable.
      - `isolated=False`: trusted core-only compiled verifier (`loadExts := false`)
        writing evaluator JSON reports to the host output directory.
    """

    def __init__(
        self,
        inbox: Path | str,
        *,
        lean_home: Path | str,
        pin_cpu: bool = True,
        cpu: int | None = None,
        taskset_bin: str | None = None,
        verifier_cache_dir: Path | str | None = None,
    ) -> None:
        self.inbox = Path(inbox).resolve()
        self.lean_home = Path(lean_home).resolve()
        self.pin_cpu = pin_cpu
        self.cpu = _select_cpu(cpu, pin_cpu)
        self.taskset_bin = taskset_bin if taskset_bin is not None else shutil.which("taskset")
        self.verifier_cache_dir = (
            Path(verifier_cache_dir).resolve() if verifier_cache_dir is not None else default_verifier_cache_dir()
        )

    def _build_inbox_env(
        self,
        *,
        isolated: bool,
        rw_lake: bool,
        ro_binds: Sequence[Path],
        rw_binds: Sequence[Path] = (),
    ) -> dict[str, str]:
        env = os.environ.copy()
        if isolated:
            env = scrub_container_env(env)
        for key in ("INBOX_RW_DIR", "INBOX_RW_BINDS", "INBOX_OUT_DIR", "INBOX_RO", "INBOX_BIND"):
            env.pop(key, None)
        env["LEAN_HOME"] = str(self.lean_home)
        env["LEAN_NUM_THREADS"] = "1"
        env["INBOX_RW_LAKE"] = "1" if rw_lake else "0"
        if ro_binds:
            unique = list(dict.fromkeys(str(Path(p).resolve()) for p in ro_binds if Path(p).exists()))
            if unique:
                env["INBOX_RO"] = "\n".join(unique)
        if rw_binds:
            unique_rw = list(dict.fromkeys(str(Path(p).resolve()) for p in rw_binds))
            if unique_rw:
                env["INBOX_RW_BINDS"] = "\n".join(unique_rw)
                env["INBOX_OUT_DIR"] = unique_rw[0]
        return env

    def _exec_in_inbox(
        self,
        project: Path,
        executable: Path,
        exe_args: Sequence[str | Path],
        *,
        lean_paths: Sequence[Path],
        cwd: Path | None,
        stdout: Path,
        stderr: Path,
        timeout: float,
        isolated: bool,
        ro_binds: Sequence[Path],
        rw_binds: Sequence[Path] = (),
        rw_lake: bool,
        allow_multi_cpu: bool = False,
        lean_num_threads: int = 1,
    ) -> RunResult:
        proj = Path(project).resolve()
        work_dir = Path(cwd).resolve() if cwd is not None else proj
        if isolated and work_dir != proj:
            raise ValueError(
                f"isolated inbox run must use project root as cwd ({proj}), got {work_dir}"
            )
        lake_dir = proj / ".lake"
        rw_resolved = [Path(p).resolve() for p in rw_binds]
        extra_ro: list[Path] = list(ro_binds)
        for lp in lean_paths:
            resolved = Path(lp).resolve()
            if isolated and rw_lake and resolved.is_relative_to(lake_dir):
                continue
            if isolated and any(resolved == rw or resolved.is_relative_to(rw) for rw in rw_resolved):
                continue
            extra_ro.append(resolved)
        env = self._build_inbox_env(
            isolated=isolated, rw_lake=rw_lake, ro_binds=extra_ro, rw_binds=rw_resolved
        )
        eff_threads = max(1, int(lean_num_threads))
        env["LEAN_NUM_THREADS"] = str(eff_threads)
        path_str = os.pathsep.join(str(Path(p).resolve()) for p in lean_paths)
        inner_env = [
            "env",
            f"LEAN_SYSROOT={self.lean_home}",
            f"LD_LIBRARY_PATH={self.lean_home / 'lib' / 'lean'}:{self.lean_home / 'lib'}",
            f"LEAN_NUM_THREADS={eff_threads}",
            "LEAN_IMPORT_WORKERS=1",
            "OMP_NUM_THREADS=1",
            "OPENBLAS_NUM_THREADS=1",
        ]
        if path_str:
            inner_env.extend(
                [
                    f"LEAN_PATH={path_str}",
                    f"LEAN_EVAL_PATH={path_str}",
                    f"PORTENV_PATH={path_str}",
                ]
            )
        flags = ["--isolated"] if isolated else []
        argv = [
            str(self.inbox),
            *flags,
            str(work_dir),
            *inner_env,
            str(executable),
            *(str(a) for a in exe_args),
        ]
        return _execute_measured(
            argv,
            cwd=work_dir,
            env=env,
            stdout=Path(stdout),
            stderr=Path(stderr),
            timeout=timeout,
            cpu=None if allow_multi_cpu else self.cpu,
            taskset_bin=self.taskset_bin,
        )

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
    ) -> RunResult:
        return self._exec_in_inbox(
            project,
            self.lean_home / "bin" / "lean",
            lean_args,
            lean_paths=lean_paths,
            cwd=cwd,
            stdout=stdout,
            stderr=stderr,
            timeout=timeout,
            isolated=isolated,
            ro_binds=ro_binds,
            rw_binds=rw_binds,
            rw_lake=rw_lake,
            allow_multi_cpu=allow_multi_cpu,
        )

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
    ) -> RunResult:
        proj = Path(project).resolve()
        bin_path = self._ensure_verifier_binary(proj, self.lean_home, timeout=timeout)
        binds = [bin_path.parent, *ro_binds]
        single_thread = subcommand == "per-decl"
        if single_thread:
            avail = 1
        else:
            try:
                avail = max(1, min(16, len(os.sched_getaffinity(0))))
            except (AttributeError, OSError):
                avail = max(1, min(16, os.cpu_count() or 1))
        return self._exec_in_inbox(
            proj,
            bin_path,
            [subcommand, *args],
            lean_paths=lean_paths,
            cwd=cwd,
            stdout=stdout,
            stderr=stderr,
            timeout=timeout,
            isolated=isolated,
            ro_binds=binds,
            rw_binds=rw_binds,
            rw_lake=rw_lake,
            allow_multi_cpu=not single_thread,
            lean_num_threads=avail,
        )

    def open_verifier_session(
        self,
        project: Path,
        *,
        stderr_path: Path,
        timeout: float = 900.0,
    ) -> VerifierSession:
        proj = Path(project).resolve()
        bin_path = self._ensure_verifier_binary(proj, self.lean_home, timeout=timeout)
        env = self._build_inbox_env(isolated=False, rw_lake=False, ro_binds=(bin_path.parent,))
        try:
            avail = max(1, min(16, len(os.sched_getaffinity(0))))
        except (AttributeError, OSError):
            avail = max(1, min(16, os.cpu_count() or 1))
        env["LEAN_NUM_THREADS"] = str(avail)
        argv = [
            str(self.inbox),
            str(proj),
            "env",
            f"LEAN_SYSROOT={self.lean_home}",
            f"LD_LIBRARY_PATH={self.lean_home / 'lib' / 'lean'}:{self.lean_home / 'lib'}",
            f"LEAN_NUM_THREADS={avail}",
            "LEAN_IMPORT_WORKERS=1",
            "OMP_NUM_THREADS=1",
            "OPENBLAS_NUM_THREADS=1",
            str(bin_path),
            "serve",
        ]
        return VerifierSession(
            argv,
            cwd=proj,
            env=env,
            stderr_path=stderr_path,
            default_timeout=timeout,
        )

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
    ) -> RunResult:
        work_dir = Path(project).resolve()
        eff_jobs = max(1, int(jobs)) if jobs is not None else (2 if allow_multi_cpu else 1)
        env = self._build_inbox_env(isolated=isolated, rw_lake=rw_lake, ro_binds=())
        env["LEAN_NUM_THREADS"] = str(eff_jobs)
        eff_cpus: int | list[int] | None = self.cpu
        if allow_multi_cpu or (jobs is not None and jobs > 1):
            try:
                allowed = sorted(os.sched_getaffinity(0))
                eff_cpus = allowed[:eff_jobs] if len(allowed) >= eff_jobs else None
            except (AttributeError, OSError):
                eff_cpus = None
        flags = ["--isolated"] if isolated else []
        argv = [
            str(self.inbox),
            *flags,
            str(work_dir),
            "env",
            f"LEAN_NUM_THREADS={eff_jobs}",
            "LEAN_IMPORT_WORKERS=1",
            str(self.lean_home / "bin" / "lake"),
            *(str(a) for a in lake_args),
        ]
        return _execute_measured(
            argv,
            cwd=work_dir,
            env=env,
            stdout=Path(stdout),
            stderr=Path(stderr),
            timeout=timeout,
            cpu=eff_cpus,
            taskset_bin=self.taskset_bin,
            sample_memory=sample_memory,
        )


__all__ = [
    "EvalRunner",
    "FileLock",
    "InboxEvalRunner",
    "LocalEvalRunner",
    "RunResult",
    "VERIFIER_BIN_NAME",
    "VERIFIER_PACKAGE_DIR",
    "VERIFIER_SOURCE_DIR",
    "_BaseVerifierRunner",
    "_execute_measured",
    "_select_cpu",
    "_sync_verifier_sources",
    "_toolchain_cache_slug",
    "default_verifier_cache_dir",
    "machine_info",
    "resolve_lean_home",
    "resolve_project_lean_options",
    "verifier_source_hash",
]
