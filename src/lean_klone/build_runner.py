"""Asynchronous isolated build runner and queue execution for `CompileServerEngine`.

Extracted from `server.py` so build submission, log-bounded execution, cancellation,
and worker-loop coordination live in a cohesive module while `CompileServerEngine`
keeps thin backwards-compatible delegating methods.
"""

from __future__ import annotations

import contextlib
import os
import signal
import subprocess
import threading
import time
from typing import Any, Sequence
import uuid

from .custodian import (
    BuildJobInfo,
    WorkspaceCustodian,
    _BuildRecord,
    classify_worker_failure,
    validate_workspace_relpath,
)
from .lsp import WATCHED_FILE_CHANGED
from .runtime import Runner
from .soundness import purge_reverse_import_closure_locked
from .store import ApiError, utc_now
from .validation import ValidationError, validate_build_target

MAX_BUILD_LOG_BYTES = 64 * 1024 * 1024
_ALLOWED_BUILD_BINARIES = frozenset({"lake", "lean"})


def _is_lake_build_argv(argv: Sequence[str]) -> bool:
    return bool(argv) and argv[0] == "lake" and "build" in argv[1:]


def _build_num_threads(argv: Sequence[str], cpu_slice: Sequence[int]) -> int:
    """Bound per-worker Lean threads within the build CPU slice (`lake` has no `-j` flag)."""
    n = max(1, len(cpu_slice))
    if _is_lake_build_argv(argv):
        return min(2, n) if n > 1 else 1
    return n


class BuildRunner:
    """Manages build submission, log retrieval, cancellation, and worker-loop execution."""

    def __init__(self, engine: Any) -> None:
        self._engine = engine

    def cancel_workspace_builds(self, workspace_id: str, *, reason: str) -> list[str]:
        active_id, queued_ids = self._engine._scheduler.workspace_build_ids(workspace_id)
        cancelled: list[str] = []
        for bid in (*queued_ids, *([active_id] if active_id is not None else [])):
            with contextlib.suppress(ApiError):
                self.cancel_build(bid, reason=reason)
                cancelled.append(bid)
        return cancelled

    def prune_old_builds_locked(self) -> None:
        builds = self._engine._builds
        while len(builds) > self._engine.config.max_retained_builds:
            victim_id = next(
                (bid for bid, b in builds.items() if b.state in ("succeeded", "failed", "cancelled")),
                None,
            )
            if victim_id is None:
                break
            builds.pop(victim_id).log_path.unlink(missing_ok=True)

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
        eng = self._engine
        eng._require_not_draining()
        eng._require_scratch_headroom()
        eng._touch_activity()
        rec = eng._require_workspace(workspace_id)

        eff_timeout = eng.config.default_build_timeout_s if timeout_s is None else float(timeout_s)
        if eff_timeout <= 0:
            raise ApiError(400, "invalid_request", "timeout_s must be positive")

        inv_files: list[str] = []
        if invalidate_dependents_of is not None:
            if isinstance(invalidate_dependents_of, (str, bytes)) or not isinstance(invalidate_dependents_of, Sequence):
                raise ApiError(400, "invalid_request", "invalidate_dependents_of must be a list of workspace-relative paths")
            inv_files = [validate_workspace_relpath(f) for f in invalidate_dependents_of]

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
            self.cancel_workspace_builds(workspace_id, reason="superseded")

        if inv_files:
            with rec.fs_lock, eng._scheduler.acquire_non_build_access(
                workspace_id, wait_s=eng.config.default_busy_wait_s
            ):
                closure, _ = purge_reverse_import_closure_locked(rec, inv_files, lsp_pool=eng._lsp_pool)
            if argv is None and closure["affected_modules"]:
                merged: list[str] = list(norm_targets)
                seen_targets = set(merged)
                for mod in closure["affected_modules"]:
                    try:
                        val_mod = validate_build_target(mod)
                    except ValidationError as exc:
                        raise ApiError(400, "invalid_request", str(exc)) from exc
                    if val_mod not in seen_targets:
                        seen_targets.add(val_mod)
                        merged.append(val_mod)
                norm_targets = tuple(merged)
                base_cmd = ["lake", "--old", "build", "--no-ansi"] if old else ["lake", "build", "--no-ansi"]
                cmd = tuple([*base_cmd, *norm_targets])

        build_id = f"b-{uuid.uuid4().hex[:12]}"
        log_path = eng.builds_dir / f"{build_id}.log"
        log_path.touch()
        job = _BuildRecord(
            build_id=build_id, workspace_id=rec.workspace_id, targets=norm_targets,
            argv=cmd, log_path=log_path, timeout_s=eff_timeout, old=old,
        )
        with eng._guard:
            eng._builds[build_id] = job
            self.prune_old_builds_locked()
        try:
            eng._scheduler.enqueue(rec.workspace_id, build_id)
        except ApiError:
            with eng._guard:
                eng._builds.pop(build_id, None)
            log_path.unlink(missing_ok=True)
            raise
        return job.info()

    def get_build(self, build_id: str, *, log_offset: int = 0, max_log_bytes: int = 65536) -> dict[str, Any]:
        with self._engine._guard:
            job = self._engine._builds.get(build_id)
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
        eng = self._engine
        with eng._guard:
            job = eng._builds.get(build_id)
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
                    eng._scheduler.remove_queued(job.workspace_id, build_id)
                    job.state = "cancelled" if reason in ("cancelled", "superseded", "superseded_by_sync") else "failed"
                    job.finished_utc = utc_now()
                    job.finished_mono = time.monotonic()
                else:
                    proc_to_kill = job.proc
        if not already_terminal and proc_to_kill is not None:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(proc_to_kill.pid, signal.SIGKILL)
        return job.info()

    def worker_loop(self, slot_idx: int, cpu_slice: tuple[int, ...]) -> None:
        _ = slot_idx
        eng = self._engine
        while not eng._stop_event.is_set():
            item = eng._scheduler.pop_next(timeout=0.5)
            if item is None:
                continue
            ws_id, build_id = item
            try:
                with eng._guard:
                    job = eng._builds.get(build_id)
                    rec = eng._workspaces.get(ws_id)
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
                self.execute_build(job, rec, cpu_slice)
            finally:
                eng._scheduler.mark_finished(ws_id, build_id)

    def execute_build(self, job: _BuildRecord, rec: WorkspaceCustodian, cpu_slice: tuple[int, ...]) -> None:
        eng = self._engine
        lean_home = eng.get_toolchain_path(rec.layer.toolchain)
        exec_argv = list(job.argv)
        lean_threads = _build_num_threads(exec_argv, cpu_slice)
        max_log_bytes = eng._max_build_log_bytes if eng._max_build_log_bytes is not None else MAX_BUILD_LOG_BYTES
        extra_env = {"LEAN_HOME": str(lean_home), "LEAN_NUM_THREADS": str(lean_threads), "TZ": "UTC"}
        with job.log_path.open("ab") as log_stream:
            header = f"$ {' '.join(exec_argv)}\n".encode("utf-8")
            log_stream.write(header)
            log_stream.flush()
            if eng.config.inbox is not None:
                runner = Runner(eng.config.inbox, default_timeout=int(job.timeout_s))
                proc = runner.popen(
                    rec.path, subprocess.PIPE, *exec_argv,
                    isolated=eng.config.isolated, rw_lake=True, extra_env=extra_env, cpus=cpu_slice,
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
            oom_before = eng._current_oom_kills()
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
            oom_delta = max(0, eng._current_oom_kills() - oom_before)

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
                with eng._guard:
                    eng._worker_oom_kills_total += 1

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
            eng._lsp_pool.notify_if_warm(rec.workspace_id, lean_files, close_open_files=True)
        if eng._tracer.enabled:
            binfo = job.info()
            eng._tracer.record(
                {
                    "kind": "build_completed", "workspace_id": binfo.workspace_id, "build_id": binfo.build_id,
                    "state": binfo.state, "exit_code": binfo.exit_code, "reason": binfo.reason,
                    "targets": list(binfo.targets), "elapsed_ms": round(binfo.elapsed_s * 1000.0, 2),
                }
            )
