"""Process FD/VMA probes and rotating JSONL heartbeat metrics writer for the compile server."""

from __future__ import annotations

import contextlib
import json
import math
import os
from pathlib import Path
import threading
import time
from typing import Any, Callable, Sequence

from .custodian import ServerHealth
from .runtime import read_process_tree_max_vmas
from .store import utc_now
from .validation import ValidationError, validate_positive_int


def read_open_fd_count() -> int | None:
    """Count open file descriptors for the current process from `/proc/self/fd`, or return None."""
    try:
        return len(os.listdir("/proc/self/fd"))
    except OSError:
        return None


def peak_process_tree_vmas(pids: Sequence[int]) -> int | None:
    """Return peak `/proc/<pid>/maps` VMA count across root PIDs and their descendants, or None."""
    peak: int | None = None
    for pid in pids:
        vmas = read_process_tree_max_vmas(pid)
        if vmas is not None and (peak is None or vmas > peak):
            peak = vmas
    return peak


def validate_metrics_config(interval_s: float, max_bytes: int) -> None:
    """Validate heartbeat interval and rotation byte cap."""
    if isinstance(interval_s, bool) or not math.isfinite(interval_s) or interval_s <= 0:
        raise ValidationError("metrics_interval_s must be positive")
    validate_positive_int(max_bytes, "metrics_max_bytes")


def build_heartbeat_row(health: ServerHealth) -> dict[str, Any]:
    """Build one compact JSONL health snapshot record."""
    host_limits = health.host_limits
    return {
        "ts_utc": utc_now(),
        "uptime_s": round(health.uptime_s, 3),
        "state": health.state,
        "workspaces": health.workspaces,
        "warm_lsp_sessions": health.warm_lsp_sessions,
        "busy_lsp_sessions": health.busy_lsp_sessions,
        "in_flight_checks": health.in_flight_checks,
        "queued_checks": health.queued_checks,
        "active_builds": health.active_builds,
        "queued_builds": health.queued_builds,
        "pss_gb": round(health.pss_gb, 3),
        "load_1m": None if health.load_1m is None else round(health.load_1m, 2),
        "open_fds": health.open_fds,
        "peak_child_vmas": health.peak_child_vmas,
        "cgroup_pids_current": host_limits.get("cgroup_pids_current"),
        "cgroup_pids_max": host_limits.get("cgroup_pids_max"),
        "cgroup_oom_kills": host_limits.get("cgroup_oom_kills"),
        "scratch_free_bytes": health.scratch_free_bytes,
        "lsp_crashes": health.lsp_crashes,
        "lsp_evictions": health.lsp_evictions,
        "mounted_layers": list(health.mounted_layers),
    }


class MetricsHeartbeatWriter:
    """Thread-safe rotating JSONL heartbeat writer (single `.1` backup capped at `max_bytes`)."""

    def __init__(
        self,
        path: Path | None,
        *,
        interval_s: float,
        max_bytes: int,
        started_mono: float,
    ) -> None:
        self.path = Path(path) if path is not None else None
        self.interval_s = interval_s
        self.max_bytes = max_bytes
        self._lock = threading.Lock()
        self.last_emit_mono = started_mono

    @property
    def enabled(self) -> bool:
        return self.path is not None

    def should_emit(self, now: float) -> bool:
        return self.path is not None and (now - self.last_emit_mono) >= self.interval_s

    def emit_if_due(self, now: float, health_fn: Callable[[], ServerHealth]) -> bool:
        if not self.should_emit(now):
            return False
        self.emit(health_fn(), now=now)
        return True

    def emit(self, health: ServerHealth, *, now: float | None = None) -> None:
        """Append one compact JSONL health snapshot, rotating to `<name>.1` above `max_bytes`."""
        if self.path is None:
            return
        payload = (json.dumps(build_heartbeat_row(health), separators=(",", ":"), ensure_ascii=False) + "\n").encode(
            "utf-8"
        )
        stamp = time.monotonic() if now is None else now
        with self._lock:
            self.last_emit_mono = stamp
            with contextlib.suppress(OSError):
                self.path.parent.mkdir(parents=True, exist_ok=True)
                try:
                    cur_size = self.path.stat().st_size
                except OSError:
                    cur_size = 0
                if cur_size > 0 and (cur_size >= self.max_bytes or cur_size + len(payload) > self.max_bytes):
                    rotated = self.path.with_name(f"{self.path.name}.1")
                    self.path.replace(rotated)
                with self.path.open("ab") as fh:
                    fh.write(payload)
