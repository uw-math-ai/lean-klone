"""Refcounted workspace LRU pool of `LeanLspSession` instances.

Extracted from `custodian.py` to keep process-pool lifecycle management concise and
independently navigable while preserving backwards-compatible re-exports in `custodian.py`.
"""

from __future__ import annotations

from collections import OrderedDict
import contextlib
from dataclasses import dataclass, field
import threading
import time
from typing import TYPE_CHECKING, Any, Callable, Sequence

from .lsp import LeanLspSession
from .store import ApiError

if TYPE_CHECKING:
    from .custodian import WorkspaceCustodian


@dataclass
class _LspEntry:
    workspace_id: str
    session: LeanLspSession
    op_lock: threading.Lock = field(default_factory=threading.Lock)
    in_use: int = 0
    evicted: bool = False
    force_killed: bool = False
    last_used_mono: float = field(default_factory=time.monotonic)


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

    def active_pids(self) -> list[int]:
        """Return root PIDs of all currently alive warm LSP sessions (non-blocking)."""
        with self._cond:
            sessions = [e.session for e in self._entries.values()]
        pids: list[int] = []
        for sess in sessions:
            if sess.is_alive():
                pid = getattr(sess, "pid", None)
                if isinstance(pid, int) and pid > 0:
                    pids.append(pid)
        return pids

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
        except TimeoutError:
            if not entry.session.is_alive() or getattr(entry.session, "needs_recycle", False):
                broken = True
            raise
        except BaseException as exc:
            if (
                not entry.session.is_alive()
                or getattr(entry.session, "needs_recycle", False)
                or isinstance(getattr(exc, "__cause__", None), RuntimeError)
            ):
                broken = True
            raise
        finally:
            close_now: LeanLspSession | None = None
            with self._cond:
                entry.in_use -= 1
                entry.last_used_mono = time.monotonic()
                if broken or not entry.session.is_alive():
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

    def evict(self, ws_id: str, *, only_if_idle: bool = False, force_kill: bool = False) -> bool:
        close_now: LeanLspSession | None = None
        kill_now: LeanLspSession | None = None
        did_force_kill = False
        with self._cond:
            if ws_id in self._spawning_ws and not only_if_idle:
                self._evicted_while_spawning.add(ws_id)
            entry = self._entries.get(ws_id)
            if entry is None:
                return ws_id in self._spawning_ws and not only_if_idle
            if only_if_idle and entry.in_use > 0:
                return False
            was_evicted = entry.evicted
            entry.evicted = True
            if not was_evicted:
                self.evictions += 1
            if entry.in_use == 0:
                self._entries.pop(ws_id, None)
                close_now = entry.session
            elif force_kill and not entry.force_killed:
                entry.force_killed = True
                kill_now = entry.session
                did_force_kill = True
            self._cond.notify_all()
        if close_now is not None:
            with contextlib.suppress(Exception):
                close_now.close()
        elif kill_now is not None:
            with contextlib.suppress(Exception):
                kill_now.force_kill()
        return (not was_evicted) or did_force_kill

    def close_idle_files_older_than(self, max_idle_s: float, *, now: float | None = None) -> int:
        """Close idle open files in idle (`in_use == 0`) warm LSP sessions without closing the sessions."""
        if max_idle_s <= 0:
            return 0
        with self._cond:
            ws_ids = list(self._entries.keys())
        total_closed = 0
        for ws_id in ws_ids:
            with self._cond:
                entry = self._entries.get(ws_id)
                if entry is None or entry.evicted or entry.in_use > 0 or not entry.session.is_alive():
                    continue
                entry.in_use += 1
            failed = False
            try:
                with entry.op_lock:
                    total_closed += len(entry.session.close_idle_files(max_idle_s, now=now))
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
        return total_closed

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
