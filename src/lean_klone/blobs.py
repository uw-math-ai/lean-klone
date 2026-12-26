"""Content-addressed sync blob store, request/build tracer, and structured API errors.

Extracted from `store.py` to keep `BlobStore` (with reference-counted TOCTOU pinning and
age/size pruning), `TraceRecorder`, and `ApiError` in a focused stdlib-only module.
"""

from __future__ import annotations

import base64
import contextlib
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import stat
import threading
import time
from typing import Any, Callable, Iterable, Iterator, Mapping
import uuid

from .validation import ValidationError


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def classify_error_blame(status: int, code: str) -> str:
    """Assign structured boundary blame for API errors."""
    if code == "capacity_advisory":
        return "capacity_advisory"
    if code in ("unknown_layer", "unknown_toolchain", "untrusted_layer_for_materialize", "non_hermetic_path_dependency"):
        return "layer_contract"
    if status in (400, 403, 409) and code not in ("workspace_busy",):
        return "client_contract"
    return "host_fault"


class ApiError(Exception):
    """Structured HTTP API error with explicit retryability and boundary blame."""

    def __init__(
        self,
        status: int,
        code: str,
        message: str,
        *,
        retryable: bool = False,
        details: Mapping[str, Any] | None = None,
        blame: str | None = None,
    ) -> None:
        super().__init__(message)
        self.status = status
        self.code = code
        self.message = message
        self.retryable = retryable
        self.details = dict(details or {})
        self.blame = blame or classify_error_blame(status, code)

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": False,
            "error": {
                "code": self.code,
                "blame": self.blame,
                "retryable": self.retryable,
                "message": self.message,
                "details": self.details,
            },
        }


class BlobStore:
    """Content-addressed on-disk blob store for bounded chunked syncs (`POST /v1/blobs`)."""

    def __init__(self, root_dir: Path) -> None:
        self.root_dir = root_dir
        self.root_dir.mkdir(parents=True, exist_ok=True)
        self._lock = threading.RLock()
        self._pinned: dict[str, int] = {}

    @staticmethod
    def _touch_path(path: Path) -> None:
        with contextlib.suppress(OSError):
            os.utime(path, None)

    @contextlib.contextmanager
    def pin_blobs(self, shas: Iterable[str]) -> Iterator[None]:
        """Pin blob digests against concurrent `prune()` deletion for the duration of an operation."""
        keys = sorted({str(s).lower() for s in shas if s})
        if not keys:
            yield
            return
        with self._lock:
            for key in keys:
                self._pinned[key] = self._pinned.get(key, 0) + 1
        try:
            yield
        finally:
            with self._lock:
                for key in keys:
                    cur = self._pinned.get(key, 0)
                    if cur <= 1:
                        self._pinned.pop(key, None)
                    else:
                        self._pinned[key] = cur - 1

    def path_for(self, sha256_hex: str) -> Path:
        return self.root_dir / sha256_hex[:2] / sha256_hex

    def has_blob(self, sha256_hex: str) -> bool:
        return self.path_for(sha256_hex).is_file()

    def touch_blob(self, sha256_hex: str) -> None:
        p = self.path_for(sha256_hex)
        with self._lock:
            if p.is_file():
                self._touch_path(p)

    def read_blob(self, sha256_hex: str) -> bytes | None:
        p = self.path_for(sha256_hex)
        if not p.is_file():
            return None
        try:
            data = p.read_bytes()
        except OSError:
            return None
        with self._lock:
            if p.is_file():
                self._touch_path(p)
        return data

    def store_base64_blobs(
        self,
        blobs: Mapping[str, str],
        *,
        on_blob: Callable[[str, bytes], None] | None = None,
    ) -> tuple[int, int]:
        """Validate digests and atomically stage base64 blobs; returns `(stored_count, total_bytes)`."""
        if not isinstance(blobs, Mapping):
            raise ApiError(400, "invalid_request", "blobs must be a JSON object mapping sha256 -> base64")
        stored = 0
        total_bytes = 0
        for sha, b64_payload in blobs.items():
            key = str(sha).lower()
            if len(key) != 64 or any(c not in "0123456789abcdef" for c in key):
                raise ApiError(400, "invalid_request", f"invalid blob sha256: {sha!r}")
            try:
                raw = base64.b64decode(str(b64_payload).encode("ascii"), validate=True)
            except Exception as exc:
                raise ApiError(400, "invalid_request", f"invalid base64 blob for {sha!r}") from exc
            if sha256_bytes(raw) != key:
                raise ApiError(400, "invalid_request", f"blob content digest mismatch for {sha!r}")
            dst = self.path_for(key)
            with self._lock:
                exists = dst.is_file()
                if exists:
                    self._touch_path(dst)
            if not exists:
                dst.parent.mkdir(parents=True, exist_ok=True)
                tmp = dst.parent / f".tmp-{uuid.uuid4().hex[:8]}"
                try:
                    tmp.write_bytes(raw)
                    with self._lock:
                        os.replace(tmp, dst)
                finally:
                    tmp.unlink(missing_ok=True)
            if on_blob is not None:
                on_blob(key, raw)
            stored += 1
            total_bytes += len(raw)
        return stored, total_bytes

    def prune(
        self,
        *,
        max_age_s: float | None = None,
        max_bytes: int | None = None,
        now: float | None = None,
    ) -> tuple[int, int]:
        """Prune blobs older than `max_age_s` and oldest-first above `max_bytes`.

        Returns `(removed_files, freed_bytes)`. Skips dot-prefixed temp files and
        any digest actively pinned via `pin_blobs(...)` so in-flight syncs/uploads
        are never raced by eviction.
        """
        if max_age_s is not None and max_age_s < 0:
            raise ValidationError("max_age_s must be non-negative")
        if max_bytes is not None and max_bytes < 0:
            raise ValidationError("max_bytes must be non-negative")
        if max_age_s is None and max_bytes is None:
            return 0, 0
        if not self.root_dir.is_dir():
            return 0, 0

        eff_now = time.time() if now is None else float(now)
        entries: list[tuple[float, int, str, Path]] = []
        for bucket in self.root_dir.iterdir():
            if not bucket.is_dir() or bucket.name.startswith("."):
                continue
            try:
                children = list(bucket.iterdir())
            except OSError:
                continue
            for entry in children:
                if entry.name.startswith("."):
                    continue
                try:
                    st = entry.stat()
                except OSError:
                    continue
                if not stat.S_ISREG(st.st_mode):
                    continue
                entries.append((st.st_mtime, st.st_size, entry.name.lower(), entry))

        removed_files = 0
        freed_bytes = 0
        survivors: list[tuple[float, int, str, Path]] = []

        if max_age_s is not None:
            for mtime, size, sha, path in entries:
                if (eff_now - mtime) >= max_age_s:
                    with self._lock:
                        if self._pinned.get(sha, 0) > 0:
                            survivors.append((mtime, size, sha, path))
                            continue
                        try:
                            cur_st = path.stat()
                        except FileNotFoundError:
                            continue
                        except OSError:
                            survivors.append((mtime, size, sha, path))
                            continue
                        if (eff_now - cur_st.st_mtime) < max_age_s:
                            survivors.append((cur_st.st_mtime, cur_st.st_size, sha, path))
                            continue
                        try:
                            path.unlink()
                            removed_files += 1
                            freed_bytes += cur_st.st_size
                        except FileNotFoundError:
                            pass
                        except OSError:
                            survivors.append((cur_st.st_mtime, cur_st.st_size, sha, path))
                else:
                    survivors.append((mtime, size, sha, path))
        else:
            survivors = entries

        if max_bytes is not None:
            total_bytes = sum(size for _, size, _, _ in survivors)
            if total_bytes > max_bytes:
                survivors.sort(key=lambda item: (item[0], str(item[3])))
                for _mtime, size, sha, path in survivors:
                    if total_bytes <= max_bytes:
                        break
                    with self._lock:
                        if self._pinned.get(sha, 0) > 0:
                            continue
                        try:
                            path.unlink()
                            removed_files += 1
                            freed_bytes += size
                            total_bytes -= size
                        except FileNotFoundError:
                            total_bytes -= size
                        except OSError:
                            continue

        return removed_files, freed_bytes


class TraceRecorder:
    """Thread-safe JSONL request/build trace and content-addressed blob recorder."""

    def __init__(self, trace_jsonl: Path | None, blob_dir: Path | None, started_mono: float) -> None:
        self._trace_path = trace_jsonl
        self._blob_dir = blob_dir
        self._started_mono = started_mono
        self._lock = threading.Lock()
        if self._trace_path is not None:
            self._trace_path.parent.mkdir(parents=True, exist_ok=True)
        if self._blob_dir is not None:
            self._blob_dir.mkdir(parents=True, exist_ok=True)

    @property
    def enabled(self) -> bool:
        return self._trace_path is not None

    def save_blob(self, sha256_hex: str, raw: bytes) -> None:
        if self._blob_dir is None:
            return
        bucket = self._blob_dir / sha256_hex[:2]
        dst = bucket / sha256_hex
        if dst.is_file():
            return
        bucket.mkdir(parents=True, exist_ok=True)
        tmp = bucket / f".tmp-{uuid.uuid4().hex[:8]}"
        try:
            tmp.write_bytes(raw)
            tmp.replace(dst)
        finally:
            tmp.unlink(missing_ok=True)

    def record(self, event: Mapping[str, Any]) -> None:
        if self._trace_path is None:
            return
        row = {
            "t_s": round(time.monotonic() - self._started_mono, 4),
            "ts_utc": utc_now(),
            **event,
        }
        line = json.dumps(row, ensure_ascii=False, separators=(",", ":")) + "\n"
        with self._lock:
            with self._trace_path.open("a", encoding="utf-8") as stream:
                stream.write(line)
