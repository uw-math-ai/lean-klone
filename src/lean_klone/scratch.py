"""Fast node-local scratch copy primitives and atomic file publishing.

Core Klone scratch primitives:
  - Hardlink immutable sources & `.lake/packages`, reflink `.lake/build` & `.lake/config`
  - Hardlink-safe file replacement (`replace_file`)
  - Atomic staging on GPFS without per-row fsync stalls (`atomic_publish_file`)
"""

from __future__ import annotations

import contextlib
import errno
import fcntl
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any

LAKE_BUILD_REL = Path(".lake/build")
LAKE_LIB_REL = LAKE_BUILD_REL / "lib/lean"
SERVER_LOCK_NAME = ".server.lock"


def _cleanup_partial_dest(dst: Path) -> None:
    if dst.is_symlink() or dst.is_file():
        dst.unlink(missing_ok=True)
    elif dst.is_dir():
        shutil.rmtree(dst, ignore_errors=True)


def _check_cp_fatal_error(res: subprocess.CompletedProcess[bytes], dst: Path) -> None:
    stderr = res.stderr.decode("utf-8", errors="replace").lower()
    if "no space left on device" in stderr:
        raise OSError(errno.ENOSPC, f"no space left on device while copying to {dst}: {stderr.strip()}")


def _copy_fallback(src: Path, dst: Path) -> None:
    if src.is_dir() and not src.is_symlink():
        shutil.copytree(src, dst, symlinks=True)
    else:
        shutil.copy2(src, dst, follow_symlinks=False)


def _link_or_copy(src: str, dst: str) -> str:
    try:
        os.link(src, dst)
        return dst
    except OSError as exc:
        if exc.errno in (errno.EXDEV, errno.EPERM, errno.EOPNOTSUPP):
            return shutil.copy2(src, dst, follow_symlinks=False)
        raise


def _hardlink_copy(src: Path, dst: Path) -> None:
    if shutil.which("cp"):
        res = subprocess.run(["cp", "-al", str(src), str(dst)], capture_output=True)
        if res.returncode == 0:
            return
        _cleanup_partial_dest(dst)
        _check_cp_fatal_error(res, dst)
        stderr = res.stderr.decode("utf-8", errors="replace").lower()
        if "invalid cross-device link" in stderr or "cross-device link" in stderr:
            _copy_fallback(src, dst)
            return
    if src.is_dir() and not src.is_symlink():
        shutil.copytree(src, dst, copy_function=_link_or_copy, symlinks=True)
    else:
        _link_or_copy(str(src), str(dst))


def _reflink_copy(src: Path, dst: Path) -> None:
    if shutil.which("cp"):
        res = subprocess.run(["cp", "-a", "--reflink=auto", str(src), str(dst)], capture_output=True)
        if res.returncode == 0:
            return
        _cleanup_partial_dest(dst)
        _check_cp_fatal_error(res, dst)
    _copy_fallback(src, dst)


def replace_file(source: Path | str, destination: Path | str) -> None:
    """Break any existing hardlink at `destination` before writing new content."""
    dst = Path(destination)
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.unlink(missing_ok=True)
    shutil.copyfile(source, dst)


def atomic_publish_file(local: Path | str, destination: Path | str) -> Path:
    """Stage a file on destination's filesystem and atomically replace (avoids GPFS fsync storms)."""
    dst = Path(destination)
    dst.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=dst.parent, prefix=".staging-", delete=False) as tmp:
        stage = Path(tmp.name)
    try:
        shutil.copyfile(local, stage)
        stage.replace(dst)
    finally:
        stage.unlink(missing_ok=True)
    return dst


def acquire_server_dir_lock(work_root: Path | str) -> Any:
    """Acquire a non-blocking exclusive `flock` on `<work_root>/.server.lock`.

    Held for the lifetime of a compile server process so sibling servers booting on the
    same node can distinguish live work directories from orphaned ones left behind by
    preempted or killed jobs.
    """
    root = Path(work_root)
    root.mkdir(parents=True, exist_ok=True)
    lock_path = root / SERVER_LOCK_NAME
    fh = lock_path.open("a+", encoding="utf-8")
    try:
        fcntl.flock(fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        fh.close()
        raise
    try:
        fh.seek(0)
        fh.truncate()
        fh.write(f"pid={os.getpid()}\n")
        fh.flush()
    except OSError:
        pass
    return fh


def release_server_dir_lock(lock_fh: Any | None) -> None:
    """Release and close a lock handle returned by `acquire_server_dir_lock`."""
    if lock_fh is None:
        return
    with contextlib.suppress(OSError, ValueError):
        fcntl.flock(lock_fh.fileno(), fcntl.LOCK_UN)
    with contextlib.suppress(OSError, ValueError):
        lock_fh.close()


def sweep_dead_server_dirs(
    server_parent_dir: Path,
    *,
    exclude: Path | None = None,
    min_age_s: float = 60.0,
) -> list[Path]:
    """Delete orphaned sibling server directories whose `.server.lock` is unheld and older than `min_age_s`.

    Never touches unmanaged directories lacking `.server.lock`, symlinks, `exclude`, or
    directories whose `.server.lock` is currently held by a live process.
    """
    parent = Path(server_parent_dir)
    if not parent.is_dir():
        return []
    exclude_resolved = Path(exclude).resolve() if exclude is not None else None
    removed: list[Path] = []
    for entry in sorted(parent.iterdir()):
        if entry.is_symlink() or not entry.is_dir():
            continue
        try:
            if exclude_resolved is not None and entry.resolve() == exclude_resolved:
                continue
        except OSError:
            continue
        lock_path = entry / SERVER_LOCK_NAME
        if lock_path.is_symlink() or not lock_path.is_file():
            continue
        fh = None
        try:
            fh = lock_path.open("r+b")
            try:
                fcntl.flock(fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            except OSError:
                continue
            st = os.fstat(fh.fileno())
            age_s = time.time() - st.st_mtime
            if min_age_s > 0 and age_s < min_age_s:
                continue
            shutil.rmtree(entry, ignore_errors=True)
            if not entry.exists():
                removed.append(entry)
        except OSError:
            continue
        finally:
            release_server_dir_lock(fh)
    return removed
