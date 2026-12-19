"""Fast node-local scratch copy primitives and atomic file publishing.

Core Klone scratch primitives:
  - Hardlink immutable sources & `.lake/packages`, reflink `.lake/build` & `.lake/config`
  - Hardlink-safe file replacement (`replace_file`)
  - Atomic staging on GPFS without per-row fsync stalls (`atomic_publish_file`)
"""

from __future__ import annotations

import errno
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

LAKE_BUILD_REL = Path(".lake/build")
LAKE_LIB_REL = LAKE_BUILD_REL / "lib/lean"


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
