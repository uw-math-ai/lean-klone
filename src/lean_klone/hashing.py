"""Cross-host deterministic content hashing for Lean tool trees.

Replaces `tar --sort=name ... | sha256sum`, which drifted between workstation
GNU tar (1.35 on k17) and Klone GNU tar (1.30) due to tar header differences.
"""

from __future__ import annotations

import hashlib
import os
import stat
from pathlib import Path
from typing import Iterable, Sequence

CHUNK_SIZE = 1024 * 1024
DEFAULT_EXCLUDES = (".lake", ".git", "__pycache__")


def _normalize_excludes(excludes: Iterable[str]) -> tuple[set[str], set[str]]:
    """Split exclusions into bare segment names (e.g. '.lake') and relative paths (e.g. 'toolchains')."""
    names: set[str] = set()
    relpaths: set[str] = set()
    for raw in excludes:
        clean = raw.strip().strip("/")
        if not clean:
            continue
        if "/" in clean:
            relpaths.add(clean)
        else:
            names.add(clean)
            relpaths.add(clean)
    return names, relpaths


def _hash_single_file(hasher: "hashlib._Hash", label: str, path: Path) -> None:
    st = path.lstat()
    if stat.S_ISLNK(st.st_mode):
        target = os.readlink(path)
        hasher.update(f"L\0{label}\0{target}\0".encode("utf-8"))
        return
    if not stat.S_ISREG(st.st_mode):
        raise ValueError(f"cannot hash non-regular file {path}")
    exec_bit = "1" if (st.st_mode & 0o111) else "0"
    hasher.update(f"F\0{label}\0{exec_bit}\0{st.st_size}\0".encode("utf-8"))
    with path.open("rb") as stream:
        while True:
            chunk = stream.read(CHUNK_SIZE)
            if not chunk:
                break
            hasher.update(chunk)


def _iter_tree(root: Path, excludes: Iterable[str]) -> list[tuple[str, Path]]:
    root = root.resolve()
    if root.is_file() or root.is_symlink():
        return [(root.name, root)]
    if not root.is_dir():
        raise FileNotFoundError(f"path does not exist: {root}")

    exclude_names, exclude_rels = _normalize_excludes(excludes)
    entries: list[tuple[str, Path]] = []

    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        cur = Path(dirpath)
        rel_dir = cur.relative_to(root)
        # Prune excluded subdirectories deterministically in sorted order.
        kept_dirs: list[str] = []
        for d in sorted(dirnames):
            rel = (rel_dir / d).as_posix() if rel_dir != Path(".") else d
            if d in exclude_names or rel in exclude_rels:
                continue
            kept_dirs.append(d)
        dirnames[:] = kept_dirs

        for fname in sorted(filenames):
            rel = (rel_dir / fname).as_posix() if rel_dir != Path(".") else fname
            if fname in exclude_names or rel in exclude_rels:
                continue
            entries.append((rel, cur / fname))

    entries.sort(key=lambda item: item[0])
    return entries


def content_sha(
    root: Path | str,
    *,
    excludes: Iterable[str] = DEFAULT_EXCLUDES,
    length: int = 12,
) -> str:
    """Compute a deterministic, cross-host SHA-256 hex digest of a file or directory tree.

    Independent of tar version, mtime, uid/gid, and directory iteration order.
    """
    if not 1 <= length <= 64:
        raise ValueError("length must be between 1 and 64")
    root_path = Path(root)
    hasher = hashlib.sha256()
    hasher.update(b"lean-klone-tree-v1\0")
    for rel, full in _iter_tree(root_path, excludes):
        _hash_single_file(hasher, rel, full)
    return hasher.hexdigest()[:length]


def layered_content_sha(
    layers: Sequence[tuple[str, Path | str, Iterable[str]]],
    *,
    length: int = 12,
) -> str:
    """Hash multiple labeled layers in order (e.g. shared tool tree + per-toolchain dir).

    Each item is `(layer_name, root_path, excludes)`. Changing files in one toolchain's
    layer never affects the hash of another toolchain.
    """
    if not layers:
        raise ValueError("at least one layer is required")
    if not 1 <= length <= 64:
        raise ValueError("length must be between 1 and 64")
    hasher = hashlib.sha256()
    hasher.update(b"lean-klone-layered-v1\0")
    for layer_name, root, excludes in layers:
        hasher.update(f"LAYER\0{layer_name}\0".encode("utf-8"))
        for rel, full in _iter_tree(Path(root), excludes):
            _hash_single_file(hasher, f"{layer_name}/{rel}", full)
    return hasher.hexdigest()[:length]


def file_sha256(path: Path | str) -> str:
    """Return full 64-char SHA-256 hex digest of a single file."""
    hasher = hashlib.sha256()
    with Path(path).open("rb") as stream:
        while True:
            chunk = stream.read(CHUNK_SIZE)
            if not chunk:
                break
            hasher.update(chunk)
    return hasher.hexdigest()
