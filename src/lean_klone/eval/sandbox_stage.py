"""Per-module read-only staging, symlink-free promotion, and source option audits."""

from __future__ import annotations

import os
from pathlib import Path
import re
import stat
from typing import Any, Collection, Mapping, Sequence

from .project import strip_comments

_SET_OPTION_RE = re.compile(
    r"(?<![A-Za-z0-9_.'»«])set_option\s+((?:«[^»]+»|[A-Za-z_][A-Za-z0-9_']*)(?:\.(?:«[^»]+»|[A-Za-z_][A-Za-z0-9_']*))*)"
)
_FORBIDDEN_OPT_EXACT = frozenset(
    {"trace.profiler", "trace.Elab.command", "trace.Elab.lint", "trace.Elab.async", "profiler", "Elab.async"}
)
_MODULE_ARTIFACT_SUFFIXES: tuple[str, ...] = (
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ilean",
    ".ir",
    ".ir.sig",
)


class ModuleStageError(RuntimeError):
    """Raised when an untrusted module stage contains symlinks or unexpected artifacts."""


def _is_forbidden_profile_opt(name: str, *, include_all_trace_elab: bool = False) -> bool:
    return (
        name in _FORBIDDEN_OPT_EXACT
        or name.startswith(("trace.profiler.", "profiler."))
        or (include_all_trace_elab and name.startswith("trace.Elab."))
    )


def assert_safe_stage_path(path: Path, *, within: Path | None = None) -> Path:
    """Reject symlinks and boundary escapes at `path` or any ancestor inside `within`."""
    cur = path
    while True:
        if cur.is_symlink():
            raise ModuleStageError(f"Refusing symlinked staging path: {cur}")
        if within is None or cur == within or cur == cur.parent:
            break
        cur = cur.parent
    if within is not None:
        if within.is_symlink():
            raise ModuleStageError(f"Refusing symlinked staging root: {within}")
        resolved_within = within.resolve()
        resolved_path = path.resolve()
        if resolved_path != resolved_within and not resolved_path.is_relative_to(resolved_within):
            raise ModuleStageError(f"Staging path escapes root {within}: {path}")
    return path


def audit_no_symlinks_under(root: Path) -> list[str]:
    """Return relative POSIX paths of any symlinked file or directory under `root`."""
    if root.is_symlink():
        return ["."]
    if not root.exists():
        return []
    found: list[str] = []
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        cur = Path(dirpath)
        for d in list(dirnames):
            if (cur / d).is_symlink():
                found.append((cur / d).relative_to(root).as_posix())
                dirnames.remove(d)
        found.extend((cur / f).relative_to(root).as_posix() for f in filenames if (cur / f).is_symlink())
    return sorted(found)


def audit_forbidden_source_options(paths: Mapping[str, Path], modules: Sequence[str]) -> list[dict[str, Any]]:
    """Scan candidate modules for `set_option` overrides of protected profiler/async flags."""
    hits: list[dict[str, Any]] = []
    for mod in modules:
        path = paths.get(mod)
        if path is None or not path.is_file():
            continue
        clean = strip_comments(path.read_text(encoding="utf-8", errors="replace"), strict=False)
        for match in _SET_OPTION_RE.finditer(clean):
            raw = match.group(1)
            norm = ".".join(seg.strip("«»") for seg in raw.split("."))
            if _is_forbidden_profile_opt(norm):
                hits.append({"module": mod, "option": norm, "raw": raw, "line": clean.count("\n", 0, match.start()) + 1})
    return hits


def expected_module_artifact_relpaths(
    module_name: str,
    *,
    profile_filename: str | None = None,
) -> set[str]:
    """Return the exact relative POSIX paths Lean is allowed to emit for `module_name`."""
    parts = module_name.split(".")
    if not parts or any(not p or p in (".", "..") or "/" in p or "\\" in p for p in parts):
        raise ModuleStageError(f"invalid module name for artifact staging: {module_name!r}")
    base = Path(*parts).as_posix()
    allowed = {f"{base}{suffix}" for suffix in _MODULE_ARTIFACT_SUFFIXES}
    if profile_filename:
        allowed.add(Path(profile_filename).as_posix())
    return allowed


def read_bytes_nofollow(path: Path) -> bytes:
    """Read a regular file with `O_NOFOLLOW`, rejecting symlinks and special files."""
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ModuleStageError(f"non-regular file refused: {path}")
        chunks: list[bytes] = []
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def copy_regular_file_nofollow(src: Path, dst: Path, *, dst_root: Path | None = None) -> None:
    """Copy a regular file into `dst` refusing symlinks at both source and destination."""
    assert_safe_stage_path(dst, within=dst_root)
    dst.parent.mkdir(parents=True, exist_ok=True)
    assert_safe_stage_path(dst, within=dst_root)
    src_fd = os.open(src, os.O_RDONLY | os.O_NOFOLLOW)
    tmp = dst.parent / f".{dst.name}.stage.{os.getpid()}.{id(dst)}"
    try:
        st = os.fstat(src_fd)
        if not stat.S_ISREG(st.st_mode):
            raise ModuleStageError(f"non-regular file refused: {src}")
        dst_fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
        try:
            while True:
                chunk = os.read(src_fd, 65536)
                if not chunk:
                    break
                os.write(dst_fd, chunk)
        finally:
            os.close(dst_fd)
        if dst.is_symlink():
            raise ModuleStageError(f"Refusing symlinked destination path: {dst}")
        os.replace(tmp, dst)
    except BaseException:
        if tmp.exists() or tmp.is_symlink():
            tmp.unlink(missing_ok=True)
        raise
    finally:
        os.close(src_fd)


def audit_stage_dir(stage_dir: Path, *, allowed_files: Collection[str]) -> dict[str, Path]:
    """Verify `stage_dir` has zero symlinks, zero non-regular files, and only `allowed_files`."""
    if stage_dir.is_symlink() or not stage_dir.is_dir():
        raise ModuleStageError(f"invalid module stage directory: {stage_dir}")
    allowed = set(allowed_files)
    verified: dict[str, Path] = {}
    for dirpath, dirnames, filenames in os.walk(stage_dir, followlinks=False):
        cur = Path(dirpath)
        for d in sorted(dirnames):
            cand = cur / d
            if cand.is_symlink():
                rel = cand.relative_to(stage_dir).as_posix()
                raise ModuleStageError(f"symlink created in module stage: {rel}")
        for f in sorted(filenames):
            cand = cur / f
            rel = cand.relative_to(stage_dir).as_posix()
            if cand.is_symlink():
                raise ModuleStageError(f"symlink created in module stage: {rel}")
            st = cand.lstat()
            if not stat.S_ISREG(st.st_mode):
                raise ModuleStageError(f"non-regular file created in module stage: {rel}")
            if rel not in allowed:
                raise ModuleStageError(f"unexpected file created in module stage: {rel}")
            verified[rel] = cand
    return verified


def promote_module_stage(
    stage_dir: Path,
    build_dir: Path,
    module_name: str,
    *,
    allow_extra_files: Collection[str] = (),
) -> list[Path]:
    """Audit `stage_dir` and copy only verified `.olean*`/`.ilean`/`.ir` files into `build_dir`."""
    expected_artifacts = expected_module_artifact_relpaths(module_name)
    extra = {Path(f).as_posix() for f in allow_extra_files}
    verified = audit_stage_dir(stage_dir, allowed_files=expected_artifacts | extra)
    assert_safe_stage_path(build_dir)
    promoted: list[Path] = []
    for rel in sorted(verified):
        if rel not in expected_artifacts:
            continue
        src = verified[rel]
        assert_safe_stage_path(src, within=stage_dir)
        dst = build_dir / rel
        copy_regular_file_nofollow(src, dst, dst_root=build_dir)
        promoted.append(dst)
    return promoted


__all__ = [
    "ModuleStageError",
    "_is_forbidden_profile_opt",
    "assert_safe_stage_path",
    "audit_forbidden_source_options",
    "audit_no_symlinks_under",
    "audit_stage_dir",
    "copy_regular_file_nofollow",
    "expected_module_artifact_relpaths",
    "promote_module_stage",
    "read_bytes_nofollow",
]
