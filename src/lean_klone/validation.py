"""Core input, path, toolchain, and host safety validators."""

from __future__ import annotations

import os
import re
import socket
from pathlib import Path, PurePosixPath
from typing import Sequence

TOOLCHAIN_PREFIX = "leanprover/lean4:"
TOOLCHAIN_ORIGIN_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+:")
VERSION_TAG_RE = re.compile(r"(?:v\d+\.\d+\.\d+(?:-(?:rc|beta)\d+)?|nightly-\d{4}-\d{2}-\d{2}|pr-release-\d+)")
IDENTIFIER_RE = re.compile(r"[a-zA-Z0-9_-]+")
HEX_SHA_RE = re.compile(r"[0-9a-f]{7,64}")
UNSAFE_SBATCH_EXPORT_RE = re.compile(r"[,\"'`$\n\r]")
SLURM_TIME_RE = re.compile(r"^(?:\d+-)?\d{1,2}:\d{2}(?::\d{2})?$")
SLURM_SPEC_RE = re.compile(r"^[a-zA-Z0-9_:,%+-]+$")
_FORBIDDEN_TARGET_CHARS = ("\n", "\r", "\0", "'", '"', "`", ";", "|", "&", "$", "(", ")", "<", ">", "\\")
_GPFS_ROOTS = ("/gscratch", "/mmfs1/gscratch", "/mmfs1/home")
_GPFS_PREFIXES = ("/gscratch/", "/mmfs1/gscratch/", "/mmfs1/home/")


class ValidationError(ValueError):
    """Raised when an identifier, toolchain tag, path, or host safety check fails."""


def validate_version_tag(value: str) -> str:
    """Extract and validate bare Lean toolchain tag (`vX.Y.Z[-rcN|-betaN]`, `nightly-YYYY-MM-DD`, `pr-release-N`).

    Accepts bare tags or `<owner>/<repo>:<tag>` (e.g. `leanprover/lean4:v4.37.0-rc1`,
    `leanprover/lean4-nightly:nightly-2026-12-19`).
    """
    if not isinstance(value, str):
        raise ValidationError(f"not a Lean toolchain tag: {value!r}")
    tag = TOOLCHAIN_ORIGIN_RE.sub("", value, count=1)
    if not VERSION_TAG_RE.fullmatch(tag):
        raise ValidationError(f"invalid Lean toolchain tag: {value!r}")
    return tag


def full_toolchain_string(value: str) -> str:
    """Return canonical `<origin>:<tag>` toolchain string (defaults bare tags to `leanprover/lean4:`)."""
    tag = validate_version_tag(value)
    m = TOOLCHAIN_ORIGIN_RE.match(value)
    origin = m.group(0) if m else TOOLCHAIN_PREFIX
    return f"{origin}{tag}"


def matches_lean_version(version_output: str, tag: str) -> bool:
    """Check `lean --version` output matches `tag` exactly (not merely as a substring).

    Prevents `4.36.0-rc1` from matching `v4.36.0`, and supports `nightly-YYYY-MM-DD` / `pr-release-N`.
    """
    clean_tag = validate_version_tag(tag)
    stripped = version_output.strip()
    if clean_tag.startswith(("nightly-", "pr-release-")):
        return stripped.startswith("Lean (version ") and f"{clean_tag}," in stripped
    expected_prefix = f"Lean (version {clean_tag.removeprefix('v')},"
    return stripped.startswith(expected_prefix)


def validate_identifier(value: str, label: str = "identifier") -> str:
    """Validate safe ASCII slug used for repo ids, pack names, task ids, and tool names."""
    if not isinstance(value, str) or not IDENTIFIER_RE.fullmatch(value):
        raise ValidationError(f"invalid {label}: {value!r}")
    return value


def validate_hex_sha(value: str, min_len: int = 12, label: str = "sha") -> str:
    """Validate a lowercase hexadecimal SHA string."""
    if not isinstance(value, str) or not HEX_SHA_RE.fullmatch(value) or len(value) < min_len:
        raise ValidationError(f"invalid {label}: {value!r}")
    return value


def checked_relative(root: Path | None, value: str | Path) -> Path:
    """Check spelling before normalization and, if `root` is given, refuse symlinks along the path."""
    raw = value.as_posix() if isinstance(value, Path) else value
    path = Path(raw)
    if not path.parts or path.is_absolute() or ".." in path.parts or path.as_posix() != raw:
        raise ValidationError(f"invalid relative path: {value!r}")
    if root is not None:
        if root.is_symlink():
            raise ValidationError(f"unexpected symlink: {root}")
        current = root
        for part in path.parts:
            current /= part
            if current.is_symlink():
                raise ValidationError(f"unexpected symlink: {current}")
    return path


def is_safe_relative_subpath(path: Path, allowed_root: Path | None = None) -> bool:
    """Return True iff `path` is relative, contains no `..`, and optionally lies under `allowed_root`."""
    if path.is_absolute() or ".." in path.parts:
        return False
    if allowed_root is not None:
        return path.is_relative_to(allowed_root)
    return True


def is_login_node(hostname: str | None = None) -> bool:
    """Return True if running on a shared Klone login node."""
    host = hostname if hostname is not None else os.environ.get("LEAN_KLONE_HOSTNAME") or socket.gethostname()
    short = host.split(".", 1)[0].lower()
    return short.startswith("klone-login") or "login" in short


def require_compute_node(*, allow_login: bool | None = None, hostname: str | None = None) -> None:
    """Raise ValidationError if called on a Klone login node unless explicitly allowed."""
    if allow_login is None:
        allow_login = os.environ.get("LEAN_KLONE_ALLOW_LOGIN", "0") == "1"
    if allow_login:
        return
    if is_login_node(hostname):
        host = hostname or os.environ.get("LEAN_KLONE_HOSTNAME") or socket.gethostname()
        raise ValidationError(
            f"refusing heavy operation on login node {host!r}; run inside a Slurm allocation "
            f"(or set LEAN_KLONE_ALLOW_LOGIN=1 for testing)"
        )


def validate_sbatch_export_value(key: str, value: str) -> str:
    """Reject values unsafe for `sbatch --export` (commas, quotes, newlines, shell chars).

    Lean declaration names like `rcarleson'_restrict` break `--export` parsing and must
    be passed through a file instead.
    """
    if UNSAFE_SBATCH_EXPORT_RE.search(value):
        raise ValidationError(
            f"unsafe value for sbatch --export {key}={value!r}; pass names/lists via a file "
            f"or colon-separated IDs instead"
        )
    return value


def validate_positive_int(value: object, label: str) -> int:
    """Validate that `value` is a positive `int` (explicitly rejecting `bool`)."""
    if isinstance(value, bool) or not isinstance(value, int) or value <= 0:
        raise ValidationError(f"{label} must be a positive integer, got {value!r}")
    return value


def validate_non_negative_int(value: object, label: str) -> int:
    """Validate that `value` is a non-negative `int` (`>= 0`, rejecting `bool`)."""
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise ValidationError(f"{label} must be a non-negative integer, got {value!r}")
    return value


def validate_slurm_time(value: str, label: str = "time") -> str:
    """Validate Slurm wall-clock limit format (`MM:SS`, `HH:MM:SS`, `D-HH:MM`, or `D-HH:MM:SS`)."""
    if not isinstance(value, str) or not SLURM_TIME_RE.fullmatch(value):
        raise ValidationError(f"invalid Slurm {label} format (expected HH:MM:SS or D-HH:MM:SS): {value!r}")
    return value


def validate_slurm_spec(value: str, label: str) -> str:
    """Validate Slurm `--dependency` or `--array` spec against whitespace/shell characters."""
    if not isinstance(value, str) or not SLURM_SPEC_RE.fullmatch(value):
        raise ValidationError(f"invalid Slurm {label} spec: {value!r}")
    return value


def validate_build_target(target: str, label: str = "build_target") -> str:
    """Validate one Lake build target (allows Lean unicode/guillemets; rejects flags, traversal, shell chars)."""
    if not isinstance(target, str) or not target:
        raise ValidationError(f"{label} must be a non-empty string")
    if target.startswith("-") or target.startswith("/"):
        raise ValidationError(f"{label} must not start with '-' or '/': {target!r}")
    if any(ch in target for ch in _FORBIDDEN_TARGET_CHARS) or any(ch.isspace() for ch in target):
        raise ValidationError(f"invalid {label}: {target!r}")
    if ".." in PurePosixPath(target).parts:
        raise ValidationError(f"invalid {label}: {target!r}")
    return target


def _matches_gpfs(raw: str) -> bool:
    norm = raw.rstrip("/") or "/"
    return norm in _GPFS_ROOTS or any(norm.startswith(p) for p in _GPFS_PREFIXES)


def is_gpfs_path(path: Path) -> bool:
    """Return True if `path` (or its resolved symlink target) resides on Klone GPFS."""
    s = str(path)
    if _matches_gpfs(s):
        return True
    try:
        resolved = os.path.realpath(s)
    except OSError:
        return False
    return _matches_gpfs(resolved)
