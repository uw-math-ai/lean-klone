"""Immutable repo packs, shared base dependency layers, thin workspace composition, and portable archive extraction."""

from __future__ import annotations

from abc import ABC, abstractmethod
import contextlib
import fcntl
import hashlib
import json
import os
import re
import shutil
import signal
import socket
import subprocess
import tarfile
import tempfile
import time
import tomllib
from dataclasses import asdict, dataclass, field, replace
from pathlib import Path, PurePosixPath
from typing import Any, Literal, Mapping, Sequence

from .hashing import content_sha, file_sha256
from .scratch import _hardlink_copy, _reflink_copy
from .validation import (
    ValidationError,
    full_toolchain_string,
    validate_identifier,
    validate_non_negative_int,
    validate_version_tag,
)

_PIN_CORE_KEYS = frozenset({"id", "pack", "url", "commit", "lean_toolchain"})
_RECEIPT_CORE_KEYS = frozenset(
    {"schema", "pack", "repo_id", "commit", "lean_toolchain", "bytes", "built", "node", "verified", "sha256", "entry_count"}
)
_ARTIFACT_SUFFIXES = (".olean.server", ".olean.private", ".olean", ".ilean")
_LAKEFILE_LEAN_SRCDIR_RE = re.compile(r'\bsrcDir\s*:=\s*(?:(?:System\.FilePath\.mk\s+|⟨\s*))?"([^"]+)"')
DEFAULT_FORBIDDEN_TRACE_PREFIXES: tuple[str, ...] = (
    "/scr/",
    "/tmp/",
    "/var/tmp/",
    "/gscratch/",
    "/mmfs1/",
    "/home/",
    "/Users/",
    "/root/",
)
_TRACE_SCAN_CHUNK_BYTES = 65536
_TRACE_SCAN_OVERLAP_BYTES = 64
_ARCHIVE_SUFFIXES: tuple[str, ...] = (
    ".tar.zst",
    ".tar.gz",
    ".tar.xz",
    ".tar.bz2",
    ".tzst",
    ".tgz",
    ".txz",
    ".tbz2",
    ".tar",
)
_STAGE_OK_SENTINEL = ".lk-tree.ok"
MaterializeMode = Literal["copy", "hardlink", "reflink"]
TraceNormalizePolicy = Literal["relativize-or-strip", "strip", "relativize-only"]
_VALID_TRACE_POLICIES = frozenset({"relativize-or-strip", "strip", "relativize-only"})


def _strip_archive_suffix(name: str) -> str:
    lower_name = name.lower()
    for suf in _ARCHIVE_SUFFIXES:
        if lower_name.endswith(suf):
            return name[: -len(suf)]
    return name


def _require_field(data: Mapping[str, Any], key: str, context: str) -> Any:
    if key not in data or data[key] is None:
        raise ValidationError(f"missing required field {key!r} in {context}")
    return data[key]


def _read_toolchain(root: Path) -> str:
    tc_path = root / "lean-toolchain"
    if not tc_path.is_file():
        raise ValidationError(f"missing lean-toolchain in {root}")
    return full_toolchain_string(tc_path.read_text(encoding="utf-8").strip())


def _ok_path(archive: Path | str) -> Path:
    return Path(archive) if str(archive).endswith(".ok") else Path(str(archive) + ".ok")


def _to_json_dict(obj: Any) -> dict[str, Any]:
    def conv(v: Any) -> Any:
        if isinstance(v, Path):
            return str(v)
        if isinstance(v, tuple):
            return [conv(x) for x in v]
        if isinstance(v, dict):
            return {k: conv(val) for k, val in v.items()}
        return v

    return conv(asdict(obj))


# ---------------------------------------------------------------------------
# Repo pins, package pins, and pack/layer receipts
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class RepoPin:
    """Minimal pinned Lean 4 repository specification."""

    id: str
    pack: str
    url: str
    commit: str
    lean_toolchain: str
    metadata: dict[str, Any] = field(default_factory=dict)

    @property
    def version_tag(self) -> str:
        return validate_version_tag(self.lean_toolchain)


@dataclass(frozen=True)
class PackagePin:
    """One pinned dependency entry extracted from `lake-manifest.json`."""

    name: str
    rev: str
    url: str | None = None
    pkg_type: str | None = None
    sub_dir: str | None = None

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {"name": self.name, "rev": self.rev}
        for key, val in (("url", self.url), ("type", self.pkg_type), ("subDir", self.sub_dir)):
            if val is not None:
                out[key] = val
        return out


class ArchiveReceipt(ABC):
    """Shared base for verified `.tar.ok` receipts (`PackReceipt` and `BaseLayerReceipt`)."""

    lean_toolchain: str
    bytes: int
    built: str
    node: str
    verified: bool
    sha256: str | None
    entry_count: int | None
    schema: int

    @property
    @abstractmethod
    def archive_name(self) -> str:
        """Top-level archive directory / pack or layer identifier."""

    @abstractmethod
    def to_dict(self) -> dict[str, Any]:
        """Serialize receipt to JSON-compatible dict."""

    def write(self, receipt_path: Path | str) -> None:
        Path(receipt_path).write_text(json.dumps(self.to_dict(), ensure_ascii=False) + "\n", encoding="utf-8")

    def verify_archive_file(self, tar_path: Path, *, check_sha256: bool = False) -> list[str]:
        """Check common receipt invariants (`verified`, byte size, optional sha256) against `tar_path`."""
        errors: list[str] = []
        if self.verified is not True:
            errors.append(f"receipt is not marked verified: {tar_path}")
        actual_size = tar_path.stat().st_size
        if self.bytes != actual_size:
            errors.append(f"size mismatch for {tar_path}: receipt={self.bytes} actual={actual_size}")
        if check_sha256 and self.sha256 and file_sha256(tar_path) != self.sha256:
            errors.append(f"sha256 mismatch for {tar_path}")
        return errors

    @classmethod
    def _parse_common(cls, data: Mapping[str, Any], context: str) -> dict[str, Any]:
        entry_count = data.get("entry_count")
        return {
            "lean_toolchain": full_toolchain_string(str(_require_field(data, "lean_toolchain", context))),
            "bytes": validate_non_negative_int(_require_field(data, "bytes", context), f"{context}.bytes"),
            "built": str(_require_field(data, "built", context)),
            "node": str(_require_field(data, "node", context)),
            "verified": bool(data.get("verified", False)),
            "sha256": str(data["sha256"]) if data.get("sha256") else None,
            "entry_count": (
                validate_non_negative_int(entry_count, f"{context}.entry_count")
                if entry_count is not None
                else None
            ),
            "schema": validate_non_negative_int(data.get("schema", 1), f"{context}.schema"),
        }


@dataclass(frozen=True)
class PackReceipt(ArchiveReceipt):
    """Verified metadata written as `<pack>.tar.ok` after atomic pack publication."""

    pack: str
    repo_id: str
    commit: str
    lean_toolchain: str
    bytes: int
    built: str
    node: str
    verified: bool
    sha256: str | None = None
    entry_count: int | None = None
    schema: int = 1
    metadata: dict[str, Any] = field(default_factory=dict)

    @property
    def archive_name(self) -> str:
        return self.pack

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "schema": self.schema,
            "pack": self.pack,
            "repo_id": self.repo_id,
            "commit": self.commit,
            "lean_toolchain": self.lean_toolchain,
            "bytes": self.bytes,
            "built": self.built,
            "node": self.node,
            "verified": self.verified,
        }
        if self.sha256 is not None:
            out["sha256"] = self.sha256
        if self.entry_count is not None:
            out["entry_count"] = self.entry_count
        for k, v in self.metadata.items():
            if k not in _RECEIPT_CORE_KEYS and v is not None:
                out[k] = v
        return out

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "PackReceipt":
        if not isinstance(data, Mapping):
            raise ValidationError("pack receipt must be a JSON object")
        extra = {
            k: v
            for k, v in data.items()
            if k not in _RECEIPT_CORE_KEYS and not (k == "mathlib_rev" and (v is None or str(v).strip() == ""))
        }
        common = cls._parse_common(data, "pack receipt")
        return cls(
            pack=validate_identifier(str(_require_field(data, "pack", "pack receipt")), "pack"),
            repo_id=validate_identifier(str(_require_field(data, "repo_id", "pack receipt")), "repo_id"),
            commit=str(_require_field(data, "commit", "pack receipt")),
            metadata=extra,
            **common,
        )


@dataclass(frozen=True)
class BaseLayerReceipt(ArchiveReceipt):
    """Verified metadata written as `<layer>.tar.ok` for a shared dependency base layer."""

    layer: str
    lean_toolchain: str
    manifest_sha256: str
    packages: tuple[PackagePin, ...]
    bytes: int
    built: str
    node: str
    verified: bool
    sha256: str | None = None
    entry_count: int | None = None
    schema: int = 1

    @property
    def archive_name(self) -> str:
        return self.layer

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "schema": self.schema,
            "layer": self.layer,
            "lean_toolchain": self.lean_toolchain,
            "manifest_sha256": self.manifest_sha256,
            "packages": [p.to_dict() for p in self.packages],
            "bytes": self.bytes,
            "built": self.built,
            "node": self.node,
            "verified": self.verified,
        }
        if self.sha256 is not None:
            out["sha256"] = self.sha256
        if self.entry_count is not None:
            out["entry_count"] = self.entry_count
        return out

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "BaseLayerReceipt":
        if not isinstance(data, Mapping):
            raise ValidationError("base layer receipt must be a JSON object")
        raw_pkgs = data.get("packages", [])
        if not isinstance(raw_pkgs, list):
            raise ValidationError("base layer receipt 'packages' must be a list")
        pkgs = tuple(
            PackagePin(
                name=str(p["name"]),
                rev=str(p["rev"]),
                url=str(p["url"]) if p.get("url") is not None else None,
                pkg_type=str(p["type"]) if p.get("type") is not None else None,
                sub_dir=str(p["subDir"]) if p.get("subDir") is not None else None,
            )
            for p in raw_pkgs
            if isinstance(p, Mapping) and "name" in p and "rev" in p
        )
        if len(pkgs) != len(raw_pkgs):
            raise ValidationError("invalid package entry in base layer receipt")
        common = cls._parse_common(data, "base layer receipt")
        return cls(
            layer=validate_identifier(str(_require_field(data, "layer", "base layer receipt")), "layer"),
            manifest_sha256=str(_require_field(data, "manifest_sha256", "base layer receipt")),
            packages=pkgs,
            **common,
        )


class ArchiveVerificationReport:
    """Shared base for structural & relocatability archive verification reports."""

    archive: Path
    ok: bool
    entry_count: int
    trace_count: int
    has_lean_toolchain: bool
    has_package_git: bool
    has_forbidden_root_git: bool
    errors: tuple[str, ...]
    warnings: tuple[str, ...]
    non_relocatable_traces: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return _to_json_dict(self)


@dataclass(frozen=True)
class PackVerificationReport(ArchiveVerificationReport):
    """Result of structurally verifying an immutable repo pack tarball."""

    archive: Path
    ok: bool
    pack_name: str
    entry_count: int
    trace_count: int
    has_lean_toolchain: bool
    has_mathlib_or_dep: bool
    has_package_git: bool
    has_forbidden_root_git: bool
    mathlib_required: bool = False
    errors: tuple[str, ...] = field(default_factory=tuple)
    warnings: tuple[str, ...] = field(default_factory=tuple)
    non_relocatable_traces: tuple[str, ...] = field(default_factory=tuple)


@dataclass(frozen=True)
class BaseLayerVerificationReport(ArchiveVerificationReport):
    """Result of structurally verifying an immutable base dependency layer tarball."""

    archive: Path
    ok: bool
    layer_name: str
    entry_count: int
    trace_count: int
    has_lean_toolchain: bool
    has_lake_manifest: bool
    has_package_git: bool
    has_forbidden_root_git: bool
    errors: tuple[str, ...] = field(default_factory=tuple)
    warnings: tuple[str, ...] = field(default_factory=tuple)
    non_relocatable_traces: tuple[str, ...] = field(default_factory=tuple)


@dataclass(frozen=True)
class PackNormalizeResult:
    """Result of normalizing an unpacked pack tree or pack archive for relocatability."""

    removed_setup_json: tuple[str, ...]
    rewritten_traces: tuple[str, ...]
    removed_traces: tuple[str, ...]
    remaining_violations: tuple[str, ...]
    ok: bool
    dry_run: bool = False
    target: Path | None = None
    output: Path | None = None
    receipt_updated: bool = False
    verification_errors: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return _to_json_dict(self)


@dataclass(frozen=True)
class LayerCompatibilityReport:
    """Compatibility check between an unpacked base dependency layer and a thin project."""

    compatible: bool
    toolchain_match: bool
    manifest_match: bool
    base_toolchain: str
    project_toolchain: str
    missing_packages: tuple[str, ...] = ()
    mismatched_packages: tuple[str, ...] = ()
    extra_base_packages: tuple[str, ...] = ()
    errors: tuple[str, ...] = ()
    warnings: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return _to_json_dict(self)


@dataclass(frozen=True)
class LayeredWorkspace:
    """Result of composing a shared base dependency layer with a thin project on `/scr`."""

    workspace: Path
    base_dir: Path
    project_dir: Path
    packages_dir: Path
    lean_toolchain: str
    base_digest: str
    compatibility: LayerCompatibilityReport

    def to_dict(self) -> dict[str, Any]:
        return _to_json_dict(self)


# ---------------------------------------------------------------------------
# Manifest parsing, repo pins, and receipt helpers
# ---------------------------------------------------------------------------


def parse_lake_manifest(manifest_path: Path | str) -> tuple[str, dict[str, PackagePin]]:
    """Parse `lake-manifest.json` into `(sha256, {pkg_name: PackagePin})`."""
    p = Path(manifest_path)
    raw_bytes = p.read_bytes()
    digest = hashlib.sha256(raw_bytes).hexdigest()
    try:
        data = json.loads(raw_bytes.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValidationError(f"invalid lake-manifest.json {p}: {exc}") from exc
    if not isinstance(data, Mapping) or not isinstance(data.get("packages", []), list):
        raise ValidationError(f"invalid lake-manifest.json structure: {p}")
    pins: dict[str, PackagePin] = {}
    for idx, entry in enumerate(data.get("packages", [])):
        if not isinstance(entry, Mapping):
            raise ValidationError(f"lake-manifest.json package #{idx} must be a JSON object")
        name = entry.get("name")
        if not isinstance(name, str) or not name.strip():
            raise ValidationError(f"lake-manifest.json package #{idx} missing 'name'")
        pins[name] = PackagePin(
            name=name,
            rev=str(entry.get("rev") or entry.get("dir") or ""),
            url=str(entry["url"]) if entry.get("url") is not None else None,
            pkg_type=str(entry["type"]) if entry.get("type") is not None else None,
            sub_dir=str(entry["subDir"]) if entry.get("subDir") is not None else None,
        )
    return digest, pins


def parse_manifest_package_pins_bytes(raw: bytes) -> dict[str, str]:
    """Extract `{normalized_pkg_name: rev}` from raw `lake-manifest.json` bytes."""
    data = json.loads(raw.decode("utf-8"))
    if not isinstance(data, Mapping):
        raise ValidationError("lake-manifest.json root must be a JSON object")
    pkgs = data.get("packages")
    if pkgs is None:
        return {}
    if not isinstance(pkgs, list):
        raise ValidationError("lake-manifest.json 'packages' must be a list")
    pins: dict[str, str] = {}
    for entry in pkgs:
        if not isinstance(entry, Mapping):
            continue
        name, rev = entry.get("name"), entry.get("rev")
        if isinstance(name, str) and name.strip() and isinstance(rev, str) and rev.strip():
            pins[name.strip().strip("«»")] = rev.strip()
    return pins


def read_manifest_package_pins(project_dir: Path | str) -> dict[str, str]:
    """Read `{pkg_name: rev}` from `project_dir/lake-manifest.json` (empty dict if absent)."""
    mf = Path(project_dir) / "lake-manifest.json"
    if not mf.is_file():
        return {}
    try:
        return parse_manifest_package_pins_bytes(mf.read_bytes())
    except Exception:
        return {}


def manifest_pins_are_subset(project_pins: Mapping[str, str], layer_pins: Mapping[str, str]) -> bool:
    """Return True iff every `(pkg, rev)` in `project_pins` matches `layer_pins` exactly."""
    return all(layer_pins.get(pkg) == rev for pkg, rev in project_pins.items())


def load_repo_pins(repos_json: Path | str) -> dict[str, RepoPin]:
    """Load `repos.json` into a `{repo_id: RepoPin}` mapping."""
    path = Path(repos_json)
    raw = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(raw, Mapping) or not isinstance(raw.get("repos", []), list):
        raise ValidationError(f"invalid repos registry: {path}")
    pins: dict[str, RepoPin] = {}
    for idx, entry in enumerate(raw.get("repos", [])):
        if not isinstance(entry, Mapping):
            raise ValidationError(f"repo entry #{idx} in {path} must be a JSON object")
        ctx = f"repo entry #{idx} in {path}"
        repo_id = validate_identifier(str(_require_field(entry, "id", ctx)), "repo id")
        if repo_id in pins:
            raise ValidationError(f"duplicate repo id {repo_id!r} in {path}")
        pins[repo_id] = RepoPin(
            id=repo_id,
            pack=validate_identifier(str(_require_field(entry, "pack", ctx)), "pack"),
            url=str(_require_field(entry, "url", ctx)),
            commit=str(_require_field(entry, "commit", ctx)),
            lean_toolchain=full_toolchain_string(str(_require_field(entry, "lean_toolchain", ctx))),
            metadata={k: v for k, v in entry.items() if k not in _PIN_CORE_KEYS},
        )
    return pins


def make_pack_receipt(
    archive: Path | str,
    pin: RepoPin,
    *,
    entry_count: int | None = None,
    compute_sha256: bool = True,
    extra_metadata: Mapping[str, Any] | None = None,
) -> PackReceipt:
    path = Path(archive)
    meta: dict[str, Any] = {}
    raw_ml = pin.metadata.get("mathlib_rev")
    if raw_ml is not None and str(raw_ml).strip():
        meta["mathlib_rev"] = str(raw_ml).strip()
    if extra_metadata:
        for k, v in extra_metadata.items():
            if k not in _RECEIPT_CORE_KEYS and v is not None:
                meta[k] = v
    return PackReceipt(
        pack=pin.pack,
        repo_id=pin.id,
        commit=pin.commit,
        lean_toolchain=pin.lean_toolchain,
        bytes=path.stat().st_size,
        built=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        node=socket.gethostname(),
        verified=True,
        sha256=file_sha256(path) if compute_sha256 else None,
        entry_count=entry_count,
        metadata=meta,
    )


def write_receipt(receipt_path: Path | str, receipt: ArchiveReceipt) -> None:
    receipt.write(receipt_path)


def read_pack_receipt(archive: Path | str) -> PackReceipt:
    return PackReceipt.from_dict(json.loads(_ok_path(archive).read_text(encoding="utf-8")))


# ---------------------------------------------------------------------------
# Unified tar scanner & ArchiveVerifier hierarchy (packs + base layers)
# ---------------------------------------------------------------------------


def _compile_forbidden_trace_re(prefixes: Sequence[str]) -> re.Pattern[str] | None:
    cleaned = [p for p in prefixes if p]
    if not cleaned:
        return None
    escaped = "|".join(re.escape(p) for p in cleaned)
    return re.compile(rf"(?:^|[\s\"'=:,\[{{(])({escaped})")


def _is_relocatability_target(rel_under_lake: str) -> bool:
    return rel_under_lake.endswith(".trace") or rel_under_lake.endswith(".setup.json")


def _stream_has_forbidden_prefix(stream: Any, pattern: re.Pattern[str] | None) -> str | None:
    if pattern is None:
        return None
    tail = b""
    while True:
        chunk = stream.read(_TRACE_SCAN_CHUNK_BYTES)
        if not chunk:
            return None
        window = tail + chunk
        m = pattern.search(window.decode("utf-8", errors="replace"))
        if m is not None:
            return m.group(1)
        tail = window[-_TRACE_SCAN_OVERLAP_BYTES:]


def find_non_relocatable_traces(
    root_dir: Path | str,
    *,
    forbidden_prefixes: Sequence[str] = DEFAULT_FORBIDDEN_TRACE_PREFIXES,
) -> tuple[str, ...]:
    """Scan `<root_dir>/.lake` (`*.trace` and `*.setup.json`) for embedded host/ephemeral absolute paths."""
    root = Path(root_dir).resolve()
    lake_dir = root / ".lake"
    pattern = _compile_forbidden_trace_re(forbidden_prefixes)
    if not lake_dir.is_dir() or pattern is None:
        return ()
    bad: list[str] = []
    for path in sorted(lake_dir.rglob("*")):
        if not path.is_file() or path.is_symlink():
            continue
        rel_lake = path.relative_to(lake_dir).as_posix()
        if not _is_relocatability_target(rel_lake):
            continue
        try:
            with path.open("rb") as fh:
                hit = _stream_has_forbidden_prefix(fh, pattern)
        except OSError:
            continue
        if hit is not None:
            bad.append(f"{path.relative_to(root).as_posix()} ({hit})")
    return tuple(bad)


@dataclass
class _TarScan:
    entry_count: int = 0
    trace_count: int = 0
    has_tc: bool = False
    has_manifest: bool = False
    has_mathlib_root: bool = False
    has_mathlib_dep: bool = False
    has_pkg_git: bool = False
    has_any_pkgs: bool = False
    has_root_git: bool = False
    tc_text: str | None = None
    manifest_bytes: bytes | None = None
    seen_pkgs: set[str] = field(default_factory=set)
    pkgs_with_git: set[str] = field(default_factory=set)
    trace_stems: set[str] = field(default_factory=set)
    olean_stems: set[str] = field(default_factory=set)
    non_relocatable_traces: list[str] = field(default_factory=list)


def _lib_subpath(root_name: str, member_name: str) -> str | None:
    root_lib = f"{root_name}/.lake/build/lib/lean/"
    if member_name.startswith(root_lib):
        return member_name[len(root_lib) :]
    pkg_prefix = f"{root_name}/.lake/packages/"
    if member_name.startswith(pkg_prefix):
        parts = member_name[len(pkg_prefix) :].split("/", 1)
        if len(parts) == 2 and parts[1].startswith(".lake/build/lib/lean/"):
            return parts[1][len(".lake/build/lib/lean/") :]
    return None


def _scan_tarfile(
    tf: tarfile.TarFile,
    root_name: str,
    *,
    forbidden_trace_prefixes: Sequence[str] = DEFAULT_FORBIDDEN_TRACE_PREFIXES,
) -> _TarScan:
    scan = _TarScan()
    trace_re = _compile_forbidden_trace_re(forbidden_trace_prefixes)
    ml_markers = {
        f"{root_name}/.lake/packages/mathlib/lake-manifest.json",
        f"{root_name}/.lake/packages/mathlib/lakefile.lean",
        f"{root_name}/.lake/packages/mathlib/lakefile.toml",
    }
    lake_prefix = f"{root_name}/.lake/"
    for member in tf:
        scan.entry_count += 1
        name = member.name.lstrip("./")
        if name == f"{root_name}/lean-toolchain":
            scan.has_tc = True
            if member.isfile() and (f := tf.extractfile(member)) is not None:
                scan.tc_text = f.read().decode("utf-8", errors="replace").strip()
        elif name == f"{root_name}/lake-manifest.json":
            scan.has_manifest = True
            if member.isfile() and (f := tf.extractfile(member)) is not None:
                scan.manifest_bytes = f.read()
        elif name == f"{root_name}/.git" or name.startswith(f"{root_name}/.git/"):
            scan.has_root_git = True
        elif name == f"{root_name}/Mathlib.lean":
            scan.has_mathlib_root = True
        elif name in ml_markers:
            scan.has_mathlib_dep = True

        if name.startswith(f"{root_name}/.lake/packages/"):
            scan.has_any_pkgs = True
            parts = name.split("/")
            if len(parts) >= 4 and parts[3]:
                scan.seen_pkgs.add(parts[3])
            if len(parts) >= 5 and parts[4] == ".git":
                scan.has_pkg_git = True
                scan.pkgs_with_git.add(parts[3])

        if trace_re is not None and member.isfile() and name.startswith(lake_prefix):
            rel_lake = name[len(lake_prefix) :]
            if _is_relocatability_target(rel_lake) and (f := tf.extractfile(member)) is not None:
                with f:
                    hit = _stream_has_forbidden_prefix(f, trace_re)
                if hit is not None:
                    scan.non_relocatable_traces.append(f"{name.removeprefix(f'{root_name}/')} ({hit})")

        lib_rel = _lib_subpath(root_name, name)
        if lib_rel is not None:
            if lib_rel.endswith(".trace"):
                scan.trace_count += 1
                stem = name[: -len(".trace")]
                for suffix in _ARTIFACT_SUFFIXES:
                    if stem.endswith(suffix):
                        stem = stem[: -len(suffix)]
                        break
                scan.trace_stems.add(stem)
            else:
                for suffix in (".olean", ".olean.server", ".olean.private"):
                    if lib_rel.endswith(suffix):
                        scan.olean_stems.add(name[: -len(suffix)])
                        break
    return scan


@contextlib.contextmanager
def _open_zstd_tar_read(archive: Path) -> Any:
    zstd_bin = shutil.which("zstd")
    if zstd_bin is None:
        raise ValidationError("zstd binary not found on PATH; cannot read .tar.zst archive")
    proc = subprocess.Popen(
        [zstd_bin, "-dc", str(archive)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        start_new_session=True,
    )
    try:
        assert proc.stdout is not None
        with tarfile.open(fileobj=proc.stdout, mode="r|") as tf:
            yield tf
        with contextlib.suppress(OSError):
            while proc.stdout.read(65536):
                pass
        proc.stdout.close()
        zstd_err = proc.stderr.read() if proc.stderr is not None else b""
        if proc.stderr is not None:
            proc.stderr.close()
        rc = proc.wait()
    except BaseException:
        if proc.poll() is None:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(proc.pid, signal.SIGKILL)
            with contextlib.suppress(OSError):
                proc.wait()
        for stream in (proc.stdout, proc.stderr):
            if stream is not None:
                with contextlib.suppress(OSError):
                    stream.close()
        raise
    if rc != 0:
        detail = zstd_err.decode("utf-8", errors="replace").strip()
        raise ValidationError(f"zstd decompression failed for {archive} (rc={rc}): {detail}")


def _scan_tar(
    tar_path: Path,
    root_name: str,
    *,
    forbidden_trace_prefixes: Sequence[str] = DEFAULT_FORBIDDEN_TRACE_PREFIXES,
) -> _TarScan:
    if tar_path.name.lower().endswith((".tar.zst", ".tzst")):
        with _open_zstd_tar_read(tar_path) as tf:
            return _scan_tarfile(tf, root_name, forbidden_trace_prefixes=forbidden_trace_prefixes)
    with tarfile.open(tar_path, "r:*") as tf:
        return _scan_tarfile(tf, root_name, forbidden_trace_prefixes=forbidden_trace_prefixes)


def _pin_is_mathlib(pin: RepoPin) -> bool:
    return pin.id == "mathlib4" or list(pin.metadata.get("scopes") or ()) == ["Mathlib"]


def _expects_mathlib(pin: RepoPin | None, receipt: PackReceipt | None) -> bool:
    if pin is not None:
        if pin.metadata.get("require_mathlib") is not None:
            return bool(pin.metadata["require_mathlib"])
        raw_ml = pin.metadata.get("mathlib_rev")
        return (raw_ml is not None and str(raw_ml).strip() != "") or _pin_is_mathlib(pin)
    if receipt is not None:
        raw_ml = receipt.metadata.get("mathlib_rev")
        return (raw_ml is not None and str(raw_ml).strip() != "") or receipt.repo_id == "mathlib4"
    return False


class ArchiveVerifier(ABC):
    """Template-method base verifier shared by `RepoPackVerifier` and `BaseLayerVerifier`.

    Centralizes receipt file checks, streaming tar inspection, `.trace`/`.olean` pairing,
    `.lake/packages/*/.git` preservation, and trace relocatability checks.
    """

    def __init__(
        self,
        *,
        require_receipt: bool = True,
        check_sha256: bool = False,
        allow_missing_artifacts: bool = False,
        allow_non_relocatable_traces: bool = False,
        forbidden_trace_prefixes: Sequence[str] = DEFAULT_FORBIDDEN_TRACE_PREFIXES,
        root_name: str | None = None,
    ) -> None:
        self.require_receipt = require_receipt
        self.check_sha256 = check_sha256
        self.allow_missing_artifacts = allow_missing_artifacts
        self.allow_non_relocatable_traces = allow_non_relocatable_traces
        self.forbidden_trace_prefixes = tuple(forbidden_trace_prefixes)
        self.root_name = root_name

    @abstractmethod
    def _default_root_name(self, tar_path: Path) -> str:
        """Infer expected archive root directory name before reading any receipt."""

    @abstractmethod
    def _load_receipt(self, tar_path: Path) -> ArchiveReceipt:
        """Read and parse the `.tar.ok` receipt for this archive kind."""

    def _check_receipt_extra(self, receipt: ArchiveReceipt, errors: list[str]) -> None:
        """Optional subclass-specific receipt validation."""

    @abstractmethod
    def _check_specific(
        self,
        root_name: str,
        scan: _TarScan,
        receipt: ArchiveReceipt | None,
        errors: list[str],
        warnings: list[str],
    ) -> None:
        """Subclass-specific archive invariants (e.g. Mathlib pin vs manifest hash)."""

    @abstractmethod
    def _build_report(
        self,
        tar_path: Path,
        root_name: str,
        scan: _TarScan | None,
        receipt: ArchiveReceipt | None,
        errors: list[str],
        warnings: list[str],
    ) -> ArchiveVerificationReport:
        """Construct the typed verification report."""

    def _check_common_structure(
        self,
        root_name: str,
        scan: _TarScan,
        errors: list[str],
        warnings: list[str],
    ) -> None:
        if not scan.has_tc:
            errors.append(f"missing {root_name}/lean-toolchain")
        if scan.trace_count == 0:
            errors.append(
                f"no Lake *.trace files under {root_name}/.lake/build/lib/lean/ "
                f"or {root_name}/.lake/packages/*/.lake/build/lib/lean/"
            )
        else:
            missing = sorted(scan.trace_stems - scan.olean_stems)
            if missing:
                shown = ", ".join(m.removeprefix(f"{root_name}/") for m in missing[:3])
                more = f" (+{len(missing) - 3} more)" if len(missing) > 3 else ""
                msg = (
                    f"{len(missing)} Lake module trace(s) have no matching .olean in {root_name}: {shown}{more} "
                    "(artifact cache without restore? set LAKE_RESTORE_ARTIFACTS=true before packing)"
                )
                (warnings if self.allow_missing_artifacts else errors).append(msg)

        if scan.has_root_git:
            warnings.append(f"root git metadata {root_name}/.git is present (pack-repo should exclude it)")

        if scan.has_any_pkgs:
            git_required: set[str] | None = None
            if scan.manifest_bytes is not None:
                try:
                    m_obj = json.loads(scan.manifest_bytes.decode("utf-8"))
                    raw_pkgs = m_obj.get("packages", []) if isinstance(m_obj, Mapping) else []
                    if isinstance(raw_pkgs, list):
                        git_required = {
                            e["name"]
                            for e in raw_pkgs
                            if isinstance(e, Mapping)
                            and isinstance(e.get("name"), str)
                            and e["name"] in scan.seen_pkgs
                            and e.get("type", "git") == "git"
                        }
                except (UnicodeDecodeError, json.JSONDecodeError):
                    git_required = None
            if git_required is not None:
                missing_git = sorted(git_required - scan.pkgs_with_git)
                if missing_git:
                    errors.append(
                        f"missing .lake/packages/<pkg>/.git metadata in {root_name} for git package(s): "
                        f"{', '.join(missing_git)} (never use bare --exclude=.git; Lake will re-clone packages)"
                    )
            elif not scan.has_pkg_git:
                errors.append(f"missing .lake/packages/*/.git metadata in {root_name} (never use bare --exclude=.git)")

    def _check_relocatability(
        self,
        root_name: str,
        scan: _TarScan,
        errors: list[str],
        warnings: list[str],
    ) -> None:
        if not scan.non_relocatable_traces:
            return
        shown = ", ".join(scan.non_relocatable_traces[:3])
        more = f" (+{len(scan.non_relocatable_traces) - 3} more)" if len(scan.non_relocatable_traces) > 3 else ""
        msg = (
            f"{len(scan.non_relocatable_traces)} non-relocatable Lake trace(s) in {root_name} embed "
            f"host/ephemeral build paths: {shown}{more} "
            "(lake setup-file will attempt to rewrite read-only shared layers)"
        )
        (warnings if self.allow_non_relocatable_traces else errors).append(msg)

    def verify(self, archive: Path | str) -> ArchiveVerificationReport:
        tar_path = Path(archive)
        root_name = self.root_name or self._default_root_name(tar_path)
        errors: list[str] = []
        warnings: list[str] = []

        if not tar_path.is_file():
            errors.append(f"archive does not exist: {tar_path}")
            return self._build_report(tar_path, root_name, None, None, errors, warnings)

        receipt: ArchiveReceipt | None = None
        if self.require_receipt:
            try:
                receipt = self._load_receipt(tar_path)
                root_name = receipt.archive_name
                rcpt_errors = receipt.verify_archive_file(tar_path, check_sha256=self.check_sha256)
                self._check_receipt_extra(receipt, rcpt_errors)
                for err in rcpt_errors:
                    errors.append(f"receipt check failed: {err}")
            except (ValidationError, OSError, json.JSONDecodeError) as exc:
                errors.append(f"receipt check failed: {exc}")

        try:
            scan = _scan_tar(tar_path, root_name, forbidden_trace_prefixes=self.forbidden_trace_prefixes)
        except (tarfile.TarError, EOFError, OSError, ValidationError) as exc:
            errors.append(f"failed to read tar archive: {exc}")
            return self._build_report(tar_path, root_name, None, receipt, errors, warnings)

        self._check_common_structure(root_name, scan, errors, warnings)
        self._check_relocatability(root_name, scan, errors, warnings)
        self._check_specific(root_name, scan, receipt, errors, warnings)

        if receipt is not None and receipt.entry_count is not None and receipt.entry_count != scan.entry_count:
            errors.append(f"entry_count mismatch: receipt={receipt.entry_count} actual={scan.entry_count}")

        return self._build_report(tar_path, root_name, scan, receipt, errors, warnings)


class RepoPackVerifier(ArchiveVerifier):
    """Verifier for immutable Lean repo pack tarballs (`<pack>.tar`)."""

    def __init__(
        self,
        *,
        pin: RepoPin | None = None,
        require_receipt: bool = True,
        check_sha256: bool = False,
        require_mathlib: bool | None = None,
        allow_missing_artifacts: bool = False,
        allow_non_relocatable_traces: bool = False,
        forbidden_trace_prefixes: Sequence[str] = DEFAULT_FORBIDDEN_TRACE_PREFIXES,
        root_name: str | None = None,
    ) -> None:
        super().__init__(
            require_receipt=require_receipt,
            check_sha256=check_sha256,
            allow_missing_artifacts=allow_missing_artifacts,
            allow_non_relocatable_traces=allow_non_relocatable_traces,
            forbidden_trace_prefixes=forbidden_trace_prefixes,
            root_name=root_name,
        )
        self.pin = pin
        self.require_mathlib = require_mathlib

    def _default_root_name(self, tar_path: Path) -> str:
        return self.pin.pack if self.pin is not None else _strip_archive_suffix(tar_path.name)

    def _load_receipt(self, tar_path: Path) -> PackReceipt:
        return read_pack_receipt(tar_path)

    def _check_receipt_extra(self, receipt: ArchiveReceipt, errors: list[str]) -> None:
        assert isinstance(receipt, PackReceipt)
        if self.pin is not None:
            if receipt.pack != self.pin.pack:
                errors.append(f"pack name mismatch: receipt={receipt.pack!r} pin={self.pin.pack!r}")
            if receipt.commit != self.pin.commit:
                errors.append(f"commit mismatch: receipt={receipt.commit!r} pin={self.pin.commit!r}")
            if receipt.lean_toolchain != self.pin.lean_toolchain:
                errors.append(f"toolchain mismatch: receipt={receipt.lean_toolchain!r} pin={self.pin.lean_toolchain!r}")

    def _mathlib_required(self, receipt: ArchiveReceipt | None) -> bool:
        pack_rcpt = receipt if isinstance(receipt, PackReceipt) else None
        return self.require_mathlib if self.require_mathlib is not None else _expects_mathlib(self.pin, pack_rcpt)

    def _check_specific(
        self,
        root_name: str,
        scan: _TarScan,
        receipt: ArchiveReceipt | None,
        errors: list[str],
        warnings: list[str],
    ) -> None:
        del warnings
        is_ml = (_pin_is_mathlib(self.pin) if self.pin is not None else False) or scan.has_mathlib_root
        has_ml = scan.has_mathlib_root if is_ml else (scan.has_mathlib_dep or scan.has_mathlib_root)
        if self._mathlib_required(receipt) and not has_ml:
            errors.append(f"missing Mathlib root or .lake/packages/mathlib dependency in {root_name}")

        expected_tc = self.pin.lean_toolchain if self.pin is not None else (receipt.lean_toolchain if receipt else None)
        if expected_tc and scan.tc_text is not None:
            try:
                tc_mismatch = full_toolchain_string(scan.tc_text) != full_toolchain_string(expected_tc)
            except ValidationError:
                tc_mismatch = scan.tc_text != expected_tc
            if tc_mismatch:
                errors.append(f"lean-toolchain content {scan.tc_text!r} != expected {expected_tc!r}")

    def _build_report(
        self,
        tar_path: Path,
        root_name: str,
        scan: _TarScan | None,
        receipt: ArchiveReceipt | None,
        errors: list[str],
        warnings: list[str],
    ) -> PackVerificationReport:
        ml_req = self._mathlib_required(receipt)
        if scan is None:
            return PackVerificationReport(
                tar_path, False, root_name, 0, 0, False, False, False, False,
                ml_req, tuple(errors), tuple(warnings),
            )
        is_ml = (_pin_is_mathlib(self.pin) if self.pin is not None else False) or scan.has_mathlib_root
        has_ml = scan.has_mathlib_root if is_ml else (scan.has_mathlib_dep or scan.has_mathlib_root)
        return PackVerificationReport(
            tar_path, not errors, root_name, scan.entry_count, scan.trace_count,
            scan.has_tc, has_ml, scan.has_pkg_git, scan.has_root_git,
            ml_req, tuple(errors), tuple(warnings), tuple(scan.non_relocatable_traces),
        )


class BaseLayerVerifier(ArchiveVerifier):
    """Verifier for immutable shared base dependency layer tarballs (`<layer>.tar`)."""

    def _default_root_name(self, tar_path: Path) -> str:
        return _strip_archive_suffix(tar_path.name)

    def _load_receipt(self, tar_path: Path) -> BaseLayerReceipt:
        return BaseLayerReceipt.from_dict(json.loads(_ok_path(tar_path).read_text(encoding="utf-8")))

    def _check_specific(
        self,
        root_name: str,
        scan: _TarScan,
        receipt: ArchiveReceipt | None,
        errors: list[str],
        warnings: list[str],
    ) -> None:
        del warnings
        if not scan.has_manifest:
            errors.append(f"missing {root_name}/lake-manifest.json")
        if isinstance(receipt, BaseLayerReceipt):
            if scan.tc_text is not None:
                try:
                    if full_toolchain_string(scan.tc_text) != receipt.lean_toolchain:
                        errors.append(f"lean-toolchain {scan.tc_text!r} != receipt {receipt.lean_toolchain!r}")
                except ValidationError as exc:
                    errors.append(f"invalid lean-toolchain {scan.tc_text!r}: {exc}")
            if scan.manifest_bytes is not None:
                actual_msha = hashlib.sha256(scan.manifest_bytes).hexdigest()
                if actual_msha != receipt.manifest_sha256:
                    errors.append(f"lake-manifest.json sha256 {actual_msha} != receipt {receipt.manifest_sha256}")

    def _build_report(
        self,
        tar_path: Path,
        root_name: str,
        scan: _TarScan | None,
        receipt: ArchiveReceipt | None,
        errors: list[str],
        warnings: list[str],
    ) -> BaseLayerVerificationReport:
        del receipt
        if scan is None:
            return BaseLayerVerificationReport(
                tar_path, False, root_name, 0, 0, False, False, False, False,
                tuple(errors), tuple(warnings),
            )
        return BaseLayerVerificationReport(
            tar_path, not errors, root_name, scan.entry_count, scan.trace_count,
            scan.has_tc, scan.has_manifest, scan.has_pkg_git, scan.has_root_git,
            tuple(errors), tuple(warnings), tuple(scan.non_relocatable_traces),
        )


def verify_pack_tar(
    archive: Path | str,
    *,
    pin: RepoPin | None = None,
    require_receipt: bool = True,
    check_sha256: bool = False,
    require_mathlib: bool | None = None,
    allow_missing_artifacts: bool = False,
    allow_non_relocatable_traces: bool = False,
    forbidden_trace_prefixes: Sequence[str] = DEFAULT_FORBIDDEN_TRACE_PREFIXES,
) -> PackVerificationReport:
    """Verify structural & relocatability invariants of an immutable Lean repo pack tar."""
    report = RepoPackVerifier(
        pin=pin,
        require_receipt=require_receipt,
        check_sha256=check_sha256,
        require_mathlib=require_mathlib,
        allow_missing_artifacts=allow_missing_artifacts,
        allow_non_relocatable_traces=allow_non_relocatable_traces,
        forbidden_trace_prefixes=forbidden_trace_prefixes,
    ).verify(archive)
    assert isinstance(report, PackVerificationReport)
    return report


def verify_base_layer_tar(
    archive: Path | str,
    *,
    require_receipt: bool = True,
    check_sha256: bool = False,
    allow_missing_artifacts: bool = False,
    allow_non_relocatable_traces: bool = False,
    forbidden_trace_prefixes: Sequence[str] = DEFAULT_FORBIDDEN_TRACE_PREFIXES,
) -> BaseLayerVerificationReport:
    """Verify structural & relocatability invariants of an immutable shared base dependency layer tar."""
    report = BaseLayerVerifier(
        require_receipt=require_receipt,
        check_sha256=check_sha256,
        allow_missing_artifacts=allow_missing_artifacts,
        allow_non_relocatable_traces=allow_non_relocatable_traces,
        forbidden_trace_prefixes=forbidden_trace_prefixes,
    ).verify(archive)
    assert isinstance(report, BaseLayerVerificationReport)
    return report


# ---------------------------------------------------------------------------
# Base-layer compatibility & thin workspace composition
# ---------------------------------------------------------------------------


def check_layer_compatibility(base_dir: Path | str, project_dir: Path | str) -> LayerCompatibilityReport:
    """Verify exact toolchain & pinned dependency compatibility between `base_dir` and `project_dir`."""
    base, proj = Path(base_dir), Path(project_dir)
    base_tc, proj_tc = _read_toolchain(base), _read_toolchain(proj)
    errors: list[str] = []
    warnings: list[str] = []
    tc_match = base_tc == proj_tc
    if not tc_match:
        errors.append(f"toolchain mismatch: base={base_tc} project={proj_tc}")

    base_manifest = base / "lake-manifest.json"
    if not base_manifest.is_file():
        errors.append(f"base layer missing lake-manifest.json: {base_manifest}")
        return LayerCompatibilityReport(False, tc_match, False, base_tc, proj_tc, errors=tuple(errors))

    _, base_pkgs = parse_lake_manifest(base_manifest)
    proj_manifest = proj / "lake-manifest.json"
    if not proj_manifest.is_file():
        warnings.append("project has no lake-manifest.json yet; base layer manifest will seed dependencies")
        return LayerCompatibilityReport(
            not errors, tc_match, False, base_tc, proj_tc,
            extra_base_packages=tuple(sorted(base_pkgs)), errors=tuple(errors), warnings=tuple(warnings),
        )

    _, proj_pkgs = parse_lake_manifest(proj_manifest)
    missing: list[str] = []
    mismatched: list[str] = []
    for name, pin in sorted(proj_pkgs.items()):
        if name not in base_pkgs:
            missing.append(name)
            continue
        bpin = base_pkgs[name]
        diffs = []
        if bpin.rev != pin.rev:
            diffs.append(f"rev project={pin.rev} != base={bpin.rev}")
        if bpin.pkg_type is not None and pin.pkg_type is not None and bpin.pkg_type != pin.pkg_type:
            diffs.append(f"type project={pin.pkg_type} != base={bpin.pkg_type}")
        if bpin.url is not None and pin.url is not None and bpin.url != pin.url:
            diffs.append(f"url project={pin.url} != base={bpin.url}")
        if (bpin.sub_dir or None) != (pin.sub_dir or None):
            diffs.append(f"subDir project={pin.sub_dir!r} != base={bpin.sub_dir!r}")
        if diffs:
            mismatched.append(f"{name} ({'; '.join(diffs)})")

    if missing:
        errors.append(f"project depends on package(s) missing from base layer: {', '.join(missing)}")
    if mismatched:
        errors.append(f"dependency revision mismatch against base layer: {', '.join(mismatched)}")
    return LayerCompatibilityReport(
        not errors, tc_match, not missing and not mismatched, base_tc, proj_tc,
        tuple(missing), tuple(mismatched), tuple(sorted(set(base_pkgs) - set(proj_pkgs))),
        tuple(errors), tuple(warnings),
    )


def _validate_exclude_paths(exclude: Sequence[str]) -> set[str]:
    excluded: set[str] = set()
    for rel in exclude:
        rp = PurePosixPath(rel)
        if rp.is_absolute() or not rp.parts or ".." in rp.parts:
            raise ValidationError(f"compose exclude must be a project-relative path without '..': {rel!r}")
        excluded.add(rp.as_posix())
    return excluded


def _copy_thin_project(project_dir: Path, destination: Path, exclude: Sequence[str] = ()) -> None:
    """Copy thin project sources (excluding `.lake`, `.git`, `.lk-tree.ok`, and `exclude`), refusing symlinks."""
    excluded = {PurePosixPath(e).as_posix() for e in exclude}

    def is_excluded(path: Path) -> bool:
        return path.relative_to(project_dir).as_posix() in excluded

    for entry in sorted(project_dir.iterdir()):
        if entry.name in (".lake", ".git", _STAGE_OK_SENTINEL) or is_excluded(entry):
            continue
        dst = destination / entry.name
        if entry.is_symlink():
            raise ValidationError(f"refusing symlink in thin project overlay: {entry}")
        if entry.is_dir():
            def reject_links(directory: str, names: list[str]) -> list[str]:
                skipped = [name for name in names if is_excluded(Path(directory) / name)]
                for name in names:
                    if name not in skipped and (Path(directory) / name).is_symlink():
                        raise ValidationError(f"refusing nested symlink: {directory}/{name}")
                return skipped

            shutil.copytree(entry, dst, ignore=reject_links, symlinks=True)
        else:
            shutil.copy2(entry, dst)


def _assert_tree_has_no_symlinks(root: Path, excluded: set[str]) -> None:
    for dirpath, dirnames, filenames in os.walk(root):
        cur = Path(dirpath)
        rel_dir = cur.relative_to(root)
        kept_dirs: list[str] = []
        for d in sorted(dirnames):
            p = cur / d
            rel = (rel_dir / d).as_posix() if rel_dir != Path(".") else d
            if d in (".lake", ".git", _STAGE_OK_SENTINEL) and rel_dir == Path("."):
                continue
            if rel in excluded:
                continue
            if p.is_symlink():
                raise ValidationError(f"refusing symlink in thin project overlay: {p}")
            kept_dirs.append(d)
        dirnames[:] = kept_dirs
        for f in sorted(filenames):
            p = cur / f
            rel = (rel_dir / f).as_posix() if rel_dir != Path(".") else f
            if rel_dir == Path(".") and f == _STAGE_OK_SENTINEL:
                continue
            if rel in excluded:
                continue
            if p.is_symlink():
                raise ValidationError(f"refusing symlink in thin project overlay: {p}")


def _materialize_tree(
    source_dir: Path,
    destination: Path,
    *,
    mode: MaterializeMode = "copy",
    exclude: Sequence[str] = (),
    verified_symlink_free: bool = False,
) -> None:
    """Populate `destination` from `source_dir` using copy, reflink (CoW), or hardlink."""
    if mode not in ("copy", "hardlink", "reflink"):
        raise ValidationError(f"unsupported source materialization mode: {mode!r}")
    excluded = _validate_exclude_paths(exclude) if exclude else set()
    if mode == "copy" or excluded:
        if mode == "copy":
            _copy_thin_project(source_dir, destination, exclude)
            return
        # When nested excludes are requested with hardlink/reflink, check symlinks and copy per non-excluded entry.
        if not verified_symlink_free:
            _assert_tree_has_no_symlinks(source_dir, excluded)
        copy_fn = _hardlink_copy if mode == "hardlink" else _reflink_copy
        for dirpath, dirnames, filenames in os.walk(source_dir):
            cur = Path(dirpath)
            rel_dir = cur.relative_to(source_dir)
            kept: list[str] = []
            for d in sorted(dirnames):
                rel = (rel_dir / d).as_posix() if rel_dir != Path(".") else d
                if (rel_dir == Path(".") and d in (".lake", ".git", _STAGE_OK_SENTINEL)) or rel in excluded:
                    continue
                if not any(ex.startswith(rel + "/") for ex in excluded):
                    dst_sub = destination / rel
                    dst_sub.parent.mkdir(parents=True, exist_ok=True)
                    copy_fn(cur / d, dst_sub)
                else:
                    (destination / rel).mkdir(parents=True, exist_ok=True)
                    kept.append(d)
            dirnames[:] = kept
            for f in sorted(filenames):
                rel = (rel_dir / f).as_posix() if rel_dir != Path(".") else f
                if (rel_dir == Path(".") and f == _STAGE_OK_SENTINEL) or rel in excluded:
                    continue
                dst_f = destination / rel
                dst_f.parent.mkdir(parents=True, exist_ok=True)
                copy_fn(cur / f, dst_f)
        return

    if not verified_symlink_free:
        _assert_tree_has_no_symlinks(source_dir, excluded)
    copy_fn = _hardlink_copy if mode == "hardlink" else _reflink_copy
    for entry in sorted(source_dir.iterdir()):
        if entry.name in (".lake", ".git", _STAGE_OK_SENTINEL):
            continue
        copy_fn(entry, destination / entry.name)


def _resolve_git_dir(source_dir: Path) -> Path | None:
    """Resolve `.git` directory for both normal clones and git worktrees."""
    dot_git = source_dir / ".git"
    if dot_git.is_dir():
        return dot_git
    if dot_git.is_file():
        text = dot_git.read_text(encoding="utf-8", errors="replace").strip()
        if text.startswith("gitdir:"):
            raw = text[len("gitdir:") :].strip()
            gd = Path(raw)
            if not gd.is_absolute():
                gd = (source_dir / gd).resolve()
            if gd.is_dir():
                return gd
    return None


def _hash_tree_stat_fingerprint(source_dir: Path, excluded: set[str], h: Any) -> None:
    for dirpath, dirnames, filenames in os.walk(source_dir):
        cur = Path(dirpath)
        rel_dir = cur.relative_to(source_dir)
        kept: list[str] = []
        for d in sorted(dirnames):
            rel = (rel_dir / d).as_posix() if rel_dir != Path(".") else d
            if (rel_dir == Path(".") and d in (".lake", ".git", _STAGE_OK_SENTINEL)) or rel in excluded:
                continue
            kept.append(d)
        dirnames[:] = kept
        for f in sorted(filenames):
            rel = (rel_dir / f).as_posix() if rel_dir != Path(".") else f
            if (rel_dir == Path(".") and f == _STAGE_OK_SENTINEL) or rel in excluded:
                continue
            try:
                st = (cur / f).lstat()
            except OSError:
                continue
            h.update(f"{rel}:{st.st_size}:{st.st_mtime_ns}\x00".encode("utf-8"))


def _derive_source_mirror_key(source_dir: Path, exclude: Sequence[str] = ()) -> str:
    """Derive a sound mirror cache key (supports git clones, worktrees, dirty trees, and non-git dirs).

    Pass an explicit `key=` (e.g. a pinned commit SHA) to `SourceMirrorTree` on immutable
    shared-FS checkouts to avoid any working-tree stat calls.
    """
    h = hashlib.sha256()
    excluded = {PurePosixPath(e).as_posix() for e in exclude}
    h.update(str(source_dir.resolve()).encode("utf-8"))
    h.update(b"\x00")
    for ex in sorted(excluded):
        h.update(ex.encode("utf-8"))
        h.update(b"\x00")

    git_dir = _resolve_git_dir(source_dir)
    if git_dir is not None:
        git_head = git_dir / "HEAD"
        if git_head.is_file():
            head_text = git_head.read_text(encoding="utf-8", errors="replace").strip()
            h.update(b"HEAD:")
            h.update(head_text.encode("utf-8"))
            if head_text.startswith("ref: "):
                ref_rel = head_text[5:].strip()
                # Worktrees share refs/packed-refs via `commondir` if present.
                commondir_file = git_dir / "commondir"
                ref_root = git_dir
                if commondir_file.is_file():
                    cd_raw = commondir_file.read_text(encoding="utf-8", errors="replace").strip()
                    cand_root = Path(cd_raw)
                    ref_root = cand_root if cand_root.is_absolute() else (git_dir / cand_root).resolve()
                ref_path = ref_root / ref_rel
                if ref_path.is_file():
                    h.update(b":")
                    h.update(ref_path.read_bytes().strip())
                else:
                    packed = ref_root / "packed-refs"
                    if packed.is_file():
                        for line in packed.read_text(encoding="utf-8", errors="replace").splitlines():
                            parts = line.split()
                            if len(parts) == 2 and parts[1] == ref_rel:
                                h.update(b":")
                                h.update(parts[0].encode("utf-8"))
                                break
        # Fold dirty/untracked file stats so uncommitted edits never serve a stale mirror.
        git_bin = shutil.which("git")
        if git_bin is not None:
            res = subprocess.run(
                [git_bin, "-C", str(source_dir), "status", "--porcelain", "-z", "--untracked-files=normal"],
                capture_output=True,
            )
            if res.returncode == 0:
                if res.stdout:
                    h.update(b"DIRTY:")
                    for entry in res.stdout.split(b"\x00"):
                        if len(entry) < 4:
                            continue
                        status_code = entry[:2]
                        rel_str = entry[3:].decode("utf-8", errors="replace")
                        if rel_str in excluded or any(rel_str.startswith(ex + "/") for ex in excluded):
                            continue
                        h.update(status_code)
                        h.update(b":")
                        h.update(rel_str.encode("utf-8"))
                        p = source_dir / rel_str
                        if p.exists():
                            st = p.lstat()
                            h.update(f":{st.st_size}:{st.st_mtime_ns}".encode("utf-8"))
                        h.update(b"\x00")
            else:
                _hash_tree_stat_fingerprint(source_dir, excluded, h)
        else:
            _hash_tree_stat_fingerprint(source_dir, excluded, h)
    else:
        _hash_tree_stat_fingerprint(source_dir, excluded, h)

    for marker in ("lean-toolchain", "lake-manifest.json"):
        mp = source_dir / marker
        if mp.is_file():
            h.update(marker.encode("utf-8"))
            h.update(b":")
            h.update(mp.read_bytes())
    return h.hexdigest()[:12]


class NodeLocalTree(ABC):
    """Base abstraction for an immutable tree staged once per compute node onto `/scr`.

    Subclasses implement `_populate_stage()` to fill a temporary staging directory once
    under `fcntl.flock`, after which concurrent workers materialize local views directly
    from node-local NVMe without hitting Lustre/GPFS metadata servers.
    """

    @property
    @abstractmethod
    def stage_dir(self) -> Path:
        """Final node-local directory path for this immutable tree."""

    @property
    def lock_path(self) -> Path:
        return self.stage_dir.parent / f".{self.stage_dir.name}.lock"

    @property
    def _is_verified_symlink_free(self) -> bool:
        return False

    @abstractmethod
    def _populate_stage(self, stage_tmp: Path) -> None:
        """Populate `stage_tmp` with the immutable tree contents (called under flock)."""

    def stage(self) -> Path:
        """Ensure this tree is staged on node-local storage (once per node under flock)."""
        target = self.stage_dir
        sentinel = target / _STAGE_OK_SENTINEL
        if sentinel.is_file():
            return target
        target.parent.mkdir(parents=True, exist_ok=True)
        with self.lock_path.open("a+") as lock_fh:
            fcntl.flock(lock_fh.fileno(), fcntl.LOCK_EX)
            try:
                if sentinel.is_file():
                    return target
                stage_tmp = Path(tempfile.mkdtemp(prefix=f".{target.name}.staging-", dir=target.parent))
                try:
                    self._populate_stage(stage_tmp)
                    (stage_tmp / _STAGE_OK_SENTINEL).write_text("ok\n", encoding="utf-8")
                    if target.exists():
                        shutil.rmtree(target)
                    stage_tmp.rename(target)
                except BaseException:
                    shutil.rmtree(stage_tmp, ignore_errors=True)
                    raise
            finally:
                fcntl.flock(lock_fh.fileno(), fcntl.LOCK_UN)
        return target

    def materialize(
        self,
        destination: Path | str,
        *,
        mode: MaterializeMode = "reflink",
        exclude: Sequence[str] = (),
    ) -> Path:
        """Materialize a per-worker view of this tree at `destination`."""
        staged = self.stage()
        dst = Path(destination).resolve()
        dst.mkdir(parents=True, exist_ok=True)
        _materialize_tree(
            staged,
            dst,
            mode=mode,
            exclude=exclude,
            verified_symlink_free=self._is_verified_symlink_free,
        )
        return dst


class DirectSourceTree(NodeLocalTree):
    """No-staging wrapper for a source directory that is already node-local."""

    def __init__(self, source_dir: Path | str) -> None:
        self.source_dir = Path(source_dir).resolve()

    @property
    def stage_dir(self) -> Path:
        return self.source_dir

    def _populate_stage(self, stage_tmp: Path) -> None:  # pragma: no cover - direct tree never stages
        del stage_tmp

    def stage(self) -> Path:
        return self.source_dir


class SourceMirrorTree(NodeLocalTree):
    """Mirrors a shared-FS repo checkout (e.g. mathlib4 on Lustre/GPFS) once per node onto `/scr`."""

    def __init__(
        self,
        source_dir: Path | str,
        mirror_root: Path | str,
        *,
        key: str | None = None,
        exclude: Sequence[str] = (),
    ) -> None:
        self.source_dir = Path(source_dir).resolve()
        self.mirror_root = Path(mirror_root).resolve()
        self.exclude = tuple(sorted(_validate_exclude_paths(exclude))) if exclude else ()
        slug = re.sub(r"[^A-Za-z0-9._-]+", "_", self.source_dir.name).strip("_") or "repo"
        eff_key = validate_identifier(key, "mirror_key") if key is not None else _derive_source_mirror_key(self.source_dir, self.exclude)
        self._stage_dir = self.mirror_root / f"{slug}-{eff_key}"

    @property
    def stage_dir(self) -> Path:
        return self._stage_dir

    @property
    def _is_verified_symlink_free(self) -> bool:
        return True

    def _populate_stage(self, stage_tmp: Path) -> None:
        _copy_thin_project(self.source_dir, stage_tmp, exclude=self.exclude)


class TarLayerTree(NodeLocalTree):
    """Stages an immutable archive pack or base dependency layer once per node onto `/scr`."""

    def __init__(
        self,
        archive: Path | str,
        layers_root: Path | str,
        *,
        key: str | None = None,
        strip_components: int = 1,
    ) -> None:
        self.archive = Path(archive).resolve()
        self.layers_root = Path(layers_root).resolve()
        self.strip_components = validate_non_negative_int(strip_components, "strip_components")
        base_name = _strip_archive_suffix(self.archive.name)
        slug = re.sub(r"[^A-Za-z0-9._-]+", "_", base_name).strip("_") or "layer"
        if key is not None:
            eff_key = validate_identifier(key, "layer_key")
        else:
            ok_file = _ok_path(self.archive)
            sha = None
            if ok_file.is_file():
                try:
                    raw = json.loads(ok_file.read_text(encoding="utf-8"))
                    if isinstance(raw, Mapping) and isinstance(raw.get("sha256"), str) and raw["sha256"]:
                        sha = raw["sha256"][:12]
                except (OSError, json.JSONDecodeError):
                    sha = None
            if sha is not None:
                eff_key = sha
            else:
                st = self.archive.stat()
                eff_key = hashlib.sha256(f"{self.archive}:{st.st_size}:{st.st_mtime_ns}".encode("utf-8")).hexdigest()[:12]
        self._stage_dir = self.layers_root / f"{slug}-{eff_key}"

    @property
    def stage_dir(self) -> Path:
        return self._stage_dir

    def _populate_stage(self, stage_tmp: Path) -> None:
        extract_archive_portable(self.archive, stage_tmp, strip_components=self.strip_components)


def compose_layered_workspace(
    base_dir: Path | str | NodeLocalTree,
    project_dir: Path | str | NodeLocalTree,
    destination: Path | str,
    *,
    strict_manifest: bool = True,
    private_lake: bool = False,
    exclude: Sequence[str] = (),
    shared_packages_dir: Path | str | None = None,
    source_mirror_root: Path | str | None = None,
    source_mirror_key: str | None = None,
    source_mode: MaterializeMode | None = None,
) -> LayeredWorkspace:
    """Compose an unpacked immutable base layer with a thin project checkout on `/scr`.

    When `source_mirror_root` is provided (or `project_dir` is a `SourceMirrorTree`),
    the source checkout is mirrored once per compute node under `flock` and materialized
    via `source_mode` (default `"reflink"` for copy-on-write NVMe isolation, or `"hardlink"`
    for read-only / `replace_file`-aware callers), eliminating Lustre/GPFS contention.
    """
    base = base_dir.stage() if isinstance(base_dir, NodeLocalTree) else Path(base_dir).resolve()
    dst = Path(destination).resolve()
    if dst.exists() and any(dst.iterdir()):
        raise FileExistsError(f"refusing to compose into non-empty workspace: {dst}")

    shared_pkgs: Path | None = None
    if shared_packages_dir is not None:
        shared_pkgs = Path(shared_packages_dir).resolve()
        if not shared_pkgs.is_dir():
            raise ValidationError(f"shared_packages_dir does not exist or is not a directory: {shared_pkgs}")

    _validate_exclude_paths(exclude)

    source_tree: NodeLocalTree
    if isinstance(project_dir, NodeLocalTree):
        source_tree = project_dir
        eff_mode: MaterializeMode = source_mode or ("reflink" if not isinstance(project_dir, DirectSourceTree) else "copy")
    elif source_mirror_root is not None:
        source_tree = SourceMirrorTree(project_dir, source_mirror_root, key=source_mirror_key, exclude=exclude)
        eff_mode = source_mode or "reflink"
    else:
        source_tree = DirectSourceTree(project_dir)
        eff_mode = source_mode or "copy"

    proj = source_tree.stage()
    compat = check_layer_compatibility(base, proj)
    if not compat.compatible:
        raise ValidationError(f"incompatible base layer: {'; '.join(compat.errors)}")
    if strict_manifest and not compat.manifest_match and (proj / "lake-manifest.json").is_file():
        raise ValidationError(f"strict manifest check failed: {'; '.join(compat.errors)}")

    # Only pass excludes not already stripped during mirror staging.
    validated_excludes = _validate_exclude_paths(exclude)
    if isinstance(source_tree, SourceMirrorTree):
        mat_exclude: Sequence[str] = tuple(sorted(validated_excludes - set(source_tree.exclude)))
    else:
        mat_exclude = tuple(sorted(validated_excludes))
    source_tree.materialize(dst, mode=eff_mode, exclude=mat_exclude)
    if not (dst / "lake-manifest.json").is_file() and (base / "lake-manifest.json").is_file():
        shutil.copy2(base / "lake-manifest.json", dst / "lake-manifest.json")

    base_lake, dst_lake = base / ".lake", dst / ".lake"
    dst_lake.mkdir(exist_ok=True)
    if base_lake.is_dir():
        for entry in sorted(base_lake.iterdir()):
            if entry.name == "packages" and shared_pkgs is not None:
                os.symlink(shared_pkgs, dst_lake / "packages")
            elif private_lake or entry.name != "packages":
                _reflink_copy(entry, dst_lake / entry.name)
            else:
                _hardlink_copy(entry, dst_lake / entry.name)
    if shared_pkgs is not None and not (dst_lake / "packages").exists() and not (dst_lake / "packages").is_symlink():
        os.symlink(shared_pkgs, dst_lake / "packages")

    return LayeredWorkspace(
        workspace=dst,
        base_dir=base,
        project_dir=proj,
        packages_dir=dst_lake / "packages",
        lean_toolchain=compat.base_toolchain,
        base_digest=content_sha(dst, length=64),
        compatibility=compat,
    )


# ---------------------------------------------------------------------------
# Authoritative Lake source-root & module-path resolution
# ---------------------------------------------------------------------------


def _normalize_src_dir(raw: object) -> PurePosixPath | None:
    if not isinstance(raw, str):
        return None
    cleaned = raw.strip().replace("\\", "/")
    if not cleaned or cleaned == ".":
        return PurePosixPath(".")
    p = PurePosixPath(cleaned)
    return None if (p.is_absolute() or ".." in p.parts) else p


def project_source_roots(project_dir: Path | str) -> tuple[PurePosixPath, ...]:
    """Return authoritative relative Lean source roots from `lakefile.toml` or `lakefile.lean`, longest prefix first."""
    root = Path(project_dir)
    roots: list[PurePosixPath] = []
    seen: set[PurePosixPath] = set()

    def _add(p: PurePosixPath) -> None:
        if p not in seen:
            seen.add(p)
            roots.append(p)

    toml_path = root / "lakefile.toml"
    if toml_path.is_file():
        try:
            data = tomllib.loads(toml_path.read_text(encoding="utf-8"))
        except Exception:
            data = {}
        pkg_src = _normalize_src_dir(data.get("srcDir")) or PurePosixPath(".")
        if isinstance(data.get("lean_lib"), list):
            for entry in data["lean_lib"]:
                if not isinstance(entry, Mapping):
                    continue
                lib_src = _normalize_src_dir(entry.get("srcDir"))
                _add(lib_src if (lib_src is not None and pkg_src == PurePosixPath(".")) else (pkg_src / lib_src if lib_src is not None else pkg_src))
        if pkg_src != PurePosixPath("."):
            _add(pkg_src)

    lean_path = root / "lakefile.lean"
    if lean_path.is_file():
        try:
            text = lean_path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            text = ""
        for raw_dir in _LAKEFILE_LEAN_SRCDIR_RE.findall(text):
            norm = _normalize_src_dir(raw_dir)
            if norm is not None:
                _add(norm)

    _add(PurePosixPath("."))
    return tuple(sorted(roots, key=lambda p: (0 if p == PurePosixPath(".") else len(p.parts)), reverse=True))


def lean_file_to_module(
    project_dir: Path | str,
    rel_lean_path: str,
    *,
    source_roots: Sequence[PurePosixPath] | None = None,
) -> str | None:
    """Map a project-relative `.lean` POSIX path to its Lake module name using `project_source_roots`."""
    if not rel_lean_path.endswith(".lean"):
        return None
    rel = PurePosixPath(rel_lean_path)
    if rel.is_absolute() or ".." in rel.parts:
        return None
    roots = source_roots if source_roots is not None else project_source_roots(project_dir)
    for src_root in roots:
        if src_root == PurePosixPath("."):
            sub = rel
        elif rel.parts[: len(src_root.parts)] == src_root.parts and len(rel.parts) > len(src_root.parts):
            sub = PurePosixPath(*rel.parts[len(src_root.parts) :])
        else:
            continue
        stem = sub.as_posix()[: -len(".lean")]
        if stem:
            return stem.replace("/", ".")
    return None


def module_to_local_lean_path(
    project_dir: Path | str,
    module_name: str,
    *,
    source_roots: Sequence[PurePosixPath] | None = None,
) -> Path | None:
    """Resolve a Lean module name to its existing `.lean` source file under `project_dir` (respecting `srcDir`)."""
    root = Path(project_dir)
    rel_lean = Path(*module_name.split(".")).with_suffix(".lean")
    roots = source_roots if source_roots is not None else project_source_roots(root)
    for src_root in roots:
        cand = (root / rel_lean) if src_root == PurePosixPath(".") else (root / Path(src_root.as_posix()) / rel_lean)
        if cand.is_file():
            return cand
    return None


# ---------------------------------------------------------------------------
# Fail-closed portable archive extraction (including GNU tar 1.30 zstd stream)
# ---------------------------------------------------------------------------


def _validate_archive_member_path(name: str, *, context: str = "archive member") -> PurePosixPath:
    if "\x00" in name:
        raise ValidationError(f"unsafe {context} containing NUL byte: {name!r}")
    if name.startswith("/"):
        raise ValidationError(f"unsafe absolute {context} rejected: {name!r}")
    p = PurePosixPath(name)
    if p.is_absolute() or ".." in p.parts:
        raise ValidationError(f"unsafe path traversal in {context} rejected: {name!r}")
    return p


def _strip_member_parts(name: str, strip_components: int) -> str | None:
    p = _validate_archive_member_path(name)
    parts = [part for part in p.parts if part not in ("", ".")]
    return None if len(parts) <= strip_components else PurePosixPath(*parts[strip_components:]).as_posix()


def _assert_no_symlink_ancestors(root: Path, rel_posix: str) -> Path:
    cur = root
    parts = PurePosixPath(rel_posix).parts
    for part in parts[:-1]:
        cur = cur / part
        if cur.is_symlink():
            raise ValidationError(f"unsafe extraction through symlink parent rejected: {rel_posix!r}")
    target = cur / parts[-1]
    if target.is_symlink():
        raise ValidationError(f"unsafe overwrite of existing symlink rejected: {rel_posix!r}")
    return target


def _validate_tar_link_target(
    stage_root: Path,
    member_rel: str,
    linkname: str,
    *,
    is_hardlink: bool,
    strip_components: int,
) -> str:
    if "\x00" in linkname:
        raise ValidationError(f"unsafe link target containing NUL byte: {linkname!r}")
    if linkname.startswith("/"):
        raise ValidationError(f"unsafe absolute link target rejected: {member_rel!r} -> {linkname!r}")
    root_resolved = stage_root.resolve()
    if is_hardlink:
        stripped = _strip_member_parts(linkname, strip_components)
        if stripped is None:
            raise ValidationError(f"unsafe hardlink target stripped away: {member_rel!r} -> {linkname!r}")
        if not (root_resolved / stripped).resolve().is_relative_to(root_resolved):
            raise ValidationError(f"unsafe hardlink escaping destination: {member_rel!r} -> {linkname!r}")
        return stripped
    link_parent = (root_resolved / member_rel).parent
    if not Path(os.path.normpath(os.path.join(str(link_parent), linkname))).is_relative_to(root_resolved):
        raise ValidationError(f"unsafe symlink escaping destination: {member_rel!r} -> {linkname!r}")
    if not (link_parent / linkname).resolve().is_relative_to(root_resolved):
        raise ValidationError(f"unsafe chained symlink escaping destination: {member_rel!r} -> {linkname!r}")
    return linkname


def _extract_tar_stream_safely(tf: tarfile.TarFile, stage_root: Path, *, strip_components: int) -> None:
    """Allowlist-based tar extractor shared by all archive formats (regular files, dirs, validated links only)."""
    root_resolved = stage_root.resolve()
    extracted_symlinks: list[tuple[str, str]] = []

    for member in tf:
        _validate_archive_member_path(member.name)
        stripped = _strip_member_parts(member.name, strip_components)
        if stripped is None:
            continue
        if member.isdir():
            _assert_no_symlink_ancestors(root_resolved, stripped).mkdir(parents=True, exist_ok=True)
        elif member.isreg():
            target = _assert_no_symlink_ancestors(root_resolved, stripped)
            target.parent.mkdir(parents=True, exist_ok=True)
            src_stream = tf.extractfile(member)
            if src_stream is None:
                raise ValidationError(f"unable to read regular archive member: {member.name!r}")
            with src_stream, target.open("wb") as dst_stream:
                shutil.copyfileobj(src_stream, dst_stream, length=1024 * 1024)
            if safe_mode := (member.mode & 0o777):
                os.chmod(target, safe_mode)
        elif member.issym():
            new_link = _validate_tar_link_target(root_resolved, stripped, member.linkname, is_hardlink=False, strip_components=strip_components)
            target = _assert_no_symlink_ancestors(root_resolved, stripped)
            target.parent.mkdir(parents=True, exist_ok=True)
            os.symlink(new_link, target)
            extracted_symlinks.append((stripped, new_link))
        elif member.islnk():
            new_link = _validate_tar_link_target(root_resolved, stripped, member.linkname, is_hardlink=True, strip_components=strip_components)
            link_src = _assert_no_symlink_ancestors(root_resolved, new_link)
            if not link_src.is_file() or link_src.is_symlink():
                raise ValidationError(f"unsafe hardlink target is not an extracted regular file: {member.name!r} -> {member.linkname!r}")
            target = _assert_no_symlink_ancestors(root_resolved, stripped)
            target.parent.mkdir(parents=True, exist_ok=True)
            os.link(link_src, target)
        else:
            raise ValidationError(
                f"unsupported archive member type rejected (only regular files, directories, and validated links allowed): "
                f"{member.name!r} (type={member.type!r})"
            )

    for sym_rel, sym_target in extracted_symlinks:
        if not (root_resolved / sym_rel).resolve().is_relative_to(root_resolved):
            raise ValidationError(f"unsafe chained symlink escaping destination: {sym_rel!r} -> {sym_target!r}")


def _merge_staged_tree(stage_root: Path, dest_resolved: Path) -> None:
    for entry in sorted(stage_root.iterdir()):
        dst = dest_resolved / entry.name
        if not dst.exists() and not dst.is_symlink():
            shutil.move(str(entry), str(dst))
        elif entry.is_dir() and not entry.is_symlink() and dst.is_dir() and not dst.is_symlink():
            _merge_staged_tree(entry, dst)
        else:
            shutil.rmtree(dst) if (dst.is_dir() and not dst.is_symlink()) else dst.unlink(missing_ok=True)
            shutil.move(str(entry), str(dst))


def extract_archive_portable(
    archive_path: Path | str,
    dest_dir: Path | str,
    *,
    strip_components: int = 0,
) -> Path:
    """Portably extract `.tar`, `.tar.gz`/`.tgz`, `.tar.xz`/`.txz`, `.tar.bz2`, or `.tar.zst`/`.tzst`.

    Uses one unified, fail-closed streaming `tarfile` validator for ALL formats (streaming
    `zstd -dc` directly into `tarfile.open(..., mode="r|")` for GNU tar 1.30 compatibility
    in a single pass), staging into a private temp directory so rejected archives leave
    `dest_dir` completely untouched.
    """
    archive = Path(archive_path)
    if not archive.is_file():
        raise FileNotFoundError(f"archive does not exist: {archive}")
    validate_non_negative_int(strip_components, "strip_components")
    dest = Path(dest_dir)
    dest.mkdir(parents=True, exist_ok=True)
    dest_resolved = dest.resolve()

    lower_name = archive.name.lower()
    is_zstd = lower_name.endswith((".tar.zst", ".tzst"))
    if not is_zstd and not lower_name.endswith((".tar", ".tar.gz", ".tgz", ".tar.xz", ".txz", ".tar.bz2", ".tbz2")):
        raise ValidationError(f"unsupported archive format: {archive.name!r}")

    stage_root = Path(tempfile.mkdtemp(prefix=".lk-extract-", dir=dest_resolved.parent))
    try:
        if is_zstd:
            with _open_zstd_tar_read(archive) as tf:
                _extract_tar_stream_safely(tf, stage_root, strip_components=strip_components)
        else:
            with tarfile.open(archive, "r:*") as tf:
                _extract_tar_stream_safely(tf, stage_root, strip_components=strip_components)

        _merge_staged_tree(stage_root, dest_resolved)
    finally:
        shutil.rmtree(stage_root, ignore_errors=True)

    return dest_resolved


# ---------------------------------------------------------------------------
# Relocatable pack normalizer (unpacked tree + atomic archive rewrite)
# ---------------------------------------------------------------------------


def _normalize_rewrite_roots(roots: Sequence[str | Path]) -> tuple[str, ...]:
    cleaned: set[str] = set()
    for raw in roots:
        text = str(raw).strip().rstrip("/")
        if text:
            cleaned.add(text)
    return tuple(sorted(cleaned, key=len, reverse=True))


def _compile_root_patterns(roots: Sequence[str]) -> tuple[tuple[re.Pattern[str], re.Pattern[str]], ...]:
    patterns: list[tuple[re.Pattern[str], re.Pattern[str]]] = []
    for root in roots:
        esc = re.escape(root)
        sub_re = re.compile(rf"(^|[\s\"'=:,\[{{(]){esc}/")
        exact_re = re.compile(rf"(^|[\s\"'=:,\[{{(]){esc}(?=$|[\s\"'=:,\]}}):])")
        patterns.append((sub_re, exact_re))
    return tuple(patterns)


def _rewrite_roots_in_str(text: str, root_patterns: Sequence[tuple[re.Pattern[str], re.Pattern[str]]]) -> str:
    out = text
    for sub_re, exact_re in root_patterns:
        out = sub_re.sub(r"\1", out)
        out = exact_re.sub(r"\1.", out)
    return out


def _rewrite_roots_in_json(obj: Any, root_patterns: Sequence[tuple[re.Pattern[str], re.Pattern[str]]]) -> Any:
    if isinstance(obj, str):
        return _rewrite_roots_in_str(obj, root_patterns)
    if isinstance(obj, list):
        return [_rewrite_roots_in_json(item, root_patterns) for item in obj]
    if isinstance(obj, dict):
        return {
            (_rewrite_roots_in_str(k, root_patterns) if isinstance(k, str) else k): _rewrite_roots_in_json(v, root_patterns)
            for k, v in obj.items()
        }
    return obj


def _compile_log_redact_re(prefixes: Sequence[str]) -> re.Pattern[str] | None:
    cleaned = [p for p in prefixes if p]
    if not cleaned:
        return None
    escaped = "|".join(re.escape(p) for p in cleaned)
    return re.compile(rf"(^|[\s\"'=:,\[{{(])((?:{escaped})[^\s\"'=:,\]}}):]*)")


def _redact_forbidden_in_str(text: str, redact_re: re.Pattern[str]) -> str:
    def _repl(match: re.Match[str]) -> str:
        lead, raw_path = match.group(1), match.group(2)
        base = PurePosixPath(raw_path).name if not raw_path.endswith("/") else ""
        return f"{lead}<host>/{base}"

    return redact_re.sub(_repl, text)


def _redact_forbidden_in_json(obj: Any, redact_re: re.Pattern[str]) -> Any:
    if isinstance(obj, str):
        return _redact_forbidden_in_str(obj, redact_re)
    if isinstance(obj, list):
        return [_redact_forbidden_in_json(item, redact_re) for item in obj]
    if isinstance(obj, dict):
        return {
            (_redact_forbidden_in_str(k, redact_re) if isinstance(k, str) else k): _redact_forbidden_in_json(v, redact_re)
            for k, v in obj.items()
        }
    return obj


def _try_relativize_json_trace(
    raw_bytes: bytes,
    root_patterns: Sequence[tuple[re.Pattern[str], re.Pattern[str]]],
    forbidden_re: re.Pattern[str] | None,
    log_redact_re: re.Pattern[str] | None,
) -> str | None:
    """Attempt to relativize a JSON `.trace` payload; returns clean JSON text or None if host paths remain."""
    try:
        orig_text = raw_bytes.decode("utf-8")
        data = json.loads(orig_text)
    except (UnicodeDecodeError, json.JSONDecodeError):
        return None

    rewritten = _rewrite_roots_in_json(data, root_patterns) if root_patterns else data
    rendered = json.dumps(rewritten, ensure_ascii=False)
    if forbidden_re is not None and forbidden_re.search(rendered) is not None:
        if isinstance(rewritten, dict) and "log" in rewritten and log_redact_re is not None:
            non_log = {k: v for k, v in rewritten.items() if k != "log"}
            if forbidden_re.search(json.dumps(non_log, ensure_ascii=False)) is None:
                candidate = dict(rewritten)
                candidate["log"] = _redact_forbidden_in_json(rewritten["log"], log_redact_re)
                rendered = json.dumps(candidate, ensure_ascii=False)
        if forbidden_re.search(rendered) is not None:
            return None

    if orig_text.endswith("\n"):
        rendered += "\n"
    return rendered


def _atomic_write_text_preserve_mode(path: Path, text: str) -> None:
    mode = path.stat().st_mode & 0o777
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, prefix=".lk-norm-", delete=False) as tmp:
        tmp.write(text)
        tmp_path = Path(tmp.name)
    try:
        os.chmod(tmp_path, mode)
        tmp_path.replace(path)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise


def normalize_pack_tree(
    root: Path | str,
    *,
    forbidden_prefixes: Sequence[str] = DEFAULT_FORBIDDEN_TRACE_PREFIXES,
    strip_setup_json: bool = True,
    rewrite_roots: Sequence[str | Path] = (),
    trace_policy: TraceNormalizePolicy = "relativize-or-strip",
    dry_run: bool = False,
) -> PackNormalizeResult:
    """Normalize an unpacked pack or base-layer directory so Lake traces are relocatable."""
    if trace_policy not in _VALID_TRACE_POLICIES:
        raise ValidationError(
            f"unsupported trace_policy {trace_policy!r}; expected one of {sorted(_VALID_TRACE_POLICIES)}"
        )
    root_path = Path(root)
    if not root_path.exists():
        raise FileNotFoundError(f"pack directory does not exist: {root_path}")
    if not root_path.is_dir():
        raise ValidationError(f"pack path is not a directory: {root_path}")
    root_resolved = root_path.resolve()

    lake_dir = root_resolved / ".lake"
    forbidden_re = _compile_forbidden_trace_re(forbidden_prefixes)
    log_redact_re = _compile_log_redact_re(forbidden_prefixes)
    explicit_roots = _normalize_rewrite_roots(rewrite_roots)
    explicit_patterns = _compile_root_patterns(explicit_roots)

    implicit_roots: list[str | Path] = [root_resolved]
    if root_path.is_absolute():
        implicit_roots.append(root_path)
    all_roots = _normalize_rewrite_roots((*explicit_roots, *implicit_roots))
    all_root_patterns = _compile_root_patterns(all_roots)

    removed_setup: list[str] = []
    rewritten_traces: list[str] = []
    removed_traces: list[str] = []
    simulated_violations: list[str] = []

    if lake_dir.is_dir():
        for path in sorted(lake_dir.rglob("*")):
            if not path.is_file() or path.is_symlink():
                continue
            rel_lake = path.relative_to(lake_dir).as_posix()
            rel_root = path.relative_to(root_resolved).as_posix()

            if rel_lake.endswith(".setup.json"):
                if strip_setup_json:
                    if not dry_run:
                        path.unlink()
                    removed_setup.append(rel_root)
                elif forbidden_re is not None:
                    with path.open("rb") as fh:
                        hit = _stream_has_forbidden_prefix(fh, forbidden_re)
                    if hit is not None:
                        simulated_violations.append(f"{rel_root} ({hit})")
                continue

            if not rel_lake.endswith(".trace"):
                continue

            with path.open("rb") as fh:
                forbidden_hit = _stream_has_forbidden_prefix(fh, forbidden_re)

            explicit_hit = False
            if forbidden_hit is None and explicit_patterns:
                try:
                    raw_text = path.read_text(encoding="utf-8", errors="replace")
                except OSError:
                    continue
                explicit_hit = any(
                    sub_re.search(raw_text) is not None or exact_re.search(raw_text) is not None
                    for sub_re, exact_re in explicit_patterns
                )

            if forbidden_hit is None and not explicit_hit:
                continue

            if trace_policy == "strip":
                if not dry_run:
                    path.unlink()
                removed_traces.append(rel_root)
                continue

            raw_bytes = path.read_bytes()
            relativized = _try_relativize_json_trace(raw_bytes, all_root_patterns, forbidden_re, log_redact_re)
            if relativized is not None:
                if not dry_run:
                    _atomic_write_text_preserve_mode(path, relativized)
                rewritten_traces.append(rel_root)
            elif trace_policy == "relativize-or-strip":
                if not dry_run:
                    path.unlink()
                removed_traces.append(rel_root)
            else:
                if forbidden_hit is not None:
                    simulated_violations.append(f"{rel_root} ({forbidden_hit})")

    remaining = (
        tuple(simulated_violations)
        if dry_run
        else find_non_relocatable_traces(root_resolved, forbidden_prefixes=forbidden_prefixes)
    )
    return PackNormalizeResult(
        removed_setup_json=tuple(removed_setup),
        rewritten_traces=tuple(rewritten_traces),
        removed_traces=tuple(removed_traces),
        remaining_violations=remaining,
        ok=len(remaining) == 0,
        dry_run=dry_run,
        target=root_resolved,
    )


def _deterministic_tar_filter(info: tarfile.TarInfo) -> tarfile.TarInfo:
    info.uid = 0
    info.gid = 0
    info.uname = ""
    info.gname = ""
    return info


def _add_tree_sorted(
    tf: tarfile.TarFile,
    src_dir: Path,
    arc_prefix: str | None,
    *,
    deterministic: bool = False,
) -> int:
    tar_filter = _deterministic_tar_filter if deterministic else None
    count = 0
    if arc_prefix:
        tf.add(src_dir, arcname=arc_prefix, recursive=False, filter=tar_filter)
        count += 1
    for dirpath, dirnames, filenames in os.walk(src_dir, followlinks=False):
        dirnames.sort()
        filenames.sort()
        cur = Path(dirpath)
        rel_dir = cur.relative_to(src_dir)
        for name in dirnames:
            p = cur / name
            rel = (rel_dir / name).as_posix() if rel_dir != Path(".") else name
            arc = f"{arc_prefix}/{rel}" if arc_prefix else rel
            tf.add(p, arcname=arc, recursive=False, filter=tar_filter)
            count += 1
        for name in filenames:
            p = cur / name
            rel = (rel_dir / name).as_posix() if rel_dir != Path(".") else name
            arc = f"{arc_prefix}/{rel}" if arc_prefix else rel
            tf.add(p, arcname=arc, recursive=False, filter=tar_filter)
            count += 1
    return count


def _create_tar_archive(
    src_dir: Path,
    dst_tar: Path,
    *,
    arc_prefix: str | None,
    deterministic: bool = False,
) -> int:
    lower_name = dst_tar.name.lower()
    if lower_name.endswith((".tar.zst", ".tzst")):
        zstd_bin = shutil.which("zstd")
        if zstd_bin is None:
            raise ValidationError("zstd binary not found on PATH; cannot create .tar.zst archive")
        proc = subprocess.Popen(
            [zstd_bin, "-q", "-f", "-o", str(dst_tar)],
            stdin=subprocess.PIPE,
            stderr=subprocess.PIPE,
            start_new_session=True,
        )
        try:
            assert proc.stdin is not None
            with tarfile.open(fileobj=proc.stdin, mode="w|") as tf:
                count = _add_tree_sorted(tf, src_dir, arc_prefix, deterministic=deterministic)
            proc.stdin.close()
            zstd_err = proc.stderr.read() if proc.stderr is not None else b""
            if proc.stderr is not None:
                proc.stderr.close()
            rc = proc.wait()
        except BaseException:
            if proc.poll() is None:
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(proc.pid, signal.SIGKILL)
                with contextlib.suppress(OSError):
                    proc.wait()
            for stream in (proc.stdin, proc.stderr):
                if stream is not None:
                    with contextlib.suppress(OSError):
                        stream.close()
            raise
        if rc != 0:
            detail = zstd_err.decode("utf-8", errors="replace").strip()
            raise ValidationError(f"zstd compression failed for {dst_tar} (rc={rc}): {detail}")
        return count

    if lower_name.endswith((".tar.gz", ".tgz")):
        mode = "w:gz"
    elif lower_name.endswith((".tar.xz", ".txz")):
        mode = "w:xz"
    elif lower_name.endswith((".tar.bz2", ".tbz2")):
        mode = "w:bz2"
    elif lower_name.endswith(".tar"):
        mode = "w"
    else:
        raise ValidationError(f"unsupported archive format: {dst_tar.name!r}")

    with tarfile.open(dst_tar, mode) as tf:
        return _add_tree_sorted(tf, src_dir, arc_prefix, deterministic=deterministic)


def _load_receipt_with_kind(ok_file: Path) -> tuple[ArchiveReceipt, Literal["pack", "base-layer"]]:
    raw = json.loads(ok_file.read_text(encoding="utf-8"))
    if not isinstance(raw, Mapping):
        raise ValidationError(f"receipt must be a JSON object: {ok_file}")
    if "layer" in raw and "manifest_sha256" in raw:
        return BaseLayerReceipt.from_dict(raw), "base-layer"
    return PackReceipt.from_dict(raw), "pack"


def _archive_suffix(name: str) -> str:
    lower_name = name.lower()
    for suf in _ARCHIVE_SUFFIXES:
        if lower_name.endswith(suf):
            return name[len(name) - len(suf) :]
    raise ValidationError(f"unsupported archive format: {name!r}")


def normalize_pack_archive(
    src_tar: Path | str,
    dst_tar: Path | str | None = None,
    *,
    forbidden_prefixes: Sequence[str] = DEFAULT_FORBIDDEN_TRACE_PREFIXES,
    strip_setup_json: bool = True,
    rewrite_roots: Sequence[str | Path] = (),
    trace_policy: TraceNormalizePolicy = "relativize-or-strip",
    dry_run: bool = False,
    update_receipt: bool | None = None,
    archive_kind: Literal["auto", "pack", "base-layer"] = "auto",
    pin: RepoPin | None = None,
    allow_missing_artifacts: bool = False,
) -> PackNormalizeResult:
    """Safely extract, normalize, re-pack atomically, and verify a pack or base-layer archive."""
    if trace_policy not in _VALID_TRACE_POLICIES:
        raise ValidationError(
            f"unsupported trace_policy {trace_policy!r}; expected one of {sorted(_VALID_TRACE_POLICIES)}"
        )
    if archive_kind not in ("auto", "pack", "base-layer"):
        raise ValidationError(f"unsupported archive_kind {archive_kind!r}")

    src = Path(src_tar).resolve()
    if not src.is_file():
        raise FileNotFoundError(f"archive does not exist: {src}")
    dst = Path(dst_tar).resolve() if dst_tar is not None else src
    in_place = dst == src
    dst_suffix = _archive_suffix(dst.name)

    src_ok = _ok_path(src)
    orig_receipt: ArchiveReceipt | None = None
    detected_kind: Literal["pack", "base-layer"] = "pack"
    if src_ok.is_file():
        orig_receipt, detected_kind = _load_receipt_with_kind(src_ok)
        if archive_kind != "auto" and archive_kind != detected_kind:
            raise ValidationError(f"receipt at {src_ok} is {detected_kind!r}, not {archive_kind!r}")
    elif archive_kind != "auto":
        detected_kind = archive_kind

    should_update_receipt = (
        orig_receipt is not None and (in_place if update_receipt is None else bool(update_receipt))
    )

    extract_dir = Path(tempfile.mkdtemp(prefix=f".{src.name}.norm-", dir=src.parent))
    try:
        extract_archive_portable(src, extract_dir, strip_components=0)
        top_entries = sorted(extract_dir.iterdir())
        if not top_entries:
            raise ValidationError(f"archive is empty: {src}")
        if len(top_entries) == 1 and top_entries[0].is_dir() and not top_entries[0].is_symlink():
            pack_root = top_entries[0]
            arc_prefix: str | None = pack_root.name
            root_name = pack_root.name
        else:
            pack_root = extract_dir
            arc_prefix = None
            root_name = orig_receipt.archive_name if orig_receipt is not None else _strip_archive_suffix(src.name)

        tree_res = normalize_pack_tree(
            pack_root,
            forbidden_prefixes=forbidden_prefixes,
            strip_setup_json=strip_setup_json,
            rewrite_roots=rewrite_roots,
            trace_policy=trace_policy,
            dry_run=dry_run,
        )

        if dry_run or not tree_res.ok:
            return replace(tree_res, target=src, output=None, receipt_updated=False)

        def _make_verifier(*, require_rcpt: bool, check_sha: bool) -> ArchiveVerifier:
            if detected_kind == "base-layer":
                return BaseLayerVerifier(
                    require_receipt=require_rcpt,
                    check_sha256=check_sha,
                    allow_missing_artifacts=allow_missing_artifacts,
                    allow_non_relocatable_traces=False,
                    forbidden_trace_prefixes=forbidden_prefixes,
                    root_name=root_name,
                )
            return RepoPackVerifier(
                pin=pin,
                require_receipt=require_rcpt,
                check_sha256=check_sha,
                allow_missing_artifacts=allow_missing_artifacts,
                allow_non_relocatable_traces=False,
                forbidden_trace_prefixes=forbidden_prefixes,
                root_name=root_name,
            )

        changed = bool(tree_res.removed_setup_json or tree_res.rewritten_traces or tree_res.removed_traces)
        if in_place and not changed:
            report = _make_verifier(require_rcpt=orig_receipt is not None, check_sha=False).verify(src)
            return replace(
                tree_res,
                ok=report.ok,
                target=src,
                output=src if report.ok else None,
                receipt_updated=False,
                verification_errors=report.errors,
            )

        dst.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(
            dir=dst.parent,
            prefix=f".{dst.name}.staging-",
            suffix=dst_suffix,
            delete=False,
        ) as tmp:
            stage_tar = Path(tmp.name)
        stage_ok = _ok_path(stage_tar)
        try:
            entry_count = _create_tar_archive(pack_root, stage_tar, arc_prefix=arc_prefix)
            if orig_receipt is not None:
                refreshed = replace(
                    orig_receipt,
                    bytes=stage_tar.stat().st_size,
                    sha256=file_sha256(stage_tar),
                    entry_count=entry_count,
                    verified=True,
                )
                refreshed.write(stage_ok)
                report = _make_verifier(require_rcpt=True, check_sha=True).verify(stage_tar)
            else:
                report = _make_verifier(require_rcpt=False, check_sha=False).verify(stage_tar)

            if not report.ok:
                return replace(
                    tree_res,
                    ok=False,
                    target=src,
                    output=None,
                    receipt_updated=False,
                    verification_errors=report.errors,
                )

            stage_tar.replace(dst)
            if should_update_receipt and stage_ok.is_file():
                stage_ok.replace(_ok_path(dst))
                receipt_updated = True
            else:
                receipt_updated = False
            return replace(
                tree_res,
                ok=True,
                target=src,
                output=dst,
                receipt_updated=receipt_updated,
                verification_errors=(),
            )
        finally:
            stage_tar.unlink(missing_ok=True)
            stage_ok.unlink(missing_ok=True)
    finally:
        shutil.rmtree(extract_dir, ignore_errors=True)


# ---------------------------------------------------------------------------
# Durable promoted-layer export, sanitization, and startup receipt scanning
# ---------------------------------------------------------------------------

_PROMOTED_LAYER_KIND = "promoted-layer"
_PROMOTED_SKIP_SENTINELS = frozenset({".git", ".lake", _STAGE_OK_SENTINEL, ".lk-layer.ok"})


def copy_tree_skipping_symlinks(
    src: Path,
    dst: Path,
    *,
    rel_prefix: str = "",
) -> tuple[str, ...]:
    """Copy directory `src` into `dst` while skipping any symlinks or non-regular files.

    Returns a sorted tuple of relative paths (prefixed by `rel_prefix` when given) for
    every symlink skipped. Uses fast copy-on-write reflink when `src` is verified free
    of symlinks and special files.
    """
    if src.is_symlink():
        return (rel_prefix or src.name,)
    if not src.is_dir():
        return ()

    skipped: list[str] = []
    has_special = False

    def _prefixed(rel: str) -> str:
        return f"{rel_prefix}/{rel}" if rel_prefix else rel

    for dirpath, dirnames, filenames in os.walk(src, followlinks=False):
        cur = Path(dirpath)
        rel_dir = cur.relative_to(src)
        kept_dirs: list[str] = []
        for d in sorted(dirnames):
            p = cur / d
            rel = (rel_dir / d).as_posix() if rel_dir != Path(".") else d
            if p.is_symlink():
                skipped.append(_prefixed(rel))
                has_special = True
            else:
                kept_dirs.append(d)
        dirnames[:] = kept_dirs
        for f in sorted(filenames):
            p = cur / f
            rel = (rel_dir / f).as_posix() if rel_dir != Path(".") else f
            if p.is_symlink():
                skipped.append(_prefixed(rel))
                has_special = True
            elif not p.is_file():
                has_special = True

    if not has_special:
        _reflink_copy(src, dst)
        return ()

    dst.mkdir(parents=True, exist_ok=True)
    for dirpath, dirnames, filenames in os.walk(src, followlinks=False):
        cur = Path(dirpath)
        rel_dir = cur.relative_to(src)
        target_dir = dst if rel_dir == Path(".") else (dst / rel_dir)
        target_dir.mkdir(parents=True, exist_ok=True)
        kept_dirs = []
        for d in sorted(dirnames):
            p = cur / d
            if p.is_symlink():
                continue
            (target_dir / d).mkdir(parents=True, exist_ok=True)
            kept_dirs.append(d)
        dirnames[:] = kept_dirs
        for f in sorted(filenames):
            p = cur / f
            if p.is_symlink() or not p.is_file():
                continue
            shutil.copy2(p, target_dir / f, follow_symlinks=False)

    return tuple(sorted(skipped))


@dataclass(frozen=True)
class PromotedLayerReceipt:
    """Verified metadata written as `<layer>--<tc_slug>.tar.ok` for durable promoted-layer exports."""

    name: str
    toolchain: str
    parent_layer: tuple[str, str] | None
    sha256: str
    bytes: int
    entry_count: int
    packages: dict[str, str] = field(default_factory=dict)
    schema: int = 1
    kind: str = _PROMOTED_LAYER_KIND
    artifact_mode: str | None = None
    source_workspace: str | None = None
    built: str = ""
    node: str = ""
    verified: bool = True

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "schema": self.schema,
            "kind": self.kind,
            "name": self.name,
            "toolchain": self.toolchain,
            "parent_layer": (
                {"name": self.parent_layer[1], "toolchain": self.parent_layer[0]}
                if self.parent_layer is not None
                else None
            ),
            "sha256": self.sha256,
            "bytes": self.bytes,
            "entry_count": self.entry_count,
            "packages": dict(self.packages),
            "verified": self.verified,
        }
        if self.artifact_mode is not None:
            out["artifact_mode"] = self.artifact_mode
        if self.source_workspace is not None:
            out["source_workspace"] = self.source_workspace
        if self.built:
            out["built"] = self.built
        if self.node:
            out["node"] = self.node
        return out

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "PromotedLayerReceipt":
        if not isinstance(data, Mapping):
            raise ValidationError("promoted layer receipt must be a JSON object")
        kind = str(data.get("kind", ""))
        if kind != _PROMOTED_LAYER_KIND:
            raise ValidationError(f"unexpected promoted layer receipt kind: {kind!r}")
        name = validate_identifier(str(_require_field(data, "name", "promoted layer receipt")), "name")
        toolchain = validate_version_tag(str(_require_field(data, "toolchain", "promoted layer receipt")))
        raw_parent = data.get("parent_layer")
        parent: tuple[str, str] | None = None
        if raw_parent is not None:
            if isinstance(raw_parent, Mapping):
                p_tc = validate_version_tag(str(_require_field(raw_parent, "toolchain", "parent_layer")))
                p_name = validate_identifier(str(_require_field(raw_parent, "name", "parent_layer")), "parent_layer.name")
                parent = (p_tc, p_name)
            elif isinstance(raw_parent, list) and len(raw_parent) == 2:
                p_tc = validate_version_tag(str(raw_parent[0]))
                p_name = validate_identifier(str(raw_parent[1]), "parent_layer.name")
                parent = (p_tc, p_name)
            else:
                raise ValidationError(f"invalid parent_layer in promoted layer receipt: {raw_parent!r}")
        raw_pkgs = data.get("packages") or {}
        if not isinstance(raw_pkgs, Mapping):
            raise ValidationError("promoted layer receipt 'packages' must be a JSON object")
        packages = {str(k): str(v) for k, v in raw_pkgs.items()}
        artifact_mode_raw = data.get("artifact_mode")
        artifact_mode = str(artifact_mode_raw) if artifact_mode_raw in ("full", "public_only") else None
        source_ws_raw = data.get("source_workspace")
        source_ws = str(source_ws_raw) if isinstance(source_ws_raw, str) and source_ws_raw else None
        return cls(
            name=name,
            toolchain=toolchain,
            parent_layer=parent,
            sha256=str(_require_field(data, "sha256", "promoted layer receipt")),
            bytes=validate_non_negative_int(_require_field(data, "bytes", "promoted layer receipt"), "bytes"),
            entry_count=validate_non_negative_int(
                _require_field(data, "entry_count", "promoted layer receipt"), "entry_count"
            ),
            packages=packages,
            schema=validate_non_negative_int(data.get("schema", 1), "schema"),
            kind=kind,
            artifact_mode=artifact_mode,
            source_workspace=source_ws,
            built=str(data.get("built") or ""),
            node=str(data.get("node") or ""),
            verified=bool(data.get("verified", True)),
        )


def read_promoted_layer_receipt(path: Path | str) -> PromotedLayerReceipt:
    """Read and validate a promoted-layer `.tar.ok` receipt JSON file."""
    ok_file = _ok_path(path)
    return PromotedLayerReceipt.from_dict(json.loads(ok_file.read_text(encoding="utf-8")))


def scan_promoted_layer_exports(export_dir: Path | str) -> list[tuple[Path, PromotedLayerReceipt]]:
    """Scan `export_dir/*.tar.ok` for verified promoted-layer exports with matching `.tar` archives."""
    root = Path(export_dir)
    if not root.is_dir():
        return []
    found: list[tuple[Path, PromotedLayerReceipt]] = []
    for ok_file in sorted(root.glob("*.tar.ok")):
        if ok_file.name.startswith(".") or not ok_file.is_file():
            continue
        try:
            raw = json.loads(ok_file.read_text(encoding="utf-8"))
            if not isinstance(raw, Mapping) or raw.get("kind") != _PROMOTED_LAYER_KIND:
                continue
            receipt = PromotedLayerReceipt.from_dict(raw)
        except (OSError, json.JSONDecodeError, ValidationError):
            continue
        if not receipt.verified:
            continue
        tar_path = ok_file.with_name(ok_file.name[:-3])
        if not tar_path.is_file():
            continue
        try:
            if tar_path.stat().st_size != receipt.bytes:
                continue
        except OSError:
            continue
        found.append((tar_path, receipt))
    found.sort(key=lambda item: (item[1].toolchain, item[1].name, item[0].name))
    return found


def export_promoted_layer_archive(
    layer_dir: Path | str,
    *,
    layer_name: str,
    toolchain: str,
    export_dir: Path | str,
    parent_layer: tuple[str, str] | None = None,
    packages: Mapping[str, str] = (),  # type: ignore[assignment]
    artifact_mode: str | None = None,
    source_workspace: str | None = None,
    rewrite_roots: Sequence[str | Path] = (),
    stage_parent: Path | str | None = None,
) -> dict[str, Any]:
    """Stage, sanitize, normalize, and deterministically pack a promoted layer into `export_dir`.

    Security & relocatability guarantees:
    - Strips any symlinks inside `.lake/build` (and anywhere else in the staged tree).
    - Never copies node-local `.lake/packages` symlinks; records `parent_layer` in the
      receipt so target nodes re-attach `.lake/packages` from the matching parent layer.
    - Runs `normalize_pack_tree(..., trace_policy="relativize-or-strip")` so zero host or
      scratch paths remain in `.lake/**/*.trace` or `*.setup.json`.
    - Publishes `<layer_name>--<tc_slug>.tar` and `.tar.ok` via atomic sibling temp + `os.replace`.
    """
    validate_identifier(layer_name, "layer_name")
    validate_version_tag(toolchain)
    src = Path(layer_dir).resolve()
    if not src.is_dir():
        raise ValidationError(f"promoted layer directory does not exist: {src}")
    dst_dir = Path(export_dir).resolve()
    dst_dir.mkdir(parents=True, exist_ok=True)
    stage_base = Path(stage_parent).resolve() if stage_parent is not None else dst_dir
    stage_base.mkdir(parents=True, exist_ok=True)

    pkg_map = dict(packages) if isinstance(packages, Mapping) else {}
    tc_slug = re.sub(r"[^A-Za-z0-9_-]+", "_", toolchain)
    dst_tar = dst_dir / f"{layer_name}--{tc_slug}.tar"
    dst_ok = _ok_path(dst_tar)

    stage_root = Path(tempfile.mkdtemp(prefix=f".export-{layer_name}-", dir=stage_base))
    stripped_symlinks: list[str] = []
    try:
        staged_layer = stage_root / layer_name
        staged_layer.mkdir()

        for entry in sorted(src.iterdir()):
            if entry.name in _PROMOTED_SKIP_SENTINELS:
                continue
            if entry.is_symlink():
                stripped_symlinks.append(entry.name)
                continue
            if entry.is_dir():
                stripped_symlinks.extend(
                    copy_tree_skipping_symlinks(entry, staged_layer / entry.name, rel_prefix=entry.name)
                )
            elif entry.is_file():
                shutil.copy2(entry, staged_layer / entry.name, follow_symlinks=False)

        src_lake = src / ".lake"
        dst_lake = staged_layer / ".lake"
        dst_lake.mkdir(exist_ok=True)
        if src_lake.is_dir() and not src_lake.is_symlink():
            for entry in sorted(src_lake.iterdir()):
                if entry.name == "packages":
                    # Never copy node-local `.lake/packages` symlinks or duplicate parent packages.
                    if entry.is_symlink() or parent_layer is not None:
                        continue
                if entry.is_symlink():
                    stripped_symlinks.append(f".lake/{entry.name}")
                    continue
                if entry.is_dir():
                    stripped_symlinks.extend(
                        copy_tree_skipping_symlinks(entry, dst_lake / entry.name, rel_prefix=f".lake/{entry.name}")
                    )
                elif entry.is_file():
                    shutil.copy2(entry, dst_lake / entry.name, follow_symlinks=False)

        norm_res = normalize_pack_tree(
            staged_layer,
            strip_setup_json=True,
            rewrite_roots=(src, *rewrite_roots),
            trace_policy="relativize-or-strip",
        )
        if not norm_res.ok:
            raise ValidationError(
                f"promoted layer export {layer_name!r} has non-relocatable traces: "
                + ", ".join(norm_res.remaining_violations[:5])
            )

        with tempfile.NamedTemporaryFile(
            dir=dst_dir,
            prefix=f".{dst_tar.name}.staging-",
            suffix=".tar",
            delete=False,
        ) as tmp_tar:
            stage_tar = Path(tmp_tar.name)
        with tempfile.NamedTemporaryFile(
            dir=dst_dir,
            prefix=f".{dst_ok.name}.staging-",
            suffix=".ok",
            delete=False,
        ) as tmp_ok:
            stage_ok = Path(tmp_ok.name)

        try:
            entry_count = _create_tar_archive(staged_layer, stage_tar, arc_prefix=layer_name, deterministic=True)
            scan = _scan_tar(stage_tar, layer_name)
            if scan.non_relocatable_traces:
                raise ValidationError(
                    f"exported archive for {layer_name!r} failed relocatability scan: "
                    + ", ".join(scan.non_relocatable_traces[:5])
                )
            receipt = PromotedLayerReceipt(
                name=layer_name,
                toolchain=toolchain,
                parent_layer=parent_layer,
                sha256=file_sha256(stage_tar),
                bytes=stage_tar.stat().st_size,
                entry_count=entry_count,
                packages=pkg_map,
                artifact_mode=artifact_mode,
                source_workspace=source_workspace,
                built=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                node=socket.gethostname(),
                verified=True,
            )
            stage_ok.write_text(json.dumps(receipt.to_dict(), ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
            os.replace(stage_tar, dst_tar)
            os.replace(stage_ok, dst_ok)
        finally:
            stage_tar.unlink(missing_ok=True)
            stage_ok.unlink(missing_ok=True)

        return {
            "ok": True,
            "archive_path": str(dst_tar),
            "receipt_path": str(dst_ok),
            "receipt": receipt.to_dict(),
            "stripped_symlinks": sorted(stripped_symlinks),
            "removed_setup_json": list(norm_res.removed_setup_json),
            "rewritten_traces": list(norm_res.rewritten_traces),
            "removed_traces": list(norm_res.removed_traces),
        }
    finally:
        shutil.rmtree(stage_root, ignore_errors=True)
