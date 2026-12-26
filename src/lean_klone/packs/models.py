"""Data models, manifest parsers, and receipt helpers for packs and base layers."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import asdict, dataclass, field
import hashlib
import json
from pathlib import Path
import socket
import time
from typing import Any, Mapping

from ..hashing import file_sha256
from ..validation import (
    ValidationError,
    full_toolchain_string,
    validate_identifier,
    validate_non_negative_int,
    validate_version_tag,
)

_PIN_CORE_KEYS = frozenset({"id", "pack", "url", "commit", "lean_toolchain"})
_RECEIPT_CORE_KEYS = frozenset(
    {
        "schema",
        "pack",
        "repo_id",
        "commit",
        "lean_toolchain",
        "bytes",
        "built",
        "node",
        "verified",
        "sha256",
        "entry_count",
    }
)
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


def _strip_archive_suffix(name: str) -> str:
    lower_name = name.lower()
    for suf in _ARCHIVE_SUFFIXES:
        if lower_name.endswith(suf):
            return name[: -len(suf)]
    return name


def _archive_suffix(name: str) -> str:
    lower_name = name.lower()
    for suf in _ARCHIVE_SUFFIXES:
        if lower_name.endswith(suf):
            return name[len(name) - len(suf) :]
    raise ValidationError(f"unsupported archive format: {name!r}")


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
