"""Immutable repo packs, shared base dependency layers, thin workspace composition, and portable archive extraction."""

from __future__ import annotations

import contextlib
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
from dataclasses import asdict, dataclass, field
from pathlib import Path, PurePosixPath
from typing import Any, Mapping, Sequence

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


@dataclass(frozen=True)
class PackReceipt:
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
        entry_count = data.get("entry_count")
        return cls(
            pack=validate_identifier(str(_require_field(data, "pack", "pack receipt")), "pack"),
            repo_id=validate_identifier(str(_require_field(data, "repo_id", "pack receipt")), "repo_id"),
            commit=str(_require_field(data, "commit", "pack receipt")),
            lean_toolchain=full_toolchain_string(str(_require_field(data, "lean_toolchain", "pack receipt"))),
            bytes=validate_non_negative_int(_require_field(data, "bytes", "pack receipt"), "pack receipt.bytes"),
            built=str(_require_field(data, "built", "pack receipt")),
            node=str(_require_field(data, "node", "pack receipt")),
            verified=bool(data.get("verified", False)),
            sha256=str(data["sha256"]) if data.get("sha256") else None,
            entry_count=validate_non_negative_int(entry_count, "pack receipt.entry_count") if entry_count is not None else None,
            schema=validate_non_negative_int(data.get("schema", 1), "pack receipt.schema"),
            metadata=extra,
        )


@dataclass(frozen=True)
class BaseLayerReceipt:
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
            for idx, p in enumerate(raw_pkgs)
            if isinstance(p, Mapping) and "name" in p and "rev" in p
        )
        if len(pkgs) != len(raw_pkgs):
            raise ValidationError("invalid package entry in base layer receipt")
        entry_count = data.get("entry_count")
        return cls(
            layer=validate_identifier(str(_require_field(data, "layer", "base layer receipt")), "layer"),
            lean_toolchain=full_toolchain_string(str(_require_field(data, "lean_toolchain", "base layer receipt"))),
            manifest_sha256=str(_require_field(data, "manifest_sha256", "base layer receipt")),
            packages=pkgs,
            bytes=validate_non_negative_int(_require_field(data, "bytes", "base layer receipt"), "base layer receipt.bytes"),
            built=str(_require_field(data, "built", "base layer receipt")),
            node=str(_require_field(data, "node", "base layer receipt")),
            verified=bool(data.get("verified", False)),
            sha256=str(data["sha256"]) if data.get("sha256") else None,
            entry_count=validate_non_negative_int(entry_count, "base layer receipt.entry_count") if entry_count is not None else None,
            schema=validate_non_negative_int(data.get("schema", 1), "base layer receipt.schema"),
        )


@dataclass(frozen=True)
class PackVerificationReport:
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

    def to_dict(self) -> dict[str, Any]:
        return _to_json_dict(self)


@dataclass(frozen=True)
class BaseLayerVerificationReport:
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


def write_receipt(receipt_path: Path | str, receipt: PackReceipt | BaseLayerReceipt) -> None:
    Path(receipt_path).write_text(json.dumps(receipt.to_dict(), ensure_ascii=False) + "\n", encoding="utf-8")


def read_pack_receipt(archive: Path | str) -> PackReceipt:
    return PackReceipt.from_dict(json.loads(_ok_path(archive).read_text(encoding="utf-8")))


# ---------------------------------------------------------------------------
# Unified tar scanner & structural verification (packs + base layers)
# ---------------------------------------------------------------------------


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


def _scan_tar(tar_path: Path, root_name: str) -> _TarScan:
    scan = _TarScan()
    ml_markers = {
        f"{root_name}/.lake/packages/mathlib/lake-manifest.json",
        f"{root_name}/.lake/packages/mathlib/lakefile.lean",
        f"{root_name}/.lake/packages/mathlib/lakefile.toml",
    }
    with tarfile.open(tar_path, "r:*") as tf:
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


def _check_tar_structure(
    root_name: str,
    scan: _TarScan,
    *,
    allow_missing_artifacts: bool,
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
            (warnings if allow_missing_artifacts else errors).append(msg)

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


def verify_pack_tar(
    archive: Path | str,
    *,
    pin: RepoPin | None = None,
    require_receipt: bool = True,
    check_sha256: bool = False,
    require_mathlib: bool | None = None,
    allow_missing_artifacts: bool = False,
) -> PackVerificationReport:
    """Verify structural invariants of an immutable Lean repo pack tar."""
    tar_path = Path(archive)
    pack_name = pin.pack if pin is not None else tar_path.name.removesuffix(".tar")
    errors: list[str] = []
    warnings: list[str] = []

    if not tar_path.is_file():
        inferred = require_mathlib if require_mathlib is not None else _expects_mathlib(pin, None)
        return PackVerificationReport(
            tar_path, False, pack_name, 0, 0, False, False, False, False, inferred, (f"archive does not exist: {tar_path}",)
        )

    receipt: PackReceipt | None = None
    if require_receipt:
        try:
            receipt = read_pack_receipt(tar_path)
            pack_name = receipt.pack
            if receipt.verified is not True:
                raise ValidationError(f"pack receipt is not marked verified: {tar_path}")
            actual_size = tar_path.stat().st_size
            if receipt.bytes != actual_size:
                raise ValidationError(f"pack size mismatch for {tar_path}: receipt={receipt.bytes} actual={actual_size}")
            if pin is not None:
                if receipt.pack != pin.pack:
                    raise ValidationError(f"pack name mismatch: receipt={receipt.pack!r} pin={pin.pack!r}")
                if receipt.commit != pin.commit:
                    raise ValidationError(f"commit mismatch: receipt={receipt.commit!r} pin={pin.commit!r}")
                if receipt.lean_toolchain != pin.lean_toolchain:
                    raise ValidationError(f"toolchain mismatch: receipt={receipt.lean_toolchain!r} pin={pin.lean_toolchain!r}")
            if check_sha256 and receipt.sha256 and file_sha256(tar_path) != receipt.sha256:
                raise ValidationError(f"pack sha256 mismatch for {tar_path}")
        except (ValidationError, OSError, json.JSONDecodeError) as exc:
            errors.append(f"receipt check failed: {exc}")

    mathlib_required = require_mathlib if require_mathlib is not None else _expects_mathlib(pin, receipt)
    try:
        scan = _scan_tar(tar_path, pack_name)
    except (tarfile.TarError, EOFError, OSError) as exc:
        errors.append(f"failed to read tar archive: {exc}")
        return PackVerificationReport(
            tar_path, False, pack_name, 0, 0, False, False, False, False, mathlib_required, tuple(errors), tuple(warnings)
        )

    _check_tar_structure(pack_name, scan, allow_missing_artifacts=allow_missing_artifacts, errors=errors, warnings=warnings)

    is_ml = (_pin_is_mathlib(pin) if pin is not None else False) or scan.has_mathlib_root
    has_ml = scan.has_mathlib_root if is_ml else (scan.has_mathlib_dep or scan.has_mathlib_root)
    if mathlib_required and not has_ml:
        errors.append(f"missing Mathlib root or .lake/packages/mathlib dependency in {pack_name}")

    expected_tc = pin.lean_toolchain if pin is not None else (receipt.lean_toolchain if receipt else None)
    if expected_tc and scan.tc_text is not None:
        try:
            tc_mismatch = full_toolchain_string(scan.tc_text) != full_toolchain_string(expected_tc)
        except ValidationError:
            tc_mismatch = scan.tc_text != expected_tc
        if tc_mismatch:
            errors.append(f"lean-toolchain content {scan.tc_text!r} != expected {expected_tc!r}")
    if receipt is not None and receipt.entry_count is not None and receipt.entry_count != scan.entry_count:
        errors.append(f"entry_count mismatch: receipt={receipt.entry_count} actual={scan.entry_count}")

    return PackVerificationReport(
        tar_path, not errors, pack_name, scan.entry_count, scan.trace_count,
        scan.has_tc, has_ml, scan.has_pkg_git, scan.has_root_git,
        mathlib_required, tuple(errors), tuple(warnings),
    )


def verify_base_layer_tar(
    archive: Path | str,
    *,
    require_receipt: bool = True,
    check_sha256: bool = False,
    allow_missing_artifacts: bool = False,
) -> BaseLayerVerificationReport:
    """Verify structural invariants of an immutable shared base dependency layer tar."""
    tar_path = Path(archive)
    layer_name = tar_path.name.removesuffix(".tar")
    errors: list[str] = []
    warnings: list[str] = []

    if not tar_path.is_file():
        return BaseLayerVerificationReport(
            tar_path, False, layer_name, 0, 0, False, False, False, False, (f"base layer archive does not exist: {tar_path}",)
        )

    receipt: BaseLayerReceipt | None = None
    if require_receipt:
        try:
            receipt = BaseLayerReceipt.from_dict(json.loads(_ok_path(tar_path).read_text(encoding="utf-8")))
            layer_name = receipt.layer
            if not receipt.verified:
                errors.append("base layer receipt is not marked verified")
            actual_size = tar_path.stat().st_size
            if receipt.bytes != actual_size:
                errors.append(f"size mismatch: receipt={receipt.bytes} actual={actual_size}")
            if check_sha256 and receipt.sha256 and file_sha256(tar_path) != receipt.sha256:
                errors.append("sha256 mismatch against base layer receipt")
        except (ValidationError, OSError, json.JSONDecodeError) as exc:
            errors.append(f"receipt check failed: {exc}")

    try:
        scan = _scan_tar(tar_path, layer_name)
    except (tarfile.TarError, EOFError, OSError) as exc:
        errors.append(f"failed to read tar archive: {exc}")
        return BaseLayerVerificationReport(
            tar_path, False, layer_name, 0, 0, False, False, False, False, tuple(errors), tuple(warnings)
        )

    if not scan.has_manifest:
        errors.append(f"missing {layer_name}/lake-manifest.json")
    _check_tar_structure(layer_name, scan, allow_missing_artifacts=allow_missing_artifacts, errors=errors, warnings=warnings)

    if receipt is not None:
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
        if receipt.entry_count is not None and receipt.entry_count != scan.entry_count:
            errors.append(f"entry_count mismatch: receipt={receipt.entry_count} actual={scan.entry_count}")

    return BaseLayerVerificationReport(
        tar_path, not errors, layer_name, scan.entry_count, scan.trace_count,
        scan.has_tc, scan.has_manifest, scan.has_pkg_git, scan.has_root_git,
        tuple(errors), tuple(warnings),
    )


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


def _copy_thin_project(project_dir: Path, destination: Path, exclude: Sequence[str] = ()) -> None:
    """Copy thin project sources (excluding `.lake`, `.git`, and `exclude`), refusing top-level and nested symlinks."""
    excluded = {PurePosixPath(e).as_posix() for e in exclude}

    def is_excluded(path: Path) -> bool:
        return path.relative_to(project_dir).as_posix() in excluded

    for entry in sorted(project_dir.iterdir()):
        if entry.name in (".lake", ".git") or is_excluded(entry):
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


def compose_layered_workspace(
    base_dir: Path | str,
    project_dir: Path | str,
    destination: Path | str,
    *,
    strict_manifest: bool = True,
    private_lake: bool = False,
    exclude: Sequence[str] = (),
    shared_packages_dir: Path | str | None = None,
) -> LayeredWorkspace:
    """Compose an unpacked immutable base layer with a thin project checkout on `/scr`."""
    base, proj, dst = Path(base_dir).resolve(), Path(project_dir).resolve(), Path(destination).resolve()
    if dst.exists() and any(dst.iterdir()):
        raise FileExistsError(f"refusing to compose into non-empty workspace: {dst}")

    shared_pkgs: Path | None = None
    if shared_packages_dir is not None:
        shared_pkgs = Path(shared_packages_dir).resolve()
        if not shared_pkgs.is_dir():
            raise ValidationError(f"shared_packages_dir does not exist or is not a directory: {shared_pkgs}")

    compat = check_layer_compatibility(base, proj)
    if not compat.compatible:
        raise ValidationError(f"incompatible base layer: {'; '.join(compat.errors)}")
    if strict_manifest and not compat.manifest_match and (proj / "lake-manifest.json").is_file():
        raise ValidationError(f"strict manifest check failed: {'; '.join(compat.errors)}")

    dst.mkdir(parents=True, exist_ok=True)
    for rel in exclude:
        rp = PurePosixPath(rel)
        if rp.is_absolute() or not rp.parts or ".." in rp.parts:
            raise ValidationError(f"compose exclude must be a project-relative path without '..': {rel!r}")
    _copy_thin_project(proj, dst, exclude)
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
            zstd_bin = shutil.which("zstd")
            if zstd_bin is None:
                raise ValidationError("zstd binary not found on PATH; cannot extract .tar.zst archive")
            proc = subprocess.Popen(
                [zstd_bin, "-dc", str(archive)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                start_new_session=True,
            )
            try:
                assert proc.stdout is not None
                with tarfile.open(fileobj=proc.stdout, mode="r|") as tf:
                    _extract_tar_stream_safely(tf, stage_root, strip_components=strip_components)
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
        else:
            with tarfile.open(archive, "r:*") as tf:
                _extract_tar_stream_safely(tf, stage_root, strip_components=strip_components)

        _merge_staged_tree(stage_root, dest_resolved)
    finally:
        shutil.rmtree(stage_root, ignore_errors=True)

    return dest_resolved
