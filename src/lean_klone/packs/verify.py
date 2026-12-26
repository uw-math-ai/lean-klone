"""Relocatability trace scanner and structural archive verifiers for packs and base layers."""

from __future__ import annotations

from abc import ABC, abstractmethod
import contextlib
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tarfile
from typing import Any, Mapping, Sequence

from ..validation import ValidationError, full_toolchain_string
from .models import (
    ArchiveReceipt,
    ArchiveVerificationReport,
    BaseLayerReceipt,
    BaseLayerVerificationReport,
    PackReceipt,
    PackVerificationReport,
    RepoPin,
    _ok_path,
    _strip_archive_suffix,
    read_pack_receipt,
)

_ARTIFACT_SUFFIXES = (".olean.server", ".olean.private", ".olean", ".ilean")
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


# ---------------------------------------------------------------------------
# Relocatability trace scanner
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


# ---------------------------------------------------------------------------
# Unified tar scanner & ArchiveVerifier hierarchy (packs + base layers)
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
