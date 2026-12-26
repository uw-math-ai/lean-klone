"""Durable promoted-layer export, symlink sanitization, and startup receipt discovery."""

from __future__ import annotations

from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import shutil
import socket
import tempfile
import time
from typing import Any, Mapping, Sequence

from ..hashing import file_sha256
from ..scratch import _reflink_copy
from ..validation import (
    ValidationError,
    validate_identifier,
    validate_non_negative_int,
    validate_version_tag,
)
from .compose import _STAGE_OK_SENTINEL
from .models import _ok_path, _require_field
from .normalize import _create_tar_archive, normalize_pack_tree
from .verify import _scan_tar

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
class PromotedLayerExportReceipt:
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
    def from_dict(cls, data: Mapping[str, Any]) -> "PromotedLayerExportReceipt":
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


PromotedLayerReceipt = PromotedLayerExportReceipt


def read_promoted_layer_receipt(path: Path | str) -> PromotedLayerExportReceipt:
    """Read and validate a promoted-layer `.tar.ok` receipt JSON file."""
    ok_file = _ok_path(path)
    return PromotedLayerExportReceipt.from_dict(json.loads(ok_file.read_text(encoding="utf-8")))


def discover_exported_promoted_layers(export_dir: Path | str) -> list[tuple[Path, PromotedLayerExportReceipt]]:
    """Scan `export_dir/*.tar.ok` for verified promoted-layer exports with matching `.tar` archives."""
    root = Path(export_dir)
    if not root.is_dir():
        return []
    found: list[tuple[Path, PromotedLayerExportReceipt]] = []
    for ok_file in sorted(root.glob("*.tar.ok")):
        if ok_file.name.startswith(".") or not ok_file.is_file():
            continue
        try:
            raw = json.loads(ok_file.read_text(encoding="utf-8"))
            if not isinstance(raw, Mapping) or raw.get("kind") != _PROMOTED_LAYER_KIND:
                continue
            receipt = PromotedLayerExportReceipt.from_dict(raw)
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


scan_promoted_layer_exports = discover_exported_promoted_layers


def export_promoted_layer_archive(
    layer_dir: Path | str,
    *,
    layer_name: str,
    toolchain: str,
    export_dir: Path | str,
    parent_layer: tuple[str, str] | None = None,
    packages: Mapping[str, str] | None = None,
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
            receipt = PromotedLayerExportReceipt(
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
