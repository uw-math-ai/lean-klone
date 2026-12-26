"""Workspace provisioning, synchronization, import materialization, and DAG analysis.

Extracted from `CompileServerEngine` to encapsulate workspace lookup/creation, two-step
full/delta manifest sync, overlay metadata and hermetic closure validation, atomic
workspace file mutations, upstream `.olean` materialization, and transitive import
analysis behind `WorkspaceSyncService`.
"""

from __future__ import annotations

import base64
from collections import deque
import os
from pathlib import Path
import re
import shutil
import time
from typing import Any, Callable, Mapping, Sequence
import uuid

from .custodian import (
    _MODULE_LIB_SUFFIXES,
    SyncResult,
    WorkspaceAnalysis,
    WorkspaceCustodian,
    assert_within_workspace,
    extract_lean_imports,
    file_uses_module_system,
    manifest_digest,
    purge_module_artifacts,
    validate_workspace_relpath,
)
from .lsp import WATCHED_FILE_CHANGED, WATCHED_FILE_CREATED, WATCHED_FILE_DELETED
from .packs import (
    compose_layered_workspace,
    lean_file_to_module,
    manifest_pins_are_subset,
    module_to_local_lean_path,
    parse_manifest_package_pins_bytes,
    project_source_roots,
)
from .scratch import replace_file
from .store import (
    IMMUTABLE_METADATA_FILES,
    OVERLAY_ALLOWED_METADATA_FILES,
    PROTECTED_METADATA_FILES,
    ApiError,
    LayerSpec,
    olean_exists_in_tree,
    sha256_bytes,
    sha256_file,
    upstream_package_has_source,
    utc_now,
    validate_hermetic_project_closure,
)
from .validation import ValidationError, validate_identifier

MAX_SYNC_AUTO_MATERIALIZE_FILES = 256
_LEAN_MODULE_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$")


class WorkspaceSyncService:
    """Handles workspace provisioning, manifest sync, upstream materialization, and import analysis."""

    def __init__(self, engine: Any, *, replace_file_fn: Callable[[Path, Path], None] | None = None) -> None:
        self._engine = engine
        self._replace_file_fn = replace_file_fn or replace_file

    def lookup_existing_workspace_locked(self, workspace_id: str, layer: LayerSpec) -> WorkspaceCustodian | None:
        if workspace_id in self._engine._deleting_workspaces:
            raise ApiError(
                409,
                "workspace_busy",
                f"workspace {workspace_id!r} is currently being deleted; retry shortly",
                retryable=True,
                details={"workspace_id": workspace_id},
            )
        if workspace_id in self._engine._creating_workspaces:
            raise ApiError(
                409,
                "workspace_busy",
                f"workspace {workspace_id!r} is currently being created; retry shortly",
                retryable=True,
                details={"workspace_id": workspace_id},
            )
        existing = self._engine._workspaces.get(workspace_id)
        if existing is not None and existing.layer != layer:
            raise ApiError(
                409,
                "metadata_change_requires_layer_rebuild",
                f"workspace {workspace_id!r} is bound to ({existing.layer.toolchain}, {existing.layer.name}), "
                f"not ({layer.toolchain}, {layer.name}); delete and recreate workspace",
            )
        return existing

    def get_or_create_workspace(self, workspace_id: str, toolchain: str, base_layer: str) -> WorkspaceCustodian:
        try:
            validate_identifier(workspace_id, "workspace_id")
        except ValidationError as exc:
            raise ApiError(400, "invalid_workspace_id", str(exc)) from exc
        with self._engine._layer_manager.pinned_layer(toolchain, base_layer) as layer:
            with self._engine._ws_create_cond:
                while workspace_id in self._engine._creating_workspaces:
                    self._engine._ws_create_cond.wait()
                existing = self.lookup_existing_workspace_locked(workspace_id, layer)
                if existing is not None:
                    return existing
                self._engine._creating_workspaces.add(workspace_id)

            ws_dir = self._engine.workspaces_dir / workspace_id
            created = False
            try:
                shared_pkgs = self._engine._layer_manager.ensure_shared_packages(layer)
                self._engine._require_scratch_headroom()

                if ws_dir.exists():
                    shutil.rmtree(ws_dir)
                empty_proj = self._engine.work_root / f".empty-init-{uuid.uuid4().hex[:8]}"
                empty_proj.mkdir(parents=True, exist_ok=True)
                try:
                    for meta_name in PROTECTED_METADATA_FILES:
                        src_meta = layer.path / meta_name
                        if src_meta.is_file():
                            shutil.copy2(src_meta, empty_proj / meta_name)
                    compose_layered_workspace(
                        layer.path,
                        empty_proj,
                        ws_dir,
                        strict_manifest=False,
                        private_lake=True,
                        shared_packages_dir=shared_pkgs,
                    )
                finally:
                    shutil.rmtree(empty_proj, ignore_errors=True)

                base_meta: dict[str, str] = {}
                for meta_name in PROTECTED_METADATA_FILES:
                    p = ws_dir / meta_name
                    if p.is_file():
                        base_meta[meta_name] = sha256_file(p)

                rec = WorkspaceCustodian(
                    workspace_id=workspace_id,
                    layer=layer,
                    path=ws_dir,
                    base_metadata_hashes=base_meta,
                )
                with self._engine._ws_create_cond:
                    self._engine._workspaces[workspace_id] = rec
                    created = True
                return rec
            except BaseException:
                if not created and ws_dir.exists():
                    shutil.rmtree(ws_dir, ignore_errors=True)
                raise
            finally:
                with self._engine._ws_create_cond:
                    self._engine._creating_workspaces.discard(workspace_id)
                    self._engine._ws_create_cond.notify_all()

    def require_workspace(self, workspace_id: str, *, allow_dirty: bool = False) -> WorkspaceCustodian:
        with self._engine._guard:
            if workspace_id in self._engine._deleting_workspaces:
                raise ApiError(
                    409,
                    "workspace_busy",
                    f"workspace {workspace_id!r} is currently being deleted; retry shortly",
                    retryable=True,
                    details={"workspace_id": workspace_id},
                )
            if workspace_id in self._engine._creating_workspaces:
                raise ApiError(
                    409,
                    "workspace_busy",
                    f"workspace {workspace_id!r} is currently being created; retry shortly",
                    retryable=True,
                    details={"workspace_id": workspace_id},
                )
            rec = self._engine._workspaces.get(workspace_id)
        if rec is None:
            raise ApiError(
                404,
                "workspace_not_found",
                f"workspace {workspace_id!r} does not exist on this server; sync it first",
                retryable=True,
            )
        if not allow_dirty:
            with rec.meta_lock:
                is_dirty = rec.dirty
            if is_dirty:
                raise ApiError(
                    409,
                    "workspace_dirty",
                    f"workspace {workspace_id!r} suffered an interrupted sync; run a full sync to repair it",
                    retryable=True,
                    details={"workspace_id": workspace_id},
                )
        return rec

    def _resolve_sync_file_bytes(
        self, rec: WorkspaceCustodian, rel: str, sha: str, decoded_blobs: Mapping[str, bytes]
    ) -> bytes | None:
        raw = decoded_blobs.get(sha)
        if raw is not None:
            return raw
        raw = self._engine._blob_store.read_blob(sha)
        if raw is not None:
            return raw
        ws_file = rec.path / rel
        if ws_file.is_file():
            return ws_file.read_bytes()
        base_file = rec.layer.path / rel
        if base_file.is_file():
            return base_file.read_bytes()
        return None

    @staticmethod
    def _validate_sha256_hex(value: Any, label: str) -> str:
        if not isinstance(value, str) or len(value) != 64 or any(c not in "0123456789abcdef" for c in value.lower()):
            raise ApiError(400, "invalid_request", f"invalid sha256 for {label}: {value!r}")
        return value.lower()

    def _preflight_sync_metadata_and_dirs(
        self,
        rec: WorkspaceCustodian,
        *,
        is_delta: bool,
        effective_overlay: bool,
        cur_files: Mapping[str, str],
        was_dirty: bool,
        expected_base_sha: str | None,
        normalized_manifest: dict[str, str],
        normalized_delta: Mapping[str, str],
        normalized_deleted: Sequence[str],
        normalized_keep_dirs: Sequence[str],
    ) -> dict[str, str]:
        """Validate delta base digest, metadata immutability/deletion rules, and `keep_dirs` collisions."""
        strict_meta = IMMUTABLE_METADATA_FILES if effective_overlay else PROTECTED_METADATA_FILES
        if is_delta:
            actual_digest = manifest_digest(cur_files)
            if was_dirty or actual_digest != expected_base_sha:
                raise ApiError(
                    409,
                    "manifest_base_mismatch",
                    f"workspace {rec.workspace_id!r} requires full resync (dirty={was_dirty}, "
                    f"digest={actual_digest[:12]} vs expected={expected_base_sha[:12] if expected_base_sha else ''})",
                    retryable=True,
                    details={
                        "expected_manifest_sha256": expected_base_sha,
                        "actual_manifest_sha256": None if was_dirty else actual_digest,
                        "dirty": was_dirty,
                    },
                    blame="client_contract",
                )
            for rel in normalized_deleted:
                if rel in strict_meta:
                    raise ApiError(
                        409,
                        "metadata_change_requires_layer_rebuild",
                        f"cannot mutate {rel!r} inside a live workspace; rebuild the base layer",
                        details={"file": rel},
                    )
            resolved_manifest = dict(cur_files)
            for rel in normalized_deleted:
                resolved_manifest.pop(rel, None)
            resolved_manifest.update(normalized_delta)
        else:
            resolved_manifest = normalized_manifest

        # Preflight: forbid deleting required overlay metadata (lake-manifest.json or the sole lakefile)
        # instead of silently ignoring the deletion while returning applied=True.
        if effective_overlay:
            mf_deleted = (
                ("lake-manifest.json" in normalized_deleted)
                if is_delta
                else ("lake-manifest.json" in cur_files and "lake-manifest.json" not in resolved_manifest)
            )
            if mf_deleted:
                raise ApiError(
                    409,
                    "metadata_change_requires_layer_rebuild",
                    "cannot delete 'lake-manifest.json' from a live overlay workspace; rebuild or recreate workspace",
                    details={"file": "lake-manifest.json"},
                )
            lf_deleted = (
                any(k in normalized_deleted for k in ("lakefile.toml", "lakefile.lean"))
                if is_delta
                else any(k in cur_files and k not in resolved_manifest for k in ("lakefile.toml", "lakefile.lean"))
            )
            if lf_deleted and ("lakefile.toml" not in resolved_manifest and "lakefile.lean" not in resolved_manifest):
                raise ApiError(
                    409,
                    "metadata_change_requires_layer_rebuild",
                    "cannot delete the sole lakefile from a live overlay workspace; replace it or recreate workspace",
                    details={"file": "lakefile"},
                )

        # Preflight: reject keep_dirs colliding with any desired file path (or parent/child path conflict).
        desired_file_set = set(resolved_manifest.keys())
        desired_parent_dirs: set[str] = set()
        for rel in desired_file_set:
            parts = rel.split("/")
            for idx in range(1, len(parts)):
                desired_parent_dirs.add("/".join(parts[:idx]))
        for rel in desired_file_set:
            if rel in desired_parent_dirs:
                raise ApiError(400, "invalid_path", f"file path collides with directory prefix: {rel!r}")
        for d in normalized_keep_dirs:
            if d in desired_file_set:
                raise ApiError(400, "invalid_path", f"keep_dir {d!r} collides with file in manifest")
            d_parts = d.split("/")
            for idx in range(1, len(d_parts)):
                prefix = "/".join(d_parts[:idx])
                if prefix in desired_file_set:
                    raise ApiError(400, "invalid_path", f"keep_dir {d!r} traverses file {prefix!r} in manifest")
            existing_d = rec.path / d
            assert_within_workspace(rec.path, existing_d)
            if existing_d.exists() and not existing_d.is_dir():
                will_delete = (d in cur_files) and (d not in desired_file_set) and (d not in PROTECTED_METADATA_FILES)
                if not will_delete:
                    raise ApiError(400, "invalid_path", f"keep_dir {d!r} collides with existing non-directory file")

        strict_check_source = normalized_delta if is_delta else resolved_manifest
        for meta_name in strict_meta:
            if meta_name in strict_check_source:
                expected = rec.base_metadata_hashes.get(meta_name)
                if expected is None or strict_check_source[meta_name] != expected:
                    raise ApiError(
                        409,
                        "metadata_change_requires_layer_rebuild",
                        f"cannot mutate {meta_name!r} inside a live workspace; rebuild the base layer",
                        details={"file": meta_name},
                    )
        return resolved_manifest

    def _validate_overlay_metadata_and_closure(
        self,
        rec: WorkspaceCustodian,
        normalized_manifest: Mapping[str, str],
        decoded_blobs: Mapping[str, bytes],
    ) -> None:
        """Validate overlaid `lake-manifest.json` pins and hermetic closure (Note [Hermetic Closure & Metadata Overlay])."""
        toml_bytes = (
            self._resolve_sync_file_bytes(rec, "lakefile.toml", normalized_manifest["lakefile.toml"], decoded_blobs)
            if "lakefile.toml" in normalized_manifest
            else None
        )
        mf_bytes: bytes | None = None
        if "lake-manifest.json" in normalized_manifest:
            mf_sha = normalized_manifest["lake-manifest.json"]
            mf_bytes = self._resolve_sync_file_bytes(rec, "lake-manifest.json", mf_sha, decoded_blobs)
            if mf_sha != rec.base_metadata_hashes.get("lake-manifest.json"):
                if mf_bytes is None:
                    raise ApiError(
                        409,
                        "metadata_change_requires_layer_rebuild",
                        "unable to validate overlaid lake-manifest.json",
                        details={"file": "lake-manifest.json"},
                    )
                try:
                    new_pins = parse_manifest_package_pins_bytes(mf_bytes)
                except Exception as exc:
                    raise ApiError(
                        409,
                        "metadata_change_requires_layer_rebuild",
                        f"invalid lake-manifest.json: {exc}",
                        details={"file": "lake-manifest.json"},
                    ) from exc
                if not manifest_pins_are_subset(new_pins, rec.layer.packages):
                    mismatched = {
                        k: {"requested": v, "layer": rec.layer.packages.get(k)}
                        for k, v in new_pins.items()
                        if rec.layer.packages.get(k) != v
                    }
                    raise ApiError(
                        409,
                        "metadata_change_requires_layer_rebuild",
                        "overlaid lake-manifest.json requires package pins not satisfied by base layer",
                        details={"file": "lake-manifest.json", "mismatched_packages": mismatched},
                    )
        escapes = validate_hermetic_project_closure(toml_bytes=toml_bytes, manifest_bytes=mf_bytes)
        if escapes:
            raise ApiError(
                400,
                "non_hermetic_path_dependency",
                "overlaid project declares parent-escaping relative path dependency(ies) that cannot mount hermetically: "
                + ", ".join(escapes),
                details={"escaping_paths": escapes},
            )

    def _apply_workspace_mutations(
        self,
        rec: WorkspaceCustodian,
        *,
        cur_files: dict[str, str],
        matched_on_disk: Sequence[tuple[str, str]],
        to_copy_from_base: Sequence[tuple[str, str]],
        to_write: Sequence[tuple[str, str]],
        decoded_blobs: Mapping[str, bytes],
        normalized_manifest: Mapping[str, str],
        normalized_deleted: Sequence[str],
        normalized_keep_dirs: Sequence[str],
        is_delta: bool,
        was_dirty: bool,
        effective_overlay: bool,
        overlay_meta_touched: bool,
    ) -> tuple[list[str], list[str], list[str], list[tuple[str, int]], bool]:
        """Apply ALL disk writes & deletions BEFORE touching LSP (Note [Write-Before-LSP & Ghost-.olean Soundness]).

        If any disk mutation fails mid-apply, invalidates `rec.dirty = True` and clears `rec.files`
        so no future delta sync or check/build can trust a stale digest over a half-written tree.
        """
        written_paths: list[str] = []
        watched_changes: list[tuple[str, int]] = []
        deleted_paths: list[str] = []
        purged_artifacts: list[str] = []
        metadata_changed = False
        try:
            for rel, sha in matched_on_disk:
                cur_files[rel] = sha
            for rel, sha in to_copy_from_base:
                target = rec.path / rel
                assert_within_workspace(rec.path, target)
                existed = target.is_file()
                target.parent.mkdir(parents=True, exist_ok=True)
                target.unlink(missing_ok=True)
                shutil.copy2(rec.layer.path / rel, target)
                cur_files[rel] = sha
                written_paths.append(rel)
                if rel in OVERLAY_ALLOWED_METADATA_FILES:
                    metadata_changed = True
                watched_changes.append((rel, WATCHED_FILE_CHANGED if existed else WATCHED_FILE_CREATED))
            for rel, sha in to_write:
                target = rec.path / rel
                assert_within_workspace(rec.path, target)
                existed = target.is_file()
                tmp_file = self._engine.work_root / f".blob-{uuid.uuid4().hex}"
                try:
                    if sha in decoded_blobs:
                        tmp_file.write_bytes(decoded_blobs[sha])
                    else:
                        shutil.copyfile(self._engine._blob_store.path_for(sha), tmp_file)
                    self._replace_file_fn(tmp_file, target)
                finally:
                    tmp_file.unlink(missing_ok=True)
                cur_files[rel] = sha
                written_paths.append(rel)
                if rel in OVERLAY_ALLOWED_METADATA_FILES:
                    metadata_changed = True
                watched_changes.append((rel, WATCHED_FILE_CHANGED if existed else WATCHED_FILE_CREATED))

            if effective_overlay and overlay_meta_touched:
                has_toml = "lakefile.toml" in normalized_manifest
                has_lean = "lakefile.lean" in normalized_manifest
                drop_name = "lakefile.toml" if (has_lean and not has_toml) else ("lakefile.lean" if (has_toml and not has_lean) else None)
                if drop_name and (rec.path / drop_name).is_file():
                    (rec.path / drop_name).unlink(missing_ok=True)
                    cur_files.pop(drop_name, None)
                    deleted_paths.append(drop_name)
                    metadata_changed = True

            desired = set(normalized_manifest.keys())
            if is_delta:
                for rel in normalized_deleted:
                    if rel in PROTECTED_METADATA_FILES or rel in desired:
                        continue
                    target = rec.path / rel
                    assert_within_workspace(rec.path, target)
                    was_tracked = rel in cur_files
                    existed_on_disk = target.is_file() or target.is_symlink()
                    if existed_on_disk:
                        target.unlink(missing_ok=True)
                    if was_tracked:
                        del cur_files[rel]
                    purged = purge_module_artifacts(rec.path, rel)
                    if was_tracked or existed_on_disk or purged:
                        deleted_paths.append(rel)
                        purged_artifacts.extend(purged)
                        watched_changes.append((rel, WATCHED_FILE_DELETED))
            else:
                for rel in sorted(list(cur_files.keys())):
                    if rel in PROTECTED_METADATA_FILES or rel in desired:
                        continue
                    target = rec.path / rel
                    assert_within_workspace(rec.path, target)
                    target.unlink(missing_ok=True)
                    del cur_files[rel]
                    deleted_paths.append(rel)
                    purged_artifacts.extend(purge_module_artifacts(rec.path, rel))
                    watched_changes.append((rel, WATCHED_FILE_DELETED))

                # Remove any untracked workspace files on disk outside `.git`/`.lake`/protected
                # metadata (including base-layer files omitted from a full manifest or dirty leftovers)
                # and purge their module artifacts.
                for dirpath, dirnames, filenames in os.walk(rec.path):
                    cur_dir = Path(dirpath)
                    if cur_dir == rec.path:
                        dirnames[:] = [dn for dn in sorted(dirnames) if dn not in (".git", ".lake")]
                    else:
                        dirnames[:] = sorted(dirnames)
                    for fname in sorted(filenames):
                        fpath = cur_dir / fname
                        rel_disk = fpath.relative_to(rec.path).as_posix()
                        if rel_disk in desired or rel_disk in PROTECTED_METADATA_FILES:
                            continue
                        assert_within_workspace(rec.path, fpath)
                        fpath.unlink(missing_ok=True)
                        deleted_paths.append(rel_disk)
                        purged_artifacts.extend(purge_module_artifacts(rec.path, rel_disk))
                        watched_changes.append((rel_disk, WATCHED_FILE_DELETED))

                # Also purge ghost root-package `.olean`/`.ilean` artifacts inherited from the base
                # layer whose corresponding `.lean` module is absent from the full manifest.
                lib_base = rec.path / ".lake" / "build" / "lib" / "lean"
                if lib_base.is_dir():
                    ws_roots = project_source_roots(rec.path)
                    desired_modules = {
                        mod
                        for rel in desired
                        if rel.endswith(".lean")
                        and (mod := lean_file_to_module(rec.path, rel, source_roots=ws_roots)) is not None
                    }
                    ghost_stems: set[str] = set()
                    sorted_suffixes = sorted(_MODULE_LIB_SUFFIXES, key=len, reverse=True)
                    for dirpath, _, filenames in os.walk(lib_base):
                        cur_dir = Path(dirpath)
                        for fname in filenames:
                            rel_art = (cur_dir / fname).relative_to(lib_base).as_posix()
                            for suf in sorted_suffixes:
                                if rel_art.endswith(suf):
                                    stem = rel_art[: -len(suf)]
                                    if stem and stem.replace("/", ".") not in desired_modules:
                                        ghost_stems.add(stem)
                                    break
                    for stem in sorted(ghost_stems):
                        purged_artifacts.extend(purge_module_artifacts(rec.path, f"{stem}.lean"))

            for d in normalized_keep_dirs:
                dir_path = rec.path / d
                assert_within_workspace(rec.path, dir_path)
                dir_path.mkdir(parents=True, exist_ok=True)
        except BaseException:
            with rec.meta_lock:
                rec.dirty = True
                rec.files.clear()
            self._engine._lsp_pool.evict(rec.workspace_id, only_if_idle=False)
            raise
        return written_paths, deleted_paths, purged_artifacts, watched_changes, metadata_changed

    def sync_workspace(
        self,
        workspace_id: str,
        *,
        toolchain: str,
        base_layer: str,
        manifest: Mapping[str, str] | None = None,
        base_manifest_sha256: str | None = None,
        delta_manifest: Mapping[str, str] | None = None,
        deleted_files: Sequence[str] = (),
        blobs: Mapping[str, str] | None = None,
        keep_dirs: Sequence[str] = (),
        busy_wait_s: float | None = None,
        cancel_active_builds: bool = False,
        allow_metadata_overlay: bool = False,
    ) -> SyncResult:
        """Two-step manifest handshake: full manifest or delta fast-path (`base_manifest_sha256`)."""
        self._engine._require_not_draining()
        self._engine._touch_activity()

        is_delta = base_manifest_sha256 is not None
        if manifest is not None and is_delta:
            raise ApiError(
                400,
                "invalid_request",
                "specify either 'manifest' or 'base_manifest_sha256' delta sync, not both",
            )
        if manifest is None and not is_delta:
            raise ApiError(400, "invalid_request", "sync requires either 'manifest' or 'base_manifest_sha256'")
        if not is_delta and (delta_manifest is not None or deleted_files):
            raise ApiError(400, "invalid_request", "'delta_manifest' and 'deleted_files' require 'base_manifest_sha256'")

        normalized_manifest: dict[str, str] = {}
        normalized_delta: dict[str, str] = {}
        normalized_deleted: list[str] = []
        expected_base_sha: str | None = None

        if is_delta:
            expected_base_sha = self._validate_sha256_hex(base_manifest_sha256, "base_manifest_sha256")
            if delta_manifest is not None:
                if not isinstance(delta_manifest, Mapping):
                    raise ApiError(400, "invalid_request", "delta_manifest must be a JSON object mapping rel_path -> sha256")
                for raw_path, sha in delta_manifest.items():
                    rel = validate_workspace_relpath(raw_path)
                    normalized_delta[rel] = self._validate_sha256_hex(sha, repr(rel))
            if isinstance(deleted_files, (str, bytes)) or not isinstance(deleted_files, Sequence):
                raise ApiError(400, "invalid_request", "deleted_files must be a list of workspace-relative paths")
            normalized_deleted = sorted({validate_workspace_relpath(raw_path) for raw_path in deleted_files})
            overlap = sorted(set(normalized_delta) & set(normalized_deleted))
            if overlap:
                raise ApiError(
                    400,
                    "invalid_request",
                    f"paths cannot appear in both delta_manifest and deleted_files: {', '.join(overlap[:5])}",
                )
        else:
            if not isinstance(manifest, Mapping):
                raise ApiError(400, "invalid_request", "manifest must be a JSON object mapping rel_path -> sha256")
            for raw_path, sha in manifest.items():
                rel = validate_workspace_relpath(raw_path)
                normalized_manifest[rel] = self._validate_sha256_hex(sha, repr(rel))

        normalized_keep_dirs = [validate_workspace_relpath(d) for d in keep_dirs]
        if is_delta:
            try:
                validate_identifier(workspace_id, "workspace_id")
            except ValidationError as exc:
                raise ApiError(400, "invalid_workspace_id", str(exc)) from exc
            layer = self._engine._layer_manager.resolve_layer(toolchain, base_layer)
            with self._engine._guard:
                rec = self.lookup_existing_workspace_locked(workspace_id, layer)
            if rec is None:
                raise ApiError(
                    409,
                    "manifest_base_mismatch",
                    f"workspace {workspace_id!r} does not exist on this server; retry with full manifest",
                    retryable=True,
                    details={"expected_manifest_sha256": expected_base_sha, "actual_manifest_sha256": None},
                    blame="client_contract",
                )
        else:
            rec = self.get_or_create_workspace(workspace_id, toolchain, base_layer)
        effective_overlay = bool(allow_metadata_overlay or rec.layer.allow_metadata_overlay)

        if cancel_active_builds:
            self._engine._cancel_workspace_builds(workspace_id, reason="superseded_by_sync")

        eff_wait = self._engine.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        with rec.fs_lock, self._engine._scheduler.acquire_non_build_access(workspace_id, wait_s=eff_wait):
            skip_meta = IMMUTABLE_METADATA_FILES if effective_overlay else PROTECTED_METADATA_FILES
            with rec.meta_lock:
                if rec.reclaimed:
                    raise ApiError(
                        404,
                        "workspace_not_found",
                        f"workspace {workspace_id!r} does not exist on this server; sync it first",
                        retryable=True,
                    )
                cur_files = dict(rec.files)
                was_dirty = rec.dirty

            normalized_manifest = self._preflight_sync_metadata_and_dirs(
                rec,
                is_delta=is_delta,
                effective_overlay=effective_overlay,
                cur_files=cur_files,
                was_dirty=was_dirty,
                expected_base_sha=expected_base_sha,
                normalized_manifest=normalized_manifest,
                normalized_delta=normalized_delta,
                normalized_deleted=normalized_deleted,
                normalized_keep_dirs=normalized_keep_dirs,
            )

            decoded_blobs: dict[str, bytes] = {}
            if blobs:
                for sha, b64_payload in blobs.items():
                    key = sha.lower()
                    try:
                        raw = base64.b64decode(b64_payload.encode("ascii"), validate=True)
                    except Exception as exc:
                        raise ApiError(400, "invalid_request", f"invalid base64 blob for {sha!r}") from exc
                    if sha256_bytes(raw) != key:
                        raise ApiError(400, "invalid_request", f"blob content digest mismatch for {sha!r}")
                    decoded_blobs[key] = raw
                    self._engine._tracer.save_blob(key, raw)

            need_blobs: list[str] = []
            need_blobs_set: set[str] = set()
            to_write: list[tuple[str, str]] = []
            to_copy_from_base: list[tuple[str, str]] = []
            matched_on_disk: list[tuple[str, str]] = []

            scan_items = sorted(normalized_delta.items()) if is_delta else sorted(normalized_manifest.items())
            candidate_blob_shas: set[str] = {
                sha for rel, sha in scan_items if rel not in skip_meta and sha not in decoded_blobs
            }
            if effective_overlay:
                for meta_name in ("lakefile.toml", "lake-manifest.json"):
                    meta_sha = normalized_manifest.get(meta_name)
                    if meta_sha and meta_sha not in decoded_blobs:
                        candidate_blob_shas.add(meta_sha)

            with self._engine._blob_store.pin_blobs(candidate_blob_shas):
                for rel, sha in scan_items:
                    if rel in skip_meta:
                        continue
                    target = rec.path / rel
                    if not was_dirty and cur_files.get(rel) == sha and target.is_file():
                        continue
                    if target.is_file() and not target.is_symlink() and sha256_file(target) == sha:
                        matched_on_disk.append((rel, sha))
                        continue
                    base_candidate = rec.layer.path / rel
                    if base_candidate.is_file() and not base_candidate.is_symlink() and sha256_file(base_candidate) == sha:
                        to_copy_from_base.append((rel, sha))
                        continue
                    if sha in decoded_blobs:
                        to_write.append((rel, sha))
                    elif self._engine._blob_store.has_blob(sha):
                        self._engine._blob_store.touch_blob(sha)
                        to_write.append((rel, sha))
                    elif sha not in need_blobs_set:
                        need_blobs_set.add(sha)
                        need_blobs.append(sha)

                if need_blobs:
                    with rec.meta_lock:
                        if not is_delta and not was_dirty:
                            for rel, sha in matched_on_disk:
                                cur_files[rel] = sha
                            rec.files = cur_files
                        digest = manifest_digest(rec.files)
                    return SyncResult(
                        workspace_id=workspace_id,
                        applied=False,
                        need_blobs=tuple(need_blobs),
                        written=(),
                        deleted=(),
                        purged_artifacts=(),
                        manifest_sha256=digest,
                        delta_applied=False,
                    )

                overlay_meta_touched = (not is_delta) or bool(
                    (set(normalized_delta) | set(normalized_deleted)) & OVERLAY_ALLOWED_METADATA_FILES
                )
                if effective_overlay and overlay_meta_touched:
                    self._validate_overlay_metadata_and_closure(rec, normalized_manifest, decoded_blobs)

                written_paths, deleted_paths, purged_artifacts, watched_changes, metadata_changed = (
                    self._apply_workspace_mutations(
                        rec,
                        cur_files=cur_files,
                        matched_on_disk=matched_on_disk,
                        to_copy_from_base=to_copy_from_base,
                        to_write=to_write,
                        decoded_blobs=decoded_blobs,
                        normalized_manifest=normalized_manifest,
                        normalized_deleted=normalized_deleted,
                        normalized_keep_dirs=normalized_keep_dirs,
                        is_delta=is_delta,
                        was_dirty=was_dirty,
                        effective_overlay=effective_overlay,
                        overlay_meta_touched=overlay_meta_touched,
                    )
                )

            with rec.meta_lock:
                rec.files = cur_files
                rec.dirty = False
                rec.last_used_utc = utc_now()
                rec.last_used_mono = time.monotonic()
                digest = manifest_digest(rec.files)
                first_scan = not rec.scanned_initial_imports
                scan_candidates = (
                    [p for p in sorted(rec.files) if p.endswith(".lean")]
                    if first_scan
                    else [p for p in written_paths if p.endswith(".lean")]
                )
                scan_lean_paths = scan_candidates if len(scan_candidates) <= MAX_SYNC_AUTO_MATERIALIZE_FILES else []

            materialized = self.auto_materialize_for_files(rec, scan_lean_paths, notify_lsp=False)
            if self._engine.config.auto_materialize_imports and first_scan:
                with rec.meta_lock:
                    rec.scanned_initial_imports = True

            if metadata_changed:
                self._engine._lsp_pool.evict(workspace_id, only_if_idle=False)
            else:
                self._engine._lsp_pool.notify_if_warm(
                    workspace_id,
                    watched_changes,
                    close_open_files=bool(materialized or purged_artifacts),
                )

            return SyncResult(
                workspace_id=workspace_id,
                applied=True,
                need_blobs=(),
                written=tuple(written_paths),
                deleted=tuple(deleted_paths),
                purged_artifacts=tuple(purged_artifacts),
                manifest_sha256=digest,
                materialized_imports=tuple(materialized),
                delta_applied=is_delta,
            )

    def materialize_workspace_imports(
        self,
        workspace_id: str,
        *,
        modules: Sequence[str] | None = None,
        busy_wait_s: float | None = None,
    ) -> dict[str, Any]:
        """Explicitly materialize missing upstream `.olean`s for `modules` (or all workspace `.lean` imports)."""
        self._engine._require_not_draining()
        self._engine._require_scratch_headroom()
        self._engine._touch_activity()
        rec = self.require_workspace(workspace_id)
        eff_wait = self._engine.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)

        with rec.fs_lock, self._engine._scheduler.acquire_non_build_access(workspace_id, wait_s=eff_wait):
            with rec.meta_lock:
                if rec.reclaimed:
                    raise ApiError(
                        404,
                        "workspace_not_found",
                        f"workspace {workspace_id!r} does not exist on this server; sync it first",
                        retryable=True,
                    )
                if rec.dirty:
                    raise ApiError(
                        409,
                        "workspace_dirty",
                        f"workspace {workspace_id!r} suffered an interrupted sync; run a full sync to repair it",
                        retryable=True,
                        details={"workspace_id": workspace_id},
                    )
            if modules is not None:
                requested = []
                for m in modules:
                    if not isinstance(m, str) or not _LEAN_MODULE_RE.fullmatch(m):
                        raise ApiError(400, "invalid_request", f"invalid Lean module name: {m!r}")
                    requested.append(m)
            else:
                requested = []
                with rec.meta_lock:
                    lean_paths = [p for p in sorted(rec.files) if p.endswith(".lean")]
                for rel in lean_paths:
                    p = rec.path / rel
                    if p.is_file():
                        requested.extend(extract_lean_imports(p.read_text(encoding="utf-8", errors="replace")))
            mat_cpus = self._engine.build_cpu_slices[0] if self._engine.build_cpu_slices else self._engine.lsp_cpu_slice
            shared_pkgs = self._engine._layer_manager.ensure_shared_packages(rec.layer)
            materialized = self._engine._materializer.ensure_modules(
                rec,
                requested,
                cpu_slice=mat_cpus,
                timeout_s=self._engine.config.materialize_timeout_s,
                shared_packages_dir=shared_pkgs,
            )
            rec.touch()
            with rec.meta_lock:
                lean_files = [(p, WATCHED_FILE_CHANGED) for p in sorted(rec.files) if p.endswith(".lean")]
            if materialized:
                self._engine._lsp_pool.notify_if_warm(workspace_id, lean_files, close_open_files=True)
            return {"ok": True, "workspace_id": workspace_id, "materialized_imports": materialized}

    def auto_materialize_for_files(
        self,
        rec: WorkspaceCustodian,
        rel_files: Sequence[str],
        *,
        notify_lsp: bool = True,
    ) -> list[str]:
        if not self._engine.config.auto_materialize_imports or not rel_files:
            return []
        imports: list[str] = []
        for rel in rel_files:
            if not rel.endswith(".lean"):
                continue
            p = rec.path / rel
            if p.is_file():
                imports.extend(extract_lean_imports(p.read_text(encoding="utf-8", errors="replace")))
        if not imports:
            return []
        mat_cpus = self._engine.build_cpu_slices[0] if self._engine.build_cpu_slices else self._engine.lsp_cpu_slice
        shared_pkgs = self._engine._layer_manager.ensure_shared_packages(rec.layer)
        materialized = self._engine._materializer.ensure_modules(
            rec,
            imports,
            cpu_slice=mat_cpus,
            timeout_s=self._engine.config.materialize_timeout_s,
            shared_packages_dir=shared_pkgs,
            allow_untrusted_skip=True,
        )
        if notify_lsp and materialized:
            self._engine._lsp_pool.notify_if_warm(rec.workspace_id, (), close_open_files=True)
        return materialized

    def analyze_workspace(
        self,
        workspace_id: str,
        *,
        files: Sequence[str] | None = None,
        busy_wait_s: float | None = None,
        max_nodes: int = 50000,
    ) -> WorkspaceAnalysis:
        """Walk the transitive import DAG of `files` and report missing `.olean`s + interface compatibility."""
        self._engine._require_not_draining()
        self._engine._touch_activity()
        rec = self.require_workspace(workspace_id)
        eff_wait = self._engine.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        t0 = time.monotonic()

        with rec.fs_lock, self._engine._scheduler.acquire_non_build_access(workspace_id, wait_s=eff_wait):
            with rec.meta_lock:
                if rec.reclaimed:
                    raise ApiError(
                        404,
                        "workspace_not_found",
                        f"workspace {workspace_id!r} does not exist on this server; sync it first",
                        retryable=True,
                    )
                if rec.dirty:
                    raise ApiError(
                        409,
                        "workspace_dirty",
                        f"workspace {workspace_id!r} suffered an interrupted sync; run a full sync to repair it",
                        retryable=True,
                        details={"workspace_id": workspace_id},
                    )
            if files:
                target_files = [validate_workspace_relpath(f) for f in files]
                for rel in target_files:
                    if not (rec.path / rel).is_file():
                        raise ApiError(404, "file_not_found", f"file not found in workspace {workspace_id!r}: {rel}")
            else:
                with rec.meta_lock:
                    target_files = [p for p in sorted(rec.files) if p.endswith(".lean")][:200]

            lean_home = self._engine._layer_manager.get_toolchain_path(rec.layer.toolchain)
            ws_roots = project_source_roots(rec.path)

            ready: set[str] = set()
            missing_local: list[str] = []
            missing_local_set: set[str] = set()
            missing_upstream: list[str] = []
            missing_upstream_set: set[str] = set()
            unknown_imports: list[str] = []
            unknown_set: set[str] = set()
            interface_warnings: list[str] = []
            visited_mods: set[str] = set()
            queue: deque[str] = deque()
            target_modules: list[str] = []

            for rel in target_files:
                tmod = lean_file_to_module(rec.path, rel, source_roots=ws_roots)
                if tmod and tmod not in target_modules:
                    target_modules.append(tmod)
                p = rec.path / rel
                if p.is_file():
                    text = p.read_text(encoding="utf-8", errors="replace")
                    direct_imports = extract_lean_imports(text)
                    if (
                        rec.layer.artifact_mode == "public_only"
                        and not file_uses_module_system(text)
                        and any(module_to_local_lean_path(rec.path, imp, source_roots=ws_roots) is None for imp in direct_imports)
                    ):
                        interface_warnings.append(
                            f"{rel}: non-module file on public_only layer {rec.layer.name!r} imports upstream modules "
                            "without .olean.private artifacts; add a `module` header or use a full-artifact layer"
                        )
                    for imp in direct_imports:
                        if imp not in visited_mods:
                            visited_mods.add(imp)
                            queue.append(imp)

            while queue and len(visited_mods) <= max_nodes:
                mod = queue.popleft()
                if not _LEAN_MODULE_RE.fullmatch(mod):
                    continue
                if olean_exists_in_tree(rec.path, lean_home, mod):
                    ready.add(mod)
                    continue
                local_src = module_to_local_lean_path(rec.path, mod, source_roots=ws_roots)
                if local_src is not None:
                    if mod not in missing_local_set:
                        missing_local_set.add(mod)
                        missing_local.append(mod)
                    try:
                        sub_imports = extract_lean_imports(local_src.read_text(encoding="utf-8", errors="replace"))
                    except OSError:
                        sub_imports = []
                    for sub in sub_imports:
                        if sub not in visited_mods:
                            visited_mods.add(sub)
                            queue.append(sub)
                elif upstream_package_has_source(rec.path, mod):
                    if mod not in missing_upstream_set:
                        missing_upstream_set.add(mod)
                        missing_upstream.append(mod)
                else:
                    if mod not in unknown_set:
                        unknown_set.add(mod)
                        unknown_imports.append(mod)

            rec_targets = tuple(target_modules) if (missing_local and target_modules) else tuple(missing_local[:32])
            return WorkspaceAnalysis(
                workspace_id=workspace_id,
                files=tuple(target_files),
                ready_count=len(ready),
                missing_local=tuple(missing_local),
                missing_upstream=tuple(missing_upstream),
                unknown_imports=tuple(unknown_imports),
                recommended_build_targets=rec_targets,
                cold_local_closure=len(missing_local) > 0,
                elapsed_s=time.monotonic() - t0,
                interface_warnings=tuple(interface_warnings),
            )
