"""Layer, toolchain, shared-packages, and synthetic-environment lifecycle manager.

Extracted from `CompileServerEngine` to keep layer/toolchain registration, lazy layer
unpacking + LRU eviction, shared-packages staging, synthetic environment provisioning,
and workspace layer promotion cleanly encapsulated behind `LayerManager`.
"""

from __future__ import annotations

import contextlib
import errno
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import threading
import time
from typing import Any, Callable, Mapping, Sequence
from urllib.parse import urlparse
import uuid

from .packs import (
    copy_tree_skipping_symlinks,
    discover_exported_promoted_layers,
    export_promoted_layer_archive,
    extract_archive_portable,
    manifest_pins_are_subset,
    read_manifest_package_pins,
)
from .store import (
    ApiError,
    LayerSpec,
    LazyLayerSpec,
    TrustedBaseLayer,
    UntrustedDerivedLayer,
    populate_shared_packages_dir,
    refresh_packages_git_index,
    run_trusted_command,
)
from .validation import ValidationError, validate_identifier, validate_version_tag

_GIT_REV_RE = re.compile(r"^[0-9a-fA-F]{7,40}$")
_LAZY_LAYER_OK_SENTINEL = ".lk-layer.ok"


def validate_layer_config(
    layers: Sequence[LayerSpec],
    lazy_layers: Sequence[LazyLayerSpec],
    toolchains: Mapping[str, Path],
) -> None:
    """Validate `ServerConfig` toolchains, eager layers, and lazy layers for consistency."""
    if not layers and not lazy_layers:
        raise ValidationError("ServerConfig requires at least one registered base layer or lazy layer")
    if not toolchains:
        raise ValidationError("ServerConfig requires at least one registered toolchain")
    for tag, tc_path in toolchains.items():
        validate_version_tag(tag)
        if not Path(tc_path).is_dir():
            raise ValidationError(f"toolchain directory does not exist for {tag}: {tc_path}")
    eager_keys: set[tuple[str, str]] = set()
    for layer in layers:
        if layer.toolchain not in toolchains:
            raise ValidationError(
                f"layer {layer.name!r} requires toolchain {layer.toolchain!r}, which is not registered"
            )
        eager_keys.add((layer.toolchain, layer.name))
    seen_lazy: set[tuple[str, str]] = set()
    for lazy in lazy_layers:
        if not isinstance(lazy, LazyLayerSpec):
            raise ValidationError(f"lazy_layers entries must be LazyLayerSpec, got {type(lazy).__name__}")
        if lazy.toolchain not in toolchains:
            raise ValidationError(
                f"lazy layer {lazy.name!r} requires toolchain {lazy.toolchain!r}, which is not registered"
            )
        if not lazy.archive_path.is_file():
            raise ValidationError(f"lazy layer archive does not exist: {lazy.archive_path}")
        key = (lazy.toolchain, lazy.name)
        if key in eager_keys:
            raise ValidationError(f"layer ({lazy.toolchain}, {lazy.name}) cannot be registered as both eager and lazy")
        if key in seen_lazy:
            raise ValidationError(f"duplicate lazy layer ({lazy.toolchain}, {lazy.name})")
        seen_lazy.add(key)


class LayerManager:
    """Thread-safe registry and lifecycle manager for toolchains, base layers, and derived layers."""

    def __init__(
        self,
        engine: Any,
        *,
        env_builder: Callable[[Path, str, Sequence[Mapping[str, str]], Path, bool], None] | None = None,
        extract_archive_fn: Callable[..., Path] | None = None,
        run_trusted_fn: Callable[..., int] | None = None,
    ) -> None:
        self._engine = engine
        self._env_builder = env_builder
        self._extract_archive_fn = extract_archive_fn or extract_archive_portable
        self._run_trusted_fn = run_trusted_fn or run_trusted_command

        cfg = engine.config
        self._toolchains: dict[str, Path] = {k: Path(v).resolve() for k, v in cfg.toolchains.items()}
        self._layers: dict[tuple[str, str], LayerSpec] = {(l.toolchain, l.name): l for l in cfg.layers}
        self._lazy_layers: dict[tuple[str, str], LazyLayerSpec] = {
            (l.toolchain, l.name): l for l in cfg.lazy_layers
        }
        if cfg.promoted_layers_export_dir is not None:
            export_dir = Path(cfg.promoted_layers_export_dir).resolve()
            if export_dir.is_dir():
                for tar_path, receipt in discover_exported_promoted_layers(export_dir):
                    if receipt.toolchain not in self._toolchains:
                        continue
                    key = (receipt.toolchain, receipt.name)
                    if key in self._layers or key in self._lazy_layers:
                        continue
                    self._lazy_layers[key] = LazyLayerSpec(
                        name=receipt.name,
                        toolchain=receipt.toolchain,
                        archive_path=tar_path,
                        sha256=receipt.sha256,
                        packages=receipt.packages,
                        allow_metadata_overlay=True,
                        layer_kind="untrusted_derived",
                        parent_layer=receipt.parent_layer,
                        source_workspace=receipt.source_workspace,
                        artifact_mode=receipt.artifact_mode,  # type: ignore[arg-type]
                    )
        self._lazy_unpack_dirs: dict[tuple[str, str], Path] = {}
        for key, lazy_spec in self._lazy_layers.items():
            if lazy_spec.unpack_dir is not None:
                self._lazy_unpack_dirs[key] = lazy_spec.unpack_dir.resolve()
            else:
                tc_slug = re.sub(r"[^A-Za-z0-9_-]+", "_", lazy_spec.toolchain)
                self._lazy_unpack_dirs[key] = engine.lazy_layers_dir / f"{lazy_spec.name}-{tc_slug}"
        self._lazy_locks: dict[tuple[str, str], threading.Lock] = {}
        self._lazy_last_used: dict[tuple[str, str], float] = {}
        self._lazy_pins: dict[tuple[str, str], int] = {}

        self._ensure_lock = threading.Lock()
        self._shared_packages: dict[tuple[str, str], Path] = {}
        self._shared_packages_locks: dict[tuple[str, str], threading.Lock] = {}

    def registered_toolchains(self) -> list[str]:
        with self._engine._guard:
            return sorted(self._toolchains.keys())

    def get_toolchain_path(self, tag: str) -> Path:
        with self._engine._guard:
            tc = self._toolchains.get(tag)
        if tc is None:
            raise ApiError(404, "unknown_toolchain", f"toolchain {tag!r} is not registered on this server")
        return tc

    def register_toolchain(self, tag: str, path: Path) -> Path:
        validate_version_tag(tag)
        resolved = Path(path).resolve()
        if not resolved.is_dir():
            raise ValidationError(f"toolchain directory does not exist for {tag}: {resolved}")
        with self._engine._guard:
            self._toolchains[tag] = resolved
        return resolved

    def register_layer(self, spec: LayerSpec) -> LayerSpec:
        with self._engine._guard:
            if spec.toolchain not in self._toolchains:
                raise ValidationError(
                    f"layer {spec.name!r} requires unregistered toolchain {spec.toolchain!r}"
                )
            self._layers[(spec.toolchain, spec.name)] = spec
        return spec

    def get_layer_optional(self, key: tuple[str, str]) -> LayerSpec | None:
        with self._engine._guard:
            return self._layers.get(key)

    def mounted_layer_names_locked(self) -> tuple[str, ...]:
        return tuple(sorted({l.name for l in self._layers.values()}))

    def layer_inventory_locked(self) -> tuple[list[dict[str, Any]], list[str]]:
        items: list[dict[str, Any]] = []
        names: set[str] = set()
        for key, spec in self._layers.items():
            if key in self._lazy_layers:
                continue
            row = spec.to_dict()
            row["mounted"] = True
            row["lazy"] = False
            items.append(row)
            names.add(spec.name)
        for key, lazy_spec in self._lazy_layers.items():
            mat = self._layers.get(key)
            unpack_dir = self._lazy_unpack_dirs[key]
            items.append(lazy_spec.to_dict(mounted=mat is not None, unpack_dir=unpack_dir, materialized=mat))
            names.add(lazy_spec.name)
        return items, sorted(names)

    def layers(self) -> list[dict[str, Any]]:
        with self._engine._guard:
            items, _ = self.layer_inventory_locked()
            return items

    def _lazy_layer_in_use_keys_locked(self) -> set[tuple[str, str]]:
        in_use: set[tuple[str, str]] = {k for k, cnt in self._lazy_pins.items() if cnt > 0}
        for ws in self._engine._workspaces.values():
            in_use.add((ws.layer.toolchain, ws.layer.name))
            if isinstance(ws.layer, UntrustedDerivedLayer) and ws.layer.parent_layer is not None:
                in_use.add(ws.layer.parent_layer)
        for lyr in self._layers.values():
            if isinstance(lyr, UntrustedDerivedLayer) and lyr.parent_layer is not None:
                in_use.add(lyr.parent_layer)
        return in_use

    def _evict_lazy_layers_if_needed(self, *, exclude_key: tuple[str, str] | None = None) -> list[tuple[str, str]]:
        cap = self._engine.config.max_lazy_layers
        if cap is None:
            return []
        evicted: list[tuple[str, str]] = []
        skipped: set[tuple[str, str]] = set()
        while True:
            with self._engine._guard:
                mounted_lazy = [k for k in self._lazy_layers if k in self._layers]
                if len(mounted_lazy) <= cap:
                    break
                in_use = self._lazy_layer_in_use_keys_locked()
                if exclude_key is not None:
                    in_use.add(exclude_key)
                candidates = [k for k in mounted_lazy if k not in in_use and k not in skipped]
                if not candidates:
                    break
                victim = min(candidates, key=lambda k: self._lazy_last_used.get(k, 0.0))
                victim_lock = self._lazy_locks.setdefault(victim, threading.Lock())
                unpack_dir = self._lazy_unpack_dirs[victim]

            did_evict = False
            shared_parent: Path | None = None
            shared_lock: threading.Lock | None = None
            with victim_lock:
                with self._engine._guard:
                    mounted_lazy = [k for k in self._lazy_layers if k in self._layers]
                    in_use = self._lazy_layer_in_use_keys_locked()
                    if exclude_key is not None:
                        in_use.add(exclude_key)
                    if len(mounted_lazy) > cap and victim in self._layers and victim not in in_use:
                        self._layers.pop(victim, None)
                        self._lazy_last_used.pop(victim, None)
                        shared_dir = self._shared_packages.pop(victim, None)
                        if shared_dir is not None:
                            shared_parent = shared_dir.parent
                            shared_lock = self._shared_packages_locks.get(victim)
                        did_evict = True

                if did_evict:
                    unpack_dir.parent.mkdir(parents=True, exist_ok=True)
                    lock_path = unpack_dir.parent / f"{unpack_dir.name}.lock"
                    with lock_path.open("a+") as lock_fh:
                        fcntl.flock(lock_fh.fileno(), fcntl.LOCK_EX)
                        try:
                            if unpack_dir.exists():
                                shutil.rmtree(unpack_dir, ignore_errors=True)
                        finally:
                            fcntl.flock(lock_fh.fileno(), fcntl.LOCK_UN)
                    if shared_parent is not None:
                        if shared_lock is not None:
                            with shared_lock:
                                shutil.rmtree(shared_parent, ignore_errors=True)
                        else:
                            shutil.rmtree(shared_parent, ignore_errors=True)
                    evicted.append(victim)
                else:
                    skipped.add(victim)
        return evicted

    def _materialize_lazy_layer(self, key: tuple[str, str], *, pin: bool = False) -> LayerSpec:
        with self._engine._guard:
            existing = self._layers.get(key)
            if existing is not None:
                if key in self._lazy_layers:
                    self._lazy_last_used[key] = time.monotonic()
                    if pin:
                        self._lazy_pins[key] = self._lazy_pins.get(key, 0) + 1
                return existing
            lazy_spec = self._lazy_layers.get(key)
            if lazy_spec is None:
                avail, avail_names = self.layer_inventory_locked()
                raise ApiError(
                    404,
                    "unknown_layer",
                    f"layer ({key[0]}, {key[1]}) is not registered on this server",
                    details={"available_layers": avail_names, "available": avail},
                )
            layer_lock = self._lazy_locks.setdefault(key, threading.Lock())
            unpack_dir = self._lazy_unpack_dirs[key]

        did_materialize = False
        with contextlib.ExitStack() as stack:
            parent_shared_pkgs: Path | None = None
            if lazy_spec.parent_layer is not None:
                if lazy_spec.parent_layer == key:
                    raise ApiError(
                        400,
                        "invalid_layer_archive",
                        f"lazy layer {lazy_spec.name!r} references itself as parent_layer",
                    )
                parent_tc, parent_name = lazy_spec.parent_layer
                parent_spec = stack.enter_context(self.pinned_layer(parent_tc, parent_name))
                parent_shared_pkgs = self.ensure_shared_packages(parent_spec)

            with layer_lock:
                with self._engine._guard:
                    existing = self._layers.get(key)
                    if existing is not None:
                        self._lazy_last_used[key] = time.monotonic()
                        if pin:
                            self._lazy_pins[key] = self._lazy_pins.get(key, 0) + 1
                        return existing

                unpack_dir.parent.mkdir(parents=True, exist_ok=True)
                lock_path = unpack_dir.parent / f"{unpack_dir.name}.lock"
                sentinel = unpack_dir / _LAZY_LAYER_OK_SENTINEL
                with lock_path.open("a+") as lock_fh:
                    fcntl.flock(lock_fh.fileno(), fcntl.LOCK_EX)
                    try:
                        if not sentinel.is_file():
                            self._engine._require_scratch_headroom()
                            tmp_dir = Path(
                                tempfile.mkdtemp(prefix=f".{unpack_dir.name}.unpack-", dir=unpack_dir.parent)
                            )
                            try:
                                try:
                                    self._extract_archive_fn(lazy_spec.archive_path, tmp_dir)
                                except ValidationError as exc:
                                    raise ApiError(400, "invalid_layer_archive", str(exc)) from exc
                                except OSError as exc:
                                    if exc.errno == errno.ENOSPC:
                                        raise ApiError(
                                            507,
                                            "scratch_full",
                                            f"no space left on device while unpacking lazy layer {lazy_spec.name!r}: {exc}",
                                            retryable=True,
                                        ) from exc
                                    raise ApiError(
                                        500,
                                        "lazy_layer_unpack_failed",
                                        f"failed to unpack lazy layer {lazy_spec.name!r}: {exc}",
                                        retryable=True,
                                    ) from exc

                                entries = list(tmp_dir.iterdir())
                                if (
                                    not (tmp_dir / "lean-toolchain").is_file()
                                    and len(entries) == 1
                                    and entries[0].is_dir()
                                    and not entries[0].is_symlink()
                                ):
                                    extracted_root = entries[0]
                                else:
                                    extracted_root = tmp_dir
                                (extracted_root / _LAZY_LAYER_OK_SENTINEL).write_text("ok\n", encoding="utf-8")
                                if unpack_dir.exists():
                                    shutil.rmtree(unpack_dir)
                                extracted_root.rename(unpack_dir)
                            finally:
                                if tmp_dir.exists():
                                    shutil.rmtree(tmp_dir, ignore_errors=True)

                        if parent_shared_pkgs is not None:
                            (unpack_dir / ".lake").mkdir(exist_ok=True)
                            pkgs_link = unpack_dir / ".lake" / "packages"
                            if pkgs_link.is_symlink():
                                try:
                                    same_target = (
                                        pkgs_link.exists() and pkgs_link.resolve() == parent_shared_pkgs.resolve()
                                    )
                                except OSError:
                                    same_target = False
                                if not same_target:
                                    pkgs_link.unlink(missing_ok=True)
                                    os.symlink(parent_shared_pkgs, pkgs_link)
                            elif not pkgs_link.exists():
                                os.symlink(parent_shared_pkgs, pkgs_link)

                        if lazy_spec.layer_kind == "untrusted_derived":
                            materialized: LayerSpec = UntrustedDerivedLayer(
                                name=lazy_spec.name,
                                toolchain=lazy_spec.toolchain,
                                path=unpack_dir,
                                sha256=lazy_spec.sha256,
                                packages=lazy_spec.packages,
                                allow_metadata_overlay=True,
                                parent_layer=lazy_spec.parent_layer,
                                source_workspace=lazy_spec.source_workspace,
                                artifact_mode=lazy_spec.artifact_mode,
                            )
                        else:
                            materialized = TrustedBaseLayer(
                                name=lazy_spec.name,
                                toolchain=lazy_spec.toolchain,
                                path=unpack_dir,
                                sha256=lazy_spec.sha256,
                                packages=lazy_spec.packages,
                                allow_metadata_overlay=lazy_spec.allow_metadata_overlay,
                                lake_config_file=lazy_spec.lake_config_file,
                            )
                        with self._engine._guard:
                            self._layers[key] = materialized
                            self._lazy_last_used[key] = time.monotonic()
                            if pin:
                                self._lazy_pins[key] = self._lazy_pins.get(key, 0) + 1
                        did_materialize = True
                    finally:
                        fcntl.flock(lock_fh.fileno(), fcntl.LOCK_UN)

        if did_materialize:
            self._evict_lazy_layers_if_needed(exclude_key=key)
        return materialized

    @contextlib.contextmanager
    def pinned_layer(self, toolchain: str, base_layer: str) -> Any:
        key = (toolchain, base_layer)
        spec = self._materialize_lazy_layer(key, pin=True)
        is_lazy = key in self._lazy_layers
        try:
            yield spec
        finally:
            if is_lazy:
                with self._engine._guard:
                    cur = self._lazy_pins.get(key, 0)
                    if cur <= 1:
                        self._lazy_pins.pop(key, None)
                    else:
                        self._lazy_pins[key] = cur - 1

    def resolve_layer(self, toolchain: str, base_layer: str) -> LayerSpec:
        return self._materialize_lazy_layer((toolchain, base_layer), pin=False)

    def resolve_layer_by_name(self, base_layer: str, toolchain: str | None = None) -> LayerSpec:
        validate_identifier(base_layer, "base_layer")
        if toolchain is not None:
            return self.resolve_layer(toolchain, base_layer)
        with self._engine._guard:
            matched_keys = sorted(
                {
                    *(k for k in self._layers if k[1] == base_layer),
                    *(k for k in self._lazy_layers if k[1] == base_layer),
                }
            )
            avail, avail_names = self.layer_inventory_locked()
        if not matched_keys:
            raise ApiError(
                404,
                "unknown_layer",
                f"no registered layer named {base_layer!r}",
                details={"available_layers": avail_names, "available": avail},
            )
        if len(matched_keys) > 1:
            tcs = ", ".join(sorted(tc for tc, _ in matched_keys))
            raise ApiError(
                400,
                "ambiguous_layer",
                f"layer {base_layer!r} is registered for multiple toolchains ({tcs}); pass toolchain explicitly",
            )
        tc, name = matched_keys[0]
        return self.resolve_layer(tc, name)

    def ensure_shared_packages(self, layer: LayerSpec) -> Path | None:
        src_pkgs = layer.path / ".lake" / "packages"
        if not src_pkgs.is_dir():
            return None
        if src_pkgs.is_symlink():
            resolved = src_pkgs.resolve()
            if resolved.is_dir():
                return resolved
        key = (layer.toolchain, layer.name)
        with self._engine._guard:
            existing = self._shared_packages.get(key)
            if existing is not None and existing.is_dir():
                return existing
            lock = self._shared_packages_locks.setdefault(key, threading.Lock())
        with lock:
            with self._engine._guard:
                existing = self._shared_packages.get(key)
            if existing is not None and existing.is_dir():
                return existing
            target_parent = self._engine.work_root / "shared-packages" / f"{layer.name}-{layer.toolchain}"
            target_parent.mkdir(parents=True, exist_ok=True)
            target = target_parent / "packages"
            if target.is_dir() and not target.is_symlink():
                with self._engine._guard:
                    self._shared_packages[key] = target
                return target
            if target.exists() or target.is_symlink():
                if target.is_symlink() or target.is_file():
                    target.unlink(missing_ok=True)
                else:
                    shutil.rmtree(target, ignore_errors=True)
            stage = target_parent / f".packages-stage-{uuid.uuid4().hex[:8]}"
            try:
                copied_across_fs = populate_shared_packages_dir(src_pkgs, stage)
                refresh_packages_git_index(
                    stage,
                    detach_hardlinks=not copied_across_fs,
                    skip_if_trustctime_false=not copied_across_fs,
                )
                stage.rename(target)
            finally:
                if stage.exists():
                    shutil.rmtree(stage, ignore_errors=True)
            with self._engine._guard:
                self._shared_packages[key] = target
            return target

    def _validate_ensure_packages(self, packages: Sequence[Mapping[str, Any]]) -> list[dict[str, str]]:
        if not isinstance(packages, Sequence) or isinstance(packages, (str, bytes)):
            raise ApiError(400, "invalid_request", "packages must be a list of {name, url, rev} objects")
        allowed_hosts = {h.lower() for h in self._engine.config.allowed_upstream_hosts}
        cleaned: list[dict[str, str]] = []
        seen: set[str] = set()
        for entry in packages:
            if not isinstance(entry, Mapping):
                raise ApiError(400, "invalid_request", "each package entry must be a JSON object")
            raw_name = str(entry.get("name", "")).strip()
            raw_url = str(entry.get("url", "")).strip()
            raw_rev = str(entry.get("rev", "")).strip()
            try:
                validate_identifier(raw_name, "package.name")
            except ValidationError as exc:
                raise ApiError(400, "invalid_request", str(exc)) from exc
            if raw_name in seen:
                raise ApiError(400, "invalid_request", f"duplicate package name: {raw_name!r}")
            seen.add(raw_name)
            if not _GIT_REV_RE.fullmatch(raw_rev):
                raise ApiError(400, "invalid_request", f"invalid git rev for {raw_name!r}: {raw_rev!r}")
            parsed = urlparse(raw_url)
            host = (parsed.hostname or "").lower()
            if parsed.scheme != "https" or not host or host not in allowed_hosts:
                raise ApiError(
                    400,
                    "untrusted_upstream_url",
                    f"package {raw_name!r} URL {raw_url!r} must use https:// on allowlisted host {sorted(allowed_hosts)}",
                    details={"package": raw_name, "url": raw_url, "allowed_hosts": sorted(allowed_hosts)},
                )
            if any(ch in raw_url for ch in ('"', "'", "\n", "\r", "\x00", " ")):
                raise ApiError(400, "invalid_request", f"illegal character in package URL: {raw_url!r}")
            cleaned.append({"name": raw_name, "url": raw_url, "rev": raw_rev})
        return cleaned

    def _ensure_toolchain_loaded(self, toolchain: str) -> Path:
        with self._engine._guard:
            existing = self._toolchains.get(toolchain)
        if existing is not None and existing.is_dir():
            return existing
        packs_dir = self._engine.config.toolchain_packs_dir
        if packs_dir is None or not packs_dir.is_dir():
            raise ApiError(
                404,
                "toolchain_not_available",
                f"toolchain {toolchain!r} is not loaded and no toolchain_packs_dir is configured",
                details={"toolchain": toolchain},
            )
        archive = packs_dir / f"toolchain-{toolchain}.tar"
        if not archive.is_file():
            raise ApiError(
                404,
                "toolchain_not_available",
                f"toolchain pack {archive.name!r} not found in {packs_dir}; run pack-toolchain {toolchain}",
                details={"toolchain": toolchain, "expected_pack": str(archive)},
            )
        dst = self._engine.dynamic_toolchains_dir / toolchain
        if not dst.is_dir():
            stage = self._engine.dynamic_toolchains_dir / f".stage-{toolchain}-{uuid.uuid4().hex[:8]}"
            stage.mkdir(parents=True, exist_ok=True)
            try:
                try:
                    self._extract_archive_fn(archive, stage)
                except ValidationError as exc:
                    raise ApiError(400, "invalid_toolchain_pack", str(exc)) from exc
                if (stage / "bin" / "lean").is_file():
                    extracted_root = stage
                else:
                    subdirs = [p for p in stage.iterdir() if p.is_dir()]
                    if len(subdirs) == 1 and (subdirs[0] / "bin" / "lean").is_file():
                        extracted_root = subdirs[0]
                    else:
                        raise ApiError(500, "invalid_toolchain_pack", f"unpacked {archive.name} missing bin/lean")
                os.replace(extracted_root, dst) if extracted_root == stage else shutil.move(str(extracted_root), str(dst))
            finally:
                if stage.exists():
                    shutil.rmtree(stage, ignore_errors=True)
        return self.register_toolchain(toolchain, dst)

    def default_build_synthetic_env(
        self,
        env_dir: Path,
        toolchain: str,
        packages: Sequence[Mapping[str, str]],
        lean_home: Path,
        fetch_mathlib_cache: bool,
    ) -> None:
        (env_dir / "lean-toolchain").write_text(f"leanprover/lean4:{toolchain}\n", encoding="utf-8")
        toml_lines = ['name = "lk_env"', 'version = "0.1.0"', ""]
        for pkg in packages:
            toml_lines.extend(
                ["[[require]]", f'name = "{pkg["name"]}"', f'git = "{pkg["url"]}"', f'rev = "{pkg["rev"]}"', ""]
            )
        (env_dir / "lakefile.toml").write_text("\n".join(toml_lines), encoding="utf-8")

        log_path = env_dir / ".ensure.log"
        cpu_slice = self._engine.build_cpu_slices[0] if self._engine.build_cpu_slices else self._engine.lsp_cpu_slice
        # Lexical hygiene (Note [Lexical Layer Hygiene]): explicitly scrub any ambient
        # LAKE_CONFIG or LAKE_ARTIFACT_CACHE so unrelated layer configs never leak in.
        extra_env: dict[str, str] = {
            "LEAN_HOME": str(lean_home),
            "LEAN_NUM_THREADS": str(max(1, len(cpu_slice))),
            "MATHLIB_NO_CACHE_ON_UPDATE": "1",
            "TZ": "UTC",
        }
        unset_env = (
            "LAKE_CONFIG",
            "LAKE_ARTIFACT_CACHE",
            "APPTAINERENV_LAKE_CONFIG",
            "APPTAINERENV_LAKE_ARTIFACT_CACHE",
            "SINGULARITYENV_LAKE_CONFIG",
            "SINGULARITYENV_LAKE_ARTIFACT_CACHE",
        )

        def _run_trusted(argv: Sequence[str]) -> int:
            return self._run_trusted_fn(
                env_dir,
                log_path,
                argv,
                inbox=self._engine.config.inbox,
                timeout_s=self._engine.config.ensure_timeout_s,
                extra_env=extra_env,
                unset_env=unset_env,
                cpu_slice=cpu_slice,
            )

        rc = _run_trusted(["lake", "update"])
        if rc != 0:
            raise ApiError(
                502,
                "environment_ensure_failed",
                f"lake update failed while provisioning synthetic environment (exit {rc})",
                retryable=True,
                details={"exit_code": rc, "log_path": str(log_path)},
            )
        if fetch_mathlib_cache and any(p["name"] == "mathlib" for p in packages):
            rc_cache = _run_trusted(["lake", "exe", "mathlib/cache", "get"])
            if rc_cache != 0:
                raise ApiError(
                    502,
                    "environment_ensure_failed",
                    f"lake exe mathlib/cache get failed (exit {rc_cache})",
                    retryable=True,
                    details={"exit_code": rc_cache, "log_path": str(log_path)},
                )
        if (env_dir / ".lake" / "packages" / "proofwidgets").is_dir():
            with contextlib.suppress(subprocess.TimeoutExpired, OSError):
                rc_pw = _run_trusted(["lake", "--old", "build", "proofwidgets/widgetPackageLock"])
                if rc_pw != 0:
                    with log_path.open("a", encoding="utf-8") as lf:
                        lf.write(f"warning: proofwidgets/widgetPackageLock pre-close exited {rc_pw}\n")
        refresh_packages_git_index(env_dir / ".lake" / "packages")

    def ensure_environment(
        self,
        *,
        toolchain: str,
        packages: Sequence[Mapping[str, Any]],
        name: str | None = None,
        force: bool = False,
        fetch_mathlib_cache: bool = True,
    ) -> dict[str, Any]:
        """Ensure a dependency base layer exists for `(toolchain, packages)` with HPC headroom advisory."""
        self._engine._require_not_draining()
        self._engine._touch_activity()
        try:
            validate_version_tag(toolchain)
        except ValidationError as exc:
            raise ApiError(400, "invalid_request", str(exc)) from exc
        cleaned_pkgs = self._validate_ensure_packages(packages)
        req_pins = {p["name"]: p["rev"] for p in cleaned_pkgs}

        with self._engine._guard:
            existing_layers = list(self._layers.values())
        for layer in existing_layers:
            if layer.toolchain == toolchain and manifest_pins_are_subset(req_pins, layer.packages):
                return {"ok": True, "reused": True, "layer": layer.to_dict(), "elapsed_s": 0.0}

        cfg = self._engine.config
        health = self._engine.health()
        min_scratch = max(cfg.min_scratch_free_bytes, cfg.min_ensure_scratch_free_bytes)
        advisory_reasons: list[str] = []
        if min_scratch > 0 and health.scratch_free_bytes < min_scratch:
            advisory_reasons.append(
                f"scratch free {health.scratch_free_bytes / (1024**3):.1f} GiB < ensure floor {min_scratch / (1024**3):.1f} GiB"
            )
        if cfg.mem_gb is not None:
            mem_pct = (health.memory_used_bytes / (cfg.mem_gb * (1024**3))) * 100.0
            if mem_pct >= cfg.max_ensure_mem_pct:
                advisory_reasons.append(
                    f"node working-set memory {mem_pct:.1f}% >= ensure threshold {cfg.max_ensure_mem_pct}%"
                )
        if advisory_reasons and not force:
            raise ApiError(
                409,
                "capacity_advisory",
                "node headroom is tight for provisioning a new cold environment: " + "; ".join(advisory_reasons),
                retryable=False,
                details={
                    "reasons": advisory_reasons,
                    "scratch_free_bytes": health.scratch_free_bytes,
                    "memory_used_bytes": health.memory_used_bytes,
                    "mem_gb": cfg.mem_gb,
                    "active_workspaces": health.workspaces,
                    "warm_lsp_sessions": health.warm_lsp_sessions,
                    "busy_lsp_sessions": health.busy_lsp_sessions,
                    "active_builds": health.active_builds,
                    "registered_layers": len(existing_layers),
                    "options": [
                        "Run `lean-klone server advise` to inspect live Klone partitions before booting a second node.",
                        "Clean idle workspaces (`DELETE /v1/workspaces/<id>`) to reclaim RAM/scratch.",
                        "Retry with `force: true` to provision on this node anyway.",
                    ],
                },
            )

        self._engine._require_scratch_headroom()
        t0 = time.monotonic()
        with self._ensure_lock:
            with self._engine._guard:
                for layer in self._layers.values():
                    if layer.toolchain == toolchain and manifest_pins_are_subset(req_pins, layer.packages):
                        return {"ok": True, "reused": True, "layer": layer.to_dict(), "elapsed_s": 0.0}

            lean_home = self._ensure_toolchain_loaded(toolchain)
            pin_digest = hashlib.sha256(
                json.dumps(sorted(req_pins.items()), separators=(",", ":")).encode("utf-8")
            ).hexdigest()[:10]
            env_name = name.strip() if name else f"env-{toolchain}-{pin_digest}"
            try:
                validate_identifier(env_name, "name")
            except ValidationError as exc:
                raise ApiError(400, "invalid_request", str(exc)) from exc

            env_dir = self._engine.envs_dir / env_name
            if env_dir.exists():
                shutil.rmtree(env_dir)
            stage_dir = self._engine.envs_dir / f".stage-{env_name}-{uuid.uuid4().hex[:8]}"
            stage_dir.mkdir(parents=True, exist_ok=True)
            try:
                if self._env_builder is not None:
                    self._env_builder(stage_dir, toolchain, cleaned_pkgs, lean_home, fetch_mathlib_cache)
                else:
                    self._engine._default_build_synthetic_env(
                        stage_dir, toolchain, cleaned_pkgs, lean_home, fetch_mathlib_cache
                    )
                os.replace(stage_dir, env_dir)
            finally:
                if stage_dir.exists():
                    shutil.rmtree(stage_dir, ignore_errors=True)

            actual_pins = read_manifest_package_pins(env_dir) or req_pins
            spec = TrustedBaseLayer(
                name=env_name,
                toolchain=toolchain,
                path=env_dir,
                packages=actual_pins,
                allow_metadata_overlay=True,
                lake_config_file=None,
            )
            self.register_layer(spec)
            return {"ok": True, "reused": False, "layer": spec.to_dict(), "elapsed_s": round(time.monotonic() - t0, 3)}

    def promote_workspace_layer(
        self,
        workspace_id: str,
        *,
        name: str | None = None,
        busy_wait_s: float | None = None,
        export: bool = False,
    ) -> dict[str, Any]:
        """Promote a warm workspace's built `.lake/build` into a reusable read-only `UntrustedDerivedLayer`."""
        self._engine._require_not_draining()
        self._engine._require_scratch_headroom()
        self._engine._touch_activity()
        if export and self._engine.config.promoted_layers_export_dir is None:
            raise ApiError(
                400,
                "invalid_request",
                "cannot export promoted layer: no promoted_layers_export_dir is configured on this server",
            )
        rec = self._engine._require_workspace(workspace_id)
        eff_wait = self._engine.config.default_busy_wait_s if busy_wait_s is None else float(busy_wait_s)
        t0 = time.monotonic()

        with rec.fs_lock, self._engine._scheduler.acquire_non_build_access(workspace_id, wait_s=eff_wait):
            manifest_sha = rec.current_manifest_digest()
            layer_name = name.strip() if name else f"promoted-{workspace_id[:28]}-{manifest_sha[:8]}"
            try:
                validate_identifier(layer_name, "name")
            except ValidationError as exc:
                raise ApiError(400, "invalid_request", str(exc)) from exc

            trusted_parent = self._engine._materializer.resolve_trusted_layer(rec.layer)
            parent_key = (trusted_parent.toolchain, trusted_parent.name) if trusted_parent is not None else None
            shared_pkgs = self.ensure_shared_packages(rec.layer)

            dst = self._engine.promoted_layers_dir / layer_name
            stage = self._engine.promoted_layers_dir / f".stage-{layer_name}-{uuid.uuid4().hex[:8]}"
            stage.mkdir(parents=True, exist_ok=True)
            try:
                for entry in sorted(rec.path.iterdir()):
                    if entry.name in (".git", ".lake") or entry.is_symlink():
                        continue
                    target = stage / entry.name
                    if entry.is_dir():
                        copy_tree_skipping_symlinks(entry, target)
                    elif entry.is_file():
                        shutil.copy2(entry, target, follow_symlinks=False)
                dst_lake = stage / ".lake"
                dst_lake.mkdir(exist_ok=True)
                src_build = rec.path / ".lake" / "build"
                if src_build.is_dir() and not src_build.is_symlink():
                    copy_tree_skipping_symlinks(src_build, dst_lake / "build")
                if shared_pkgs is not None:
                    os.symlink(shared_pkgs, dst_lake / "packages")
                elif (rec.path / ".lake" / "packages").is_dir():
                    populate_shared_packages_dir(rec.path / ".lake" / "packages", dst_lake / "packages")

                if dst.exists():
                    shutil.rmtree(dst)
                os.replace(stage, dst)
            finally:
                if stage.exists():
                    shutil.rmtree(stage, ignore_errors=True)

            pins = read_manifest_package_pins(dst) or dict(rec.layer.packages)
            spec = UntrustedDerivedLayer(
                name=layer_name,
                toolchain=rec.layer.toolchain,
                path=dst,
                sha256=manifest_sha,
                packages=pins,
                allow_metadata_overlay=True,
                parent_layer=parent_key,
                source_workspace=workspace_id,
                artifact_mode=rec.layer.artifact_mode,
            )
            self.register_layer(spec)

        result: dict[str, Any] = {
            "ok": True,
            "layer": spec.to_dict(),
            "elapsed_s": round(time.monotonic() - t0, 3),
        }
        if export:
            result["export"] = self.export_promoted_layer(spec.name, toolchain=spec.toolchain)
        return result

    def export_promoted_layer(
        self,
        layer_name: str,
        *,
        toolchain: str | None = None,
        export_dir: Path | None = None,
    ) -> dict[str, Any]:
        """Export a promoted layer as a sanitized, relocatable `.tar` + `.tar.ok` receipt."""
        self._engine._require_not_draining()
        self._engine._touch_activity()
        target_dir = Path(export_dir) if export_dir is not None else self._engine.config.promoted_layers_export_dir
        if target_dir is None:
            raise ApiError(
                400,
                "invalid_request",
                "cannot export promoted layer: no export_dir provided and promoted_layers_export_dir is not configured",
            )
        layer = self.resolve_layer_by_name(layer_name, toolchain)
        if not isinstance(layer, UntrustedDerivedLayer):
            raise ApiError(
                400,
                "invalid_request",
                f"layer {layer_name!r} is not a promoted layer and cannot be exported via promoted-layer export",
            )
        self._engine._require_scratch_headroom()
        t0 = time.monotonic()

        rewrite_roots: list[Path] = [layer.path, self._engine.work_root]
        if layer.source_workspace:
            rewrite_roots.append(self._engine.workspaces_dir / layer.source_workspace)

        try:
            exported = export_promoted_layer_archive(
                layer.path,
                layer_name=layer.name,
                toolchain=layer.toolchain,
                export_dir=target_dir,
                parent_layer=layer.parent_layer,
                packages=layer.packages,
                artifact_mode=layer.artifact_mode,
                source_workspace=layer.source_workspace,
                rewrite_roots=rewrite_roots,
                stage_parent=self._engine.work_root,
            )
        except ValidationError as exc:
            raise ApiError(400, "invalid_request", str(exc)) from exc
        except OSError as exc:
            if exc.errno == errno.ENOSPC:
                raise ApiError(
                    507,
                    "scratch_full",
                    f"no space left on device while exporting promoted layer {layer.name!r}: {exc}",
                    retryable=True,
                ) from exc
            raise ApiError(
                500,
                "promoted_layer_export_failed",
                f"failed to export promoted layer {layer.name!r}: {exc}",
                retryable=True,
            ) from exc

        exported["layer"] = layer.name
        exported["toolchain"] = layer.toolchain
        exported["elapsed_s"] = round(time.monotonic() - t0, 3)
        return exported
