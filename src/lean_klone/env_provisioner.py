"""Synthetic dependency-environment provisioning and dynamic toolchain loading.

Extracted from `layer_manager.py` to keep cold environment provisioning (`ensure_environment`,
toolchain pack unpacking, and package pin validation) cleanly separated from layer registry,
lazy mounting, promotion, and GC.
"""

from __future__ import annotations

import contextlib
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
from typing import Any, Mapping, Sequence
from urllib.parse import urlparse
import uuid

from .packs import manifest_pins_are_subset, read_manifest_package_pins
from .store import ApiError, TrustedBaseLayer, refresh_packages_git_index
from .validation import ValidationError, validate_identifier, validate_version_tag

_GIT_REV_RE = re.compile(r"^[0-9a-fA-F]{7,40}$")


class EnvironmentProvisioner:
    """Provisions synthetic dependency base layers and loads dynamic toolchain packs."""

    def __init__(self, layer_manager: Any) -> None:
        self._lm = layer_manager

    def validate_ensure_packages(self, packages: Sequence[Mapping[str, Any]]) -> list[dict[str, str]]:
        if not isinstance(packages, Sequence) or isinstance(packages, (str, bytes)):
            raise ApiError(400, "invalid_request", "packages must be a list of {name, url, rev} objects")
        allowed_hosts = {h.lower() for h in self._lm._engine.config.allowed_upstream_hosts}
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

    def ensure_toolchain_loaded(self, toolchain: str) -> Path:
        eng = self._lm._engine
        with eng._guard:
            existing = self._lm._toolchains.get(toolchain)
        if existing is not None and existing.is_dir():
            return existing
        packs_dir = eng.config.toolchain_packs_dir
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
        dst = eng.dynamic_toolchains_dir / toolchain
        if not dst.is_dir():
            stage = eng.dynamic_toolchains_dir / f".stage-{toolchain}-{uuid.uuid4().hex[:8]}"
            stage.mkdir(parents=True, exist_ok=True)
            try:
                try:
                    self._lm._extract_archive_fn(archive, stage)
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
        return self._lm.register_toolchain(toolchain, dst)

    def default_build_synthetic_env(
        self,
        env_dir: Path,
        toolchain: str,
        packages: Sequence[Mapping[str, str]],
        lean_home: Path,
        fetch_mathlib_cache: bool,
    ) -> None:
        eng = self._lm._engine
        (env_dir / "lean-toolchain").write_text(f"leanprover/lean4:{toolchain}\n", encoding="utf-8")
        toml_lines = ['name = "lk_env"', 'version = "0.1.0"', ""]
        for pkg in packages:
            toml_lines.extend(
                ["[[require]]", f'name = "{pkg["name"]}"', f'git = "{pkg["url"]}"', f'rev = "{pkg["rev"]}"', ""]
            )
        (env_dir / "lakefile.toml").write_text("\n".join(toml_lines), encoding="utf-8")

        log_path = env_dir / ".ensure.log"
        cpu_slice = eng.build_cpu_slices[0] if eng.build_cpu_slices else eng.lsp_cpu_slice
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
            return self._lm._run_trusted_fn(
                env_dir,
                log_path,
                argv,
                inbox=eng.config.inbox,
                timeout_s=eng.config.ensure_timeout_s,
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
        lm = self._lm
        eng = lm._engine
        eng._require_not_draining()
        eng._touch_activity()
        try:
            validate_version_tag(toolchain)
        except ValidationError as exc:
            raise ApiError(400, "invalid_request", str(exc)) from exc
        cleaned_pkgs = self.validate_ensure_packages(packages)
        req_pins = {p["name"]: p["rev"] for p in cleaned_pkgs}

        with eng._guard:
            existing_layers = list(lm._layers.values())
        for layer in existing_layers:
            if layer.toolchain == toolchain and manifest_pins_are_subset(req_pins, layer.packages):
                return {"ok": True, "reused": True, "layer": layer.to_dict(), "elapsed_s": 0.0}

        cfg = eng.config
        health = eng.health()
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

        eng._require_scratch_headroom()
        t0 = time.monotonic()
        with lm._ensure_lock:
            with eng._guard:
                for layer in lm._layers.values():
                    if layer.toolchain == toolchain and manifest_pins_are_subset(req_pins, layer.packages):
                        return {"ok": True, "reused": True, "layer": layer.to_dict(), "elapsed_s": 0.0}

            lean_home = self.ensure_toolchain_loaded(toolchain)
            pin_digest = hashlib.sha256(
                json.dumps(sorted(req_pins.items()), separators=(",", ":")).encode("utf-8")
            ).hexdigest()[:10]
            env_name = name.strip() if name else f"env-{toolchain}-{pin_digest}"
            try:
                validate_identifier(env_name, "name")
            except ValidationError as exc:
                raise ApiError(400, "invalid_request", str(exc)) from exc

            env_dir = eng.envs_dir / env_name
            if env_dir.exists():
                shutil.rmtree(env_dir)
            stage_dir = eng.envs_dir / f".stage-{env_name}-{uuid.uuid4().hex[:8]}"
            stage_dir.mkdir(parents=True, exist_ok=True)
            try:
                if lm._env_builder is not None:
                    lm._env_builder(stage_dir, toolchain, cleaned_pkgs, lean_home, fetch_mathlib_cache)
                else:
                    eng._default_build_synthetic_env(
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
            lm.register_layer(spec)
            return {"ok": True, "reused": False, "layer": spec.to_dict(), "elapsed_s": round(time.monotonic() - t0, 3)}
