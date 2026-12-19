"""Multi-user, multi-project configuration model for UW Math AI Lab Klone workloads."""

from __future__ import annotations

import os
import re
import tomllib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Mapping

from .validation import (
    ValidationError,
    is_gpfs_path,
    validate_identifier,
    validate_positive_int,
    validate_slurm_time,
)

DEFAULT_ASSET_ROOT = "/gscratch/amath/${USER}/lean-klone"
DEFAULT_TRUSTED_BINDS = ("/mmfs1", "/gscratch", "/scr")

_SAFE_DIR_RE = re.compile(r"/[A-Za-z0-9_./+@-]+")
_TOP_LEVEL_KEYS = frozenset({"schema", "lab", "project", "scratch", "slurm"})
_LAB_KEYS = frozenset({"asset_root", "container_image", "elan_pack", "trusted_binds", "layer_dirs"})
_PROJECT_KEYS = frozenset({"name", "root", "repos_file"})
_SCRATCH_KEYS = frozenset({"node_root", "tmpdir", "scrubbed_root", "scrubbed_retention_days"})
_SLURM_KEYS = frozenset({"account", "partition", "ckpt_account", "ckpt_partition", "python", "log_dir", "profiles"})
_PROFILE_KEYS = frozenset({"cpus", "mem_gb", "time", "workers", "partition", "account", "requeue"})


def validate_asset_root(value: str) -> None:
    """Only allow absolute paths with supported substitutions in rendered shell jobs."""
    if not isinstance(value, str):
        raise ValidationError("asset_root must be a string")
    path = value.replace("${USER}", "user").replace("$USER", "user").replace("${HOME}", "/home/user")
    if not re.fullmatch(r"/[A-Za-z0-9_./+@ -]+", path) or ".." in Path(path).parts or not Path(path).name:
        raise ValidationError("asset_root must be an absolute directory without shell expressions or '..'")


def validate_layer_dir(value: Path | str, label: str = "lab.layer_dirs") -> Path:
    """Validate one layer search directory (absolute, no '..', no shell/whitespace/':' characters)."""
    text = str(value)
    if not _SAFE_DIR_RE.fullmatch(text) or ".." in Path(text).parts or not Path(text).name:
        raise ValidationError(
            f"{label} entries must be absolute directories using only [A-Za-z0-9_./+@-] (no '..'): {text!r}"
        )
    return Path(text)


def _check_table(raw: object, section: str, allowed_keys: frozenset[str]) -> Mapping[str, Any]:
    if raw is None:
        return {}
    if not isinstance(raw, Mapping):
        raise ValidationError(f"config section [{section}] must be a TOML table")
    unknown = sorted(set(raw.keys()) - allowed_keys)
    if unknown:
        raise ValidationError(
            f"unknown key(s) in [{section}]: {', '.join(unknown)} "
            f"(allowed: {', '.join(sorted(allowed_keys))})"
        )
    return raw


@dataclass(frozen=True)
class ResourceProfile:
    """Slurm compute resource profile grounded in empirical Klone sacct usage."""

    name: str
    cpus: int
    mem_gb: int
    time: str
    workers: int | None = None
    partition: str | None = None
    account: str | None = None
    requeue: bool = False

    def __post_init__(self) -> None:
        validate_identifier(self.name, "profile name")
        validate_positive_int(self.cpus, f"profile {self.name}.cpus")
        validate_positive_int(self.mem_gb, f"profile {self.name}.mem_gb")
        validate_slurm_time(self.time, f"profile {self.name}.time")
        if self.workers is not None:
            validate_positive_int(self.workers, f"profile {self.name}.workers")
        if not isinstance(self.requeue, bool):
            raise ValidationError(f"profile {self.name}.requeue must be a boolean")


def default_profiles() -> dict[str, ResourceProfile]:
    """Built-in profiles sized from measured Klone Lean workloads."""
    return {
        "toolchain": ResourceProfile("toolchain", cpus=2, mem_gb=8, time="01:00:00"),
        "pack": ResourceProfile("pack", cpus=16, mem_gb=64, time="06:00:00"),
        "small": ResourceProfile("small", cpus=8, mem_gb=64, time="04:00:00", workers=4),
        "medium": ResourceProfile("medium", cpus=8, mem_gb=192, time="12:00:00", workers=4),
        "mathlib": ResourceProfile("mathlib", cpus=16, mem_gb=320, time="24:00:00", workers=8),
    }


@dataclass(frozen=True)
class LabConfig:
    asset_root: Path
    container_image: Path
    elan_pack: Path
    trusted_binds: tuple[str, ...] = DEFAULT_TRUSTED_BINDS
    layer_dirs: tuple[Path, ...] = ()


@dataclass(frozen=True)
class ProjectConfig:
    name: str
    root: Path
    repos_file: Path | None = None


@dataclass(frozen=True)
class ScratchConfig:
    node_root: Path
    tmpdir: Path
    scrubbed_root: Path | None = None
    scrubbed_retention_days: int = 21


@dataclass(frozen=True)
class SlurmConfig:
    account: str = "amath"
    partition: str = "cpu-g2"
    ckpt_account: str = "ckpt-amath"
    ckpt_partition: str = "ckpt-all"
    python: str = "/usr/bin/python3.12"
    log_dir: Path | None = None
    profiles: dict[str, ResourceProfile] = field(default_factory=default_profiles)


@dataclass(frozen=True)
class KloneConfig:
    """Resolved runtime configuration for a Lean project on Klone."""

    lab: LabConfig
    project: ProjectConfig
    scratch: ScratchConfig
    slurm: SlurmConfig
    config_path: Path | None = None

    @property
    def toolchain_packs_dir(self) -> Path:
        return self.lab.asset_root / "packs" / "toolchains"

    @property
    def layer_search_dirs(self) -> tuple[Path, ...]:
        """Ordered directories searched for `<name>.tar` base layers / repo packs."""
        dirs: list[Path] = list(self.lab.layer_dirs)
        if self.scratch.scrubbed_root is not None:
            dirs.append(self.scratch.scrubbed_root / "packs" / "layers")
        dirs += [
            self.lab.asset_root / "packs" / "layers",
            self.lab.asset_root / "packs" / "repos",
            self.project.root / "packs" / "layers",
            self.project.root / "packs",
        ]
        seen: set[Path] = set()
        return tuple(d for d in dirs if not (d in seen or seen.add(d)))

    @property
    def layer_output_dir(self) -> Path:
        if self.lab.layer_dirs:
            return self.lab.layer_dirs[0]
        if self.scratch.scrubbed_root is not None:
            return self.scratch.scrubbed_root / "packs" / "layers"
        return self.project.root / "packs"

    @property
    def repo_packs_dir(self) -> Path:
        return self.lab.asset_root / "packs" / "repos"

    @property
    def log_dir(self) -> Path:
        return self.slurm.log_dir or (self.project.root / "logs")

    @property
    def repos_path(self) -> Path:
        return self.project.repos_file or (self.project.root / "repos.json")

    def profile(self, name: str) -> ResourceProfile:
        if name not in self.slurm.profiles:
            available = ", ".join(sorted(self.slurm.profiles))
            raise ValidationError(f"unknown Slurm profile {name!r} (available: {available})")
        return self.slurm.profiles[name]

    def to_dict(self) -> dict[str, Any]:
        return {
            "config_path": str(self.config_path) if self.config_path else None,
            "lab": {
                "asset_root": str(self.lab.asset_root),
                "container_image": str(self.lab.container_image),
                "elan_pack": str(self.lab.elan_pack),
                "trusted_binds": list(self.lab.trusted_binds),
                "layer_dirs": [str(d) for d in self.lab.layer_dirs],
                "layer_search_dirs": [str(d) for d in self.layer_search_dirs],
                "layer_output_dir": str(self.layer_output_dir),
            },
            "project": {
                "name": self.project.name,
                "root": str(self.project.root),
                "repos_file": str(self.repos_path),
            },
            "scratch": {
                "node_root": str(self.scratch.node_root),
                "tmpdir": str(self.scratch.tmpdir),
                "scrubbed_root": str(self.scratch.scrubbed_root) if self.scratch.scrubbed_root else None,
                "scrubbed_retention_days": self.scratch.scrubbed_retention_days,
            },
            "slurm": {
                "account": self.slurm.account,
                "partition": self.slurm.partition,
                "ckpt_account": self.slurm.ckpt_account,
                "ckpt_partition": self.slurm.ckpt_partition,
                "python": self.slurm.python,
                "log_dir": str(self.log_dir),
                "profiles": {
                    k: {
                        "cpus": v.cpus,
                        "mem_gb": v.mem_gb,
                        "time": v.time,
                        "workers": v.workers,
                        "partition": v.partition or self.slurm.partition,
                        "account": v.account or self.slurm.account,
                        "requeue": v.requeue,
                    }
                    for k, v in sorted(self.slurm.profiles.items())
                },
            },
        }


def _expand(value: str, env: Mapping[str, str]) -> str:
    user = env.get("USER", "unknown")
    home = env.get("HOME", "")
    out = (
        value.replace("${USER}", user)
        .replace("$USER", user)
        .replace("${HOME}", home)
        .replace("$HOME", home)
    )
    if home and (out == "~" or out.startswith("~/")):
        out = home + out[1:]
    return out


def _expand_path(value: str, env: Mapping[str, str], base_dir: Path | None = None) -> Path:
    p = Path(_expand(value, env))
    if not p.is_absolute() and base_dir is not None:
        return (base_dir / p).resolve()
    return p


def discover_config_path(start: Path | None = None, env: Mapping[str, str] | None = None) -> Path | None:
    """Find `lean-klone.toml` via `LEAN_KLONE_CONFIG` or walking up from `start`."""
    env_map = os.environ if env is None else env
    explicit = env_map.get("LEAN_KLONE_CONFIG")
    if explicit:
        return Path(_expand(explicit, env_map))
    cur = (start or Path.cwd()).resolve()
    for directory in (cur, *cur.parents):
        candidate = directory / "lean-klone.toml"
        if candidate.is_file():
            return candidate
    return None


def _parse_profiles(raw_profiles: object) -> dict[str, ResourceProfile]:
    if raw_profiles is None:
        return default_profiles()
    if not isinstance(raw_profiles, Mapping):
        raise ValidationError("slurm.profiles must be a TOML table")
    profiles = default_profiles()
    for name, raw_cfg in raw_profiles.items():
        cfg = _check_table(raw_cfg, f"slurm.profiles.{name}", _PROFILE_KEYS)
        base = profiles.get(name)
        cpus_val = cfg.get("cpus", base.cpus if base else 8)
        mem_val = cfg.get("mem_gb", base.mem_gb if base else 64)
        workers_val = cfg["workers"] if "workers" in cfg else (base.workers if base else None)
        requeue_val = cfg.get("requeue", base.requeue if base else False)
        if not isinstance(requeue_val, bool):
            raise ValidationError(f"slurm.profiles.{name}.requeue must be a boolean")
        profiles[name] = ResourceProfile(
            name=name,
            cpus=validate_positive_int(cpus_val, f"slurm.profiles.{name}.cpus"),
            mem_gb=validate_positive_int(mem_val, f"slurm.profiles.{name}.mem_gb"),
            time=str(cfg.get("time", base.time if base else "04:00:00")),
            workers=(
                validate_positive_int(workers_val, f"slurm.profiles.{name}.workers")
                if workers_val is not None
                else None
            ),
            partition=str(cfg["partition"]) if "partition" in cfg else (base.partition if base else None),
            account=str(cfg["account"]) if "account" in cfg else (base.account if base else None),
            requeue=requeue_val,
        )
    return profiles


def load_config(
    config_path: Path | str | None = None,
    *,
    env: Mapping[str, str] | None = None,
) -> KloneConfig:
    """Load `KloneConfig` from TOML (optional) + `LEAN_KLONE_*` env overrides + safe defaults."""
    env_map = os.environ if env is None else env
    user = env_map.get("USER", "unknown")

    if config_path is not None:
        resolved_path: Path | None = Path(config_path)
        if not resolved_path.is_file():
            raise FileNotFoundError(f"config file not found: {resolved_path}")
    else:
        resolved_path = discover_config_path(env=env_map)

    data: dict[str, Any] = {}
    base_dir: Path | None = None
    if resolved_path is not None:
        base_dir = resolved_path.resolve().parent
        with resolved_path.open("rb") as f:
            data = tomllib.load(f)
        unknown_top = sorted(set(data.keys()) - _TOP_LEVEL_KEYS)
        if unknown_top:
            raise ValidationError(
                f"unknown top-level key(s) in {resolved_path}: {', '.join(unknown_top)} "
                f"(allowed: {', '.join(sorted(_TOP_LEVEL_KEYS))})"
            )
        schema = data.get("schema", 1)
        if isinstance(schema, bool) or schema != 1:
            raise ValidationError(f"unsupported lean-klone.toml schema: {schema!r}")

    lab_raw = _check_table(data.get("lab"), "lab", _LAB_KEYS)
    proj_raw = _check_table(data.get("project"), "project", _PROJECT_KEYS)
    scr_raw = _check_table(data.get("scratch"), "scratch", _SCRATCH_KEYS)
    slurm_raw = _check_table(data.get("slurm"), "slurm", _SLURM_KEYS)

    asset_root_str = env_map.get("LEAN_KLONE_ASSET_ROOT", lab_raw.get("asset_root", DEFAULT_ASSET_ROOT))
    validate_asset_root(asset_root_str)
    if ("${USER}" in asset_root_str or "$USER" in asset_root_str) and not env_map.get("USER"):
        raise ValidationError("set USER or specify an explicit asset_root")
    if "${HOME}" in asset_root_str and not env_map.get("HOME"):
        raise ValidationError("asset_root references an unset HOME")
    asset_root = _expand_path(asset_root_str, env_map)
    validate_asset_root(str(asset_root))

    container_str = (
        env_map.get("LEAN_KLONE_CONTAINER")
        or lab_raw.get("container_image")
        or str(asset_root / "containers" / "noble-scm.sif")
    )
    elan_pack_str = (
        env_map.get("LEAN_KLONE_ELAN_PACK")
        or lab_raw.get("elan_pack")
        or str(asset_root / "packs" / "elan-minimal.tar")
    )
    trusted_binds_env = env_map.get("LEAN_KLONE_TRUSTED_BINDS")
    trusted_binds = (
        tuple(p.strip() for p in trusted_binds_env.split(",") if p.strip())
        if trusted_binds_env
        else tuple(lab_raw.get("trusted_binds", DEFAULT_TRUSTED_BINDS))
    )

    layer_dirs_env = env_map.get("LEAN_KLONE_LAYER_DIRS")
    raw_layer_dirs: object = [p for p in layer_dirs_env.split(":") if p] if layer_dirs_env is not None else lab_raw.get("layer_dirs", [])
    if not isinstance(raw_layer_dirs, list) or any(not isinstance(p, str) for p in raw_layer_dirs):
        raise ValidationError("lab.layer_dirs must be a list of absolute directory strings")
    layer_dirs = tuple(validate_layer_dir(_expand_path(p, env_map), "lab.layer_dirs") for p in raw_layer_dirs)

    project_name = validate_identifier(
        env_map.get("LEAN_KLONE_PROJECT_NAME") or proj_raw.get("name") or "lean-project",
        "project name",
    )
    project_root = _expand_path(
        env_map.get("LEAN_KLONE_PROJECT_ROOT") or proj_raw.get("root") or f"/gscratch/amath/{user}/{project_name}",
        env_map,
    )
    repos_file: Path | None = None
    if env_map.get("LEAN_KLONE_REPOS_FILE"):
        repos_file = _expand_path(env_map["LEAN_KLONE_REPOS_FILE"], env_map)
    elif proj_raw.get("repos_file"):
        repos_file = _expand_path(str(proj_raw["repos_file"]), env_map, base_dir=base_dir)

    node_root = _expand_path(
        env_map.get("LEAN_KLONE_SCRATCH_ROOT") or scr_raw.get("node_root") or f"/scr/{user}/lean-klone",
        env_map,
    )
    tmpdir = _expand_path(
        env_map.get("LEAN_KLONE_TMPDIR") or scr_raw.get("tmpdir") or f"/scr/{user}/tmp",
        env_map,
    )
    for label, p in (("scratch.node_root", node_root), ("scratch.tmpdir", tmpdir)):
        if is_gpfs_path(p):
            raise ValidationError(f"{label} must point to node-local scratch, not GPFS: {p}")

    scrubbed_root: Path | None = None
    if env_map.get("LEAN_KLONE_SCRUBBED_ROOT"):
        scrubbed_root = _expand_path(env_map["LEAN_KLONE_SCRUBBED_ROOT"], env_map)
    elif scr_raw.get("scrubbed_root"):
        scrubbed_root = _expand_path(str(scr_raw["scrubbed_root"]), env_map)

    retention_days = validate_positive_int(
        scr_raw.get("scrubbed_retention_days", 21),
        "scratch.scrubbed_retention_days",
    )

    log_dir: Path | None = None
    if env_map.get("LEAN_KLONE_LOG_DIR"):
        log_dir = _expand_path(env_map["LEAN_KLONE_LOG_DIR"], env_map)
    elif slurm_raw.get("log_dir"):
        log_dir = _expand_path(str(slurm_raw["log_dir"]), env_map)

    return KloneConfig(
        lab=LabConfig(
            asset_root=asset_root,
            container_image=_expand_path(container_str, env_map),
            elan_pack=_expand_path(elan_pack_str, env_map),
            trusted_binds=trusted_binds,
            layer_dirs=layer_dirs,
        ),
        project=ProjectConfig(name=project_name, root=project_root, repos_file=repos_file),
        scratch=ScratchConfig(
            node_root=node_root,
            tmpdir=tmpdir,
            scrubbed_root=scrubbed_root,
            scrubbed_retention_days=retention_days,
        ),
        slurm=SlurmConfig(
            account=env_map.get("LEAN_KLONE_ACCOUNT") or str(slurm_raw.get("account", "amath")),
            partition=env_map.get("LEAN_KLONE_PARTITION") or str(slurm_raw.get("partition", "cpu-g2")),
            ckpt_account=str(slurm_raw.get("ckpt_account", "ckpt-amath")),
            ckpt_partition=str(slurm_raw.get("ckpt_partition", "ckpt-all")),
            python=env_map.get("LEAN_KLONE_PYTHON") or str(slurm_raw.get("python", "/usr/bin/python3.12")),
            log_dir=log_dir,
            profiles=_parse_profiles(slurm_raw.get("profiles", {})),
        ),
        config_path=resolved_path,
    )
