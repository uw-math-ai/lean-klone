"""Immutable snapshot store, typed trust layers, lexical config hygiene, and content-addressed blobs.

See `ARCHITECTURE.md` §2, §3, and `Note [Typed Trust Boundary]`, `Note [Lexical Layer Hygiene]`,
`Note [Hermetic Closure & Metadata Overlay]`, and `Note [Bounded Streaming Sync & Compact Traces]`.
"""

from __future__ import annotations

import base64
import concurrent.futures
import contextlib
from dataclasses import dataclass, field
from datetime import datetime, timezone
import errno
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import stat
import subprocess
import threading
import time
import tomllib
from typing import Any, Callable, Iterable, Iterator, Literal, Mapping, Protocol, Sequence
import uuid

from .packs import (
    module_to_local_lean_path,
    project_source_roots,
    read_manifest_package_pins,
)
from .runtime import Runner
from .scratch import _reflink_copy
from .validation import ValidationError, validate_identifier, validate_version_tag

ArtifactMode = Literal["full", "public_only"]

PROTECTED_METADATA_FILES = frozenset(
    {
        "lean-toolchain",
        "lakefile.toml",
        "lakefile.lean",
        "lake-manifest.json",
    }
)
IMMUTABLE_METADATA_FILES = frozenset({"lean-toolchain"})
OVERLAY_ALLOWED_METADATA_FILES = frozenset({"lakefile.toml", "lakefile.lean", "lake-manifest.json"})

_LEAN_MODULE_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$")


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def classify_error_blame(status: int, code: str) -> str:
    """Assign Racket-style boundary blame for structured API errors."""
    if code == "capacity_advisory":
        return "capacity_advisory"
    if code in ("unknown_layer", "unknown_toolchain", "untrusted_layer_for_materialize", "non_hermetic_path_dependency"):
        return "layer_contract"
    if status in (400, 403, 409) and code not in ("workspace_busy",):
        return "client_contract"
    return "host_fault"


class ApiError(Exception):
    """Structured HTTP API error with explicit retryability and boundary blame."""

    def __init__(
        self,
        status: int,
        code: str,
        message: str,
        *,
        retryable: bool = False,
        details: Mapping[str, Any] | None = None,
        blame: str | None = None,
    ) -> None:
        super().__init__(message)
        self.status = status
        self.code = code
        self.message = message
        self.retryable = retryable
        self.details = dict(details or {})
        self.blame = blame or classify_error_blame(status, code)

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": False,
            "error": {
                "code": self.code,
                "blame": self.blame,
                "retryable": self.retryable,
                "message": self.message,
                "details": self.details,
            },
        }


def detect_layer_artifact_mode(layer_path: Path, *, max_sample: int = 200) -> ArtifactMode:
    """Detect whether any upstream package in `layer_path` ships public-only `.olean`s (lacking `.olean.private`).

    Bounded per-package scan (<20 ms even on 477k-job corpora): inspects up to `max_sample`
    `.olean` files (in deterministic sorted order) per package under `.lake/packages/*/.lake/build/lib/lean/`.
    If ANY sampled `.olean` lacks its matching `.olean.private` companion (whether across packages
    or within a mixed package), returns `"public_only"`.
    """
    pkgs_dir = layer_path / ".lake" / "packages"
    if not pkgs_dir.is_dir():
        return "full"
    for pkg in sorted(pkgs_dir.iterdir()):
        lib_dir = pkg / ".lake" / "build" / "lib" / "lean"
        if not lib_dir.is_dir():
            continue
        pkg_olean = 0
        for dirpath, dirnames, filenames in os.walk(lib_dir):
            dirnames.sort()
            cur = Path(dirpath)
            for fname in sorted(filenames):
                if fname.endswith(".olean"):
                    pkg_olean += 1
                    if not (cur / f"{fname}.private").is_file():
                        return "public_only"
                    if pkg_olean >= max_sample:
                        break
            if pkg_olean >= max_sample:
                break
    return "full"


def _is_escaping_relpath(raw: object) -> bool:
    if not isinstance(raw, str):
        return False
    cleaned = raw.strip().replace("\\", "/")
    if not cleaned:
        return False
    p = PurePosixPath(cleaned)
    return ".." in p.parts


def validate_hermetic_project_closure(
    project_dir: Path | str | None = None,
    *,
    toml_bytes: bytes | None = None,
    manifest_bytes: bytes | None = None,
) -> list[str]:
    """Return any parent-escaping relative path dependencies (`../...`) in lakefile.toml / lake-manifest.json.

    See `Note [Hermetic Closure & Metadata Overlay]`: relative path dependencies that escape
    the project root cannot be mounted hermetically inside `inbox --isolated`.
    """
    escapes: list[str] = []
    raw_toml = toml_bytes
    if raw_toml is None and project_dir is not None:
        tp = Path(project_dir) / "lakefile.toml"
        if tp.is_file():
            raw_toml = tp.read_bytes()
    if raw_toml is not None:
        try:
            data = tomllib.loads(raw_toml.decode("utf-8"))
        except Exception as exc:
            raise ApiError(
                400,
                "invalid_project_metadata",
                f"malformed lakefile.toml: {exc}",
                details={"file": "lakefile.toml"},
            ) from exc
        if not isinstance(data, Mapping):
            raise ApiError(
                400,
                "invalid_project_metadata",
                "lakefile.toml must decode to a TOML table",
                details={"file": "lakefile.toml"},
            )
        reqs = data.get("require")
        if reqs is not None and not isinstance(reqs, list):
            raise ApiError(
                400,
                "invalid_project_metadata",
                "lakefile.toml `require` must be a list of tables",
                details={"file": "lakefile.toml"},
            )
        if isinstance(reqs, list):
            for req in reqs:
                if isinstance(req, Mapping) and _is_escaping_relpath(req.get("path")):
                    name = str(req.get("name", "<unnamed>"))
                    escapes.append(f"lakefile.toml:{name}={req.get('path')}")

    raw_mf = manifest_bytes
    if raw_mf is None and project_dir is not None:
        mp = Path(project_dir) / "lake-manifest.json"
        if mp.is_file():
            raw_mf = mp.read_bytes()
    if raw_mf is not None:
        try:
            mdata = json.loads(raw_mf.decode("utf-8"))
        except Exception as exc:
            raise ApiError(
                400,
                "invalid_project_metadata",
                f"malformed lake-manifest.json: {exc}",
                details={"file": "lake-manifest.json"},
            ) from exc
        if not isinstance(mdata, Mapping):
            raise ApiError(
                400,
                "invalid_project_metadata",
                "lake-manifest.json must be a JSON object",
                details={"file": "lake-manifest.json"},
            )
        pkgs = mdata.get("packages")
        if pkgs is not None and not isinstance(pkgs, list):
            raise ApiError(
                400,
                "invalid_project_metadata",
                "lake-manifest.json `packages` must be a JSON array",
                details={"file": "lake-manifest.json"},
            )
        if isinstance(pkgs, list):
            for pkg in pkgs:
                if isinstance(pkg, Mapping) and _is_escaping_relpath(pkg.get("dir")):
                    name = str(pkg.get("name", "<unnamed>"))
                    escapes.append(f"lake-manifest.json:{name}={pkg.get('dir')}")
    return escapes


@dataclass(frozen=True)
class LayerSpec:
    """Abstract base for immutable snapshot layers (`TrustedBaseLayer` | `UntrustedDerivedLayer`).

    See `Note [Typed Trust Boundary]`: instantiate `TrustedBaseLayer` or `UntrustedDerivedLayer`
    directly so trust boundaries and lexical config fields are statically separated by type.
    """

    name: str
    toolchain: str
    path: Path
    sha256: str = ""
    packages: Mapping[str, str] = field(default_factory=dict)
    allow_metadata_overlay: bool = False
    artifact_mode: ArtifactMode | None = None

    def __new__(cls, *args: Any, **kwargs: Any) -> LayerSpec:
        if cls is LayerSpec:
            raise TypeError(
                "LayerSpec is abstract; instantiate TrustedBaseLayer or UntrustedDerivedLayer directly"
            )
        return object.__new__(cls)

    @property
    def trusted_for_materialize(self) -> bool:
        return isinstance(self, TrustedBaseLayer)

    def __post_init__(self) -> None:
        validate_identifier(self.name, "layer.name")
        validate_version_tag(self.toolchain)
        if not self.path.is_dir():
            raise ValidationError(f"layer directory does not exist: {self.path}")
        if not self.packages:
            object.__setattr__(self, "packages", read_manifest_package_pins(self.path))
        else:
            object.__setattr__(self, "packages", dict(self.packages))
        if self.artifact_mode is None:
            object.__setattr__(self, "artifact_mode", detect_layer_artifact_mode(self.path))

    def to_dict(self) -> dict[str, Any]:
        lake_cfg = self.lake_config_file if isinstance(self, TrustedBaseLayer) else None
        parent = self.parent_layer if isinstance(self, UntrustedDerivedLayer) else None
        source_ws = self.source_workspace if isinstance(self, UntrustedDerivedLayer) else None
        return {
            "name": self.name,
            "toolchain": self.toolchain,
            "path": str(self.path),
            "sha256": self.sha256,
            "packages": dict(self.packages),
            "allow_metadata_overlay": self.allow_metadata_overlay,
            "trusted_for_materialize": self.trusted_for_materialize,
            "layer_kind": "trusted_base" if isinstance(self, TrustedBaseLayer) else "untrusted_derived",
            "artifact_mode": self.artifact_mode or "full",
            "lake_config_file": str(lake_cfg) if lake_cfg is not None else None,
            "parent_layer": list(parent) if parent is not None else None,
            "source_workspace": source_ws,
        }


@dataclass(frozen=True)
class TrustedBaseLayer(LayerSpec):
    """A pre-verified or server-generated dependency layer eligible for trusted `inbox` materialization.

    Carries lexically scoped `lake_config_file` so cache service configs never leak across
    unrelated repositories (`Note [Lexical Layer Hygiene]`).
    """

    lake_config_file: Path | None = None


@dataclass(frozen=True)
class UntrustedDerivedLayer(LayerSpec):
    """A promoted or workspace-derived layer; statically ineligible for trusted `inbox` execution.

    Delegates privileged upstream materialization strictly to its `parent_layer` ancestor
    (if trusted), making `untrusted lakefile.lean -> promote -> materialize` unrepresentable
    (`Note [Typed Trust Boundary]`).
    """

    allow_metadata_overlay: bool = True
    parent_layer: tuple[str, str] | None = None
    source_workspace: str | None = None


@dataclass(frozen=True)
class LazyLayerSpec:
    """Registered lazy base layer backed by an archive that unpacks onto scratch on first demand."""

    name: str
    toolchain: str
    archive_path: Path
    unpack_dir: Path | None = None
    sha256: str = ""
    packages: Mapping[str, str] = field(default_factory=dict)
    allow_metadata_overlay: bool = False
    lake_config_file: Path | None = None

    def __post_init__(self) -> None:
        validate_identifier(self.name, "layer.name")
        validate_version_tag(self.toolchain)
        archive = Path(self.archive_path)
        if not archive.is_file():
            raise ValidationError(f"lazy layer archive does not exist: {archive}")
        object.__setattr__(self, "archive_path", archive)
        if self.unpack_dir is not None:
            object.__setattr__(self, "unpack_dir", Path(self.unpack_dir))
        object.__setattr__(self, "packages", dict(self.packages))

    def to_dict(
        self,
        *,
        mounted: bool = False,
        unpack_dir: Path | None = None,
        materialized: LayerSpec | None = None,
    ) -> dict[str, Any]:
        if materialized is not None:
            out = materialized.to_dict()
            out["mounted"] = True
            out["lazy"] = True
            out["archive_path"] = str(self.archive_path)
            return out
        eff_dir = unpack_dir if unpack_dir is not None else self.unpack_dir
        return {
            "name": self.name,
            "toolchain": self.toolchain,
            "path": str(eff_dir) if eff_dir is not None else None,
            "sha256": self.sha256,
            "packages": dict(self.packages),
            "allow_metadata_overlay": self.allow_metadata_overlay,
            "trusted_for_materialize": True,
            "layer_kind": "trusted_base",
            "artifact_mode": None,
            "lake_config_file": str(self.lake_config_file) if self.lake_config_file is not None else None,
            "parent_layer": None,
            "source_workspace": None,
            "mounted": mounted,
            "lazy": True,
            "archive_path": str(self.archive_path),
        }


class BlobStore:
    """Content-addressed on-disk blob store for bounded chunked syncs (`POST /v1/blobs`)."""

    def __init__(self, root_dir: Path) -> None:
        self.root_dir = root_dir
        self.root_dir.mkdir(parents=True, exist_ok=True)
        self._lock = threading.RLock()
        self._pinned: dict[str, int] = {}

    @staticmethod
    def _touch_path(path: Path) -> None:
        with contextlib.suppress(OSError):
            os.utime(path, None)

    @contextlib.contextmanager
    def pin_blobs(self, shas: Iterable[str]) -> Iterator[None]:
        """Pin blob digests against concurrent `prune()` deletion for the duration of an operation."""
        keys = sorted({str(s).lower() for s in shas if s})
        if not keys:
            yield
            return
        with self._lock:
            for key in keys:
                self._pinned[key] = self._pinned.get(key, 0) + 1
        try:
            yield
        finally:
            with self._lock:
                for key in keys:
                    cur = self._pinned.get(key, 0)
                    if cur <= 1:
                        self._pinned.pop(key, None)
                    else:
                        self._pinned[key] = cur - 1

    def path_for(self, sha256_hex: str) -> Path:
        return self.root_dir / sha256_hex[:2] / sha256_hex

    def has_blob(self, sha256_hex: str) -> bool:
        return self.path_for(sha256_hex).is_file()

    def touch_blob(self, sha256_hex: str) -> None:
        p = self.path_for(sha256_hex)
        with self._lock:
            if p.is_file():
                self._touch_path(p)

    def read_blob(self, sha256_hex: str) -> bytes | None:
        p = self.path_for(sha256_hex)
        if not p.is_file():
            return None
        try:
            data = p.read_bytes()
        except OSError:
            return None
        with self._lock:
            if p.is_file():
                self._touch_path(p)
        return data

    def store_base64_blobs(
        self,
        blobs: Mapping[str, str],
        *,
        on_blob: Callable[[str, bytes], None] | None = None,
    ) -> tuple[int, int]:
        """Validate digests and atomically stage base64 blobs; returns `(stored_count, total_bytes)`."""
        if not isinstance(blobs, Mapping):
            raise ApiError(400, "invalid_request", "blobs must be a JSON object mapping sha256 -> base64")
        stored = 0
        total_bytes = 0
        for sha, b64_payload in blobs.items():
            key = str(sha).lower()
            if len(key) != 64 or any(c not in "0123456789abcdef" for c in key):
                raise ApiError(400, "invalid_request", f"invalid blob sha256: {sha!r}")
            try:
                raw = base64.b64decode(str(b64_payload).encode("ascii"), validate=True)
            except Exception as exc:
                raise ApiError(400, "invalid_request", f"invalid base64 blob for {sha!r}") from exc
            if sha256_bytes(raw) != key:
                raise ApiError(400, "invalid_request", f"blob content digest mismatch for {sha!r}")
            dst = self.path_for(key)
            with self._lock:
                exists = dst.is_file()
                if exists:
                    self._touch_path(dst)
            if not exists:
                dst.parent.mkdir(parents=True, exist_ok=True)
                tmp = dst.parent / f".tmp-{uuid.uuid4().hex[:8]}"
                try:
                    tmp.write_bytes(raw)
                    with self._lock:
                        os.replace(tmp, dst)
                finally:
                    tmp.unlink(missing_ok=True)
            if on_blob is not None:
                on_blob(key, raw)
            stored += 1
            total_bytes += len(raw)
        return stored, total_bytes

    def prune(
        self,
        *,
        max_age_s: float | None = None,
        max_bytes: int | None = None,
        now: float | None = None,
    ) -> tuple[int, int]:
        """Prune blobs older than `max_age_s` and oldest-first above `max_bytes`.

        Returns `(removed_files, freed_bytes)`. Skips dot-prefixed temp files and
        any digest actively pinned via `pin_blobs(...)` so in-flight syncs/uploads
        are never raced by eviction.
        """
        if max_age_s is not None and max_age_s < 0:
            raise ValidationError("max_age_s must be non-negative")
        if max_bytes is not None and max_bytes < 0:
            raise ValidationError("max_bytes must be non-negative")
        if max_age_s is None and max_bytes is None:
            return 0, 0
        if not self.root_dir.is_dir():
            return 0, 0

        eff_now = time.time() if now is None else float(now)
        entries: list[tuple[float, int, str, Path]] = []
        for bucket in self.root_dir.iterdir():
            if not bucket.is_dir() or bucket.name.startswith("."):
                continue
            try:
                children = list(bucket.iterdir())
            except OSError:
                continue
            for entry in children:
                if entry.name.startswith("."):
                    continue
                try:
                    st = entry.stat()
                except OSError:
                    continue
                if not stat.S_ISREG(st.st_mode):
                    continue
                entries.append((st.st_mtime, st.st_size, entry.name.lower(), entry))

        removed_files = 0
        freed_bytes = 0
        survivors: list[tuple[float, int, str, Path]] = []

        if max_age_s is not None:
            for mtime, size, sha, path in entries:
                if (eff_now - mtime) >= max_age_s:
                    with self._lock:
                        if self._pinned.get(sha, 0) > 0:
                            survivors.append((mtime, size, sha, path))
                            continue
                        try:
                            cur_st = path.stat()
                        except FileNotFoundError:
                            continue
                        except OSError:
                            survivors.append((mtime, size, sha, path))
                            continue
                        if (eff_now - cur_st.st_mtime) < max_age_s:
                            survivors.append((cur_st.st_mtime, cur_st.st_size, sha, path))
                            continue
                        try:
                            path.unlink()
                            removed_files += 1
                            freed_bytes += cur_st.st_size
                        except FileNotFoundError:
                            pass
                        except OSError:
                            survivors.append((cur_st.st_mtime, cur_st.st_size, sha, path))
                else:
                    survivors.append((mtime, size, sha, path))
        else:
            survivors = entries

        if max_bytes is not None:
            total_bytes = sum(size for _, size, _, _ in survivors)
            if total_bytes > max_bytes:
                survivors.sort(key=lambda item: (item[0], str(item[3])))
                for _mtime, size, sha, path in survivors:
                    if total_bytes <= max_bytes:
                        break
                    with self._lock:
                        if self._pinned.get(sha, 0) > 0:
                            continue
                        try:
                            path.unlink()
                            removed_files += 1
                            freed_bytes += size
                            total_bytes -= size
                        except FileNotFoundError:
                            total_bytes -= size
                        except OSError:
                            continue

        return removed_files, freed_bytes


class TraceRecorder:
    """Thread-safe JSONL request/build trace and content-addressed blob recorder."""

    def __init__(self, trace_jsonl: Path | None, blob_dir: Path | None, started_mono: float) -> None:
        self._trace_path = trace_jsonl
        self._blob_dir = blob_dir
        self._started_mono = started_mono
        self._lock = threading.Lock()
        if self._trace_path is not None:
            self._trace_path.parent.mkdir(parents=True, exist_ok=True)
        if self._blob_dir is not None:
            self._blob_dir.mkdir(parents=True, exist_ok=True)

    @property
    def enabled(self) -> bool:
        return self._trace_path is not None

    def save_blob(self, sha256_hex: str, raw: bytes) -> None:
        if self._blob_dir is None:
            return
        bucket = self._blob_dir / sha256_hex[:2]
        dst = bucket / sha256_hex
        if dst.is_file():
            return
        bucket.mkdir(parents=True, exist_ok=True)
        tmp = bucket / f".tmp-{uuid.uuid4().hex[:8]}"
        try:
            tmp.write_bytes(raw)
            tmp.replace(dst)
        finally:
            tmp.unlink(missing_ok=True)

    def record(self, event: Mapping[str, Any]) -> None:
        if self._trace_path is None:
            return
        row = {
            "t_s": round(time.monotonic() - self._started_mono, 4),
            "ts_utc": utc_now(),
            **event,
        }
        line = json.dumps(row, ensure_ascii=False, separators=(",", ":")) + "\n"
        with self._lock:
            with self._trace_path.open("a", encoding="utf-8") as stream:
                stream.write(line)


def module_olean_relpath(module_name: str) -> Path:
    return Path(*module_name.split(".")).with_suffix(".olean")


def module_lean_relpath(module_name: str) -> Path:
    return Path(*module_name.split(".")).with_suffix(".lean")


def olean_exists_in_tree(project_dir: Path, lean_home: Path, module_name: str) -> bool:
    rel_olean = module_olean_relpath(module_name)
    if (lean_home / "lib" / "lean" / rel_olean).is_file():
        return True
    if (project_dir / ".lake" / "build" / "lib" / "lean" / rel_olean).is_file():
        return True
    pkgs_dir = project_dir / ".lake" / "packages"
    if pkgs_dir.is_dir():
        for pkg in pkgs_dir.iterdir():
            if (pkg / ".lake" / "build" / "lib" / "lean" / rel_olean).is_file():
                return True
    return False


def upstream_package_has_source(project_dir: Path, module_name: str) -> bool:
    """Return True iff `module_name`'s `.lean` source exists inside an installed `.lake/packages/*` package."""
    pkgs_dir = project_dir / ".lake" / "packages"
    if not pkgs_dir.is_dir():
        return False
    for pkg in pkgs_dir.iterdir():
        if not pkg.is_dir():
            continue
        if module_to_local_lean_path(pkg, module_name) is not None:
            return True
        if (pkg / "src" / module_lean_relpath(module_name)).is_file():
            return True
    return False


def find_missing_upstream_imports(
    workspace_dir: Path,
    lean_home: Path,
    modules: Sequence[str],
) -> list[str]:
    """Return upstream package modules whose `.olean` is missing in `workspace_dir`."""
    missing: list[str] = []
    seen: set[str] = set()
    ws_roots = project_source_roots(workspace_dir)
    for mod in modules:
        if mod in seen or not _LEAN_MODULE_RE.fullmatch(mod):
            continue
        seen.add(mod)
        if module_to_local_lean_path(workspace_dir, mod, source_roots=ws_roots) is not None:
            continue
        if olean_exists_in_tree(workspace_dir, lean_home, mod):
            continue
        if upstream_package_has_source(workspace_dir, mod):
            missing.append(mod)
    return missing


def _detach_hardlinked_file(path: Path) -> None:
    """Break a hardlink on `path` (if `st_nlink > 1`) via temp copy + `os.replace` so base layers stay immutable."""
    try:
        st = path.stat()
    except OSError:
        return
    if st.st_nlink <= 1 or not path.is_file():
        return
    tmp = path.parent / f".detach-{uuid.uuid4().hex[:8]}.tmp"
    try:
        shutil.copy2(path, tmp)
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)


def _git_has_trustctime_false(pkg: Path) -> bool:
    cfg = pkg / ".git" / "config"
    try:
        text = cfg.read_text(encoding="utf-8", errors="replace").lower()
    except OSError:
        return False
    return "trustctime = false" in text or "trustctime=false" in text


def refresh_packages_git_index(
    pkgs_dir: Path,
    *,
    max_workers: int = 8,
    detach_hardlinks: bool = False,
    skip_if_trustctime_false: bool = False,
) -> None:
    """Refresh `.git/index` stat caches in parallel for git repos under `pkgs_dir`."""
    git_bin = shutil.which("git")
    if not git_bin or not pkgs_dir.is_dir():
        return
    git_pkgs = [p for p in sorted(pkgs_dir.iterdir()) if p.is_dir() and (p / ".git").is_dir()]
    if not git_pkgs:
        return

    def _refresh_one(pkg: Path) -> None:
        if skip_if_trustctime_false and _git_has_trustctime_false(pkg):
            return
        if detach_hardlinks:
            _detach_hardlinked_file(pkg / ".git" / "config")
            _detach_hardlinked_file(pkg / ".git" / "index")
        subprocess.run(
            [git_bin, "-C", str(pkg), "config", "core.trustctime", "false"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )
        subprocess.run(
            [git_bin, "-C", str(pkg), "update-index", "--refresh", "-q"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )

    workers = min(max_workers, len(git_pkgs))
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(_refresh_one, git_pkgs))


def populate_shared_packages_dir(src_pkgs: Path, dst_pkgs: Path) -> bool:
    """Populate `dst_pkgs` from `src_pkgs` via hardlinks when on the same FS; returns True if copied across FS."""
    same_fs = False
    try:
        same_fs = os.stat(src_pkgs).st_dev == os.stat(dst_pkgs.parent).st_dev
    except OSError:
        same_fs = False

    if same_fs:
        if shutil.which("cp"):
            res = subprocess.run(["cp", "-al", str(src_pkgs), str(dst_pkgs)], capture_output=True)
            if res.returncode == 0:
                return False
            if dst_pkgs.exists() or dst_pkgs.is_symlink():
                if dst_pkgs.is_symlink() or dst_pkgs.is_file():
                    dst_pkgs.unlink(missing_ok=True)
                else:
                    shutil.rmtree(dst_pkgs, ignore_errors=True)
            stderr = res.stderr.decode("utf-8", errors="replace").lower()
            if "no space left on device" in stderr:
                raise OSError(errno.ENOSPC, f"no space left on device while hardlinking {dst_pkgs}: {stderr.strip()}")
        else:
            try:
                shutil.copytree(src_pkgs, dst_pkgs, copy_function=os.link, symlinks=True)
                return False
            except OSError as exc:
                if dst_pkgs.exists():
                    shutil.rmtree(dst_pkgs, ignore_errors=True)
                if exc.errno not in (errno.EXDEV, errno.EPERM, errno.EOPNOTSUPP):
                    raise

    _reflink_copy(src_pkgs, dst_pkgs)
    return True


def populate_stage_packages_dir(src_pkgs: Path, dst_pkgs: Path) -> bool:
    """Stage `.lake/packages` for trusted materialization without deep-copying package trees."""
    dst_pkgs.mkdir(parents=True, exist_ok=True)
    copied_across_fs = False
    for pkg in sorted(src_pkgs.iterdir()):
        dst_pkg = dst_pkgs / pkg.name
        if not pkg.is_dir():
            if pkg.is_file():
                shutil.copy2(pkg, dst_pkg)
            continue
        dst_pkg.mkdir(parents=True, exist_ok=True)
        for entry in sorted(pkg.iterdir()):
            if entry.name == ".lake":
                dst_lake = dst_pkg / ".lake"
                dst_lake.mkdir(exist_ok=True)
                for sub in sorted(entry.iterdir()):
                    if sub.name == "build":
                        _reflink_copy(sub, dst_lake / sub.name)
                    else:
                        if populate_shared_packages_dir(sub, dst_lake / sub.name):
                            copied_across_fs = True
            else:
                if entry.is_dir():
                    if populate_shared_packages_dir(entry, dst_pkg / entry.name):
                        copied_across_fs = True
                elif entry.is_symlink():
                    os.symlink(os.readlink(entry), dst_pkg / entry.name)
                else:
                    try:
                        os.link(entry, dst_pkg / entry.name)
                    except OSError:
                        shutil.copy2(entry, dst_pkg / entry.name)
                        copied_across_fs = True
    return copied_across_fs


def publish_package_build_artifacts(stage_dir: Path, dst_pkgs: Path) -> int:
    """Atomically publish newly materialized `.lake/packages/*/.lake/build` files into `dst_pkgs` (add-only)."""
    src_pkgs = stage_dir / ".lake" / "packages"
    if not src_pkgs.is_dir() or not dst_pkgs.is_dir():
        return 0
    published = 0
    for pkg in sorted(src_pkgs.iterdir()):
        src_build = pkg / ".lake" / "build"
        dst_pkg = dst_pkgs / pkg.name
        if not src_build.is_dir() or not dst_pkg.is_dir():
            continue
        dst_build = dst_pkg / ".lake" / "build"
        for dirpath, _, filenames in os.walk(src_build):
            cur = Path(dirpath)
            rel_dir = cur.relative_to(src_build)
            target_dir = dst_build / rel_dir
            for fname in filenames:
                src_file = cur / fname
                if not src_file.is_file() or src_file.is_symlink():
                    continue
                dst_file = target_dir / fname
                if dst_file.exists() or dst_file.is_symlink():
                    continue
                target_dir.mkdir(parents=True, exist_ok=True)
                tmp_path = target_dir / f".pub-{uuid.uuid4().hex[:8]}.tmp"
                try:
                    shutil.copy2(src_file, tmp_path)
                    os.replace(tmp_path, dst_file)
                    published += 1
                finally:
                    tmp_path.unlink(missing_ok=True)
    return published


def run_trusted_command(
    cwd: Path,
    log_path: Path,
    argv: Sequence[str],
    *,
    inbox: Path | None,
    timeout_s: float,
    extra_env: Mapping[str, str],
    unset_env: Sequence[str] = (),
    cpu_slice: tuple[int, ...] = (),
) -> int:
    """Run a trusted command via `inbox` (or direct `Popen` in tests) with lexical env scrubbing and `killpg` cleanup."""
    if inbox is not None:
        return Runner(inbox, default_timeout=int(timeout_s)).run(
            cwd,
            log_path,
            *argv,
            timeout=timeout_s,
            isolated=False,
            extra_env=extra_env,
            unset_env=unset_env,
            cpus=cpu_slice,
        )
    env = os.environ.copy()
    for key in unset_env:
        env.pop(key, None)
    env.update(extra_env)
    with log_path.open("ab") as stream:
        proc = subprocess.Popen(
            list(argv),
            cwd=str(cwd),
            stdout=stream,
            stderr=subprocess.STDOUT,
            start_new_session=True,
            env=env,
        )
        try:
            return proc.wait(timeout=timeout_s)
        except BaseException:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            raise


class _WorkspaceLike(Protocol):
    """Minimal structural protocol so `store.py` stays decoupled from `custodian.py`."""

    @property
    def path(self) -> Path: ...

    @property
    def layer(self) -> LayerSpec: ...


class UpstreamMaterializer:
    """Trusted on-demand upstream `.olean` materializer accepting ONLY `TrustedBaseLayer`.

    See `Note [Typed Trust Boundary]` and `Note [Lexical Layer Hygiene]`:
    - Only `TrustedBaseLayer` instances can be staged for privileged `inbox` runs.
    - `UntrustedDerivedLayer` delegates strictly to its trusted ancestor (`parent_layer`).
    - Cache configs (`lake_config_file`) are resolved lexically from the `TrustedBaseLayer`.
    """

    def __init__(
        self,
        work_root: Path,
        *,
        inbox: Path | None,
        default_lake_config_file: Path | None,
        toolchain_resolver: Callable[[str], Path],
        layer_resolver: Callable[[tuple[str, str]], LayerSpec | None],
    ) -> None:
        self._stage_root = work_root / "upstream-stage"
        self._stage_root.mkdir(parents=True, exist_ok=True)
        self._inbox = inbox
        self._default_lake_config_file = default_lake_config_file
        self._toolchain_resolver = toolchain_resolver
        self._layer_resolver = layer_resolver
        self._guard = threading.Lock()
        self._layer_locks: dict[tuple[str, str], threading.Lock] = {}
        self._stage_dirs: dict[tuple[str, str], Path] = {}

    def resolve_trusted_layer(self, layer: LayerSpec) -> TrustedBaseLayer | None:
        """Follow `parent_layer` pointers to the nearest `TrustedBaseLayer`."""
        cur: LayerSpec | None = layer
        visited: set[tuple[str, str]] = set()
        while cur is not None:
            key = (cur.toolchain, cur.name)
            if key in visited:
                return None
            visited.add(key)
            if isinstance(cur, TrustedBaseLayer):
                return cur
            if not isinstance(cur, UntrustedDerivedLayer) or cur.parent_layer is None:
                return None
            cur = self._layer_resolver(cur.parent_layer)
        return None

    def _get_lock_and_stage(self, layer: TrustedBaseLayer) -> tuple[threading.Lock, Path]:
        if not isinstance(layer, TrustedBaseLayer):
            raise ApiError(
                403,
                "untrusted_layer_for_materialize",
                f"layer {layer.name!r} is not a TrustedBaseLayer and cannot enter privileged materialization",
            )
        key = (layer.toolchain, layer.name)
        with self._guard:
            lock = self._layer_locks.setdefault(key, threading.Lock())
            stage_dir = self._stage_dirs.get(key)
        if stage_dir is not None and stage_dir.is_dir():
            return lock, stage_dir
        with lock:
            with self._guard:
                stage_dir = self._stage_dirs.get(key)
            if stage_dir is not None and stage_dir.is_dir():
                return lock, stage_dir
            dst = self._stage_root / f"{layer.name}-{layer.toolchain}"
            if dst.exists():
                shutil.rmtree(dst)
            dst.mkdir(parents=True, exist_ok=True)
            allowed_meta = (
                ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
                if layer.allow_metadata_overlay
                else tuple(sorted(PROTECTED_METADATA_FILES))
            )
            for meta_name in allowed_meta:
                src_meta = layer.path / meta_name
                if src_meta.is_file():
                    shutil.copy2(src_meta, dst / meta_name)
            src_pkgs = layer.path / ".lake" / "packages"
            dst_lake = dst / ".lake"
            dst_lake.mkdir(exist_ok=True)
            if src_pkgs.is_dir():
                copied_across_fs = populate_stage_packages_dir(src_pkgs, dst_lake / "packages")
                refresh_packages_git_index(
                    dst_lake / "packages",
                    detach_hardlinks=not copied_across_fs,
                    skip_if_trustctime_false=not copied_across_fs,
                )
            with self._guard:
                self._stage_dirs[key] = dst
            return lock, dst

    def ensure_modules(
        self,
        rec: _WorkspaceLike,
        modules: Sequence[str],
        *,
        cpu_slice: tuple[int, ...],
        timeout_s: float,
        shared_packages_dir: Path | None = None,
        allow_untrusted_skip: bool = False,
    ) -> list[str]:
        workspace_path = rec.path
        layer = rec.layer
        lean_home = self._toolchain_resolver(layer.toolchain)
        missing_in_ws = find_missing_upstream_imports(workspace_path, lean_home, modules)
        if not missing_in_ws:
            return []

        trusted_layer = self.resolve_trusted_layer(layer)
        if trusted_layer is None:
            if allow_untrusted_skip:
                return []
            raise ApiError(
                403,
                "untrusted_layer_for_materialize",
                f"layer {layer.name!r} has no TrustedBaseLayer ancestor for upstream materialization",
            )

        lock, stage_dir = self._get_lock_and_stage(trusted_layer)
        target_pkgs = shared_packages_dir if shared_packages_dir is not None else (workspace_path / ".lake" / "packages")
        # Lexical lake_config resolution: layer-local first, then default ONLY for non-overlay pre-registered layers.
        lexical_lake_cfg = trusted_layer.lake_config_file
        if lexical_lake_cfg is None and not trusted_layer.allow_metadata_overlay:
            lexical_lake_cfg = self._default_lake_config_file

        with lock:
            still_missing_ws = find_missing_upstream_imports(workspace_path, lean_home, missing_in_ws)
            if still_missing_ws:
                missing_in_stage = [m for m in still_missing_ws if not olean_exists_in_tree(stage_dir, lean_home, m)]
                if missing_in_stage:
                    self._materialize_in_stage(
                        stage_dir,
                        lean_home,
                        missing_in_stage,
                        cpu_slice=cpu_slice,
                        timeout_s=timeout_s,
                        lake_config_file=lexical_lake_cfg,
                    )
                publish_package_build_artifacts(stage_dir, target_pkgs)

        return [m for m in missing_in_ws if olean_exists_in_tree(workspace_path, lean_home, m)]

    def _materialize_in_stage(
        self,
        stage_dir: Path,
        lean_home: Path,
        modules: Sequence[str],
        *,
        cpu_slice: tuple[int, ...],
        timeout_s: float,
        lake_config_file: Path | None,
    ) -> None:
        log_path = self._stage_root / "materialize.log"
        extra_env: dict[str, str] = {
            "LEAN_HOME": str(lean_home),
            "LEAN_NUM_THREADS": str(max(1, len(cpu_slice))),
            "LAKE_ARTIFACT_CACHE": "true",
            "LAKE_RESTORE_ARTIFACTS": "true",
            "MATHLIB_NO_CACHE_ON_UPDATE": "1",
            "TZ": "UTC",
        }
        unset_env: tuple[str, ...] = ()
        if lake_config_file is not None:
            extra_env["LAKE_CONFIG"] = str(lake_config_file)
        else:
            unset_env = (
                "LAKE_CONFIG",
                "APPTAINERENV_LAKE_CONFIG",
                "SINGULARITYENV_LAKE_CONFIG",
            )

        def _run_trusted(argv: Sequence[str]) -> int:
            return run_trusted_command(
                stage_dir,
                log_path,
                argv,
                inbox=self._inbox,
                timeout_s=timeout_s,
                extra_env=extra_env,
                unset_env=unset_env,
                cpu_slice=cpu_slice,
            )

        mathlib_mods = [
            m
            for m in modules
            if m.startswith("Mathlib.") and (stage_dir / ".lake" / "packages" / "mathlib").is_dir()
        ]
        if mathlib_mods:
            with contextlib.suppress(subprocess.TimeoutExpired, OSError):
                _run_trusted(["lake", "exe", "mathlib/cache", "get", *mathlib_mods])

        if extra_env.get("LAKE_CONFIG"):
            if any(m.startswith("TauCeti.") for m in modules) and (stage_dir / ".lake" / "packages" / "TauCeti").is_dir():
                with contextlib.suppress(subprocess.TimeoutExpired, OSError):
                    _run_trusted(
                        [
                            "lake",
                            "cache",
                            "get",
                            "--mappings-only",
                            "--max-revs=1",
                            "--package=TauCeti",
                            "--service=tauceti",
                            "--repo=TauCetiProject/TauCeti",
                        ]
                    )
            if any(m.startswith("PaperLib.") for m in modules) and (stage_dir / ".lake" / "packages" / "FormalPapers").is_dir():
                with contextlib.suppress(subprocess.TimeoutExpired, OSError):
                    _run_trusted(
                        [
                            "lake",
                            "cache",
                            "get",
                            "--mappings-only",
                            "--max-revs=1",
                            "--package=FormalPapers",
                            "--service=paperlib",
                            "--repo=google-deepmind/formal-papers",
                        ]
                    )

        still_missing = [m for m in modules if not olean_exists_in_tree(stage_dir, lean_home, m)]
        if still_missing:
            rc = _run_trusted(["lake", "--old", "build", "--no-ansi", *still_missing])
            if rc != 0:
                raise ApiError(
                    502,
                    "upstream_materialize_failed",
                    f"failed to materialize upstream module(s) {', '.join(still_missing)} (exit {rc})",
                    retryable=True,
                    details={"modules": list(still_missing), "exit_code": rc},
                )
