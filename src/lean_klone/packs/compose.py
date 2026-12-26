"""Node-local staging trees, thin workspace composition, source-root resolution, and portable archive extraction."""

from __future__ import annotations

from abc import ABC, abstractmethod
import fcntl
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib
from typing import Any, Literal, Mapping, Sequence

from ..hashing import content_sha
from ..scratch import _hardlink_copy, _reflink_copy
from ..validation import (
    ValidationError,
    validate_identifier,
    validate_non_negative_int,
)
from .models import (
    LayerCompatibilityReport,
    LayeredWorkspace,
    _ok_path,
    _read_toolchain,
    _strip_archive_suffix,
    parse_lake_manifest,
)
from .verify import _open_zstd_tar_read

_LAKEFILE_LEAN_SRCDIR_RE = re.compile(r'\bsrcDir\s*:=\s*(?:(?:System\.FilePath\.mk\s+|⟨\s*))?"([^"]+)"')
_STAGE_OK_SENTINEL = ".lk-tree.ok"
MaterializeMode = Literal["copy", "hardlink", "reflink"]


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


_COPY_THIN_PROJECT_IMPL = _copy_thin_project


def _resolve_copy_thin_project() -> Any:
    """Resolve `_copy_thin_project`, honoring patches on either `lean_klone.packs` or this submodule."""
    pkg = sys.modules.get(__package__ or "")
    pkg_fn = getattr(pkg, "_copy_thin_project", None)
    if pkg_fn is not None and pkg_fn is not _COPY_THIN_PROJECT_IMPL:
        return pkg_fn
    return _copy_thin_project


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
            _resolve_copy_thin_project()(source_dir, destination, exclude)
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
        _resolve_copy_thin_project()(self.source_dir, stage_tmp, exclude=self.exclude)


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
