"""Self-contained Linux process/cgroup probes, Apptainer env scrubbing, and Lake source roots."""

from __future__ import annotations

from collections import defaultdict, deque
import os
from pathlib import Path, PurePosixPath
import re
import tomllib
from typing import Mapping, Sequence

SCRUBBED_ENV_PREFIXES = ("APPTAINER_", "APPTAINERENV_", "SINGULARITY_", "SINGULARITYENV_")
_LAKEFILE_LEAN_SRCDIR_RE = re.compile(r'\bsrcDir\s*:=\s*"([^"]+)"')


def scrub_container_env(env: Mapping[str, str]) -> dict[str, str]:
    """Return a copy of `env` with all Apptainer/Singularity pass-through variables removed."""
    return {
        k: v
        for k, v in env.items()
        if not any(k.startswith(prefix) for prefix in SCRUBBED_ENV_PREFIXES)
    }


def _descendant_pids(root_pid: int, *, proc_root: Path = Path("/proc")) -> list[int]:
    if root_pid <= 0 or not (proc_root / str(root_pid)).exists():
        return []
    children: dict[int, list[int]] = defaultdict(list)
    try:
        entries = os.listdir(proc_root)
    except OSError:
        return [root_pid]
    for entry in entries:
        if not entry.isdigit():
            continue
        pid = int(entry)
        try:
            raw = (proc_root / entry / "stat").read_bytes()
        except OSError:
            continue
        rparen = raw.rfind(b")")
        if rparen < 0:
            continue
        fields = raw[rparen + 2 :].split()
        if len(fields) >= 2 and fields[1].isdigit():
            children[int(fields[1])].append(pid)

    result: list[int] = []
    seen: set[int] = set()
    queue: deque[int] = deque([root_pid])
    while queue:
        cur = queue.popleft()
        if cur in seen:
            continue
        seen.add(cur)
        result.append(cur)
        for child in children.get(cur, ()):
            if child not in seen:
                queue.append(child)
    return result


def _read_pid_pss_bytes(pid: int, *, proc_root: Path = Path("/proc")) -> int:
    for name, first_only in (("smaps_rollup", True), ("smaps", False)):
        total_kb = 0
        try:
            with (proc_root / str(pid) / name).open("r", encoding="ascii", errors="replace") as fh:
                for line in fh:
                    if line.startswith("Pss:"):
                        parts = line.split()
                        if len(parts) >= 2 and parts[1].isdigit():
                            val = int(parts[1])
                            if first_only:
                                return val * 1024
                            total_kb += val
            return total_kb * 1024
        except OSError:
            continue
    return 0


def read_process_tree_pss_bytes(root_pid: int) -> int:
    """Sum `Pss` across `root_pid` and its descendants (avoids double-counting shared `.olean` mmaps)."""
    return sum(_read_pid_pss_bytes(pid) for pid in _descendant_pids(root_pid))


def _read_cgroup_stat_field(stat_path: Path, *keys: str) -> int:
    try:
        text = stat_path.read_text(encoding="ascii", errors="replace")
    except OSError:
        return 0
    wanted = set(keys)
    found: dict[str, int] = {}
    for line in text.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0] in wanted:
            try:
                found[parts[0]] = int(parts[1])
            except ValueError:
                pass
    for key in keys:
        if key in found:
            return found[key]
    return 0


def _read_cgroup_v2_working_set(cg_dir: Path) -> int | None:
    try:
        current = int((cg_dir / "memory.current").read_text(encoding="ascii").strip())
    except (OSError, ValueError):
        return None
    inactive_file = _read_cgroup_stat_field(cg_dir / "memory.stat", "inactive_file")
    return max(0, current - inactive_file)


def _read_cgroup_v1_working_set(cg_dir: Path) -> int | None:
    try:
        usage = int((cg_dir / "memory.usage_in_bytes").read_text(encoding="ascii").strip())
    except (OSError, ValueError):
        return None
    inactive_file = _read_cgroup_stat_field(cg_dir / "memory.stat", "total_inactive_file", "inactive_file")
    return max(0, usage - inactive_file)


def read_cgroup_memory_bytes() -> int | None:
    """Read current cgroup v2/v1 working-set memory (excluding reclaimable `inactive_file`)."""
    try:
        cg_text = Path("/proc/self/cgroup").read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None
    for line in cg_text.splitlines():
        parts = line.split(":", 2)
        if len(parts) != 3:
            continue
        hier, controllers, rel_path = parts
        rel = rel_path.lstrip("/")
        if hier == "0" and controllers == "":
            val = _read_cgroup_v2_working_set(Path("/sys/fs/cgroup") / rel)
            if val is not None:
                return val
        elif "memory" in controllers.split(","):
            val = _read_cgroup_v1_working_set(Path("/sys/fs/cgroup/memory") / rel)
            if val is not None:
                return val
    return None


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
                _add(
                    lib_src
                    if (lib_src is not None and pkg_src == PurePosixPath("."))
                    else (pkg_src / lib_src if lib_src is not None else pkg_src)
                )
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
