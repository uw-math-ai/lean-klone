"""Soundness helpers: reverse-import closure invalidation and policy-free kernel axiom inspection.

Provides:
  - `compute_reverse_import_closure`: pure filesystem scan of local `.lean` imports returning
    topologically/lexicographically ordered affected modules (handles modified and deleted files).
  - `purge_reverse_import_closure_locked`: purges `.olean`/`.ilean`/IR artifacts for a changed-file
    reverse-import closure and closes warm LSP documents so stale declarations cannot survive.
  - `render_axioms_driver` / `parse_axioms_output` / `run_axioms_driver` / `inspect_workspace_axioms`:
    isolated read-only kernel axiom inspection via `Lean.importModules ... (loadExts := false)` and
    `Lean.collectAxioms`, returning raw kernel facts without grading or policy decisions.
"""

from __future__ import annotations

from collections import deque
import contextlib
import heapq
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import subprocess
from typing import Any, Callable, Mapping, Sequence

from .custodian import (
    _FORBIDDEN_TOP_DIRS,
    WorkspaceCustodian,
    classify_worker_failure,
    extract_lean_imports,
    purge_module_artifacts,
    validate_workspace_relpath,
)
from .lsp import WATCHED_FILE_CHANGED, WATCHED_FILE_DELETED
from .packs import lean_file_to_module, project_source_roots
from .runtime import Runner
from .store import ApiError

_LEAN_MODULE_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$")
_LEAN_DECL_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
_AXIOMS_JSON_PREFIX = "LK_AXIOMS_JSON:"


def _normalize_closure_source_roots(
    workspace_root: Path,
    source_roots: Sequence[Path | PurePosixPath] | None,
) -> tuple[PurePosixPath, ...]:
    if source_roots is None:
        return project_source_roots(workspace_root)
    roots: list[PurePosixPath] = []
    seen: set[PurePosixPath] = set()
    for raw_root in source_roots:
        if isinstance(raw_root, Path) and raw_root.is_absolute():
            resolved = raw_root.resolve()
            if resolved.is_relative_to(workspace_root):
                rel_posix = resolved.relative_to(workspace_root).as_posix()
                norm = PurePosixPath("." if not rel_posix else rel_posix)
            else:
                continue
        else:
            raw_str = raw_root.as_posix().strip()
            norm = PurePosixPath("." if raw_str in ("", ".") else raw_str)
            if norm.is_absolute() or ".." in norm.parts:
                continue
        if norm not in seen:
            seen.add(norm)
            roots.append(norm)
    if PurePosixPath(".") not in seen:
        roots.append(PurePosixPath("."))
    return tuple(sorted(roots, key=lambda p: (0 if p == PurePosixPath(".") else len(p.parts)), reverse=True))


def compute_reverse_import_closure(
    workspace_root: Path,
    changed_files: Sequence[str],
    *,
    source_roots: Sequence[Path] | None = None,
) -> dict[str, Any]:
    """Compute the transitive reverse-import closure of local Lean modules affected by `changed_files`.

    Scans `.lean` files under `workspace_root` (excluding `.git` and `.lake`), extracts their
    imports with `extract_lean_imports`, builds the module -> reverse-dependents adjacency
    graph, and returns topologically/lexicographically ordered affected local modules and
    relative `.lean` paths. Works for both modified files and deleted module files.
    """
    root = Path(workspace_root).resolve()
    roots = _normalize_closure_source_roots(root, source_roots)

    norm_changed: list[str] = []
    seen_changed: set[str] = set()
    for raw_path in changed_files:
        rel = validate_workspace_relpath(raw_path)
        if rel not in seen_changed:
            seen_changed.add(rel)
            norm_changed.append(rel)

    mod_to_rel: dict[str, str] = {}
    imports_by_mod: dict[str, tuple[str, ...]] = {}
    rev_adj: dict[str, set[str]] = {}

    if root.is_dir():
        for dirpath, dirnames, filenames in os.walk(root):
            cur = Path(dirpath)
            if cur == root:
                dirnames[:] = [
                    d
                    for d in sorted(dirnames)
                    if d not in _FORBIDDEN_TOP_DIRS and not (cur / d).is_symlink()
                ]
            else:
                dirnames[:] = [d for d in sorted(dirnames) if not (cur / d).is_symlink()]
            for fname in sorted(filenames):
                if not fname.endswith(".lean"):
                    continue
                fpath = cur / fname
                if fpath.is_symlink() or not fpath.is_file():
                    continue
                rel = fpath.relative_to(root).as_posix()
                mod = lean_file_to_module(root, rel, source_roots=roots)
                if not mod:
                    continue
                if mod not in mod_to_rel:
                    mod_to_rel[mod] = rel
                try:
                    text = fpath.read_text(encoding="utf-8", errors="replace")
                except OSError:
                    continue
                imps = tuple(extract_lean_imports(text))
                imports_by_mod[mod] = imps
                for imp in imps:
                    rev_adj.setdefault(imp, set()).add(mod)

    changed_modules: list[str] = []
    seen_seed: set[str] = set()
    for rel in norm_changed:
        mod = lean_file_to_module(root, rel, source_roots=roots)
        if mod and mod not in seen_seed:
            seen_seed.add(mod)
            changed_modules.append(mod)

    visited: set[str] = set(changed_modules)
    queue: deque[str] = deque(changed_modules)
    while queue:
        cur_mod = queue.popleft()
        for dep in sorted(rev_adj.get(cur_mod, ())):
            if dep not in visited:
                visited.add(dep)
                queue.append(dep)

    local_closure = {m for m in visited if m in mod_to_rel}
    in_degree: dict[str, int] = {m: 0 for m in local_closure}
    fwd_edges: dict[str, list[str]] = {m: [] for m in local_closure}
    for m in local_closure:
        for imp in imports_by_mod.get(m, ()):
            if imp in local_closure and imp != m:
                in_degree[m] += 1
                fwd_edges[imp].append(m)

    heap = [m for m, deg in in_degree.items() if deg == 0]
    heapq.heapify(heap)
    ordered_modules: list[str] = []
    while heap:
        u = heapq.heappop(heap)
        ordered_modules.append(u)
        for v in fwd_edges.get(u, ()):
            in_degree[v] -= 1
            if in_degree[v] == 0:
                heapq.heappush(heap, v)

    if len(ordered_modules) < len(local_closure):
        remaining = sorted(local_closure - set(ordered_modules))
        ordered_modules.extend(remaining)

    affected_files = [mod_to_rel[m] for m in ordered_modules]
    return {
        "changed_files": norm_changed,
        "changed_modules": changed_modules,
        "affected_modules": ordered_modules,
        "affected_files": affected_files,
    }


def purge_reverse_import_closure_locked(
    rec: WorkspaceCustodian,
    changed_files: Sequence[str],
    *,
    lsp_pool: Any,
) -> tuple[dict[str, Any], list[str]]:
    """Compute reverse-import closure under `rec.fs_lock`, purge artifacts, and close warm LSP files."""
    closure = compute_reverse_import_closure(rec.path, changed_files)
    purge_targets: list[str] = []
    seen_targets: set[str] = set()
    for rel in (*closure["changed_files"], *closure["affected_files"]):
        if rel not in seen_targets:
            seen_targets.add(rel)
            purge_targets.append(rel)
    purged_artifacts: list[str] = []
    for rel in purge_targets:
        purged_artifacts.extend(purge_module_artifacts(rec.path, rel))
    watched = [
        (rel, WATCHED_FILE_CHANGED if (rec.path / rel).is_file() else WATCHED_FILE_DELETED)
        for rel in purge_targets
    ]
    if purged_artifacts or watched:
        lsp_pool.notify_if_warm(rec.workspace_id, watched, close_open_files=True)
    return closure, purged_artifacts


def render_axioms_driver(module: str, declarations: Sequence[str]) -> str:
    """Render a minimal Lean 4 driver that inspects kernel axioms via `importModules (loadExts := false)`.

    Imports only `Lean` (never candidate modules directly) so candidate macros, notations,
    and initializers are never executed during inspection.
    """
    if not isinstance(module, str) or not _LEAN_MODULE_RE.fullmatch(module):
        raise ApiError(400, "invalid_request", f"invalid Lean module name: {module!r}")
    if isinstance(declarations, (str, bytes)) or not isinstance(declarations, Sequence) or not declarations:
        raise ApiError(400, "invalid_request", "declarations must be a non-empty list of Lean declaration names")
    norm_decls: list[str] = []
    seen: set[str] = set()
    for decl in declarations:
        if not isinstance(decl, str) or not _LEAN_DECL_RE.fullmatch(decl):
            raise ApiError(400, "invalid_request", f"invalid Lean declaration name: {decl!r}")
        if decl not in seen:
            seen.add(decl)
            norm_decls.append(decl)

    def _lean_str_list(qualified: str) -> str:
        return "[" + ", ".join(json.dumps(seg) for seg in qualified.split(".")) + "]"

    mod_expr = f"lkNameOfParts {_lean_str_list(module)}"
    target_lines = ",\n    ".join(f"lkNameOfParts {_lean_str_list(d)}" for d in norm_decls)
    return (
        "import Lean\n\n"
        "open Lean\n\n"
        "private def lkNameOfParts (parts : List String) : Name :=\n"
        "  parts.foldl Name.mkStr Name.anonymous\n\n"
        "private def lkInspectAxioms : IO Unit := do\n"
        "  initSearchPath (← findSysroot)\n"
        f"  let modName := {mod_expr}\n"
        "  let env ← Lean.importModules #[{ module := modName }] {} 0 (loadExts := false)\n"
        '  let coreCtx : Core.Context := { fileName := "<axioms>", fileMap := FileMap.ofString "" }\n'
        "  let coreState : Core.State := { env := env }\n"
        "  let targets : List Name := [\n"
        f"    {target_lines}\n"
        "  ]\n"
        "  for decl in targets do\n"
        "    if env.contains decl then\n"
        "      let (axioms, _) ← ((Lean.collectAxioms decl : CoreM (Array Name))).toIO coreCtx coreState\n"
        "      let obj := Json.mkObj [\n"
        '        ("name", Json.str decl.toString),\n'
        '        ("found", Json.bool true),\n'
        '        ("axioms", Json.arr (Array.map (fun n => Json.str n.toString) axioms))\n'
        "      ]\n"
        f'      IO.println ({json.dumps(_AXIOMS_JSON_PREFIX)} ++ obj.compress)\n'
        "    else\n"
        "      let obj := Json.mkObj [\n"
        '        ("name", Json.str decl.toString),\n'
        '        ("found", Json.bool false),\n'
        '        ("axioms", Json.arr #[])\n'
        "      ]\n"
        f'      IO.println ({json.dumps(_AXIOMS_JSON_PREFIX)} ++ obj.compress)\n\n'
        "#eval lkInspectAxioms\n"
    )


def parse_axioms_output(
    stdout: str,
    requested_declarations: Sequence[str],
    *,
    module: str,
) -> dict[str, dict[str, Any]]:
    """Parse sentinel-delimited JSON lines emitted by `render_axioms_driver`."""
    parsed: dict[str, dict[str, Any]] = {}
    for raw_line in stdout.splitlines():
        if not raw_line.startswith(_AXIOMS_JSON_PREFIX):
            continue
        payload_txt = raw_line[len(_AXIOMS_JSON_PREFIX) :]
        try:
            obj = json.loads(payload_txt)
        except json.JSONDecodeError as exc:
            raise ApiError(
                502,
                "axioms_inspection_failed",
                f"malformed JSON line in axiom inspection output for {module}: {exc}",
                details={"module": module, "line": raw_line[:500]},
            ) from exc
        if not isinstance(obj, Mapping):
            raise ApiError(
                502,
                "axioms_inspection_failed",
                f"expected JSON object in axiom inspection output for {module}",
                details={"module": module, "line": raw_line[:500]},
            )
        name = obj.get("name")
        found = obj.get("found")
        axioms = obj.get("axioms")
        if (
            not isinstance(name, str)
            or not isinstance(found, bool)
            or not isinstance(axioms, list)
            or not all(isinstance(a, str) for a in axioms)
        ):
            raise ApiError(
                502,
                "axioms_inspection_failed",
                f"invalid schema in axiom inspection output for {module}",
                details={"module": module, "line": raw_line[:500]},
            )
        parsed[name] = {
            "found": found,
            "axioms": sorted(set(axioms)),
        }

    missing = [d for d in requested_declarations if d not in parsed]
    if missing:
        raise ApiError(
            502,
            "axioms_inspection_failed",
            f"axiom inspection output for {module} missing declarations: {', '.join(missing[:10])}",
            details={"module": module, "missing_declarations": missing, "stdout": stdout[-2000:]},
        )
    return {d: parsed[d] for d in requested_declarations}


def run_axioms_driver(
    workspace_path: Path,
    driver_source: str,
    lean_home: Path,
    timeout_s: float,
    cpu_slice: tuple[int, ...],
    *,
    inbox: Path | None,
    isolated: bool,
    axioms_runner: Callable[[Path, str, Path, float, tuple[int, ...]], tuple[int, str, str]] | None = None,
) -> tuple[int, str, str]:
    """Execute `lake env lean --stdin` with `driver_source` in read-only isolated mode."""
    if axioms_runner is not None:
        return axioms_runner(workspace_path, driver_source, lean_home, timeout_s, cpu_slice)
    extra_env = {
        "LEAN_HOME": str(lean_home),
        "LEAN_NUM_THREADS": "1",
        "TZ": "UTC",
    }
    stdin_bytes = driver_source.encode("utf-8")
    argv = ("lake", "env", "lean", "--stdin")
    if inbox is not None:
        runner = Runner(inbox, default_timeout=max(1, int(timeout_s)))
        rc, out_b, err_b = runner.capture(
            workspace_path,
            *argv,
            stdin_bytes=stdin_bytes,
            timeout=timeout_s,
            isolated=isolated,
            rw_lake=False,
            extra_env=extra_env,
            cpus=cpu_slice,
        )
        return rc, out_b.decode("utf-8", errors="replace"), err_b.decode("utf-8", errors="replace")

    env = os.environ.copy()
    env.update(extra_env)
    with subprocess.Popen(
        list(argv),
        cwd=str(workspace_path),
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        start_new_session=True,
        env=env,
    ) as proc:
        try:
            out_b, err_b = proc.communicate(input=stdin_bytes, timeout=timeout_s)
        except BaseException:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(proc.pid, signal.SIGKILL)
            proc.communicate()
            raise
        return int(proc.returncode), out_b.decode("utf-8", errors="replace"), err_b.decode("utf-8", errors="replace")


def execute_axioms_inspection(
    workspace_path: Path,
    module: str,
    driver_source: str,
    norm_decls: Sequence[str],
    *,
    lean_home: Path,
    timeout_s: float,
    cpu_slice: tuple[int, ...],
    inbox: Path | None,
    isolated: bool,
    axioms_runner: Callable[[Path, str, Path, float, tuple[int, ...]], tuple[int, str, str]] | None,
    oom_reader: Callable[[], int],
    on_oom_kill: Callable[[], None],
) -> dict[str, dict[str, Any]]:
    """Run the axioms driver, classify timeouts/OOMs/errors, and parse raw kernel axiom output."""
    oom_before = oom_reader()
    try:
        rc, stdout, stderr = run_axioms_driver(
            workspace_path,
            driver_source,
            lean_home,
            timeout_s,
            cpu_slice,
            inbox=inbox,
            isolated=isolated,
            axioms_runner=axioms_runner,
        )
    except subprocess.TimeoutExpired as exc:
        raise ApiError(
            504,
            "timeout",
            f"kernel axiom inspection timed out for {module}: {exc}",
            retryable=True,
            details={"module": module},
        ) from exc
    except OSError as exc:
        raise ApiError(
            502,
            "axioms_inspection_failed",
            f"failed to launch axiom inspection for {module}: {exc}",
            retryable=True,
            details={"module": module},
        ) from exc

    oom_delta = max(0, oom_reader() - oom_before)
    if rc != 0:
        status_code, err_code, cause = classify_worker_failure(
            f"{stderr}\n{stdout}",
            oom_kill_delta=oom_delta,
            exit_code=rc,
        )
        if cause == "cgroup_oom_kill":
            on_oom_kill()
        if err_code == "worker_crashed":
            err_code = "axioms_inspection_failed"
        raise ApiError(
            status_code,
            err_code,
            f"kernel axiom inspection failed for {module} (exit {rc})",
            retryable=status_code == 503,
            details={
                "module": module,
                "exit_code": rc,
                "cause": cause,
                "stderr": stderr[-2000:],
                "stdout": stdout[-2000:],
            },
        )

    return parse_axioms_output(stdout, norm_decls, module=module)
