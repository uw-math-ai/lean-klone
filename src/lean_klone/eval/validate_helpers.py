"""Low-level compilation, artifact, source-snapshot, and scope-slicing helpers for validation."""

from __future__ import annotations

from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from typing import Any, Callable, Mapping, Sequence

from .project import CONFIG_FILES, discover_library_roots, has_non_header_commands, source_hashes
from .runner import EvalRunner
from .sandbox_stage import (
    ModuleStageError,
    _is_forbidden_profile_opt,
    assert_safe_stage_path,
    audit_forbidden_source_options,
    audit_no_symlinks_under,
    expected_module_artifact_relpaths,
    promote_module_stage,
    read_bytes_nofollow,
)
from .types import Finding, ScopePlan

_PROFILE_RE = re.compile(r"^\t(.+?)\s+([\d.]+)(ms|s)$")
# Root nodes only; indented child command nodes must never be summed again.
_HEARTBEATS_RE = re.compile(r"^\[(Elab\.(?:command|lint|async))\] \[([\d.eE+-]+)\]", re.M)
_LINTER_TAG_RE = re.compile(r"\[(linter\.[A-Za-z0-9_.-]+)\]")


class InvalidCandidate(Exception):
    """Domain error raised by standalone low-level helpers when a candidate violates source rules."""

    def __init__(self, message: str, stage: str = "sources", findings: dict[str, Any] | None = None) -> None:
        super().__init__(message)
        self.stage = stage
        self.findings = findings


def parse_compile_metrics(stdout_text: str, stderr_text: str) -> dict[str, Any]:
    """Parse JSON compiler diagnostics (errors, structured linter warnings) and `--profile` durations."""
    counts: list[int] = []
    errors: list[dict[str, Any]] = []
    warnings: list[dict[str, Any]] = []
    warning_tags: dict[str, int] = {}
    by_category: dict[str, int] = {}
    for line in stdout_text.splitlines():
        try:
            item = json.loads(line)
        except json.JSONDecodeError:
            continue
        if not isinstance(item, dict):
            continue
        sev = item.get("severity")
        data_str = str(item.get("data", ""))
        if sev == "error":
            errors.append(item)
        elif sev == "warning":
            warnings.append(item)
            tags = _LINTER_TAG_RE.findall(data_str)
            if tags:
                for tag in tags:
                    warning_tags[tag] = warning_tags.get(tag, 0) + 1
            else:
                warning_tags["untagged"] = warning_tags.get("untagged", 0) + 1
        for category, raw_n in _HEARTBEATS_RE.findall(data_str):
            n = round(float(raw_n))
            counts.append(n)
            by_category[category] = by_category.get(category, 0) + n

    categories: dict[str, float] = {}
    for line in stderr_text.splitlines():
        match = _PROFILE_RE.fullmatch(line)
        if match:
            category, number, unit = match.groups()
            seconds = float(number) / (1000.0 if unit == "ms" else 1.0)
            categories[category] = categories.get(category, 0.0) + seconds

    return {
        "command_heartbeats_raw": sum(counts),
        "command_trace_count": len(counts),
        "heartbeat_categories_raw": by_category,
        "profile_seconds": categories,
        "errors": errors,
        "warnings": warnings,
        "warning_tags": warning_tags,
    }


def parse_heartbeat_profile(path: Path | str) -> dict[str, Any]:
    """Sum exclusive sample weights under `Elab.command`/`Elab.lint`/`Elab.async` roots.

    Lean v4.34+ serializes heartbeat numbers through its Milliseconds formatter (x1000),
    and its synthetic `runFrontend` root uses wall time even in heartbeat mode, so
    `runFrontend` is excluded and weights are divided by 1000.
    """
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    totals: dict[str, float] = {}
    count = 0
    for thread in data["threads"]:
        stack = thread["stackTable"]
        frames = thread["frameTable"]
        funcs = thread["funcTable"]
        names = thread["stringArray"]
        roots: dict[int, str | None] = {}
        for index, frame in enumerate(stack["frame"]):
            name = names[funcs["name"][frames["func"][frame]]].split(":", 1)[0]
            parent = stack["prefix"][index]
            root = roots.get(parent) if parent is not None else None
            if root is None and name in ("Elab.command", "Elab.lint", "Elab.async"):
                root = name
            roots[index] = root
        for index, weight in zip(thread["samples"]["stack"], thread["samples"]["weight"], strict=True):
            category = roots.get(index)
            if category is None:
                continue
            if weight < 0:
                raise ValueError("Negative heartbeat sample under a measured root")
            totals[category] = totals.get(category, 0.0) + weight / 1000.0
            count += 1
    return {
        "command_heartbeats_raw": round(sum(totals.values())),
        "command_trace_count": count,
        "heartbeat_categories_raw": {k: round(v) for k, v in totals.items()},
        "heartbeat_profile": str(path),
        "heartbeat_profile_sample_count": count,
    }


def compute_affected_modules(
    orig_order: Sequence[str],
    orig_graph: dict[str, list[str]],
    cand_order: Sequence[str],
    cand_graph: dict[str, list[str]],
    changed: Sequence[str],
) -> list[str]:
    """Return changed modules plus transitive importers in a common topological order."""
    if set(orig_order) != set(cand_order):
        added = sorted(set(cand_order) - set(orig_order))
        removed = sorted(set(orig_order) - set(cand_order))
        raise InvalidCandidate(
            f"module set changed (added {added[:5]}, removed {removed[:5]})",
            stage="sources",
        )
    if not changed:
        return []

    dependents: dict[str, set[str]] = {n: set() for n in orig_order}
    for graph in (orig_graph, cand_graph):
        for name, imports in graph.items():
            for dep in imports:
                dependents[dep].add(name)

    affected_set = set(changed)
    stack = list(changed)
    while stack:
        cur = stack.pop()
        for user in dependents[cur]:
            if user not in affected_set:
                affected_set.add(user)
                stack.append(user)

    cand_affected = [n for n in cand_order if n in affected_set]
    orig_affected = [n for n in orig_order if n in affected_set]
    if cand_affected == orig_affected:
        return cand_affected

    merged = {n: sorted(set(orig_graph[n]) | set(cand_graph[n])) for n in orig_order}
    seen: set[str] = set()
    common_order: list[str] = []

    def visit(mod: str, active: tuple[str, ...] = ()) -> None:
        if mod in seen:
            return
        if mod in active:
            raise InvalidCandidate(f"import cycle through {mod}", stage="sources")
        for dep in merged[mod]:
            visit(dep, (*active, mod))
        seen.add(mod)
        common_order.append(mod)

    for n in sorted(orig_order):
        visit(n)
    return [n for n in common_order if n in affected_set]


def compute_affected_slices(
    orig_order: Sequence[str],
    orig_graph: dict[str, list[str]],
    cand_order: Sequence[str],
    cand_graph: dict[str, list[str]],
    changed_common: Sequence[str],
    added: Sequence[str],
    removed: Sequence[str],
) -> tuple[list[str], list[str]]:
    """Compute affected module slices when module sets differ (splits, additions, or dedup removals)."""
    orig_deps: dict[str, set[str]] = {n: set() for n in orig_order}
    for name, imports in orig_graph.items():
        for dep in imports:
            orig_deps[dep].add(name)

    cand_deps: dict[str, set[str]] = {n: set() for n in cand_order}
    for name, imports in cand_graph.items():
        for dep in imports:
            cand_deps[dep].add(name)

    def _closure(seeds: Sequence[str], rev_graph: dict[str, set[str]]) -> set[str]:
        aff = set(seeds)
        stack = list(seeds)
        while stack:
            cur = stack.pop()
            for user in rev_graph.get(cur, ()):
                if user not in aff:
                    aff.add(user)
                    stack.append(user)
        return aff

    import_changed = [
        m
        for m in set(orig_order) & set(cand_order)
        if set(orig_graph.get(m, ())) != set(cand_graph.get(m, ()))
    ]
    orig_set = _closure([*changed_common, *removed, *import_changed], orig_deps)
    cand_set = _closure([*changed_common, *added, *import_changed], cand_deps)
    common_affected = (orig_set | cand_set) & (set(orig_order) & set(cand_order))
    orig_set |= common_affected
    cand_set |= common_affected
    return (
        [m for m in orig_order if m in orig_set],
        [m for m in cand_order if m in cand_set],
    )


def prune_module_artifacts(build_root: Path, modules: Sequence[str]) -> None:
    """Delete cached `.olean*`/`.ilean`/`.ir`/`.trace`/`.c` files for `modules` under a `.lake/build` or `lib/lean` dir."""
    suffixes = (".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".ir.sig", ".trace", ".c", ".c.trace", ".o", ".o.trace")
    search_dirs: list[Path] = []
    if (build_root / "lib" / "lean").is_dir():
        search_dirs.append(build_root / "lib" / "lean")
    if (build_root / "ir").is_dir():
        search_dirs.append(build_root / "ir")
    if not search_dirs:
        search_dirs.append(build_root)

    for directory in search_dirs:
        for mod in modules:
            rel = Path(*mod.split("."))
            base = directory / rel
            for suffix in suffixes:
                p = base.with_suffix(suffix)
                if p.is_file():
                    p.unlink()
            # Lake also stores module-level hash/trace sidecars next to `.olean` as `<Mod>.olean.trace`.
            for extra in (".olean.trace", ".ilean.trace", ".setup.json"):
                p2 = directory / (rel.as_posix() + extra)
                if p2.is_file():
                    p2.unlink()


def copy_build_artifacts(src: Path, dst: Path) -> None:
    if dst.exists():
        shutil.rmtree(dst)
    dst.parent.mkdir(parents=True, exist_ok=True)
    cp_bin = shutil.which("cp")
    if cp_bin:
        res = subprocess.run([cp_bin, "-a", "--reflink=auto", str(src), str(dst)], capture_output=True)
        if res.returncode == 0:
            return
    shutil.copytree(src, dst)


def snapshot_candidate_sources(
    original: Path | str,
    candidate: Path | str,
    destination: Path | str,
    *,
    libs: Sequence[str] | None = None,
) -> None:
    """Validate config immutability and copy only candidate `.lean` library sources."""
    orig = Path(original).resolve()
    cand = Path(candidate).resolve()
    dest = Path(destination).resolve()

    for name in CONFIG_FILES:
        orig_cfg = orig / name
        cand_cfg = cand / name
        if orig_cfg.exists() and cand_cfg.exists():
            if orig_cfg.read_bytes() != cand_cfg.read_bytes():
                raise InvalidCandidate(f"build configuration changed: {name}", stage="sources")
        elif cand_cfg.exists() and not orig_cfg.exists():
            raise InvalidCandidate(f"unexpected build configuration added: {name}", stage="sources")

    roots = discover_library_roots(orig, libs=libs)
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)

    for root_name, orig_src_dir in roots:
        rel_src = orig_src_dir.relative_to(orig)
        cand_src_dir = cand / rel_src
        dest_src_dir = dest / rel_src
        root_parts = root_name.split(".")
        cand_file = cand_src_dir.joinpath(*root_parts).with_suffix(".lean")
        cand_dir = cand_src_dir.joinpath(*root_parts)
        orig_file = orig_src_dir.joinpath(*root_parts).with_suffix(".lean")
        orig_dir = orig_src_dir.joinpath(*root_parts)

        if orig_file.is_file():
            if not cand_file.exists() or cand_file.is_symlink() or not cand_file.is_file():
                raise InvalidCandidate(
                    f"candidate missing or non-regular root file: {cand_file.relative_to(cand)}",
                    stage="sources",
                )
            dest_file = dest_src_dir.joinpath(*root_parts).with_suffix(".lean")
            dest_file.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(cand_file, dest_file)

        if orig_dir.is_dir():
            if not cand_dir.is_dir() or cand_dir.is_symlink():
                raise InvalidCandidate(
                    f"candidate missing or symlinked library directory: {cand_dir.relative_to(cand)}",
                    stage="sources",
                )
            for path in sorted(cand_dir.rglob("*")):
                if path.is_symlink() or not (path.is_file() or path.is_dir()):
                    raise InvalidCandidate(
                        f"library sources must be ordinary files: {path.relative_to(cand)}",
                        stage="sources",
                    )
            dest_dir = dest_src_dir.joinpath(*root_parts)
            shutil.copytree(
                cand_dir,
                dest_dir,
                ignore=lambda d, names: [
                    n for n in names if not (Path(d, n).is_dir() or n.endswith(".lean"))
                ],
            )

    for name in CONFIG_FILES:
        orig_cfg = orig / name
        if orig_cfg.is_file():
            shutil.copyfile(orig_cfg, dest / name)

    orig_lean = set(source_hashes(orig, lean_only=True))
    cand_lean = set(source_hashes(cand, lean_only=True))
    snap_lean = set(source_hashes(dest, lean_only=True))
    stray = sorted((cand_lean - orig_lean) - snap_lean)
    if stray:
        raise InvalidCandidate(
            f"unexpected .lean files outside library roots: {stray[:10]}",
            stage="sources",
        )


def error_excerpt(stdout_path: Path, stderr_path: Path, limit: int = 1500) -> str:
    lines: list[str] = []
    if stdout_path.is_file():
        for line in stdout_path.read_text(encoding="utf-8", errors="replace").splitlines():
            try:
                item = json.loads(line)
            except json.JSONDecodeError:
                continue
            if isinstance(item, dict) and item.get("severity") == "error":
                pos = item.get("pos") or {}
                lines.append(f"{item.get('fileName')}:{pos.get('line')}: {item.get('data')}")
    stderr_text = stderr_path.read_text(encoding="utf-8", errors="replace") if stderr_path.is_file() else ""
    text = "\n".join(lines) or stderr_text
    return text[:limit]


def compile_module(
    runner: EvalRunner,
    project: Path,
    source_path: Path,
    module_name: str,
    build_dir: Path,
    dep_paths: Sequence[Path],
    lean_opts: Mapping[str, str],
    logdir: Path,
    *,
    timeout: float,
    isolated: bool = False,
    allow_multi_cpu: bool = False,
    profile: bool = True,
) -> dict[str, Any]:
    """Compile one Lean module; attach profiler/heartbeat flags only when `profile=True`."""
    logdir.mkdir(parents=True, exist_ok=True)
    stdout = logdir / f"{module_name}.jsonl"
    stderr = logdir / f"{module_name}.stderr"
    rel_artifact = Path(*module_name.split(".")).with_suffix(".olean")
    artifact = build_dir / rel_artifact
    assert_safe_stage_path(artifact, within=build_dir)
    rel_source = (
        source_path.resolve().relative_to(project.resolve())
        if source_path.resolve().is_relative_to(project.resolve())
        else source_path
    )

    eff_opts = (
        {k: v for k, v in lean_opts.items() if not _is_forbidden_profile_opt(k, include_all_trace_elab=True)}
        if profile
        else lean_opts
    )
    profile_filename = f"{module_name}.heartbeats.json"
    stage_dir: Path | None = None
    profile_path: Path | None = None
    stage_violation: str | None = None

    if isolated:
        stage_dir = Path(tempfile.mkdtemp(prefix=f".stage-{module_name}-", dir=logdir))
        compile_out = stage_dir / rel_artifact
        compile_out.parent.mkdir(parents=True, exist_ok=True)
        profile_path = (stage_dir / profile_filename) if profile else None
    else:
        artifact.parent.mkdir(parents=True, exist_ok=True)
        compile_out = artifact
        if profile:
            profile_path = assert_safe_stage_path(logdir / profile_filename, within=logdir)
            profile_path.unlink(missing_ok=True)

    lean_args: list[str | Path] = ["-j1", "--json", *(f"-D{k}={v}" for k, v in eff_opts.items())]
    if profile and profile_path is not None:
        lean_args.extend([
            "--profile", "-Dprofiler.threshold=9999999", "-DElab.async=false",
            "-Dtrace.Elab.command=true", "-Dtrace.Elab.lint=true", "-Dtrace.Elab.async=true",
            "-Dtrace.profiler=true", "-Dtrace.profiler.useHeartbeats=true",
            "-Dtrace.profiler.threshold=9999999999", f"-Dtrace.profiler.output={profile_path}",
        ])
    lean_args.extend(["-o", compile_out, rel_source])
    run_kwargs: dict[str, Any] = {
        "lean_paths": [build_dir, *dep_paths], "cwd": project, "stdout": stdout, "stderr": stderr,
        "timeout": timeout, "isolated": isolated, "rw_lake": False,
    }
    if isolated and stage_dir is not None:
        run_kwargs["rw_binds"] = [stage_dir]
    if allow_multi_cpu:
        run_kwargs["allow_multi_cpu"] = True

    try:
        res = runner.run_lean(project, lean_args, **run_kwargs)
        returncode = res.returncode
        metrics = parse_compile_metrics(
            stdout.read_text(encoding="utf-8", errors="replace"),
            stderr.read_text(encoding="utf-8", errors="replace"),
        )
        if isolated:
            assert stage_dir is not None
            allow_extra = (profile_filename,) if profile else ()
            if returncode == 0:
                try:
                    if not promote_module_stage(stage_dir, build_dir, module_name, allow_extra_files=allow_extra):
                        raise ModuleStageError(f"no module artifacts produced for {module_name}")
                except ModuleStageError as exc:
                    stage_violation, returncode = str(exc), 1
                    with stderr.open("a", encoding="utf-8") as err_fh:
                        err_fh.write(f"\nstage violation: {stage_violation}\n")
            elif symlinks := audit_no_symlinks_under(stage_dir):
                stage_violation = f"symlink created in module stage: {symlinks[0]}"
                with stderr.open("a", encoding="utf-8") as err_fh:
                    err_fh.write(f"\nstage violation: {stage_violation}\n")

        if profile and returncode == 0:
            assert profile_path is not None
            try:
                raw_prof = read_bytes_nofollow(profile_path)
            except FileNotFoundError as exc:
                raise RuntimeError(f"Expected heartbeat profile missing for {module_name}") from exc
            prof_target = assert_safe_stage_path(logdir / profile_filename, within=logdir) if isolated else profile_path
            if isolated:
                prof_target.write_bytes(raw_prof)
            prof_metrics = parse_heartbeat_profile(prof_target)
            if prof_metrics["command_trace_count"] == 0 and source_path.is_file():
                if has_non_header_commands(source_path.read_text(encoding="utf-8", errors="replace")):
                    raise RuntimeError(f"Heartbeat profile has zero command traces for non-empty module {module_name}")
            metrics.update(prof_metrics)
            heartbeats_raw = prof_metrics["command_heartbeats_raw"]
        else:
            heartbeats_raw = metrics["command_heartbeats_raw"]
    finally:
        if stage_dir is not None:
            stage_dir.unlink(missing_ok=True) if stage_dir.is_symlink() else shutil.rmtree(stage_dir, ignore_errors=True)

    row: dict[str, Any] = {
        "module": module_name, "source": str(source_path), "artifact": str(artifact),
        "returncode": returncode, "timed_out": res.timed_out, "wall_seconds": res.wall_seconds,
        "cpu_seconds": res.cpu_seconds, "max_rss_kb": res.max_rss_kb, "heartbeats_raw": heartbeats_raw,
        "command_trace_count": metrics["command_trace_count"],
        "heartbeat_categories_raw": metrics["heartbeat_categories_raw"],
        "profile_seconds": metrics["profile_seconds"], "error_count": len(metrics["errors"]),
        "warning_count": len(metrics["warnings"]), "warning_tags": metrics["warning_tags"],
        "stdout": str(stdout), "stderr": str(stderr),
        "cpu_affinity": list(res.cpu_affinity), "command": list(res.command),
    }
    if stage_violation is not None:
        row["stage_violation"] = stage_violation
    return row


def _build_candidate_affected(
    runner: EvalRunner,
    cand_src: Path,
    cand_build: Path,
    deps: Sequence[Path],
    plan: ScopePlan,
    logdir: Path,
    *,
    build_jobs: int,
    timeout: float,
    isolated: bool,
    log_fn: Callable[[str], None],
) -> tuple[str, dict[str, Any]] | None:
    """Compile affected candidate modules sequentially or DAG-parallel (unmeasured)."""
    if build_jobs <= 1 or len(plan.cand_affected) <= 1:
        for name in plan.cand_affected:
            row = compile_module(
                runner, cand_src, plan.cand_paths[name], name, cand_build,
                deps, plan.lean_opts, logdir, timeout=timeout, isolated=isolated, profile=False,
            )
            if row["returncode"] != 0:
                return (name, row)
        return None

    aff_set = set(plan.cand_affected)
    remaining_deps: dict[str, set[str]] = {
        m: set(plan.cand_graph.get(m, ())) & aff_set for m in plan.cand_affected
    }
    dependents: dict[str, list[str]] = {m: [] for m in plan.cand_affected}
    for m, dset in remaining_deps.items():
        for dep in dset:
            dependents[dep].append(m)
    ready = [m for m in plan.cand_affected if not remaining_deps[m]]
    in_flight: dict[Future[dict[str, Any]], str] = {}
    failed_build: tuple[str, dict[str, Any]] | None = None
    built_count = 0
    total_count = len(plan.cand_affected)
    with ThreadPoolExecutor(max_workers=build_jobs) as pool:
        while (ready or in_flight) and failed_build is None:
            while ready and len(in_flight) < build_jobs:
                mod = ready.pop(0)
                fut = pool.submit(
                    compile_module, runner, cand_src, plan.cand_paths[mod], mod, cand_build,
                    deps, plan.lean_opts, logdir, timeout=timeout, isolated=isolated,
                    allow_multi_cpu=True, profile=False,
                )
                in_flight[fut] = mod
            done, _ = wait(in_flight.keys(), return_when=FIRST_COMPLETED)
            for fut in done:
                mod = in_flight.pop(fut)
                row = fut.result()
                if row["returncode"] != 0:
                    if failed_build is None:
                        failed_build = (mod, row)
                    continue
                built_count += 1
                if built_count % 50 == 0 or built_count == total_count:
                    log_fn(f"validity build: {built_count}/{total_count} modules")
                for user in dependents[mod]:
                    remaining_deps[user].discard(mod)
                    if not remaining_deps[user]:
                        ready.append(user)
    return failed_build


def _collect_semantic_findings(
    semantic: dict[str, Any],
    cand_axioms: Sequence[str],
) -> list[Finding]:
    """Extract all semantic/soundness findings in one pass (no short-circuiting)."""
    findings: list[Finding] = []
    if semantic.get("kernel_replay", {}).get("ok") is not True:
        findings.append(Finding(
            "statement_check", "kernel_replay_failed", "candidate kernel replay failed",
            detail={"kernel_replay": semantic.get("kernel_replay")},
        ))
    if "sorryAx" in cand_axioms or "sorryAx" in semantic.get("forbidden_axioms", ()):
        findings.append(Finding("statement_check", "sorry", "candidate uses sorryAx"))
    non_sorry_forbidden = sorted(set(semantic.get("forbidden_axioms", ())) - {"sorryAx"})
    if semantic.get("new_axioms") or semantic.get("axiom_type_mismatches") or non_sorry_forbidden:
        findings.append(Finding(
            "statement_check", "new_axiom", "candidate introduced or used unauthorized axioms",
            detail={
                "new_axioms": semantic.get("new_axioms", [])[:20],
                "axiom_type_mismatches": semantic.get("axiom_type_mismatches", [])[:20],
                "forbidden_axioms": non_sorry_forbidden[:20],
            },
        ))
    for key, code, msg in (
        ("missing_constants", "missing_constants", "candidate environment has missing constants"),
        ("shadowed_dependencies", "shadowed_dependency", "candidate shadows external dependency declarations"),
        ("changed_declarations", "statement_check_failed", "statement check failed"),
    ):
        if semantic.get(key):
            findings.append(Finding("statement_check", code, msg, detail={key: semantic[key][:20]}))
    return findings


__all__ = [
    "InvalidCandidate",
    "ModuleStageError",
    "_build_candidate_affected",
    "_collect_semantic_findings",
    "assert_safe_stage_path",
    "audit_forbidden_source_options",
    "audit_no_symlinks_under",
    "compile_module",
    "compute_affected_modules",
    "compute_affected_slices",
    "copy_build_artifacts",
    "error_excerpt",
    "expected_module_artifact_relpaths",
    "parse_compile_metrics",
    "parse_heartbeat_profile",
    "promote_module_stage",
    "prune_module_artifacts",
    "snapshot_candidate_sources",
]
