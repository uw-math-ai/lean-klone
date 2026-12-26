"""Baseline measurement, pass aggregation, concurrent PSS probing, and per-declaration timing."""

from __future__ import annotations

import json
from pathlib import Path
import shutil
import statistics
import tempfile
import time
from typing import Any, Callable, Mapping, Sequence

from .gate import seed_lake_cache
from .project import (
    discover_dependency_build_paths,
    discover_modules,
    save_json,
    utc_now_iso,
)
from .runner import EvalRunner, FileLock, machine_info, resolve_project_lean_options
from .sandbox_stage import (
    assert_safe_stage_path,
    audit_stage_dir,
    copy_regular_file_nofollow,
    read_bytes_nofollow,
)
from .types import ScopePlan
from .validate import ValidationOutcome
from .validate_helpers import (
    compile_module,
    copy_build_artifacts,
    error_excerpt,
    prune_module_artifacts,
)

AUTO_FULL_BASELINE_MAX_UNAFFECTED = 24


def _pass_stats(values: Sequence[float | int]) -> dict[str, Any]:
    nums = list(values)
    med = statistics.median(nums)
    lo, hi = min(nums), max(nums)
    rng = hi - lo
    return {
        "runs": nums,
        "median": med,
        "min": lo,
        "max": hi,
        "range": rng,
        "range_percent_of_median": (rng / med * 100.0) if med else None,
        "sample_stdev": statistics.stdev(nums) if len(nums) > 1 else 0.0,
    }


def summarize_passes(
    measurements: dict[str, list[dict[str, Any]]],
    *,
    full_library_baseline: Mapping[str, float | int] | None = None,
) -> dict[str, Any]:
    """Summarize interleaved passes with both slice-relative and full-library-normalized deltas."""
    summary: dict[str, Any] = {}
    for metric in ("wall_seconds", "cpu_seconds", "heartbeats_raw"):
        orig_totals = [sum(m[metric] for m in p["modules"]) for p in measurements["original"]]
        cand_totals = [sum(m[metric] for m in p["modules"]) for p in measurements["candidate"]]
        orig = _pass_stats(orig_totals)
        cand = _pass_stats(cand_totals)
        reduction = orig["median"] - cand["median"]
        slice_pct = (reduction / orig["median"] * 100.0) if orig["median"] else None
        lo_red = orig["min"] - cand["max"]
        hi_red = orig["max"] - cand["min"]

        full_base = full_library_baseline.get(metric) if full_library_baseline else None
        if full_base is not None and full_base > 0:
            full_pct = reduction / full_base * 100.0
            affected_frac = orig["median"] / full_base
            headline_pct = full_pct
        else:
            full_pct = None
            affected_frac = None
            headline_pct = slice_pct

        summary[metric] = {
            "original": orig,
            "candidate": cand,
            "reduction": reduction,
            "reduction_percent": headline_pct,
            "slice_reduction_percent": slice_pct,
            "full_library_baseline": full_base,
            "full_library_reduction_percent": full_pct,
            "affected_fraction_of_library": affected_frac,
            "observed_reduction_envelope": [lo_red, hi_red],
            "exceeds_observed_noise": bool(lo_red > 0),
        }
    return summary


def _copy_sources_without_lake(src: Path, dst: Path) -> None:
    if dst.exists():
        shutil.rmtree(dst)
    shutil.copytree(
        src,
        dst,
        symlinks=True,
        ignore=lambda _d, names: [n for n in names if n in (".lake", ".git")],
    )


def measure_concurrent_build_memory(
    runner: EvalRunner,
    project: Path,
    modules: Sequence[str],
    output_dir: Path,
    *,
    jobs: int,
    baseline_lake_dir: Path | None = None,
    removed_modules: Sequence[str] = (),
    timeout: float = 1800.0,
    isolated: bool = False,
) -> dict[str, Any]:
    """Run a symmetric concurrent `lake build` in a scratch copy with PSS and cgroup sampling.

    Both `original` and `candidate` seed `.lake` from the same `baseline_lake_dir`
    (retaining `.lake/packages` symlinks and `.trace` files for unaffected modules),
    then prune only `modules` (+ `removed_modules`) so Lake rebuilds the exact
    intended slice symmetrically on both sides.
    """
    if not modules:
        return {
            "jobs": jobs,
            "modules": [],
            "returncode": 0,
            "timed_out": False,
            "wall_seconds": 0.0,
            "cpu_seconds": 0.0,
            "max_rss_kb": 0,
            "peak_tree_pss_bytes": 0,
            "peak_cgroup_bytes": 0,
        }
    output_dir.mkdir(parents=True, exist_ok=True)
    scratch_work = output_dir / "work"
    if scratch_work.exists():
        shutil.rmtree(scratch_work)

    _copy_sources_without_lake(project, scratch_work)
    try:
        seed_src = baseline_lake_dir if (baseline_lake_dir is not None and baseline_lake_dir.is_dir()) else (project / ".lake")
        if seed_src.is_dir():
            seed_lake_cache(seed_src, scratch_work)
        build_root = scratch_work / ".lake" / "build"
        if build_root.is_dir():
            prune_module_artifacts(build_root, [*modules, *removed_modules])
        res = runner.run_lake(
            scratch_work,
            ["build", *modules],
            stdout=output_dir / "concurrent-build.stdout",
            stderr=output_dir / "concurrent-build.stderr",
            timeout=timeout,
            isolated=isolated,
            rw_lake=True,
            sample_memory=True,
            allow_multi_cpu=True,
            jobs=jobs,
        )
    finally:
        shutil.rmtree(scratch_work, ignore_errors=True)
    return {
        "jobs": jobs,
        "modules": list(modules),
        "returncode": res.returncode,
        "timed_out": res.timed_out,
        "wall_seconds": res.wall_seconds,
        "cpu_seconds": res.cpu_seconds,
        "max_rss_kb": res.max_rss_kb,
        "peak_tree_pss_bytes": res.peak_tree_pss_bytes,
        "peak_cgroup_bytes": res.peak_cgroup_bytes,
    }


def _run_per_declaration(
    runner: EvalRunner,
    project: Path,
    source_path: Path,
    module_name: str,
    build_dir: Path,
    dep_paths: Sequence[Path],
    lean_opts: Mapping[str, str],
    output_path: Path,
    *,
    timeout: float,
    isolated: bool = False,
) -> dict[str, Any]:
    out = output_path.resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    eff_opts = dict(lean_opts)
    eff_opts["Elab.async"] = "false"
    opt_args = [f"{k}={v}" for k, v in eff_opts.items()]
    stage_dir: Path | None = None
    staged_out: Path | None = None
    expected_name = f"{module_name}.json"
    if isolated:
        stage_dir = Path(tempfile.mkdtemp(prefix=f".stage-perdecl-{module_name}-", dir=out.parent))
        staged_out = stage_dir / expected_name
        target_out = staged_out
    else:
        assert_safe_stage_path(out)
        target_out = out

    try:
        run_kwargs: dict[str, Any] = {
            "lean_paths": [build_dir, *dep_paths],
            "cwd": project,
            "stdout": out.with_suffix(".stdout"),
            "stderr": out.with_suffix(".stderr"),
            "timeout": timeout,
            "isolated": isolated,
            "rw_lake": False,
        }
        if isolated and stage_dir is not None:
            run_kwargs["rw_binds"] = [stage_dir]
        res = runner.run_verifier(
            project,
            "per-decl",
            [source_path, module_name, target_out, *opt_args],
            **run_kwargs,
        )
        if isolated:
            assert stage_dir is not None and staged_out is not None
            verified = audit_stage_dir(stage_dir, allowed_files=(expected_name,))
            if res.returncode != 0 or expected_name not in verified:
                raise RuntimeError(
                    f"verifier per-decl failed for {module_name} (rc={res.returncode}); see {out.with_suffix('.stderr')}"
                )
            copy_regular_file_nofollow(staged_out, out, dst_root=out.parent)
        else:
            assert_safe_stage_path(out)
            if res.returncode != 0 or not out.is_file():
                raise RuntimeError(
                    f"verifier per-decl failed for {module_name} (rc={res.returncode}); see {out.with_suffix('.stderr')}"
                )
    finally:
        if stage_dir is not None:
            if stage_dir.is_symlink():
                stage_dir.unlink(missing_ok=True)
            else:
                shutil.rmtree(stage_dir, ignore_errors=True)
    return json.loads(read_bytes_nofollow(out).decode("utf-8"))


def measure_baseline(
    project: Path | str,
    output: Path | str,
    runner: EvalRunner,
    *,
    build_dir: Path | str | None = None,
    dep_build_paths: Sequence[Path | str] = (),
    libs: Sequence[str] | None = None,
    repeats: int = 1,
    extra_lean_options: Mapping[str, str] | None = None,
    timeout: float = 900.0,
    lock_path: Path | str | None = None,
    log_fn: Callable[[str], None] | None = None,
) -> dict[str, Any]:
    """Measure full-library per-module compile cost once and save `baseline-metrics.json`."""
    if repeats < 1:
        raise ValueError("repeats must be >= 1")
    proj = Path(project).resolve()
    out = Path(output).resolve()
    if out.exists() and any(out.iterdir()):
        raise ValueError(f"output directory must be new or empty: {out}")
    base_build = (
        Path(build_dir).resolve()
        if build_dir is not None
        else (proj / ".lake" / "build" / "lib" / "lean").resolve()
    )
    if not base_build.is_dir():
        raise FileNotFoundError(f"baseline build directory does not exist: {base_build}")

    dep_paths = discover_dependency_build_paths(proj, extra=dep_build_paths)
    order, paths, _ = discover_modules(proj, libs=libs)
    _log = log_fn or (lambda _msg: None)
    started = time.monotonic()

    with FileLock(lock_path):
        lean_opts, opts_source = resolve_project_lean_options(
            runner,
            proj,
            paths[order[0]] if order else None,
            out / "logs" / "options",
            extra=extra_lean_options,
        )
        artifacts = out / "artifacts"
        copy_build_artifacts(base_build, artifacts)
        per_module_runs: dict[str, list[dict[str, Any]]] = {m: [] for m in order}
        try:
            for rep in range(1, repeats + 1):
                for mod in order:
                    row = compile_module(
                        runner,
                        proj,
                        paths[mod],
                        mod,
                        artifacts,
                        dep_paths,
                        lean_opts,
                        out / "logs" / f"{rep:02d}",
                        timeout=timeout,
                        isolated=False,
                    )
                    if row["returncode"] != 0:
                        excerpt = error_excerpt(Path(row["stdout"]), Path(row["stderr"]))
                        raise RuntimeError(f"baseline module {mod} failed to compile: {excerpt}")
                    per_module_runs[mod].append(row)
                _log(f"baseline pass {rep}/{repeats} measured ({len(order)} modules)")
        finally:
            shutil.rmtree(artifacts, ignore_errors=True)

    modules_summary: dict[str, dict[str, Any]] = {}
    totals: dict[str, float | int] = {"wall_seconds": 0.0, "cpu_seconds": 0.0, "heartbeats_raw": 0}
    for mod in order:
        runs = per_module_runs[mod]
        wall_med = statistics.median([r["wall_seconds"] for r in runs])
        cpu_med = statistics.median([r["cpu_seconds"] for r in runs])
        hb_med = round(statistics.median([r["heartbeats_raw"] for r in runs]))
        rss_med = round(statistics.median([r["max_rss_kb"] for r in runs]))
        modules_summary[mod] = {
            "wall_seconds": wall_med,
            "cpu_seconds": cpu_med,
            "heartbeats_raw": hb_med,
            "max_rss_kb": rss_med,
        }
        totals["wall_seconds"] = float(totals["wall_seconds"]) + float(wall_med)
        totals["cpu_seconds"] = float(totals["cpu_seconds"]) + float(cpu_med)
        totals["heartbeats_raw"] = int(totals["heartbeats_raw"]) + int(hb_med)

    result = {
        "schema": 1,
        "kind": "library_baseline_metrics",
        "project": str(proj),
        "measured_utc": utc_now_iso(),
        "repeats": repeats,
        "module_count": len(order),
        "lean_options": lean_opts,
        "lean_options_source": opts_source,
        "machine": machine_info(),
        "totals": totals,
        "modules": modules_summary,
        "tool_seconds": time.monotonic() - started,
    }
    save_json(out / "baseline-metrics.json", result)
    return result


def _resolve_full_library_baseline(
    *,
    orig: Path,
    plan: ScopePlan,
    outcome: ValidationOutcome,
    runner: EvalRunner,
    measurements: dict[str, list[dict[str, Any]]],
    baseline_metrics: Path | str | Mapping[str, Any] | None,
    auto_full_baseline: bool,
    timeout: float,
    log_fn: Callable[[str], None],
    orig_meas: Sequence[str] | None = None,
) -> tuple[dict[str, float | int] | None, str]:
    """Obtain full-library baseline totals for normalizing partial-slice reductions."""
    if baseline_metrics is not None:
        data = (
            json.loads(Path(baseline_metrics).read_text(encoding="utf-8"))
            if isinstance(baseline_metrics, (str, Path))
            else dict(baseline_metrics)
        )
        totals = data.get("totals")
        if isinstance(totals, dict) and all(k in totals for k in ("wall_seconds", "cpu_seconds", "heartbeats_raw")):
            return (
                {
                    "wall_seconds": float(totals["wall_seconds"]),
                    "cpu_seconds": float(totals["cpu_seconds"]),
                    "heartbeats_raw": int(totals["heartbeats_raw"]),
                },
                "provided_baseline_metrics",
            )

    # Full library already measured in the interleaved slice.
    orig_slice_medians: dict[str, float | int] = {
        "wall_seconds": float(
            statistics.median([sum(m["wall_seconds"] for m in p["modules"]) for p in measurements["original"]])
        ),
        "cpu_seconds": float(
            statistics.median([sum(m["cpu_seconds"] for m in p["modules"]) for p in measurements["original"]])
        ),
        "heartbeats_raw": round(
            statistics.median([sum(m["heartbeats_raw"] for m in p["modules"]) for p in measurements["original"]])
        ),
    }
    measured_orig = tuple(plan.orig_affected if orig_meas is None else orig_meas)
    measured_set = set(measured_orig)
    unaffected = [m for m in plan.orig_order if m not in measured_set]
    if not unaffected and measured_set == set(plan.orig_order):
        return orig_slice_medians, "full_library_affected"

    if not auto_full_baseline or len(unaffected) > AUTO_FULL_BASELINE_MAX_UNAFFECTED:
        return None, "slice_only"

    # Measure unaffected original modules once on a single CPU so full-library denominator is exact.
    log_fn(f"measuring {len(unaffected)} unaffected baseline module(s) for full-library normalization")
    unaff_wall = 0.0
    unaff_cpu = 0.0
    unaff_hb = 0
    for mod in unaffected:
        row = compile_module(
            runner,
            orig,
            plan.orig_paths[mod],
            mod,
            outcome.workspace.orig_artifacts,
            outcome.dep_paths,
            plan.lean_opts,
            outcome.workspace.out_dir / "logs" / "baseline-unaffected",
            timeout=timeout,
            isolated=False,
        )
        if row["returncode"] != 0:
            return None, "slice_only"
        unaff_wall += float(row["wall_seconds"])
        unaff_cpu += float(row["cpu_seconds"])
        unaff_hb += int(row["heartbeats_raw"])

    return (
        {
            "wall_seconds": float(orig_slice_medians["wall_seconds"]) + unaff_wall,
            "cpu_seconds": float(orig_slice_medians["cpu_seconds"]) + unaff_cpu,
            "heartbeats_raw": int(orig_slice_medians["heartbeats_raw"]) + unaff_hb,
        },
        "auto_measured_unaffected",
    )


__all__ = [
    "AUTO_FULL_BASELINE_MAX_UNAFFECTED",
    "_copy_sources_without_lake",
    "_pass_stats",
    "_resolve_full_library_baseline",
    "_run_per_declaration",
    "measure_baseline",
    "measure_concurrent_build_memory",
    "summarize_passes",
]
