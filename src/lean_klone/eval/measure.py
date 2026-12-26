"""Phase B (`Measure`) of the `Validate -> Measure` pipeline: paired cost, baseline, and PSS probes.

Only runs on candidates that passed Phase A (`validate_candidate`).
Fixes two measurement pitfalls:
  - Normalizes percentage reductions against a pinned full-library baseline
    (via `measure_baseline` / `--baseline-metrics` or automatic unaffected-module
    completion on small libraries) so partial-slice edits cannot look artificially
    larger than full-library improvements.
  - Seeds both `original` and `candidate` concurrent `lake build` scratch copies
    from the exact same baseline `.lake` (preserving `.trace` files for unaffected
    modules) before pruning each side's affected slice.
"""

from __future__ import annotations

import json
from pathlib import Path
import time
from typing import Any, Callable, Mapping, Sequence

from .measure_baseline import (
    AUTO_FULL_BASELINE_MAX_UNAFFECTED,
    _copy_sources_without_lake,
    _pass_stats,
    _resolve_full_library_baseline,
    _run_per_declaration,
    measure_baseline,
    measure_concurrent_build_memory,
    summarize_passes,
)
from .project import discover_dependency_build_paths, save_json, utc_now_iso
from .runner import EvalRunner, FileLock, machine_info
from .validate import EvalWorkspace, ValidationOutcome, validate_candidate
from .validate_helpers import (
    InvalidCandidate,
    compile_module,
    compute_affected_modules,
    compute_affected_slices,
    error_excerpt,
    parse_compile_metrics,
    parse_heartbeat_profile,
    snapshot_candidate_sources,
)


def measure_validated(
    orig: Path,
    outcome: ValidationOutcome,
    runner: EvalRunner,
    *,
    repeats: int = 3,
    measure_scope: str = "affected",
    per_declaration: str = "affected",
    concurrent_jobs: int | None = None,
    baseline_metrics: Path | str | Mapping[str, Any] | None = None,
    auto_full_baseline: bool = True,
    isolate_candidate_build: bool = False,
    timeout: float = 900.0,
    log_fn: Callable[[str], None] = lambda _: None,
) -> dict[str, Any]:
    """Run Phase B (`Measure`) on an already-validated candidate workspace."""
    if not outcome.verdict.is_valid or outcome.plan is None:
        raise ValueError("measure_validated requires a VALID ValidationOutcome")

    plan = outcome.plan
    ws = outcome.workspace
    out = ws.out_dir
    deps = outcome.dep_paths
    toolchain_pin = (
        (orig / "lean-toolchain").read_text(encoding="utf-8").strip()
        if (orig / "lean-toolchain").is_file()
        else None
    )
    conditions: dict[str, Any] = {
        "cpus_used": 1 if runner.pin_cpu else None,
        "cpu_affinity": [runner.cpu] if runner.cpu is not None else [],
        "lean_threads": 1,
        "lean_flags": "-j1, LEAN_NUM_THREADS=1, LEAN_IMPORT_WORKERS=1, Elab.async=false",
        "elab_async": False,
        "passes": repeats,
        "order": (
            "per pass: affected modules in common dependency order; original and candidate "
            "compiled back-to-back with ran_first alternating by (pass + index) % 2"
            if not plan.module_set_changed
            else "per pass: original and candidate affected module slices compiled in alternating pass order"
        ),
        "machine_at_start": machine_info(),
        "toolchain": toolchain_pin,
        "lean_options": plan.lean_opts,
        "lean_options_source": plan.opts_source,
        "candidate_isolated": isolate_candidate_build,
        "paired_passes_isolated": isolate_candidate_build,
    }

    if plan.is_byte_identical:
        conditions["machine_at_end"] = machine_info()
        return {
            "scope": plan.scope_dict(),
            "conditions": conditions,
            "measurements": None,
            "summary": None,
            "per_declaration": None,
            "concurrent_memory": None,
        }

    projects = {"original": orig, "candidate": ws.cand_src}
    sources = {"original": plan.orig_paths, "candidate": plan.cand_paths}
    builds = {"original": ws.orig_artifacts, "candidate": ws.cand_build}
    if measure_scope == "changed":
        orig_meas = tuple(m for m in plan.orig_affected if m in plan.changed_common or m in plan.removed_modules)
        cand_meas = tuple(m for m in plan.cand_affected if m in plan.changed_common or m in plan.added_modules)
    else:
        orig_meas = plan.orig_affected
        cand_meas = plan.cand_affected
    affected_by_side = {"original": orig_meas, "candidate": cand_meas}
    conditions["measure_scope"] = measure_scope
    conditions["measured_modules_count"] = {"original": len(orig_meas), "candidate": len(cand_meas)}
    changed_all = set(plan.changed_common) | set(plan.added_modules) | set(plan.removed_modules)

    # Interleaved paired passes.
    rows: list[dict[str, Any]] = []
    for repeat in range(1, repeats + 1):
        sequence = 0
        if not plan.module_set_changed and orig_meas == cand_meas:
            for index, name in enumerate(cand_meas):
                sides = ("original", "candidate") if (repeat + index) % 2 else ("candidate", "original")
                for side in sides:
                    row = compile_module(
                        runner,
                        projects[side],
                        sources[side][name],
                        name,
                        builds[side],
                        deps,
                        plan.lean_opts,
                        out / "logs" / side / f"{repeat:02d}",
                        timeout=timeout,
                        isolated=isolate_candidate_build,
                    )
                    if row["returncode"] != 0:
                        excerpt = error_excerpt(Path(row["stdout"]), Path(row["stderr"]))
                        raise RuntimeError(f"{side} {name} failed during measurement: {excerpt}")
                    sequence += 1
                    row.update(side=side, repeat=repeat, sequence=sequence, ran_first=(side == sides[0]))
                    rows.append(row)
                    with (out / "measurements.jsonl").open("a", encoding="utf-8") as fh:
                        fh.write(json.dumps(row, ensure_ascii=False) + "\n")
        else:
            sides = ("original", "candidate") if repeat % 2 else ("candidate", "original")
            for side in sides:
                for name in affected_by_side[side]:
                    row = compile_module(
                        runner,
                        projects[side],
                        sources[side][name],
                        name,
                        builds[side],
                        deps,
                        plan.lean_opts,
                        out / "logs" / side / f"{repeat:02d}",
                        timeout=timeout,
                        isolated=isolate_candidate_build,
                    )
                    if row["returncode"] != 0:
                        excerpt = error_excerpt(Path(row["stdout"]), Path(row["stderr"]))
                        raise RuntimeError(f"{side} {name} failed during measurement: {excerpt}")
                    sequence += 1
                    row.update(side=side, repeat=repeat, sequence=sequence, ran_first=(side == sides[0]))
                    rows.append(row)
                    with (out / "measurements.jsonl").open("a", encoding="utf-8") as fh:
                        fh.write(json.dumps(row, ensure_ascii=False) + "\n")
        log_fn(f"pass {repeat}/{repeats} measured")

    keep_fields = (
        "wall_seconds",
        "cpu_seconds",
        "heartbeats_raw",
        "max_rss_kb",
        "profile_seconds",
        "sequence",
        "ran_first",
    )
    measurements: dict[str, list[dict[str, Any]]] = {
        side: [
            {
                "pass": p,
                "modules": [
                    {"module": r["module"], "changed": r["module"] in changed_all}
                    | {k: r[k] for k in keep_fields}
                    for r in rows
                    if r["side"] == side and r["repeat"] == p
                ],
            }
            for p in range(1, repeats + 1)
        ]
        for side in ("original", "candidate")
    }

    full_base, full_base_source = _resolve_full_library_baseline(
        orig=orig,
        plan=plan,
        outcome=outcome,
        runner=runner,
        measurements=measurements,
        baseline_metrics=baseline_metrics,
        auto_full_baseline=auto_full_baseline,
        timeout=timeout,
        log_fn=log_fn,
        orig_meas=orig_meas,
    )
    conditions["full_library_baseline_source"] = full_base_source
    omits_downstream = (
        measure_scope == "changed"
        and (set(orig_meas) != set(plan.orig_affected) or set(cand_meas) != set(plan.cand_affected))
    )
    summary = summarize_passes(measurements, full_library_baseline=(None if omits_downstream else full_base))
    summary["comparable_full_library_speedup"] = (not omits_downstream) and (full_base is not None)
    if omits_downstream:
        omitted = len(set(plan.orig_affected) - set(orig_meas)) + len(set(plan.cand_affected) - set(cand_meas))
        summary["scope_warning"] = (
            f"measure_scope='changed' omits {omitted} downstream affected module(s); "
            "reduction is not a comparable full-library speedup"
        )

    # Optional per-declaration heartbeat breakdown.
    wanted_by_side = {
        "original": {
            "affected": list(plan.orig_affected),
            "changed": [n for n in plan.orig_affected if n in plan.changed_common or n in plan.removed_modules],
            "none": [],
        }[per_declaration],
        "candidate": {
            "affected": list(plan.cand_affected),
            "changed": [n for n in plan.cand_affected if n in plan.changed_common or n in plan.added_modules],
            "none": [],
        }[per_declaration],
    }
    per_decl: dict[str, Any] = {
        "tool": "lean-eval-verifier per-decl",
        "unit": "raw heartbeats (1000 = 1 maxHeartbeats unit)",
        "modules": wanted_by_side["candidate"],
        "original": {},
        "candidate": {},
        "errors": [],
    }
    for side in ("original", "candidate"):
        for name in wanted_by_side[side]:
            try:
                per_decl[side][name] = _run_per_declaration(
                    runner,
                    projects[side],
                    sources[side][name],
                    name,
                    builds[side],
                    deps,
                    plan.lean_opts,
                    out / "per-declaration" / side / f"{name}.json",
                    timeout=timeout,
                    isolated=(isolate_candidate_build and side == "candidate"),
                )
            except Exception as exc:
                if side == "candidate":
                    raise RuntimeError(f"Per-declaration heartbeat verification failed on {name}: {exc}") from exc
                per_decl["errors"].append(f"{side} {name}: {exc}")

    # Cross-check `compile_module` trace heartbeats against unforgeable `PerDecl.lean` runtime heartbeats.
    for side in ("original", "candidate"):
        for mod, pd_payload in per_decl[side].items():
            if not isinstance(pd_payload, Mapping):
                continue
            pd_hb = pd_payload.get("total_heartbeats_raw")
            if not isinstance(pd_hb, (int, float)) or isinstance(pd_hb, bool) or pd_hb <= 50_000:
                continue
            mod_hbs = [r["heartbeats_raw"] for r in rows if r["side"] == side and r["module"] == mod]
            if not mod_hbs:
                continue
            comp_hb = min(mod_hbs)
            if comp_hb < 0.5 * pd_hb:
                raise RuntimeError(
                    f"Heartbeat profiler tampering detected on {mod}: trace={comp_hb} vs runtime={pd_hb}"
                )

    # Optional symmetric concurrent `lake build` peak PSS / cgroup probe.
    concurrent_mem: dict[str, Any] | None = None
    if concurrent_jobs is not None and concurrent_jobs >= 1:
        baseline_lake = orig / ".lake"
        concurrent_mem = {"jobs": concurrent_jobs}
        for side in ("original", "candidate"):
            concurrent_mem[side] = measure_concurrent_build_memory(
                runner,
                projects[side],
                affected_by_side[side],
                out / "concurrent-memory" / side,
                jobs=concurrent_jobs,
                baseline_lake_dir=baseline_lake if baseline_lake.is_dir() else None,
                removed_modules=plan.removed_modules if side == "candidate" else (),
                timeout=timeout * max(1, len(affected_by_side[side])),
                isolated=(isolate_candidate_build and side == "candidate"),
            )

    conditions["machine_at_end"] = machine_info()
    return {
        "scope": plan.scope_dict(),
        "conditions": conditions,
        "measurements": measurements,
        "summary": summary,
        "per_declaration": per_decl,
        "concurrent_memory": concurrent_mem,
        "units": {
            "wall_seconds": "wall clock of one compiler process (import, parse, elaborate, lint, write .olean)",
            "cpu_seconds": "user+system CPU time of that compiler process (os.wait4 rusage)",
            "heartbeats_raw": "exclusive command/linter allocation heartbeats; 1000 raw = 1 maxHeartbeats unit",
            "max_rss_kb": "peak resident set size of that compiler process",
            "peak_tree_pss_bytes": "peak Proportional Set Size across concurrent build process tree (excludes shared .olean double-counting)",
            "peak_cgroup_bytes": "peak cgroup working-set bytes (memory.current - inactive_file)",
        },
    }


def measure_candidate(
    original: Path | str,
    candidate: Path | str,
    output: Path | str,
    runner: EvalRunner,
    *,
    baseline_build_dir: Path | str | None = None,
    baseline_metrics: Path | str | Mapping[str, Any] | None = None,
    auto_full_baseline: bool = True,
    dep_build_paths: Sequence[Path | str] = (),
    libs: Sequence[str] | None = None,
    repeats: int = 3,
    timeout: float = 900.0,
    keep_artifacts: bool = False,
    only_modules: Sequence[str] | None = None,
    per_declaration: str = "affected",
    extra_lean_options: Mapping[str, str] | None = None,
    allow_module_changes: bool = False,
    allow_entailment: bool = False,
    compat_map: Mapping[str, str] = (),
    check_env: bool = True,
    concurrent_jobs: int | None = None,
    lock_path: Path | str | None = None,
    isolate_candidate_build: bool = False,
    log_fn: Callable[[str], None] | None = None,
) -> dict[str, Any]:
    """Validate and measure a candidate library edit, writing `output/measurement.json`."""
    if repeats < 1:
        raise ValueError("repeats must be >= 1")
    if per_declaration not in ("affected", "changed", "none"):
        raise ValueError(f"per_declaration must be 'affected', 'changed', or 'none', got {per_declaration!r}")

    orig = Path(original).resolve()
    cand = Path(candidate).resolve()
    out = Path(output).resolve()
    if out.exists() and any(out.iterdir()):
        raise ValueError(f"output directory must be new or empty: {out}")

    base_build = (
        Path(baseline_build_dir).resolve()
        if baseline_build_dir is not None
        else (orig / ".lake" / "build" / "lib" / "lean").resolve()
    )
    if not base_build.is_dir():
        raise FileNotFoundError(f"baseline build directory does not exist: {base_build}")

    dep_paths = discover_dependency_build_paths(orig, extra=dep_build_paths)
    started = time.monotonic()
    _log = log_fn or (lambda _msg: None)
    lock_wait = 0.0
    body: dict[str, Any] = {}

    try:
        with FileLock(lock_path) as waited:
            lock_wait = waited
            with EvalWorkspace(out, keep_artifacts=keep_artifacts) as ws:
                outcome = validate_candidate(
                    orig,
                    cand,
                    ws,
                    runner,
                    base_build=base_build,
                    dep_paths=dep_paths,
                    libs=libs,
                    only_modules=only_modules,
                    extra_lean_options=extra_lean_options,
                    allow_module_changes=allow_module_changes,
                    allow_entailment=allow_entailment,
                    compat_map=compat_map,
                    check_env=check_env,
                    isolate_candidate_build=isolate_candidate_build,
                    timeout=timeout,
                    log_fn=_log,
                )
                validity = outcome.verdict.to_dict()
                if outcome.verdict.is_valid:
                    body = measure_validated(
                        orig,
                        outcome,
                        runner,
                        repeats=repeats,
                        per_declaration=per_declaration,
                        concurrent_jobs=concurrent_jobs,
                        baseline_metrics=baseline_metrics,
                        auto_full_baseline=auto_full_baseline,
                        isolate_candidate_build=isolate_candidate_build,
                        timeout=timeout,
                        log_fn=_log,
                    )
                elif outcome.plan is not None:
                    body = {"scope": outcome.plan.scope_dict()}
    except Exception as exc:
        validity = {
            "status": "ERROR",
            "valid": None,
            "reasons": [f"{type(exc).__name__}: {exc}"],
            "codes": ["internal_error"],
            "findings": [{"stage": "internal", "code": "internal_error", "message": f"{type(exc).__name__}: {exc}"}],
            "candidate_build_ok": None,
            "statement_check": None,
        }

    result: dict[str, Any] = {
        "schema": 2,
        "kind": "library_compile_measurement",
        "original": str(orig),
        "candidate": str(cand),
        "measured_utc": utc_now_iso(),
        "validity": validity,
        "lock_wait_seconds": lock_wait,
        "tool_seconds": time.monotonic() - started,
        **body,
    }
    save_json(out / "measurement.json", result)
    return result


__all__ = [
    "AUTO_FULL_BASELINE_MAX_UNAFFECTED",
    "InvalidCandidate",
    "_copy_sources_without_lake",
    "_pass_stats",
    "_resolve_full_library_baseline",
    "_run_per_declaration",
    "compute_affected_modules",
    "compute_affected_slices",
    "measure_baseline",
    "measure_candidate",
    "measure_concurrent_build_memory",
    "measure_validated",
    "parse_compile_metrics",
    "parse_heartbeat_profile",
    "snapshot_candidate_sources",
    "summarize_passes",
]
