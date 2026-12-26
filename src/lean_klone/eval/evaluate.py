"""Unified library-improvement (`evaluate`) and cross-toolchain porting (`port`) drivers.

`evaluate_improvement` enforces a strict two-phase `Validate -> Measure` pipeline:
  - Phase A (`validate_candidate`): source/leak checks, isolated candidate build,
    kernel inspection + DefEq + optional entailment/dedup, persisted `EnvCheck`,
    optional `lake lint`, import-clash probe, and kernel `GateLeak` — accumulating
    all findings before any timing runs.
  - Phase B (`measure_validated` + static metrics): runs ONLY when Phase A returns
    `VALID`, producing full-library-normalized compile metrics, optional symmetric
    concurrent PSS/cgroup memory, per-declaration breakdowns, and static quality deltas.
"""

from __future__ import annotations

import json
from pathlib import Path
import time
from typing import Any, Callable, Collection, Mapping, Sequence

from .gate import read_jsonl
from .hygiene import diff_static_quality_metrics, scan_static_quality_metrics
from .measure import measure_validated
from .project import (
    discover_dependency_build_paths,
    discover_modules,
    save_json,
    utc_now_iso,
)
from .runner import EvalRunner, FileLock
from .semantic import resolve_kernel_equalities, run_env_check, run_inspector
from .validate import EvalWorkspace, validate_candidate


def evaluate_improvement(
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
    strict_api: bool = False,
    compat_map: Mapping[str, str] = (),
    repeats: int = 3,
    measure_scope: str = "affected",
    per_declaration: str = "affected",
    build_jobs: int = 1,
    concurrent_jobs: int | None = None,
    warning_as_error: bool = False,
    check_env: bool = True,
    check_lint: bool = False,
    check_independent_kernel: bool = False,
    paranoid_kernel_check: bool = False,
    clash_imports: Sequence[str] = (),
    hidden_jsonl: Path | str | None = None,
    extra_lean_options: Mapping[str, str] | None = None,
    keep_artifacts: bool = False,
    isolate_candidate_build: bool = False,
    timeout: float = 900.0,
    lock_path: Path | str | None = None,
    log_fn: Callable[[str], None] | None = None,
) -> dict[str, Any]:
    """Run strict `Validate -> Measure` library evaluation and write `output/evaluation.json`."""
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
    hidden_rows = read_jsonl(hidden_jsonl) if hidden_jsonl is not None else []
    extra_opts = dict(extra_lean_options or {})
    if warning_as_error:
        extra_opts["warningAsError"] = "true"

    started = time.monotonic()
    _log = log_fn or (lambda _msg: None)
    lock_wait = 0.0
    measured: dict[str, Any] = {}
    static_quality: dict[str, Any] | None = None
    verdict_dict: dict[str, Any]
    scope_dict: dict[str, Any] | None = None

    try:
        with FileLock(lock_path) as waited:
            lock_wait = waited
            with EvalWorkspace(out, keep_artifacts=keep_artifacts) as ws:
                # Phase A: Validate everything before running any timing pass.
                outcome = validate_candidate(
                    orig,
                    cand,
                    ws,
                    runner,
                    base_build=base_build,
                    dep_paths=dep_paths,
                    libs=libs,
                    extra_lean_options=extra_opts or None,
                    allow_module_changes=not strict_api,
                    allow_entailment=not strict_api,
                    compat_map=compat_map,
                    check_env=check_env,
                    check_lint=check_lint,
                    check_independent_kernel=check_independent_kernel,
                    paranoid_kernel_check=paranoid_kernel_check,
                    clash_imports=clash_imports,
                    hidden_rows=hidden_rows,
                    hidden_path=hidden_jsonl,
                    isolate_candidate_build=isolate_candidate_build,
                    build_jobs=build_jobs,
                    timeout=timeout,
                    log_fn=_log,
                )
                verdict_dict = outcome.verdict.to_dict()
                scope_dict = outcome.plan.scope_dict() if outcome.plan is not None else None

                # Phase B: Measure ONLY when Phase A is VALID.
                if outcome.verdict.is_valid:
                    measured = measure_validated(
                        orig,
                        outcome,
                        runner,
                        repeats=repeats,
                        measure_scope=measure_scope,
                        per_declaration=per_declaration,
                        concurrent_jobs=concurrent_jobs,
                        baseline_metrics=baseline_metrics,
                        auto_full_baseline=auto_full_baseline,
                        isolate_candidate_build=isolate_candidate_build,
                        timeout=timeout,
                        log_fn=_log,
                    )
                    if ws.cand_src.is_dir():
                        t_sq = time.monotonic()
                        _log("static quality: scanning original and candidate...")
                        orig_static = scan_static_quality_metrics(
                            orig,
                            libs=libs,
                            build_dir=base_build,
                            runner=runner,
                            dep_paths=dep_paths,
                            spans_out_dir=out / "static-spans" / "original",
                        )
                        cand_static = scan_static_quality_metrics(
                            ws.cand_src,
                            libs=libs,
                            build_dir=ws.cand_build,
                            runner=runner,
                            dep_paths=dep_paths,
                            spans_out_dir=out / "static-spans" / "candidate",
                        )
                        static_quality = diff_static_quality_metrics(orig_static, cand_static)
                        _log(f"static quality done in {time.monotonic() - t_sq:.1f}s")
    except Exception as exc:
        verdict_dict = {
            "status": "ERROR",
            "valid": None,
            "reasons": [f"{type(exc).__name__}: {exc}"],
            "codes": ["internal_error"],
            "findings": [{"stage": "internal", "code": "internal_error", "message": f"{type(exc).__name__}: {exc}"}],
            "candidate_build_ok": None,
            "statement_check": None,
        }

    entailment = (verdict_dict.get("statement_check") or {}).get("entailment")
    result: dict[str, Any] = {
        "schema": 2,
        "kind": "library_improvement_evaluation",
        "original": str(orig),
        "candidate": str(cand),
        "evaluated_utc": utc_now_iso(),
        "strict_api": strict_api,
        "validity": verdict_dict,
        "scope": measured.get("scope", scope_dict),
        "conditions": measured.get("conditions"),
        "compile_summary": measured.get("summary"),
        "measurements": measured.get("measurements"),
        "per_declaration": measured.get("per_declaration"),
        "concurrent_memory": measured.get("concurrent_memory"),
        "entailment": entailment,
        "env_check": verdict_dict.get("env_check"),
        "static_quality": static_quality,
        "hygiene": verdict_dict.get("hygiene", {}),
        "source_leak": verdict_dict.get("source_leak"),
        "kernel_leak": verdict_dict.get("kernel_leak"),
        "lock_wait_seconds": lock_wait,
        "tool_seconds": time.monotonic() - started,
    }
    save_json(out / "evaluation.json", result)
    return result


def evaluate_port(
    original: Path | str,
    candidate: Path | str,
    output: Path | str,
    orig_runner: EvalRunner,
    cand_runner: EvalRunner,
    *,
    original_build_dir: Path | str | None = None,
    candidate_build_dir: Path | str | None = None,
    target_reference_build_dir: Path | str | None = None,
    original_dep_paths: Sequence[Path | str] = (),
    candidate_dep_paths: Sequence[Path | str] = (),
    aliases_path: Path | str | None = None,
    libs: Sequence[str] | None = None,
    registered_implementations: Collection[str] = (),
    timeout: float = 900.0,
    lock_path: Path | str | None = None,
) -> dict[str, Any]:
    """Verify a cross-toolchain library port (version A -> version B) and write `port-verdict.json`."""
    orig = Path(original).resolve()
    cand = Path(candidate).resolve()
    out = Path(output).resolve()
    if out.exists() and any(out.iterdir()):
        raise ValueError(f"output directory must be new or empty: {out}")
    out.mkdir(parents=True, exist_ok=True)

    orig_build = (
        Path(original_build_dir).resolve()
        if original_build_dir is not None
        else (orig / ".lake" / "build" / "lib" / "lean").resolve()
    )
    cand_build = (
        Path(candidate_build_dir).resolve()
        if candidate_build_dir is not None
        else (cand / ".lake" / "build" / "lib" / "lean").resolve()
    )
    if not orig_build.is_dir():
        raise FileNotFoundError(f"original build directory does not exist: {orig_build}")
    if not cand_build.is_dir():
        raise FileNotFoundError(f"candidate build directory does not exist: {cand_build}")

    orig_deps = discover_dependency_build_paths(orig, extra=original_dep_paths)
    cand_deps = discover_dependency_build_paths(cand, extra=candidate_dep_paths)
    orig_modules = discover_modules(orig, libs=libs)[0]
    cand_modules = discover_modules(cand, libs=libs)[0]

    started = time.monotonic()
    with FileLock(lock_path):
        orig_export = run_inspector(
            orig_runner,
            orig,
            orig_build,
            orig_deps,
            out / "original-export.json",
            orig_modules,
            mode="export",
            timeout=timeout,
        )
        cand_export = run_inspector(
            cand_runner,
            cand,
            cand_build,
            cand_deps,
            out / "candidate-export.json",
            cand_modules,
            mode="export",
            timeout=timeout,
        )

        if aliases_path is not None:
            pairs = json.loads(Path(aliases_path).read_text(encoding="utf-8"))
        else:
            pairs = run_inspector(
                cand_runner,
                cand,
                cand_build,
                cand_deps,
                out / "deprecated-aliases.json",
                cand_modules,
                mode="aliases",
                timeout=timeout,
            )

        semantic = resolve_kernel_equalities(
            orig_export,
            cand_export,
            cand_runner,
            cand,
            cand_build,
            cand_deps,
            out / "defeq",
            pairs=pairs,
            preserve_public_names=False,
            registered_implementations=registered_implementations,
            timeout=timeout,
        )
        save_json(out / "semantic.json", semantic)

        env_check: dict[str, Any] | None = None
        if target_reference_build_dir is not None:
            ref_build = Path(target_reference_build_dir).resolve()
            orig_set = set(orig_modules)
            common_mods = [m for m in cand_modules if m in orig_set]
            added_mods = [m for m in cand_modules if m not in orig_set]
            env_check = run_env_check(
                cand_runner,
                cand,
                ref_build,
                cand_build,
                out / "env-check.json",
                common_mods,
                added_modules=added_mods,
                dep_paths=cand_deps,
                timeout=timeout,
            )

    reasons: list[str] = []
    if not orig_export.get("kernel_replay", {}).get("ok", False):
        reasons.append("original_kernel_replay_failed")
    if not semantic["ok"]:
        if semantic.get("changed_declarations"):
            reasons.append("statement_or_definition_changed")
        if "sorryAx" in semantic.get("forbidden_axioms", ()):
            reasons.append("sorry")
        if semantic.get("new_axioms") or semantic.get("axiom_type_mismatches") or (
            set(semantic.get("forbidden_axioms", ())) - {"sorryAx"}
        ):
            reasons.append("new_axiom")
        if semantic.get("missing_constants"):
            reasons.append("missing_constants")
        if semantic.get("shadowed_dependencies"):
            reasons.append("shadowed_dependency")
        if semantic.get("kernel_replay", {}).get("ok") is not True:
            reasons.append("kernel_replay_failed")
    if env_check is not None and not env_check["ok"]:
        reasons.append("invalid_environment_extension")

    valid = not reasons
    result = {
        "schema": 1,
        "kind": "library_port_evaluation",
        "original": str(orig),
        "candidate": str(cand),
        "original_toolchain": (
            (orig / "lean-toolchain").read_text(encoding="utf-8").strip()
            if (orig / "lean-toolchain").is_file()
            else None
        ),
        "candidate_toolchain": (
            (cand / "lean-toolchain").read_text(encoding="utf-8").strip()
            if (cand / "lean-toolchain").is_file()
            else None
        ),
        "evaluated_utc": utc_now_iso(),
        "status": "VALID" if valid else "INVALID",
        "valid": valid,
        "reasons": reasons,
        "trusted_aliases_count": len(pairs),
        "semantic": {
            "ok": semantic["ok"],
            "matched_declarations": semantic["matched_declarations"],
            "changed_declarations": semantic["changed_declarations"][:50],
            "new_axioms": semantic["new_axioms"],
            "forbidden_axioms": semantic["forbidden_axioms"],
            "missing_constants": semantic["missing_constants"],
            "shadowed_dependencies": semantic["shadowed_dependencies"],
            "kernel_replay": semantic["kernel_replay"],
            "kernel_defeq": semantic.get("kernel_defeq"),
        },
        "env_check": (
            {
                "ok": env_check["ok"],
                "invalid_extensions": env_check["invalid_extensions"][:50],
                "extension_changes": len(env_check["extension_changes"]),
            }
            if env_check is not None
            else None
        ),
        "tool_seconds": time.monotonic() - started,
    }
    save_json(out / "port-verdict.json", result)
    return result
