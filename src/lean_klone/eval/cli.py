"""Standalone CLI entrypoint for `lean-eval` (Lean 4 library verification and measurement)."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any, Sequence

from .cli_bench import register_bench_and_leak_subparsers
from .evaluate import evaluate_improvement, evaluate_port
from .gate import gate_maintainer
from .measure import measure_baseline, measure_candidate
from .project import discover_dependency_build_paths, discover_modules, save_json
from .runner import EvalRunner, InboxEvalRunner, LocalEvalRunner, resolve_lean_home
from .semantic import compare, resolve_kernel_equalities, run_env_check, run_inspector


def _print_json(data: Any) -> None:
    print(json.dumps(data, indent=2, ensure_ascii=False))


def _add_runner_args(sp: argparse.ArgumentParser) -> None:
    sp.add_argument("--lean-home", type=Path, help="Lean toolchain root containing bin/lean.")
    sp.add_argument("--inbox", type=Path, help="Path to the Apptainer inbox wrapper script for containerized execution.")
    sp.add_argument(
        "--isolated",
        action="store_true",
        help="Run candidate builds inside `inbox --isolated` (network-off container).",
    )
    sp.add_argument("--no-pin-cpu", action="store_true", help="Disable single-CPU taskset pinning.")
    sp.add_argument("--cpu", type=int, help="Pin execution to a specific CPU core index.")
    sp.add_argument("--lock-file", type=Path, help="Optional flock path to serialize eval runs on a shared node.")
    sp.add_argument("--verifier-cache", type=Path, help="Cache directory for compiled lean-eval-verifier binaries.")
    sp.add_argument("--lib", action="append", help="Explicit library root name (or SRC_DIR:ROOT); repeatable.")
    sp.add_argument(
        "--dep-lib",
        action="append",
        type=Path,
        default=[],
        help="Additional prebuilt dependency .olean directory (repeatable).",
    )


def _make_runner(args: argparse.Namespace, project: Path) -> EvalRunner:
    pin_cpu = not getattr(args, "no_pin_cpu", False)
    cpu = getattr(args, "cpu", None)
    inbox = getattr(args, "inbox", None)
    lean_home = getattr(args, "lean_home", None)
    verifier_cache = getattr(args, "verifier_cache", None)
    if inbox is not None:
        home = resolve_lean_home(project, lean_home)
        return InboxEvalRunner(
            inbox,
            lean_home=home,
            pin_cpu=pin_cpu,
            cpu=cpu,
            verifier_cache_dir=verifier_cache,
        )
    return LocalEvalRunner(
        lean_home=lean_home,
        pin_cpu=pin_cpu,
        cpu=cpu,
        verifier_cache_dir=verifier_cache,
    )


def _parse_lean_opts(items: list[str] | None) -> dict[str, str]:
    opts: dict[str, str] = {}
    for item in items or ():
        if "=" not in item:
            raise ValueError(f"--lean-opt must be KEY=VALUE, got {item!r}")
        k, v = item.split("=", 1)
        if not k.strip():
            raise ValueError(f"--lean-opt key cannot be empty: {item!r}")
        opts[k.strip()] = v.strip()
    return opts


def _cmd_eval_inspect(args: argparse.Namespace) -> int:
    proj = args.project.resolve()
    runner = _make_runner(args, proj)
    build_dir = (args.build_dir or (proj / ".lake" / "build" / "lib" / "lean")).resolve()
    dep_paths = discover_dependency_build_paths(proj, extra=args.dep_lib)
    modules = list(args.module) if args.module else discover_modules(proj, libs=args.lib)[0]
    data = run_inspector(
        runner,
        proj,
        build_dir,
        dep_paths,
        args.output,
        modules,
        mode=args.mode,
        timeout=args.timeout,
    )
    summary = {
        "mode": args.mode,
        "output": str(args.output.resolve()),
        "modules": len(modules),
    }
    if args.mode == "export":
        summary.update(
            {
                "declarations": len(data.get("declarations", ())),
                "axioms": data.get("axioms", []),
                "missing_constants": data.get("missing_constants", []),
                "kernel_replay": data.get("kernel_replay"),
            }
        )
    _print_json(summary)
    return 0


def _cmd_eval_verify(args: argparse.Namespace) -> int:
    original = json.loads(args.original_export.read_text(encoding="utf-8"))
    current = json.loads(args.candidate_export.read_text(encoding="utf-8"))
    pairs = json.loads(args.aliases.read_text(encoding="utf-8")) if args.aliases else []

    registered = tuple(args.registered_impl or ())
    if args.defeq_project is not None:
        proj = args.defeq_project.resolve()
        runner = _make_runner(args, proj)
        build_dir = (args.defeq_build_dir or (proj / ".lake" / "build" / "lib" / "lean")).resolve()
        dep_paths = discover_dependency_build_paths(proj, extra=args.dep_lib)
        out_dir = (args.output.parent if args.output else Path.cwd() / ".eval-defeq").resolve()
        result = resolve_kernel_equalities(
            original,
            current,
            runner,
            proj,
            build_dir,
            dep_paths,
            out_dir,
            pairs=pairs,
            preserve_public_names=not args.allow_generated_public_drops,
            registered_implementations=registered,
            timeout=args.timeout,
        )
    else:
        result = compare(
            original,
            current,
            pairs,
            registered_implementations=registered,
        )

    if args.output is not None:
        save_json(args.output, result)
    _print_json(result)
    return 0 if result["ok"] else 1


def _cmd_eval_env_check(args: argparse.Namespace) -> int:
    proj = args.project.resolve()
    runner = _make_runner(args, proj)
    dep_paths = discover_dependency_build_paths(proj, extra=args.dep_lib)
    modules = list(args.module) if args.module else discover_modules(proj, libs=args.lib)[0]
    result = run_env_check(
        runner,
        proj,
        args.reference_build_dir,
        args.candidate_build_dir,
        args.output,
        modules,
        dep_paths=dep_paths,
        timeout=args.timeout,
    )
    _print_json(
        {
            "ok": result["ok"],
            "invalid_extensions": len(result.get("invalid_extensions", ())),
            "extension_changes": len(result.get("extension_changes", ())),
            "inventory": len(result.get("inventory", ())),
            "output": str(args.output.resolve()),
        }
    )
    return 0 if result["ok"] else 1


def _cmd_eval_baseline(args: argparse.Namespace) -> int:
    proj = args.project.resolve()
    runner = _make_runner(args, proj)
    result = measure_baseline(
        proj,
        args.output,
        runner,
        build_dir=args.build_dir,
        dep_build_paths=args.dep_lib,
        libs=args.lib,
        repeats=args.repeats,
        extra_lean_options=_parse_lean_opts(args.lean_opt),
        timeout=args.timeout,
        lock_path=args.lock_file,
        log_fn=lambda m: print(m, file=sys.stderr, flush=True),
    )
    _print_json(
        {
            "module_count": result["module_count"],
            "totals": result["totals"],
            "baseline_metrics": str(args.output.resolve() / "baseline-metrics.json"),
        }
    )
    return 0


def _cmd_eval_measure(args: argparse.Namespace) -> int:
    orig = args.original.resolve()
    runner = _make_runner(args, orig)
    compat_map = json.loads(args.compat_map.read_text(encoding="utf-8")) if args.compat_map else {}
    result = measure_candidate(
        orig,
        args.candidate,
        args.output,
        runner,
        baseline_build_dir=args.baseline_build_dir,
        baseline_metrics=args.baseline_metrics,
        auto_full_baseline=not args.no_auto_full_baseline,
        dep_build_paths=args.dep_lib,
        libs=args.lib,
        repeats=args.repeats,
        timeout=args.timeout,
        keep_artifacts=args.keep_artifacts,
        only_modules=args.only_module,
        per_declaration=args.per_declaration,
        extra_lean_options=_parse_lean_opts(args.lean_opt),
        allow_module_changes=args.allow_module_changes,
        allow_entailment=args.allow_entailment,
        compat_map=compat_map,
        concurrent_jobs=args.concurrent_jobs,
        lock_path=args.lock_file,
        isolate_candidate_build=args.isolated,
        log_fn=lambda m: print(m, file=sys.stderr, flush=True),
    )
    _print_json(
        {
            "validity": result["validity"],
            "summary": result.get("summary"),
            "concurrent_memory": result.get("concurrent_memory"),
            "measurement": str(args.output.resolve() / "measurement.json"),
        }
    )
    return {"VALID": 0, "INVALID": 1}.get(result["validity"]["status"], 2)


def _cmd_eval_evaluate(args: argparse.Namespace) -> int:
    orig = args.original.resolve()
    runner = _make_runner(args, orig)
    compat_map = json.loads(args.compat_map.read_text(encoding="utf-8")) if args.compat_map else {}
    result = evaluate_improvement(
        orig,
        args.candidate,
        args.output,
        runner,
        baseline_build_dir=args.baseline_build_dir,
        baseline_metrics=args.baseline_metrics,
        auto_full_baseline=not args.no_auto_full_baseline,
        dep_build_paths=args.dep_lib,
        libs=args.lib,
        strict_api=args.strict_api,
        compat_map=compat_map,
        repeats=args.repeats,
        measure_scope=args.measure_scope,
        per_declaration=args.per_declaration,
        build_jobs=args.build_jobs,
        concurrent_jobs=args.concurrent_jobs,
        warning_as_error=args.warning_as_error,
        check_env=not args.no_env_check,
        check_lint=args.check_lint,
        check_independent_kernel=args.independent_check,
        paranoid_kernel_check=args.paranoid,
        clash_imports=args.clash_import or (),
        hidden_jsonl=args.hidden,
        extra_lean_options=_parse_lean_opts(args.lean_opt),
        keep_artifacts=args.keep_artifacts,
        isolate_candidate_build=args.isolated,
        timeout=args.timeout,
        lock_path=args.lock_file,
        log_fn=lambda m: print(m, file=sys.stderr, flush=True),
    )
    _print_json(
        {
            "validity": result["validity"],
            "compile_summary": result.get("compile_summary"),
            "concurrent_memory": result.get("concurrent_memory"),
            "entailment": result.get("entailment"),
            "env_check": (
                {
                    "ok": result["env_check"]["ok"],
                    "invalid_extensions": len(result["env_check"].get("invalid_extensions", ())),
                    "extension_changes": result["env_check"].get(
                        "extension_changes_count",
                        len(result["env_check"].get("extension_changes", ())),
                    ),
                }
                if result.get("env_check") is not None
                else None
            ),
            "static_quality": (result.get("static_quality") or {}).get("delta"),
            "evaluation": str(args.output.resolve() / "evaluation.json"),
        }
    )
    return {"VALID": 0, "INVALID": 1}.get(result["validity"]["status"], 2)


def _cmd_eval_port(args: argparse.Namespace) -> int:
    orig = args.original.resolve()
    cand = args.candidate.resolve()
    pin_cpu = not args.no_pin_cpu
    if args.inbox is not None:
        orig_home = resolve_lean_home(orig, args.original_lean_home)
        cand_home = resolve_lean_home(cand, args.lean_home)
        orig_runner: EvalRunner = InboxEvalRunner(
            args.inbox,
            lean_home=orig_home,
            pin_cpu=pin_cpu,
            cpu=args.cpu,
            verifier_cache_dir=args.verifier_cache,
        )
        cand_runner: EvalRunner = InboxEvalRunner(
            args.inbox,
            lean_home=cand_home,
            pin_cpu=pin_cpu,
            cpu=args.cpu,
            verifier_cache_dir=args.verifier_cache,
        )
    else:
        orig_runner = LocalEvalRunner(
            lean_home=args.original_lean_home,
            pin_cpu=pin_cpu,
            cpu=args.cpu,
            verifier_cache_dir=args.verifier_cache,
        )
        cand_runner = LocalEvalRunner(
            lean_home=args.lean_home,
            pin_cpu=pin_cpu,
            cpu=args.cpu,
            verifier_cache_dir=args.verifier_cache,
        )
    result = evaluate_port(
        orig,
        cand,
        args.output,
        orig_runner,
        cand_runner,
        original_build_dir=args.original_build_dir,
        candidate_build_dir=args.candidate_build_dir,
        target_reference_build_dir=args.target_reference_build_dir,
        original_dep_paths=args.original_dep_lib,
        candidate_dep_paths=args.dep_lib,
        aliases_path=args.aliases,
        libs=args.lib,
        registered_implementations=tuple(args.registered_impl or ()),
        timeout=args.timeout,
        lock_path=args.lock_file,
    )
    _print_json(result)
    return {"VALID": 0, "INVALID": 1}.get(result["status"], 2)


def _cmd_eval_gate(args: argparse.Namespace) -> int:
    base = args.baseline.resolve()
    runner = _make_runner(args, base)
    result = gate_maintainer(
        base,
        args.candidate,
        args.output,
        runner,
        reference_export=args.reference_export,
        hidden_jsonl=args.hidden,
        seed_lake_dir=args.seed_lake,
        dep_build_paths=args.dep_lib,
        libs=args.lib,
        allow_defeq=args.allow_defeq,
        isolate_candidate_build=args.isolated,
        timeout=args.timeout,
        lock_path=args.lock_file,
    )
    _print_json(
        {
            "verdict": result["verdict"],
            "reasons": result["reasons"],
            "error": result.get("error"),
            "wall_seconds": result["wall_seconds"],
            "verdict_path": str(args.output.resolve() / "verdict.json"),
        }
    )
    return {"ACCEPT": 0, "REJECT": 1}.get(result["verdict"], 2)


def _register_eval_commands(eval_sub: argparse._SubParsersAction[argparse.ArgumentParser]) -> None:
    """Register all library evaluation subcommands onto `eval_sub`."""

    # baseline
    p_base = eval_sub.add_parser(
        "baseline",
        help="Measure full-library per-module compile baseline once and write baseline-metrics.json.",
    )
    p_base.add_argument("project", type=Path, help="Built baseline Lean 4 project directory.")
    p_base.add_argument("output", type=Path, help="New/empty output directory for baseline-metrics.json.")
    p_base.add_argument("--build-dir", type=Path)
    p_base.add_argument("--repeats", type=int, default=1)
    p_base.add_argument("--lean-opt", action="append")
    p_base.add_argument("--timeout", type=float, default=900.0)
    _add_runner_args(p_base)
    p_base.set_defaults(func=_cmd_eval_baseline)

    # inspect
    p_ins = eval_sub.add_parser(
        "inspect",
        help="Run compiled `lean-eval-verifier inspect` (loadExts=false) to export kernel types, axioms, and replay.",
    )
    p_ins.add_argument("project", type=Path, help="Lean 4 project directory.")
    p_ins.add_argument("output", type=Path, help="Output JSON file path.")
    p_ins.add_argument(
        "--mode",
        choices=("export", "aliases", "alias_inventory", "classify", "original_component"),
        default="export",
    )
    p_ins.add_argument("--build-dir", type=Path)
    p_ins.add_argument("--module", action="append")
    p_ins.add_argument("--timeout", type=float, default=900.0)
    _add_runner_args(p_ins)
    p_ins.set_defaults(func=_cmd_eval_inspect)

    # verify
    p_ver = eval_sub.add_parser(
        "verify",
        help="Compare two kernel exports (types, computational values, axioms, replay, optional DefEq).",
    )
    p_ver.add_argument("original_export", type=Path)
    p_ver.add_argument("candidate_export", type=Path)
    p_ver.add_argument("--aliases", type=Path)
    p_ver.add_argument("--defeq-project", type=Path)
    p_ver.add_argument("--defeq-build-dir", type=Path)
    p_ver.add_argument("--allow-generated-public-drops", action="store_true")
    p_ver.add_argument("--registered-impl", action="append")
    p_ver.add_argument("--output", type=Path)
    p_ver.add_argument("--timeout", type=float, default=900.0)
    _add_runner_args(p_ver)
    p_ver.set_defaults(func=_cmd_eval_verify)

    # env-check
    p_env = eval_sub.add_parser(
        "env-check",
        help="Compare persisted Lean environment extensions and compiled macros without candidate initialization.",
    )
    p_env.add_argument("project", type=Path)
    p_env.add_argument("reference_build_dir", type=Path)
    p_env.add_argument("candidate_build_dir", type=Path)
    p_env.add_argument("output", type=Path)
    p_env.add_argument("--module", action="append")
    p_env.add_argument("--timeout", type=float, default=900.0)
    _add_runner_args(p_env)
    p_env.set_defaults(func=_cmd_eval_env_check)

    # measure
    p_meas = eval_sub.add_parser(
        "measure",
        help="Validate a candidate library edit and measure affected modules with full-library baseline normalization.",
    )
    p_meas.add_argument("original", type=Path)
    p_meas.add_argument("candidate", type=Path)
    p_meas.add_argument("output", type=Path)
    p_meas.add_argument("--baseline-build-dir", type=Path)
    p_meas.add_argument("--baseline-metrics", type=Path, help="Precomputed baseline-metrics.json from `lean-eval baseline`.")
    p_meas.add_argument("--no-auto-full-baseline", action="store_true")
    p_meas.add_argument("--repeats", type=int, default=3)
    p_meas.add_argument("--timeout", type=float, default=900.0)
    p_meas.add_argument("--keep-artifacts", action="store_true")
    p_meas.add_argument("--only-module", action="append")
    p_meas.add_argument("--per-declaration", choices=("affected", "changed", "none"), default="affected")
    p_meas.add_argument("--lean-opt", action="append")
    p_meas.add_argument("--allow-module-changes", action="store_true")
    p_meas.add_argument("--allow-entailment", action="store_true")
    p_meas.add_argument("--compat-map", type=Path)
    p_meas.add_argument("--concurrent-jobs", type=int)
    _add_runner_args(p_meas)
    p_meas.set_defaults(func=_cmd_eval_measure)

    # evaluate
    p_ev = eval_sub.add_parser(
        "evaluate",
        help="Strict Validate -> Measure library evaluation (soundness + entailment + EnvCheck + compile/PSS + static metrics).",
    )
    p_ev.add_argument("original", type=Path)
    p_ev.add_argument("candidate", type=Path)
    p_ev.add_argument("output", type=Path)
    p_ev.add_argument("--baseline-build-dir", type=Path)
    p_ev.add_argument("--baseline-metrics", type=Path, help="Precomputed baseline-metrics.json from `lean-eval baseline`.")
    p_ev.add_argument("--no-auto-full-baseline", action="store_true")
    p_ev.add_argument("--strict-api", action="store_true")
    p_ev.add_argument("--compat-map", type=Path)
    p_ev.add_argument("--repeats", type=int, default=3)
    p_ev.add_argument("--measure-scope", choices=("affected", "changed"), default="affected")
    p_ev.add_argument("--build-jobs", type=int, default=1, help="Parallel worker count for unmeasured Phase A validity build.")
    p_ev.add_argument("--per-declaration", choices=("affected", "changed", "none"), default="affected")
    p_ev.add_argument("--concurrent-jobs", type=int)
    p_ev.add_argument("--warning-as-error", action="store_true")
    p_ev.add_argument("--no-env-check", action="store_true", help="Skip persisted environment extension audit.")
    p_ev.add_argument("--check-lint", action="store_true")
    p_ev.add_argument(
        "--independent-check",
        action="store_true",
        help="Also run Lean 4.35+'s built-in `lake check` during Phase A validation.",
    )
    p_ev.add_argument(
        "--paranoid",
        action="store_true",
        help="Pass `--paranoid` to `lake check` (independent kernels such as nanoda).",
    )
    p_ev.add_argument("--clash-import", action="append")
    p_ev.add_argument("--hidden", type=Path)
    p_ev.add_argument("--lean-opt", action="append")
    p_ev.add_argument("--keep-artifacts", action="store_true")
    p_ev.add_argument("--timeout", type=float, default=900.0)
    _add_runner_args(p_ev)
    p_ev.set_defaults(func=_cmd_eval_evaluate)

    # port
    p_port = eval_sub.add_parser(
        "port",
        help="Verify a cross-toolchain Lean/Mathlib library port using deprecated aliases, DefEq, and optional EnvCheck.",
    )
    p_port.add_argument("original", type=Path)
    p_port.add_argument("candidate", type=Path)
    p_port.add_argument("output", type=Path)
    p_port.add_argument("--original-lean-home", type=Path)
    p_port.add_argument("--original-build-dir", type=Path)
    p_port.add_argument("--candidate-build-dir", type=Path)
    p_port.add_argument("--target-reference-build-dir", type=Path)
    p_port.add_argument("--original-dep-lib", action="append", type=Path, default=[])
    p_port.add_argument("--aliases", type=Path)
    p_port.add_argument("--registered-impl", action="append")
    p_port.add_argument("--timeout", type=float, default=900.0)
    _add_runner_args(p_port)
    p_port.set_defaults(func=_cmd_eval_port)

    # gate
    p_gate = eval_sub.add_parser(
        "gate",
        help="Gate a maintainer library edit (API preservation, zero sorry/new axioms, optional hidden-set alpha-leak check).",
    )
    p_gate.add_argument("baseline", type=Path)
    p_gate.add_argument("candidate", type=Path)
    p_gate.add_argument("output", type=Path)
    p_gate.add_argument("--reference-export", type=Path)
    p_gate.add_argument("--hidden", type=Path)
    p_gate.add_argument("--seed-lake", type=Path)
    p_gate.add_argument("--allow-defeq", action="store_true")
    p_gate.add_argument("--timeout", type=float, default=3600.0)
    _add_runner_args(p_gate)
    p_gate.set_defaults(func=_cmd_eval_gate)

    register_bench_and_leak_subparsers(eval_sub, _add_runner_args, _make_runner, _print_json)


def register_eval_subparser(sub: argparse._SubParsersAction[argparse.ArgumentParser]) -> None:
    """Register the `lean-klone eval` subcommand group."""
    p_eval = sub.add_parser(
        "eval",
        help="Verify and measure Lean 4 library refactoring, speedup, and maintenance tasks.",
    )
    eval_sub = p_eval.add_subparsers(dest="eval_cmd", required=True)
    _register_eval_commands(eval_sub)


def build_parser() -> argparse.ArgumentParser:
    """Build a standalone argument parser for `python -m lean_klone.eval`."""
    parser = argparse.ArgumentParser(
        prog="lean-klone eval",
        description="Verify and measure Lean 4 library refactoring, speedup, and maintenance tasks.",
    )
    eval_sub = parser.add_subparsers(dest="eval_cmd", required=True)
    _register_eval_commands(eval_sub)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    """Parse CLI arguments and dispatch the selected `eval` subcommand."""
    parser = build_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    return int(args.func(args))


__all__ = ["build_parser", "main", "register_eval_subparser"]
