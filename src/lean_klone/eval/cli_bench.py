"""Benchmark runner and leak-check subcommand handlers for the `lean-eval` CLI."""

from __future__ import annotations

import argparse
from functools import partial
import json
from pathlib import Path
import sys
from typing import Any, Callable

from .bench import (
    get_task,
    grade_submission,
    load_manifest,
    prepare_agent_workspace,
    run_benchmark_task,
    summarize_leaderboard,
)
from .leak_check import audit_source_leaks, read_jsonl
from .project import save_json
from .runner import EvalRunner, InboxEvalRunner, LocalEvalRunner, resolve_lean_home


def _default_print_json(data: Any) -> None:
    print(json.dumps(data, indent=2, ensure_ascii=False))


def _default_make_runner(args: argparse.Namespace, project: Path) -> EvalRunner:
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


def _cmd_eval_bench_list(
    args: argparse.Namespace,
    *,
    print_json: Callable[[Any], None] = _default_print_json,
) -> int:
    tasks = load_manifest(args.manifest)
    print_json(
        [
            {
                "id": t.id,
                "kind": t.kind,
                "domain": t.domain,
                "toolchain": t.toolchain,
                "target_toolchain": t.target_toolchain,
                "repo_url": t.repo_url,
                "subdir": t.subdir,
                "baseline_commit": t.baseline_commit[:10],
                "reference_commit": t.reference_commit[:10] if t.reference_commit else None,
            }
            for t in tasks
        ]
    )
    return 0


def _cmd_eval_bench_prepare(
    args: argparse.Namespace,
    *,
    print_json: Callable[[Any], None] = _default_print_json,
) -> int:
    task = get_task(args.manifest, args.task_id)
    ws = prepare_agent_workspace(
        args.baseline,
        args.workspace,
        seed_lake=not args.no_seed_lake,
        prompt_text=task.prompt,
    )
    print_json({"task_id": task.id, "workspace": str(ws), "prompt_file": str(ws / ".eval-task-prompt.txt")})
    return 0


def _cmd_eval_bench_grade(
    args: argparse.Namespace,
    *,
    make_runner: Callable[[argparse.Namespace, Path], EvalRunner] = _default_make_runner,
    print_json: Callable[[Any], None] = _default_print_json,
) -> int:
    task = get_task(args.manifest, args.task_id)
    base = args.baseline.resolve()
    runner = make_runner(args, base)
    orig_runner = None
    if args.original_lean_home is not None:
        if args.inbox is not None:
            orig_runner = InboxEvalRunner(
                args.inbox,
                lean_home=args.original_lean_home,
                pin_cpu=not args.no_pin_cpu,
                cpu=args.cpu,
                verifier_cache_dir=args.verifier_cache,
            )
        else:
            orig_runner = LocalEvalRunner(
                lean_home=args.original_lean_home,
                pin_cpu=not args.no_pin_cpu,
                cpu=args.cpu,
                verifier_cache_dir=args.verifier_cache,
            )
    agent_meta = json.loads(args.agent_meta.read_text(encoding="utf-8")) if args.agent_meta else None
    rec = grade_submission(
        task,
        base,
        args.candidate,
        args.output,
        runner,
        agent_id=args.agent_id,
        agent_metadata=agent_meta,
        baseline_metrics=args.baseline_metrics,
        orig_runner=orig_runner,
        hidden_jsonl=args.hidden,
        isolate_candidate_build=args.isolated,
        lock_path=args.lock_file,
        timeout=args.timeout,
        log_fn=lambda m: print(m, file=sys.stderr, flush=True),
    )
    print_json(rec)
    return {"VALID": 0, "INVALID": 1}.get(rec["status"], 2)


def _cmd_eval_bench_run(
    args: argparse.Namespace,
    *,
    make_runner: Callable[[argparse.Namespace, Path], EvalRunner] = _default_make_runner,
    print_json: Callable[[Any], None] = _default_print_json,
) -> int:
    task = get_task(args.manifest, args.task_id)
    base = args.baseline.resolve()
    runner = make_runner(args, base)
    rec = run_benchmark_task(
        task,
        base,
        args.output,
        args.agent_cmd,
        runner,
        agent_id=args.agent_id,
        inbox=args.inbox,
        lean_home=args.lean_home,
        isolate_agent=args.isolate_agent,
        isolate_candidate_build=args.isolated,
        agent_timeout=args.agent_timeout,
        baseline_metrics=args.baseline_metrics,
        hidden_jsonl=args.hidden,
        lock_path=args.lock_file,
        eval_timeout=args.timeout,
        log_fn=lambda m: print(m, file=sys.stderr, flush=True),
    )
    print_json(rec)
    return {"VALID": 0, "INVALID": 1}.get(rec["status"], 2)


def _cmd_eval_bench_report(
    args: argparse.Namespace,
    *,
    print_json: Callable[[Any], None] = _default_print_json,
) -> int:
    rep = summarize_leaderboard(args.results_dir)
    if args.output is not None:
        save_json(args.output, rep)
    if args.markdown:
        print(rep["markdown_table"])
    else:
        print_json(rep)
    return 0


def _cmd_eval_leak_check(
    args: argparse.Namespace,
    *,
    print_json: Callable[[Any], None] = _default_print_json,
) -> int:
    rows = read_jsonl(args.hidden)
    result = audit_source_leaks(
        args.workspace,
        rows,
        inventories=args.inventory,
        hidden_path=args.hidden,
    )
    if args.output is not None:
        save_json(args.output, result)
    print_json(result)
    return 0 if result["ok"] else 1


def register_bench_and_leak_subparsers(
    eval_sub: argparse._SubParsersAction[argparse.ArgumentParser],
    add_runner_args: Callable[[argparse.ArgumentParser], None],
    make_runner: Callable[[argparse.Namespace, Path], EvalRunner] = _default_make_runner,
    print_json: Callable[[Any], None] = _default_print_json,
) -> None:
    """Register `leak-check` and `bench` subcommands on the `lean-eval` parser."""
    p_leak = eval_sub.add_parser(
        "leak-check",
        help="Audit a workspace for .git metadata, escaping symlinks, and hidden-theorem lexical/kernel overlap.",
    )
    p_leak.add_argument("workspace", type=Path)
    p_leak.add_argument("hidden", type=Path)
    p_leak.add_argument("--inventory", type=Path, action="append", default=[])
    p_leak.add_argument("--output", type=Path)
    p_leak.set_defaults(func=partial(_cmd_eval_leak_check, print_json=print_json))

    p_bench = eval_sub.add_parser(
        "bench",
        help="Prepare workspaces, run agents, grade submissions, and build multi-axis benchmark reports.",
    )
    bench_sub = p_bench.add_subparsers(dest="bench_cmd", required=True)

    pb_list = bench_sub.add_parser("list", help="List tasks defined in a benchmark manifest JSON.")
    pb_list.add_argument("manifest", type=Path)
    pb_list.set_defaults(func=partial(_cmd_eval_bench_list, print_json=print_json))

    pb_prep = bench_sub.add_parser("prepare", help="Create a .git-stripped, .lake-seeded workspace for an agent.")
    pb_prep.add_argument("manifest", type=Path)
    pb_prep.add_argument("task_id")
    pb_prep.add_argument("baseline", type=Path)
    pb_prep.add_argument("workspace", type=Path)
    pb_prep.add_argument("--no-seed-lake", action="store_true")
    pb_prep.set_defaults(func=partial(_cmd_eval_bench_prepare, print_json=print_json))

    pb_grade = bench_sub.add_parser("grade", help="Grade a candidate workspace and write bench-record.json.")
    pb_grade.add_argument("manifest", type=Path)
    pb_grade.add_argument("task_id")
    pb_grade.add_argument("baseline", type=Path)
    pb_grade.add_argument("candidate", type=Path)
    pb_grade.add_argument("output", type=Path)
    pb_grade.add_argument("--agent-id", default="unknown")
    pb_grade.add_argument("--agent-meta", type=Path, help="Optional JSON file with agent wall time / token / cost metadata.")
    pb_grade.add_argument("--baseline-metrics", type=Path)
    pb_grade.add_argument("--original-lean-home", type=Path, help="Original toolchain root (for port tasks).")
    pb_grade.add_argument("--hidden", type=Path)
    pb_grade.add_argument("--timeout", type=float, default=900.0)
    add_runner_args(pb_grade)
    pb_grade.set_defaults(func=partial(_cmd_eval_bench_grade, make_runner=make_runner, print_json=print_json))

    pb_run = bench_sub.add_parser("run", help="Prepare workspace, execute an agent command, and grade it.")
    pb_run.add_argument("manifest", type=Path)
    pb_run.add_argument("task_id")
    pb_run.add_argument("baseline", type=Path)
    pb_run.add_argument("output", type=Path)
    pb_run.add_argument("--agent-cmd", required=True, help="Command template supporting {workspace}, {prompt_file}, {usage_file}.")
    pb_run.add_argument("--agent-id", default="agent")
    pb_run.add_argument("--isolate-agent", action="store_true", help="Run the agent command itself inside `inbox --isolated`.")
    pb_run.add_argument("--agent-timeout", type=float, help="Optional wall-time cap for the agent process.")
    pb_run.add_argument("--baseline-metrics", type=Path)
    pb_run.add_argument("--hidden", type=Path)
    pb_run.add_argument("--timeout", type=float, default=900.0)
    add_runner_args(pb_run)
    pb_run.set_defaults(func=partial(_cmd_eval_bench_run, make_runner=make_runner, print_json=print_json))

    pb_rep = bench_sub.add_parser("report", help="Aggregate bench-record.json files into a multi-axis table.")
    pb_rep.add_argument("results_dir", type=Path)
    pb_rep.add_argument("--output", type=Path)
    pb_rep.add_argument("--markdown", action="store_true")
    pb_rep.set_defaults(func=partial(_cmd_eval_bench_report, print_json=print_json))


__all__ = [
    "_cmd_eval_bench_grade",
    "_cmd_eval_bench_list",
    "_cmd_eval_bench_prepare",
    "_cmd_eval_bench_report",
    "_cmd_eval_bench_run",
    "_cmd_eval_leak_check",
    "register_bench_and_leak_subparsers",
]
