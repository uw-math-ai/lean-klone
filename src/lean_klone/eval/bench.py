"""Apptainer-ready benchmark harness and multi-axis reporter for general Lean 4 tasks.

Coordinates three concrete, zero-LLM-judge task types over real Lean repositories:
  - `evaluate`: open-ended library improvement (`evaluate_improvement`)
  - `port`: cross-toolchain / Mathlib porting (`evaluate_port`)
  - `gate`: maintainer API prep ahead of held-out theorems (`gate_maintainer`)

Design principles:
  - Clean workspace staging: strips `.git`, rejects escaping symlinks, seeds `.lake`
    with read-only `.lake/packages` symlinks so agents get fast warm builds.
  - Measure agent cost (wall seconds, optional tokens/USD) rather than imposing
    arbitrary hard caps; keep agent execution strictly separate from grading.
  - Multi-axis reporting: reports validity pass rate and raw per-axis deltas
    (full-library heartbeats, binders dropped, duplicates removed, concurrent PSS,
    wall/cost) without an arbitrary weighted composite score.
"""

from __future__ import annotations

import contextlib
from dataclasses import dataclass, field
import difflib
import json
import math
import os
from pathlib import Path
import shlex
import shutil
import signal
import subprocess
import time
from typing import Any, Mapping, Sequence

from .evaluate import evaluate_improvement, evaluate_port
from .gate import gate_maintainer, seed_lake_cache
from .project import save_json, source_hashes, utc_now_iso
from .runner import EvalRunner, InboxEvalRunner, LocalEvalRunner


@dataclass(frozen=True)
class BenchTask:
    """One pinned, verifiable benchmark task in a manifest JSON."""

    id: str
    kind: str  # "evaluate" | "port" | "gate"
    repo_url: str
    baseline_commit: str
    toolchain: str
    prompt: str
    subdir: str = ""
    reference_commit: str | None = None
    target_toolchain: str | None = None
    domain: str = ""
    description: str = ""
    eval_options: dict[str, Any] = field(default_factory=dict)

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> BenchTask:
        kind = str(data["kind"])
        if kind not in ("evaluate", "port", "gate"):
            raise ValueError(f"Unsupported benchmark task kind {kind!r} for task {data.get('id')!r}")
        return cls(
            id=str(data["id"]),
            kind=kind,
            repo_url=str(data["repo_url"]),
            baseline_commit=str(data["baseline_commit"]),
            toolchain=str(data["toolchain"]),
            prompt=str(data["prompt"]),
            subdir=str(data.get("subdir", "")),
            reference_commit=str(data["reference_commit"]) if data.get("reference_commit") else None,
            target_toolchain=str(data["target_toolchain"]) if data.get("target_toolchain") else None,
            domain=str(data.get("domain", "")),
            description=str(data.get("description", "")),
            eval_options=dict(data.get("eval_options") or {}),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "kind": self.kind,
            "domain": self.domain,
            "description": self.description,
            "repo_url": self.repo_url,
            "subdir": self.subdir,
            "baseline_commit": self.baseline_commit,
            "reference_commit": self.reference_commit,
            "toolchain": self.toolchain,
            "target_toolchain": self.target_toolchain,
            "prompt": self.prompt,
            "eval_options": self.eval_options,
        }


def load_manifest(path: Path | str) -> list[BenchTask]:
    """Load and validate all `BenchTask` entries from a JSON manifest file."""
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rows = raw.get("tasks") if isinstance(raw, dict) else raw
    if not isinstance(rows, list):
        raise ValueError(f"Invalid manifest format in {path}: expected object with 'tasks' list")
    tasks = [BenchTask.from_dict(item) for item in rows]
    seen: set[str] = set()
    for t in tasks:
        if t.id in seen:
            raise ValueError(f"Duplicate task id in manifest: {t.id!r}")
        seen.add(t.id)
    return tasks


def get_task(manifest_path: Path | str, task_id: str) -> BenchTask:
    for task in load_manifest(manifest_path):
        if task.id == task_id:
            return task
    raise KeyError(f"Task {task_id!r} not found in {manifest_path}")


def prepare_agent_workspace(
    baseline_project: Path | str,
    destination: Path | str,
    *,
    seed_lake: bool = True,
    prompt_text: str | None = None,
) -> Path:
    """Create a clean, `.git`-free, `.lake`-seeded working copy for an agent.

    Rejects escaping symlinks, strips `.git` history so agents cannot inspect
    upstream/future commits, and symlinks `.lake/packages` read-only while
    reflink-copying `.lake/build`.
    """
    src = Path(baseline_project).resolve()
    dst = Path(destination).resolve()
    if dst.exists() and any(dst.iterdir()):
        raise ValueError(f"agent workspace destination must be new or empty: {dst}")
    dst.mkdir(parents=True, exist_ok=True)

    for path in sorted(src.rglob("*")):
        rel = path.relative_to(src)
        if ".git" in rel.parts or ".lake" in rel.parts:
            continue
        if path.is_symlink():
            if not path.resolve().is_relative_to(src):
                continue
            target = dst / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path.resolve(), target)
            continue
        target = dst / rel
        if path.is_dir():
            target.mkdir(parents=True, exist_ok=True)
        elif path.is_file():
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)

    if seed_lake and (src / ".lake").is_dir():
        seed_lake_cache(src / ".lake", dst)

    if prompt_text is not None:
        (dst / ".eval-task-prompt.txt").write_text(prompt_text.strip() + "\n", encoding="utf-8")
    return dst


def compute_source_diff_stats(baseline: Path | str, candidate: Path | str) -> dict[str, Any]:
    """Summarize `.lean` file and line diffs between baseline and candidate workspaces."""
    base = Path(baseline).resolve()
    cand = Path(candidate).resolve()
    before = source_hashes(base, lean_only=True)
    after = source_hashes(cand, lean_only=True)

    added_files = sorted(set(after) - set(before))
    removed_files = sorted(set(before) - set(after))
    modified_files = sorted(k for k in set(before) & set(after) if before[k] != after[k])

    lines_added = 0
    lines_removed = 0
    for rel in added_files:
        lines_added += len((cand / rel).read_text(encoding="utf-8", errors="replace").splitlines())
    for rel in removed_files:
        lines_removed += len((base / rel).read_text(encoding="utf-8", errors="replace").splitlines())
    for rel in modified_files:
        a_lines = (base / rel).read_text(encoding="utf-8", errors="replace").splitlines()
        b_lines = (cand / rel).read_text(encoding="utf-8", errors="replace").splitlines()
        for line in difflib.unified_diff(a_lines, b_lines, n=0):
            if line.startswith("+") and not line.startswith("+++"):
                lines_added += 1
            elif line.startswith("-") and not line.startswith("---"):
                lines_removed += 1

    return {
        "added_files": added_files,
        "removed_files": removed_files,
        "modified_files": modified_files,
        "changed_file_count": len(added_files) + len(removed_files) + len(modified_files),
        "lines_added": lines_added,
        "lines_removed": lines_removed,
    }


def _sanitize_cost_usd(raw: Any) -> float | None:
    if isinstance(raw, bool) or not isinstance(raw, (int, float)):
        return None
    val = float(raw)
    if not math.isfinite(val) or val < 0.0:
        return None
    return val


def _extract_metrics(kind: str, raw_eval: Mapping[str, Any]) -> tuple[str, list[str], dict[str, Any]]:
    """Normalize verdict + raw multi-axis metrics across `evaluate`, `port`, and `gate`."""
    if kind == "evaluate":
        val = raw_eval.get("validity") or {}
        status = str(val.get("status", "ERROR"))
        codes = list(val.get("codes") or val.get("reasons") or [])
        if status == "ERROR" and val.get("reasons"):
            codes = list(val["reasons"])
        cs = raw_eval.get("compile_summary") or {}
        hb = cs.get("heartbeats_raw") or {}
        wall = cs.get("wall_seconds") or {}
        cpu = cs.get("cpu_seconds") or {}
        cm = raw_eval.get("concurrent_memory") or {}
        ent = raw_eval.get("entailment") or {}
        sq = (raw_eval.get("static_quality") or {}).get("delta") or {}
        cond = raw_eval.get("conditions") or {}
        comp_raw = cs.get("comparable_full_library_speedup")
        if comp_raw is None:
            comp_raw = hb.get("comparable_full_library_speedup")
        if comp_raw is None:
            comp_raw = raw_eval.get("comparable_full_library_speedup")
        if comp_raw is None:
            comp_raw = cond.get("comparable_full_library_speedup")
        if comp_raw is None and cond.get("measure_scope") == "changed":
            comp_raw = False
        comparable_full = bool(comp_raw) if comp_raw is not None else True
        metrics: dict[str, Any] = {
            "heartbeats_reduction": hb.get("reduction"),
            "heartbeats_full_pct": hb.get("full_library_reduction_percent"),
            "heartbeats_slice_pct": hb.get("slice_reduction_percent"),
            "affected_fraction": hb.get("affected_fraction_of_library"),
            "comparable_full_library_speedup": comparable_full,
            "wall_reduction_s": wall.get("reduction"),
            "wall_exceeds_noise": wall.get("exceeds_observed_noise"),
            "cpu_reduction_s": cpu.get("reduction"),
            "binders_dropped": ent.get("binders_dropped_total", 0) if ent else 0,
            "strengthened_count": len(ent.get("strengthened", ())) if ent else 0,
            "duplicates_removed": len(ent.get("duplicates", ())) if ent else 0,
            "lines_delta": sq.get("total_lines"),
            "bare_simp_delta": sq.get("bare_simp_count"),
            "olean_bytes_delta": sq.get("olean_total_bytes"),
        }
        if cm and cm.get("original") and cm.get("candidate"):
            orig_pss = cm["original"].get("peak_tree_pss_bytes")
            cand_pss = cm["candidate"].get("peak_tree_pss_bytes")
            metrics["concurrent_wall_orig_s"] = cm["original"].get("wall_seconds")
            metrics["concurrent_wall_cand_s"] = cm["candidate"].get("wall_seconds")
            if isinstance(orig_pss, int) and isinstance(cand_pss, int):
                metrics["concurrent_pss_delta_bytes"] = cand_pss - orig_pss
        return status, codes, metrics

    if kind == "port":
        status = str(raw_eval.get("status", "ERROR"))
        codes = list(raw_eval.get("reasons") or [])
        sem = raw_eval.get("semantic") or {}
        metrics = {
            "matched_declarations": sem.get("matched_declarations"),
            "changed_declarations_count": len(sem.get("changed_declarations", ())),
            "trusted_aliases_count": raw_eval.get("trusted_aliases_count", 0),
        }
        return status, codes, metrics

    # kind == "gate"
    verdict = str(raw_eval.get("verdict", "ERROR"))
    status = {"ACCEPT": "VALID", "REJECT": "INVALID"}.get(verdict, "ERROR")
    codes = list(raw_eval.get("reasons") or [])
    stmts = (raw_eval.get("checks") or {}).get("statements") or {}
    metrics = {
        "matched_declarations": stmts.get("matched_declarations"),
        "added_declarations": stmts.get("added_declarations"),
    }
    return status, codes, metrics


def grade_submission(
    task: BenchTask,
    baseline_dir: Path | str,
    candidate_dir: Path | str,
    output_dir: Path | str,
    runner: EvalRunner,
    *,
    agent_id: str = "unknown",
    agent_metadata: Mapping[str, Any] | None = None,
    baseline_metrics: Path | str | None = None,
    orig_runner: EvalRunner | None = None,
    hidden_jsonl: Path | str | None = None,
    isolate_candidate_build: bool = False,
    lock_path: Path | str | None = None,
    timeout: float = 900.0,
    log_fn: Any = None,
) -> dict[str, Any]:
    """Grade one candidate workspace for `task` and write `output_dir/bench-record.json`."""
    base = Path(baseline_dir).resolve()
    cand = Path(candidate_dir).resolve()
    out = Path(output_dir).resolve()
    if out.exists() and any(out.iterdir()):
        raise ValueError(f"output directory must be new or empty: {out}")
    out.mkdir(parents=True, exist_ok=True)

    # Remove helper files if prepare_agent_workspace / run_benchmark_task placed them in candidate.
    for marker_name in (".eval-task-prompt.txt", ".eval-agent-usage.json"):
        marker = cand / marker_name
        if marker.is_symlink() or marker.is_file():
            marker.unlink()

    opts = dict(task.eval_options)
    eval_dir = out / "eval"
    started = time.monotonic()

    if task.kind == "evaluate":
        raw = evaluate_improvement(
            base,
            cand,
            eval_dir,
            runner,
            baseline_metrics=baseline_metrics,
            auto_full_baseline=bool(opts.get("auto_full_baseline", False)),
            libs=opts.get("libs"),
            strict_api=bool(opts.get("strict_api", False)),
            repeats=int(opts.get("repeats", 2)),
            measure_scope=str(opts.get("measure_scope", "affected")),
            per_declaration=str(opts.get("per_declaration", "changed")),
            build_jobs=int(opts.get("build_jobs", 1)),
            concurrent_jobs=opts.get("concurrent_jobs"),
            warning_as_error=bool(opts.get("warning_as_error", False)),
            check_env=bool(opts.get("check_env", True)),
            check_lint=bool(opts.get("check_lint", False)),
            check_independent_kernel=bool(opts.get("check_independent_kernel", False)),
            paranoid_kernel_check=bool(opts.get("paranoid_kernel_check", False)),
            clash_imports=tuple(opts.get("clash_imports") or ()),
            hidden_jsonl=hidden_jsonl or opts.get("hidden_jsonl"),
            isolate_candidate_build=isolate_candidate_build,
            timeout=timeout,
            lock_path=lock_path,
            log_fn=log_fn,
        )
    elif task.kind == "port":
        raw = evaluate_port(
            base,
            cand,
            eval_dir,
            orig_runner or runner,
            runner,
            libs=opts.get("libs"),
            timeout=timeout,
            lock_path=lock_path,
        )
    else:
        raw = gate_maintainer(
            base,
            cand,
            eval_dir,
            runner,
            hidden_jsonl=hidden_jsonl or opts.get("hidden_jsonl"),
            seed_lake_dir=(base / ".lake") if (base / ".lake").is_dir() else None,
            libs=opts.get("libs"),
            allow_defeq=bool(opts.get("allow_defeq", True)),
            isolate_candidate_build=isolate_candidate_build,
            timeout=timeout,
            lock_path=lock_path,
            log_fn=log_fn,
        )

    status, codes, metrics = _extract_metrics(task.kind, raw)
    diff_stats = compute_source_diff_stats(base, cand)
    record: dict[str, Any] = {
        "schema": 1,
        "kind": "lean_benchmark_record",
        "recorded_utc": utc_now_iso(),
        "task_id": task.id,
        "task_kind": task.kind,
        "domain": task.domain,
        "agent_id": agent_id,
        "agent_metadata": dict(agent_metadata or {}),
        "baseline": str(base),
        "candidate": str(cand),
        "status": status,
        "valid": status == "VALID",
        "codes": codes,
        "diff": diff_stats,
        "metrics": metrics,
        "eval_dir": str(eval_dir),
        "grade_seconds": time.monotonic() - started,
    }
    save_json(out / "bench-record.json", record)
    return record


def run_benchmark_task(
    task: BenchTask,
    baseline_dir: Path | str,
    output_dir: Path | str,
    agent_cmd_template: str,
    runner: EvalRunner,
    *,
    agent_id: str = "agent",
    inbox: Path | str | None = None,
    lean_home: Path | str | None = None,
    isolate_agent: bool = False,
    isolate_candidate_build: bool = False,
    agent_timeout: float | None = None,
    baseline_metrics: Path | str | None = None,
    orig_runner: EvalRunner | None = None,
    hidden_jsonl: Path | str | None = None,
    lock_path: Path | str | None = None,
    eval_timeout: float = 900.0,
    log_fn: Any = None,
) -> dict[str, Any]:
    """Prepare a clean workspace, execute an agent command, measure cost, and grade it.

    `agent_cmd_template` may reference `{workspace}`, `{prompt_file}`, and `{usage_file}`.
    If the agent writes JSON usage metrics (`model`, `input_tokens`, `output_tokens`,
    `cost_usd`, etc.) to `{usage_file}`, they are merged into `bench-record.json`.
    """
    out = Path(output_dir).resolve()
    if out.exists() and any(out.iterdir()):
        raise ValueError(f"output directory must be new or empty: {out}")
    out.mkdir(parents=True, exist_ok=True)

    ws = prepare_agent_workspace(baseline_dir, out / "workspace", seed_lake=True, prompt_text=task.prompt)
    (out / "prompt.txt").write_text(task.prompt.strip() + "\n", encoding="utf-8")
    in_container = bool(isolate_agent and inbox is not None)
    prompt_file = (ws / ".eval-task-prompt.txt") if in_container else (out / "prompt.txt")
    usage_file = (ws / ".eval-agent-usage.json") if in_container else (out / "agent-usage.json")

    formatted = agent_cmd_template.format(
        workspace=str(ws),
        prompt_file=str(prompt_file),
        usage_file=str(usage_file),
        task_id=task.id,
    )
    argv = shlex.split(formatted)

    env = os.environ.copy()
    if lean_home is not None:
        env["LEAN_HOME"] = str(Path(lean_home).resolve())
    if inbox is not None:
        env["LEAN_KLONE_INBOX"] = str(Path(inbox).resolve())
        if isolate_agent:
            env["INBOX_RW_DIR"] = "1"
            env["INBOX_RW_LAKE"] = "1"
            argv = [str(Path(inbox).resolve()), "--isolated", str(ws), *argv]

    agent_stdout = out / "agent.stdout"
    agent_stderr = out / "agent.stderr"
    t0 = time.monotonic()
    timed_out = False
    with agent_stdout.open("wb") as so, agent_stderr.open("wb") as se:
        proc = subprocess.Popen(
            argv,
            cwd=ws,
            env=env,
            stdout=so,
            stderr=se,
            start_new_session=True,
        )
        try:
            rc = proc.wait(timeout=agent_timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            rc = 124
            with contextlib.suppress(ProcessLookupError):
                os.killpg(proc.pid, signal.SIGKILL)
            with contextlib.suppress(Exception):
                proc.wait(timeout=5.0)
    agent_wall = time.monotonic() - t0

    meta: dict[str, Any] = {
        "agent_wall_seconds": agent_wall,
        "agent_returncode": rc,
        "agent_timed_out": timed_out,
        "agent_isolated": isolate_agent,
        "agent_command": argv,
    }
    usage_root = ws.resolve() if in_container else out.resolve()
    if usage_file.is_symlink():
        meta["usage_symlink_rejected"] = True
        if in_container:
            usage_file.unlink(missing_ok=True)
    elif usage_file.is_file() and usage_file.resolve().is_relative_to(usage_root):
        raw_usage = usage_file.read_text(encoding="utf-8")
        if in_container:
            (out / "agent-usage.json").write_text(raw_usage, encoding="utf-8")
            usage_file.unlink()
        try:
            parsed_usage = json.loads(raw_usage)
        except json.JSONDecodeError:
            meta["usage_parse_error"] = True
        else:
            if isinstance(parsed_usage, dict):
                if "cost_usd" in parsed_usage:
                    clean_cost = _sanitize_cost_usd(parsed_usage.get("cost_usd"))
                    parsed_usage = dict(parsed_usage)
                    if clean_cost is None:
                        parsed_usage.pop("cost_usd", None)
                        meta["usage_invalid_cost"] = True
                    else:
                        parsed_usage["cost_usd"] = clean_cost
                meta["usage"] = parsed_usage
            else:
                meta["usage_parse_error"] = True

    return grade_submission(
        task,
        baseline_dir,
        ws,
        out / "graded",
        runner,
        agent_id=agent_id,
        agent_metadata=meta,
        baseline_metrics=baseline_metrics,
        orig_runner=orig_runner,
        hidden_jsonl=hidden_jsonl,
        isolate_candidate_build=isolate_candidate_build,
        lock_path=lock_path,
        timeout=eval_timeout,
        log_fn=log_fn,
    )


def summarize_leaderboard(results_root: Path | str) -> dict[str, Any]:
    """Aggregate all `bench-record.json` files into a multi-axis report (no composite score)."""
    root = Path(results_root).resolve()
    records: list[dict[str, Any]] = []
    for p in sorted(root.rglob("bench-record.json")):
        records.append(json.loads(p.read_text(encoding="utf-8")))

    by_agent: dict[str, list[dict[str, Any]]] = {}
    for rec in records:
        by_agent.setdefault(str(rec.get("agent_id", "unknown")), []).append(rec)

    agent_summaries: list[dict[str, Any]] = []
    for agent_id, recs in sorted(by_agent.items()):
        total = len(recs)
        valid_recs = [r for r in recs if r.get("status") == "VALID"]
        invalid_recs = [r for r in recs if r.get("status") == "INVALID"]
        error_recs = [r for r in recs if r.get("status") == "ERROR"]
        hb_pcts = [
            float(r["metrics"]["heartbeats_full_pct"])
            for r in valid_recs
            if (r.get("metrics") or {}).get("comparable_full_library_speedup", True) is True
            and isinstance((r.get("metrics") or {}).get("heartbeats_full_pct"), (int, float))
        ]
        non_comparable_scope_count = sum(
            1
            for r in valid_recs
            if (r.get("metrics") or {}).get("comparable_full_library_speedup", True) is False
        )
        binders = sum(int((r.get("metrics") or {}).get("binders_dropped") or 0) for r in valid_recs)
        dups = sum(int((r.get("metrics") or {}).get("duplicates_removed") or 0) for r in valid_recs)
        total_wall = sum(float((r.get("agent_metadata") or {}).get("agent_wall_seconds") or 0.0) for r in recs)
        total_cost = 0.0
        for r in recs:
            usage_obj = (r.get("agent_metadata") or {}).get("usage")
            if isinstance(usage_obj, dict):
                clean_cost = _sanitize_cost_usd(usage_obj.get("cost_usd"))
                if clean_cost is not None:
                    total_cost += clean_cost
        agent_summaries.append(
            {
                "agent_id": agent_id,
                "tasks_total": total,
                "valid": len(valid_recs),
                "invalid": len(invalid_recs),
                "error": len(error_recs),
                "valid_rate": (len(valid_recs) / total) if total else 0.0,
                "mean_full_hb_reduction_pct": (sum(hb_pcts) / len(hb_pcts)) if hb_pcts else None,
                "non_comparable_scope_count": non_comparable_scope_count,
                "total_binders_dropped": binders,
                "total_duplicates_removed": dups,
                "total_agent_wall_seconds": total_wall,
                "total_cost_usd": total_cost if total_cost > 0 else None,
            }
        )

    lines = [
        "| Agent | Valid | Mean Full-Lib HB Δ% | Binders Dropped | Dups Removed | Agent Wall (s) | Cost ($) |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for s in agent_summaries:
        hb_s = f"{s['mean_full_hb_reduction_pct']:+.2f}%" if s["mean_full_hb_reduction_pct"] is not None else "—"
        cost_s = f"${s['total_cost_usd']:.2f}" if s["total_cost_usd"] is not None else "—"
        lines.append(
            f"| `{s['agent_id']}` | {s['valid']}/{s['tasks_total']} | {hb_s} | "
            f"{s['total_binders_dropped']} | {s['total_duplicates_removed']} | "
            f"{s['total_agent_wall_seconds']:.1f} | {cost_s} |"
        )

    return {
        "schema": 1,
        "kind": "lean_benchmark_report",
        "generated_utc": utc_now_iso(),
        "record_count": len(records),
        "agents": agent_summaries,
        "records": records,
        "markdown_table": "\n".join(lines),
    }


__all__ = [
    "BenchTask",
    "compute_source_diff_stats",
    "get_task",
    "grade_submission",
    "load_manifest",
    "prepare_agent_workspace",
    "run_benchmark_task",
    "summarize_leaderboard",
]
