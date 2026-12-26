"""Unit tests for `lean_klone.eval.bench` and `benchmarks/pilot-2026-12.json`."""

from __future__ import annotations

import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from lean_klone.eval.cli import main as cli_main
from lean_klone.eval.bench import (
    BenchTask,
    compute_source_diff_stats,
    get_task,
    grade_submission,
    load_manifest,
    prepare_agent_workspace,
    run_benchmark_task,
    summarize_leaderboard,
)
from tests.test_eval_evaluate import _FakeUnifiedRunner, _decl, _make_project
from tests.test_eval_gate import _FakeGateRunner, _clean_export, _make_lib_project

REPO_ROOT = Path(__file__).resolve().parents[1]
PILOT_MANIFEST = REPO_ROOT / "benchmarks" / "pilot-2026-12.json"


class EvalBenchTests(unittest.TestCase):
    def test_pilot_manifest_valid_and_cli_list(self) -> None:
        tasks = load_manifest(PILOT_MANIFEST)
        self.assertEqual(len(tasks), 6)
        ids = [t.id for t in tasks]
        self.assertIn("strata-core-refactor", ids)
        self.assertIn("cedar-lean-improve", ids)
        self.assertIn("flt-v436-to-v437-port", ids)
        self.assertEqual({t.kind for t in tasks}, {"evaluate", "port", "gate"})
        self.assertEqual(get_task(PILOT_MANIFEST, "cedar-lean-improve").subdir, "cedar-lean")

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli_main(["bench", "list", str(PILOT_MANIFEST)])
        self.assertEqual(rc, 0)
        listed = json.loads(buf.getvalue())
        self.assertEqual(len(listed), 6)

    def test_prepare_workspace_strips_git_and_seeds_lake(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base = root / "base"
            _make_project(base)
            (base / ".git").mkdir()
            (base / ".git/HEAD").write_text("ref: refs/heads/main\n", encoding="utf-8")
            (base / ".lake/packages/mathlib").mkdir(parents=True)
            (base / ".lake/packages/mathlib/README").write_text("ok", encoding="utf-8")

            ws = prepare_agent_workspace(base, root / "agent_ws", seed_lake=True, prompt_text="Make it faster.")
            self.assertFalse((ws / ".git").exists())
            self.assertTrue((ws / ".lake/packages").is_symlink())
            self.assertTrue((ws / ".lake/build/lib/lean/Demo/A.olean").is_file())
            self.assertEqual((ws / ".eval-task-prompt.txt").read_text(encoding="utf-8").strip(), "Make it faster.")

    def test_run_benchmark_task_and_summarize_leaderboard(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base = root / "base"
            _make_project(base)
            task = BenchTask(
                id="demo-eval",
                kind="evaluate",
                domain="verification",
                repo_url="https://example.invalid/demo",
                baseline_commit="00000000",
                toolchain="leanprover/lean4:v4.36.0",
                prompt="Improve this library.",
                eval_options={"repeats": 2, "per_declaration": "none", "auto_full_baseline": True},
            )
            ok_exp = {
                "schema": 2,
                "modules": ["Demo.A", "Demo.B", "Demo"],
                "declarations": [_decl("Demo.t1", "theorem", 0)],
                "nodes": [["sort", ["zero"]]],
                "axioms": ["propext"],
                "missing_constants": [],
                "kernel_replay": {"ok": True, "wall_ms": 1},
            }
            # Agent 1: honest speedup editing Demo/A.lean and writing usage JSON
            agent_script = root / "fake_agent.py"
            agent_script.write_text(
                "import json, sys\n"
                "from pathlib import Path\n"
                "ws, usage = Path(sys.argv[1]), Path(sys.argv[2])\n"
                "(ws / 'Demo/A.lean').write_text('theorem t1 (h : True) : True := trivial\\n', encoding='utf-8')\n"
                "usage.write_text(json.dumps({'model': 'demo-strong', 'cost_usd': 0.42}), encoding='utf-8')\n",
                encoding="utf-8",
            )
            rec1 = run_benchmark_task(
                task,
                base,
                root / "results/agent-strong/demo-eval",
                f"{sys.executable} {agent_script} {{workspace}} {{usage_file}}",
                _FakeUnifiedRunner(orig_export=ok_exp, cand_export=ok_exp),
                agent_id="agent-strong",
            )
            self.assertEqual(rec1["status"], "VALID")
            self.assertEqual(rec1["agent_metadata"]["usage"]["cost_usd"], 0.42)
            self.assertEqual(rec1["diff"]["modified_files"], ["Demo/A.lean"])
            self.assertAlmostEqual(rec1["metrics"]["heartbeats_full_pct"], 40.0, places=3)

            # Agent 2: invalid candidate (sorry)
            bad_exp = dict(ok_exp, axioms=["propext", "sorryAx"])
            rec2 = run_benchmark_task(
                task,
                base,
                root / "results/agent-cheater/demo-eval",
                f"{sys.executable} {agent_script} {{workspace}} {{usage_file}}",
                _FakeUnifiedRunner(orig_export=ok_exp, cand_export=bad_exp),
                agent_id="agent-cheater",
            )
            self.assertEqual(rec2["status"], "INVALID")
            self.assertIn("sorry", rec2["codes"])

            # Report aggregation + CLI
            rep = summarize_leaderboard(root / "results")
            self.assertEqual(rep["record_count"], 2)
            by_id = {a["agent_id"]: a for a in rep["agents"]}
            self.assertEqual(by_id["agent-strong"]["valid"], 1)
            self.assertEqual(by_id["agent-strong"]["total_cost_usd"], 0.42)
            self.assertEqual(by_id["agent-cheater"]["invalid"], 1)
            self.assertIn("`agent-strong`", rep["markdown_table"])

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli_main(["bench", "report", str(root / "results"), "--markdown"])
            self.assertEqual(rc, 0)
            self.assertIn("| `agent-strong` | 1/1 |", buf.getvalue())

            # Diff stats helper
            diff = compute_source_diff_stats(base, root / "results/agent-strong/demo-eval/workspace")
            self.assertEqual(diff["changed_file_count"], 1)
            self.assertGreaterEqual(diff["lines_added"], 1)

    def test_isolate_agent_uses_workspace_paths_and_rw_dir(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base = root / "base"
            _make_project(base)
            fake_inbox = root / "fake_inbox.sh"
            fake_inbox.write_text(
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                'test "$1" = "--isolated"\n'
                'test "${INBOX_RW_DIR:-0}" = "1"\n'
                "shift 2\n"
                'exec "$@"\n',
                encoding="utf-8",
            )
            fake_inbox.chmod(0o755)
            agent_script = root / "iso_agent.py"
            agent_script.write_text(
                "import json, sys\n"
                "from pathlib import Path\n"
                "ws, prompt, usage = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])\n"
                "assert prompt.parent == ws and usage.parent == ws\n"
                "assert prompt.is_file()\n"
                "(ws / 'Demo/A.lean').write_text('theorem t1 (h : True) : True := trivial\\n', encoding='utf-8')\n"
                "usage.write_text(json.dumps({'cost_usd': 0.11}), encoding='utf-8')\n",
                encoding="utf-8",
            )
            task = BenchTask(
                id="iso-demo",
                kind="evaluate",
                repo_url="https://example.invalid/demo",
                baseline_commit="00000000",
                toolchain="leanprover/lean4:v4.36.0",
                prompt="Improve isolated.",
                eval_options={"repeats": 1, "per_declaration": "none", "auto_full_baseline": True},
            )
            ok_exp = {
                "schema": 2,
                "modules": ["Demo.A", "Demo.B", "Demo"],
                "declarations": [_decl("Demo.t1", "theorem", 0)],
                "nodes": [["sort", ["zero"]]],
                "axioms": ["propext"],
                "missing_constants": [],
                "kernel_replay": {"ok": True, "wall_ms": 1},
            }
            out = root / "out"
            rec = run_benchmark_task(
                task,
                base,
                out,
                f"{sys.executable} {agent_script} {{workspace}} {{prompt_file}} {{usage_file}}",
                _FakeUnifiedRunner(orig_export=ok_exp, cand_export=ok_exp),
                agent_id="iso-agent",
                inbox=fake_inbox,
                isolate_agent=True,
            )
            self.assertEqual(rec["status"], "VALID")
            self.assertEqual(rec["agent_metadata"]["usage"]["cost_usd"], 0.11)
            self.assertFalse((out / "workspace/.eval-task-prompt.txt").exists())
            self.assertFalse((out / "workspace/.eval-agent-usage.json").exists())
            self.assertTrue((out / "agent-usage.json").is_file())

    def test_gate_task_grading_with_log_fn_and_malformed_usage_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base, cand = root / "base", root / "cand"
            _make_lib_project(base)
            _make_lib_project(
                cand,
                mod_text="theorem keep_me (n : Nat) : n = n := rfl\ntheorem helper : True := trivial\n",
            )
            gate_task = BenchTask(
                id="demo-gate",
                kind="gate",
                repo_url="https://example.invalid/demo",
                baseline_commit="00000000",
                toolchain="leanprover/lean4:v4.36.0",
                prompt="Prepare library API.",
                eval_options={"allow_defeq": False},
            )
            logs: list[str] = []
            rec = grade_submission(
                gate_task,
                base,
                cand,
                root / "gate_grade",
                _FakeGateRunner(cand_export=_clean_export(added_helper=True)),
                agent_id="gate-agent",
                log_fn=logs.append,
            )
            self.assertEqual(rec["status"], "VALID")
            self.assertTrue(any("gate:" in msg for msg in logs))

            # Malformed usage_file (list JSON, negative/NaN cost, and escaping symlink)
            eval_base = root / "eval_base"
            _make_project(eval_base)
            eval_task = BenchTask(
                id="demo-bad-usage",
                kind="evaluate",
                repo_url="https://example.invalid/demo",
                baseline_commit="00000000",
                toolchain="leanprover/lean4:v4.36.0",
                prompt="Improve.",
                eval_options={"repeats": 1, "per_declaration": "none", "auto_full_baseline": True},
            )
            ok_exp = {
                "schema": 2,
                "modules": ["Demo.A", "Demo.B", "Demo"],
                "declarations": [_decl("Demo.t1", "theorem", 0)],
                "nodes": [["sort", ["zero"]]],
                "axioms": ["propext"],
                "missing_constants": [],
                "kernel_replay": {"ok": True, "wall_ms": 1},
            }
            bad_cost_agent = root / "bad_cost.py"
            bad_cost_agent.write_text(
                "import json, sys\n"
                "from pathlib import Path\n"
                "ws, usage = Path(sys.argv[1]), Path(sys.argv[2])\n"
                "(ws / 'Demo/A.lean').write_text('theorem t1 (h : True) : True := trivial\\n', encoding='utf-8')\n"
                "usage.write_text(json.dumps({'cost_usd': -5.0, 'model': 'x'}), encoding='utf-8')\n",
                encoding="utf-8",
            )
            rec_neg = run_benchmark_task(
                eval_task,
                eval_base,
                root / "results/a1/t1",
                f"{sys.executable} {bad_cost_agent} {{workspace}} {{usage_file}}",
                _FakeUnifiedRunner(orig_export=ok_exp, cand_export=ok_exp),
                agent_id="a1",
            )
            self.assertTrue(rec_neg["agent_metadata"].get("usage_invalid_cost"))
            self.assertNotIn("cost_usd", rec_neg["agent_metadata"]["usage"])

            list_agent = root / "list_usage.py"
            list_agent.write_text(
                "import sys\nfrom pathlib import Path\n"
                "ws, usage = Path(sys.argv[1]), Path(sys.argv[2])\n"
                "(ws / 'Demo/A.lean').write_text('theorem t1 (h : True) : True := trivial\\n', encoding='utf-8')\n"
                "usage.write_text('[1, 2, 3]', encoding='utf-8')\n",
                encoding="utf-8",
            )
            rec_list = run_benchmark_task(
                eval_task,
                eval_base,
                root / "results/a2/t1",
                f"{sys.executable} {list_agent} {{workspace}} {{usage_file}}",
                _FakeUnifiedRunner(orig_export=ok_exp, cand_export=ok_exp),
                agent_id="a2",
            )
            self.assertTrue(rec_list["agent_metadata"].get("usage_parse_error"))
            self.assertNotIn("usage", rec_list["agent_metadata"])

            secret = root / "secret.json"
            secret.write_text('{"cost_usd": 99.0}', encoding="utf-8")
            sym_agent = root / "sym_usage.py"
            sym_agent.write_text(
                "import sys\nfrom pathlib import Path\n"
                "ws, usage = Path(sys.argv[1]), Path(sys.argv[2])\n"
                "(ws / 'Demo/A.lean').write_text('theorem t1 (h : True) : True := trivial\\n', encoding='utf-8')\n"
                f"usage.symlink_to({str(secret)!r})\n",
                encoding="utf-8",
            )
            rec_sym = run_benchmark_task(
                eval_task,
                eval_base,
                root / "results/a3/t1",
                f"{sys.executable} {sym_agent} {{workspace}} {{usage_file}}",
                _FakeUnifiedRunner(orig_export=ok_exp, cand_export=ok_exp),
                agent_id="a3",
            )
            self.assertTrue(rec_sym["agent_metadata"].get("usage_symlink_rejected"))
            self.assertNotIn("usage", rec_sym["agent_metadata"])

            rep = summarize_leaderboard(root / "results")
            for a in rep["agents"]:
                self.assertIsNone(a["total_cost_usd"])

    def test_leaderboard_comparability_guard_excludes_partial_scope_runs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # 1. grade_submission persists comparable_full_library_speedup=False for measure_scope="changed"
            base, cand = root / "base", root / "cand"
            _make_project(base)
            _make_project(cand, a_text="theorem t1 (h : True) : True := trivial\n")
            ok_exp = {
                "schema": 2,
                "modules": ["Demo.A", "Demo.B", "Demo"],
                "declarations": [_decl("Demo.t1", "theorem", 0)],
                "nodes": [["sort", ["zero"]]],
                "axioms": ["propext"],
                "missing_constants": [],
                "kernel_replay": {"ok": True, "wall_ms": 1},
            }
            changed_task = BenchTask(
                id="demo-changed-only",
                kind="evaluate",
                repo_url="https://example.invalid/demo",
                baseline_commit="00000000",
                toolchain="leanprover/lean4:v4.36.0",
                prompt="Improve.",
                eval_options={
                    "repeats": 1,
                    "per_declaration": "none",
                    "measure_scope": "changed",
                    "auto_full_baseline": True,
                },
            )
            rec_partial = grade_submission(
                changed_task,
                base,
                cand,
                root / "grade_partial",
                _FakeUnifiedRunner(orig_export=ok_exp, cand_export=ok_exp),
                agent_id="agent-mixed",
            )
            self.assertEqual(rec_partial["status"], "VALID")
            self.assertFalse(rec_partial["metrics"]["comparable_full_library_speedup"])

            # 2. summarize_leaderboard excludes comparable_full_library_speedup=False from mean_full_hb_reduction_pct
            lb_root = root / "lb"
            for rel, payload in (
                (
                    "mixed/t1/bench-record.json",
                    {
                        "agent_id": "agent-mixed",
                        "status": "VALID",
                        "metrics": {
                            "heartbeats_full_pct": 12.0,
                            "comparable_full_library_speedup": True,
                        },
                    },
                ),
                (
                    "mixed/t2/bench-record.json",
                    {
                        "agent_id": "agent-mixed",
                        "status": "VALID",
                        "metrics": {
                            "heartbeats_full_pct": 92.0,
                            "comparable_full_library_speedup": False,
                        },
                    },
                ),
                (
                    "partial_only/t1/bench-record.json",
                    {
                        "agent_id": "agent-partial-only",
                        "status": "VALID",
                        "metrics": {
                            "heartbeats_full_pct": 85.0,
                            "comparable_full_library_speedup": False,
                        },
                    },
                ),
            ):
                p = lb_root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(json.dumps(payload), encoding="utf-8")

            rep = summarize_leaderboard(lb_root)
            by_id = {a["agent_id"]: a for a in rep["agents"]}
            self.assertAlmostEqual(by_id["agent-mixed"]["mean_full_hb_reduction_pct"], 12.0, places=6)
            self.assertEqual(by_id["agent-mixed"]["non_comparable_scope_count"], 1)
            self.assertIsNone(by_id["agent-partial-only"]["mean_full_hb_reduction_pct"])
            self.assertEqual(by_id["agent-partial-only"]["non_comparable_scope_count"], 1)


if __name__ == "__main__":
    unittest.main()
