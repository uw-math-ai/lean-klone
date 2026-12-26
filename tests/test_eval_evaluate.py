"""Unit tests for entailment/dedup, module splits, PSS memory, hygiene, evaluate, and port."""

from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path
from typing import Any, Sequence

from lean_klone.eval.entailment import resolve_entailments
from lean_klone.eval.evaluate import evaluate_improvement, evaluate_port
from lean_klone.eval.hygiene import (
    diff_static_quality_metrics,
    run_import_clash_check,
    run_lint_check,
    scan_static_quality_metrics,
)
from lean_klone.eval.measure import compute_affected_slices, measure_candidate
from lean_klone.eval.runner import RunResult
from lean_klone.eval.semantic import compare


def _make_project(
    root: Path,
    *,
    a_text: str = "theorem t1 (h : True) : True := by\n  simp\n",
    b_text: str = "import Demo.A\ntheorem t2 : True := t1 trivial\n",
    extra_helper: str | None = None,
) -> None:
    (root / "Demo").mkdir(parents=True, exist_ok=True)
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
    (root / "lakefile.toml").write_text('name = "demo"\n[[lean_lib]]\nname = "Demo"\n', encoding="utf-8")
    (root / "Demo.lean").write_text("import Demo.A\nimport Demo.B\n", encoding="utf-8")
    (root / "Demo/A.lean").write_text(a_text, encoding="utf-8")
    (root / "Demo/B.lean").write_text(b_text, encoding="utf-8")
    if extra_helper is not None:
        (root / "Demo/Helper.lean").write_text(extra_helper, encoding="utf-8")
    lib = root / ".lake/build/lib/lean/Demo"
    lib.mkdir(parents=True, exist_ok=True)
    for name in ("Demo.olean", "Demo/A.olean", "Demo/B.olean"):
        (root / ".lake/build/lib/lean" / name).write_bytes(b"olean-pub")
    (root / ".lake/build/lib/lean/Demo/A.olean.server").write_bytes(b"srv")
    (root / ".lake/build/lib/lean/Demo/A.olean.private").write_bytes(b"prv")


def _sample_profile(hb: int) -> dict[str, Any]:
    return {
        "threads": [
            {
                "stringArray": ["runFrontend", "Elab.command: x"],
                "funcTable": {"name": [0, 1]},
                "frameTable": {"func": [0, 1]},
                "stackTable": {"frame": [0, 1], "prefix": [None, 0]},
                "samples": {"stack": [0, 1], "weight": [999000, hb * 1000]},
            }
        ]
    }


def _decl(
    name: str,
    kind: str,
    type_idx: int,
    value_idx: int | None = None,
    *,
    module: str = "Demo.A",
    user_written: bool = True,
) -> dict[str, Any]:
    return {
        "name": name,
        "module": module,
        "kind": kind,
        "levels": [],
        "type": type_idx,
        "value": value_idx,
        "unsafe": False,
        "partial": False,
        "extra": None,
        "origin": {
            "meta": False,
            "structure_projections": [],
            "has_declaration_ranges": user_written,
            "generated": not user_written,
            "user_written": user_written,
        },
    }


class _FakeUnifiedRunner:
    pin_cpu = True
    cpu = 0

    def __init__(
        self,
        *,
        entail_answers: dict[str, dict[str, Any]] | None = None,
        lint_rc: int = 0,
        clash_rc: int = 0,
        clash_stderr: str = "",
        env_changes: list[dict[str, Any]] | None = None,
        aliases: list[list[str]] | None = None,
        orig_export: dict[str, Any] | None = None,
        cand_export: dict[str, Any] | None = None,
        defeq_equal: bool = False,
        api_probe_rc: int = 0,
        api_probe_stderr: str = "",
    ) -> None:
        self.entail_answers = entail_answers or {}
        self.lint_rc = lint_rc
        self.clash_rc = clash_rc
        self.clash_stderr = clash_stderr
        self.env_changes = env_changes or []
        self.aliases = aliases or []
        self.orig_export = orig_export
        self.cand_export = cand_export
        self.defeq_equal = defeq_equal
        self.api_probe_rc = api_probe_rc
        self.api_probe_stderr = api_probe_stderr
        self.leak_matches: list[dict[str, Any]] = []
        self.hijacked_targets: list[dict[str, Any]] = []
        self.lake_check_rc: int = 0
        self.lake_calls: list[dict[str, Any]] = []
        self.clash_calls: list[dict[str, Any]] = []
        self.api_probe_calls: list[dict[str, Any]] = []
        self.compile_calls: list[tuple[str, str]] = []
        self.verifier_calls: list[str] = []
        self.setup_file_options: dict[str, Any] = {}

    def run_lake(
        self,
        project: Path,
        lake_args: Sequence[str | Path],
        *,
        stdout: Path,
        stderr: Path,
        timeout: float = 1800.0,
        isolated: bool = False,
        rw_lake: bool = True,
        sample_memory: bool = False,
        allow_multi_cpu: bool = False,
        jobs: int | None = None,
    ) -> RunResult:
        del timeout, rw_lake
        str_args = [str(a) for a in lake_args]
        self.lake_calls.append(
            {
                "project": str(project),
                "args": str_args,
                "isolated": isolated,
                "sample_memory": sample_memory,
                "allow_multi_cpu": allow_multi_cpu,
                "jobs": jobs,
            }
        )
        stdout.parent.mkdir(parents=True, exist_ok=True)
        stderr.parent.mkdir(parents=True, exist_ok=True)
        if str_args and str_args[0] == "setup-file":
            stdout.write_text(json.dumps({"options": self.setup_file_options}), encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(0, False, 0.01, 0.01, 2048, (), tuple(str_args), str(stdout), str(stderr))

        if str_args and str_args[0] == "lint":
            stdout.write_text("warning: unused variable\n" if self.lint_rc else "ok\n", encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(self.lint_rc, False, 0.05, 0.04, 4096, (), tuple(str_args), str(stdout), str(stderr))

        if str_args and str_args[0] == "check":
            stdout.write_text("ok\n" if self.lake_check_rc == 0 else "check failed\n", encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(self.lake_check_rc, False, 0.05, 0.04, 4096, (), tuple(str_args), str(stdout), str(stderr))

        # Record whether unaffected trace files were preserved in scratch_work
        trace_present = (project / ".lake/build/lib/lean/Demo/B.olean.trace").is_file()
        self.lake_calls[-1]["unaffected_trace_present"] = trace_present
        # Concurrent build
        stdout.write_text("built\n", encoding="utf-8")
        stderr.write_text("", encoding="utf-8")
        is_cand = "candidate" in str(stdout)
        pss = 150_000_000 if is_cand else 250_000_000
        cg = 180_000_000 if is_cand else 300_000_000
        return RunResult(
            0,
            False,
            0.3 if is_cand else 0.5,
            0.4,
            100_000 if is_cand else 160_000,
            (),
            tuple(str_args),
            str(stdout),
            str(stderr),
            peak_tree_pss_bytes=pss if sample_memory else None,
            peak_cgroup_bytes=cg if sample_memory else None,
        )

    def run_verifier(
        self,
        project: Path,
        subcommand: str,
        args: Sequence[str | Path],
        *,
        lean_paths: Sequence[Path] = (),
        cwd: Path | None = None,
        stdout: Path,
        stderr: Path,
        timeout: float = 900.0,
        isolated: bool = False,
        ro_binds: Sequence[Path] = (),
        rw_lake: bool = False,
    ) -> RunResult:
        del lean_paths, cwd, timeout, isolated, ro_binds, rw_lake
        str_args = [str(a) for a in args]
        self.verifier_calls.append(subcommand)
        stdout.parent.mkdir(parents=True, exist_ok=True)
        stderr.parent.mkdir(parents=True, exist_ok=True)

        if subcommand == "inspect":
            mode = str_args[0]
            out_path = Path(str_args[1])
            if mode == "aliases":
                out_path.write_text(json.dumps(self.aliases), encoding="utf-8")
                stdout.write_text("", encoding="utf-8")
                stderr.write_text("", encoding="utf-8")
                return RunResult(0, False, 0.01, 0.01, 1024, (0,), (subcommand, *str_args), str(stdout), str(stderr))
            if mode == "spans":
                out_path.write_text(
                    json.dumps(
                        {
                            "schema": 1,
                            "declarations": [
                                {
                                    "name": "Demo.t1",
                                    "module": "Demo.A",
                                    "kind": "theorem",
                                    "origin": {"user_written": True, "range": {"start_line": 1, "end_line": 3}},
                                }
                            ],
                        }
                    ),
                    encoding="utf-8",
                )
                stdout.write_text("", encoding="utf-8")
                stderr.write_text("", encoding="utf-8")
                return RunResult(0, False, 0.01, 0.01, 1024, (0,), (subcommand, *str_args), str(stdout), str(stderr))
            is_cand = "candidate" in str(project) or "cand" in str(project)
            payload = self.cand_export if (is_cand and self.cand_export is not None) else self.orig_export
            if payload is None:
                mods = str_args[2:]
                payload = {
                    "schema": 2,
                    "modules": mods,
                    "declarations": [_decl("Demo.t1", "theorem", 1 if is_cand else 0)],
                    "nodes": [["sort", ["zero"]], ["const", "True", []]],
                    "axioms": ["propext"],
                    "missing_constants": [],
                    "kernel_replay": {"ok": True, "wall_ms": 1},
                }
            out_path.write_text(json.dumps(payload), encoding="utf-8")
            stdout.write_text("EVAL_INSPECTOR_OK\n", encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(0, False, 0.01, 0.01, 1024, (0,), (subcommand, *str_args), str(stdout), str(stderr))

        if subcommand == "defeq":
            req = json.loads(Path(str_args[0]).read_text(encoding="utf-8"))
            out_path = Path(str_args[1])
            ans = [
                {
                    "original_name": c["original_name"],
                    "name": c["name"],
                    "fields": [
                        {"field": f, "equal": self.defeq_equal, "error": "", "proof_helpers_restated": False}
                        for f in c["fields"]
                    ],
                }
                for c in req["checks"]
            ]
            out_path.write_text(json.dumps(ans), encoding="utf-8")
            stdout.write_text("EVAL_DEFEQ_OK\n", encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(0, False, 0.01, 0.01, 1024, (0,), (subcommand, *str_args), str(stdout), str(stderr))

        if subcommand == "entail":
            req = json.loads(Path(str_args[0]).read_text(encoding="utf-8"))
            out_path = Path(str_args[1])
            ans = []
            for chk in req["checks"]:
                name = chk["original_name"]
                custom = self.entail_answers.get(
                    name,
                    {
                        "original_name": name,
                        "discharged": False,
                        "method": "none",
                        "witness": "",
                        "old_binders": 2,
                        "new_binders": None,
                        "error": "",
                    },
                )
                ans.append(custom)
            out_path.write_text(json.dumps(ans), encoding="utf-8")
            stdout.write_text("EVAL_ENTAILMENT_OK\n", encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(0, False, 0.01, 0.01, 1024, (0,), (subcommand, *str_args), str(stdout), str(stderr))

        if subcommand == "env-check":
            out_path = Path(str_args[2])
            out_path.write_text(
                json.dumps({"schema": 1, "changes": self.env_changes, "inventory": []}),
                encoding="utf-8",
            )
            stdout.write_text("", encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(0, False, 0.01, 0.01, 1024, (0,), (subcommand, *str_args), str(stdout), str(stderr))

        if subcommand == "leak":
            if str_args[0] == "--split":
                out_path = Path(str_args[1])
                req = json.loads(Path(str_args[2]).read_text(encoding="utf-8"))
            else:
                out_path = Path(str_args[0])
                req = json.loads(Path(str_args[1]).read_text(encoding="utf-8"))
            out_path.write_text(
                json.dumps(
                    {
                        "ok": len(self.leak_matches) == 0 and len(self.hijacked_targets) == 0,
                        "declarations_checked": 5,
                        "targets": len(req),
                        "matches": self.leak_matches,
                        "hijacked_targets": self.hijacked_targets,
                        "baseline_controlled": str_args[0] == "--split",
                    }
                ),
                encoding="utf-8",
            )
            stdout.write_text("EVAL_GATE_LEAK_CHECK\n", encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(0, False, 0.01, 0.01, 1024, (0,), (subcommand, *str_args), str(stdout), str(stderr))

        if subcommand == "per-decl":
            mod_name = str_args[1]
            out_path = Path(str_args[2])
            out_path.write_text(
                json.dumps({"schema": 1, "module": mod_name, "total_heartbeats_raw": 500, "errors": [], "commands": []}),
                encoding="utf-8",
            )
            stdout.write_text("", encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(0, False, 0.01, 0.01, 1024, (0,), (subcommand, *str_args), str(stdout), str(stderr))

        raise AssertionError(f"unexpected verifier subcommand: {subcommand}")

    def run_lean(
        self,
        project: Path,
        lean_args: Sequence[str | Path],
        *,
        lean_paths: Sequence[Path] = (),
        cwd: Path | None = None,
        stdout: Path,
        stderr: Path,
        timeout: float = 900.0,
        isolated: bool = False,
        ro_binds: Sequence[Path] = (),
        rw_lake: bool = False,
    ) -> RunResult:
        del lean_paths, cwd, timeout, ro_binds
        str_args = [str(a) for a in lean_args]
        stdout.parent.mkdir(parents=True, exist_ok=True)
        stderr.parent.mkdir(parents=True, exist_ok=True)

        # Import clash probe
        if any("EvalImportClash.lean" in a for a in str_args):
            self.clash_calls.append({"args": str_args, "isolated": isolated, "rw_lake": rw_lake})
            stdout.write_text("", encoding="utf-8")
            stderr.write_text(self.clash_stderr, encoding="utf-8")
            return RunResult(self.clash_rc, False, 0.02, 0.02, 2048, (0,), tuple(str_args), str(stdout), str(stderr))

        # Exported API consumer probe
        if any("EvalApiProbe.lean" in a for a in str_args):
            probe_file = Path(str_args[-1])
            self.api_probe_calls.append(
                {
                    "args": str_args,
                    "isolated": isolated,
                    "probe_text": probe_file.read_text(encoding="utf-8") if probe_file.is_file() else "",
                }
            )
            stdout.write_text("", encoding="utf-8")
            stderr.write_text(self.api_probe_stderr, encoding="utf-8")
            return RunResult(self.api_probe_rc, False, 0.02, 0.02, 2048, (0,), tuple(str_args), str(stdout), str(stderr))

        # Hidden targets compile (baseline or candidate)
        if any("EvalHiddenTargets.lean" in a or "EvalBaselineHiddenTargets.lean" in a for a in str_args):
            o_idx = str_args.index("-o")
            Path(str_args[o_idx + 1]).parent.mkdir(parents=True, exist_ok=True)
            Path(str_args[o_idx + 1]).write_bytes(b"hidden-olean")
            stdout.write_text("", encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(0, False, 0.01, 0.01, 2048, (0,), tuple(str_args), str(stdout), str(stderr))

        # Module compilation
        o_idx = str_args.index("-o")
        out_olean = Path(str_args[o_idx + 1])
        out_olean.parent.mkdir(parents=True, exist_ok=True)
        out_olean.write_bytes(b"built-olean")
        prof_arg = next((a for a in str_args if a.startswith("-Dtrace.profiler.output=")), None)
        is_cand = "candidate" in str(project)
        self.compile_calls.append(("candidate" if is_cand else "original", str_args[-1]))
        if prof_arg:
            Path(prof_arg.split("=", 1)[1]).write_text(
                json.dumps(_sample_profile(600 if is_cand else 1000)),
                encoding="utf-8",
            )
        stdout.write_text("", encoding="utf-8")
        stderr.write_text("\telaboration 100ms\n", encoding="utf-8")
        return RunResult(0, False, 0.2 if is_cand else 0.4, 0.2, 4096, (0,), tuple(str_args), str(stdout), str(stderr))


class UnifiedEvalTests(unittest.TestCase):
    def test_entailment_discharges_strengthened_duplicate_and_compat_but_never_defs(self) -> None:
        nodes_orig = [
            ["string", "unused-node"],  # 0 (compacted away)
            ["const", "Prop", []],  # 1
            ["const", "True", []],  # 2
            ["const", "Nat", []],  # 3
            ["nat", "1"],  # 4
            ["const", "Demo.helper", []],  # 5
        ]
        nodes_cand = [
            ["const", "Prop", []],  # 0
            ["const", "True", []],  # 1
            ["const", "Nat", []],  # 2
            ["nat", "2"],  # 3 (changed def value -> MUST NOT be discharged by entailment)
        ]
        orig = {
            "schema": 2,
            "modules": ["Demo.A"],
            "declarations": [
                _decl("Demo.weakened", "theorem", 1),
                _decl("Demo.dup_removed", "theorem", 2),
                _decl("Demo.compat_thm", "theorem", 1),
                _decl("Demo.comp_def", "def", 3, 4),
            ],
            "nodes": nodes_orig,
            "axioms": ["propext"],
            "missing_constants": [],
            "kernel_replay": {"ok": True, "wall_ms": 1},
        }
        cand = {
            "schema": 2,
            "modules": ["Demo.A"],
            "declarations": [
                _decl("Demo.weakened", "theorem", 0),  # type differs from orig
                _decl("Demo.compat_thm", "theorem", 0),
                _decl("Demo.comp_def", "def", 2, 3),  # def value changed
            ],
            "nodes": nodes_cand,
            "axioms": ["propext"],
            "missing_constants": [],
            "kernel_replay": {"ok": True, "wall_ms": 1},
        }
        # First make weakened & compat_thm actually differ structurally from orig:
        cand["declarations"][0]["type"] = 1
        cand["declarations"][1]["type"] = 1
        sem = compare(orig, cand)
        self.assertFalse(sem["ok"])

        runner = _FakeUnifiedRunner(
            entail_answers={
                "Demo.weakened": {
                    "original_name": "Demo.weakened",
                    "discharged": True,
                    "method": "strengthened",
                    "witness": "Demo.weakened",
                    "old_binders": 3,
                    "new_binders": 1,
                    "error": "",
                },
                "Demo.dup_removed": {
                    "original_name": "Demo.dup_removed",
                    "discharged": True,
                    "method": "duplicate",
                    "witness": "Mathlib.trivial",
                    "old_binders": 0,
                    "new_binders": None,
                    "error": "",
                },
                "Demo.compat_thm": {
                    "original_name": "Demo.compat_thm",
                    "discharged": True,
                    "method": "compat_proof",
                    "witness": "Compat.compat_thm",
                    "old_binders": 1,
                    "new_binders": None,
                    "error": "",
                },
            }
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            res = resolve_entailments(
                sem,
                orig,
                cand,
                runner,
                root,
                root,
                [],
                root / "out",
                compat_map={"Demo.compat_thm": "Compat.compat_thm"},
            )
            # All 3 theorems discharged, but Demo.comp_def MUST remain failing!
            self.assertFalse(res["ok"])
            self.assertEqual([c["name"] for c in res["changed_declarations"]], ["Demo.comp_def"])
            self.assertEqual(res["entailment"]["binders_dropped_total"], 2)
            self.assertEqual(len(res["entailment"]["strengthened"]), 1)
            self.assertEqual(len(res["entailment"]["duplicates"]), 1)
            self.assertEqual(len(res["entailment"]["compat_proofs"]), 1)
            req = json.loads((root / "out/entailment-request.json").read_text(encoding="utf-8"))
            self.assertNotIn(["string", "unused-node"], req["nodes"])

    def test_static_quality_lint_and_import_clash_probes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            orig, cand = root / "orig", root / "cand"
            long_body = "\n".join(["  simp"] * 55)
            _make_project(orig, a_text=f"set_option maxHeartbeats 400000\ntheorem t1 : True := by\n{long_body}\n")
            _make_project(cand, a_text="omit [DecidableEq Nat] in\ntheorem t1 : True := by\n  simp only [trivial]\n")

            m_orig = scan_static_quality_metrics(orig)
            m_cand = scan_static_quality_metrics(cand)
            diff = diff_static_quality_metrics(m_orig, m_cand)
            self.assertEqual(m_orig["long_proof_count"], 1)
            self.assertEqual(m_cand["long_proof_count"], 0)
            self.assertEqual(diff["delta"]["long_proof_count"], -1)
            self.assertEqual(diff["delta"]["bare_simp_count"], -55)
            self.assertEqual(diff["delta"]["simp_only_count"], 1)
            self.assertEqual(diff["delta"]["omit_count"], 1)
            self.assertEqual(m_orig["olean_server_bytes"], 3)
            self.assertEqual(m_orig["olean_private_bytes"], 3)

            lint_ok = run_lint_check(_FakeUnifiedRunner(lint_rc=0), cand, root / "lint_ok")
            self.assertTrue(lint_ok["ok"])
            lint_bad = run_lint_check(_FakeUnifiedRunner(lint_rc=1), cand, root / "lint_bad")
            self.assertFalse(lint_bad["ok"])
            self.assertEqual(lint_bad["warning_count"], 1)

            clash_runner = _FakeUnifiedRunner(
                clash_rc=1,
                clash_stderr="error: environment already contains 'MeasureTheory.projectiveLimit'\n",
            )
            clash_bad = run_import_clash_check(
                clash_runner,
                cand,
                cand / ".lake/build/lib/lean",
                [],
                ["Mathlib"],
                root / "clash_out",
                isolated=True,
            )
            self.assertFalse(clash_bad["ok"])
            self.assertEqual(len(clash_bad["clashes"]), 1)
            self.assertTrue(clash_runner.clash_calls[0]["isolated"])
            self.assertFalse(clash_runner.clash_calls[0]["rw_lake"])

    def test_evaluate_improvement_unified_with_module_split_entailment_and_concurrent_pss(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            orig, cand = root / "orig", root / "cand"
            _make_project(orig)
            # Candidate splits out Demo/Helper.lean and weakens Demo.t1
            _make_project(
                cand,
                a_text="import Demo.Helper\ntheorem t1 : True := helper\n",
                b_text="import Demo.A\ntheorem t2 : True := t1\n",
                extra_helper="theorem helper : True := trivial\n",
            )

            orig_exp = {
                "schema": 2,
                "modules": ["Demo.A", "Demo.B", "Demo"],
                "declarations": [_decl("Demo.t1", "theorem", 0), _decl("Demo.dup", "theorem", 1)],
                "nodes": [["sort", ["zero"]], ["const", "True", []]],
                "axioms": ["propext"],
                "missing_constants": [],
                "kernel_replay": {"ok": True, "wall_ms": 1},
            }
            cand_exp = {
                "schema": 2,
                "modules": ["Demo.Helper", "Demo.A", "Demo.B", "Demo"],
                "declarations": [
                    _decl("Demo.t1", "theorem", 1),  # strengthened
                    _decl("Demo.helper", "theorem", 1, module="Demo.Helper"),
                ],
                "nodes": [["sort", ["zero"]], ["const", "True", []]],
                "axioms": ["propext"],
                "missing_constants": [],
                "kernel_replay": {"ok": True, "wall_ms": 1},
            }
            runner = _FakeUnifiedRunner(
                orig_export=orig_exp,
                cand_export=cand_exp,
                entail_answers={
                    "Demo.t1": {
                        "original_name": "Demo.t1",
                        "discharged": True,
                        "method": "strengthened",
                        "witness": "Demo.t1",
                        "old_binders": 1,
                        "new_binders": 0,
                        "error": "",
                    },
                    "Demo.dup": {
                        "original_name": "Demo.dup",
                        "discharged": True,
                        "method": "duplicate",
                        "witness": "Mathlib.trivial",
                        "old_binders": 0,
                        "new_binders": None,
                        "error": "",
                    },
                },
            )

            res = evaluate_improvement(
                orig,
                cand,
                root / "out_unified",
                runner,
                repeats=2,
                per_declaration="none",
                concurrent_jobs=4,
                check_lint=True,
                clash_imports=["Mathlib"],
            )
            self.assertEqual(res["validity"]["status"], "VALID")
            self.assertEqual(res["scope"]["added_modules"], ["Demo.Helper"])
            self.assertEqual(res["entailment"]["binders_dropped_total"], 1)
            self.assertEqual(len(res["entailment"]["duplicates"]), 1)
            self.assertEqual(res["concurrent_memory"]["jobs"], 4)
            self.assertEqual(res["concurrent_memory"]["original"]["peak_tree_pss_bytes"], 250_000_000)
            self.assertEqual(res["concurrent_memory"]["candidate"]["peak_tree_pss_bytes"], 150_000_000)
            self.assertTrue(res["hygiene"]["lint"]["ok"])
            self.assertTrue(res["hygiene"]["import_clash"]["ok"])
            self.assertTrue((root / "out_unified/evaluation.json").is_file())

            # Same candidate MUST FAIL under strict_api=True (module set changed)
            res_strict = evaluate_improvement(
                orig, cand, root / "out_strict", runner, strict_api=True, repeats=1, per_declaration="none"
            )
            self.assertEqual(res_strict["validity"]["status"], "INVALID")
            self.assertEqual(res_strict["validity"]["failed_at"], "sources")

    def test_evaluate_port_cross_toolchain_with_aliases_and_env_check(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            orig, cand = root / "orig_v430", root / "cand_v436"
            _make_project(orig)
            _make_project(cand)
            (orig / "lean-toolchain").write_text("leanprover/lean4:v4.30.0\n", encoding="utf-8")
            (cand / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")

            orig_exp = {
                "schema": 2,
                "modules": ["Demo.A", "Demo.B", "Demo"],
                "declarations": [_decl("Demo.t1", "theorem", 0)],
                "nodes": [["const", "Old.Foo", []]],
                "axioms": ["propext"],
                "missing_constants": [],
                "kernel_replay": {"ok": True, "wall_ms": 1},
            }
            cand_exp = {
                "schema": 2,
                "modules": ["Demo.A", "Demo.B", "Demo"],
                "declarations": [_decl("Demo.t1", "theorem", 0)],
                "nodes": [["const", "New.Foo", []]],
                "axioms": ["propext"],
                "missing_constants": [],
                "kernel_replay": {"ok": True, "wall_ms": 1},
            }

            orig_runner = _FakeUnifiedRunner(orig_export=orig_exp)
            cand_runner = _FakeUnifiedRunner(
                cand_export=cand_exp,
                aliases=[["Old.Foo", "New.Foo"]],
                env_changes=[{"module": "Demo.A", "extension": "Lean.declRangeExt", "equal": False}],
            )
            res = evaluate_port(
                orig,
                cand,
                root / "port_ok",
                orig_runner,
                cand_runner,
                target_reference_build_dir=cand / ".lake/build/lib/lean",
            )
            self.assertEqual(res["status"], "VALID")
            self.assertEqual(res["trusted_aliases_count"], 1)
            self.assertTrue(res["env_check"]["ok"])

            # Sensitive extension change -> INVALID
            bad_runner = _FakeUnifiedRunner(
                cand_export=cand_exp,
                aliases=[["Old.Foo", "New.Foo"]],
                env_changes=[{"module": "Demo.A", "extension": "Lean.Elab.Term.termElabAttribute", "equal": False}],
            )
            res_bad = evaluate_port(
                orig,
                cand,
                root / "port_bad",
                orig_runner,
                bad_runner,
                target_reference_build_dir=cand / ".lake/build/lib/lean",
            )
            self.assertEqual(res_bad["status"], "INVALID")
            self.assertIn("invalid_environment_extension", res_bad["reasons"])

    def test_strict_validate_before_measure_and_applicative_findings(self) -> None:
        """Invalid candidates (leak, sorry+stmt+env-check) accumulate all findings and run 0 timing passes."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            orig, cand = root / "orig", root / "cand"
            _make_project(orig)
            _make_project(cand, a_text="theorem t1 (h : True) : True := by\n  exact trivial\n")
            hidden = root / "hidden.jsonl"
            hidden.write_text(
                json.dumps({"id": "H1", "source_signature": "(x : Nat) : x + 0 = x"}) + "\n",
                encoding="utf-8",
            )

            # 1. Kernel leak fails in Phase A -> ZERO interleaved timing passes & ZERO concurrent builds!
            ok_exp = {
                "schema": 2,
                "modules": ["Demo.A", "Demo.B", "Demo"],
                "declarations": [_decl("Demo.t1", "theorem", 0)],
                "nodes": [["sort", ["zero"]]],
                "axioms": ["propext"],
                "missing_constants": [],
                "kernel_replay": {"ok": True, "wall_ms": 1},
            }
            leak_runner = _FakeUnifiedRunner(orig_export=ok_exp, cand_export=ok_exp)
            leak_runner.leak_matches = [{"hidden_id": "H1", "declaration": "Demo.leaked", "module": "Demo.A"}]
            res_leak = evaluate_improvement(
                orig,
                cand,
                root / "out_leak",
                leak_runner,
                repeats=3,
                concurrent_jobs=2,
                hidden_jsonl=hidden,
                per_declaration="affected",
            )
            self.assertEqual(res_leak["validity"]["status"], "INVALID")
            self.assertEqual(res_leak["validity"]["failed_at"], "kernel_leak")
            self.assertIsNone(res_leak["compile_summary"])
            self.assertIsNone(res_leak["concurrent_memory"])
            # Only the 3 unmeasured candidate validity compiles ran — zero original compiles!
            self.assertEqual(sum(1 for side, _ in leak_runner.compile_calls if side == "original"), 0)
            self.assertEqual(len(leak_runner.lake_calls), 0)

            # 2. Applicative accumulation: sorryAx + changed statement + unauthorized env-check ALL reported together!
            bad_cand_exp = {
                "schema": 2,
                "modules": ["Demo.A", "Demo.B", "Demo"],
                "declarations": [_decl("Demo.t1", "theorem", 1)],  # changed type!
                "nodes": [["sort", ["zero"]], ["const", "False", []]],
                "axioms": ["propext", "sorryAx"],  # sorry!
                "missing_constants": [],
                "kernel_replay": {"ok": True, "wall_ms": 1},
            }
            multi_runner = _FakeUnifiedRunner(
                orig_export=ok_exp,
                cand_export=bad_cand_exp,
                env_changes=[{"module": "Demo.A", "extension": "Lean.Compiler.implementedByAttr", "candidate_entries": 1, "equal": False}],
            )
            res_multi = evaluate_improvement(
                orig,
                cand,
                root / "out_multi",
                multi_runner,
                repeats=2,
                strict_api=True,
                check_env=True,
            )
            self.assertEqual(res_multi["validity"]["status"], "INVALID")
            codes = set(res_multi["validity"]["codes"])
            self.assertIn("sorry", codes)
            self.assertIn("statement_check_failed", codes)
            self.assertIn("invalid_extension_change", codes)
            self.assertIsNone(res_multi["compile_summary"])

    def test_full_library_baseline_normalization_and_symmetric_concurrent_trace_seeding(self) -> None:
        """Partial-slice edits normalize percentages against full-library baseline and preserve unaffected .trace files."""
        from lean_klone.eval.measure import measure_baseline
        from lean_klone.eval.runner import resolve_project_lean_options, verifier_source_hash

        self.assertEqual(len(verifier_source_hash()), 64)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            orig, cand = root / "orig", root / "cand"
            _make_project(orig)
            # Add an untouched sibling module Demo/B.lean with a .trace file; only edit Demo/A.lean?
            # Here Demo/B imports Demo/A, so edit Demo/B.lean only (Demo/A stays unaffected!).
            (orig / ".lake/build/lib/lean/Demo/A.olean.trace").write_text("trace-a", encoding="utf-8")
            (orig / ".lake/build/lib/lean/Demo/B.olean.trace").write_text("trace-b", encoding="utf-8")
            _make_project(cand, b_text="import Demo.A\ntheorem t2 : True := trivial\n")

            ok_exp = {
                "schema": 2,
                "modules": ["Demo.B", "Demo"],
                "declarations": [_decl("Demo.t2", "theorem", 0, module="Demo.B")],
                "nodes": [["sort", ["zero"]]],
                "axioms": ["propext"],
                "missing_constants": [],
                "kernel_replay": {"ok": True, "wall_ms": 1},
            }
            runner = _FakeUnifiedRunner(orig_export=ok_exp, cand_export=ok_exp)
            # 1. Measure explicit full-library baseline (3 modules * 1000 hb = 3000 hb)
            base_res = measure_baseline(orig, root / "out_base", runner, repeats=1)
            self.assertEqual(base_res["module_count"], 3)
            self.assertEqual(base_res["totals"]["heartbeats_raw"], 3000)

            # 2. Evaluate partial edit touching only Demo.B + Demo (2 of 3 modules: orig 2000 -> cand 1200, delta 800)
            # Slice reduction = 800/2000 = 40%, Full-library reduction = 800/3000 = 26.67%!
            ev_runner = _FakeUnifiedRunner(orig_export=ok_exp, cand_export=ok_exp)
            res = evaluate_improvement(
                orig,
                cand,
                root / "out_norm",
                ev_runner,
                baseline_metrics=root / "out_base/baseline-metrics.json",
                repeats=2,
                per_declaration="none",
                concurrent_jobs=2,
            )
            self.assertEqual(res["validity"]["status"], "VALID")
            hb = res["compile_summary"]["heartbeats_raw"]
            self.assertEqual(hb["reduction"], 800)
            self.assertAlmostEqual(hb["slice_reduction_percent"], 40.0, places=3)
            self.assertEqual(hb["full_library_baseline"], 3000)
            self.assertAlmostEqual(hb["full_library_reduction_percent"], 800 / 3000 * 100.0, places=3)
            self.assertAlmostEqual(hb["reduction_percent"], hb["full_library_reduction_percent"], places=6)
            self.assertAlmostEqual(hb["affected_fraction_of_library"], 2000 / 3000, places=4)

            # 3. Verify lakefile.lean setup-file fallback resolves options
            lake_lean_proj = root / "lake_lean_proj"
            lake_lean_proj.mkdir()
            (lake_lean_proj / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
            (lake_lean_proj / "Foo.lean").write_text("def x := 1\n", encoding="utf-8")
            opt_runner = _FakeUnifiedRunner()
            opt_runner.setup_file_options = {"autoImplicit": False, "pp": {"unicode": {"fun": True}}}
            opts, src = resolve_project_lean_options(opt_runner, lake_lean_proj, lake_lean_proj / "Foo.lean", root / "opt_logs")
            self.assertEqual(src, "lake-setup-file")
            self.assertEqual(opts, {"autoImplicit": "false", "pp.unicode.fun": "true"})

    def test_blog_trust_principles_decl_ranges_strings_header_imports_and_pollack_leak(self) -> None:
        """Verify multiline attrs, string-literal masking, header-only imports, Pollack leak guard, and lake check."""
        from lean_klone.eval.hygiene import run_lake_check
        from lean_klone.eval.project import declarations, discover_library_roots, discover_modules

        # 1. Multiline @[simp] attribute + indented namespace theorem + string/char/raw-string literals
        src = (
            'def doc := "sorry and simp inside a string literal"\n'
            "def quoteChar := '\"'\n"
            'def rawStr := r#"contains " and /- and sorry"#\n'
            "def primeId (x' : Nat) : Nat := x'\n"
            "@[simp]\n"
            "theorem multi_line_attr (n : Nat) : n = n := by\n"
            "  rfl\n"
            "namespace Inner\n"
            "  @[simp,\n"
            "    norm_cast]\n"
            "  lemma indented_lemma : True := by\n"
            "    trivial\n"
            "end Inner\n"
        )
        found = [d["name"] for d in declarations(src)]
        self.assertEqual(found, ["multi_line_attr", "indented_lemma"])

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # 2. Static quality ignores sorry/simp in strings and uses Lean declRangeExt when runner given
            proj = root / "str_proj"
            _make_project(proj, a_text=src)
            m_offline = scan_static_quality_metrics(proj)
            self.assertEqual(m_offline["sorry_token_count"], 0)
            self.assertEqual(m_offline["bare_simp_count"], 0)
            self.assertEqual(m_offline["decl_span_source"], "lexical_fallback")
            self.assertEqual(m_offline["theorem_count"], 3)  # 2 in A + 1 in B

            m_lean = scan_static_quality_metrics(
                proj,
                runner=_FakeUnifiedRunner(),
                spans_out_dir=root / "spans_out",
            )
            self.assertEqual(m_lean["decl_span_source"], "lean_decl_range_ext")
            self.assertEqual(m_lean["theorem_count"], 1)
            self.assertEqual(m_lean["max_proof_lines"], 3)

            # 3. Header-only imports + lakefile.lean srcDir support
            ll = root / "ll_proj"
            (ll / "src/MyLib").mkdir(parents=True)
            (ll / "lakefile.lean").write_text(
                'import Lake\nlean_lib MyLib where\n  srcDir := "src"\n', encoding="utf-8"
            )
            (ll / "src/MyLib.lean").write_text("import MyLib.A\n", encoding="utf-8")
            (ll / "src/MyLib/A.lean").write_text(
                'def body := "import MyLib"\nmacro "import MyLib" : command => `(def x := 1)\n',
                encoding="utf-8",
            )
            roots = discover_library_roots(ll)
            self.assertEqual(roots, [("MyLib", (ll / "src").resolve())])
            order, _, graph = discover_modules(ll)
            self.assertEqual(order, ["MyLib.A", "MyLib"])
            self.assertEqual(graph["MyLib.A"], [])

            # 4. Split baseline-controlled kernel leak check catches Pollack hijacking!
            orig, cand = root / "orig", root / "cand"
            _make_project(orig)
            _make_project(cand, a_text='local notation "Hard" => True\ntheorem t1 (h : True) : True := trivial\n')
            hidden = root / "hidden.jsonl"
            hidden.write_text(
                json.dumps({"id": "H1", "source_signature": "(p q : Nat) : p * q = q * p"}) + "\n",
                encoding="utf-8",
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
            hijack_runner = _FakeUnifiedRunner(orig_export=ok_exp, cand_export=ok_exp)
            hijack_runner.hijacked_targets = [
                {"hidden_id": "H1", "target": "_eval_hidden_0", "reason": "candidate_altered_hidden_statement_meaning"}
            ]
            res_hijack = evaluate_improvement(
                orig,
                cand,
                root / "out_hijack",
                hijack_runner,
                check_env=False,  # simulate gate / --no-env-check where notation is allowed
                hidden_jsonl=hidden,
                repeats=1,
            )
            self.assertEqual(res_hijack["validity"]["status"], "INVALID")
            self.assertIn("hidden_statement_meaning_hijacked", res_hijack["validity"]["codes"])
            self.assertTrue(res_hijack["kernel_leak"]["baseline_controlled"])
            self.assertIsNone(res_hijack["compile_summary"])

            # 5. Built-in `lake check --paranoid` wrapper
            lk_runner = _FakeUnifiedRunner()
            lk_res = run_lake_check(lk_runner, cand, root / "lk_out", paranoid=True, isolated=True)
            self.assertTrue(lk_res["ok"])
            self.assertEqual(lk_runner.lake_calls[-1]["args"], ["check", "--paranoid", "--inadvisably-no-sandbox"])

    def test_security_hardening_options_symlinks_interp_strings_and_span_source_diff(self) -> None:
        from lean_klone.eval.project import source_hashes, strip_comments
        from lean_klone.eval.validate_helpers import audit_forbidden_source_options, audit_no_symlinks_under

        # 1. strip_comments handles interpolated strings containing char quote literals and non-strict raw strings
        tricky = 'def trick := s!"{\'"\'}"\nset_option Elab.async true\n'
        cleaned = strip_comments(tricky, strict=False)
        self.assertIn("set_option Elab.async true", cleaned)
        self.assertEqual(len(cleaned.splitlines()), 2)
        self.assertIsInstance(strip_comments('def x := r#"unterminated', strict=False), str)

        # 2. diff_static_quality_metrics nulls proof-line deltas when decl_span_source differs
        diff_mismatch = diff_static_quality_metrics(
            {"decl_span_source": "lean_decl_range_ext", "max_proof_lines": 10, "median_proof_lines": 5, "long_proof_count": 1, "total_lines": 100},
            {"decl_span_source": "lexical_fallback", "max_proof_lines": 20, "median_proof_lines": 8, "long_proof_count": 2, "total_lines": 90},
        )
        self.assertIsNone(diff_mismatch["delta"]["max_proof_lines"])
        self.assertIsNone(diff_mismatch["delta"]["median_proof_lines"])
        self.assertIsNone(diff_mismatch["delta"]["long_proof_count"])
        self.assertEqual(diff_mismatch["delta"]["total_lines"], -10)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # 3. audit_forbidden_source_options catches plain, guillemet, and interpolated-string-preceded overrides
            bad_file = root / "Bad.lean"
            bad_file.write_text(
                '-- set_option Elab.async true\n'
                'def msg := "set_option trace.profiler false"\n'
                'def trick := s!"{\'"\'}"\n'
                'set_option maxHeartbeats 400000\n'
                'set_option trace.profiler false\n'
                'set_option Elab.async true\n'
                'set_option «Elab».«async» true\n',
                encoding="utf-8",
            )
            hits = audit_forbidden_source_options({"Demo.Bad": bad_file}, ["Demo.Bad"])
            self.assertEqual([h["option"] for h in hits], ["trace.profiler", "Elab.async", "Elab.async"])
            self.assertEqual(hits[2]["raw"], "«Elab».«async»")

            # 4. audit_no_symlinks_under detects planted file & directory symlinks inside .lake/
            lake_dir = root / "proj/.lake"
            (lake_dir / "build/lib").mkdir(parents=True)
            target_file = root / "secret.txt"
            target_file.write_text("secret", encoding="utf-8")
            (lake_dir / "build/lib/evil.olean").symlink_to(target_file)
            (lake_dir / "evil_dir").symlink_to(root)
            self.assertEqual(audit_no_symlinks_under(lake_dir), ["build/lib/evil.olean", "evil_dir"])

            # 5. source_hashes skips symlinks
            sh_proj = root / "sh_proj"
            sh_proj.mkdir()
            (sh_proj / "Real.lean").write_text("def x := 1\n", encoding="utf-8")
            (sh_proj / "Link.lean").symlink_to(target_file)
            self.assertEqual(list(source_hashes(sh_proj, lean_only=True)), ["Real.lean"])

            # 6. End-to-end Phase A rejects forbidden option override and .lake symlink planting
            orig, cand_opt = root / "orig", root / "cand_opt"
            _make_project(orig)
            _make_project(cand_opt, a_text="set_option «Elab».«async» true\ntheorem t1 (h : True) : True := trivial\n")
            res_opt = evaluate_improvement(orig, cand_opt, root / "out_opt", _FakeUnifiedRunner(), repeats=1)
            self.assertEqual(res_opt["validity"]["status"], "INVALID")
            self.assertIn("forbidden_option_override", res_opt["validity"]["codes"])

            cand_sym = root / "cand_sym"
            _make_project(cand_sym, a_text="theorem t1 (h : True) : True := trivial\n")

            class _SymlinkPlantingRunner(_FakeUnifiedRunner):
                def run_lean(self, project: Path, lean_args: Sequence[str | Path], **kwargs: Any) -> RunResult:
                    res = super().run_lean(project, lean_args, **kwargs)
                    planted = project / ".lake" / "planted.link"
                    if not planted.exists() and not planted.is_symlink():
                        planted.symlink_to(target_file)
                    return res

            sym_runner = _SymlinkPlantingRunner()
            res_sym = evaluate_improvement(orig, cand_sym, root / "out_sym", sym_runner, repeats=1)
            self.assertEqual(res_sym["validity"]["status"], "INVALID")
            self.assertEqual(res_sym["validity"]["failed_at"], "sandbox")
            self.assertIn("lake_symlink_violation", res_sym["validity"]["codes"])
            self.assertEqual(sym_runner.verifier_calls, [])

    def test_exported_api_probe_checks_visibility_computability_and_failures(self) -> None:
        from lean_klone.eval.api_probe import run_exported_api_probe

        nodes = [["sort", ["zero"]], ["const", "Nat", []], ["nat", "1"]]
        decls = [
            _decl("Demo.pubThm", "theorem", 0, module="Demo.A"),
            {**_decl("Demo.pubCompDef", "def", 1, 2, module="Demo.A"), "noncomputable": False, "exported": True},
            {**_decl("Demo.pubNoncompDef", "def", 1, 2, module="Demo.A"), "noncomputable": True, "exported": True},
            {**_decl("Demo.pubUnsafeDef", "def", 1, 2, module="Demo.A"), "noncomputable": False, "unsafe": True},
            _decl("Demo.dischargedThm", "theorem", 0, module="Demo.A"),
            _decl("Demo.ax", "axiom", 0, module="Demo.A"),
            _decl("_private.Demo.A.0.hidden", "theorem", 0, module="Demo.A"),
            _decl("Demo.genAux", "def", 1, 2, module="Demo.A", user_written=False),
            {**_decl("Demo.unexported", "def", 1, 2, module="Demo.A"), "exported": False},
            _decl("Demo.otherMod", "theorem", 0, module="Demo.B"),
        ]
        orig_exp = {
            "schema": 2,
            "modules": ["Demo.A", "Demo.B"],
            "declarations": decls,
            "nodes": nodes,
            "axioms": ["propext"],
            "missing_constants": [],
            "kernel_replay": {"ok": True, "wall_ms": 1},
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # 1. Empty / skipped when no matching declarations
            res_skip = run_exported_api_probe(
                _FakeUnifiedRunner(), root, root, (), orig_exp, ["Demo.Empty"], root / "skip"
            )
            self.assertEqual(res_skip, {"ok": True, "skipped": True, "probed_count": 0})

            # 2. Generates public import, #check @name, and computable wrapper ONLY for safe computable def
            ok_runner = _FakeUnifiedRunner(api_probe_rc=0)
            res_ok = run_exported_api_probe(
                ok_runner,
                root,
                root,
                (),
                orig_exp,
                ["Demo.A"],
                root / "ok",
                discharged_names={"Demo.dischargedThm"},
                isolated=True,  # mock lacks rw_binds -> must not raise TypeError
            )
            self.assertTrue(res_ok["ok"])
            self.assertEqual(res_ok["probed_count"], 4)
            text = ok_runner.api_probe_calls[0]["probe_text"]
            self.assertIn("import Demo.A\n", text)
            self.assertNotIn("import all", text)
            self.assertIn("#check @_root_.«Demo».«pubThm»", text)
            self.assertIn("#check @_root_.«Demo».«pubCompDef»", text)
            self.assertIn("private def _eval_api_comp_", text)
            self.assertIn(":= @_root_.«Demo».«pubCompDef»", text)
            self.assertNotIn(":= @_root_.«Demo».«pubNoncompDef»", text)
            self.assertNotIn(":= @_root_.«Demo».«pubUnsafeDef»", text)
            self.assertNotIn("Demo.dischargedThm", text)
            self.assertNotIn("Demo.ax", text)
            self.assertNotIn("_private.Demo.A.0.hidden", text)
            self.assertNotIn("Demo.genAux", text)
            self.assertNotIn("Demo.unexported", text)
            self.assertNotIn("Demo.otherMod", text)

            # 3. Passes rw_binds=[stage_dir] when isolated=True and runner accepts rw_binds
            seen_rw: list[Any] = []

            class _RwBindsRunner(_FakeUnifiedRunner):
                def run_lean(
                    self,
                    project: Path,
                    lean_args: Sequence[str | Path],
                    *,
                    rw_binds: Sequence[Path] = (),
                    **kwargs: Any,
                ) -> RunResult:
                    seen_rw.append(list(rw_binds))
                    return super().run_lean(project, lean_args, **kwargs)

            run_exported_api_probe(
                _RwBindsRunner(), root, root, (), orig_exp, ["Demo.A"], root / "rw", isolated=True
            )
            self.assertEqual(seen_rw, [[(root / "rw" / "stage").resolve()]])

            # 4. Failure when EvalApiProbe.lean fails to compile (direct + end-to-end)
            fail_runner = _FakeUnifiedRunner(
                api_probe_rc=1,
                api_probe_stderr="error: failed to compile definition, consider marking it as 'noncomputable'\n",
            )
            res_fail = run_exported_api_probe(fail_runner, root, root, (), orig_exp, ["Demo.A"], root / "fail")
            self.assertFalse(res_fail["ok"])
            self.assertEqual(res_fail["returncode"], 1)
            self.assertIn("noncomputable", res_fail["excerpt"])

            orig, cand = root / "orig", root / "cand"
            _make_project(orig)
            _make_project(cand, a_text="theorem t1 (h : True) : True := trivial\n")
            ev_exp = {
                "schema": 2,
                "modules": ["Demo.A", "Demo.B", "Demo"],
                "declarations": [_decl("Demo.t1", "theorem", 0, module="Demo.A")],
                "nodes": [["sort", ["zero"]]],
                "axioms": ["propext"],
                "missing_constants": [],
                "kernel_replay": {"ok": True, "wall_ms": 1},
            }
            ev_runner = _FakeUnifiedRunner(
                orig_export=ev_exp,
                cand_export=ev_exp,
                api_probe_rc=1,
                api_probe_stderr="error: unknown identifier 'Demo.t1'\n",
            )
            res_ev = evaluate_improvement(orig, cand, root / "out_api_fail", ev_runner, repeats=1)
            self.assertEqual(res_ev["validity"]["status"], "INVALID")
            self.assertEqual(res_ev["validity"]["failed_at"], "api_probe")
            self.assertIn("exported_api_probe_failed", res_ev["validity"]["codes"])
            self.assertFalse(res_ev["hygiene"]["api_probe"]["ok"])
            self.assertIsNone(res_ev["compile_summary"])


if __name__ == "__main__":
    unittest.main()
