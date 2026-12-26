"""Unit tests for `lean_klone.eval.measure` and `lean_klone.eval.project`."""

from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path
from typing import Any, Sequence

from lean_klone.eval.measure import (
    InvalidCandidate,
    compute_affected_modules,
    measure_candidate,
    parse_compile_metrics,
    parse_heartbeat_profile,
    snapshot_candidate_sources,
)
from lean_klone.eval.project import (
    discover_library_roots,
    discover_modules,
    flatten_options,
    read_lean_options,
)
from lean_klone.eval.runner import FileLock, InboxEvalRunner, RunResult


def _make_demo_project(root: Path, *, a_body: str = "def a : Nat := 1", b_body: str = "def b : Nat := a") -> None:
    (root / "Demo").mkdir(parents=True, exist_ok=True)
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
    (root / "lakefile.toml").write_text(
        'name = "demo"\n[leanOptions]\npp.unicode.fun = true\nautoImplicit = false\n\n[[lean_lib]]\nname = "Demo"\n',
        encoding="utf-8",
    )
    (root / "Demo.lean").write_text("import Demo.A\nimport Demo.B\n", encoding="utf-8")
    (root / "Demo/A.lean").write_text(f"{a_body}\n", encoding="utf-8")
    (root / "Demo/B.lean").write_text(f"import Demo.A\n{b_body}\n", encoding="utf-8")
    (root / "Demo/C.lean").write_text("def c : Nat := 3\n", encoding="utf-8")
    build = root / ".lake/build/lib/lean/Demo"
    build.mkdir(parents=True, exist_ok=True)
    for mod in ("Demo.olean", "Demo/A.olean", "Demo/B.olean", "Demo/C.olean"):
        (root / ".lake/build/lib/lean" / mod).write_bytes(b"fake-olean")


def _sample_profile(hb_raw: int) -> dict[str, Any]:
    # Frame 0: runFrontend (must be excluded even with large weight)
    # Frame 1: Elab.command (root)
    # Frame 2: tactic (child of Elab.command -> counted under Elab.command)
    # Lean v4.34 multiplies heartbeats by 1000.
    half = hb_raw // 2
    rem = hb_raw - half
    return {
        "threads": [
            {
                "stringArray": ["runFrontend", "Elab.command: foo", "tactic: simp"],
                "funcTable": {"name": [0, 1, 2]},
                "frameTable": {"func": [0, 1, 2]},
                "stackTable": {"frame": [0, 1, 2], "prefix": [None, 0, 1]},
                "samples": {"stack": [0, 1, 2], "weight": [999999000, half * 1000, rem * 1000]},
            }
        ]
    }


class _FakeMeasureRunner:
    pin_cpu = True
    cpu = 0

    def __init__(
        self,
        *,
        fail_build_module: str | None = None,
        candidate_sorry: bool = False,
        candidate_changed_type: bool = False,
        crash_inspector: bool = False,
        cand_per_decl_hb: int = 800,
    ) -> None:
        self.fail_build_module = fail_build_module
        self.candidate_sorry = candidate_sorry
        self.candidate_changed_type = candidate_changed_type
        self.crash_inspector = crash_inspector
        self.cand_per_decl_hb = cand_per_decl_hb
        self.compile_calls: list[tuple[str, str]] = []
        self.compile_call_details: list[dict[str, Any]] = []
        self.per_decl_calls: list[dict[str, Any]] = []
        self.inspector_isolated_flags: list[bool] = []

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
        rw_binds: Sequence[Path] = (),
        rw_lake: bool = False,
    ) -> RunResult:
        del lean_paths, cwd, timeout, ro_binds
        str_args = [str(a) for a in args]
        stdout.parent.mkdir(parents=True, exist_ok=True)
        stderr.parent.mkdir(parents=True, exist_ok=True)

        if subcommand == "inspect":
            self.inspector_isolated_flags.append(isolated)
            if self.crash_inspector:
                stdout.write_text("", encoding="utf-8")
                stderr.write_text("boom\n", encoding="utf-8")
                return RunResult(1, False, 0.01, 0.01, 1024, (0,), (subcommand, *str_args), str(stdout), str(stderr))
            out_path = Path(str_args[1])
            mods = str_args[2:]
            is_cand = "candidate" in str(project)
            type_idx = 1 if (is_cand and self.candidate_changed_type) else 0
            axioms = ["propext", "sorryAx"] if (is_cand and self.candidate_sorry) else ["propext"]
            payload = {
                "schema": 2,
                "modules": mods,
                "declarations": [
                    {
                        "name": f"{m}.thm",
                        "module": m,
                        "kind": "theorem",
                        "levels": [],
                        "type": type_idx,
                        "value": None,
                        "unsafe": False,
                        "partial": False,
                        "extra": None,
                        "origin": {
                            "meta": False,
                            "structure_projections": [],
                            "has_declaration_ranges": True,
                            "generated": False,
                            "user_written": True,
                        },
                    }
                    for m in mods
                ],
                "nodes": [["sort", ["zero"]], ["const", "False", []]],
                "axioms": axioms,
                "missing_constants": [],
                "kernel_replay": {"ok": True, "wall_ms": 2},
            }
            out_path.write_text(json.dumps(payload), encoding="utf-8")
            stdout.write_text("EVAL_INSPECTOR_OK\n", encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(0, False, 0.02, 0.02, 2048, (0,), (subcommand, *str_args), str(stdout), str(stderr))

        if subcommand == "defeq":
            req_path = Path(str_args[0])
            out_path = Path(str_args[1])
            req = json.loads(req_path.read_text(encoding="utf-8"))
            ans = [
                {
                    "original_name": c["original_name"],
                    "name": c["name"],
                    "fields": [{"field": f, "equal": False, "error": "", "proof_helpers_restated": False} for f in c["fields"]],
                }
                for c in req["checks"]
            ]
            out_path.write_text(json.dumps(ans), encoding="utf-8")
            stdout.write_text("EVAL_DEFEQ_OK\n", encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(0, False, 0.01, 0.01, 1024, (0,), (subcommand, *str_args), str(stdout), str(stderr))

        if subcommand == "env-check":
            out_path = Path(str_args[2])
            out_path.write_text(json.dumps({"schema": 1, "changes": [], "inventory": []}), encoding="utf-8")
            stdout.write_text("", encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(0, False, 0.01, 0.01, 1024, (0,), (subcommand, *str_args), str(stdout), str(stderr))

        if subcommand == "per-decl":
            assert "Elab.async=false" in str_args[3:], f"expected Elab.async=false in {str_args}"
            mod_name = str_args[1]
            out_path = Path(str_args[2])
            self.per_decl_calls.append(
                {
                    "side": "candidate" if "candidate" in str(project) else "original",
                    "module": mod_name,
                    "isolated": isolated,
                    "rw_lake": rw_lake,
                    "rw_binds": [str(p) for p in rw_binds],
                    "out_path": str(out_path),
                }
            )
            hb = self.cand_per_decl_hb if "candidate" in str(project) else 1200
            out_path.write_text(
                json.dumps(
                    {
                        "schema": 1,
                        "module": mod_name,
                        "total_heartbeats_raw": hb,
                        "errors": [],
                        "commands": [
                            {
                                "index": 0,
                                "kind": "Lean.Parser.Command.declaration",
                                "line": 1,
                                "heartbeats_raw": hb,
                                "nanoseconds": 500000,
                                "declarations": [f"{mod_name}.thm"],
                                "new_constants": 1,
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            stdout.write_text("", encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(0, False, 0.02, 0.02, 1024, (0,), (subcommand, *str_args), str(stdout), str(stderr))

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
        rw_binds: Sequence[Path] = (),
        rw_lake: bool = False,
    ) -> RunResult:
        del lean_paths, cwd, timeout, ro_binds
        str_args = [str(a) for a in lean_args]
        stdout.parent.mkdir(parents=True, exist_ok=True)
        stderr.parent.mkdir(parents=True, exist_ok=True)

        # Regular module compile
        src_rel = str_args[-1]
        mod_name = ".".join(Path(src_rel).with_suffix("").parts)
        is_cand = "candidate" in str(project)
        side = "candidate" if is_cand else "original"
        self.compile_calls.append((side, mod_name))
        self.compile_call_details.append(
            {
                "side": side,
                "module": mod_name,
                "isolated": isolated,
                "rw_lake": rw_lake,
                "rw_binds": [str(p) for p in rw_binds],
                "args": str_args,
            }
        )

        if is_cand and self.fail_build_module == mod_name:
            stdout.write_text(
                json.dumps({"severity": "error", "fileName": src_rel, "pos": {"line": 1}, "data": "type mismatch"}) + "\n",
                encoding="utf-8",
            )
            stderr.write_text("", encoding="utf-8")
            return RunResult(1, False, 0.05, 0.04, 4096, (0,), tuple(str_args), str(stdout), str(stderr))

        o_idx = str_args.index("-o")
        Path(str_args[o_idx + 1]).write_bytes(b"built-olean")
        prof_arg = next((a for a in str_args if a.startswith("-Dtrace.profiler.output=")), None)
        if prof_arg is not None:
            prof_path = Path(prof_arg.split("=", 1)[1])
            hb = 700 if is_cand else 1000
            prof_path.write_text(json.dumps(_sample_profile(hb)), encoding="utf-8")
        stdout.write_text("", encoding="utf-8")
        stderr.write_text("\telaboration 250ms\n\ttype checking 0.1s\n", encoding="utf-8")
        wall = 0.2 if is_cand else 0.4
        return RunResult(0, False, wall, wall * 0.9, 8192, (0,), tuple(str_args), str(stdout), str(stderr))

    def run_lake(self, *args: Any, **kwargs: Any) -> RunResult:
        raise AssertionError("unexpected run_lake")


class MeasureAndProjectTests(unittest.TestCase):
    def test_project_discovery_options_and_cycles(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "proj"
            _make_demo_project(root)
            roots = discover_library_roots(root)
            self.assertEqual([r[0] for r in roots], ["Demo"])
            order, paths, graph = discover_modules(root)
            self.assertEqual(set(order), {"Demo", "Demo.A", "Demo.B", "Demo.C"})
            self.assertLess(order.index("Demo.A"), order.index("Demo.B"))
            self.assertLess(order.index("Demo.B"), order.index("Demo"))
            self.assertEqual(graph["Demo.B"], ["Demo.A"])
            self.assertEqual(
                read_lean_options(root),
                {"pp.unicode.fun": "true", "autoImplicit": "false"},
            )
            self.assertEqual(flatten_options({"a": {"b": 1}, "c": False}), {"a.b": 1, "c": False})

            # Cycle detection
            (root / "Demo/A.lean").write_text("import Demo.B\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                discover_modules(root)

    def test_heartbeat_profile_and_compile_metrics(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "prof.json"
            p.write_text(json.dumps(_sample_profile(1234)), encoding="utf-8")
            parsed = parse_heartbeat_profile(p)
            self.assertEqual(parsed["command_heartbeats_raw"], 1234)
            self.assertEqual(parsed["heartbeat_categories_raw"], {"Elab.command": 1234})

            bad = _sample_profile(100)
            bad["threads"][0]["samples"]["weight"][1] = -5
            p.write_text(json.dumps(bad), encoding="utf-8")
            with self.assertRaises(ValueError):
                parse_heartbeat_profile(p)

        metrics = parse_compile_metrics(
            json.dumps({"severity": "error", "data": "oops"}) + "\n",
            "\telaboration 250ms\n\timport 1.5s\n",
        )
        self.assertEqual(len(metrics["errors"]), 1)
        self.assertAlmostEqual(metrics["profile_seconds"]["elaboration"], 0.25)
        self.assertAlmostEqual(metrics["profile_seconds"]["import"], 1.5)

    def test_compute_affected_modules_and_snapshot_guards(self) -> None:
        order = ["Demo.A", "Demo.B", "Demo.C", "Demo"]
        graph = {"Demo.A": [], "Demo.B": ["Demo.A"], "Demo.C": [], "Demo": ["Demo.A", "Demo.B"]}
        affected = compute_affected_modules(order, graph, order, graph, ["Demo.A"])
        self.assertEqual(affected, ["Demo.A", "Demo.B", "Demo"])

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            orig, cand = root / "orig", root / "cand"
            _make_demo_project(orig)
            _make_demo_project(cand)
            (cand / "lakefile.toml").write_text('name = "hacked"\n', encoding="utf-8")
            with self.assertRaises(InvalidCandidate) as ctx:
                snapshot_candidate_sources(orig, cand, root / "snap")
            self.assertEqual(ctx.exception.stage, "sources")

            # Symlink guard
            _make_demo_project(cand)
            (cand / "Demo/Evil.lean").symlink_to(orig / "Demo/A.lean")
            with self.assertRaises(InvalidCandidate):
                snapshot_candidate_sources(orig, cand, root / "snap2")

    def test_measure_candidate_valid_interleaved_and_invalid_paths(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            orig, cand = root / "orig", root / "cand"
            _make_demo_project(orig)
            _make_demo_project(cand, a_body="def a : Nat := 1 -- faster")

            runner = _FakeMeasureRunner()
            res = measure_candidate(orig, cand, root / "out_valid", runner, repeats=2)
            self.assertEqual(res["validity"]["status"], "VALID")
            self.assertEqual(res["scope"]["changed_modules"], ["Demo.A"])
            # Demo.C is unaffected and excluded
            self.assertEqual(res["scope"]["affected_modules"], ["Demo.A", "Demo.B", "Demo"])
            self.assertEqual(len(res["measurements"]["original"]), 2)
            # Check ran_first alternation across (repeat + index) % 2
            p1_orig = [m["ran_first"] for m in res["measurements"]["original"][0]["modules"]]
            p1_cand = [m["ran_first"] for m in res["measurements"]["candidate"][0]["modules"]]
            p2_orig = [m["ran_first"] for m in res["measurements"]["original"][1]["modules"]]
            self.assertEqual(p1_orig, [True, False, True])
            self.assertEqual(p1_cand, [False, True, False])
            self.assertEqual(p2_orig, [False, True, False])
            self.assertTrue(res["summary"]["heartbeats_raw"]["exceeds_observed_noise"])
            self.assertIn("Demo.A", res["per_declaration"]["candidate"])

            # --only-module violation -> INVALID (sources)
            res_scope = measure_candidate(
                orig, cand, root / "out_scope", _FakeMeasureRunner(), repeats=1, only_modules=["Demo.C"]
            )
            self.assertEqual(res_scope["validity"]["status"], "INVALID")
            self.assertEqual(res_scope["validity"]["failed_at"], "sources")

            # Build failure -> INVALID (build)
            res_build = measure_candidate(
                orig, cand, root / "out_build", _FakeMeasureRunner(fail_build_module="Demo.A"), repeats=1
            )
            self.assertEqual(res_build["validity"]["status"], "INVALID")
            self.assertEqual(res_build["validity"]["failed_at"], "build")

            # sorryAx -> INVALID (statement_check)
            res_sorry = measure_candidate(
                orig, cand, root / "out_sorry", _FakeMeasureRunner(candidate_sorry=True), repeats=1
            )
            self.assertEqual(res_sorry["validity"]["status"], "INVALID")
            self.assertEqual(res_sorry["validity"]["failed_at"], "statement_check")

            # Statement change -> INVALID (statement_check)
            res_stmt = measure_candidate(
                orig, cand, root / "out_stmt", _FakeMeasureRunner(candidate_changed_type=True), repeats=1
            )
            self.assertEqual(res_stmt["validity"]["status"], "INVALID")
            self.assertEqual(res_stmt["validity"]["failed_at"], "statement_check")

            # Evaluator crash -> ERROR
            res_err = measure_candidate(
                orig, cand, root / "out_err", _FakeMeasureRunner(crash_inspector=True), repeats=1
            )
            self.assertEqual(res_err["validity"]["status"], "ERROR")
            self.assertIsNone(res_err["validity"]["valid"])

            # Isolated mode: candidate PerDecl and paired compiles run with isolated=True,
            # rw_lake=False, and dedicated rw_binds stage dirs outside .lake/; trusted Inspector runs isolated=False.
            iso_runner = _FakeMeasureRunner()
            res_iso = measure_candidate(
                orig,
                cand,
                root / "out_iso",
                iso_runner,
                repeats=1,
                per_declaration="changed",
                extra_lean_options={"maxHeartbeats": "400000"},
                isolate_candidate_build=True,
            )
            self.assertEqual(res_iso["validity"]["status"], "VALID")
            self.assertEqual(res_iso["conditions"]["lean_options"]["maxHeartbeats"], "400000")
            self.assertTrue(res_iso["conditions"]["paired_passes_isolated"])
            self.assertEqual(iso_runner.inspector_isolated_flags, [False, False])
            cand_pd = [c for c in iso_runner.per_decl_calls if c["side"] == "candidate"]
            orig_pd = [c for c in iso_runner.per_decl_calls if c["side"] == "original"]
            self.assertEqual(len(cand_pd), 1)
            self.assertTrue(cand_pd[0]["isolated"])
            self.assertFalse(cand_pd[0]["rw_lake"])
            self.assertEqual(len(cand_pd[0]["rw_binds"]), 1)
            self.assertNotIn("/.lake/", cand_pd[0]["out_path"])
            self.assertTrue(cand_pd[0]["out_path"].startswith(cand_pd[0]["rw_binds"][0]))
            self.assertFalse(orig_pd[0]["isolated"])
            # Paired timing passes isolate BOTH original and candidate symmetrically with rw_lake=False.
            paired_orig = [c for c in iso_runner.compile_call_details if c["side"] == "original" and c["isolated"]]
            paired_cand = [c for c in iso_runner.compile_call_details if c["side"] == "candidate" and c["isolated"]]
            self.assertTrue(paired_orig)
            self.assertTrue(paired_cand)
            for call in (*paired_orig, *paired_cand):
                self.assertFalse(call["rw_lake"])
                self.assertEqual(len(call["rw_binds"]), 1)

            # Stray .lean file outside library roots -> INVALID (sources)
            cand_stray = root / "cand_stray"
            _make_demo_project(cand_stray, a_body="def a : Nat := 1 -- edit")
            (cand_stray / "Smuggled.lean").write_text("axiom cheat : False\n", encoding="utf-8")
            res_stray = measure_candidate(orig, cand_stray, root / "out_stray", _FakeMeasureRunner(), repeats=1)
            self.assertEqual(res_stray["validity"]["status"], "INVALID")
            self.assertEqual(res_stray["validity"]["failed_at"], "sources")

    def test_file_lock_reentrancy_and_inbox_trust_boundary(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lock_path = Path(tmp) / "eval.lock"
            with FileLock(lock_path):
                with FileLock(lock_path) as waited:
                    self.assertEqual(waited, 0.0)

            runner = InboxEvalRunner(Path(tmp) / "inbox", lean_home=Path(tmp) / "lean", pin_cpu=False)
            stage_a = Path(tmp) / "stage_a"
            stage_b = Path(tmp) / "stage_b"
            stage_a.mkdir()
            stage_b.mkdir()
            env = runner._build_inbox_env(
                isolated=True, rw_lake=False, ro_binds=[Path(tmp)], rw_binds=[stage_a, stage_b]
            )
            self.assertEqual(env["INBOX_RW_LAKE"], "0")
            self.assertEqual(env["LEAN_NUM_THREADS"], "1")
            self.assertIn(str(Path(tmp).resolve()), env["INBOX_RO"])
            self.assertEqual(env["INBOX_RW_BINDS"], f"{stage_a.resolve()}\n{stage_b.resolve()}")
            self.assertEqual(env["INBOX_OUT_DIR"], str(stage_a.resolve()))

            # Isolated run with cwd != project must fail closed
            with self.assertRaises(ValueError):
                runner.run_lean(
                    Path(tmp) / "proj",
                    ["--version"],
                    cwd=Path(tmp) / "other",
                    stdout=Path(tmp) / "out",
                    stderr=Path(tmp) / "err",
                    isolated=True,
                )

    def test_measure_scope_changed_denominator_profile_flags_and_local_isolated_guard(self) -> None:
        from lean_klone.eval.measure_baseline import measure_concurrent_build_memory
        from lean_klone.eval.runner import LocalEvalRunner
        from lean_klone.eval.validate import EvalWorkspace, validate_candidate
        from lean_klone.eval.validate_helpers import compile_module
        from lean_klone.eval.measure import measure_validated

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            orig, cand = root / "orig", root / "cand"
            _make_demo_project(orig)
            # Make Demo.C depend on Demo.A so ALL 4 modules are affected, while only Demo.A is changed.
            (orig / "Demo/C.lean").write_text("import Demo.A\ndef c : Nat := a\n", encoding="utf-8")
            _make_demo_project(cand, a_body="def a : Nat := 1 -- faster")
            (cand / "Demo/C.lean").write_text("import Demo.A\ndef c : Nat := a\n", encoding="utf-8")

            # 1. measure_scope="changed" + auto_full_baseline=False MUST NOT claim full_library_affected
            runner1 = _FakeMeasureRunner()
            with EvalWorkspace(root / "out_slice") as ws:
                outcome = validate_candidate(
                    orig, cand, ws, runner1,
                    base_build=orig / ".lake/build/lib/lean", dep_paths=(),
                )
                self.assertTrue(outcome.verdict.is_valid)
                measured = measure_validated(
                    orig, outcome, runner1, repeats=1, measure_scope="changed",
                    per_declaration="none", auto_full_baseline=False,
                )
            self.assertEqual(measured["conditions"]["full_library_baseline_source"], "slice_only")
            self.assertIsNone(measured["summary"]["heartbeats_raw"]["full_library_baseline"])

            # 2. measure_scope="changed" + auto_full_baseline=True MUST measure the 3 unmeasured downstream modules
            runner2 = _FakeMeasureRunner()
            with EvalWorkspace(root / "out_auto") as ws:
                outcome2 = validate_candidate(
                    orig, cand, ws, runner2,
                    base_build=orig / ".lake/build/lib/lean", dep_paths=(),
                )
                measured2 = measure_validated(
                    orig, outcome2, runner2, repeats=1, measure_scope="changed",
                    per_declaration="none", auto_full_baseline=True,
                )
            self.assertEqual(measured2["conditions"]["full_library_baseline_source"], "auto_measured_unaffected")
            # Incomplete measure_scope='changed' suppresses misleading full-library reduction ratios.
            self.assertFalse(measured2["summary"]["comparable_full_library_speedup"])
            self.assertIsNone(measured2["summary"]["heartbeats_raw"]["full_library_baseline"])

            # 3. compile_module puts profiling flags AFTER filtered lean_opts and fails if profile missing
            seen_args: list[list[str]] = []

            class _InspectArgsRunner(_FakeMeasureRunner):
                def __init__(self, *, write_profile: bool = True) -> None:
                    super().__init__()
                    self.write_profile = write_profile

                def run_lean(self, project: Path, lean_args: Sequence[str | Path], **kwargs: Any) -> RunResult:
                    str_args = [str(a) for a in lean_args]
                    seen_args.append(str_args)
                    o_idx = str_args.index("-o")
                    Path(str_args[o_idx + 1]).write_bytes(b"olean")
                    if self.write_profile:
                        prof = next((a for a in str_args if a.startswith("-Dtrace.profiler.output=")), None)
                        if prof:
                            Path(prof.split("=", 1)[1]).write_text(json.dumps(_sample_profile(500)), encoding="utf-8")
                    kwargs["stdout"].write_text("", encoding="utf-8")
                    kwargs["stderr"].write_text("", encoding="utf-8")
                    return RunResult(0, False, 0.1, 0.1, 1024, (0,), tuple(str_args), str(kwargs["stdout"]), str(kwargs["stderr"]))

            compile_module(
                _InspectArgsRunner(write_profile=True),
                orig, orig / "Demo/A.lean", "Demo.A", orig / ".lake/build/lib/lean", (),
                {"autoImplicit": "false", "Elab.async": "true", "trace.profiler": "false", "trace.Elab.command": "false"},
                root / "logs_ok", timeout=60.0, profile=True,
            )
            args = seen_args[-1]
            self.assertIn("-DautoImplicit=false", args)
            self.assertNotIn("-DElab.async=true", args)
            self.assertNotIn("-Dtrace.profiler=false", args)
            self.assertNotIn("-Dtrace.Elab.command=false", args)
            self.assertLess(args.index("-DautoImplicit=false"), args.index("-DElab.async=false"))

            with self.assertRaises(RuntimeError):
                compile_module(
                    _InspectArgsRunner(write_profile=False),
                    orig, orig / "Demo/A.lean", "Demo.A", orig / ".lake/build/lib/lean", (),
                    {}, root / "logs_missing", timeout=60.0, profile=True,
                )

            # 4. measure_concurrent_build_memory short-circuits cleanly on empty module list
            empty_mem = measure_concurrent_build_memory(
                _FakeMeasureRunner(), orig, [], root / "empty_mem", jobs=2
            )
            self.assertEqual(empty_mem["returncode"], 0)
            self.assertEqual(empty_mem["wall_seconds"], 0.0)
            self.assertEqual(empty_mem["peak_tree_pss_bytes"], 0)

            # 5. LocalEvalRunner refuses isolated=True
            local = LocalEvalRunner(pin_cpu=False)
            with self.assertRaises(ValueError):
                local.run_lean(orig, ["--version"], stdout=root / "o", stderr=root / "e", isolated=True)
            with self.assertRaises(ValueError):
                local.run_verifier(orig, "inspect", [], stdout=root / "o", stderr=root / "e", isolated=True)
            with self.assertRaises(ValueError):
                local.run_lake(orig, ["build"], stdout=root / "o", stderr=root / "e", isolated=True)

    def test_promote_module_stage_and_isolated_compile_module_guards(self) -> None:
        from lean_klone.eval.sandbox_stage import (
            ModuleStageError,
            expected_module_artifact_relpaths,
            promote_module_stage,
        )
        from lean_klone.eval.validate_helpers import compile_module

        self.assertEqual(
            expected_module_artifact_relpaths("Demo.A"),
            {"Demo/A.olean", "Demo/A.olean.server", "Demo/A.olean.private", "Demo/A.ilean", "Demo/A.ir", "Demo/A.ir.sig"},
        )

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            stage = root / "stage"
            build = root / "build"
            (stage / "Demo").mkdir(parents=True)
            (stage / "Demo/A.olean").write_bytes(b"olean-data")
            (stage / "Demo/A.olean.server").write_bytes(b"server-data")
            (stage / "Demo.A.heartbeats.json").write_text("{}", encoding="utf-8")

            promoted = promote_module_stage(
                stage, build, "Demo.A", allow_extra_files=("Demo.A.heartbeats.json",)
            )
            self.assertEqual(
                [p.relative_to(build).as_posix() for p in promoted],
                ["Demo/A.olean", "Demo/A.olean.server"],
            )
            self.assertEqual((build / "Demo/A.olean").read_bytes(), b"olean-data")
            self.assertFalse((build / "Demo.A.heartbeats.json").exists())

            # Reject unexpected file in stage
            (stage / "Demo/B.olean").write_bytes(b"poisoned-sibling")
            with self.assertRaises(ModuleStageError) as ctx:
                promote_module_stage(stage, build, "Demo.A", allow_extra_files=("Demo.A.heartbeats.json",))
            self.assertIn("unexpected file", str(ctx.exception))
            (stage / "Demo/B.olean").unlink()

            # Reject symlinked file in stage
            target = root / "secret.txt"
            target.write_text("secret", encoding="utf-8")
            (stage / "Demo/A.ilean").symlink_to(target)
            with self.assertRaises(ModuleStageError) as ctx2:
                promote_module_stage(stage, build, "Demo.A", allow_extra_files=("Demo.A.heartbeats.json",))
            self.assertIn("symlink", str(ctx2.exception))

            # compile_module with isolated=True passes rw_lake=False, rw_binds=[stage_dir] outside .lake/
            proj = root / "proj"
            _make_demo_project(proj)
            build_dir = proj / ".lake/build/lib/lean"
            logdir = root / "logs_iso"
            seen: list[dict[str, Any]] = []

            class _StageInspectRunner(_FakeMeasureRunner):
                def __init__(self, *, plant: str | None = None, zero_traces: bool = False) -> None:
                    super().__init__()
                    self.plant = plant
                    self.zero_traces = zero_traces

                def run_lean(self, project: Path, lean_args: Sequence[str | Path], **kwargs: Any) -> RunResult:
                    str_args = [str(a) for a in lean_args]
                    seen.append({"kwargs": dict(kwargs), "args": str_args})
                    o_path = Path(str_args[str_args.index("-o") + 1])
                    o_path.parent.mkdir(parents=True, exist_ok=True)
                    o_path.write_bytes(b"fresh-olean")
                    if self.plant == "symlink":
                        (Path(kwargs["rw_binds"][0]) / "Demo/A.ir").symlink_to(target)
                    elif self.plant == "unexpected":
                        (Path(kwargs["rw_binds"][0]) / "Demo/B.olean").write_bytes(b"evil")
                    prof = next((a for a in str_args if a.startswith("-Dtrace.profiler.output=")), None)
                    if prof is not None:
                        data = (
                            {"threads": [{"stringArray": [], "funcTable": {"name": []}, "frameTable": {"func": []},
                                          "stackTable": {"frame": [], "prefix": []}, "samples": {"stack": [], "weight": []}}]}
                            if self.zero_traces
                            else _sample_profile(500)
                        )
                        Path(prof.split("=", 1)[1]).write_text(json.dumps(data), encoding="utf-8")
                    kwargs["stdout"].write_text("", encoding="utf-8")
                    kwargs["stderr"].write_text("", encoding="utf-8")
                    return RunResult(0, False, 0.1, 0.1, 1024, (0,), tuple(str_args), str(kwargs["stdout"]), str(kwargs["stderr"]))

            ok_row = compile_module(
                _StageInspectRunner(), proj, proj / "Demo/A.lean", "Demo.A", build_dir, (),
                {}, logdir, timeout=60.0, isolated=True, profile=True,
            )
            self.assertEqual(ok_row["returncode"], 0)
            self.assertEqual((build_dir / "Demo/A.olean").read_bytes(), b"fresh-olean")
            call_kw = seen[-1]["kwargs"]
            self.assertTrue(call_kw["isolated"])
            self.assertFalse(call_kw["rw_lake"])
            self.assertEqual(len(call_kw["rw_binds"]), 1)
            stage_used = Path(call_kw["rw_binds"][0])
            self.assertFalse(stage_used.is_relative_to(proj / ".lake"))
            self.assertFalse(stage_used.exists())  # cleaned up in finally

            # Planted symlink or unexpected file marks compile_module FAILED cleanly
            sym_row = compile_module(
                _StageInspectRunner(plant="symlink"), proj, proj / "Demo/A.lean", "Demo.A", build_dir, (),
                {}, root / "logs_sym", timeout=60.0, isolated=True, profile=False,
            )
            self.assertEqual(sym_row["returncode"], 1)
            self.assertIn("symlink", sym_row["stage_violation"])

            extra_row = compile_module(
                _StageInspectRunner(plant="unexpected"), proj, proj / "Demo/A.lean", "Demo.A", build_dir, (),
                {}, root / "logs_extra", timeout=60.0, isolated=True, profile=False,
            )
            self.assertEqual(extra_row["returncode"], 1)
            self.assertIn("unexpected file", extra_row["stage_violation"])

            # Zero command traces on a non-empty .lean file fails closed
            with self.assertRaises(RuntimeError) as ctx3:
                compile_module(
                    _StageInspectRunner(zero_traces=True), proj, proj / "Demo/A.lean", "Demo.A", build_dir, (),
                    {}, root / "logs_zero", timeout=60.0, isolated=True, profile=True,
                )
            self.assertIn("zero command traces", str(ctx3.exception))

    def test_parse_header_imports_multiline_guillemets_and_lean_deps(self) -> None:
        from lean_klone.eval.project import (
            _parse_header_imports,
            discover_module_imports_via_lean,
            has_non_header_commands,
        )

        known = {"Foo", "Foo.Bar", "Demo.A", "Demo.B", "Demo.C", "Demo.Body"}
        src = (
            "/- header comment -/\n"
            "module\n"
            "prelude\n"
            "public\n"
            "import Foo\n"
            "meta\n"
            "import\n"
            "  Demo.A\n"
            "public meta import all Demo.B\n"
            "import «Foo».Bar\n"
            "import /- inline -/ «Demo».«C»\n"
            "private def body : Nat := 1\n"
            "import Demo.Body\n"
        )
        self.assertEqual(
            _parse_header_imports(src, known),
            ["Demo.A", "Demo.B", "Demo.C", "Foo", "Foo.Bar"],
        )
        self.assertTrue(has_non_header_commands(src))
        self.assertFalse(has_non_header_commands("import Demo.A\n-- only imports\nimport Demo.B\n"))

        class _DepsRunner:
            def run_lean(self, project: Path, lean_args: Sequence[str | Path], **kwargs: Any) -> RunResult:
                self.last_args = [str(a) for a in lean_args]
                kwargs["stdout"].write_text(
                    "/abs/.lake/build/lib/lean/Demo/A.olean\n"
                    "/abs/.lake/build/lib/lean/Init.olean\n"
                    "public import «Foo».Bar\n",
                    encoding="utf-8",
                )
                kwargs["stderr"].write_text("", encoding="utf-8")
                return RunResult(0, False, 0.01, 0.01, 512, (), tuple(self.last_args), str(kwargs["stdout"]), str(kwargs["stderr"]))

        with tempfile.TemporaryDirectory() as tmp:
            proj = Path(tmp) / "proj"
            _make_demo_project(proj)
            dr = _DepsRunner()
            deps = discover_module_imports_via_lean(dr, proj, proj / "Demo/B.lean", known)
            self.assertEqual(dr.last_args[0], "--deps")
            self.assertEqual(deps, ["Demo.A", "Foo.Bar"])

    def test_measure_validated_comparability_and_heartbeat_tampering_crosscheck(self) -> None:
        from lean_klone.eval.measure import measure_validated
        from lean_klone.eval.validate import EvalWorkspace, validate_candidate

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            orig, cand = root / "orig", root / "cand"
            _make_demo_project(orig)
            _make_demo_project(cand, a_body="def a : Nat := 1 -- faster")

            # measure_scope="changed" omits downstream Demo.B & Demo -> comparable_full_library_speedup=False
            runner1 = _FakeMeasureRunner()
            with EvalWorkspace(root / "out_changed") as ws:
                outcome1 = validate_candidate(
                    orig, cand, ws, runner1, base_build=orig / ".lake/build/lib/lean", dep_paths=()
                )
                m_changed = measure_validated(
                    orig, outcome1, runner1, repeats=1, measure_scope="changed",
                    per_declaration="none", auto_full_baseline=False,
                )
            self.assertFalse(m_changed["summary"]["comparable_full_library_speedup"])
            self.assertIn("scope_warning", m_changed["summary"])

            # measure_scope="affected" with full-library baseline -> comparable_full_library_speedup=True
            runner2 = _FakeMeasureRunner()
            with EvalWorkspace(root / "out_aff") as ws:
                outcome2 = validate_candidate(
                    orig, cand, ws, runner2, base_build=orig / ".lake/build/lib/lean", dep_paths=()
                )
                m_aff = measure_validated(
                    orig, outcome2, runner2, repeats=1, measure_scope="affected",
                    per_declaration="none", auto_full_baseline=True,
                )
            self.assertTrue(m_aff["summary"]["comparable_full_library_speedup"])
            self.assertNotIn("scope_warning", m_aff["summary"])

            # Heartbeat profiler tampering cross-check: PerDecl=200_000 vs compile_module=700 -> RuntimeError
            tamper_runner = _FakeMeasureRunner(cand_per_decl_hb=200_000)
            with EvalWorkspace(root / "out_tamper") as ws:
                outcome3 = validate_candidate(
                    orig, cand, ws, tamper_runner, base_build=orig / ".lake/build/lib/lean", dep_paths=()
                )
                with self.assertRaises(RuntimeError) as ctx:
                    measure_validated(
                        orig, outcome3, tamper_runner, repeats=1, measure_scope="affected",
                        per_declaration="changed", auto_full_baseline=False,
                    )
            self.assertIn("Heartbeat profiler tampering detected", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
