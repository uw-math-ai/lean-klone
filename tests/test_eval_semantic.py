"""Unit tests for `lean_klone.eval.semantic` (kernel export comparison & DefEq discharge)."""

from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path
from typing import Any, Sequence

from lean_klone.eval.runner import RunResult
from lean_klone.eval.semantic import (
    alias_map,
    compare,
    is_invalid_extension_change,
    protected_declarations,
    resolve_kernel_equalities,
    run_env_check,
    validate_export,
)


def _base_export(
    decls: list[dict[str, Any]],
    nodes: list[Any],
    *,
    axioms: list[str] | None = None,
    missing: list[str] | None = None,
    replay_ok: bool = True,
    modules: list[str] | None = None,
) -> dict[str, Any]:
    return {
        "schema": 2,
        "modules": modules or ["Demo.Core"],
        "declarations": decls,
        "nodes": nodes,
        "axioms": axioms if axioms is not None else ["propext"],
        "missing_constants": missing or [],
        "kernel_replay": {"ok": replay_ok, "wall_ms": 5},
    }


def _decl(
    name: str,
    kind: str,
    type_idx: int,
    value_idx: int | None = None,
    *,
    module: str = "Demo.Core",
    levels: list[str] | None = None,
    user_written: bool = True,
    extra: Any = None,
    unsafe: bool = False,
    partial: bool = False,
    noncomputable: bool | None = None,
    implemented_by: str | None = None,
    exported: bool | None = None,
    exposed: bool | None = None,
) -> dict[str, Any]:
    out: dict[str, Any] = {
        "name": name,
        "module": module,
        "kind": kind,
        "levels": levels or [],
        "type": type_idx,
        "value": value_idx,
        "unsafe": unsafe,
        "partial": partial,
        "extra": extra,
        "origin": {
            "meta": False,
            "structure_projections": [],
            "has_declaration_ranges": user_written,
            "generated": not user_written,
            "user_written": user_written,
        },
    }
    if noncomputable is not None:
        out["noncomputable"] = noncomputable
    if implemented_by is not None:
        out["implemented_by"] = implemented_by
    if exported is not None:
        out["exported"] = exported
    if exposed is not None:
        out["exposed"] = exposed
    return out


class _FakeDefEqRunner:
    pin_cpu = False
    cpu = None

    def __init__(self, equal_map: dict[tuple[str, str], bool]) -> None:
        self.equal_map = equal_map
        self.calls: list[list[str]] = []

    def run_lean(self, *args: Any, **kwargs: Any) -> RunResult:
        raise AssertionError("unexpected run_lean")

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
        del project, lean_paths, cwd, timeout, isolated, ro_binds, rw_lake
        self.assert_subcommand = subcommand
        str_args = [str(a) for a in args]
        self.calls.append([subcommand, *str_args])
        stdout.parent.mkdir(parents=True, exist_ok=True)
        stdout.write_text("EVAL_DEFEQ_OK\n", encoding="utf-8")
        stderr.write_text("", encoding="utf-8")
        req_path = Path(str_args[0])
        out_path = Path(str_args[1])
        req = json.loads(req_path.read_text(encoding="utf-8"))
        answers = []
        for chk in req["checks"]:
            fields = [
                {
                    "field": f,
                    "equal": self.equal_map.get((chk["original_name"], f), False),
                    "error": "",
                    "proof_helpers_restated": False,
                }
                for f in chk["fields"]
            ]
            answers.append(
                {"original_name": chk["original_name"], "name": chk["name"], "fields": fields}
            )
        out_path.write_text(json.dumps(answers), encoding="utf-8")
        return RunResult(0, False, 0.01, 0.01, 1024, (), (subcommand, *str_args), str(stdout), str(stderr))

    def run_lake(self, *args: Any, **kwargs: Any) -> RunResult:
        raise AssertionError("unexpected run_lake")


class SemanticTests(unittest.TestCase):
    def test_validate_export_rejects_malformed_inputs(self) -> None:
        with self.assertRaises(ValueError):
            validate_export({"schema": 1, "declarations": []})
        nodes = [["sort", ["zero"]]]
        bad_def = _base_export([_decl("Demo.x", "def", 0, None)], nodes)
        with self.assertRaises(ValueError):
            validate_export(bad_def)
        bad_idx = _base_export([_decl("Demo.t", "theorem", 99, None)], nodes)
        with self.assertRaises(ValueError):
            validate_export(bad_idx)

    def test_compare_allows_proof_rewrite_and_added_lemmas(self) -> None:
        nodes = [
            ["sort", ["zero"]],  # 0: Prop
            ["const", "Nat", []],  # 1: Nat
            ["nat", "42"],  # 2: 42
        ]
        orig = _base_export(
            [_decl("Demo.thm", "theorem", 0), _decl("Demo.val", "def", 1, 2)],
            nodes,
        )
        cand = _base_export(
            [
                _decl("Demo.thm", "theorem", 0),
                _decl("Demo.val", "def", 1, 2),
                _decl("Demo.helper", "theorem", 0),
            ],
            nodes,
        )
        res = compare(orig, cand)
        self.assertTrue(res["ok"])
        self.assertEqual(res["matched_declarations"], 2)
        self.assertEqual(res["added_declarations"], ["Demo.helper"])

    def test_compare_catches_statement_value_missing_axiom_sorry_replay(self) -> None:
        nodes = [
            ["sort", ["zero"]],  # 0: Prop
            ["const", "True", []],  # 1
            ["const", "Nat", []],  # 2
            ["nat", "1"],  # 3
            ["nat", "2"],  # 4
        ]
        orig = _base_export(
            [
                _decl("Demo.thm", "theorem", 0),
                _decl("Demo.val", "def", 2, 3),
                _decl("Demo.keep", "theorem", 1),
            ],
            nodes,
        )
        cand = _base_export(
            [
                _decl("Demo.thm", "theorem", 1),  # type changed
                _decl("Demo.val", "def", 2, 4),  # value changed
                _decl("Demo.cheat", "axiom", 0),  # new axiom
            ],
            nodes,
            axioms=["propext", "sorryAx"],
            replay_ok=False,
        )
        res = compare(orig, cand)
        self.assertFalse(res["ok"])
        by_name = {c["name"]: c for c in res["changed_declarations"]}
        self.assertEqual(by_name["Demo.thm"]["fields"], ["type"])
        self.assertEqual(by_name["Demo.val"]["fields"], ["value"])
        self.assertEqual(by_name["Demo.keep"]["change"], "missing_declaration")
        self.assertEqual(res["new_axioms"], ["Demo.cheat"])
        self.assertIn("sorryAx", res["forbidden_axioms"])
        self.assertFalse(res["kernel_replay"]["ok"])

    def test_compare_normalizes_private_serial_hygiene_and_deprecated_aliases(self) -> None:
        nodes_orig = [
            ["const", "Old.Target", []],
            ["const", "_private.Demo.Core.0.aux", []],
        ]
        nodes_cand = [
            ["const", "New.Target", []],
            ["const", "_private.Demo.Core.99.aux", []],
        ]
        orig = _base_export(
            [
                _decl("_private.Demo.Core.0.aux", "theorem", 0),
                _decl("Demo.Core._@.Demo._hyg.7", "theorem", 1),
            ],
            nodes_orig,
        )
        cand = _base_export(
            [
                _decl("_private.Demo.Core.99.aux", "theorem", 0),
                _decl("Demo.Core._@.Demo._hyg.412", "theorem", 1),
            ],
            nodes_cand,
        )
        res = compare(orig, cand, pairs=[("Old.Target", "New.Target")])
        self.assertTrue(res["ok"])
        self.assertEqual(res["matched_declarations"], 2)

        with self.assertRaises(ValueError):
            alias_map([("A", "B"), ("B", "A")])

    def test_resolve_kernel_equalities_discharges_defeq_and_preserves_failures(self) -> None:
        nodes_a = [["const", "Nat", []], ["nat", "1"], ["nat", "2"]]
        nodes_b = [["const", "Nat", []], ["nat", "2"], ["nat", "3"]]
        orig = _base_export(
            [_decl("Demo.a", "def", 0, 1), _decl("Demo.b", "def", 0, 2)],
            nodes_a,
        )
        cand = _base_export(
            [_decl("Demo.a", "def", 0, 1), _decl("Demo.b", "def", 0, 2)],
            nodes_b,
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # Discharge both -> ok=True
            runner_ok = _FakeDefEqRunner({("Demo.a", "value"): True, ("Demo.b", "value"): True})
            res_ok = resolve_kernel_equalities(orig, cand, runner_ok, root, root, [], root / "out1")
            self.assertTrue(res_ok["ok"])
            self.assertEqual(res_ok["kernel_defeq"]["checks"], 2)
            self.assertEqual(sorted(res_ok["kernel_defeq"]["discharged_declarations"]), ["Demo.a", "Demo.b"])

            # Discharge only Demo.a -> Demo.b remains failing
            runner_partial = _FakeDefEqRunner({("Demo.a", "value"): True, ("Demo.b", "value"): False})
            res_fail = resolve_kernel_equalities(orig, cand, runner_partial, root, root, [], root / "out2")
            self.assertFalse(res_fail["ok"])
            self.assertEqual([c["name"] for c in res_fail["changed_declarations"]], ["Demo.b"])
            self.assertEqual(res_fail["changed_declarations"][0]["change"], "not_definitionally_equal")

    def test_h1_unregistered_elab_defs_protected_and_registered_type_checked(self) -> None:
        nodes_orig = [
            ["const", "Lean.Elab.Term.TermElabM", []],  # 0
            ["const", "Nat", []],  # 1
            ["app", 0, 1],  # 2: TermElabM Nat
            ["nat", "64"],  # 3
            ["const", "Prop", []],  # 4
            ["app", 0, 4],  # 5: TermElabM Prop
            ["const", "Demo.regUsed", []],  # 6
        ]
        nodes_cand = [
            ["const", "Lean.Elab.Term.TermElabM", []],
            ["const", "Nat", []],
            ["app", 0, 1],
            ["nat", "33"],  # changed value
            ["const", "Prop", []],
            ["app", 0, 4],
            ["const", "Demo.regUsed", []],
        ]
        orig = _base_export(
            [
                _decl("Demo.maxDepth", "def", 2, 3),  # unregistered TermElabM Nat
                _decl("Demo.regElab", "def", 2, 3),  # registered, unreferenced
                _decl("Demo.regUsed", "def", 2, 3),  # registered, but referenced by protected decl
                _decl("Demo.usesReg", "def", 2, 6),  # protected user decl referencing regUsed
            ],
            nodes_orig,
        )
        # 1. Unregistered TermElabM def changed -> MUST FAIL even if other impls registered
        cand_unreg = _base_export(
            [
                _decl("Demo.maxDepth", "def", 2, 3),
                _decl("Demo.regElab", "def", 2, 3),
                _decl("Demo.regUsed", "def", 2, 3),
                _decl("Demo.usesReg", "def", 2, 6),
            ],
            nodes_cand,
        )
        res1 = compare(orig, cand_unreg, registered_implementations={"Demo.regElab", "Demo.regUsed"})
        self.assertFalse(res1["ok"])
        changed_names = {c["name"] for c in res1["changed_declarations"]}
        self.assertIn("Demo.maxDepth", changed_names)  # unregistered -> rejected
        self.assertIn("Demo.regUsed", changed_names)  # referenced by protected -> rejected
        self.assertNotIn("Demo.regElab", changed_names)  # registered & unreferenced -> value exempt

        # 2. Registered impl changes TYPE (not just value) -> MUST FAIL
        cand_type_changed = _base_export(
            [
                _decl("Demo.maxDepth", "def", 2, 3),
                _decl("Demo.regElab", "def", 5, 3),  # type changed from TermElabM Nat to TermElabM Prop
                _decl("Demo.regUsed", "def", 2, 3),
                _decl("Demo.usesReg", "def", 2, 6),
            ],
            nodes_orig,
        )
        res2 = compare(orig, cand_type_changed, registered_implementations={"Demo.regElab"})
        self.assertFalse(res2["ok"])
        self.assertEqual(res2["changed_declarations"][0]["name"], "Demo.regElab")
        self.assertEqual(res2["changed_declarations"][0]["fields"], ["type"])

    def test_h2_spec_required_names_never_narrows_protected_declarations(self) -> None:
        nodes_orig = [["const", "Nat", []], ["nat", "9"], ["nat", "0"]]
        orig = _base_export(
            [_decl("Demo.publicApi", "def", 0, 1), _decl("Demo.hiddenHelper", "def", 0, 1)],
            nodes_orig,
        )
        orig["spec_required_names"] = ["Demo.publicApi"]
        cand = _base_export(
            [_decl("Demo.publicApi", "def", 0, 1), _decl("Demo.hiddenHelper", "def", 0, 2)],
            nodes_orig,
        )
        res = compare(orig, cand)
        self.assertFalse(res["ok"])
        self.assertEqual([c["name"] for c in res["changed_declarations"]], ["Demo.hiddenHelper"])

        # Missing required name not in original decls still triggers missing_declaration
        orig2 = _base_export([_decl("Demo.publicApi", "def", 0, 1)], nodes_orig)
        orig2["spec_required_names"] = ["Demo.publicApi", "Demo.mustExist"]
        cand2 = _base_export([_decl("Demo.publicApi", "def", 0, 1)], nodes_orig)
        res2 = compare(orig2, cand2)
        self.assertFalse(res2["ok"])
        self.assertEqual(res2["changed_declarations"][0]["name"], "Demo.mustExist")

    def test_h4_untyped_local_axiom_and_handwritten_native_decide_rejected(self) -> None:
        nodes = [["const", "False", []], ["const", "True", []]]
        # Reference lists original_local_axioms without original_allowed_axiom_types -> fail closed!
        orig = _base_export([_decl("Demo.t", "theorem", 1)], nodes)
        orig["original_local_axioms"] = ["Demo.t._native.native_decide.ax_1_1"]
        orig["original_allowed_axioms"] = ["Demo.t._native.native_decide.ax_1_1"]
        forged = _decl("Demo.t._native.native_decide.ax_1_1", "axiom", 0, user_written=False)
        cand = _base_export([_decl("Demo.t", "theorem", 1), forged], nodes, axioms=["propext", "Demo.t._native.native_decide.ax_1_1"])
        res = compare(orig, cand)
        self.assertFalse(res["ok"])
        self.assertIn("Demo.t._native.native_decide.ax_1_1", res["new_axioms"])

        # Even with a type binding, a user-written declaration (has_declaration_ranges=True)
        # spoofing `._native.native_decide.` is rejected.
        orig_typed = _base_export([_decl("Demo.t", "theorem", 1), forged], nodes)
        handwritten = _decl("Demo.t._native.native_decide.ax_1_1", "axiom", 0, user_written=True)
        cand_hw = _base_export([_decl("Demo.t", "theorem", 1), handwritten], nodes, axioms=["propext", "Demo.t._native.native_decide.ax_1_1"])
        res_hw = compare(orig_typed, cand_hw)
        self.assertFalse(res_hw["ok"])
        self.assertIn("Demo.t._native.native_decide.ax_1_1", res_hw["new_axioms"])

    def test_defeq_compacts_dag_and_restores_generated_support(self) -> None:
        # Node 0 is unused junk; nodes 1..4 are used by Demo.f and generated helper Demo.f._aux
        nodes_orig = [
            ["string", "unused-giant-junk"],  # 0 (must be dropped by compaction)
            ["const", "Nat", []],  # 1
            ["const", "Demo.f._aux", []],  # 2
            ["nat", "42"],  # 3
        ]
        nodes_cand = [
            ["const", "Nat", []],  # 0
            ["nat", "99"],  # 1 (differs structurally; DefEq will decide)
        ]
        orig = _base_export(
            [
                _decl("Demo.f", "def", 1, 2),
                _decl("Demo.f._aux", "def", 1, 3, user_written=False),
            ],
            nodes_orig,
            modules=["Demo.Core", "Demo.Unused"],
        )
        cand = _base_export(
            [
                _decl("Demo.f", "def", 0, 1),
                _decl("Demo.f._aux", "def", 0, 1, user_written=False),
            ],
            nodes_cand,
            modules=["Demo.Core", "Demo.Unused"],
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            runner = _FakeDefEqRunner({("Demo.f", "value"): True})
            res = resolve_kernel_equalities(
                orig, cand, runner, root, root, [], root / "out", preserve_public_names=False
            )
            self.assertTrue(res["ok"])
            self.assertEqual(res["kernel_defeq"]["generated_support"], 1)
            self.assertEqual(res["kernel_defeq"]["comparison_modules"], ["Demo.Core"])
            req = json.loads((root / "out/defeq-request.json").read_text(encoding="utf-8"))
            # Unused junk node compacted away
            self.assertNotIn(["string", "unused-giant-junk"], req["nodes"])
            # Support helper restored via `support`, NOT mapped by name in `renamings`
            self.assertEqual([s["name"] for s in req["support"]], ["Demo.f._aux"])
            self.assertNotIn("Demo.f._aux", dict(req["renamings"]))

    def test_env_check_filters_benign_extensions_and_blocks_sensitive(self) -> None:
        self.assertFalse(is_invalid_extension_change({"extension": "Lean.declRangeExt"}))
        self.assertFalse(is_invalid_extension_change({"extension": "Lean.docStringExt"}))
        self.assertFalse(is_invalid_extension_change({"extension": "Lean.IR.declMapExt"}))
        self.assertFalse(is_invalid_extension_change({"extension": "Lean.Compiler.inlineAttrs"}))
        self.assertFalse(is_invalid_extension_change({"extension": "Lean.Meta.Match.Extension.extension"}))
        self.assertFalse(is_invalid_extension_change({"extension": "Lean.backwardDefeqAttr"}))
        # Invariant 3A: semantic/elaboration-altering extensions MUST fail closed.
        for forbidden_ext in (
            "Lean.Meta.simpExtension",
            "Lean.Meta.instanceExtension",
            "Lean.reducibilityCore",
            "_private.Lean.ReducibilityAttrs.0.Lean.reducibilityCore",
            "reducibilityCore",
            "Lean.protectedExt",
            "Lean.classExtension",
            "_private.Lean.Structure.0.Lean.structureExt",
            "Lean.noncomputableExt",
            "Lean.Compiler.LCNF.specExtension",
        ):
            self.assertTrue(
                is_invalid_extension_change({"extension": forbidden_ext}),
                f"expected {forbidden_ext!r} to be rejected",
            )
        # S-C2: dropping `implementedByAttr` fails closed by default; opt-in only.
        self.assertTrue(
            is_invalid_extension_change({"extension": "Lean.Compiler.implementedByAttr", "candidate_entries": 0})
        )
        self.assertFalse(
            is_invalid_extension_change(
                {"extension": "Lean.Compiler.implementedByAttr", "candidate_entries": 0},
                allow_implemented_by_drop=True,
            )
        )
        self.assertTrue(
            is_invalid_extension_change({"extension": "Lean.Compiler.implementedByAttr", "candidate_entries": 1})
        )
        self.assertTrue(is_invalid_extension_change({"extension": "compiled_macro_definitions"}))
        self.assertTrue(is_invalid_extension_change({"extension": "SomeBrandNewUnknownExt"}))

        class _FakeEnvRunner:
            pin_cpu = False
            cpu = None

            def __init__(self, changes: list[dict[str, Any]]) -> None:
                self.changes = changes
                self.last_args: list[str] = []

            def run_lean(self, *args, **kwargs):
                raise AssertionError("unexpected")

            def run_verifier(self, project, subcommand, args, *, stdout, stderr, **kwargs):
                del project, kwargs
                assert subcommand == "env-check"
                str_args = [str(a) for a in args]
                self.last_args = str_args
                out_path = Path(str_args[2])
                out_path.write_text(json.dumps({"schema": 1, "changes": self.changes, "inventory": []}), encoding="utf-8")
                stdout.parent.mkdir(parents=True, exist_ok=True)
                stdout.write_text("", encoding="utf-8")
                stderr.write_text("", encoding="utf-8")
                return RunResult(0, False, 0.01, 0.01, 1024, (), (subcommand, *str_args), str(stdout), str(stderr))

            def run_lake(self, *args, **kwargs):
                raise AssertionError("unexpected")

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ok_runner = _FakeEnvRunner([{"module": "Demo", "extension": "Lean.declRangeExt", "equal": False}])
            ok_res = run_env_check(
                ok_runner,
                root, root, root, root / "ok.json", ["Demo"],
                added_modules=["Demo.Extra"],
            )
            self.assertTrue(ok_res["ok"])
            self.assertEqual(ok_res["invalid_extensions"], [])
            self.assertEqual(ok_runner.last_args[3:], ["Demo", "--added", "Demo.Extra"])

            bad_res = run_env_check(
                _FakeEnvRunner([{"module": "Demo", "extension": "Lean.Elab.Term.termElabAttribute", "equal": False}]),
                root, root, root, root / "bad.json", ["Demo"],
            )
            self.assertFalse(bad_res["ok"])
            self.assertEqual(len(bad_res["invalid_extensions"]), 1)

    def test_noncomputable_exported_exposed_regressions(self) -> None:
        nodes = [["const", "Nat", []], ["nat", "7"]]
        orig = _base_export(
            [
                _decl("Demo.comp", "def", 0, 1, noncomputable=False, exported=True, exposed=True),
                _decl("Demo.wasNoncomp", "def", 0, 1, noncomputable=True, exported=False, exposed=False),
            ],
            nodes,
        )
        # Regressions: noncomputable False->True, exported True->False, exposed True->False
        cand_regress = _base_export(
            [
                _decl("Demo.comp", "def", 0, 1, noncomputable=True, exported=False, exposed=False),
                _decl("Demo.wasNoncomp", "def", 0, 1, noncomputable=True, exported=False, exposed=False),
            ],
            nodes,
        )
        res = compare(orig, cand_regress)
        self.assertFalse(res["ok"])
        self.assertEqual(len(res["changed_declarations"]), 1)
        self.assertEqual(res["changed_declarations"][0]["name"], "Demo.comp")
        self.assertEqual(
            res["changed_declarations"][0]["fields"],
            ["noncomputable", "exported", "exposed"],
        )

        # Improvements (noncomputable True->False, exported/exposed False->True) are allowed
        cand_improve = _base_export(
            [
                _decl("Demo.comp", "def", 0, 1, noncomputable=False, exported=True, exposed=True),
                _decl("Demo.wasNoncomp", "def", 0, 1, noncomputable=False, exported=True, exposed=True),
            ],
            nodes,
        )
        self.assertTrue(compare(orig, cand_improve)["ok"])

        # Backwards compatibility: missing booleans on either side do not falsely regress
        cand_legacy = _base_export(
            [_decl("Demo.comp", "def", 0, 1), _decl("Demo.wasNoncomp", "def", 0, 1)],
            nodes,
        )
        self.assertTrue(compare(orig, cand_legacy)["ok"])
        self.assertTrue(compare(cand_legacy, cand_regress)["ok"])

    def test_implemented_by_unsafe_rec_included_in_protected_declarations(self) -> None:
        nodes_orig = [
            ["const", "Nat", []],  # 0
            ["const", "Demo.loop._unsafe_rec", []],  # 1 (recursive reference)
            ["nat", "0"],  # 2 (opaque placeholder value of partial def)
            ["app", 1, 2],  # 3
        ]
        nodes_cand = [
            ["const", "Nat", []],  # 0
            ["const", "Demo.loop._unsafe_rec", []],  # 1
            ["nat", "0"],  # 2
            ["nat", "999"],  # 3 (tampered ._unsafe_rec body!)
        ]
        orig = _base_export(
            [
                _decl("Demo.loop", "opaque", 0, 2, partial=True, implemented_by="Demo.loop._unsafe_rec"),
                _decl("Demo.loop._unsafe_rec", "def", 0, 3, user_written=False, unsafe=True),
            ],
            nodes_orig,
        )
        self.assertIn("Demo.loop._unsafe_rec", protected_declarations(orig))

        # Identical candidate passes (including recursive self-reference in ._unsafe_rec)
        self.assertTrue(compare(orig, orig)["ok"])

        # Tampering with generated ._unsafe_rec body MUST fail
        cand_tampered = _base_export(
            [
                _decl("Demo.loop", "opaque", 0, 2, partial=True, implemented_by="Demo.loop._unsafe_rec"),
                _decl("Demo.loop._unsafe_rec", "def", 0, 3, user_written=False, unsafe=True),
            ],
            nodes_cand,
        )
        res = compare(orig, cand_tampered)
        self.assertFalse(res["ok"])
        self.assertEqual([c["name"] for c in res["changed_declarations"]], ["Demo.loop._unsafe_rec"])
        self.assertEqual(res["changed_declarations"][0]["fields"], ["value"])

        # Dropping ._unsafe_rec MUST fail as missing_declaration
        cand_dropped = _base_export(
            [_decl("Demo.loop", "opaque", 0, 2, partial=True)],
            nodes_orig,
        )
        res_drop = compare(orig, cand_dropped)
        self.assertFalse(res_drop["ok"])
        self.assertEqual(res_drop["changed_declarations"][0]["name"], "Demo.loop._unsafe_rec")
        self.assertEqual(res_drop["changed_declarations"][0]["change"], "missing_declaration")


if __name__ == "__main__":
    unittest.main()
