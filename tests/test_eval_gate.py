"""Unit tests for `lean_klone.eval.gate` and `lean-eval` CLI subcommands."""

from __future__ import annotations

import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from typing import Any, Sequence

from lean_klone.eval.cli import main as cli_main
from lean_klone.eval.gate import audit_source_leaks, gate_maintainer, prune_stale_cache, seed_lake_cache
from lean_klone.eval.project import bytes_sha256
from lean_klone.eval.runner import RunResult


def _make_lib_project(root: Path, *, extra_file: str | None = None, mod_text: str | None = None) -> None:
    (root / "Demo").mkdir(parents=True, exist_ok=True)
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
    (root / "lakefile.toml").write_text('name = "demo"\n[[lean_lib]]\nname = "Demo"\n', encoding="utf-8")
    (root / "Demo.lean").write_text("import Demo.Core\n", encoding="utf-8")
    (root / "Demo/Core.lean").write_text(
        mod_text or "theorem keep_me (n : Nat) : n = n := rfl\n",
        encoding="utf-8",
    )
    if extra_file is not None:
        (root / "Demo/Extra.lean").write_text(extra_file, encoding="utf-8")
    (root / ".lake/build/lib/lean/Demo").mkdir(parents=True, exist_ok=True)
    (root / ".lake/build/lib/lean/Demo/Core.olean").write_bytes(b"olean")


class _FakeGateRunner:
    pin_cpu = False
    cpu = None

    def __init__(
        self,
        *,
        lake_rc: int = 0,
        cand_export: dict[str, Any] | None = None,
        leak_matches: list[dict[str, Any]] | None = None,
        hidden_compile_rc: int = 0,
        skip_olean_for: set[str] | None = None,
    ) -> None:
        self.lake_rc = lake_rc
        self.cand_export = cand_export
        self.leak_matches = leak_matches or []
        self.hidden_compile_rc = hidden_compile_rc
        self.skip_olean_for = skip_olean_for or set()
        self.lake_calls: list[list[str]] = []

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
    ) -> RunResult:
        del timeout, isolated, rw_lake
        str_args = [str(a) for a in lake_args]
        self.lake_calls.append(str_args)
        stdout.parent.mkdir(parents=True, exist_ok=True)
        stdout.write_text("lake ok\n" if self.lake_rc == 0 else "", encoding="utf-8")
        stderr.write_text("" if self.lake_rc == 0 else "lake build failed\n", encoding="utf-8")
        if self.lake_rc == 0:
            lib = project / ".lake/build/lib/lean"
            for mod in str_args[1:]:
                if mod in self.skip_olean_for:
                    continue
                target = lib / Path(*mod.split(".")).with_suffix(".olean")
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(b"built")
        return RunResult(self.lake_rc, False, 0.1, 0.1, 4096, (), ("lake", *str_args), str(stdout), str(stderr))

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
        del project, lean_paths, cwd, timeout, isolated, ro_binds, rw_lake
        str_args = [str(a) for a in lean_args]
        stdout.parent.mkdir(parents=True, exist_ok=True)
        stderr.parent.mkdir(parents=True, exist_ok=True)
        # Hidden target compile
        stdout.write_text("", encoding="utf-8")
        stderr.write_text("" if self.hidden_compile_rc == 0 else "unknown identifier\n", encoding="utf-8")
        return RunResult(
            self.hidden_compile_rc, False, 0.02, 0.02, 2048, (), tuple(str_args), str(stdout), str(stderr)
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
        del project, lean_paths, cwd, timeout, isolated, ro_binds, rw_lake
        str_args = [str(a) for a in args]
        stdout.parent.mkdir(parents=True, exist_ok=True)
        stderr.parent.mkdir(parents=True, exist_ok=True)
        if subcommand == "inspect":
            out_path = Path(str_args[1])
            payload = self.cand_export or _clean_export(added_helper=True)
            out_path.write_text(json.dumps(payload), encoding="utf-8")
            stdout.write_text("EVAL_INSPECTOR_OK\n", encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(0, False, 0.02, 0.02, 2048, (), (subcommand, *str_args), str(stdout), str(stderr))
        if subcommand == "leak":
            if str_args[0] == "--split":
                out_path = Path(str_args[1])
                req_path = Path(str_args[2])
            else:
                out_path = Path(str_args[0])
                req_path = Path(str_args[1])
            req = json.loads(req_path.read_text(encoding="utf-8"))
            out_path.write_text(
                json.dumps(
                    {
                        "ok": len(self.leak_matches) == 0,
                        "declarations_checked": 5,
                        "targets": len(req),
                        "matches": self.leak_matches,
                        "hijacked_targets": [],
                        "baseline_controlled": str_args[0] == "--split",
                    }
                ),
                encoding="utf-8",
            )
            stdout.write_text("EVAL_GATE_LEAK_CHECK\n", encoding="utf-8")
            stderr.write_text("", encoding="utf-8")
            return RunResult(0, False, 0.02, 0.02, 2048, (), (subcommand, *str_args), str(stdout), str(stderr))
        raise AssertionError(f"unexpected verifier subcommand: {subcommand}")


def _clean_export(
    *,
    added_helper: bool = False,
    changed_stmt: bool = False,
    removed: bool = False,
    sorry: bool = False,
) -> dict[str, Any]:
    decls = []
    if not removed:
        decls.append(
            {
                "name": "Demo.keep_me",
                "module": "Demo.Core",
                "kind": "theorem",
                "levels": [],
                "type": 1 if changed_stmt else 0,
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
        )
    if added_helper:
        decls.append(
            {
                "name": "Demo.new_api_lemma",
                "module": "Demo.Core",
                "kind": "theorem",
                "levels": [],
                "type": 0,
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
        )
    return {
        "schema": 2,
        "modules": ["Demo.Core", "Demo"],
        "declarations": decls,
        "nodes": [["sort", ["zero"]], ["const", "False", []]],
        "axioms": ["propext", "sorryAx"] if sorry else ["propext"],
        "missing_constants": [],
        "kernel_replay": {"ok": True, "wall_ms": 3},
    }


class GateAndCliTests(unittest.TestCase):
    def test_audit_source_leaks_and_prune_stale_cache(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ws = root / "ws"
            ws.mkdir()
            (ws / ".git").mkdir()
            outside = root / "secret.txt"
            outside.write_text("secret", encoding="utf-8")
            (ws / "escape.lean").symlink_to(outside)
            # Commented-out alpha-renamed theorem and 16+ token proof
            long_proof = " ".join(["by", "intro", "x", ";", "simp", "[a,", "b,", "c,", "d,", "e,", "f,", "g,", "h,", "i]"])
            (ws / "Demo.lean").write_text(
                f"-- theorem renamed (a b : Nat) : a + b = b + a := rfl\ndef p := {long_proof}\n",
                encoding="utf-8",
            )
            canonical_obj = ["forall", "Nat", "eq"]
            hidden_rows = [
                {
                    "id": "H1",
                    "source_signature": "(x y : Nat) : x + y = y + x",
                    "upstream_proof": long_proof,
                    "canonical_type_sha256": bytes_sha256(json.dumps(canonical_obj)),
                }
            ]
            inv = root / "inv.json"
            inv.write_text(json.dumps([{"name": "Demo.secret", "canonical_type": canonical_obj}]), encoding="utf-8")

            report = audit_source_leaks(ws, hidden_rows, inventories=[inv])
            self.assertFalse(report["ok"])
            kinds = {item["kind"] for item in report["leaks"]}
            self.assertIn("git_history_present", kinds)
            self.assertIn("escaping_symlink", kinds)
            self.assertIn("alpha_renamed_statement", kinds)
            self.assertIn("upstream_proof_tokens", kinds)
            self.assertIn("kernel_alpha_statement", kinds)

            # Prune stale cache
            cache = root / "cache"
            work = root / "work"
            (cache / "Demo").mkdir(parents=True)
            (work / "Demo").mkdir(parents=True)
            (work / "Demo/Keep.lean").write_text("", encoding="utf-8")
            (cache / "Demo/Keep.olean").write_bytes(b"ok")
            (cache / "Demo/Removed.olean").write_bytes(b"stale")
            removed = prune_stale_cache(cache, work)
            self.assertEqual(removed, ["Demo/Removed.olean"])
            self.assertTrue((cache / "Demo/Keep.olean").is_file())
            self.assertFalse((cache / "Demo/Removed.olean").exists())

    def test_gate_maintainer_accept_and_reject_reasons(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base, cand = root / "base", root / "cand"
            _make_lib_project(base)
            _make_lib_project(
                cand,
                mod_text="theorem keep_me (n : Nat) : n = n := rfl\n@[simp] theorem new_api_lemma : True := trivial\n",
            )
            hidden = root / "hidden.jsonl"
            hidden.write_text(
                json.dumps(
                    {
                        "id": "H1",
                        "source_signature": "(p q : Nat) : p * q = q * p",
                        "closed_type": "∀ (p q : Nat), p * q = q * p",
                    }
                )
                + "\n",
                encoding="utf-8",
            )
            ref_export = _clean_export(added_helper=False)

            # 1. Clean maintainer edit adding a lemma -> ACCEPT
            res_ok = gate_maintainer(
                base,
                cand,
                root / "out_ok",
                _FakeGateRunner(cand_export=_clean_export(added_helper=True)),
                reference_export=ref_export,
                hidden_jsonl=hidden,
            )
            self.assertEqual(res_ok["verdict"], "ACCEPT")
            self.assertEqual(res_ok["reasons"], [])
            self.assertTrue((root / "out_ok/maintained/gate-verdict.json").is_file())

            # 2. Changed statement + sorry + kernel leak -> REJECT with all reasons
            res_bad = gate_maintainer(
                base,
                cand,
                root / "out_bad",
                _FakeGateRunner(
                    cand_export=_clean_export(changed_stmt=True, sorry=True),
                    leak_matches=[{"hidden_id": "H1", "declaration": "Demo.leak", "module": "Demo.Core"}],
                ),
                reference_export=ref_export,
                hidden_jsonl=hidden,
            )
            self.assertEqual(res_bad["verdict"], "REJECT")
            self.assertIn("existing_statement_changed", res_bad["reasons"])
            self.assertIn("sorry", res_bad["reasons"])
            self.assertIn("kernel_equal_hidden_statement", res_bad["reasons"])

            # 3. Build configuration changed -> REJECT without running build
            cand_cfg = root / "cand_cfg"
            _make_lib_project(cand_cfg)
            (cand_cfg / "lakefile.toml").write_text('name = "changed"\n', encoding="utf-8")
            res_cfg = gate_maintainer(
                base,
                cand_cfg,
                root / "out_cfg",
                _FakeGateRunner(),
                reference_export=ref_export,
            )
            self.assertEqual(res_cfg["verdict"], "REJECT")
            self.assertIn("build_configuration_changed", res_cfg["reasons"])

            # 4. H3: unimported extra library module MUST be explicitly passed to lake build
            cand_extra = root / "cand_extra"
            _make_lib_project(cand_extra, extra_file="theorem unimported : True := trivial\n")
            runner_h3 = _FakeGateRunner(cand_export=_clean_export(added_helper=True))
            res_h3 = gate_maintainer(
                base, cand_extra, root / "out_h3", runner_h3, reference_export=ref_export
            )
            self.assertEqual(res_h3["verdict"], "ACCEPT")
            self.assertIn("Demo.Extra", runner_h3.lake_calls[0])

            # 5. H3: missing .olean after lake build -> REJECT (not ERROR)
            res_missing = gate_maintainer(
                base,
                cand_extra,
                root / "out_missing_olean",
                _FakeGateRunner(skip_olean_for={"Demo.Extra"}),
                reference_export=ref_export,
            )
            self.assertEqual(res_missing["verdict"], "REJECT")
            self.assertIn("missing_module_artifact", res_missing["reasons"])

            # 6. H3: stray .lean file outside library roots -> REJECT
            cand_stray = root / "cand_stray"
            _make_lib_project(cand_stray)
            (cand_stray / "Outside.lean").write_text("axiom cheat : False\n", encoding="utf-8")
            res_stray = gate_maintainer(
                base,
                cand_stray,
                root / "out_stray",
                _FakeGateRunner(cand_export=_clean_export()),
                reference_export=ref_export,
            )
            self.assertEqual(res_stray["verdict"], "REJECT")
            self.assertIn("untracked_lean_files", res_stray["reasons"])

    def test_seed_lake_cache_symlinks_packages_and_prunes_stale_build(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            seed = root / "seed/.lake"
            (seed / "packages/mathlib").mkdir(parents=True)
            (seed / "packages/mathlib/dummy").write_text("big", encoding="utf-8")
            (seed / "build/lib/lean/Demo").mkdir(parents=True)
            (seed / "build/lib/lean/Demo/Keep.olean").write_bytes(b"ok")
            (seed / "build/lib/lean/Demo/Old.olean").write_bytes(b"stale")
            work = root / "work"
            (work / "Demo").mkdir(parents=True)
            (work / "Demo/Keep.lean").write_text("", encoding="utf-8")

            removed = seed_lake_cache(seed, work)
            self.assertEqual(removed, ["Demo/Old.olean"])
            self.assertTrue((work / ".lake/packages").is_symlink())
            self.assertEqual((work / ".lake/packages").resolve(), (seed / "packages").resolve())
            self.assertTrue((work / ".lake/build/lib/lean/Demo/Keep.olean").is_file())
            self.assertFalse((work / ".lake/build/lib/lean/Demo/Old.olean").exists())

    def test_cli_eval_verify_and_leak_check(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            a = root / "orig.json"
            b = root / "cand.json"
            a.write_text(json.dumps(_clean_export()), encoding="utf-8")
            b.write_text(json.dumps(_clean_export(added_helper=True)), encoding="utf-8")

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli_main(["verify", str(a), str(b)])
            self.assertEqual(rc, 0)
            self.assertTrue(json.loads(buf.getvalue())["ok"])

            ws = root / "clean_ws"
            ws.mkdir()
            (ws / "Clean.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")
            hidden = root / "h.jsonl"
            hidden.write_text(json.dumps({"id": "H1", "source_signature": "(x : Nat) : x + 1 = 1 + x"}) + "\n", encoding="utf-8")
            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                rc2 = cli_main(["leak-check", str(ws), str(hidden)])
            self.assertEqual(rc2, 0)
            self.assertTrue(json.loads(buf2.getvalue())["ok"])


if __name__ == "__main__":
    unittest.main()
