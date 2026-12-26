"""Unit tests for the Pantograph-style persistent `VerifierSession` JSON-lines client."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

from lean_klone.eval.verifier_client import (
    VerifierProtocolError,
    VerifierSession,
    VerifierTimeoutError,
)


FAKE_SERVE_SCRIPT = """
import json, sys, time
from pathlib import Path

envs = {}
next_id = 1

for line in sys.stdin:
    line = line.strip()
    if not line:
        continue
    req = json.loads(line)
    rid = req.get("id")
    cmd = req.get("cmd")
    params = req.get("params") or {}

    if cmd == "ping":
        resp = {"id": rid, "ok": True, "result": {"pong": True, "loaded_envs": len(envs)}}
    elif cmd == "quit":
        resp = {"id": rid, "ok": True, "result": {"bye": True}}
        sys.stdout.write(json.dumps(resp) + "\\n")
        sys.stdout.flush()
        break
    elif cmd == "env.load":
        eid = next_id
        next_id += 1
        envs[eid] = params
        resp = {"id": rid, "ok": True, "result": {"env_id": eid, "module_count": len(params["modules"]), "wall_ms": 3}}
    elif cmd == "env.unload":
        eid = params["env_id"]
        existed = eid in envs
        envs.pop(eid, None)
        resp = {"id": rid, "ok": True, "result": {"unloaded": eid, "existed": existed, "remaining_envs": len(envs)}}
    elif cmd == "inspect":
        eid = params["env_id"]
        if eid not in envs:
            resp = {"id": rid, "ok": False, "error": {"code": "unknown_env", "message": f"unknown env_id: {eid}"}}
        else:
            out = Path(params["output_file"])
            out.write_text(json.dumps({
                "schema": 2,
                "modules": params["modules"],
                "declarations": [],
                "nodes": [],
                "axioms": ["propext"],
                "missing_constants": [],
                "kernel_replay": {"ok": True, "wall_ms": 0, "skipped": bool(params.get("skip_replay"))},
            }), encoding="utf-8")
            resp = {"id": rid, "ok": True, "result": {"output_file": str(out), "wall_ms": 2}}
    elif cmd == "defeq":
        out = Path(params["output_file"])
        out.write_text(json.dumps([{"original_name": "A.t", "name": "A.t", "fields": []}]), encoding="utf-8")
        resp = {"id": rid, "ok": True, "result": {"output_file": str(out), "wall_ms": 1}}
    elif cmd == "entail":
        out = Path(params["output_file"])
        out.write_text(json.dumps([{"original_name": "A.t", "discharged": True, "method": "strengthened"}]), encoding="utf-8")
        resp = {"id": rid, "ok": True, "result": {"output_file": str(out), "wall_ms": 1}}
    elif cmd == "env.check":
        out = Path(params["output_file"])
        out.write_text(json.dumps({"schema": 1, "changes": [], "inventory": []}), encoding="utf-8")
        resp = {"id": rid, "ok": True, "result": {"output_file": str(out), "wall_ms": 1}}
    elif cmd == "sleep":
        time.sleep(float(params.get("seconds", 2.0)))
        resp = {"id": rid, "ok": True, "result": {}}
    else:
        resp = {"id": rid, "ok": False, "error": {"code": "unknown_cmd", "message": cmd}}

    sys.stdout.write(json.dumps(resp) + "\\n")
    sys.stdout.flush()
"""


class VerifierSessionTests(unittest.TestCase):
    def test_persistent_session_handle_lifecycle_and_rpcs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            srv = root / "fake_serve.py"
            srv.write_text(FAKE_SERVE_SCRIPT, encoding="utf-8")

            with VerifierSession(
                [sys.executable, str(srv)],
                cwd=root,
                env={},
                stderr_path=root / "serve.stderr",
            ) as session:
                self.assertEqual(session.ping()["loaded_envs"], 0)
                h1 = session.load_env(["Demo.A"], [root / "orig"])
                self.assertEqual(h1.env_id, 1)
                self.assertEqual(session.ping()["loaded_envs"], 1)

                exp = session.inspect(h1, "export", root / "orig.json", skip_replay=True)
                self.assertTrue(exp["kernel_replay"]["skipped"])

                session.unload_env(h1)
                self.assertEqual(session.ping()["loaded_envs"], 0)

                # Using an unloaded handle must raise VerifierProtocolError(code="unknown_env").
                with self.assertRaises(VerifierProtocolError) as ctx:
                    session.inspect(h1, "export", root / "fail.json")
                self.assertEqual(ctx.exception.code, "unknown_env")

                h2 = session.load_env(["Demo.A"], [root / "cand"])
                self.assertEqual(h2.env_id, 2)
                defeq = session.defeq(h2, root / "req.json", root / "defeq.json")
                self.assertEqual(defeq[0]["original_name"], "A.t")
                ent = session.entail(h2, root / "req.json", root / "entail.json")
                self.assertTrue(ent[0]["discharged"])
                ec = session.env_check(root / "orig", root / "cand", root / "ec.json", ["Demo.A"])
                self.assertEqual(ec["changes"], [])
                session.unload_env(h2)

    def test_session_timeout_kills_process_group(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            srv = root / "fake_serve.py"
            srv.write_text(FAKE_SERVE_SCRIPT, encoding="utf-8")
            with VerifierSession(
                [sys.executable, str(srv)],
                cwd=root,
                env={},
                stderr_path=root / "serve.stderr",
            ) as session:
                h = session.load_env(["Demo.A"], [root / "orig"])
                with self.assertRaises(VerifierTimeoutError):
                    try:
                        session.request("sleep", {"seconds": 10.0}, timeout=0.2)
                    finally:
                        # Unloading after timeout must be a safe no-op and never mask VerifierTimeoutError.
                        session.unload_env(h)
                self.assertTrue(session.is_dead)

    def test_audit_fixes_warnings_srcdir_and_import_all(self) -> None:
        from lean_klone.eval.gate import prune_stale_cache
        from lean_klone.eval.project import discover_modules
        from lean_klone.eval.validate import parse_compile_metrics

        # Structured linter warnings from `lean --json`
        stdout = "\n".join([
            json.dumps({"severity": "warning", "data": "unused variable `x` [linter.unusedVariables]"}),
            json.dumps({"severity": "warning", "data": "deprecated `foo` [linter.deprecated]"}),
            json.dumps({"severity": "warning", "data": "plain warning"}),
        ])
        parsed = parse_compile_metrics(stdout, "")
        self.assertEqual(len(parsed["warnings"]), 3)
        self.assertEqual(parsed["warning_tags"]["linter.unusedVariables"], 1)
        self.assertEqual(parsed["warning_tags"]["linter.deprecated"], 1)
        self.assertEqual(parsed["warning_tags"]["untagged"], 1)

        # `prune_stale_cache` respects `srcDir` and `discover_modules` parses `import all`
        with tempfile.TemporaryDirectory() as tmp:
            proj = Path(tmp)
            (proj / "lakefile.toml").write_text('name = "demo"\nsrcDir = "src"\n[[lean_lib]]\nname = "Demo"\n', encoding="utf-8")
            (proj / "src/Demo").mkdir(parents=True)
            (proj / "src/Demo/A.lean").write_text("def a := 1\n", encoding="utf-8")
            (proj / "src/Demo/B.lean").write_text("import all Demo.A\ndef b := a\n", encoding="utf-8")
            (proj / "src/Demo.lean").write_text("import Demo.B\n", encoding="utf-8")
            lib_dir = proj / ".lake/build/lib/lean/Demo"
            lib_dir.mkdir(parents=True)
            (lib_dir / "A.olean").write_bytes(b"ok")
            (lib_dir / "Stale.olean").write_bytes(b"stale")
            removed = prune_stale_cache(proj / ".lake/build/lib/lean", proj)
            self.assertEqual(removed, ["Demo/Stale.olean"])
            self.assertTrue((lib_dir / "A.olean").is_file())

            order, _, graph = discover_modules(proj)
            self.assertIn("Demo.A", graph["Demo.B"])
            self.assertLess(order.index("Demo.A"), order.index("Demo.B"))


if __name__ == "__main__":
    unittest.main()
