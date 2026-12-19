"""Offline tests for `lean_klone.lsp` (persistent Lean 4 LSP session)."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

from lean_klone.lsp import LeanLspSession
from lean_klone.validation import ValidationError

FAKE_LSP_SERVER = r"""
import json, sys

def send(obj):
    body = json.dumps(obj).encode("utf-8")
    sys.stdout.buffer.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
    sys.stdout.buffer.flush()

def read():
    hdr = b""
    while not hdr.endswith(b"\r\n\r\n"):
        b = sys.stdin.buffer.read(1)
        if not b:
            return None
        hdr += b
    n = 0
    for ln in hdr.decode("ascii").split("\r\n"):
        if ln.lower().startswith("content-length:"):
            n = int(ln.split(":", 1)[1].strip())
    return json.loads(sys.stdin.buffer.read(n).decode("utf-8"))

docs = {}
while True:
    msg = read()
    if msg is None:
        break
    m = msg.get("method")
    if m == "initialize":
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {"capabilities": {}}})
    elif m == "shutdown":
        send({"jsonrpc": "2.0", "id": msg["id"], "result": None})
    elif m == "exit":
        break
    elif m in ("textDocument/didOpen", "textDocument/didChange"):
        td = msg["params"]["textDocument"]
        uri, ver = td["uri"], td["version"]
        text = td["text"] if m.endswith("didOpen") else msg["params"]["contentChanges"][0]["text"]
        docs[uri] = (ver, text)
        diags = []
        if "BAD" in text:
            diags.append({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 3}}, "severity": 1, "message": "unknown identifier 'BAD'"})
        if "WARN" in text:
            diags.append({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 4}}, "severity": 2, "message": "unused variable"})
        if "sorry" in text:
            diags.append({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 5}}, "severity": 2, "message": "declaration uses `sorry`"})
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": diags}})
        send({"jsonrpc": "2.0", "method": "$/lean/fileProgress", "params": {"textDocument": {"uri": uri, "version": ver}, "processing": False}})
    elif m == "$/lean/plainGoal":
        uri = msg["params"]["textDocument"]["uri"]
        pos = msg["params"]["position"]
        # Server->client request with a fixed ID distinct from ordinary client request IDs.
        send({"jsonrpc": "2.0", "id": 999, "method": "window/workDoneProgress/create", "params": {"token": "t"}})
        reply = read()
        assert reply and reply.get("id") == 999 and "result" in reply
        tag = "EDITED" if "EDITED" in docs.get(uri, (0, ""))[1] else "ORIG"
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {"goals": [f"⊢ {tag} (at {pos['line']}:{pos['character']})"]}})
"""


class LspLoopTests(unittest.TestCase):
    def _make_server(self, root: Path) -> tuple[Path, list[str]]:
        proj = root / "proj"
        proj.mkdir()
        srv = root / "fake_lsp.py"
        srv.write_text(FAKE_LSP_SERVER, encoding="utf-8")
        return proj, [sys.executable, str(srv)]

    def test_session_check_change_goal_and_bounds(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj, argv = self._make_server(root)
            f = proj / "Foo.lean"
            f.write_text("theorem t : True := BAD\n", encoding="utf-8")

            with LeanLspSession(proj, server_argv=argv, init_timeout=10.0) as sess:
                r1 = sess.check("Foo.lean", timeout=10.0)
                self.assertFalse(r1.ok)
                self.assertFalse(r1.has_sorry)
                self.assertEqual(r1.diagnostics[0].severity, "error")
                self.assertEqual((r1.diagnostics[0].line, r1.diagnostics[0].col), (1, 1))

                f.write_text("theorem t : True := WARN\n", encoding="utf-8")
                r2 = sess.check("Foo.lean", timeout=10.0)
                self.assertTrue(r2.ok)
                self.assertEqual(r2.diagnostics[0].severity, "warning")

                f.write_text("theorem t : True := sorry\n", encoding="utf-8")
                r_sorry = sess.check("Foo.lean", timeout=10.0)
                self.assertTrue(r_sorry.ok)
                self.assertTrue(r_sorry.has_sorry)
                self.assertTrue(r_sorry.to_dict()["has_sorry"])

                f.write_text("theorem t : True := trivial\n", encoding="utf-8")
                r3 = sess.check("Foo.lean", timeout=10.0)
                self.assertTrue(r3.ok)
                self.assertFalse(r3.has_sorry)
                self.assertEqual(r3.diagnostics, ())

                goals = sess.goal("Foo.lean", 1, 20, timeout=10.0)
                self.assertEqual(goals, ["⊢ ORIG (at 0:19)"])

                f.write_text("-- EDITED\ntheorem t : True := trivial\n", encoding="utf-8")
                goals2 = sess.goal("Foo.lean", 2, 20, timeout=10.0)
                self.assertEqual(goals2, ["⊢ EDITED (at 1:19)"])

                with self.assertRaises(ValidationError):
                    sess.check("../escape.lean")
                with self.assertRaises(ValidationError):
                    sess.goal("Foo.lean", 0, 1)

            with self.assertRaises(ValidationError):
                LeanLspSession(proj, isolated=True)

            with self.assertRaises(RuntimeError) as ctx:
                LeanLspSession(proj, server_argv=[sys.executable, "-c", "import sys; sys.stderr.write('boom-lsp\\n'); sys.exit(1)"])
            self.assertIn("boom-lsp", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
