"""Offline tests for `lean_klone.lsp` (persistent Lean 4 LSP session)."""

from __future__ import annotations

import json
import os
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest import mock

from lean_klone.lsp import (
    WATCHED_FILE_CHANGED,
    WATCHED_FILE_DELETED,
    LeanLspSession,
    LspCancelledError,
)
from lean_klone.validation import ValidationError

FAKE_LSP_SERVER = r"""
import json, os, sys

log_path = sys.argv[1] if len(sys.argv) > 1 else None
if log_path:
    with open(log_path, "a", encoding="utf-8") as f:
        f.write(json.dumps({"tz": os.environ.get("TZ")}) + "\n")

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
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver, text = docs[uri]
        # Colliding server->client request with the same numeric ID as client request
        send({"jsonrpc": "2.0", "id": msg["id"], "method": "workspace/inlayHint/refresh"})
        reply = read()
        assert reply and reply.get("id") == msg["id"] and "result" in reply
        diags = []
        if "BAD" in text:
            diags.append({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 3}}, "severity": 1, "message": "unknown identifier 'BAD'"})
        if "WARN" in text:
            diags.append({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 4}}, "severity": 2, "message": "unused variable"})
        if "SORRYW" in text:
            diags.append({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 5}}, "severity": 2, "message": "declaration uses `sorry`"})
        if "SORRYE" in text:
            diags.append({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 5}}, "severity": 1, "message": "declaration uses `sorry`"})
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": diags}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
    elif m == "$/lean/plainGoal":
        uri = msg["params"]["textDocument"]["uri"]
        pos = msg["params"]["position"]
        send({"jsonrpc": "2.0", "id": msg["id"], "method": "window/workDoneProgress/create", "params": {"token": "t"}})
        reply = read()
        assert reply and reply.get("id") == msg["id"] and "result" in reply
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
                self.assertEqual(r1.diagnostics[0].severity, "error")
                self.assertEqual((r1.diagnostics[0].line, r1.diagnostics[0].col), (1, 1))

                f.write_text("theorem t : True := WARN\n", encoding="utf-8")
                r2 = sess.check("Foo.lean", timeout=10.0)
                self.assertTrue(r2.ok)
                self.assertEqual(r2.diagnostics[0].severity, "warning")

                f.write_text("theorem t : True := trivial\n", encoding="utf-8")
                r3 = sess.check("Foo.lean", timeout=10.0)
                self.assertTrue(r3.ok)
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

    def test_open_file_lru_eviction_watched_files_and_single_crash_recovery(self) -> None:
        flaky_lsp = r"""
import json, pathlib, sys

log_path = pathlib.Path(sys.argv[1])
def log(ev):
    with log_path.open("a", encoding="utf-8") as f:
        f.write(json.dumps(ev) + "\n")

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
crashed_once = set()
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
    elif m == "textDocument/didOpen":
        td = msg["params"]["textDocument"]
        docs[td["uri"]] = (td["version"], td["text"])
        log({"op": "open", "uri": td["uri"]})
    elif m == "textDocument/didChange":
        td = msg["params"]["textDocument"]
        docs[td["uri"]] = (td["version"], msg["params"]["contentChanges"][0]["text"])
    elif m == "textDocument/didClose":
        uri = msg["params"]["textDocument"]["uri"]
        docs.pop(uri, None)
        log({"op": "close", "uri": uri})
    elif m == "workspace/didChangeWatchedFiles":
        log({"op": "watched", "changes": msg["params"]["changes"]})
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver, text = docs[uri]
        if "FLAKY_ONCE" in text and uri not in crashed_once:
            crashed_once.add(uri)
            send({"jsonrpc": "2.0", "id": msg["id"], "error": {"code": -32003, "message": "file worker crashed"}})
            continue
        if "ALWAYS_CRASH" in text:
            send({"jsonrpc": "2.0", "id": msg["id"], "error": {"code": -32003, "message": "permanent worker crash"}})
            continue
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": []}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "proj"
            proj.mkdir()
            for name, content in (
                ("A.lean", "theorem a : True := trivial\n"),
                ("B.lean", "theorem b : True := trivial\n"),
                ("C.lean", "theorem c : True := trivial\n"),
                ("Flaky.lean", "-- FLAKY_ONCE\ntheorem f : True := trivial\n"),
                ("Broken.lean", "-- ALWAYS_CRASH\ntheorem z : True := trivial\n"),
            ):
                (proj / name).write_text(content, encoding="utf-8")
            ev_log = root / "events.jsonl"
            srv = root / "flaky_lsp.py"
            srv.write_text(flaky_lsp, encoding="utf-8")

            with LeanLspSession(proj, server_argv=[sys.executable, str(srv), str(ev_log)], max_open_files=2) as sess:
                self.assertTrue(sess.check("A.lean").ok)
                self.assertTrue(sess.check("B.lean").ok)
                self.assertEqual(sess.open_files, ("A.lean", "B.lean"))
                # Opening C.lean must evict A.lean (oldest LRU) via didClose.
                self.assertTrue(sess.check("C.lean").ok)
                self.assertEqual(sess.open_files, ("B.lean", "C.lean"))

                # notify_watched_files sends workspace/didChangeWatchedFiles and closes deleted URIs.
                sess.notify_watched_files([("B.lean", WATCHED_FILE_CHANGED), ("C.lean", WATCHED_FILE_DELETED)])
                self.assertEqual(sess.open_files, ("B.lean",))

                # Single crash auto-recovers once and sets recovered=True.
                r_flaky = sess.check("Flaky.lean", retry_on_crash=True)
                self.assertTrue(r_flaky.ok)
                self.assertTrue(r_flaky.recovered)
                self.assertTrue(r_flaky.to_dict()["recovered"])

                # Permanent worker crash fails after at most 1 retry (no infinite loop).
                with self.assertRaises(RuntimeError):
                    sess.check("Broken.lean", retry_on_crash=True)

            events = [json.loads(ln) for ln in ev_log.read_text(encoding="utf-8").splitlines()]
            closed_uris = [e["uri"] for e in events if e["op"] == "close"]
            self.assertTrue(any(u.endswith("/A.lean") for u in closed_uris))
            self.assertTrue(any(u.endswith("/C.lean") for u in closed_uris))
            self.assertTrue(any(e["op"] == "watched" for e in events))

    def test_setup_file_error_forces_reopen_and_close_all_files_reloads(self) -> None:
        """Reproduces Lean 4's cached `lake setup-file` failure until `didClose` + `didOpen`."""
        setup_cache_lsp = r"""
import json, pathlib, sys

flag_path = pathlib.Path(sys.argv[1])
ev_path = pathlib.Path(sys.argv[2])
def log(ev):
    with ev_path.open("a", encoding="utf-8") as f:
        f.write(json.dumps(ev) + "\n")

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
setup_ok = {}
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
    elif m == "textDocument/didOpen":
        td = msg["params"]["textDocument"]
        docs[td["uri"]] = td["version"]
        # Setup-file only runs on didOpen (matching real Lean 4 LSP watchdog behavior).
        setup_ok[td["uri"]] = flag_path.exists()
        log({"op": "open", "uri": td["uri"], "setup_ok": setup_ok[td["uri"]]})
    elif m == "textDocument/didChange":
        td = msg["params"]["textDocument"]
        docs[td["uri"]] = td["version"]
        log({"op": "change", "uri": td["uri"]})
    elif m == "textDocument/didClose":
        uri = msg["params"]["textDocument"]["uri"]
        docs.pop(uri, None)
        setup_ok.pop(uri, None)
        log({"op": "close", "uri": uri})
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver = docs[uri]
        diags = []
        if not setup_ok.get(uri, False):
            diags = [{
                "severity": 1,
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}},
                "message": "failed to run lake setup-file: unknown module Dep",
            }]
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": diags}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "proj"
            proj.mkdir()
            (proj / "DepUser.lean").write_text("import Dep\ntheorem ok : True := trivial\n", encoding="utf-8")
            dep_built = root / "dep.olean"
            ev_log = root / "events.jsonl"
            srv = root / "setup_lsp.py"
            srv.write_text(setup_cache_lsp, encoding="utf-8")

            with LeanLspSession(proj, server_argv=[sys.executable, str(srv), str(dep_built), str(ev_log)]) as sess:
                # Before Dep is built, setup-file fails.
                r1 = sess.check("DepUser.lean")
                self.assertFalse(r1.ok)
                self.assertIn("setup-file", r1.diagnostics[0].message)

                # Once Dep is built, next check MUST close+reopen (not just didChange) so setup-file reruns.
                dep_built.write_text("built", encoding="utf-8")
                r2 = sess.check("DepUser.lean")
                self.assertTrue(r2.ok)
                self.assertEqual(r2.diagnostics, ())

                # Explicit close_all_files closes open docs while keeping the LSP process alive.
                self.assertEqual(sess.close_all_files(), 1)
                self.assertEqual(sess.open_files, ())
                self.assertTrue(sess.is_alive())

            events = [json.loads(ln) for ln in ev_log.read_text(encoding="utf-8").splitlines()]
            ops = [e["op"] for e in events]
            self.assertEqual(ops, ["open", "close", "open", "close"])

    def test_timezone_defaults_to_utc_and_preserves_explicit_override(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "proj"
            proj.mkdir()
            (proj / "Foo.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
            srv = root / "fake_lsp.py"
            srv.write_text(FAKE_LSP_SERVER, encoding="utf-8")
            log_path = root / "tz.jsonl"
            argv = [sys.executable, str(srv), str(log_path)]

            with mock.patch.dict(os.environ, {}, clear=True):
                with LeanLspSession(proj, server_argv=argv, init_timeout=10.0):
                    pass
                with LeanLspSession(proj, server_argv=argv, init_timeout=10.0, extra_env={"TZ": "Asia/Tokyo"}):
                    pass

            rows = [json.loads(line) for line in log_path.read_text(encoding="utf-8").splitlines()]
            self.assertEqual([row["tz"] for row in rows], ["UTC", "Asia/Tokyo"])

    def test_sorry_diagnostics_are_not_classified_in_python(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "proj"
            proj.mkdir()
            srv = root / "fake_lsp.py"
            srv.write_text(FAKE_LSP_SERVER, encoding="utf-8")
            f = proj / "Sorry.lean"

            with LeanLspSession(proj, server_argv=[sys.executable, str(srv)], init_timeout=10.0) as sess:
                f.write_text("theorem t : True := SORRYW\n", encoding="utf-8")
                warn = sess.check("Sorry.lean", timeout=10.0)
                self.assertTrue(warn.ok)
                self.assertEqual(warn.diagnostics[0].severity, "warning")
                self.assertIn("sorry", warn.diagnostics[0].message)
                self.assertNotIn("has_sorry", warn.to_dict())
                self.assertFalse(hasattr(warn, "has_sorry"))

                f.write_text("theorem t : True := SORRYE\n", encoding="utf-8")
                err = sess.check("Sorry.lean", timeout=10.0)
                self.assertFalse(err.ok)
                self.assertEqual(err.diagnostics[0].severity, "error")
                self.assertIn("sorry", err.diagnostics[0].message)
                self.assertNotIn("has_sorry", err.to_dict())
                self.assertFalse(hasattr(err, "has_sorry"))

    def test_inbox_invocation_passes_old_flag_by_default_and_respects_old_false(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj, argv = self._make_server(root)
            argv_log = root / "inbox_argv.txt"
            fake_inbox = root / "fake-inbox"
            fake_inbox.write_text(
                f"#!/usr/bin/env bash\n"
                f"echo \"$*\" >> \"{argv_log}\"\n"
                f"exec {argv[0]} {argv[1]}\n",
                encoding="utf-8",
            )
            fake_inbox.chmod(0o755)

            with LeanLspSession(proj, inbox=fake_inbox, isolated=True, init_timeout=10.0):
                pass
            with LeanLspSession(proj, inbox=fake_inbox, isolated=True, old=False, init_timeout=10.0):
                pass

            lines = argv_log.read_text(encoding="utf-8").splitlines()
            self.assertEqual(len(lines), 2)
            self.assertTrue(lines[0].endswith(" lake --old serve"), lines[0])
            self.assertTrue(lines[1].endswith(" lake serve"), lines[1])
            self.assertNotIn("--old", lines[1])

    def test_file_progress_fatal_error_forces_reopen_and_timeout_sends_cancel(self) -> None:
        watchdog_lsp = r"""
import json, pathlib, sys, time

ev_path = pathlib.Path(sys.argv[1])
def log(ev):
    with ev_path.open("a", encoding="utf-8") as f:
        f.write(json.dumps(ev) + "\n")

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
first_fatal = True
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
    elif m == "$/cancelRequest":
        log({"op": "cancel", "id": msg["params"]["id"]})
    elif m == "textDocument/didOpen":
        td = msg["params"]["textDocument"]
        docs[td["uri"]] = (td["version"], td["text"])
        log({"op": "open", "uri": td["uri"]})
    elif m == "textDocument/didClose":
        uri = msg["params"]["textDocument"]["uri"]
        docs.pop(uri, None)
        log({"op": "close", "uri": uri})
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver, text = docs[uri]
        if "HANG" in text:
            # Wait without replying so client times out and sends $/cancelRequest.
            continue
        if first_fatal:
            first_fatal = False
            # Emit Lean Watchdog fatalError (kind == 2) without English setup-file text.
            send({"jsonrpc": "2.0", "method": "$/lean/fileProgress", "params": {"textDocument": {"uri": uri, "version": ver}, "processing": [{"kind": 2}]}})
            send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": [{"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}, "severity": 1, "message": "opaque worker abort"}]}})
            send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
        else:
            send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": []}})
            send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "proj"
            proj.mkdir()
            (proj / "A.lean").write_text("theorem a : True := trivial\n", encoding="utf-8")
            (proj / "Hang.lean").write_text("-- HANG\n", encoding="utf-8")
            ev_log = root / "events.jsonl"
            srv = root / "watchdog_lsp.py"
            srv.write_text(watchdog_lsp, encoding="utf-8")

            with LeanLspSession(proj, server_argv=[sys.executable, str(srv), str(ev_log)]) as sess:
                # 1. Watchdog $/lean/fileProgress kind==2 marks URI for reopen on next check.
                r1 = sess.check("A.lean", timeout=5.0)
                self.assertFalse(r1.ok)
                r2 = sess.check("A.lean", timeout=5.0)
                self.assertTrue(r2.ok)

                # 2. Timeout sends $/cancelRequest before closing.
                with self.assertRaises(TimeoutError):
                    sess.check("Hang.lean", timeout=0.15, retry_on_crash=False)

            events = [json.loads(ln) for ln in ev_log.read_text(encoding="utf-8").splitlines()]
            a_ops = [e["op"] for e in events if e.get("uri", "").endswith("/A.lean")]
            self.assertEqual(a_ops, ["open", "close", "open"])
            self.assertTrue(any(e["op"] == "cancel" for e in events))

    def test_cancel_check_sends_cancel_request_and_keeps_session_usable(self) -> None:
        cancel_lsp = r"""
import json, pathlib, sys

ev_path = pathlib.Path(sys.argv[1])
def log(ev):
    with ev_path.open("a", encoding="utf-8") as f:
        f.write(json.dumps(ev) + "\n")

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
    elif m == "$/cancelRequest":
        cid = msg["params"]["id"]
        log({"op": "cancel", "id": cid})
        send({"jsonrpc": "2.0", "id": cid, "error": {"code": -32800, "message": "Request cancelled"}})
    elif m in ("textDocument/didOpen", "textDocument/didChange"):
        td = msg["params"]["textDocument"]
        text = td["text"] if m.endswith("didOpen") else msg["params"]["contentChanges"][0]["text"]
        docs[td["uri"]] = (td["version"], text)
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver, text = docs[uri]
        if "HOLD_FOR_CANCEL" in text:
            log({"op": "wait_started", "id": msg["id"]})
            continue
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": []}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
    elif m == "$/lean/plainGoal":
        uri = msg["params"]["textDocument"]["uri"]
        _, text = docs[uri]
        if "HOLD_GOAL" in text:
            log({"op": "goal_started", "id": msg["id"]})
            continue
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {"goals": ["⊢ True"]}})
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "proj"
            proj.mkdir()
            (proj / "Slow.lean").write_text("-- HOLD_FOR_CANCEL\n", encoding="utf-8")
            (proj / "Fast.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")
            (proj / "SlowGoal.lean").write_text("-- HOLD_GOAL\ntheorem g : True := trivial\n", encoding="utf-8")
            ev_log = root / "events.jsonl"
            srv = root / "cancel_lsp.py"
            srv.write_text(cancel_lsp, encoding="utf-8")

            with LeanLspSession(proj, server_argv=[sys.executable, str(srv), str(ev_log)]) as sess:
                self.assertFalse(issubclass(LspCancelledError, RuntimeError))
                pid_before = sess.pid

                # Cancel mid-check after 50ms.
                cancelled = threading.Event()
                timer = threading.Timer(0.05, cancelled.set)
                timer.start()
                t0 = time.monotonic()
                try:
                    with self.assertRaises(LspCancelledError):
                        sess.check("Slow.lean", timeout=10.0, cancel_check=cancelled.is_set)
                finally:
                    timer.cancel()
                self.assertLess(time.monotonic() - t0, 1.0)
                self.assertTrue(sess.is_alive())
                self.assertEqual(sess.pid, pid_before)

                # Same warm session remains usable for subsequent check and goal calls.
                r_fast = sess.check("Fast.lean", timeout=5.0)
                self.assertTrue(r_fast.ok)
                self.assertEqual(sess.goal("Fast.lean", 1, 1, timeout=5.0), ["⊢ True"])

                # Cancel mid-goal as well.
                self.assertTrue(sess.check("SlowGoal.lean", timeout=5.0).ok)
                cancelled_goal = threading.Event()
                timer2 = threading.Timer(0.05, cancelled_goal.set)
                timer2.start()
                try:
                    with self.assertRaises(LspCancelledError):
                        sess.goal("SlowGoal.lean", 1, 1, timeout=10.0, cancel_check=cancelled_goal.is_set)
                finally:
                    timer2.cancel()
                self.assertTrue(sess.is_alive())
                self.assertTrue(sess.check("Fast.lean", timeout=5.0).ok)

            events = [json.loads(ln) for ln in ev_log.read_text(encoding="utf-8").splitlines()]
            cancels = [e for e in events if e["op"] == "cancel"]
            self.assertEqual(len(cancels), 2)

    def test_did_close_on_cancel_and_timeout_without_retry_doubling(self) -> None:
        hang_lsp = r"""
import json, pathlib, sys

ev_path = pathlib.Path(sys.argv[1])
def log(ev):
    with ev_path.open("a", encoding="utf-8") as f:
        f.write(json.dumps(ev) + "\n")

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
    elif m == "$/cancelRequest":
        log({"op": "cancel", "id": msg["params"]["id"]})
    elif m == "textDocument/didOpen":
        td = msg["params"]["textDocument"]
        docs[td["uri"]] = (td["version"], td["text"])
        log({"op": "open", "uri": td["uri"]})
    elif m == "textDocument/didClose":
        uri = msg["params"]["textDocument"]["uri"]
        docs.pop(uri, None)
        log({"op": "close", "uri": uri})
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver, text = docs[uri]
        log({"op": "wait", "uri": uri})
        if "HANG" in text:
            continue
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": []}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "proj"
            proj.mkdir()
            (proj / "HangTimeout.lean").write_text("-- HANG\n", encoding="utf-8")
            (proj / "HangCancel.lean").write_text("-- HANG\n", encoding="utf-8")
            (proj / "HangGoal.lean").write_text("-- HANG\n", encoding="utf-8")
            (proj / "Fast.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")
            ev_log = root / "events.jsonl"
            srv = root / "hang_lsp.py"
            srv.write_text(hang_lsp, encoding="utf-8")

            with LeanLspSession(proj, server_argv=[sys.executable, str(srv), str(ev_log)]) as sess:
                # 1. TimeoutError with retry_on_crash=True MUST NOT retry/double timeout and MUST send didClose.
                t0 = time.monotonic()
                with self.assertRaises(TimeoutError):
                    sess.check("HangTimeout.lean", timeout=0.2, retry_on_crash=True)
                elapsed = time.monotonic() - t0
                self.assertLess(elapsed, 0.35, f"TimeoutError retried and doubled timeout ({elapsed:.2f}s)")
                self.assertNotIn("HangTimeout.lean", sess.open_files)

                # 2. LspCancelledError sends both $/cancelRequest and textDocument/didClose.
                cancelled = threading.Event()
                timer = threading.Timer(0.05, cancelled.set)
                timer.start()
                try:
                    with self.assertRaises(LspCancelledError):
                        sess.check("HangCancel.lean", timeout=5.0, cancel_check=cancelled.is_set)
                finally:
                    timer.cancel()
                self.assertNotIn("HangCancel.lean", sess.open_files)

                # 3. goal() triggering check() on unopened hanging file also sends didClose on TimeoutError.
                with self.assertRaises(TimeoutError):
                    sess.goal("HangGoal.lean", 1, 1, timeout=0.2)
                self.assertNotIn("HangGoal.lean", sess.open_files)

                # Session remains healthy for subsequent checks.
                self.assertTrue(sess.check("Fast.lean", timeout=5.0).ok)

            events = [json.loads(ln) for ln in ev_log.read_text(encoding="utf-8").splitlines()]
            wait_timeout = [e for e in events if e["op"] == "wait" and e["uri"].endswith("/HangTimeout.lean")]
            self.assertEqual(len(wait_timeout), 1, "TimeoutError must never retry waitForDiagnostics")
            for fname in ("HangTimeout.lean", "HangCancel.lean", "HangGoal.lean"):
                self.assertTrue(
                    any(e["op"] == "close" and e["uri"].endswith(f"/{fname}") for e in events),
                    f"expected textDocument/didClose for {fname}",
                )

    def test_lsp_pool_evicts_dead_or_needs_recycle_session_on_timeout(self) -> None:
        from lean_klone.custodian import WorkspaceCustodian, _LspPool
        from lean_klone.store import TrustedBaseLayer

        class _FakeSession:
            def __init__(self, *, alive: bool, needs_recycle: bool) -> None:
                self._alive = alive
                self.needs_recycle = needs_recycle
                self.closed = False

            def is_alive(self) -> bool:
                return self._alive and not self.closed

            def close(self) -> None:
                self.closed = True

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            layer = TrustedBaseLayer(name="base", toolchain="v4.36.0", path=root)
            rec = WorkspaceCustodian(workspace_id="ws1", layer=layer, path=root)

            # 1. Alive healthy session stays warm on TimeoutError.
            s_ok = _FakeSession(alive=True, needs_recycle=False)
            pool = _LspPool(2, lambda _r: s_ok)  # type: ignore[arg-type]
            with self.assertRaises(TimeoutError):
                with pool.acquire(rec, timeout_s=1.0):
                    raise TimeoutError("slow file")
            self.assertIn("ws1", pool.warm_workspace_ids())
            self.assertFalse(s_ok.closed)

            # 2. Session whose didClose failed (needs_recycle=True) is evicted on TimeoutError.
            s_ok.needs_recycle = True
            with self.assertRaises(TimeoutError):
                with pool.acquire(rec, timeout_s=1.0):
                    raise TimeoutError("wedged pipe")
            self.assertNotIn("ws1", pool.warm_workspace_ids())
            self.assertTrue(s_ok.closed)

            # 3. Dead session (is_alive=False) is evicted on TimeoutError.
            s_dead = _FakeSession(alive=True, needs_recycle=False)
            pool2 = _LspPool(2, lambda _r: s_dead)  # type: ignore[arg-type]
            with self.assertRaises(TimeoutError):
                with pool2.acquire(rec, timeout_s=1.0):
                    s_dead._alive = False
                    raise TimeoutError("died during wait")
            self.assertNotIn("ws1", pool2.warm_workspace_ids())
            self.assertTrue(s_dead.closed)

    def test_lsp_stderr_file_capped_on_check(self) -> None:
        import lean_klone.lsp as lsp_mod

        noisy_lsp = r"""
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
        docs[td["uri"]] = td["version"]
    elif m == "textDocument/waitForDiagnostics":
        sys.stderr.write("X" * 8192 + "\n")
        sys.stderr.flush()
        uri = msg["params"]["uri"]
        ver = docs[uri]
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": []}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "proj"
            proj.mkdir()
            (proj / "Noisy.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")
            srv = root / "noisy_lsp.py"
            srv.write_text(noisy_lsp, encoding="utf-8")

            with mock.patch.object(lsp_mod, "MAX_LSP_STDERR_BYTES", 1024):
                with LeanLspSession(proj, server_argv=[sys.executable, str(srv)]) as sess:
                    self.assertTrue(sess.check("Noisy.lean").ok)
                    size = os.fstat(sess._stderr_file.fileno()).st_size
                    self.assertLessEqual(size, 1024)


if __name__ == "__main__":
    unittest.main()
