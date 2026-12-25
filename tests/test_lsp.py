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
    LspCheckResult,
    LspDiagnostic,
    summarize_check_results,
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

    def test_read_rpcs_goal_for_line_term_goal_hover_symbols_definition_and_code_actions(self) -> None:
        rich_lsp = r"""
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
        text = td["text"] if m.endswith("didOpen") else msg["params"]["contentChanges"][0]["text"]
        docs[td["uri"]] = (td["version"], text)
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver, _ = docs[uri]
        diags = [
            {
                "range": {"start": {"line": 1, "character": 2}, "end": {"line": 1, "character": 10}},
                "severity": 3,
                "message": "Try this: exact trivial",
                "data": {"suggestion": "exact trivial"},
            },
            {
                "range": {"start": {"line": 4, "character": 0}, "end": {"line": 4, "character": 5}},
                "severity": 2,
                "message": "far away warning",
            },
        ]
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": diags}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
    elif m == "$/lean/plainGoal":
        pos = msg["params"]["position"]
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {"goals": [f"⊢ goal@{pos['line']}:{pos['character']}"]}})
    elif m == "$/lean/plainTermGoal":
        pos = msg["params"]["position"]
        if pos["line"] == 0:
            send({"jsonrpc": "2.0", "id": msg["id"], "result": {"goal": "⊢ Nat → Nat"}})
        elif pos["line"] == 1:
            send({"jsonrpc": "2.0", "id": msg["id"], "result": {"rendered": "⊢ True"}})
        else:
            send({"jsonrpc": "2.0", "id": msg["id"], "result": None})
    elif m == "textDocument/hover":
        pos = msg["params"]["position"]
        if pos["line"] == 0:
            send({"jsonrpc": "2.0", "id": msg["id"], "result": {"contents": {"kind": "markdown", "value": "```lean\nNat.add : Nat → Nat → Nat\n```"}}})
        elif pos["line"] == 1:
            send({"jsonrpc": "2.0", "id": msg["id"], "result": {"contents": [{"language": "lean", "value": "def f : Nat"}, "doc text"]}})
        elif pos["line"] == 2:
            send({"jsonrpc": "2.0", "id": msg["id"], "result": {"contents": "plain hover"}})
        else:
            send({"jsonrpc": "2.0", "id": msg["id"], "result": None})
    elif m == "textDocument/documentSymbol":
        uri = msg["params"]["textDocument"]["uri"]
        if uri.endswith("Flat.lean"):
            send({
                "jsonrpc": "2.0",
                "id": msg["id"],
                "result": [
                    {
                        "name": "flat_def",
                        "kind": 12,
                        "containerName": "MyNs",
                        "location": {
                            "uri": uri,
                            "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 12}},
                        },
                    }
                ],
            })
        else:
            send({
                "jsonrpc": "2.0",
                "id": msg["id"],
                "result": [
                    {
                        "name": "MyNs",
                        "kind": 3,
                        "detail": "namespace",
                        "range": {"start": {"line": 0, "character": 0}, "end": {"line": 3, "character": 8}},
                        "selectionRange": {"start": {"line": 0, "character": 10}, "end": {"line": 0, "character": 14}},
                        "children": [
                            {
                                "name": "thm_a",
                                "kind": 12,
                                "detail": "True",
                                "range": {"start": {"line": 1, "character": 0}, "end": {"line": 2, "character": 9}},
                                "selectionRange": {"start": {"line": 1, "character": 8}, "end": {"line": 1, "character": 13}},
                            }
                        ],
                    }
                ],
            })
    elif m == "textDocument/definition":
        uri = msg["params"]["textDocument"]["uri"]
        pos = msg["params"]["position"]
        base_prefix = uri.rsplit("/", 1)[0]
        if pos["line"] == 0:
            send({
                "jsonrpc": "2.0",
                "id": msg["id"],
                "result": {
                    "uri": f"{base_prefix}/Defs.lean",
                    "range": {"start": {"line": 4, "character": 2}, "end": {"line": 4, "character": 9}},
                },
            })
        elif pos["line"] == 1:
            send({
                "jsonrpc": "2.0",
                "id": msg["id"],
                "result": [
                    {
                        "targetUri": "file:///opt/lean/Init/Prelude.lean",
                        "targetRange": {"start": {"line": 10, "character": 0}, "end": {"line": 12, "character": 0}},
                        "targetSelectionRange": {"start": {"line": 10, "character": 4}, "end": {"line": 10, "character": 8}},
                    }
                ],
            })
        else:
            send({"jsonrpc": "2.0", "id": msg["id"], "result": None})
    elif m == "textDocument/codeAction":
        uri = msg["params"]["textDocument"]["uri"]
        ctx_diags = msg["params"]["context"]["diagnostics"]
        if not ctx_diags:
            send({"jsonrpc": "2.0", "id": msg["id"], "result": []})
        else:
            sugg = ctx_diags[0].get("data", {}).get("suggestion", "trivial")
            send({
                "jsonrpc": "2.0",
                "id": msg["id"],
                "result": [
                    {
                        "title": f"Try this: {sugg}",
                        "kind": "quickfix",
                        "isPreferred": True,
                        "edit": {
                            "changes": {
                                uri: [
                                    {
                                        "range": {"start": {"line": 1, "character": 2}, "end": {"line": 1, "character": 10}},
                                        "newText": sugg,
                                    }
                                ]
                            }
                        },
                    },
                    {
                        "title": "Rewrite via documentChanges",
                        "kind": "refactor",
                        "edit": {
                            "documentChanges": [
                                {
                                    "textDocument": {"uri": uri, "version": 1},
                                    "edits": [
                                        {
                                            "range": {"start": {"line": 1, "character": 2}, "end": {"line": 1, "character": 10}},
                                            "newText": "by trivial",
                                        }
                                    ],
                                }
                            ]
                        },
                    },
                ],
            })
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "proj"
            proj.mkdir()
            (proj / "Main.lean").write_text(
                "theorem t : True := by\n  exact?\n  trivial\n-- end\n",
                encoding="utf-8",
            )
            (proj / "Flat.lean").write_text("def flat_def := 1\n", encoding="utf-8")
            srv = root / "rich_lsp.py"
            srv.write_text(rich_lsp, encoding="utf-8")

            with LeanLspSession(proj, server_argv=[sys.executable, str(srv)], init_timeout=10.0) as sess:
                # 1. goal_for_line queries character=0 and character=len(line_text) (8 for "  exact?").
                g_line = sess.goal_for_line("Main.lean", 2, timeout=10.0)
                self.assertEqual(g_line, {"before": ["⊢ goal@1:0"], "after": ["⊢ goal@1:8"]})
                with self.assertRaises(ValidationError):
                    sess.goal_for_line("Main.lean", 0)

                # 2. term_goal handles goal, rendered, and None.
                self.assertEqual(sess.term_goal("Main.lean", 1, 5, timeout=10.0), "⊢ Nat → Nat")
                self.assertEqual(sess.term_goal("Main.lean", 2, 3, timeout=10.0), "⊢ True")
                self.assertIsNone(sess.term_goal("Main.lean", 3, 1, timeout=10.0))

                # 3. hover handles MarkupContent, MarkedString list, plain string, and None.
                self.assertEqual(
                    sess.hover("Main.lean", 1, 1, timeout=10.0),
                    "```lean\nNat.add : Nat → Nat → Nat\n```",
                )
                self.assertEqual(
                    sess.hover("Main.lean", 2, 1, timeout=10.0),
                    "```lean\ndef f : Nat\n```\n\ndoc text",
                )
                self.assertEqual(sess.hover("Main.lean", 3, 1, timeout=10.0), "plain hover")
                self.assertIsNone(sess.hover("Main.lean", 4, 1, timeout=10.0))

                # 4. document_symbols handles hierarchical DocumentSymbol and flat SymbolInformation.
                syms = sess.document_symbols("Main.lean", timeout=10.0)
                self.assertEqual(len(syms), 1)
                self.assertEqual(syms[0]["name"], "MyNs")
                self.assertEqual(syms[0]["kind"], "namespace")
                self.assertEqual((syms[0]["line"], syms[0]["col"], syms[0]["end_line"], syms[0]["end_col"]), (1, 1, 4, 9))
                self.assertEqual(syms[0]["detail"], "namespace")
                self.assertEqual(len(syms[0]["children"]), 1)
                self.assertEqual(syms[0]["children"][0]["name"], "thm_a")
                self.assertEqual(syms[0]["children"][0]["kind"], "function")
                self.assertEqual(syms[0]["children"][0]["line"], 2)

                flat_syms = sess.document_symbols("Flat.lean", timeout=10.0)
                self.assertEqual(
                    flat_syms,
                    [
                        {
                            "name": "flat_def",
                            "kind": "function",
                            "line": 1,
                            "col": 1,
                            "end_line": 1,
                            "end_col": 13,
                            "detail": "MyNs",
                            "children": [],
                        }
                    ],
                )

                # 5. definition handles Location (project-relative), LocationLink (external), and None.
                defs_local = sess.definition("Main.lean", 1, 5, timeout=10.0)
                self.assertEqual(len(defs_local), 1)
                self.assertEqual(defs_local[0]["file"], "Defs.lean")
                self.assertEqual((defs_local[0]["line"], defs_local[0]["col"], defs_local[0]["end_line"], defs_local[0]["end_col"]), (5, 3, 5, 10))

                defs_ext = sess.definition("Main.lean", 2, 3, timeout=10.0)
                self.assertEqual(len(defs_ext), 1)
                self.assertEqual(defs_ext[0]["file"], "file:///opt/lean/Init/Prelude.lean")
                self.assertEqual(defs_ext[0]["uri"], "file:///opt/lean/Init/Prelude.lean")
                self.assertEqual((defs_ext[0]["line"], defs_ext[0]["col"], defs_ext[0]["end_line"], defs_ext[0]["end_col"]), (11, 5, 11, 9))

                self.assertEqual(sess.definition("Main.lean", 3, 1, timeout=10.0), [])

                # 6. code_actions passes overlapping raw diagnostics and normalizes WorkspaceEdit edits.
                actions = sess.code_actions("Main.lean", 2, 3, end_line=2, end_col=9, timeout=10.0)
                self.assertEqual(len(actions), 2)
                self.assertEqual(actions[0]["title"], "Try this: exact trivial")
                self.assertEqual(actions[0]["kind"], "quickfix")
                self.assertTrue(actions[0]["is_preferred"])
                self.assertEqual(
                    actions[0]["edits"],
                    [
                        {
                            "file": "Main.lean",
                            "uri": (proj / "Main.lean").resolve().as_uri(),
                            "line": 2,
                            "col": 3,
                            "end_line": 2,
                            "end_col": 11,
                            "new_text": "exact trivial",
                        }
                    ],
                )
                self.assertEqual(actions[1]["edits"][0]["new_text"], "by trivial")

                # Non-overlapping position passes zero diagnostics -> empty action list.
                self.assertEqual(sess.code_actions("Main.lean", 1, 1, timeout=10.0), [])
                with self.assertRaises(ValidationError):
                    sess.code_actions("Main.lean", 3, 5, end_line=2, end_col=1)

    def test_summarize_check_results_diagnostic_filters_preserve_default_and_truthful_ok(self) -> None:
        r = LspCheckResult(
            file="Foo.lean",
            ok=False,
            diagnostics=(
                LspDiagnostic("Foo.lean", 2, 1, 2, 5, "error", "err at line 2"),
                LspDiagnostic("Foo.lean", 5, 1, 7, 3, "warning", "multiline warn 5-7"),
                LspDiagnostic("Foo.lean", 10, 1, 10, 4, "info", "info at line 10"),
            ),
            elapsed_s=0.125,
        )

        # Default unfiltered output has exact original keys (no filtered/total_diagnostics).
        default = summarize_check_results([r])
        self.assertFalse(default["ok"])
        self.assertEqual(default["error_count"], 1)
        self.assertEqual(default["warning_count"], 1)
        self.assertEqual(len(default["diagnostics"]), 3)
        self.assertNotIn("filtered", default)
        self.assertNotIn("total_diagnostics", default)

        # Line-range filter catches overlapping multi-line diagnostic while keeping ok=False & full counts.
        by_line = summarize_check_results([r], start_line=6, end_line=10)
        self.assertFalse(by_line["ok"])
        self.assertEqual(by_line["error_count"], 1)
        self.assertEqual(by_line["warning_count"], 1)
        self.assertTrue(by_line["filtered"])
        self.assertEqual(by_line["total_diagnostics"], 3)
        self.assertEqual([d["message"] for d in by_line["diagnostics"]], ["multiline warn 5-7", "info at line 10"])
        self.assertEqual(len(by_line["results"][0]["diagnostics"]), 2)

        # Severity filter (case-insensitive) combined with line filter.
        by_sev = summarize_check_results([r], start_line=1, end_line=10, severities=["WARNING", "info"])
        self.assertFalse(by_sev["ok"])
        self.assertEqual(by_sev["error_count"], 1)
        self.assertTrue(by_sev["filtered"])
        self.assertEqual(by_sev["total_diagnostics"], 3)
        self.assertEqual([d["severity"] for d in by_sev["diagnostics"]], ["warning", "info"])

        # Validation errors.
        with self.assertRaises(ValidationError):
            summarize_check_results([r], start_line=0)
        with self.assertRaises(ValidationError):
            summarize_check_results([r], start_line=5, end_line=3)
        with self.assertRaises(ValidationError):
            summarize_check_results([r], severities=["bogus"])
        with self.assertRaises(ValidationError):
            summarize_check_results([r], severities="error")  # type: ignore[arg-type]

    def test_goal_for_line_uses_utf16_code_units_for_non_bmp_unicode(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj, argv = self._make_server(root)
            line1 = "theorem f (x : 𝔽) (g : 𝔖) : 𝓖 := by trivial"
            line2 = "theorem h (x : ℝ → 𝔽) : 𝓖 := by trivial"
            utf16_line1 = len(line1.encode("utf-16-le")) // 2
            utf16_line2 = len(line2.encode("utf-16-le")) // 2
            # 𝔽, 𝔖, 𝓖 are non-BMP (2 UTF-16 code units each); ℝ and → are BMP (1 each).
            self.assertEqual(utf16_line1, len(line1) + 3)
            self.assertEqual(utf16_line2, len(line2) + 2)
            (proj / "Unicode.lean").write_text(f"{line1}\n{line2}\n", encoding="utf-8")

            with LeanLspSession(proj, server_argv=argv, init_timeout=10.0) as sess:
                g1 = sess.goal_for_line("Unicode.lean", 1, timeout=10.0)
                self.assertEqual(
                    g1,
                    {
                        "before": ["⊢ ORIG (at 0:0)"],
                        "after": [f"⊢ ORIG (at 0:{utf16_line1})"],
                    },
                )
                g2 = sess.goal_for_line("Unicode.lean", 2, timeout=10.0)
                self.assertEqual(
                    g2,
                    {
                        "before": ["⊢ ORIG (at 1:0)"],
                        "after": [f"⊢ ORIG (at 1:{utf16_line2})"],
                    },
                )

    def test_read_rpcs_share_single_deadline_across_ensure_open_and_request(self) -> None:
        slow_open_hang_rpc_lsp = r"""
import json, sys, time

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
        text = td["text"] if m.endswith("didOpen") else msg["params"]["contentChanges"][0]["text"]
        docs[td["uri"]] = (td["version"], text)
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver, _ = docs[uri]
        time.sleep(0.30)
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": []}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
    elif m in ("textDocument/hover", "$/lean/plainGoal"):
        # Never reply so client must enforce the remaining shared deadline.
        continue
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "proj"
            proj.mkdir()
            (proj / "Slow.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
            srv = root / "slow_lsp.py"
            srv.write_text(slow_open_hang_rpc_lsp, encoding="utf-8")

            # 1. End-to-end timing check: _ensure_open takes 0.30s out of 0.45s total budget,
            # so a hanging hover must time out at ~0.45s (not 0.30s + 0.45s = 0.75s).
            with LeanLspSession(proj, server_argv=[sys.executable, str(srv)], init_timeout=10.0) as sess:
                t0 = time.monotonic()
                with self.assertRaises(TimeoutError):
                    sess.hover("Slow.lean", 1, 1, timeout=0.45)
                elapsed = time.monotonic() - t0
                self.assertGreaterEqual(elapsed, 0.35)
                self.assertLess(elapsed, 0.70, f"timeout doubled instead of sharing deadline: {elapsed:.3f}s")

            # 2. Exact budget propagation check across all 7 read RPCs using a deterministic clock.
            proj2, argv2 = self._make_server(root / "sub" if (root / "sub").mkdir() is None else root / "sub")
            (proj2 / "Main.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
            with LeanLspSession(proj2, server_argv=argv2, init_timeout=10.0) as sess2:
                _, rel, uri = sess2._resolve_file("Main.lean")
                sess2._texts[uri] = "theorem t : True := trivial\n"
                now = [100.0]

                def _fake_monotonic() -> float:
                    return now[0]

                calls: list[tuple[str, float]] = []

                def _fake_ensure_open(file_path, *, content=None, timeout=30.0, cancel_check=None):
                    calls.append(("ensure_open", timeout))
                    now[0] += 18.0
                    return proj2 / "Main.lean", rel, uri

                def _fake_request(method, params, *, timeout, cancel_check=None):
                    calls.append((method, timeout))
                    now[0] += 4.0
                    return None

                read_invocations = [
                    ("$/lean/plainGoal", lambda: sess2.goal("Main.lean", 1, 1, timeout=30.0)),
                    ("$/lean/plainTermGoal", lambda: sess2.term_goal("Main.lean", 1, 1, timeout=30.0)),
                    ("textDocument/hover", lambda: sess2.hover("Main.lean", 1, 1, timeout=30.0)),
                    ("textDocument/documentSymbol", lambda: sess2.document_symbols("Main.lean", timeout=30.0)),
                    ("textDocument/definition", lambda: sess2.definition("Main.lean", 1, 1, timeout=30.0)),
                    ("textDocument/codeAction", lambda: sess2.code_actions("Main.lean", 1, 1, timeout=30.0)),
                ]
                with (
                    mock.patch("lean_klone.lsp.time.monotonic", side_effect=_fake_monotonic),
                    mock.patch.object(sess2, "_ensure_open", side_effect=_fake_ensure_open),
                    mock.patch.object(sess2, "_request", side_effect=_fake_request),
                ):
                    for expected_method, invoke in read_invocations:
                        calls.clear()
                        now[0] = 100.0
                        invoke()
                        self.assertEqual(
                            calls,
                            [("ensure_open", 30.0), (expected_method, 12.0)],
                            f"shared deadline violated for {expected_method}",
                        )

                    # goal_for_line makes two _request calls sharing the same deadline.
                    calls.clear()
                    now[0] = 100.0
                    sess2.goal_for_line("Main.lean", 1, timeout=30.0)
                    self.assertEqual(
                        calls,
                        [
                            ("ensure_open", 30.0),
                            ("$/lean/plainGoal", 12.0),
                            ("$/lean/plainGoal", 8.0),
                        ],
                    )

    def test_definition_normalizes_symlinked_shared_packages_uris(self) -> None:
        shared_def_lsp = r"""
import json, pathlib, sys

shared_file_uri = pathlib.Path(sys.argv[1]).resolve().as_uri()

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
        text = td["text"] if m.endswith("didOpen") else msg["params"]["contentChanges"][0]["text"]
        docs[td["uri"]] = (td["version"], text)
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver, _ = docs[uri]
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": []}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
    elif m == "textDocument/definition":
        pos = msg["params"]["position"]
        if pos["line"] == 0:
            send({
                "jsonrpc": "2.0",
                "id": msg["id"],
                "result": {
                    "uri": shared_file_uri,
                    "range": {"start": {"line": 9, "character": 0}, "end": {"line": 9, "character": 12}},
                },
            })
        elif pos["line"] == 1:
            send({
                "jsonrpc": "2.0",
                "id": msg["id"],
                "result": [
                    {
                        "targetUri": shared_file_uri,
                        "targetRange": {"start": {"line": 2, "character": 0}, "end": {"line": 4, "character": 0}},
                        "targetSelectionRange": {"start": {"line": 2, "character": 4}, "end": {"line": 2, "character": 10}},
                    }
                ],
            })
        else:
            send({
                "jsonrpc": "2.0",
                "id": msg["id"],
                "result": {
                    "uri": "file:///opt/lean/Init/Prelude.lean",
                    "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 5}},
                },
            })
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            shared_pkgs = root / "shared-packages" / "uwc-base-v4.36.0" / "packages"
            pkg_file = shared_pkgs / "mathlib" / "Mathlib" / "Algebra" / "Group.lean"
            pkg_file.parent.mkdir(parents=True)
            pkg_file.write_text("theorem grp : True := trivial\n", encoding="utf-8")

            proj = root / "proj"
            (proj / ".lake").mkdir(parents=True)
            os.symlink(shared_pkgs, proj / ".lake" / "packages")
            (proj / "Main.lean").write_text("import Mathlib\n-- line 2\n-- line 3\n", encoding="utf-8")

            srv = root / "shared_def_lsp.py"
            srv.write_text(shared_def_lsp, encoding="utf-8")

            with LeanLspSession(proj, server_argv=[sys.executable, str(srv), str(pkg_file)], init_timeout=10.0) as sess:
                loc = sess.definition("Main.lean", 1, 1, timeout=10.0)
                self.assertEqual(len(loc), 1)
                self.assertEqual(loc[0]["file"], ".lake/packages/mathlib/Mathlib/Algebra/Group.lean")
                self.assertNotIn("shared-packages", loc[0]["file"])
                self.assertEqual((loc[0]["line"], loc[0]["col"]), (10, 1))

                loc_link = sess.definition("Main.lean", 2, 1, timeout=10.0)
                self.assertEqual(len(loc_link), 1)
                self.assertEqual(loc_link[0]["file"], ".lake/packages/mathlib/Mathlib/Algebra/Group.lean")
                self.assertEqual((loc_link[0]["line"], loc_link[0]["col"]), (3, 5))

                ext = sess.definition("Main.lean", 3, 1, timeout=10.0)
                self.assertEqual(len(ext), 1)
                self.assertEqual(ext[0]["file"], "file:///opt/lean/Init/Prelude.lean")


if __name__ == "__main__":
    unittest.main()
