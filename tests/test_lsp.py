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
    LspProtocolError,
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
            with LeanLspSession(
                proj,
                inbox=fake_inbox,
                isolated=True,
                report_delay_ms=None,
                init_timeout=10.0,
            ):
                pass
            with LeanLspSession(
                proj,
                inbox=fake_inbox,
                isolated=True,
                report_delay_ms=25,
                max_memory_mb=4096,
                max_heartbeats=250000,
                init_timeout=10.0,
            ):
                pass

            lines = argv_log.read_text(encoding="utf-8").splitlines()
            self.assertEqual(len(lines), 4)
            self.assertTrue(lines[0].endswith(" lake --old serve -- -Dweak.server.reportDelayMs=0"), lines[0])
            self.assertTrue(lines[1].endswith(" lake serve -- -Dweak.server.reportDelayMs=0"), lines[1])
            self.assertNotIn("--old", lines[1])
            self.assertTrue(lines[2].endswith(" lake --old serve"), lines[2])
            self.assertTrue(
                lines[3].endswith(
                    " lake --old serve -- -Dweak.server.reportDelayMs=25 -M 4096 -Dweak.maxHeartbeats=250000"
                ),
                lines[3],
            )

            # Validation errors for invalid latency/memory/heartbeat/frame/dependency options.
            for kwargs in (
                {"report_delay_ms": -1},
                {"report_delay_ms": True},
                {"max_memory_mb": 0},
                {"max_memory_mb": False},
                {"max_heartbeats": 0},
                {"max_frame_bytes": 0},
                {"dependency_build_mode": "invalid"},
            ):
                with self.assertRaises(ValidationError, msg=f"expected ValidationError for {kwargs}"):
                    LeanLspSession(proj, server_argv=argv, **kwargs)

    def test_init_options_dependency_build_mode_frame_guard_and_idle_did_close(self) -> None:
        inspect_lsp = r"""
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
        log({"op": "init", "initializationOptions": msg["params"].get("initializationOptions")})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {"capabilities": {}}})
    elif m == "shutdown":
        send({"jsonrpc": "2.0", "id": msg["id"], "result": None})
    elif m == "exit":
        break
    elif m == "textDocument/didOpen":
        td = msg["params"]["textDocument"]
        docs[td["uri"]] = (td["version"], td["text"])
        log({
            "op": "open",
            "uri": td["uri"],
            "has_dep_mode": "dependencyBuildMode" in msg["params"],
            "dependencyBuildMode": msg["params"].get("dependencyBuildMode"),
        })
    elif m == "textDocument/didChange":
        td = msg["params"]["textDocument"]
        docs[td["uri"]] = (td["version"], msg["params"]["contentChanges"][0]["text"])
    elif m == "textDocument/didClose":
        uri = msg["params"]["textDocument"]["uri"]
        docs.pop(uri, None)
        log({"op": "close", "uri": uri})
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver, text = docs[uri]
        if "OVERSIZED_FRAME" in text:
            # Emit a header claiming more bytes than max_frame_bytes without sending huge payload.
            sys.stdout.buffer.write(b"Content-Length: 999999\r\n\r\n")
            sys.stdout.buffer.flush()
            continue
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": []}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
    elif m == "$/lean/plainGoal":
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {"goals": ["⊢ True"]}})
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "proj"
            proj.mkdir()
            (proj / "A.lean").write_text("theorem a : True := trivial\n", encoding="utf-8")
            (proj / "B.lean").write_text("theorem b : True := trivial\n", encoding="utf-8")
            (proj / "Big.lean").write_text("-- OVERSIZED_FRAME\n", encoding="utf-8")
            srv = root / "inspect_lsp.py"
            srv.write_text(inspect_lsp, encoding="utf-8")

            # 1. Verify editDelay=0, hasWidgets=False, explicit dependencyBuildMode, and close_idle_files.
            ev1 = root / "ev1.jsonl"
            with LeanLspSession(
                proj,
                server_argv=[sys.executable, str(srv), str(ev1)],
                dependency_build_mode="never",
            ) as sess:
                self.assertTrue(sess.check("A.lean").ok)
                self.assertTrue(sess.check("B.lean").ok)
                self.assertEqual(sess.open_files, ("A.lean", "B.lean"))

                # Backdate A.lean only; refresh B.lean via goal().
                uri_a = (proj / "A.lean").resolve().as_uri()
                now = time.monotonic()
                sess._uri_last_used[uri_a] = now - 60.0
                self.assertEqual(sess.goal("B.lean", 1, 1), ["⊢ True"])

                self.assertEqual(sess.close_idle_files(0.0, now=now), [])
                closed = sess.close_idle_files(30.0, now=now)
                self.assertEqual(closed, ["A.lean"])
                self.assertEqual(sess.open_files, ("B.lean",))
                self.assertTrue(sess.is_alive())

            events1 = [json.loads(ln) for ln in ev1.read_text(encoding="utf-8").splitlines()]
            init_ev = next(e for e in events1 if e["op"] == "init")
            self.assertEqual(init_ev["initializationOptions"], {"editDelay": 0, "hasWidgets": False})
            open_evs = [e for e in events1 if e["op"] == "open"]
            self.assertTrue(all(e["has_dep_mode"] and e["dependencyBuildMode"] == "never" for e in open_evs))
            close_evs = [e for e in events1 if e["op"] == "close"]
            self.assertEqual(len(close_evs), 1)
            self.assertTrue(close_evs[0]["uri"].endswith("/A.lean"))

            # 2. Default dependencyBuildMode: "never" when isolated and not rw_lake, omitted when rw_lake=True.
            ev2 = root / "ev2.jsonl"
            fake_inbox = root / "fake-inbox"
            fake_inbox.write_text(
                f"#!/usr/bin/env bash\nexec {sys.executable} {srv} {ev2}\n",
                encoding="utf-8",
            )
            fake_inbox.chmod(0o755)
            with LeanLspSession(proj, inbox=fake_inbox, isolated=True, rw_lake=False) as sess_ro:
                self.assertTrue(sess_ro.check("A.lean").ok)
            with LeanLspSession(proj, inbox=fake_inbox, isolated=True, rw_lake=True) as sess_rw:
                self.assertTrue(sess_rw.check("A.lean").ok)
            events2 = [json.loads(ln) for ln in ev2.read_text(encoding="utf-8").splitlines()]
            opens2 = [e for e in events2 if e["op"] == "open"]
            self.assertEqual(len(opens2), 2)
            self.assertEqual(opens2[0]["dependencyBuildMode"], "never")
            self.assertFalse(opens2[1]["has_dep_mode"])

            # 3. Oversized frame rejection raises LspProtocolError (subclass of RuntimeError),
            # kills the corrupted process immediately, and MUST NOT retry against stale buffer bytes
            # even when retry_on_crash=True.
            ev3 = root / "ev3.jsonl"
            with LeanLspSession(
                proj,
                server_argv=[sys.executable, str(srv), str(ev3)],
                max_frame_bytes=1024,
            ) as sess_big:
                with self.assertRaises(LspProtocolError) as ctx:
                    sess_big.check("Big.lean", retry_on_crash=True, timeout=5.0)
                self.assertIn("exceeds limit 1024", str(ctx.exception))
                self.assertIsInstance(ctx.exception, RuntimeError)
                self.assertFalse(sess_big.is_alive())
                self.assertEqual(sess_big._buf, bytearray())
            events3 = [json.loads(ln) for ln in ev3.read_text(encoding="utf-8").splitlines()]
            self.assertEqual(sum(1 for e in events3 if e["op"] == "open"), 1)
            self.assertEqual(sum(1 for e in events3 if e["op"] == "close"), 0)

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
                with self.assertRaises(ValidationError):
                    sess.goal_for_line("Unicode.lean", 0)
                with self.assertRaises(ValidationError):
                    sess.goal_for_line("Unicode.lean", True)  # type: ignore[arg-type]
                with self.assertRaises(ValidationError):
                    sess.goal("Unicode.lean", True, 1)  # type: ignore[arg-type]

    def test_goal_and_goal_for_line_share_single_deadline_across_ensure_open_and_request(self) -> None:
        slow_open_hang_goal_lsp = r"""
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
    elif m == "$/lean/plainGoal":
        # Never reply so client must enforce the remaining shared deadline.
        continue
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "proj"
            proj.mkdir()
            (proj / "Slow.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
            srv = root / "slow_lsp.py"
            srv.write_text(slow_open_hang_goal_lsp, encoding="utf-8")

            # 1. End-to-end timing check: _ensure_open takes 0.30s out of 0.45s total budget,
            # so a hanging plainGoal must time out at ~0.45s (not 0.30s + 0.45s = 0.75s).
            with LeanLspSession(proj, server_argv=[sys.executable, str(srv)], init_timeout=10.0) as sess:
                t0 = time.monotonic()
                with self.assertRaises(TimeoutError):
                    sess.goal("Slow.lean", 1, 1, timeout=0.45)
                elapsed = time.monotonic() - t0
                self.assertGreaterEqual(elapsed, 0.35)
                self.assertLess(elapsed, 0.70, f"timeout doubled instead of sharing deadline: {elapsed:.3f}s")

            # 2. Exact budget propagation check for goal() and goal_for_line() using a deterministic clock.
            sub_root = root / "sub"
            sub_root.mkdir()
            proj2, argv2 = self._make_server(sub_root)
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

                with (
                    mock.patch("lean_klone.lsp.time.monotonic", side_effect=_fake_monotonic),
                    mock.patch.object(sess2, "_ensure_open", side_effect=_fake_ensure_open),
                    mock.patch.object(sess2, "_request", side_effect=_fake_request),
                ):
                    calls.clear()
                    now[0] = 100.0
                    sess2.goal("Main.lean", 1, 1, timeout=30.0)
                    self.assertEqual(calls, [("ensure_open", 30.0), ("$/lean/plainGoal", 12.0)])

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

    def test_ranged_did_change_preserves_unchanged_header_prefix(self) -> None:
        from lean_klone.lsp import _incremental_text_change

        old = "import Mathlib\n\ntheorem t1 : True := trivial\n"
        new = "import Mathlib\n\ntheorem t2 : 1 + 1 = 2 := rfl\n"
        chg = _incremental_text_change(old, new)
        self.assertEqual(
            chg,
            {
                "range": {"start": {"line": 2, "character": 0}, "end": {"line": 3, "character": 0}},
                "text": "theorem t2 : 1 + 1 = 2 := rfl\n",
            },
        )
        # Changing line 0 falls back to full-document replacement.
        self.assertEqual(_incremental_text_change(old, "import Std\n\ntheorem t2 : True := trivial\n"), {"text": "import Std\n\ntheorem t2 : True := trivial\n"})
        # Non-BMP characters without trailing newline compute UTF-16 end character.
        chg_u16 = _incremental_text_change("import Mathlib\n-- 𝔽", "import Mathlib\n-- ok")
        self.assertEqual(chg_u16["range"], {"start": {"line": 1, "character": 0}, "end": {"line": 1, "character": 5}})

        # Wire test: LeanLspSession sends ranged contentChanges when header is unchanged.
        rec_lsp = r"""
import json, sys
log_path = sys.argv[1]
def send(obj):
    body = json.dumps(obj).encode("utf-8")
    sys.stdout.buffer.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
    sys.stdout.buffer.flush()
def read():
    hdr = b""
    while not hdr.endswith(b"\r\n\r\n"):
        b = sys.stdin.buffer.read(1)
        if not b: return None
        hdr += b
    n = next(int(ln.split(":",1)[1].strip()) for ln in hdr.decode("ascii").split("\r\n") if ln.lower().startswith("content-length:"))
    return json.loads(sys.stdin.buffer.read(n).decode("utf-8"))
docs = {}
while True:
    msg = read()
    if msg is None: break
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
    elif m == "textDocument/didChange":
        td = msg["params"]["textDocument"]
        docs[td["uri"]] = td["version"]
        with open(log_path, "a", encoding="utf-8") as f:
            f.write(json.dumps(msg["params"]["contentChanges"]) + "\n")
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": docs[uri], "diagnostics": []}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "proj"
            proj.mkdir()
            log_file = root / "changes.jsonl"
            srv = root / "rec_lsp.py"
            srv.write_text(rec_lsp, encoding="utf-8")
            (proj / "Scratch.lean").write_text(old, encoding="utf-8")
            with LeanLspSession(proj, server_argv=[sys.executable, str(srv), str(log_file)], init_timeout=10.0) as sess:
                self.assertTrue(sess.check("Scratch.lean").ok)
                (proj / "Scratch.lean").write_text(new, encoding="utf-8")
                self.assertTrue(sess.check("Scratch.lean").ok)
            logged = [json.loads(ln) for ln in log_file.read_text(encoding="utf-8").splitlines() if ln.strip()]
            self.assertEqual(len(logged), 1)
            self.assertEqual(logged[0][0]["range"]["start"], {"line": 2, "character": 0})


if __name__ == "__main__":
    unittest.main()
