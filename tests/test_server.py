"""Offline unit & adversarial tests for `lean_klone.server`, `lean_klone.client`, and `compile-server` Slurm jobs."""

from __future__ import annotations

import base64
import contextlib
import importlib.util
import io
import json
import os
from pathlib import Path
import socket
import stat
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
from typing import Any
import unittest
from unittest import mock

from lean_klone.cli import _parse_lazy_layer_binding, build_parser, main as cli_main
from lean_klone.client import (
    ClientApiError,
    CompileServerClient,
    WorkClient,
    derive_workspace_id,
    find_project_root,
    parse_line_col,
    read_toolchain_tag,
    resolve_build_target,
    resolve_connection_args,
    select_base_layer,
)
from lean_klone.config import load_config
from lean_klone.runtime import HostResourceLimits
from lean_klone.custodian import (
    allocate_server_cpu_slices,
    classify_worker_failure,
    extract_lean_imports,
    purge_module_artifacts,
)
from lean_klone.http_api import CompileHttpServer
from lean_klone.server import CompileServerEngine, ServerConfig
from lean_klone.store import (
    BlobStore,
    LazyLayerSpec,
    TrustedBaseLayer,
    find_missing_upstream_imports,
    publish_package_build_artifacts,
    sha256_bytes,
)
from lean_klone.validation import ValidationError
from lean_klone.slurm import render_job_script

FAKE_SERVER_LSP = r"""
import contextlib
import importlib.util
import io
import json, os, pathlib, re, sys, time
from urllib.parse import unquote, urlparse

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
while True:
    msg = read()
    if msg is None:
        break
    m = msg.get("method")
    if m == "initialize":
        log({"op": "init", "lean_num_threads": os.environ.get("LEAN_NUM_THREADS")})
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
        if m == "textDocument/didOpen":
            log({
                "op": "open",
                "uri": uri,
                "has_dep_mode": "dependencyBuildMode" in msg["params"],
                "dependencyBuildMode": msg["params"].get("dependencyBuildMode"),
            })
    elif m == "textDocument/didClose":
        uri = msg["params"]["textDocument"]["uri"]
        docs.pop(uri, None)
        log({"op": "close", "uri": uri})
    elif m == "workspace/didChangeWatchedFiles":
        # Verify write-before-LSP ordering: Created/Changed files must already exist on disk!
        checks = []
        for ch in msg["params"]["changes"]:
            p = pathlib.Path(unquote(urlparse(ch["uri"]).path))
            checks.append({"type": ch["type"], "exists": p.exists(), "name": p.name})
        log({"op": "watched", "checks": checks})
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver, text = docs[uri]
        sleep_match = re.search(r"SLEEP_(\d+)MS", text)
        if sleep_match:
            time.sleep(int(sleep_match.group(1)) / 1000.0)
        diags = []
        if "VERIFY_DISK" in text:
            disk_path = pathlib.Path(unquote(urlparse(uri).path))
            if not disk_path.is_file() or disk_path.read_text(encoding="utf-8") != text:
                diags.append({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}, "severity": 1, "message": "DISK_CLOBBERED"})
        if "BAD_TERM" in text:
            diags.append({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 8}}, "severity": 1, "message": "unknown identifier 'BAD_TERM'"})
        if "WARN_UNUSED" in text:
            diags.append({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 11}}, "severity": 2, "message": "unused variable"})
        if "USE_SORRY" in text:
            diags.append({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 9}}, "severity": 2, "message": "declaration uses 'sorry'"})
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": diags}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
    elif m == "$/lean/plainGoal":
        pos = msg["params"]["position"]
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {"goals": [f"⊢ True @ {pos['line']}:{pos['character']}"]}})
"""


def _make_fake_layer(root: Path, name: str = "uwc-base", toolchain: str = "v4.36.0") -> tuple[Path, Path]:
    tc_dir = root / "toolchains" / toolchain
    (tc_dir / "bin").mkdir(parents=True, exist_ok=True)
    layer_dir = root / "layers" / name
    (layer_dir / ".lake" / "packages" / "dep").mkdir(parents=True, exist_ok=True)
    (layer_dir / ".lake" / "build" / "lib" / "lean" / "UWCommons").mkdir(parents=True, exist_ok=True)
    (layer_dir / ".lake" / "build" / "ir" / "UWCommons").mkdir(parents=True, exist_ok=True)
    (layer_dir / "lean-toolchain").write_text(f"leanprover/lean4:{toolchain}\n", encoding="utf-8")
    (layer_dir / "lakefile.toml").write_text('name = "UWCommons"\ndefaultTargets = ["UWCommons"]\n', encoding="utf-8")
    (layer_dir / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}\n', encoding="utf-8")
    (layer_dir / "UWCommons").mkdir(exist_ok=True)
    (layer_dir / "UWCommons" / "Base.lean").write_text("module\ntheorem base_thm : True := trivial\n", encoding="utf-8")
    (layer_dir / ".lake" / "packages" / "dep" / "Dep.lean").write_text("def d := 1\n", encoding="utf-8")
    return tc_dir, layer_dir


def _make_fake_layer_archive(
    root: Path,
    name: str,
    toolchain: str = "v4.36.0",
    *,
    wrapped: bool = True,
    ext: str = ".tar.gz",
) -> tuple[Path, Path, Path]:
    tc_dir, layer_dir = _make_fake_layer(root, name=name, toolchain=toolchain)
    archives_dir = root / "archives"
    archives_dir.mkdir(parents=True, exist_ok=True)
    archive_path = archives_dir / f"{name}{ext}"
    mode = "w:gz" if ext.endswith(".gz") else "w"
    with tarfile.open(archive_path, mode) as tf:
        if wrapped:
            tf.add(layer_dir, arcname=name)
        else:
            for entry in sorted(layer_dir.iterdir()):
                tf.add(entry, arcname=entry.name)
    return tc_dir, layer_dir, archive_path



def _make_fake_inbox(root: Path) -> Path:
    inbox = root / "fake-inbox"
    inbox.write_text(
        "#!/usr/bin/env bash\n"
        "set -euo pipefail\n"
        "if [[ \"${1:-}\" == \"--isolated\" ]]; then shift; fi\n"
        "dir=\"$1\"; shift\n"
        "cd \"$dir\"\n"
        "echo \"INBOX_THREADS=${LEAN_NUM_THREADS:-UNSET} TZ=${TZ:-UNSET}\"\n"
        "echo \"INBOX_ARGV:$*\"\n"
        "if [[ \"$*\" == *SLEEP_BUILD* ]]; then\n"
        "  (sleep 30 && touch \"$dir/.grandchild-survived\") &\n"
        "  wait\n"
        "fi\n"
        "if [[ \"$*\" == *FAIL_BUILD* ]]; then\n"
        "  echo 'error: build failed' >&2\n"
        "  exit 1\n"
        "fi\n"
        "echo 'Build completed successfully.'\n",
        encoding="utf-8",
    )
    inbox.chmod(inbox.stat().st_mode | stat.S_IXUSR)
    return inbox


class CompileServerTests(unittest.TestCase):
    def test_allocate_server_cpu_slices(self) -> None:
        # Single build slot still gets explicit disjoint CPUs (unlike partition_cpus(1) == []).
        lsp, builds = allocate_server_cpu_slices(list(range(8)), build_slots=1, lsp_cpus=4, build_cpus_per_slot=4)
        self.assertEqual(builds, ((0, 1, 2, 3),))
        self.assertEqual(lsp, (4, 5, 6, 7))
        self.assertTrue(set(lsp).isdisjoint(set(builds[0])))

        # Multi-slot 16-CPU allocation splits cleanly.
        lsp2, builds2 = allocate_server_cpu_slices(list(range(16)), build_slots=2, lsp_cpus=4, build_cpus_per_slot=6)
        self.assertEqual(builds2, ((0, 1, 2, 3, 4, 5), (6, 7, 8, 9, 10, 11)))
        self.assertEqual(lsp2, (12, 13, 14, 15))

        # Tiny 1-core fallback still works cleanly.
        lsp3, builds3 = allocate_server_cpu_slices([0], build_slots=2)
        self.assertEqual(lsp3, (0,))
        self.assertEqual(builds3, ((0,), (0,)))

        # Default (lsp_cpus=None) on >=8 cores balances ~50/50 between LSP and build slots.
        lsp16, builds16 = allocate_server_cpu_slices(list(range(16)), build_slots=2)
        self.assertEqual(len(lsp16), 8)
        self.assertEqual(builds16, ((0, 1, 2, 3), (4, 5, 6, 7)))
        self.assertEqual(lsp16, (8, 9, 10, 11, 12, 13, 14, 15))

        lsp8_1, builds8_1 = allocate_server_cpu_slices(list(range(8)), build_slots=1)
        self.assertEqual(builds8_1, ((0, 1, 2, 3),))
        self.assertEqual(lsp8_1, (4, 5, 6, 7))

        lsp8_2, builds8_2 = allocate_server_cpu_slices(list(range(8)), build_slots=2)
        self.assertEqual(builds8_2, ((0, 1), (2, 3)))
        self.assertEqual(lsp8_2, (4, 5, 6, 7))

        # Small core counts (2 and 4 cores) keep graceful non-empty disjoint slices.
        lsp2c, builds2c = allocate_server_cpu_slices([0, 1], build_slots=1)
        self.assertEqual(builds2c, ((0,),))
        self.assertEqual(lsp2c, (1,))
        lsp4c, builds4c = allocate_server_cpu_slices([0, 1, 2, 3], build_slots=1)
        self.assertEqual(builds4c, ((0, 1, 2),))
        self.assertEqual(lsp4c, (3,))

    def test_purge_module_artifacts_removes_all_module_system_outputs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            lib = ws / ".lake/build/lib/lean/UWCommons/KleeMinty"
            ir = ws / ".lake/build/ir/UWCommons/KleeMinty"
            lib.mkdir(parents=True)
            ir.mkdir(parents=True)
            created = []
            for p in (
                lib / "Old.olean",
                lib / "Old.olean.server",
                lib / "Old.olean.private",
                lib / "Old.ilean",
                lib / "Old.trace",
                ir / "Old.c",
                ir / "Old.ir",
                ir / "Old.o",
                ir / "Old.setup.json",
                ir / "Old.irsetup.json",
            ):
                p.write_bytes(b"x")
                created.append(p)
            keep = lib / "Keep.olean"
            keep.write_bytes(b"keep")

            purged = purge_module_artifacts(ws, "UWCommons/KleeMinty/Old.lean")
            self.assertEqual(len(purged), len(created))
            for p in created:
                self.assertFalse(p.exists())
            self.assertTrue(keep.exists())

    def test_end_to_end_unix_socket_sync_check_goal_build_cancel_and_guards(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            ev_log = root / "lsp_events.jsonl"
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")

            work_root = root / "server_work"
            sock_path = work_root / "api.sock"
            ready_file = root / "runs" / "42.ready.json"

            mem_state = {"bytes": 100 * 1024 * 1024}
            cfg = ServerConfig(
                work_root=work_root,
                socket_path=sock_path,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir, sha256="abc123"),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(ev_log)),
                ready_file=ready_file,
                job_id="42",
                walltime_s=3600,
                cpus=(0, 1, 2, 3),
                mem_gb=1,  # 80% soft limit = ~858 MB
                lsp_cpus=2,
                build_slots=1,
                build_cpus_per_slot=2,
                max_lsp_sessions=1,
                max_open_files=6,
                watchdog_interval_s=60.0,
            )
            srv = CompileHttpServer(cfg, memory_reader=lambda: mem_state["bytes"])
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                # Verify 0700 dir, 0600 socket, and 0600 zero-secret .ready.json.
                self.assertEqual(stat.S_IMODE(work_root.stat().st_mode), 0o700)
                self.assertEqual(stat.S_IMODE(sock_path.stat().st_mode), 0o600)
                self.assertEqual(stat.S_IMODE(ready_file.stat().st_mode), 0o600)
                ready = json.loads(ready_file.read_text(encoding="utf-8"))
                self.assertEqual(ready["job_id"], "42")
                self.assertEqual(ready["socket_path"], str(sock_path))
                self.assertNotIn("token", ready)

                cli = CompileServerClient(socket_path=sock_path)
                h = cli.health()
                self.assertEqual(h["state"], "ready")
                self.assertEqual(h["build_cpu_slices"], [[0, 1]])
                self.assertEqual(h["lsp_cpus"], [2, 3])

                # Local agent checkout matching base layer metadata + one new file + one base file.
                checkout = root / "checkout"
                (checkout / "UWCommons").mkdir(parents=True)
                (checkout / "UWCommons" / "Base.lean").write_text(
                    (layer_dir / "UWCommons" / "Base.lean").read_text(encoding="utf-8"),
                    encoding="utf-8",
                )
                (checkout / "UWCommons" / "Work.lean").write_text("module\ntheorem w : True := trivial\n", encoding="utf-8")
                (checkout / "formalizations").mkdir()
                (checkout / "formalizations" / "work.json").write_text('{"scope":"theorem"}\n', encoding="utf-8")
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (checkout / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")

                # 1. Sync + check + goal.
                sync1 = cli.sync("ws1", checkout, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertTrue(sync1["applied"])
                self.assertIn("UWCommons/Work.lean", sync1["written"])
                self.assertIn("formalizations/work.json", sync1["written"])

                # Second sync with zero edits writes nothing (preserves mtime).
                ws_work_file = work_root / "workspaces" / "ws1" / "UWCommons" / "Work.lean"
                mtime_before = ws_work_file.stat().st_mtime_ns
                sync2 = cli.sync("ws1", checkout, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertEqual(sync2["written"], [])
                self.assertEqual(ws_work_file.stat().st_mtime_ns, mtime_before)

                chk = cli.check("ws1", ["UWCommons/Work.lean"])
                self.assertTrue(chk["ok"])
                gl = cli.goal("ws1", "UWCommons/Work.lean", 2, 10)
                self.assertEqual(gl["goals"], ["⊢ True @ 1:9"])

                # 2. Editing Base.lean in ws1 must NOT mutate base layer (hardlink safety).
                (checkout / "UWCommons" / "Base.lean").write_text("module\ntheorem base_thm : True := BAD_TERM\n", encoding="utf-8")
                cli.sync("ws1", checkout, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertNotIn("BAD_TERM", (layer_dir / "UWCommons" / "Base.lean").read_text(encoding="utf-8"))
                chk_bad = cli.check("ws1", ["UWCommons/Base.lean"])
                self.assertFalse(chk_bad["ok"])

                # 3. Deleting Work.lean purges ALL Lean 4 module-system artifacts while preserving dirs.
                ws_dir = work_root / "workspaces" / "ws1"
                for art in (
                    ws_dir / ".lake/build/lib/lean/UWCommons/Work.olean",
                    ws_dir / ".lake/build/lib/lean/UWCommons/Work.olean.private",
                    ws_dir / ".lake/build/lib/lean/UWCommons/Work.olean.server",
                    ws_dir / ".lake/build/lib/lean/UWCommons/Work.ilean",
                    ws_dir / ".lake/build/ir/UWCommons/Work.irsetup.json",
                ):
                    art.parent.mkdir(parents=True, exist_ok=True)
                    art.write_bytes(b"artifact")
                (checkout / "UWCommons" / "Work.lean").unlink()
                sync_del = cli.sync("ws1", checkout, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertIn("UWCommons/Work.lean", sync_del["deleted"])
                self.assertGreaterEqual(len(sync_del["purged_artifacts"]), 5)
                self.assertFalse((ws_dir / ".lake/build/lib/lean/UWCommons/Work.olean.private").exists())

                # Verify write-before-LSP ordering in LSP event log!
                events = [json.loads(ln) for ln in ev_log.read_text(encoding="utf-8").splitlines()]
                watched = [e for e in events if e["op"] == "watched"]
                self.assertTrue(watched)
                for ev in watched:
                    for item in ev["checks"]:
                        if item["type"] in (1, 2):
                            self.assertTrue(item["exists"], f"file missing on disk during LSP notify: {item}")

                # 4. Adversarial rejections: metadata mutation, path escape, forbidden binary.
                (checkout / "lakefile.toml").write_text('name = "Mutated"\n', encoding="utf-8")
                with self.assertRaises(ClientApiError) as meta_ctx:
                    cli.sync("ws1", checkout, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertEqual(meta_ctx.exception.code, "metadata_change_requires_layer_rebuild")
                self.assertFalse(meta_ctx.exception.retryable)
                (checkout / "lakefile.toml").write_text((layer_dir / "lakefile.toml").read_text(encoding="utf-8"), encoding="utf-8")

                with self.assertRaises(ClientApiError) as path_ctx:
                    cli.check("ws1", ["../escape.lean"])
                self.assertEqual(path_ctx.exception.code, "invalid_path")

                with self.assertRaises(ClientApiError) as bin_ctx:
                    cli.submit_build("ws1", argv=["bash", "-c", "id"])
                self.assertEqual(bin_ctx.exception.code, "invalid_request")

                # 5. Async build: submit (202) -> stream logs -> succeeded, passing LEAN_NUM_THREADS=2 & lake --old build!
                bld = cli.submit_build("ws1", targets=["UWCommons.Base"], old=True)
                self.assertIn(bld["state"], ("queued", "running", "succeeded"))
                logs: list[str] = []
                done = cli.wait_build(bld["build_id"], poll_interval_s=0.05, on_log=logs.append)
                self.assertEqual(done["state"], "succeeded")
                self.assertEqual(done["exit_code"], 0)
                full_log = "".join(logs)
                self.assertIn("INBOX_THREADS=2 TZ=UTC", full_log)
                self.assertIn("lake --old build --no-ansi UWCommons.Base", full_log)

                # 6. Async build cancel kills entire process group (grandchild does not survive).
                slow = cli.submit_build("ws1", argv=["lake", "build", "SLEEP_BUILD"])
                for _ in range(40):
                    st = cli.get_build(slow["build_id"])
                    if st["state"] == "running":
                        break
                    time.sleep(0.05)
                cli.cancel_build(slow["build_id"])
                final_slow = cli.wait_build(slow["build_id"], poll_interval_s=0.05)
                self.assertEqual(final_slow["state"], "cancelled")
                self.assertFalse((ws_dir / ".grandchild-survived").exists())

                # 7. Workspace-level LSP LRU eviction (max_lsp_sessions = 1).
                cli.sync("ws2", checkout, toolchain="v4.36.0", base_layer="uwc-base")
                cli.check("ws2", ["UWCommons/Base.lean"])
                self.assertEqual(cli.health()["warm_lsp_sessions"], 1)

                # 8. Userspace memory soft-cap watchdog evicts LSP and aborts running build!
                slow2 = cli.submit_build("ws2", argv=["lake", "build", "SLEEP_BUILD"])
                for _ in range(40):
                    if cli.get_build(slow2["build_id"])["state"] == "running":
                        break
                    time.sleep(0.05)
                mem_state["bytes"] = 950 * 1024 * 1024  # > 80% of 1 GB
                srv.engine.run_watchdog_tick()
                aborted = cli.wait_build(slow2["build_id"], poll_interval_s=0.05)
                self.assertEqual(aborted["state"], "failed")
                self.assertEqual(aborted["reason"], "memory_limit_exceeded")
                self.assertEqual(cli.health()["warm_lsp_sessions"], 0)
                mem_state["bytes"] = 100 * 1024 * 1024

                # 9. CLI smoke check (`lean-klone work health`) & drain mode (`503 retryable`).
                cli_out = io.StringIO()
                with contextlib.redirect_stdout(cli_out):
                    self.assertEqual(cli_main(["work", "health", "--socket", str(sock_path)]), 0)
                self.assertEqual(json.loads(cli_out.getvalue())["state"], "ready")
                cli.drain()
                self.assertEqual(cli.health()["state"], "draining")
                with self.assertRaises(ClientApiError) as drain_ctx:
                    cli.check("ws2", ["UWCommons/Base.lean"])
                self.assertEqual(drain_ctx.exception.code, "backend_draining")
                self.assertTrue(drain_ctx.exception.retryable)

                # 10. Graceful shutdown cleans up socket and .ready.json.
                cli.shutdown()
                t.join(timeout=5.0)
                self.assertFalse(t.is_alive())
                self.assertFalse(sock_path.exists())
                self.assertFalse(ready_file.exists())
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_compile_server_slurm_template_no_requeue_and_bash_syntax(self) -> None:
        cfg = load_config(Path(__file__).resolve().parents[1] / "examples/uw-commons.toml")
        script = render_job_script(
            "compile-server",
            cfg,
            profile_name="small",
            toolchain="v4.36.0",
            base_layer="uw-commons-v4360",
            use_ckpt=True,  # Even with --ckpt, compile-server MUST NOT emit --requeue!
        )
        self.assertNotIn("#SBATCH --requeue", script)
        self.assertIn('rm -f -- "$READY_FILE"', script)
        self.assertIn("ulimit -s", script)
        self.assertIn("server run", script)
        self.assertIn("--isolated", script)
        self.assertIn("api.sock", script)

        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "compile-server.sh"
            p.write_text(script, encoding="utf-8")
            res = subprocess.run(["bash", "-n", str(p)], capture_output=True, text=True)
            self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("--auto-materialize-imports", script)
        self.assertIn("--trace-jsonl", script)
        self.assertIn('--lake-config-file "$LAKE_CONFIG"', script)
        # uw-commons small profile defaults to 64 GB -> MAX_LSP_SESSIONS defaults to 4.
        self.assertIn('--max-lsp-sessions "${MAX_LSP_SESSIONS:-4}"', script)

        # Verify memory-scaled MAX_LSP_SESSIONS defaults across <48G, 48-95G, and >=96G profiles.
        script_low = render_job_script(
            "compile-server", cfg, profile_name="ci", toolchain="v4.36.0", base_layer="uw-commons-v4360"
        )  # 32 GB -> 2
        self.assertIn('--max-lsp-sessions "${MAX_LSP_SESSIONS:-2}"', script_low)
        cfg_ex = load_config(Path(__file__).resolve().parents[1] / "examples/lean-klone.toml")
        script_mid = render_job_script(
            "compile-server", cfg_ex, profile_name="small", toolchain="v4.36.0", base_layer="uw-commons-v4360"
        )  # 64 GB -> 4
        self.assertIn('--max-lsp-sessions "${MAX_LSP_SESSIONS:-4}"', script_mid)
        script_hi = render_job_script(
            "compile-server", cfg_ex, profile_name="medium", toolchain="v4.36.0", base_layer="uw-commons-v4360"
        )  # 192 GB -> 6
        self.assertIn('--max-lsp-sessions "${MAX_LSP_SESSIONS:-6}"', script_hi)

    def test_extract_lean_imports_module_system_and_comments(self) -> None:
        src = """
/- outer comment
   /- nested comment
      import Fake.Nested
   -/
   import Fake.Outer
-/
-- import Fake.LineComment
module
prelude
public import Mathlib.Topology.Compactness -- trailing comment
meta import Lean
public meta import TauCeti.Optimization.Basic
import all UWCommons.KleeMinty.DeformedCube
private import LeanPool.Helper

/-- docstring mentioning
import Fake.InDocstring
-/
def foo : Nat := 1
"""
        self.assertEqual(
            extract_lean_imports(src),
            [
                "Mathlib.Topology.Compactness",
                "Lean",
                "TauCeti.Optimization.Basic",
                "UWCommons.KleeMinty.DeformedCube",
                "LeanPool.Helper",
            ],
        )

    def test_on_demand_upstream_materialization_trust_boundary_and_shared_cache(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tc_dir, layer_dir = _make_fake_layer(root)
            # Add upstream package sources WITHOUT prebuilt .oleans in the base layer.
            (layer_dir / ".lake/packages/mathlib/Mathlib/Analysis").mkdir(parents=True)
            (layer_dir / ".lake/packages/mathlib/Mathlib/Analysis/Convex.lean").write_text(
                "module\ntheorem convex_thm : True := trivial\n", encoding="utf-8"
            )
            (layer_dir / ".lake/packages/lean-pool/LeanPool").mkdir(parents=True)
            (layer_dir / ".lake/packages/lean-pool/LeanPool/Helper.lean").write_text(
                "module\ntheorem pool_helper : True := trivial\n", encoding="utf-8"
            )

            trusted_calls_log = root / "trusted_calls.log"
            # Fake inbox that differentiates trusted (materialize) vs --isolated (build)
            # and asserts ZERO agent files exist in the trusted upstream staging dir!
            fake_inbox = root / "mat-inbox"
            fake_inbox.write_text(
                f"""#!/usr/bin/env bash
set -euo pipefail
iso=0
if [[ "${{1:-}}" == "--isolated" ]]; then iso=1; shift; fi
dir="$1"; shift
cd "$dir"
if [[ "$iso" == "0" ]]; then
  # Trust boundary assertion: agent-written file MUST NOT exist in trusted staging dir!
  if [[ -e "$dir/UWCommons/AgentCode.lean" ]]; then
    echo "TRUST_BOUNDARY_VIOLATION: agent code present in trusted staging dir!" >&2
    exit 99
  fi
  if [[ "${{LAKE_RESTORE_ARTIFACTS:-}}" != "true" ]]; then
    echo "MISSING_RESTORE_ARTIFACTS" >&2
    exit 98
  fi
  echo "$*" >> "{trusted_calls_log}"
  if [[ "$1 $2 $3" == "lake exe mathlib/cache" ]]; then
    # Simulate Mathlib cache restoring Convex.olean
    mkdir -p "$dir/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis"
    echo "olean" > "$dir/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Convex.olean"
    exit 0
  fi
  # Simulate `lake --old build --no-ansi LeanPool.Helper` compiling LeanPool from source
  for arg in "$@"; do
    if [[ "$arg" == LeanPool.* ]]; then
      rel="${{arg//.//}}.olean"
      mkdir -p "$dir/.lake/packages/lean-pool/.lake/build/lib/lean/$(dirname "$rel")"
      echo "olean" > "$dir/.lake/packages/lean-pool/.lake/build/lib/lean/$rel"
    fi
  done
  exit 0
fi
# Isolated build: verify both upstream .oleans are now present locally!
test -f "$dir/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Convex.olean"
test -f "$dir/.lake/packages/lean-pool/.lake/build/lib/lean/LeanPool/Helper.olean"
echo "ISOLATED_BUILD_OK"
""",
                encoding="utf-8",
            )
            fake_inbox.chmod(fake_inbox.stat().st_mode | stat.S_IXUSR)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")

            sock = root / "srv" / "api.sock"
            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
                build_slots=1,
                max_lsp_sessions=1,
                auto_materialize_imports=True,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                co = root / "checkout"
                (co / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (co / "UWCommons/AgentCode.lean").write_text(
                    "module\n"
                    "public import Mathlib.Analysis.Convex\n"
                    "import LeanPool.Helper\n"
                    "import TotallyFake.TypoModule\n"
                    "theorem my_thm : True := trivial\n",
                    encoding="utf-8",
                )

                # Agent 1 sync triggers automatic upstream materialization!
                res1 = cli.sync("agent1", co, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertTrue(res1["applied"])
                self.assertEqual(sorted(res1["materialized_imports"]), ["LeanPool.Helper", "Mathlib.Analysis.Convex"])
                # Base layer on /scr must remain untouched!
                self.assertFalse((layer_dir / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Convex.olean").exists())

                # Isolated build in agent1 now sees both upstream .oleans offline!
                b1 = cli.submit_build("agent1", targets=["UWCommons.AgentCode"])
                self.assertEqual(cli.wait_build(b1["build_id"], poll_interval_s=0.02)["state"], "succeeded")

                calls_after_a1 = trusted_calls_log.read_text(encoding="utf-8").splitlines()
                self.assertEqual(len(calls_after_a1), 2)  # 1 cache get (Mathlib) + 1 lake build (LeanPool)

                # Agent 2 shares the per-layer shared-packages symlink, so both materialized
                # upstream .oleans are already visible immediately (ZERO extra materialization or trusted calls!).
                res2 = cli.sync("agent2", co, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertEqual(res2["materialized_imports"], [])
                self.assertEqual(len(trusted_calls_log.read_text(encoding="utf-8").splitlines()), 2)
                ws2_pkgs = root / "srv" / "workspaces" / "agent2" / ".lake" / "packages"
                self.assertTrue(ws2_pkgs.is_symlink())
                self.assertTrue((ws2_pkgs / "mathlib/.lake/build/lib/lean/Mathlib/Analysis/Convex.olean").is_file())
                self.assertTrue((ws2_pkgs / "lean-pool/.lake/build/lib/lean/LeanPool/Helper.olean").is_file())
                b2 = cli.submit_build("agent2", targets=["UWCommons.AgentCode"])
                self.assertEqual(cli.wait_build(b2["build_id"], poll_interval_s=0.02)["state"], "succeeded")
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_trace_recording_and_scaled_replay_end_to_end(self) -> None:
        replay_spec = importlib.util.spec_from_file_location(
            "replay_trace", Path(__file__).resolve().parents[1] / "scripts" / "replay_trace.py"
        )
        assert replay_spec is not None and replay_spec.loader is not None
        replay_mod = importlib.util.module_from_spec(replay_spec)
        replay_spec.loader.exec_module(replay_mod)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")

            trace_jsonl = root / "trace" / "requests.jsonl"
            blob_dir = root / "trace" / "blobs"

            # Server 1: record real client traffic.
            sock1 = root / "srv1" / "api.sock"
            cfg1 = ServerConfig(
                work_root=root / "srv1",
                socket_path=sock1,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp1.jsonl")),
                cpus=(0, 1),
                build_slots=1,
                max_lsp_sessions=2,
                trace_jsonl=trace_jsonl,
                trace_blob_dir=blob_dir,
            )
            srv1 = CompileHttpServer(cfg1)
            t1 = threading.Thread(target=srv1.serve_forever, daemon=True)
            t1.start()
            try:
                cli1 = CompileServerClient(socket_path=sock1)
                for ws_name in ("agent-a", "agent-b"):
                    co = root / f"co-{ws_name}"
                    (co / "UWCommons").mkdir(parents=True)
                    for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                        (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                    (co / "UWCommons/Task.lean").write_text(f"module\ntheorem {ws_name.replace('-', '_')} : True := trivial\n", encoding="utf-8")
                    cli1.sync(ws_name, co, toolchain="v4.36.0", base_layer="uwc-base")
                    self.assertTrue(cli1.check(ws_name, ["UWCommons/Task.lean"])["ok"])
                    self.assertTrue(cli1.goal(ws_name, "UWCommons/Task.lean", 2, 10)["ok"])
                    b = cli1.submit_build(ws_name, targets=["UWCommons.Task"])
                    self.assertEqual(cli1.wait_build(b["build_id"], poll_interval_s=0.02)["state"], "succeeded")
            finally:
                srv1.close()
                t1.join(timeout=5.0)

            self.assertTrue(trace_jsonl.is_file())
            rows = [json.loads(ln) for ln in trace_jsonl.read_text(encoding="utf-8").splitlines()]
            self.assertTrue(any(r.get("kind") == "http" and r.get("action") == "sync" for r in rows))
            self.assertTrue(any(r.get("kind") == "build_completed" and r.get("state") == "succeeded" for r in rows))

            # Server 2: replay recorded 2-agent trace scaled 3x -> 6 concurrent agent streams!
            sock2 = root / "srv2" / "api.sock"
            cfg2 = ServerConfig(
                work_root=root / "srv2",
                socket_path=sock2,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp2.jsonl")),
                cpus=(0, 1),
                build_slots=2,
                max_lsp_sessions=2,
            )
            srv2 = CompileHttpServer(cfg2)
            t2 = threading.Thread(target=srv2.serve_forever, daemon=True)
            t2.start()
            try:
                cli2 = CompileServerClient(socket_path=sock2)
                report = replay_mod.replay_trace(cli2, trace_jsonl, blob_dir, speedup=0.0, scale=3, wait_builds=True)
                self.assertTrue(report["ok"], f"replay errors: {report['unexpected_errors']}")
                self.assertEqual(report["streams"], 6)
                self.assertEqual(report["build_states"].get("succeeded"), 6)
            finally:
                srv2.close()
                t2.join(timeout=5.0)

    def test_successful_build_closes_open_lsp_files_and_incremental_sync_scans_only_written(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            lsp_log = root / "lsp.jsonl"
            sock = root / "srv" / "api.sock"
            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(lsp_log)),
                cpus=(0, 1),
                build_slots=1,
                max_lsp_sessions=2,
                auto_materialize_imports=True,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                co = root / "co"
                (co / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (co / "UWCommons/A.lean").write_text("module\ntheorem a : True := trivial\n", encoding="utf-8")
                (co / "UWCommons/B.lean").write_text("module\ntheorem b : True := trivial\n", encoding="utf-8")

                # First sync scans all files and marks scanned_initial_imports=True.
                cli.sync("ws1", co, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertTrue(srv.engine._workspaces["ws1"].scanned_initial_imports)

                # Subsequent no-op sync must not invoke materializer at all.
                called: list[list[str]] = []
                orig_ensure = srv.engine._materializer.ensure_modules
                def _spy(rec, imports, **kwargs):
                    called.append(list(imports))
                    return orig_ensure(rec, imports, **kwargs)
                srv.engine._materializer.ensure_modules = _spy  # type: ignore[method-assign]
                cli.sync("ws1", co, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertEqual(called, [])

                # Check opens A.lean in LSP; successful build must close open docs (didClose)
                # so the next check reopens with fresh .oleans while keeping LSP warm.
                self.assertTrue(cli.check("ws1", ["UWCommons/A.lean"])["ok"])
                b = cli.submit_build("ws1", targets=["UWCommons.A"])
                self.assertEqual(cli.wait_build(b["build_id"], poll_interval_s=0.02)["state"], "succeeded")
                events = [json.loads(ln) for ln in lsp_log.read_text(encoding="utf-8").splitlines()]
                self.assertTrue(any(e.get("op") == "close" and e.get("uri", "").endswith("/A.lean") for e in events))
                self.assertEqual(cli.health()["warm_lsp_sessions"], 1)
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_shared_packages_hardlinks_atomic_add_only_publish_and_safe_delete(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            existing_olean = layer_dir / ".lake/packages/dep/.lake/build/lib/lean/Dep.olean"
            existing_olean.parent.mkdir(parents=True, exist_ok=True)
            existing_olean.write_bytes(b"ORIGINAL_BASE_OLEAN")
            base_dep_ino = (layer_dir / ".lake/packages/dep/Dep.lean").stat().st_ino
            base_olean_ino = existing_olean.stat().st_ino

            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")

            work_root = root / "srv"
            sock = work_root / "api.sock"
            cfg = ServerConfig(
                work_root=work_root,
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
                build_slots=1,
                max_lsp_sessions=2,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                co = root / "co"
                (co / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (co / "UWCommons/A.lean").write_text("module\ntheorem a : True := trivial\n", encoding="utf-8")

                cli.sync("ws1", co, toolchain="v4.36.0", base_layer="uwc-base")
                cli.sync("ws2", co, toolchain="v4.36.0", base_layer="uwc-base")

                shared_pkgs = (work_root / "shared-packages" / "uwc-base-v4.36.0" / "packages").resolve()
                self.assertTrue(shared_pkgs.is_dir())
                ws1_pkgs = work_root / "workspaces" / "ws1" / ".lake" / "packages"
                ws2_pkgs = work_root / "workspaces" / "ws2" / ".lake" / "packages"
                self.assertTrue(ws1_pkgs.is_symlink())
                self.assertTrue(ws2_pkgs.is_symlink())
                self.assertEqual(ws1_pkgs.resolve(), shared_pkgs)
                self.assertEqual(ws2_pkgs.resolve(), shared_pkgs)

                # Hardlinked same-FS packages preserve exact inodes from immutable base layer!
                self.assertEqual((shared_pkgs / "dep/Dep.lean").stat().st_ino, base_dep_ino)
                self.assertEqual((shared_pkgs / "dep/.lake/build/lib/lean/Dep.olean").stat().st_ino, base_olean_ino)

                # Atomic add-only publisher: skips existing hardlinked files (never mutating layer_dir!)
                # while publishing brand new artifacts visible to all workspaces immediately.
                fake_stage = root / "fake-stage"
                stage_lib = fake_stage / ".lake/packages/dep/.lake/build/lib/lean"
                stage_lib.mkdir(parents=True)
                (stage_lib / "Dep.olean").write_bytes(b"SHOULD_NOT_OVERWRITE_BASE")
                (stage_lib / "NewMod.olean").write_bytes(b"BRAND_NEW_OLEAN")

                published = publish_package_build_artifacts(fake_stage, shared_pkgs)
                self.assertEqual(published, 1)
                self.assertEqual(existing_olean.read_bytes(), b"ORIGINAL_BASE_OLEAN")
                self.assertEqual(existing_olean.stat().st_ino, base_olean_ino)
                self.assertEqual((shared_pkgs / "dep/.lake/build/lib/lean/Dep.olean").read_bytes(), b"ORIGINAL_BASE_OLEAN")
                self.assertEqual((ws2_pkgs / "dep/.lake/build/lib/lean/NewMod.olean").read_bytes(), b"BRAND_NEW_OLEAN")
                self.assertFalse((layer_dir / ".lake/packages/dep/.lake/build/lib/lean/NewMod.olean").exists())

                # Deleting ws1 removes only ws1's symlink and MUST leave shared_pkgs & ws2 intact!
                cli.delete_workspace("ws1")
                self.assertFalse((work_root / "workspaces" / "ws1").exists())
                self.assertTrue(shared_pkgs.is_dir())
                self.assertEqual((ws2_pkgs / "dep/.lake/build/lib/lean/NewMod.olean").read_bytes(), b"BRAND_NEW_OLEAN")
                self.assertEqual((ws2_pkgs / "dep/Dep.lean").stat().st_ino, base_dep_ino)
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_work_cli_auto_discovery_auto_sync_and_404_resync(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root, name="uw-commons-v4360", toolchain="v4.36.0")
            _, other_layer = _make_fake_layer(root, name="other-proj-v4360", toolchain="v4.36.0")
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            sock = root / "srv" / "api.sock"
            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(
                    TrustedBaseLayer(name="uw-commons-v4360", toolchain="v4.36.0", path=layer_dir),
                    TrustedBaseLayer(name="other-proj-v4360", toolchain="v4.36.0", path=other_layer),
                ),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
                build_slots=1,
                max_lsp_sessions=2,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                co = root / "uw-commons"
                (co / "UWCommons" / "Sub").mkdir(parents=True)
                (co / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
                (co / "lakefile.toml").write_text((layer_dir / "lakefile.toml").read_text(encoding="utf-8"), encoding="utf-8")
                (co / "lake-manifest.json").write_text((layer_dir / "lake-manifest.json").read_text(encoding="utf-8"), encoding="utf-8")
                (co / "UWCommons/Sub/Demo.lean").write_text("module\ntheorem ok : True := trivial\n", encoding="utf-8")

                # Pure helper checks.
                self.assertEqual(find_project_root(co / "UWCommons" / "Sub"), co.resolve())
                self.assertEqual(read_toolchain_tag(co), "v4.36.0")
                self.assertEqual(resolve_build_target(co, "UWCommons/Sub/Demo.lean"), "UWCommons.Sub.Demo")
                self.assertEqual(resolve_build_target(co, "UWCommons.Sub.Demo"), "UWCommons.Sub.Demo")
                self.assertEqual(parse_line_col("12:4"), (12, 4))
                self.assertEqual(parse_line_col("12", 4), (12, 4))
                self.assertEqual(resolve_connection_args(env={"LEAN_KLONE_SOCKET": str(sock)}), (sock, None))

                cli = CompileServerClient(socket_path=sock)
                # Disambiguates uw-commons-v4360 vs other-proj-v4360 using directory/package name.
                self.assertEqual(select_base_layer(cli, co, "v4.36.0"), "uw-commons-v4360")
                ws_id = derive_workspace_id(co)
                self.assertTrue(ws_id.startswith("UWCommons-"))

                # Run CLI `lean-klone work` commands purely via env LEAN_KLONE_SOCKET + CWD!
                old_cwd = Path.cwd()
                old_sock = os.environ.get("LEAN_KLONE_SOCKET")
                os.environ["LEAN_KLONE_SOCKET"] = str(sock)
                os.chdir(co / "UWCommons")
                try:
                    buf = io.StringIO()
                    with contextlib.redirect_stdout(buf):
                        rc = cli_main(["work", "check", "Sub/Demo.lean"])
                    self.assertEqual(rc, 0)
                    self.assertIn("OK: UWCommons/Sub/Demo.lean", buf.getvalue())

                    # Goal supports LINE:COL and auto-syncs.
                    buf = io.StringIO()
                    with contextlib.redirect_stdout(buf):
                        rc = cli_main(["work", "goal", "Sub/Demo.lean", "2:10"])
                    self.assertEqual(rc, 0)
                    self.assertIn("⊢ True @ 1:9", buf.getvalue())

                    # Build accepts a .lean file path and converts to Lake target.
                    buf, err = io.StringIO(), io.StringIO()
                    with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(err):
                        rc = cli_main(["work", "build", "Sub/Demo.lean"])
                    self.assertEqual(rc, 0)
                    self.assertIn("OK: built UWCommons.Sub.Demo", buf.getvalue())

                    # Diagnostics format as file:line:col: error: ... and exit 1.
                    (co / "UWCommons/Sub/Demo.lean").write_text("module\ntheorem bad : True := BAD_TERM\n", encoding="utf-8")
                    buf = io.StringIO()
                    with contextlib.redirect_stdout(buf):
                        rc = cli_main(["work", "check", "Sub/Demo.lean"])
                    self.assertEqual(rc, 1)
                    self.assertIn("UWCommons/Sub/Demo.lean:1:1: error:", buf.getvalue())

                    # Simulate server restart / TTL eviction: delete workspace remotely,
                    # then WorkClient.check(..., auto_sync=False) transparently re-syncs on 404!
                    cli.delete_workspace(ws_id)
                    (co / "UWCommons/Sub/Demo.lean").write_text("module\ntheorem ok2 : True := trivial\n", encoding="utf-8")
                    wc = WorkClient.discover(cli, project_dir=co)
                    res = wc.check(["UWCommons/Sub/Demo.lean"], auto_sync=False)
                    self.assertTrue(res["ok"])

                    # Status & idempotent clean.
                    buf = io.StringIO()
                    with contextlib.redirect_stdout(buf):
                        rc = cli_main(["work", "status", "--json"])
                    self.assertEqual(rc, 0)
                    st = json.loads(buf.getvalue())
                    self.assertEqual(st["context"]["base_layer"], "uw-commons-v4360")
                    self.assertIsNotNone(st["workspace"])

                    buf = io.StringIO()
                    with contextlib.redirect_stdout(buf):
                        rc = cli_main(["work", "clean"])
                    self.assertEqual(rc, 0)
                    buf = io.StringIO()
                    with contextlib.redirect_stdout(buf):
                        rc = cli_main(["work", "clean"])
                    self.assertEqual(rc, 0)
                    self.assertIn("already absent", buf.getvalue())
                finally:
                    os.chdir(old_cwd)
                    if old_sock is None:
                        os.environ.pop("LEAN_KLONE_SOCKET", None)
                    else:
                        os.environ["LEAN_KLONE_SOCKET"] = old_sock
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_classify_worker_failure_and_moved_srcdir_artifact_purge_and_target(self) -> None:
        self.assertEqual(classify_worker_failure("exit", oom_kill_delta=1), (503, "worker_oom_killed", "cgroup_oom_kill"))
        self.assertEqual(classify_worker_failure("No space left on device"), (507, "scratch_full", "enospc"))
        self.assertEqual(classify_worker_failure("Too many open files"), (503, "fd_limit_exceeded", "emfile"))
        self.assertEqual(classify_worker_failure("mmap failed: Cannot allocate memory"), (503, "vma_or_memory_exhausted", "enomem_or_vma_limit"))
        self.assertEqual(classify_worker_failure("killed", exit_code=137), (502, "worker_crashed", "sigkill"))

        with tempfile.TemporaryDirectory() as td:
            proj = Path(td) / "proj"
            (proj / "src" / "Foo").mkdir(parents=True)
            (proj / "lakefile.toml").write_text(
                'name = "demo"\n[[lean_lib]]\nname = "Foo"\nsrcDir = "src"\n',
                encoding="utf-8",
            )
            (proj / "src" / "Foo" / "Bar.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")
            self.assertEqual(resolve_build_target(proj, "src/Foo/Bar.lean"), "Foo.Bar")

            lib = proj / ".lake" / "build" / "lib" / "lean" / "Foo"
            ir = proj / ".lake" / "build" / "ir" / "Foo"
            lib.mkdir(parents=True)
            ir.mkdir(parents=True)
            for fname in ("Bar.olean", "Bar.olean.server", "Bar.olean.private", "Bar.ilean", "Bar.trace"):
                (lib / fname).write_bytes(b"x")
            (ir / "Bar.c").write_bytes(b"x")
            purged = purge_module_artifacts(proj, "src/Foo/Bar.lean")
            self.assertIn(".lake/build/lib/lean/Foo/Bar.olean", purged)
            self.assertIn(".lake/build/ir/Foo/Bar.c", purged)
            self.assertFalse((lib / "Bar.olean").exists())

    def test_per_session_pss_blast_radius_isolation_oom_attribution_and_scratch_floor(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            sock = root / "srv" / "api.sock"

            pss_by_ws = {"ws-bloated": 20 * 1024**3, "ws-healthy": 2 * 1024**3}
            oom_counter = {"n": 0}

            def _limits() -> HostResourceLimits:
                return HostResourceLimits(
                    vm_max_map_count=65530,
                    cgroup_memory_max_bytes=128 * 1024**3,
                    cgroup_oom_kills=oom_counter["n"],
                    cgroup_pids_current=25,
                    cgroup_pids_max=4096,
                    open_fds=32,
                    fd_soft_limit=65536,
                )

            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
                build_slots=1,
                max_lsp_sessions=4,
                mem_gb=64,
                max_lsp_session_mem_bytes=10 * 1024**3,
                watchdog_interval_s=60.0,
            )
            srv = CompileHttpServer(
                cfg,
                memory_reader=lambda: 22 * 1024**3,  # well below 80% node soft limit (51.2 GiB)
                limits_reader=_limits,
                session_pss_reader=lambda ws_id, _sess: pss_by_ws.get(ws_id, 0),
            )
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                co = root / "co"
                (co / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (co / "UWCommons/A.lean").write_text("module\ntheorem a : True := trivial\n", encoding="utf-8")

                for ws in ("ws-bloated", "ws-healthy"):
                    cli.sync(ws, co, toolchain="v4.36.0", base_layer="uwc-base")
                    self.assertTrue(cli.check(ws, ["UWCommons/A.lean"])["ok"])

                h0 = cli.health()
                self.assertEqual(h0["warm_lsp_sessions"], 2)
                self.assertEqual(h0["host_limits"]["vm_max_map_count"], 65530)

                # Watchdog tick must recycle ONLY ws-bloated (>10 GiB) and keep ws-healthy warm!
                srv.engine.run_watchdog_tick()
                h1 = cli.health()
                self.assertEqual(h1["warm_lsp_sessions"], 1)
                self.assertEqual(h1["lsp_memory_recycles"], 1)
                ws_map = {w["workspace_id"]: w for w in cli.list_workspaces()}
                self.assertFalse(ws_map["ws-bloated"]["lsp_warm"])
                self.assertEqual(ws_map["ws-bloated"]["lsp_memory_recycles"], 1)
                self.assertTrue(ws_map["ws-healthy"]["lsp_warm"])
                self.assertEqual(ws_map["ws-healthy"]["lsp_pss_bytes"], 2 * 1024**3)
                self.assertEqual(ws_map["ws-healthy"]["lsp_memory_recycles"], 0)
            finally:
                srv.close()
                t.join(timeout=5.0)

            # Scratch headroom guard rejects new workspaces with 507 scratch_full.
            sock2 = root / "srv2" / "api.sock"
            cfg2 = ServerConfig(
                work_root=root / "srv2",
                socket_path=sock2,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp2.jsonl")),
                cpus=(0, 1),
                min_scratch_free_bytes=10**18,
            )
            srv2 = CompileHttpServer(cfg2)
            t2 = threading.Thread(target=srv2.serve_forever, daemon=True)
            t2.start()
            try:
                cli2 = CompileServerClient(socket_path=sock2)
                with self.assertRaises(ClientApiError) as ctx:
                    cli2.sync("ws-full", co, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertEqual(ctx.exception.status, 507)
                self.assertEqual(ctx.exception.code, "scratch_full")
                self.assertTrue(ctx.exception.retryable)
            finally:
                srv2.close()
                t2.join(timeout=5.0)

    def test_work_check_and_goal_structured_json_summary(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            sock = root / "srv" / "api.sock"

            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                co = root / "co"
                (co / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")

                # Comment mentioning `sorry` must NOT trigger `has_sorry`.
                (co / "UWCommons/Clean.lean").write_text("-- sorry in comment\ntheorem ok : True := trivial\n", encoding="utf-8")
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = cli_main(["work", "check", "--socket", str(sock), "--project", str(co), "--json", "UWCommons/Clean.lean"])
                self.assertEqual(rc, 0)
                clean = json.loads(buf.getvalue())
                self.assertTrue(clean["ok"])
                self.assertEqual(clean["error_count"], 0)
                self.assertEqual(clean["warning_count"], 0)
                self.assertNotIn("has_sorry", clean)
                self.assertEqual(clean["diagnostics"], [])
                self.assertIsInstance(clean["elapsed_ms"], (int, float))
                self.assertIsInstance(clean["lsp_elapsed_ms"], (int, float))
                self.assertIsInstance(clean["results"][0]["lsp_elapsed_ms"], (int, float))
                self.assertNotIn("elapsed_ms", clean["results"][0])

                # Warnings and errors are counted cleanly without Python sorry classification.
                (co / "UWCommons/Mixed.lean").write_text("USE_SORRY\nWARN_UNUSED\nBAD_TERM\n", encoding="utf-8")
                buf2 = io.StringIO()
                with contextlib.redirect_stdout(buf2):
                    rc2 = cli_main(["work", "check", "--socket", str(sock), "--project", str(co), "--json", "UWCommons/Mixed.lean"])
                self.assertEqual(rc2, 1)
                mixed = json.loads(buf2.getvalue())
                self.assertFalse(mixed["ok"])
                self.assertEqual(mixed["error_count"], 1)
                self.assertEqual(mixed["warning_count"], 2)
                self.assertNotIn("has_sorry", mixed)
                self.assertEqual(len(mixed["diagnostics"]), 3)
                self.assertEqual(mixed["diagnostics"], mixed["results"][0]["diagnostics"])
                self.assertEqual(mixed["results"][0]["error_count"], 1)
                self.assertEqual(mixed["results"][0]["warning_count"], 2)

                # `work goal --json` returns structured file/line/col/goals/goal_count/elapsed_ms.
                buf3 = io.StringIO()
                with contextlib.redirect_stdout(buf3):
                    rc3 = cli_main(["work", "goal", "--socket", str(sock), "--project", str(co), "--json", "UWCommons/Clean.lean", "2:10"])
                self.assertEqual(rc3, 0)
                g = json.loads(buf3.getvalue())
                self.assertTrue(g["ok"])
                self.assertEqual((g["file"], g["line"], g["col"]), ("UWCommons/Clean.lean", 2, 10))
                self.assertEqual(g["goal_count"], 1)
                self.assertIsInstance(g["elapsed_ms"], (int, float))
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_ephemeral_single_file_check_and_goal_against_warm_base_layer(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            sock = root / "srv" / "api.sock"

            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                # 1. Stateless check via CLI `--base-layer ... --stdin --json` (no git repo or sync).
                old_stdin = sys.stdin
                try:
                    sys.stdin = io.StringIO("theorem ok : True := trivial\n")
                    buf = io.StringIO()
                    with contextlib.redirect_stdout(buf):
                        rc = cli_main(["work", "check", "--socket", str(sock), "--base-layer", "uwc-base", "--stdin", "--json"])
                finally:
                    sys.stdin = old_stdin
                self.assertEqual(rc, 0)
                r1 = json.loads(buf.getvalue())
                self.assertTrue(r1["ok"])
                self.assertEqual(r1["base_layer"], "uwc-base")
                self.assertEqual(r1["toolchain"], "v4.36.0")
                self.assertEqual(r1["file"], "Scratch.lean")
                self.assertEqual(r1["error_count"], 0)
                self.assertIsInstance(r1["elapsed_ms"], (int, float))
                self.assertIsInstance(r1["lsp_elapsed_ms"], (int, float))

                # 2. Standalone file path (no enclosing Lean project required) with an error.
                standalone = root / "Solo.lean"
                standalone.write_text("theorem bad : True := BAD_TERM\n", encoding="utf-8")
                buf2 = io.StringIO()
                with contextlib.redirect_stdout(buf2):
                    rc2 = cli_main(["work", "check", "--socket", str(sock), "--base-layer", "uwc-base", "--json", str(standalone)])
                self.assertEqual(rc2, 1)
                r2 = json.loads(buf2.getvalue())
                self.assertFalse(r2["ok"])
                self.assertEqual(r2["file"], "Solo.lean")
                self.assertEqual(r2["error_count"], 1)

                # 3. Stateless goal query via `--base-layer ... --stdin 1:10 --json` reuses the same warm LSP session.
                old_stdin = sys.stdin
                try:
                    sys.stdin = io.StringIO("theorem g : True := by trivial\n")
                    buf3 = io.StringIO()
                    with contextlib.redirect_stdout(buf3):
                        rc3 = cli_main(["work", "goal", "--socket", str(sock), "--base-layer", "uwc-base", "--stdin", "--json", "1:10"])
                finally:
                    sys.stdin = old_stdin
                self.assertEqual(rc3, 0)
                g = json.loads(buf3.getvalue())
                self.assertTrue(g["ok"])
                self.assertEqual((g["line"], g["col"], g["goal_count"]), (1, 10, 1))
                self.assertEqual(cli.health()["warm_lsp_sessions"], 1)

                # 4. Protected metadata files, non-.lean filenames, and unknown layers are rejected cleanly.
                with self.assertRaises(ClientApiError) as ctx:
                    cli.ephemeral_check("uwc-base", "-- hijack", file_name="lakefile.lean")
                self.assertEqual(ctx.exception.status, 400)
                with self.assertRaises(ClientApiError) as ctx2:
                    cli.ephemeral_check("uwc-base", "oops", file_name="notes.txt")
                self.assertEqual(ctx2.exception.status, 400)
                with self.assertRaises(ClientApiError) as ctx3:
                    cli.ephemeral_check("missing-layer", "theorem t : True := trivial\n")
                self.assertEqual(ctx3.exception.status, 404)
                self.assertEqual(ctx3.exception.details.get("available_layers"), ["uwc-base"])

                # 5. Concurrent workers hitting the same base layer + default Scratch.lean fan out
                # across bounded per-layer slots in parallel without clobbering each other's files.
                results_by_idx: dict[int, dict] = {}
                errors_by_idx: dict[int, Exception] = {}

                def _worker(idx: int, src: str) -> None:
                    try:
                        c = CompileServerClient(socket_path=sock)
                        results_by_idx[idx] = c.ephemeral_check("uwc-base", src, file_name="Scratch.lean")
                    except Exception as exc:
                        errors_by_idx[idx] = exc

                # Two simultaneous 250ms checks must run in parallel across 2 warm slots (< 0.48s)
                # and preserve exact per-request on-disk content + diagnostics.
                t0 = time.monotonic()
                w1 = threading.Thread(target=_worker, args=(0, "-- SLEEP_250MS VERIFY_DISK\ntheorem ok0 : True := trivial\n"))
                w2 = threading.Thread(target=_worker, args=(1, "-- SLEEP_250MS VERIFY_DISK\ntheorem bad1 : True := BAD_TERM\n"))
                w1.start()
                w2.start()
                w1.join(timeout=10.0)
                w2.join(timeout=10.0)
                par_elapsed = time.monotonic() - t0
                self.assertEqual(errors_by_idx, {})
                self.assertTrue(results_by_idx[0]["ok"])
                self.assertEqual(results_by_idx[0]["error_count"], 0)
                self.assertFalse(results_by_idx[1]["ok"])
                self.assertEqual(results_by_idx[1]["error_count"], 1)
                self.assertNotIn("DISK_CLOBBERED", json.dumps(results_by_idx))
                self.assertEqual(cli.health()["warm_lsp_sessions"], 2)
                self.assertLess(par_elapsed, 0.48, f"expected parallel execution across 2 slots, took {par_elapsed:.3f}s")

                # Burst of 4 workers over max_lsp_sessions=2 queues cleanly without clobbering.
                results_by_idx.clear()
                burst = [
                    threading.Thread(
                        target=_worker,
                        args=(i, f"-- SLEEP_250MS VERIFY_DISK worker={i}\ntheorem t{i} : True := {'BAD_TERM' if i % 2 else 'trivial'}\n"),
                    )
                    for i in range(4)
                ]
                for th in burst:
                    th.start()
                for th in burst:
                    th.join(timeout=15.0)
                self.assertEqual(errors_by_idx, {})
                self.assertEqual(len(results_by_idx), 4)
                for i in range(4):
                    self.assertEqual(results_by_idx[i]["ok"], i % 2 == 0)
                self.assertNotIn("DISK_CLOBBERED", json.dumps(results_by_idx))
                self.assertLessEqual(cli.health()["warm_lsp_sessions"], 2)
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_lsp_threads_per_session_default_override_validation_and_cli(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")

            # Validation rejects non-positive caps.
            for bad_kwargs in (
                {"lsp_threads_per_session": 0},
                {"lsp_threads_per_session": -2},
                {"max_concurrent_checks": 0},
                {"max_concurrent_checks": -1},
            ):
                with self.assertRaises(ValidationError):
                    ServerConfig(
                        work_root=root / "bad",
                        socket_path=root / "bad" / "api.sock",
                        layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                        toolchains={"v4.36.0": tc_dir},
                        inbox=fake_inbox,
                        lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "bad.jsonl")),
                        **bad_kwargs,
                    )

            # CLI exposes --lsp-threads-per-session and --max-concurrent-checks on `server run`.
            parsed = build_parser().parse_args(
                [
                    "server",
                    "run",
                    "--work-root",
                    str(root / "cli_srv"),
                    "--socket",
                    str(root / "cli_srv" / "api.sock"),
                    "--toolchain",
                    f"v4.36.0={tc_dir}",
                    "--layer",
                    f"uwc-base:v4.36.0={layer_dir}",
                    "--max-lsp-sessions",
                    "6",
                    "--lsp-threads-per-session",
                    "4",
                    "--max-concurrent-checks",
                    "3",
                ]
            )
            self.assertEqual(parsed.lsp_threads_per_session, 4)
            self.assertEqual(parsed.max_concurrent_checks, 3)

            # Pure calculation across large/small slices via patched sched_getaffinity (no subprocess spawn).
            orig_getaffinity = getattr(os, "sched_getaffinity", None)
            try:
                if orig_getaffinity is not None:
                    os.sched_getaffinity = lambda _pid: set(range(32))  # type: ignore[assignment]
                cfg_div = ServerConfig(
                    work_root=root / "srv_div",
                    socket_path=root / "srv_div" / "api.sock",
                    layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                    toolchains={"v4.36.0": tc_dir},
                    inbox=fake_inbox,
                    lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "div.jsonl")),
                    cpus=tuple(range(32)),
                    lsp_cpus=24,
                    build_slots=1,
                    build_cpus_per_slot=8,
                    max_lsp_sessions=6,
                )
                eng_div = CompileServerEngine(cfg_div)
                try:
                    self.assertEqual(len(eng_div.lsp_cpu_slice), 24)
                    self.assertEqual(eng_div.health().lsp_threads_per_session, 4)
                finally:
                    eng_div.shutdown()

                cfg_floor = ServerConfig(
                    work_root=root / "srv_floor",
                    socket_path=root / "srv_floor" / "api.sock",
                    layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                    toolchains={"v4.36.0": tc_dir},
                    inbox=fake_inbox,
                    lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "floor.jsonl")),
                    cpus=(0, 1, 2, 3),
                    lsp_cpus=2,
                    build_slots=1,
                    build_cpus_per_slot=2,
                    max_lsp_sessions=8,
                )
                eng_floor = CompileServerEngine(cfg_floor)
                try:
                    self.assertEqual(eng_floor.health().lsp_threads_per_session, 1)
                finally:
                    eng_floor.shutdown()
            finally:
                if orig_getaffinity is not None:
                    os.sched_getaffinity = orig_getaffinity  # type: ignore[assignment]

            # Live LSP spawn verifies default LEAN_NUM_THREADS and explicit override.
            for label, override in (("default", None), ("override", 3)):
                ev_log = root / f"lsp_{label}.jsonl"
                sock = root / f"srv_{label}" / "api.sock"
                cfg = ServerConfig(
                    work_root=root / f"srv_{label}",
                    socket_path=sock,
                    layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                    toolchains={"v4.36.0": tc_dir},
                    inbox=fake_inbox,
                    isolated=True,
                    lsp_server_argv=(sys.executable, str(fake_lsp), str(ev_log)),
                    max_lsp_sessions=2,
                    lsp_threads_per_session=override,
                )
                srv = CompileHttpServer(cfg)
                t = threading.Thread(target=srv.serve_forever, daemon=True)
                t.start()
                try:
                    cli = CompileServerClient(socket_path=sock)
                    expected = (
                        override
                        if override is not None
                        else max(1, len(srv.engine.lsp_cpu_slice) // cfg.max_lsp_sessions)
                    )
                    self.assertEqual(cli.health()["lsp_threads_per_session"], expected)
                    res = cli.ephemeral_check("uwc-base", "theorem t : True := trivial\n")
                    self.assertTrue(res["ok"])
                    events = [json.loads(ln) for ln in ev_log.read_text(encoding="utf-8").splitlines()]
                    init_evs = [e for e in events if e.get("op") == "init"]
                    self.assertTrue(init_evs)
                    self.assertEqual(init_evs[0]["lean_num_threads"], str(expected))
                finally:
                    srv.close()
                    t.join(timeout=5.0)

    def test_max_concurrent_checks_gate_queue_telemetry_and_timeout_503(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            sock = root / "srv" / "api.sock"

            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
                max_lsp_sessions=2,
                max_concurrent_checks=1,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                co = root / "co"
                (co / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (co / "UWCommons/Slow.lean").write_text("-- SLEEP_450MS\ntheorem s : True := trivial\n", encoding="utf-8")
                (co / "UWCommons/Fast.lean").write_text("theorem f : True := trivial\n", encoding="utf-8")
                cli.sync("ws1", co, toolchain="v4.36.0", base_layer="uwc-base")
                cli.sync("ws2", co, toolchain="v4.36.0", base_layer="uwc-base")
                # Warm both LSP sessions so wait timings reflect check gate rather than process startup.
                self.assertTrue(cli.check("ws1", ["UWCommons/Fast.lean"])["ok"])
                self.assertTrue(cli.check("ws2", ["UWCommons/Fast.lean"])["ok"])

                h_idle = cli.health()
                self.assertEqual(h_idle["in_flight_checks"], 0)
                self.assertEqual(h_idle["queued_checks"], 0)
                self.assertEqual(h_idle["max_concurrent_checks"], 1)

                results: dict[str, dict] = {}
                errors: dict[str, Exception] = {}

                def _run_slow() -> None:
                    try:
                        c = CompileServerClient(socket_path=sock)
                        results["slow"] = c.check("ws1", ["UWCommons/Slow.lean"], timeout_s=10.0)
                    except Exception as exc:
                        errors["slow"] = exc

                def _run_queued() -> None:
                    try:
                        c = CompileServerClient(socket_path=sock)
                        results["queued"] = c.check("ws2", ["UWCommons/Fast.lean"], timeout_s=10.0)
                    except Exception as exc:
                        errors["queued"] = exc

                t_slow = threading.Thread(target=_run_slow)
                t_slow.start()
                # Wait until slow check holds the sole permit.
                for _ in range(100):
                    if cli.health()["in_flight_checks"] == 1:
                        break
                    time.sleep(0.01)
                self.assertEqual(cli.health()["in_flight_checks"], 1)

                # Launch a second check that queues behind the first.
                t_queued = threading.Thread(target=_run_queued)
                t_queued.start()
                observed_queued = False
                for _ in range(100):
                    st = cli._request("GET", "/v1/status")
                    if st["in_flight_checks"] == 1 and st["queued_checks"] >= 1:
                        observed_queued = True
                        break
                    time.sleep(0.01)
                self.assertTrue(observed_queued, "expected /v1/status to show in_flight_checks=1 and queued_checks>=1")

                # Requests with a short wait timeout must fail with retryable 503 server_overloaded
                # across workspace check, workspace goal, ephemeral check, and ephemeral goal.
                with self.assertRaises(ClientApiError) as chk_ov:
                    cli.check("ws2", ["UWCommons/Fast.lean"], timeout_s=0.04)
                self.assertEqual(chk_ov.exception.status, 503)
                self.assertEqual(chk_ov.exception.code, "server_overloaded")
                self.assertTrue(chk_ov.exception.retryable)

                with self.assertRaises(ClientApiError) as goal_ov:
                    cli.goal("ws2", "UWCommons/Fast.lean", 1, 1, timeout_s=0.04)
                self.assertEqual(goal_ov.exception.status, 503)
                self.assertEqual(goal_ov.exception.code, "server_overloaded")
                self.assertTrue(goal_ov.exception.retryable)

                with self.assertRaises(ClientApiError) as eph_chk_ov:
                    cli.ephemeral_check("uwc-base", "theorem e : True := trivial\n", timeout_s=0.04)
                self.assertEqual(eph_chk_ov.exception.status, 503)
                self.assertEqual(eph_chk_ov.exception.code, "server_overloaded")
                self.assertTrue(eph_chk_ov.exception.retryable)

                with self.assertRaises(ClientApiError) as eph_goal_ov:
                    cli.ephemeral_goal("uwc-base", "theorem e : True := trivial\n", 1, 1, timeout_s=0.04)
                self.assertEqual(eph_goal_ov.exception.status, 503)
                self.assertEqual(eph_goal_ov.exception.code, "server_overloaded")
                self.assertTrue(eph_goal_ov.exception.retryable)

                t_slow.join(timeout=10.0)
                t_queued.join(timeout=10.0)
                self.assertEqual(errors, {})
                self.assertTrue(results["slow"]["ok"])
                self.assertTrue(results["queued"]["ok"])

                h_after = cli.health()
                self.assertEqual(h_after["in_flight_checks"], 0)
                self.assertEqual(h_after["queued_checks"], 0)
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_health_and_status_telemetry_and_unknown_layer_available_layers(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc1, z_layer = _make_fake_layer(root, name="zeta-base", toolchain="v4.36.0")
            _, a_layer = _make_fake_layer(root, name="alpha-base", toolchain="v4.36.0")
            tc2, a_layer_tc2 = _make_fake_layer(root, name="alpha-base", toolchain="v4.37.0")
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            sock = root / "srv" / "api.sock"

            fake_mem_bytes = 1234567890  # ~1.150 GiB
            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(
                    TrustedBaseLayer(name="zeta-base", toolchain="v4.36.0", path=z_layer),
                    TrustedBaseLayer(name="alpha-base", toolchain="v4.36.0", path=a_layer),
                    TrustedBaseLayer(name="alpha-base", toolchain="v4.37.0", path=a_layer_tc2),
                ),
                toolchains={"v4.36.0": tc1, "v4.37.0": tc2},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
                max_lsp_sessions=3,
                max_concurrent_checks=2,
                lsp_threads_per_session=2,
            )
            srv = CompileHttpServer(cfg, memory_reader=lambda: fake_mem_bytes)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                health = cli.health()
                status = cli._request("GET", "/v1/status")

                # /v1/status returns the exact same schema & values as /v1/health.
                self.assertEqual(set(status.keys()), set(health.keys()))
                for key in health:
                    if key in ("uptime_s", "walltime_remaining_s", "load_1m", "scratch_free_bytes", "host_limits"):
                        continue
                    self.assertEqual(status[key], health[key], f"mismatch on key {key!r}")

                self.assertEqual(health["mounted_layers"], ["alpha-base", "zeta-base"])
                self.assertEqual(health["in_flight_checks"], 0)
                self.assertEqual(health["queued_checks"], 0)
                self.assertEqual(health["max_concurrent_checks"], 2)
                self.assertEqual(health["lsp_threads_per_session"], 2)
                self.assertEqual(health["pss_gb"], round(fake_mem_bytes / (1024**3), 3))
                if hasattr(os, "getloadavg"):
                    self.assertIsInstance(health["load_1m"], float)
                    self.assertGreaterEqual(health["load_1m"], 0.0)
                else:
                    self.assertIsNone(health["load_1m"])

                # Both sync and ephemeral 404 unknown_layer responses include sorted unique available_layers.
                co = root / "co"
                co.mkdir()
                (co / "A.lean").write_text("theorem a : True := trivial\n", encoding="utf-8")
                with self.assertRaises(ClientApiError) as sync_404:
                    cli.sync("ws-bad", co, toolchain="v4.36.0", base_layer="nonexistent")
                self.assertEqual(sync_404.exception.status, 404)
                self.assertEqual(sync_404.exception.code, "unknown_layer")
                self.assertEqual(sync_404.exception.details.get("available_layers"), ["alpha-base", "zeta-base"])

                with self.assertRaises(ClientApiError) as eph_404:
                    cli.ephemeral_check("nonexistent", "theorem a : True := trivial\n")
                self.assertEqual(eph_404.exception.status, 404)
                self.assertEqual(eph_404.exception.code, "unknown_layer")
                self.assertEqual(eph_404.exception.details.get("available_layers"), ["alpha-base", "zeta-base"])
            finally:
                srv.close()
                t.join(timeout=5.0)


    def test_work_close_cli_and_http_post_alias(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            sock = root / "srv" / "api.sock"

            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                co = root / "co"
                (co / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (co / "UWCommons/A.lean").write_text("module\ntheorem a : True := trivial\n", encoding="utf-8")

                # 1. POST /v1/work/close delegates to engine.delete_workspace identically to DELETE.
                cli.sync("ws-post", co, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertTrue((root / "srv" / "workspaces" / "ws-post").is_dir())

                with self.assertRaises(ClientApiError) as bad_ctx:
                    cli._request("POST", "/v1/work/close", {})
                self.assertEqual(bad_ctx.exception.status, 400)

                res_post = cli._request("POST", "/v1/work/close", {"workspace_id": "ws-post"})
                self.assertEqual(res_post, {"ok": True, "deleted": "ws-post"})
                self.assertFalse((root / "srv" / "workspaces" / "ws-post").exists())

                with self.assertRaises(ClientApiError) as nf_ctx:
                    cli._request("POST", "/v1/work/close", {"workspace_id": "ws-post"})
                self.assertEqual(nf_ctx.exception.status, 404)
                self.assertEqual(nf_ctx.exception.code, "workspace_not_found")

                # 2. `lean-klone work close --project ... --json` closes the project's workspace idempotently.
                wc = WorkClient.discover(cli, project_dir=co)
                wc.sync()
                ws_id = wc.context.workspace_id
                self.assertIn(ws_id, {w["workspace_id"] for w in cli.list_workspaces()})

                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = cli_main(["work", "close", "--socket", str(sock), "--project", str(co), "--json"])
                self.assertEqual(rc, 0)
                closed = json.loads(buf.getvalue())
                self.assertEqual(closed, {"ok": True, "deleted": ws_id})
                self.assertNotIn(ws_id, {w["workspace_id"] for w in cli.list_workspaces()})

                buf2 = io.StringIO()
                with contextlib.redirect_stdout(buf2):
                    rc2 = cli_main(["work", "close", "--socket", str(sock), "--project", str(co), "--json"])
                self.assertEqual(rc2, 0)
                self.assertTrue(json.loads(buf2.getvalue()).get("already_absent"))

                # 3. `lean-klone work close --workspace ...` works without --project, and WorkClient.close() works.
                cli.sync("ws-explicit", co, toolchain="v4.36.0", base_layer="uwc-base")
                buf3 = io.StringIO()
                with contextlib.redirect_stdout(buf3):
                    rc3 = cli_main(["work", "close", "--socket", str(sock), "--workspace", "ws-explicit"])
                self.assertEqual(rc3, 0)
                self.assertIn("ws-explicit", buf3.getvalue())
                self.assertNotIn("ws-explicit", {w["workspace_id"] for w in cli.list_workspaces()})

                wc.sync()
                self.assertEqual(wc.close(), {"ok": True, "deleted": ws_id})
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_lsp_idle_ttl_evicts_idle_sessions_and_preserves_workspace_files(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            sock = root / "srv" / "api.sock"

            # Negative lsp_idle_ttl_s is rejected; CLI parses --lsp-idle-ttl cleanly.
            with self.assertRaises(ValidationError):
                ServerConfig(
                    work_root=root / "bad",
                    socket_path=root / "bad.sock",
                    layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                    toolchains={"v4.36.0": tc_dir},
                    lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                    lsp_idle_ttl_s=-1.0,
                )
            parsed = build_parser().parse_args(
                [
                    "server",
                    "run",
                    "--work-root",
                    str(root / "srv"),
                    "--socket",
                    str(sock),
                    "--toolchain",
                    f"v4.36.0={tc_dir}",
                    "--layer",
                    f"uwc-base:v4.36.0={layer_dir}",
                    "--lsp-idle-ttl",
                    "45.5",
                ]
            )
            self.assertEqual(parsed.lsp_idle_ttl, 45.5)

            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
                max_lsp_sessions=4,
                lsp_idle_ttl_s=0.25,
                workspace_ttl_s=1800.0,
                watchdog_interval_s=60.0,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                co = root / "co"
                (co / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (co / "UWCommons/A.lean").write_text("module\ntheorem a : True := trivial\n", encoding="utf-8")

                cli.sync("ws-idle", co, toolchain="v4.36.0", base_layer="uwc-base")
                cli.sync("ws-fresh", co, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertTrue(cli.check("ws-idle", ["UWCommons/A.lean"])["ok"])
                time.sleep(0.3)
                self.assertTrue(cli.check("ws-fresh", ["UWCommons/A.lean"])["ok"])
                self.assertEqual(cli.health()["warm_lsp_sessions"], 2)

                # Busy sessions (in_use > 0) must never be evicted even past max_idle_s.
                pool = srv.engine._lsp_pool
                with pool._cond:
                    pool._entries["ws-fresh"].in_use = 1
                try:
                    evicted_busy = pool.evict_idle_older_than(0.01, now=time.monotonic() + 100.0)
                    self.assertIn("ws-idle", evicted_busy)
                    self.assertNotIn("ws-fresh", evicted_busy)
                finally:
                    with pool._cond:
                        pool._entries["ws-fresh"].in_use = 0
                self.assertEqual(cli.health()["warm_lsp_sessions"], 1)

                # Re-warm ws-idle, let it go idle past lsp_idle_ttl_s while ws-fresh stays recent,
                # then verify watchdog tick evicts only ws-idle while preserving its files on /scr.
                self.assertTrue(cli.check("ws-idle", ["UWCommons/A.lean"])["ok"])
                time.sleep(0.3)
                self.assertTrue(cli.check("ws-fresh", ["UWCommons/A.lean"])["ok"])
                self.assertEqual(cli.health()["warm_lsp_sessions"], 2)

                srv.engine.run_watchdog_tick()
                h = cli.health()
                self.assertEqual(h["warm_lsp_sessions"], 1)
                self.assertEqual(h["workspaces"], 2)
                self.assertGreaterEqual(h["lsp_evictions"], 1)

                ws_map = {w["workspace_id"]: w for w in cli.list_workspaces()}
                self.assertFalse(ws_map["ws-idle"]["lsp_warm"])
                self.assertTrue(ws_map["ws-fresh"]["lsp_warm"])
                self.assertTrue((root / "srv" / "workspaces" / "ws-idle" / "UWCommons" / "A.lean").is_file())

                # Subsequent check on ws-idle transparently warms a fresh LSP without re-syncing.
                self.assertTrue(cli.check("ws-idle", ["UWCommons/A.lean"])["ok"])
                self.assertEqual(cli.health()["warm_lsp_sessions"], 2)
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_client_disconnect_mid_check_cancels_lsp_without_crashing_warm_session(self) -> None:
        cancel_server_lsp = r"""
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
        if "WAIT_FOR_CANCEL" in text:
            log({"op": "wait_started", "id": msg["id"]})
            continue
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": []}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            ev_log = root / "lsp_cancel.jsonl"
            fake_lsp = root / "cancel_lsp.py"
            fake_lsp.write_text(cancel_server_lsp, encoding="utf-8")
            sock = root / "srv" / "api.sock"

            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(ev_log)),
                cpus=(0, 1),
                max_lsp_sessions=2,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                co = root / "co"
                (co / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (co / "UWCommons/Fast.lean").write_text("module\ntheorem ok : True := trivial\n", encoding="utf-8")
                (co / "UWCommons/Slow.lean").write_text("module\n-- WAIT_FOR_CANCEL\n", encoding="utf-8")

                cli.sync("ws-cancel", co, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertTrue(cli.check("ws-cancel", ["UWCommons/Fast.lean"])["ok"])
                pid_before = srv.engine._lsp_pool._entries["ws-cancel"].session.pid

                # Send a workspace check over a raw Unix socket, then disconnect mid-check.
                body = json.dumps({"files": ["UWCommons/Slow.lean"], "timeout_s": 30.0}).encode("utf-8")
                raw_req = (
                    b"POST /v1/workspaces/ws-cancel/check HTTP/1.1\r\n"
                    b"Host: localhost\r\n"
                    b"Content-Type: application/json\r\n"
                    + f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
                    + body
                )
                raw_sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                raw_sock.connect(str(sock))
                raw_sock.sendall(raw_req)

                # Wait for LSP to start processing Slow.lean, then drop the socket.
                deadline = time.monotonic() + 5.0
                started = False
                while time.monotonic() < deadline:
                    if ev_log.is_file():
                        evs = [json.loads(ln) for ln in ev_log.read_text(encoding="utf-8").splitlines() if ln.strip()]
                        if any(e.get("op") == "wait_started" for e in evs):
                            started = True
                            break
                    time.sleep(0.02)
                self.assertTrue(started, "LSP never received waitForDiagnostics for Slow.lean")

                raw_sock.close()

                # Server should notice disconnect within ~100ms and forward $/cancelRequest.
                deadline = time.monotonic() + 3.0
                cancelled = False
                while time.monotonic() < deadline:
                    evs = [json.loads(ln) for ln in ev_log.read_text(encoding="utf-8").splitlines() if ln.strip()]
                    if any(e.get("op") == "cancel" for e in evs):
                        cancelled = True
                        break
                    time.sleep(0.02)
                self.assertTrue(cancelled, "expected $/cancelRequest after client disconnect")

                # Warm LSP session must remain alive with zero crash increments and serve next check.
                self.assertTrue(cli.check("ws-cancel", ["UWCommons/Fast.lean"])["ok"])
                h = cli.health()
                self.assertEqual(h["lsp_crashes"], 0)
                self.assertEqual(h["warm_lsp_sessions"], 1)
                pid_after = srv.engine._lsp_pool._entries["ws-cancel"].session.pid
                self.assertEqual(pid_after, pid_before)
            finally:
                srv.close()
                t.join(timeout=5.0)


    def test_lazy_layer_cli_and_config_validation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, eager_dir, archive_a = _make_fake_layer_archive(root, "lazy-a")
            missing_archive = root / "does-not-exist.tar"

            # CLI parser accepts --lazy-layer without --layer and optional --max-lazy-layers.
            parser = build_parser()
            args = parser.parse_args(
                [
                    "server",
                    "run",
                    "--work-root",
                    str(root / "srv"),
                    "--socket",
                    str(root / "srv" / "api.sock"),
                    "--toolchain",
                    f"v4.36.0={tc_dir}",
                    "--lazy-layer",
                    f"lazy-a:v4.36.0={archive_a}",
                    "--max-lazy-layers",
                    "2",
                ]
            )
            self.assertEqual(args.layer, [])
            self.assertEqual(args.lazy_layer, [f"lazy-a:v4.36.0={archive_a}"])
            self.assertEqual(args.max_lazy_layers, 2)
            parsed = _parse_lazy_layer_binding(args.lazy_layer[0])
            self.assertEqual(parsed.name, "lazy-a")
            self.assertEqual(parsed.toolchain, "v4.36.0")
            self.assertEqual(parsed.archive_path, archive_a)

            with self.assertRaises(ValidationError):
                _parse_lazy_layer_binding("bad-spec-without-colon-or-eq")
            with self.assertRaises(ValidationError):
                LazyLayerSpec(name="missing", toolchain="v4.36.0", archive_path=missing_archive)

            # ServerConfig rejects empty layers + empty lazy_layers, unregistered toolchain,
            # duplicate eager+lazy, and non-positive max_lazy_layers.
            with self.assertRaises(ValidationError):
                ServerConfig(
                    work_root=root / "w0",
                    socket_path=root / "w0" / "api.sock",
                    toolchains={"v4.36.0": tc_dir},
                    isolated=False,
                )
            with self.assertRaises(ValidationError):
                ServerConfig(
                    work_root=root / "w1",
                    socket_path=root / "w1" / "api.sock",
                    toolchains={"v4.36.0": tc_dir},
                    lazy_layers=(LazyLayerSpec(name="lazy-a", toolchain="v4.37.0", archive_path=archive_a),),
                    isolated=False,
                )
            with self.assertRaises(ValidationError):
                ServerConfig(
                    work_root=root / "w2",
                    socket_path=root / "w2" / "api.sock",
                    layers=(TrustedBaseLayer(name="lazy-a", toolchain="v4.36.0", path=eager_dir),),
                    lazy_layers=(LazyLayerSpec(name="lazy-a", toolchain="v4.36.0", archive_path=archive_a),),
                    toolchains={"v4.36.0": tc_dir},
                    isolated=False,
                )
            with self.assertRaises(ValidationError):
                ServerConfig(
                    work_root=root / "w3",
                    socket_path=root / "w3" / "api.sock",
                    lazy_layers=(LazyLayerSpec(name="lazy-a", toolchain="v4.36.0", archive_path=archive_a),),
                    toolchains={"v4.36.0": tc_dir},
                    max_lazy_layers=0,
                    isolated=False,
                )

    def test_lazy_layer_only_startup_concurrent_unpack_once_and_ephemeral(self) -> None:
        import lean_klone.server as server_mod

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, src_a, archive_a = _make_fake_layer_archive(root, "repo-a", wrapped=True, ext=".tar.gz")
            _, src_b, archive_b = _make_fake_layer_archive(root, "repo-b", wrapped=False, ext=".tar")
            _, eager_dir = _make_fake_layer(root, name="eager-base")
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")

            # 1. Server starting with ONLY lazy layers: zero upfront unpack on startup.
            work_root = root / "srv-lazy-only"
            sock = work_root / "api.sock"
            cfg = ServerConfig(
                work_root=work_root,
                socket_path=sock,
                toolchains={"v4.36.0": tc_dir},
                lazy_layers=(
                    LazyLayerSpec(name="repo-a", toolchain="v4.36.0", archive_path=archive_a),
                    LazyLayerSpec(name="repo-b", toolchain="v4.36.0", archive_path=archive_b),
                ),
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
                max_lsp_sessions=2,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                # Zero directories unpacked on startup.
                self.assertEqual(list((work_root / "lazy-layers").iterdir()), [])
                layers_before = {row["name"]: row for row in cli.layers()}
                self.assertEqual(sorted(layers_before.keys()), ["repo-a", "repo-b"])
                self.assertFalse(layers_before["repo-a"]["mounted"])
                self.assertTrue(layers_before["repo-a"]["lazy"])
                self.assertEqual(layers_before["repo-a"]["archive_path"], str(archive_a))
                self.assertFalse(layers_before["repo-b"]["mounted"])
                self.assertTrue(layers_before["repo-b"]["lazy"])

                # 404 unknown_layer includes lazy layer names in available_layers.
                with self.assertRaises(ClientApiError) as unk_ctx:
                    cli.ephemeral_check("no-such-layer", "theorem t : True := trivial\n")
                self.assertEqual(unk_ctx.exception.status, 404)
                self.assertEqual(unk_ctx.exception.code, "unknown_layer")
                self.assertEqual(unk_ctx.exception.details.get("available_layers"), ["repo-a", "repo-b"])

                # 2. Concurrent callers targeting repo-a serialize on per-layer lock + flock
                # and unpack the archive exactly ONCE (never double-unpacking).
                extract_calls: list[Path] = []
                orig_extract = server_mod.extract_archive_portable

                def _slow_extract(archive_path: Path | str, dest_dir: Path | str, **kwargs: object) -> Path:
                    extract_calls.append(Path(archive_path))
                    time.sleep(0.15)
                    return orig_extract(archive_path, dest_dir, **kwargs)

                co_a = root / "co-a"
                (co_a / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co_a / meta).write_text((src_a / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (co_a / "UWCommons" / "Work.lean").write_text("module\ntheorem ok : True := trivial\n", encoding="utf-8")

                results: dict[int, dict] = {}
                errors: dict[int, Exception] = {}

                def _sync_worker(idx: int) -> None:
                    try:
                        c = CompileServerClient(socket_path=sock)
                        results[idx] = c.sync(f"ws-a-{idx}", co_a, toolchain="v4.36.0", base_layer="repo-a")
                    except Exception as exc:
                        errors[idx] = exc

                with mock.patch.object(server_mod, "extract_archive_portable", side_effect=_slow_extract):
                    threads = [threading.Thread(target=_sync_worker, args=(i,)) for i in range(4)]
                    for th in threads:
                        th.start()
                    for th in threads:
                        th.join(timeout=15.0)

                self.assertEqual(errors, {})
                self.assertEqual(len(results), 4)
                for i in range(4):
                    self.assertTrue(results[i]["applied"])
                self.assertEqual(len(extract_calls), 1, f"expected single unpack, got {len(extract_calls)}")

                unpack_a = work_root / "lazy-layers" / "repo-a-v4_36_0"
                self.assertTrue((unpack_a / ".lk-layer.ok").is_file())
                self.assertTrue((work_root / "lazy-layers" / "repo-a-v4_36_0.lock").is_file())

                layers_mid = {row["name"]: row for row in cli.layers()}
                self.assertTrue(layers_mid["repo-a"]["mounted"])
                self.assertTrue(layers_mid["repo-a"]["lazy"])
                self.assertFalse(layers_mid["repo-b"]["mounted"])

                # 3. Ephemeral check against flat/unwrapped archive repo-b unpacks on demand once.
                with mock.patch.object(server_mod, "extract_archive_portable", side_effect=_slow_extract):
                    eph1 = cli.ephemeral_check("repo-b", "theorem ok : True := trivial\n")
                    eph2 = cli.ephemeral_check("repo-b", "theorem ok2 : True := trivial\n")
                self.assertTrue(eph1["ok"])
                self.assertTrue(eph2["ok"])
                self.assertEqual(len(extract_calls), 2)
                self.assertTrue((work_root / "lazy-layers" / "repo-b-v4_36_0" / ".lk-layer.ok").is_file())
                self.assertTrue({r["name"]: r for r in cli.layers()}["repo-b"]["mounted"])
            finally:
                srv.close()
                t.join(timeout=5.0)

            # 4. Restarting a server pointing at an already-unpacked unpack_dir with .lk-layer.ok
            # reuses it with ZERO unpack work, and mixed eager+lazy listings report flags accurately.
            work_root2 = root / "srv-mixed"
            sock2 = work_root2 / "api.sock"
            pre_unpacked = work_root / "lazy-layers" / "repo-a-v4_36_0"
            cfg2 = ServerConfig(
                work_root=work_root2,
                socket_path=sock2,
                layers=(TrustedBaseLayer(name="eager-base", toolchain="v4.36.0", path=eager_dir),),
                lazy_layers=(
                    LazyLayerSpec(
                        name="repo-a",
                        toolchain="v4.36.0",
                        archive_path=archive_a,
                        unpack_dir=pre_unpacked,
                    ),
                ),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp2.jsonl")),
                cpus=(0, 1),
            )
            srv2 = CompileHttpServer(cfg2)
            t2 = threading.Thread(target=srv2.serve_forever, daemon=True)
            t2.start()
            try:
                cli2 = CompileServerClient(socket_path=sock2)
                inv = {r["name"]: r for r in cli2.layers()}
                self.assertTrue(inv["eager-base"]["mounted"])
                self.assertFalse(inv["eager-base"]["lazy"])
                self.assertFalse(inv["repo-a"]["mounted"])
                self.assertTrue(inv["repo-a"]["lazy"])
                with self.assertRaises(ClientApiError) as unk2:
                    cli2.ephemeral_check("nope", "theorem t : True := trivial\n")
                self.assertEqual(unk2.exception.details.get("available_layers"), ["eager-base", "repo-a"])

                with mock.patch.object(
                    server_mod,
                    "extract_archive_portable",
                    side_effect=AssertionError("sentinel should skip archive extraction"),
                ):
                    res = cli2.ephemeral_check("repo-a", "theorem ok : True := trivial\n")
                self.assertTrue(res["ok"])
                self.assertTrue({r["name"]: r for r in cli2.layers()}["repo-a"]["mounted"])
            finally:
                srv2.close()
                t2.join(timeout=5.0)

    def test_lazy_layer_lru_eviction_respects_active_workspaces_and_scratch_floor(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, src_a, archive_a = _make_fake_layer_archive(root, "repo-a")
            _, src_b, archive_b = _make_fake_layer_archive(root, "repo-b")
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")

            work_root = root / "srv-lru"
            sock = work_root / "api.sock"
            cfg = ServerConfig(
                work_root=work_root,
                socket_path=sock,
                toolchains={"v4.36.0": tc_dir},
                lazy_layers=(
                    LazyLayerSpec(name="repo-a", toolchain="v4.36.0", archive_path=archive_a),
                    LazyLayerSpec(name="repo-b", toolchain="v4.36.0", archive_path=archive_b),
                ),
                max_lazy_layers=1,
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
                max_lsp_sessions=2,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                co_a = root / "co-a"
                (co_a / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co_a / meta).write_text((src_a / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (co_a / "UWCommons" / "A.lean").write_text("module\ntheorem a : True := trivial\n", encoding="utf-8")

                co_b = root / "co-b"
                (co_b / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co_b / meta).write_text((src_b / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (co_b / "UWCommons" / "B.lean").write_text("module\ntheorem b : True := trivial\n", encoding="utf-8")

                unpack_a = work_root / "lazy-layers" / "repo-a-v4_36_0"
                unpack_b = work_root / "lazy-layers" / "repo-b-v4_36_0"

                # 1. Sync ws-a on repo-a -> repo-a is mounted and pinned by ws-a.
                self.assertTrue(cli.sync("ws-a", co_a, toolchain="v4.36.0", base_layer="repo-a")["applied"])
                self.assertTrue(unpack_a.is_dir())
                self.assertTrue({r["name"]: r for r in cli.layers()}["repo-a"]["mounted"])

                # 2. Request repo-b while ws-a is STILL active -> MUST NOT evict pinned repo-a!
                self.assertTrue(cli.sync("ws-b", co_b, toolchain="v4.36.0", base_layer="repo-b")["applied"])
                self.assertTrue(unpack_a.is_dir(), "pinned lazy layer must never be deleted while workspace active")
                self.assertTrue(unpack_b.is_dir())
                inv = {r["name"]: r for r in cli.layers()}
                self.assertTrue(inv["repo-a"]["mounted"])
                self.assertTrue(inv["repo-b"]["mounted"])
                # ws-a continues to work cleanly.
                self.assertTrue(cli.check("ws-a", ["UWCommons/A.lean"])["ok"])

                # 3. Delete ws-a -> repo-a now has 0 active workspaces (and is LRU relative to repo-b),
                # so eviction removes unpack_a and returns repo-a to mounted=False!
                cli.delete_workspace("ws-a")
                self.assertFalse(unpack_a.exists())
                inv2 = {r["name"]: r for r in cli.layers()}
                self.assertFalse(inv2["repo-a"]["mounted"])
                self.assertTrue(inv2["repo-b"]["mounted"])

                # 4. Delete ws-b -> repo-b stays mounted (1 <= max_lazy_layers=1) until repo-a is requested again,
                # at which point repo-a re-unpacks cleanly and evicts unused repo-b!
                cli.delete_workspace("ws-b")
                self.assertTrue(unpack_b.is_dir())
                self.assertTrue({r["name"]: r for r in cli.layers()}["repo-b"]["mounted"])

                self.assertTrue(cli.sync("ws-a2", co_a, toolchain="v4.36.0", base_layer="repo-a")["applied"])
                self.assertTrue(unpack_a.is_dir())
                self.assertFalse(unpack_b.exists(), "unused LRU lazy layer should be evicted on second layer mount")
                inv3 = {r["name"]: r for r in cli.layers()}
                self.assertTrue(inv3["repo-a"]["mounted"])
                self.assertFalse(inv3["repo-b"]["mounted"])
                self.assertTrue(cli.check("ws-a2", ["UWCommons/A.lean"])["ok"])
            finally:
                srv.close()
                t.join(timeout=5.0)

            # 5. Scratch headroom floor rejects lazy layer unpack with 507 scratch_full before unpacking.
            work_root_full = root / "srv-full"
            sock_full = work_root_full / "api.sock"
            cfg_full = ServerConfig(
                work_root=work_root_full,
                socket_path=sock_full,
                toolchains={"v4.36.0": tc_dir},
                lazy_layers=(LazyLayerSpec(name="repo-a", toolchain="v4.36.0", archive_path=archive_a),),
                min_scratch_free_bytes=10**18,
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp-full.jsonl")),
                cpus=(0, 1),
            )
            srv_full = CompileHttpServer(cfg_full)
            t_full = threading.Thread(target=srv_full.serve_forever, daemon=True)
            t_full.start()
            try:
                cli_full = CompileServerClient(socket_path=sock_full)
                with self.assertRaises(ClientApiError) as full_ctx:
                    cli_full.ephemeral_check("repo-a", "theorem ok : True := trivial\n")
                self.assertEqual(full_ctx.exception.status, 507)
                self.assertEqual(full_ctx.exception.code, "scratch_full")
                self.assertFalse((work_root_full / "lazy-layers" / "repo-a-v4_36_0").exists())
            finally:
                srv_full.close()
                t_full.join(timeout=5.0)

    def test_concurrent_check_and_delete_workspace_safe(self) -> None:
        slow_lsp = r"""
import json, pathlib, sys, time

gate = pathlib.Path(sys.argv[1])
started = pathlib.Path(sys.argv[2])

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
        uri = msg["params"]["uri"]
        ver = docs[uri]
        started.write_text("started\n", encoding="utf-8")
        while not gate.exists():
            time.sleep(0.01)
        # Verify workspace directory was NOT deleted out from under the active check.
        ws_ok = pathlib.Path.cwd().is_dir()
        diags = [] if ws_ok else [{
            "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}},
            "severity": 1,
            "message": "workspace directory vanished mid-check",
        }]
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": diags}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            gate = root / "release.gate"
            started = root / "check.started"
            lsp_script = root / "slow_lsp.py"
            lsp_script.write_text(slow_lsp, encoding="utf-8")

            co = root / "co"
            (co / "UWCommons").mkdir(parents=True)
            for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
            (co / "UWCommons" / "Work.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")

            work_root = root / "srv"
            sock = work_root / "api.sock"
            cfg = ServerConfig(
                work_root=work_root,
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(lsp_script), str(gate), str(started)),
                cpus=(0, 1),
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                cli.sync("ws-race", co, toolchain="v4.36.0", base_layer="uwc-base")
                ws_dir = work_root / "workspaces" / "ws-race"
                self.assertTrue(ws_dir.is_dir())

                check_res: list[dict] = []
                check_err: list[Exception] = []
                del_done = threading.Event()
                del_err: list[Exception] = []

                def _run_check() -> None:
                    try:
                        c = CompileServerClient(socket_path=sock)
                        check_res.append(c.check("ws-race", ["UWCommons/Work.lean"], timeout_s=10.0))
                    except Exception as exc:
                        check_err.append(exc)

                def _run_delete() -> None:
                    try:
                        c = CompileServerClient(socket_path=sock)
                        c.delete_workspace("ws-race")
                    except Exception as exc:
                        del_err.append(exc)
                    finally:
                        del_done.set()

                th_check = threading.Thread(target=_run_check)
                th_check.start()
                deadline = time.monotonic() + 5.0
                while not started.exists() and time.monotonic() < deadline:
                    time.sleep(0.01)
                self.assertTrue(started.exists(), "check did not enter LSP")

                th_del = threading.Thread(target=_run_delete)
                th_del.start()
                # Delete must wait on rec.fs_lock while check_files holds it.
                time.sleep(0.15)
                self.assertFalse(del_done.is_set(), "delete_workspace raced past active check_files")
                self.assertTrue(ws_dir.is_dir(), "workspace directory deleted during active check_files")

                gate.write_text("go\n", encoding="utf-8")
                th_check.join(timeout=5.0)
                th_del.join(timeout=5.0)

                self.assertEqual(check_err, [])
                self.assertEqual(del_err, [])
                self.assertTrue(check_res and check_res[0]["ok"])
                self.assertFalse(ws_dir.exists())
            finally:
                gate.write_text("go\n", encoding="utf-8")
                srv.close()
                t.join(timeout=5.0)

    def test_health_and_layers_stay_responsive_during_slow_workspace_creation(self) -> None:
        import lean_klone.workspace_sync as ws_sync_mod

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")

            co = root / "co"
            (co / "UWCommons").mkdir(parents=True)
            for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
            (co / "UWCommons" / "Work.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")

            work_root = root / "srv"
            sock = work_root / "api.sock"
            cfg = ServerConfig(
                work_root=work_root,
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()

            orig_compose = ws_sync_mod.compose_layered_workspace
            compose_started = threading.Event()
            compose_release = threading.Event()
            compose_calls: list[Path] = []

            def _slow_compose(base_dir: Path, project_dir: Path, destination: Path, **kwargs: object) -> object:
                compose_calls.append(Path(destination))
                compose_started.set()
                compose_release.wait(timeout=5.0)
                return orig_compose(base_dir, project_dir, destination, **kwargs)

            try:
                results: dict[int, dict] = {}
                errors: dict[int, Exception] = {}

                def _sync_worker(idx: int) -> None:
                    try:
                        c = CompileServerClient(socket_path=sock)
                        results[idx] = c.sync("ws-slow", co, toolchain="v4.36.0", base_layer="uwc-base")
                    except Exception as exc:
                        errors[idx] = exc

                with mock.patch.object(ws_sync_mod, "compose_layered_workspace", side_effect=_slow_compose):
                    t1 = threading.Thread(target=_sync_worker, args=(1,))
                    t2 = threading.Thread(target=_sync_worker, args=(2,))
                    t1.start()
                    self.assertTrue(compose_started.wait(timeout=5.0))
                    t2.start()

                    # Health, layers, and watchdog ticks must stay responsive while compose runs.
                    cli = CompileServerClient(socket_path=sock)
                    t0 = time.monotonic()
                    h = cli.health()
                    lyrs = cli.layers()
                    srv.engine.run_watchdog_tick()
                    elapsed = time.monotonic() - t0
                    self.assertEqual(h["state"], "ready")
                    self.assertEqual(len(lyrs), 1)
                    self.assertLess(elapsed, 0.5, f"/v1/health froze during workspace creation ({elapsed:.2f}s)")

                    # Deleting a workspace currently being created returns retryable 409 workspace_busy.
                    with self.assertRaises(ClientApiError) as del_ctx:
                        cli.delete_workspace("ws-slow")
                    self.assertEqual(del_ctx.exception.status, 409)
                    self.assertEqual(del_ctx.exception.code, "workspace_busy")

                    compose_release.set()
                    t1.join(timeout=10.0)
                    t2.join(timeout=10.0)

                self.assertEqual(errors, {})
                self.assertTrue(results[1]["applied"])
                self.assertTrue(results[2]["applied"])
                self.assertEqual(len(compose_calls), 1, "concurrent creators should deduplicate compose")
            finally:
                compose_release.set()
                srv.close()
                t.join(timeout=5.0)

    def test_critical_ram_watchdog_force_evicts_highest_pss_busy_lsp(self) -> None:
        hang_lsp = r"""
import json, pathlib, sys

started = pathlib.Path(sys.argv[1])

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
        ver, text = docs[uri]
        if "HANG_OOM" in text:
            started.write_text("busy\n", encoding="utf-8")
            continue
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": []}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            started_big = root / "big.started"
            lsp_script = root / "hang_lsp.py"
            lsp_script.write_text(hang_lsp, encoding="utf-8")

            co = root / "co"
            (co / "UWCommons").mkdir(parents=True)
            for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
            (co / "UWCommons" / "Fast.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")
            (co / "UWCommons" / "Hang.lean").write_text("-- HANG_OOM\n", encoding="utf-8")

            mem_state = {"bytes": 100 * 1024 * 1024}
            pss_by_ws = {"ws-big": 300 * 1024 * 1024, "ws-small": 50 * 1024 * 1024}

            work_root = root / "srv"
            sock = work_root / "api.sock"
            cfg = ServerConfig(
                work_root=work_root,
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(lsp_script), str(started_big)),
                cpus=(0, 1),
                mem_gb=1,
                memory_soft_limit_pct=80,
                max_lsp_session_mem_pct=99,
                max_lsp_sessions=2,
                watchdog_interval_s=60.0,
            )
            srv = CompileHttpServer(
                cfg,
                memory_reader=lambda: mem_state["bytes"],
                session_pss_reader=lambda ws_id, _sess: pss_by_ws.get(ws_id, 0),
            )
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                cli.sync("ws-big", co, toolchain="v4.36.0", base_layer="uwc-base")
                cli.sync("ws-small", co, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertTrue(cli.check("ws-small", ["UWCommons/Fast.lean"])["ok"])

                check_exc: list[Exception] = []

                def _busy_check() -> None:
                    try:
                        c = CompileServerClient(socket_path=sock)
                        c.check("ws-big", ["UWCommons/Hang.lean"], timeout_s=30.0)
                    except Exception as exc:
                        check_exc.append(exc)

                th = threading.Thread(target=_busy_check)
                th.start()
                deadline = time.monotonic() + 5.0
                while not started_big.exists() and time.monotonic() < deadline:
                    time.sleep(0.01)
                self.assertTrue(started_big.exists())

                # Push memory past critical ceiling (>= 0.88 GiB): idle ws-small is evicted first,
                # and memory stays critical so busy ws-big MUST be force-evicted and killed!
                mem_state["bytes"] = int(0.90 * (1024**3))
                srv.engine.run_watchdog_tick()

                th.join(timeout=5.0)
                self.assertFalse(th.is_alive(), "busy runaway LSP should have been killed promptly")
                self.assertEqual(len(check_exc), 1)
                self.assertIsInstance(check_exc[0], ClientApiError)
                self.assertTrue(check_exc[0].retryable)
                h = cli.health()
                self.assertEqual(h["warm_lsp_sessions"], 0)
                self.assertGreaterEqual(h["lsp_memory_recycles"], 1)
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_build_thread_cap_and_log_truncation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            inbox = root / "fake-inbox"
            inbox.write_text(
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "if [[ \"${1:-}\" == \"--isolated\" ]]; then shift; fi\n"
                "dir=\"$1\"; shift\n"
                "cd \"$dir\"\n"
                "echo \"INBOX_THREADS=${LEAN_NUM_THREADS:-UNSET}\"\n"
                "echo \"INBOX_ARGV:$*\"\n"
                "if [[ \"$*\" == *VERBOSE_LOG* ]]; then\n"
                "  python3 -c 'import sys; sys.stdout.write(\"A\" * 16384 + \"\\n\")'\n"
                "fi\n"
                "echo 'Build completed successfully.'\n",
                encoding="utf-8",
            )
            inbox.chmod(inbox.stat().st_mode | stat.S_IXUSR)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")

            co = root / "co"
            (co / "UWCommons").mkdir(parents=True)
            for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
            (co / "UWCommons" / "Base.lean").write_text("theorem b : True := trivial\n", encoding="utf-8")

            work_root = root / "srv"
            sock = work_root / "api.sock"
            # Mock sched_getaffinity so 6 logical CPUs are allowed regardless of container core count.
            with mock.patch("os.sched_getaffinity", return_value=set(range(6)), create=True):
                cfg = ServerConfig(
                    work_root=work_root,
                    socket_path=sock,
                    layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                    toolchains={"v4.36.0": tc_dir},
                    inbox=inbox,
                    isolated=True,
                    lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                    cpus=(0, 1, 2, 3, 4, 5),
                    lsp_cpus=2,
                    build_slots=1,
                    build_cpus_per_slot=4,
                )
                srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                cli.sync("ws-bld", co, toolchain="v4.36.0", base_layer="uwc-base")

                # 1. Default lake build on 4-CPU slice caps LEAN_NUM_THREADS=2 and never injects unsupported `-j`.
                b1 = cli.submit_build("ws-bld", targets=["UWCommons.Base"])
                logs1: list[str] = []
                done1 = cli.wait_build(b1["build_id"], poll_interval_s=0.02, on_log=logs1.append)
                self.assertEqual(done1["state"], "succeeded")
                text1 = "".join(logs1)
                self.assertIn("INBOX_THREADS=2", text1)
                self.assertIn("INBOX_ARGV:lake --old build --no-ansi UWCommons.Base", text1)
                self.assertNotIn(" -j ", text1)

                # 2. Build log cap truncates verbose output cleanly without failing the build.
                srv.engine._max_build_log_bytes = 2048
                b2 = cli.submit_build("ws-bld", argv=["lake", "build", "VERBOSE_LOG"])
                done2 = cli.wait_build(b2["build_id"], poll_interval_s=0.02)
                self.assertEqual(done2["state"], "succeeded")
                log_file = work_root / "builds" / f"{b2['build_id']}.log"
                log_bytes = log_file.read_bytes()
                self.assertIn(b"[lean-klone: build log truncated at 2048 bytes]", log_bytes)
                self.assertLess(len(log_bytes), 2500)
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_sigterm_shuts_down_http_server_outside_signal_frame(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            work_root = root / "srv"
            sock = work_root / "api.sock"
            ptr = root / "ptr" / "active-server.json"
            result_file = root / "sigterm-result.json"

            driver = root / "run_sigterm.py"
            driver.write_text(
                "import json, os, signal, sys, threading, time\n"
                "from pathlib import Path\n"
                "from lean_klone.http_api import CompileHttpServer\n"
                "from lean_klone.server import ServerConfig\n"
                "from lean_klone.store import TrustedBaseLayer\n"
                "cfg = ServerConfig(\n"
                f"    work_root=Path({str(work_root)!r}),\n"
                f"    socket_path=Path({str(sock)!r}),\n"
                f"    layers=(TrustedBaseLayer(name='uwc-base', toolchain='v4.36.0', path=Path({str(layer_dir)!r})),),\n"
                f"    toolchains={{'v4.36.0': Path({str(tc_dir)!r})}},\n"
                "    isolated=False,\n"
                f"    lsp_server_argv=(sys.executable, {str(fake_lsp)!r}, {str(root / 'lsp.jsonl')!r}),\n"
                f"    pointer_file=Path({str(ptr)!r}),\n"
                "    job_id='sig-job',\n"
                "    host='127.0.0.1',\n"
                ")\n"
                "srv = CompileHttpServer(cfg)\n"
                "orig_shutdown = srv.engine.shutdown\n"
                "shutdown_in_signal_frame = []\n"
                "def _checked_shutdown():\n"
                "    import traceback\n"
                "    frames = [f.name for f in traceback.extract_stack()]\n"
                "    shutdown_in_signal_frame.append('_on_signal' in frames)\n"
                "    return orig_shutdown()\n"
                "srv.engine.shutdown = _checked_shutdown\n"
                "def _send_sigterm():\n"
                "    time.sleep(0.15)\n"
                "    os.kill(os.getpid(), signal.SIGTERM)\n"
                "threading.Thread(target=_send_sigterm, daemon=True).start()\n"
                "srv.serve_forever()\n"
                f"Path({str(result_file)!r}).write_text(json.dumps({{'in_signal': shutdown_in_signal_frame}}))\n",
                encoding="utf-8",
            )
            env = {**os.environ, "PYTHONPATH": str(Path(__file__).resolve().parents[1] / "src")}
            proc = subprocess.run([sys.executable, str(driver)], env=env, capture_output=True, text=True, timeout=15)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            res = json.loads(result_file.read_text(encoding="utf-8"))
            self.assertTrue(res["in_signal"], "expected engine.shutdown() to be called")
            self.assertFalse(any(res["in_signal"]), f"engine.shutdown() ran inside signal handler: {res}")
            self.assertFalse(sock.exists())
            ptr_data = json.loads(ptr.read_text(encoding="utf-8"))
            self.assertEqual(ptr_data["state"], "stopped")

    def test_blob_store_prune_by_age_and_max_bytes_and_watchdog(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            store = BlobStore(root / "blobs")
            b1 = b"a" * 100
            b2 = b"b" * 200
            b3 = b"c" * 300
            h1, h2, h3 = sha256_bytes(b1), sha256_bytes(b2), sha256_bytes(b3)
            store.store_base64_blobs(
                {
                    h1: base64.b64encode(b1).decode("ascii"),
                    h2: base64.b64encode(b2).decode("ascii"),
                    h3: base64.b64encode(b3).decode("ascii"),
                }
            )
            # In-flight temp file must never be pruned.
            inflight = store.path_for(h1).parent / ".tmp-inflight"
            inflight.write_bytes(b"x" * 50)

            now = time.time()
            os.utime(store.path_for(h1), (now - 500, now - 500))
            os.utime(store.path_for(h2), (now - 100, now - 100))
            os.utime(store.path_for(h3), (now - 10, now - 10))
            os.utime(inflight, (now - 9999, now - 9999))

            # Reading b1 updates its mtime so it stays hot.
            self.assertEqual(store.read_blob(h1), b1)
            self.assertGreater(store.path_for(h1).stat().st_mtime, now - 50)

            # Re-uploading an existing blob also refreshes its mtime.
            os.utime(store.path_for(h1), (now - 500, now - 500))
            store.store_base64_blobs({h1: base64.b64encode(b1).decode("ascii")})
            self.assertGreater(store.path_for(h1).stat().st_mtime, now - 50)

            # Age-based pruning removes only blobs >= max_age_s old.
            os.utime(store.path_for(h1), (now - 500, now - 500))
            removed_age, freed_age = store.prune(max_age_s=200.0, now=now)
            self.assertEqual((removed_age, freed_age), (1, 100))
            self.assertFalse(store.has_blob(h1))
            self.assertTrue(store.has_blob(h2))
            self.assertTrue(store.has_blob(h3))
            self.assertTrue(inflight.is_file())

            # Byte-cap pruning removes oldest remaining blob (h2) first until <= max_bytes.
            removed_sz, freed_sz = store.prune(max_bytes=350, now=now)
            self.assertEqual((removed_sz, freed_sz), (1, 200))
            self.assertFalse(store.has_blob(h2))
            self.assertTrue(store.has_blob(h3))

            # Watchdog integration: server prunes blobs via blob_ttl_s and max_blob_store_bytes.
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            work_root = root / "srv-blob"
            sock = work_root / "api.sock"
            cfg = ServerConfig(
                work_root=work_root,
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp-blob.jsonl")),
                cpus=(0, 1),
                blob_ttl_s=60.0,
                max_blob_store_bytes=350,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                cli.upload_blobs(
                    {
                        h1: base64.b64encode(b1).decode("ascii"),
                        h2: base64.b64encode(b2).decode("ascii"),
                        h3: base64.b64encode(b3).decode("ascii"),
                    }
                )
                bs = srv.engine._blob_store
                now2 = time.time()
                os.utime(bs.path_for(h1), (now2 - 120, now2 - 120))  # expired by TTL
                os.utime(bs.path_for(h2), (now2 - 20, now2 - 20))    # exceeds max_blob_store_bytes
                os.utime(bs.path_for(h3), (now2 - 2, now2 - 2))      # newest survivor (300B <= 350B)

                srv.engine.run_watchdog_tick()
                self.assertFalse(bs.has_blob(h1))
                self.assertFalse(bs.has_blob(h2))
                self.assertTrue(bs.has_blob(h3))
            finally:
                srv.close()
                t.join(timeout=5.0)

            # CLI parser flags for server run.
            parser = build_parser()
            ns = parser.parse_args(
                [
                    "server",
                    "run",
                    "--work-root",
                    str(root / "w"),
                    "--socket",
                    str(root / "s.sock"),
                    "--toolchain",
                    f"v4.36.0={tc_dir}",
                    "--layer",
                    f"uwc-base:v4.36.0={layer_dir}",
                    "--blob-ttl",
                    "3600",
                    "--max-blob-store-gb",
                    "2.5",
                ]
            )
            self.assertEqual(ns.blob_ttl, 3600.0)
            self.assertEqual(ns.max_blob_store_gb, 2.5)

            # ServerConfig rejects invalid blob GC bounds.
            for bad_kwargs in (
                {"blob_ttl_s": -1.0},
                {"max_blob_store_bytes": -10},
            ):
                with self.assertRaises(ValidationError):
                    ServerConfig(
                        work_root=root / "bad-cfg",
                        socket_path=root / "bad.sock",
                        layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                        toolchains={"v4.36.0": tc_dir},
                        isolated=False,
                        **bad_kwargs,
                    )

    def test_blob_store_pin_prevents_prune_toctou_race_and_watchdog_throttling(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            store = BlobStore(root / "blobs")
            raw_a = b"pinned-blob-payload" * 20
            raw_b = b"unpinned-blob-payload" * 20
            sha_a, sha_b = sha256_bytes(raw_a), sha256_bytes(raw_b)
            store.store_base64_blobs(
                {
                    sha_a: base64.b64encode(raw_a).decode("ascii"),
                    sha_b: base64.b64encode(raw_b).decode("ascii"),
                }
            )
            now = time.time()
            os.utime(store.path_for(sha_a), (now - 1000, now - 1000))
            os.utime(store.path_for(sha_b), (now - 1000, now - 1000))

            # Nested reference-counted pins protect sha_a from both age and byte-cap pruning.
            with store.pin_blobs([sha_a]):
                with store.pin_blobs([sha_a]):
                    removed, _ = store.prune(max_age_s=10.0, max_bytes=0, now=now)
                    self.assertEqual(removed, 1)
                    self.assertTrue(store.has_blob(sha_a))
                    self.assertFalse(store.has_blob(sha_b))
                # Inner pin exited, outer pin still active.
                removed2, _ = store.prune(max_age_s=0.0, max_bytes=0, now=now)
                self.assertEqual(removed2, 0)
                self.assertTrue(store.has_blob(sha_a))

            # Once all pins release, prune removes sha_a cleanly.
            removed3, _ = store.prune(max_age_s=0.0, max_bytes=0, now=now)
            self.assertEqual(removed3, 1)
            self.assertFalse(store.has_blob(sha_a))

            # Concurrent/interleaved sync_workspace vs BlobStore.prune() TOCTOU race test.
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            work_root = root / "srv-race"
            sock = work_root / "api.sock"
            cfg = ServerConfig(
                work_root=work_root,
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp-race.jsonl")),
                cpus=(0, 1),
                blob_ttl_s=1.0,
                max_blob_store_bytes=1,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                lean_bytes = b"module\ntheorem race_ok : True := trivial\n"
                lean_sha = sha256_bytes(lean_bytes)
                cli.upload_blobs({lean_sha: base64.b64encode(lean_bytes).decode("ascii")})
                bs = srv.engine._blob_store
                old_ts = time.time() - 9999.0
                os.utime(bs.path_for(lean_sha), (old_ts, old_ts))

                # Pause sync right after has_blob() passed and before _apply_workspace_mutations copies it,
                # then hammer BlobStore.prune(max_age_s=0.0, max_bytes=0) from another thread!
                entered_apply = threading.Event()
                allow_apply = threading.Event()
                orig_apply = srv.engine._workspace_sync._apply_workspace_mutations

                def _interleaved_apply(*args: Any, **kwargs: Any) -> Any:
                    entered_apply.set()
                    self.assertTrue(allow_apply.wait(timeout=5.0))
                    return orig_apply(*args, **kwargs)

                sync_result: dict[str, Any] = {}
                sync_error: list[BaseException] = []

                def _run_sync() -> None:
                    try:
                        res = srv.engine.sync_workspace(
                            "ws-race",
                            toolchain="v4.36.0",
                            base_layer="uwc-base",
                            manifest={"UWCommons/Race.lean": lean_sha},
                        )
                        sync_result["res"] = res
                    except BaseException as exc:  # pragma: no cover - asserted empty
                        sync_error.append(exc)

                with mock.patch.object(
                    srv.engine._workspace_sync, "_apply_workspace_mutations", side_effect=_interleaved_apply
                ):
                    sync_thread = threading.Thread(target=_run_sync, daemon=True)
                    sync_thread.start()
                    self.assertTrue(entered_apply.wait(timeout=5.0))

                    # Aggressive concurrent prune MUST NOT unlink the pinned blob.
                    prune_removed, _ = bs.prune(max_age_s=0.0, max_bytes=0)
                    self.assertEqual(prune_removed, 0)
                    self.assertTrue(bs.has_blob(lean_sha))

                    allow_apply.set()
                    sync_thread.join(timeout=5.0)

                self.assertEqual(sync_error, [])
                self.assertTrue(sync_result["res"].applied)
                self.assertEqual(
                    (work_root / "workspaces" / "ws-race" / "UWCommons" / "Race.lean").read_bytes(),
                    lean_bytes,
                )
                self.assertFalse(srv.engine._workspaces["ws-race"].dirty)

                # Watchdog blob pruning is throttled to once per 60s unless forced.
                os.utime(bs.path_for(lean_sha), (old_ts, old_ts))
                srv.engine.run_watchdog_tick()
                self.assertFalse(bs.has_blob(lean_sha))

                # Upload a second expired blob immediately: next tick within 60s MUST NOT prune yet.
                raw2 = b"throttled-blob"
                sha2 = sha256_bytes(raw2)
                cli.upload_blobs({sha2: base64.b64encode(raw2).decode("ascii")})
                os.utime(bs.path_for(sha2), (old_ts, old_ts))
                srv.engine.run_watchdog_tick()
                self.assertTrue(bs.has_blob(sha2), "second tick within 60s should skip blob store scan")

                # Explicit force_blob_prune=True overrides throttle.
                srv.engine.run_watchdog_tick(force_blob_prune=True)
                self.assertFalse(bs.has_blob(sha2))

                # Advancing _last_blob_prune_mono beyond 60s allows normal tick to prune again.
                raw3 = b"after-interval-blob"
                sha3 = sha256_bytes(raw3)
                cli.upload_blobs({sha3: base64.b64encode(raw3).decode("ascii")})
                os.utime(bs.path_for(sha3), (old_ts, old_ts))
                srv.engine._last_blob_prune_mono = time.monotonic() - 61.0
                srv.engine.run_watchdog_tick()
                self.assertFalse(bs.has_blob(sha3))
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_health_open_fds_and_periodic_heartbeat_metrics_with_rotation(self) -> None:
        from lean_klone import server as server_mod

        expected_keys = {
            "ts_utc",
            "uptime_s",
            "state",
            "workspaces",
            "warm_lsp_sessions",
            "busy_lsp_sessions",
            "in_flight_checks",
            "queued_checks",
            "active_builds",
            "queued_builds",
            "pss_gb",
            "load_1m",
            "open_fds",
            "peak_child_vmas",
            "cgroup_pids_current",
            "cgroup_pids_max",
            "cgroup_oom_kills",
            "scratch_free_bytes",
            "lsp_crashes",
            "lsp_evictions",
            "mounted_layers",
        }

        # Verify _read_open_fd_count returns positive int on Linux and None cleanly on OSError.
        fd_count = server_mod._read_open_fd_count()
        if Path("/proc/self/fd").is_dir():
            self.assertIsInstance(fd_count, int)
            assert fd_count is not None
            self.assertGreater(fd_count, 0)
        with mock.patch("lean_klone.metrics.os.listdir", side_effect=OSError("no procfs")):
            self.assertIsNone(server_mod._read_open_fd_count())

        # Verify CLI parsing for --metrics-jsonl, --metrics-interval, and --sweep-dead-servers on `server run`.
        parser = build_parser()
        parsed = parser.parse_args(
            [
                "server",
                "run",
                "--work-root",
                "/tmp/w",
                "--socket",
                "/tmp/w/api.sock",
                "--toolchain",
                "v4.36.0=/tmp/tc",
                "--layer",
                "base:v4.36.0=/tmp/layer",
                "--metrics-jsonl",
                "/tmp/metrics.jsonl",
                "--metrics-interval",
                "15.5",
                "--sweep-dead-servers",
            ]
        )
        self.assertEqual(parsed.metrics_jsonl, Path("/tmp/metrics.jsonl"))
        self.assertEqual(parsed.metrics_interval, 15.5)
        self.assertTrue(parsed.sweep_dead_servers)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")

            # Validation rejects non-positive metrics_interval_s and metrics_max_bytes.
            for bad_kwargs in (
                {"metrics_interval_s": 0.0},
                {"metrics_interval_s": -5.0},
                {"metrics_interval_s": float("nan")},
                {"metrics_max_bytes": 0},
                {"metrics_max_bytes": -100},
                {"metrics_max_bytes": True},
            ):
                with self.assertRaises(ValidationError):
                    ServerConfig(
                        work_root=root / "bad",
                        socket_path=root / "bad" / "api.sock",
                        layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                        toolchains={"v4.36.0": tc_dir},
                        inbox=fake_inbox,
                        isolated=True,
                        lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "bad.jsonl")),
                        **bad_kwargs,  # type: ignore[arg-type]
                    )

            # 1. Startup, periodic watchdog tick, GET /v1/health open_fds, and shutdown heartbeat.
            metrics_path = root / "logs" / "heartbeat.jsonl"
            work_root = root / "srv-hb"
            sock = work_root / "api.sock"
            cfg = ServerConfig(
                work_root=work_root,
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
                watchdog_interval_s=60.0,
                metrics_jsonl=metrics_path,
                metrics_interval_s=30.0,
            )
            fake_limits = HostResourceLimits(
                vm_max_map_count=65530,
                cgroup_memory_max_bytes=128 * 1024**3,
                cgroup_oom_kills=2,
                cgroup_pids_current=37,
                cgroup_pids_max=4096,
                open_fds=40,
                fd_soft_limit=65536,
            )
            srv = CompileHttpServer(cfg, limits_reader=lambda: fake_limits)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                health = cli.health()
                self.assertIn("open_fds", health)
                self.assertIn("peak_child_vmas", health)
                self.assertIsNone(health["peak_child_vmas"])
                if Path("/proc/self/fd").is_dir():
                    self.assertIsInstance(health["open_fds"], int)
                    self.assertGreater(health["open_fds"], 0)

                # Startup emitted 1 heartbeat line immediately.
                lines_after_start = metrics_path.read_text(encoding="utf-8").splitlines()
                self.assertEqual(len(lines_after_start), 1)
                first = json.loads(lines_after_start[0])
                self.assertEqual(set(first.keys()), expected_keys)
                self.assertEqual(first["state"], "ready")
                self.assertEqual(first["mounted_layers"], ["uwc-base"])
                self.assertIsNone(first["peak_child_vmas"])
                self.assertEqual(first["cgroup_pids_current"], 37)
                self.assertEqual(first["cgroup_pids_max"], 4096)
                self.assertEqual(first["cgroup_oom_kills"], 2)

                # Watchdog tick before metrics_interval_s elapses should not append.
                srv.engine.run_watchdog_tick()
                self.assertEqual(len(metrics_path.read_text(encoding="utf-8").splitlines()), 1)

                # Warm an LSP child session, then trigger the next periodic heartbeat.
                res = cli.ephemeral_check("uwc-base", "theorem ok : True := trivial\n")
                self.assertTrue(res["ok"])
                warm_health = cli.health()
                if Path("/proc/self/maps").is_file():
                    self.assertIsInstance(warm_health["peak_child_vmas"], int)
                    self.assertGreater(warm_health["peak_child_vmas"], 0)

                # Once interval elapses, run_watchdog_tick appends a new heartbeat snapshot.
                srv.engine._last_metrics_mono -= 35.0
                srv.engine.run_watchdog_tick()
                lines_after_tick = metrics_path.read_text(encoding="utf-8").splitlines()
                self.assertEqual(len(lines_after_tick), 2)
                second = json.loads(lines_after_tick[1])
                self.assertEqual(set(second.keys()), expected_keys)
                self.assertGreaterEqual(second["uptime_s"], first["uptime_s"])
                self.assertEqual(second["cgroup_pids_current"], 37)
                self.assertEqual(second["cgroup_pids_max"], 4096)
                self.assertEqual(second["cgroup_oom_kills"], 2)
                if Path("/proc/self/maps").is_file():
                    self.assertIsInstance(second["peak_child_vmas"], int)
                    self.assertGreater(second["peak_child_vmas"], 0)
            finally:
                srv.close()
                t.join(timeout=5.0)

            # Shutdown emitted a final heartbeat line.
            lines_after_stop = metrics_path.read_text(encoding="utf-8").splitlines()
            self.assertEqual(len(lines_after_stop), 3)
            last = json.loads(lines_after_stop[-1])
            self.assertEqual(set(last.keys()), expected_keys)
            self.assertEqual(last["state"], "draining")

            # 2. Bounded single-rotation (.1) cap keeps disk usage bounded under repeated ticks.
            rot_path = root / "logs" / "rotated.jsonl"
            rot_backup = root / "logs" / "rotated.jsonl.1"
            max_bytes = 900
            work_root_rot = root / "srv-rot"
            cfg_rot = ServerConfig(
                work_root=work_root_rot,
                socket_path=work_root_rot / "api.sock",
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp-rot.jsonl")),
                cpus=(0, 1),
                watchdog_interval_s=60.0,
                metrics_jsonl=rot_path,
                metrics_interval_s=1.0,
                metrics_max_bytes=max_bytes,
            )
            eng = CompileServerEngine(cfg_rot)
            try:
                for _ in range(25):
                    eng._last_metrics_mono -= 2.0
                    eng.run_watchdog_tick()
            finally:
                eng.shutdown()

            self.assertTrue(rot_path.is_file())
            self.assertTrue(rot_backup.is_file())
            self.assertFalse(rot_path.with_name("rotated.jsonl.2").exists())
            cur_size = rot_path.stat().st_size
            bak_size = rot_backup.stat().st_size
            self.assertLessEqual(cur_size, max_bytes)
            self.assertLessEqual(bak_size, max_bytes)
            self.assertLessEqual(cur_size + bak_size, 2 * max_bytes)
            for path in (rot_path, rot_backup):
                rows = path.read_text(encoding="utf-8").splitlines()
                self.assertGreaterEqual(len(rows), 1)
                for raw in rows:
                    obj = json.loads(raw)
                    self.assertEqual(set(obj.keys()), expected_keys)

    def test_server_lock_and_startup_sweep_dead_servers(self) -> None:
        from lean_klone.scratch import SERVER_LOCK_NAME, acquire_server_dir_lock, release_server_dir_lock

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, base_dir = _make_fake_layer(root, name="uwc-base", toolchain="v4.36.0")
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")

            server_parent = root / "scr-servers"
            server_parent.mkdir()
            old_ts = time.time() - 3600.0

            # 1. Dead orphaned server dir with old unheld .server.lock.
            dead_dir = server_parent / "job-1001"
            dead_dir.mkdir()
            dead_lock = dead_dir / SERVER_LOCK_NAME
            dead_lock.write_text("pid=999999\n", encoding="utf-8")
            os.utime(dead_lock, (old_ts, old_ts))

            # 2. Unmanaged directory with no .server.lock.
            unmanaged_dir = server_parent / "user-scratch"
            unmanaged_dir.mkdir()
            (unmanaged_dir / "keep.txt").write_text("do not delete\n", encoding="utf-8")
            os.utime(unmanaged_dir, (old_ts, old_ts))

            # 3. Actively running server in job-1002 whose .server.lock is old but held via flock.
            live_dir = server_parent / "job-1002"
            srv_live = CompileHttpServer(
                ServerConfig(
                    work_root=live_dir,
                    socket_path=live_dir / "api.sock",
                    layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=base_dir),),
                    toolchains={"v4.36.0": tc_dir},
                    inbox=fake_inbox,
                    isolated=True,
                    lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp-live.jsonl")),
                    cpus=(0, 1),
                )
            )
            t_live = threading.Thread(target=srv_live.serve_forever, daemon=True)
            t_live.start()
            os.utime(live_dir / SERVER_LOCK_NAME, (old_ts, old_ts))

            try:
                # Starting a second engine in the same live work_root fails on .server.lock.
                with self.assertRaises(BlockingIOError):
                    CompileServerEngine(
                        ServerConfig(
                            work_root=live_dir,
                            socket_path=live_dir / "api2.sock",
                            layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=base_dir),),
                            toolchains={"v4.36.0": tc_dir},
                            inbox=fake_inbox,
                            isolated=True,
                            lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp-dup.jsonl")),
                            cpus=(0, 1),
                        )
                    )

                # Booting a new server with sweep_dead_servers=True deletes only dead_dir.
                new_dir = server_parent / "job-1003"
                srv_new = CompileHttpServer(
                    ServerConfig(
                        work_root=new_dir,
                        socket_path=new_dir / "api.sock",
                        layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=base_dir),),
                        toolchains={"v4.36.0": tc_dir},
                        inbox=fake_inbox,
                        isolated=True,
                        lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp-new.jsonl")),
                        sweep_dead_servers=True,
                        cpus=(0, 1),
                    )
                )
                t_new = threading.Thread(target=srv_new.serve_forever, daemon=True)
                t_new.start()
                try:
                    self.assertFalse(dead_dir.exists())
                    self.assertTrue(live_dir.is_dir())
                    self.assertTrue(unmanaged_dir.is_dir())
                    self.assertTrue((unmanaged_dir / "keep.txt").is_file())
                    self.assertTrue(new_dir.is_dir())
                    self.assertTrue((new_dir / SERVER_LOCK_NAME).is_file())
                finally:
                    srv_new.close()
                    t_new.join(timeout=5.0)
            finally:
                srv_live.close()
                t_live.join(timeout=5.0)

            # After shutdown, live_dir's .server.lock is released and can be acquired cleanly.
            fh = acquire_server_dir_lock(live_dir)
            release_server_dir_lock(fh)


    def test_lsp_guards_cli_config_validation_and_args_forwarding(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            argv_log = root / "lsp_inbox_argv.txt"
            fake_inbox = root / "lsp-inbox"
            fake_inbox.write_text(
                f"#!/usr/bin/env bash\n"
                f"echo \"$*\" >> \"{argv_log}\"\n"
                f"exec {sys.executable} {fake_lsp} {root / 'lsp.jsonl'}\n",
                encoding="utf-8",
            )
            fake_inbox.chmod(0o755)

            # CLI parser accepts all new LSP guard, idle-TTL, mailbox, and cache flags.
            parser = build_parser()
            args = parser.parse_args(
                [
                    "server",
                    "run",
                    "--work-root",
                    str(root / "srv"),
                    "--socket",
                    str(root / "srv" / "api.sock"),
                    "--toolchain",
                    f"v4.36.0={tc_dir}",
                    "--layer",
                    f"uwc-base:v4.36.0={layer_dir}",
                    "--file-idle-ttl",
                    "45.5",
                    "--lsp-max-memory-mb",
                    "8192",
                    "--lsp-max-heartbeats",
                    "400000",
                    "--lsp-dependency-build-mode",
                    "once",
                    "--max-pending-checks-per-workspace",
                    "3",
                    "--ephemeral-cache-size",
                    "128",
                ]
            )
            self.assertEqual(args.file_idle_ttl, 45.5)
            self.assertEqual(args.lsp_max_memory_mb, 8192)
            self.assertEqual(args.lsp_max_heartbeats, 400000)
            self.assertEqual(args.lsp_dependency_build_mode, "once")
            self.assertEqual(args.max_pending_checks_per_workspace, 3)
            self.assertEqual(args.ephemeral_cache_size, 128)

            # ServerConfig rejects invalid values.
            base_kwargs = dict(
                work_root=root / "wval",
                socket_path=root / "wval" / "api.sock",
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                isolated=False,
            )
            for bad in (
                {"file_idle_ttl_s": -1.0},
                {"lsp_max_memory_mb": 0},
                {"lsp_max_heartbeats": 0},
                {"lsp_dependency_build_mode": "bogus"},
                {"lsp_dependency_build_mode": 123},
                {"max_pending_checks_per_workspace": 0},
                {"ephemeral_cache_size": -1},
            ):
                with self.assertRaises(ValidationError, msg=f"expected ValidationError for {bad}"):
                    ServerConfig(**{**base_kwargs, **bad})

            # _spawn_lsp_session forwards weak.* flags, memory/heartbeat caps, and dependencyBuildMode:
            # ephemeral slots ALWAYS force dependencyBuildMode="never", while regular workspaces use config.
            lsp_log = root / "lsp.jsonl"
            cfg = ServerConfig(
                work_root=root / "srv-fwd",
                socket_path=root / "srv-fwd" / "api.sock",
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_max_memory_mb=6144,
                lsp_max_heartbeats=300000,
                lsp_dependency_build_mode="once",
                cpus=(0, 1),
            )
            engine = CompileServerEngine(cfg)
            try:
                _, res = engine.check_ephemeral("uwc-base", "theorem t : True := trivial\n")
                self.assertTrue(res.ok)
                # Regular workspace receives configured lsp_dependency_build_mode="once".
                from lean_klone.store import sha256_bytes
                import base64
                file_bytes = b"module\ntheorem reg : True := trivial\n"
                file_sha = sha256_bytes(file_bytes)
                engine.sync_workspace(
                    "ws-reg",
                    toolchain="v4.36.0",
                    base_layer="uwc-base",
                    manifest={"UWCommons/Reg.lean": file_sha},
                    blobs={file_sha: base64.b64encode(file_bytes).decode("ascii")},
                )
                reg_res = engine.check_files("ws-reg", ["UWCommons/Reg.lean"])
                self.assertTrue(reg_res[0].ok)

                lines = argv_log.read_text(encoding="utf-8").splitlines()
                self.assertEqual(len(lines), 2)
                self.assertIn("-Dweak.server.reportDelayMs=0 -M 6144 -Dweak.maxHeartbeats=300000", lines[0])

                open_evs = [
                    json.loads(ln)
                    for ln in lsp_log.read_text(encoding="utf-8").splitlines()
                    if json.loads(ln).get("op") == "open"
                ]
                eph_open = next(e for e in open_evs if e["uri"].endswith("/Scratch.lean"))
                reg_open = next(e for e in open_evs if e["uri"].endswith("/UWCommons/Reg.lean"))
                self.assertTrue(eph_open["has_dep_mode"])
                self.assertEqual(eph_open["dependencyBuildMode"], "never")
                self.assertTrue(reg_open["has_dep_mode"])
                self.assertEqual(reg_open["dependencyBuildMode"], "once")
            finally:
                engine.shutdown()

            # Default lsp_dependency_build_mode=None: ephemeral still sends "never", regular omits it.
            lsp_log2 = root / "lsp2.jsonl"
            fake_inbox2 = root / "lsp-inbox2"
            fake_inbox2.write_text(
                f"#!/usr/bin/env bash\n"
                f"exec {sys.executable} {fake_lsp} {lsp_log2}\n",
                encoding="utf-8",
            )
            fake_inbox2.chmod(0o755)
            cfg2 = ServerConfig(
                work_root=root / "srv-fwd2",
                socket_path=root / "srv-fwd2" / "api.sock",
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox2,
                isolated=True,
                cpus=(0, 1),
            )
            engine2 = CompileServerEngine(cfg2)
            try:
                _, res = engine2.check_ephemeral("uwc-base", "theorem t2 : True := trivial\n")
                self.assertTrue(res.ok)
                from lean_klone.store import sha256_bytes
                import base64
                file_bytes = b"module\ntheorem reg2 : True := trivial\n"
                file_sha = sha256_bytes(file_bytes)
                engine2.sync_workspace(
                    "ws-reg2",
                    toolchain="v4.36.0",
                    base_layer="uwc-base",
                    manifest={"UWCommons/Reg2.lean": file_sha},
                    blobs={file_sha: base64.b64encode(file_bytes).decode("ascii")},
                )
                self.assertTrue(engine2.check_files("ws-reg2", ["UWCommons/Reg2.lean"])[0].ok)
                open_evs2 = [
                    json.loads(ln)
                    for ln in lsp_log2.read_text(encoding="utf-8").splitlines()
                    if json.loads(ln).get("op") == "open"
                ]
                eph_open2 = next(e for e in open_evs2 if e["uri"].endswith("/Scratch.lean"))
                reg_open2 = next(e for e in open_evs2 if e["uri"].endswith("/UWCommons/Reg2.lean"))
                self.assertEqual(eph_open2["dependencyBuildMode"], "never")
                self.assertFalse(reg_open2["has_dep_mode"])
            finally:
                engine2.shutdown()

    def test_file_idle_ttl_watchdog_closes_only_idle_files_and_keeps_session_warm(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            ev_log = root / "lsp_idle_files.jsonl"
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            sock = root / "srv" / "api.sock"

            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(ev_log)),
                cpus=(0, 1),
                max_lsp_sessions=2,
                file_idle_ttl_s=30.0,
                watchdog_interval_s=60.0,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                co = root / "co"
                (co / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (co / "UWCommons/Old.lean").write_text("module\ntheorem a : True := trivial\n", encoding="utf-8")
                (co / "UWCommons/Fresh.lean").write_text("module\ntheorem b : True := trivial\n", encoding="utf-8")

                cli.sync("ws-ttl", co, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertTrue(cli.check("ws-ttl", ["UWCommons/Old.lean", "UWCommons/Fresh.lean"])["ok"])

                entry = srv.engine._lsp_pool._entries["ws-ttl"]
                pid_before = entry.session.pid
                self.assertEqual(entry.session.open_files, ("UWCommons/Old.lean", "UWCommons/Fresh.lean"))

                # Age only Old.lean past file_idle_ttl_s.
                old_uri = (srv.engine._workspaces["ws-ttl"].path / "UWCommons/Old.lean").resolve().as_uri()
                entry.session._uri_last_used[old_uri] = time.monotonic() - 120.0

                srv.engine.run_watchdog_tick()

                # Warm session remains alive with same PID, only Old.lean was closed.
                self.assertEqual(cli.health()["warm_lsp_sessions"], 1)
                self.assertEqual(srv.engine._lsp_pool._entries["ws-ttl"].session.pid, pid_before)
                self.assertEqual(entry.session.open_files, ("UWCommons/Fresh.lean",))
                events = [json.loads(ln) for ln in ev_log.read_text(encoding="utf-8").splitlines()]
                closes = [e for e in events if e["op"] == "close"]
                self.assertEqual(len(closes), 1)
                self.assertTrue(closes[0]["uri"].endswith("/UWCommons/Old.lean"))
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_per_workspace_pending_check_mailbox_sheds_hot_workspace_without_blocking_others(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            sock = root / "srv" / "api.sock"

            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
                max_lsp_sessions=2,
                max_concurrent_checks=2,
                max_pending_checks_per_workspace=1,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                co = root / "co"
                (co / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (co / "UWCommons/Slow.lean").write_text("module\n-- SLEEP_450MS\ntheorem s : True := trivial\n", encoding="utf-8")
                (co / "UWCommons/Fast.lean").write_text("module\ntheorem f : True := trivial\n", encoding="utf-8")

                cli.sync("ws-hot", co, toolchain="v4.36.0", base_layer="uwc-base")
                cli.sync("ws-other", co, toolchain="v4.36.0", base_layer="uwc-base")
                # Pre-warm both sessions so the slow check starts immediately.
                self.assertTrue(cli.check("ws-hot", ["UWCommons/Fast.lean"])["ok"])
                self.assertTrue(cli.check("ws-other", ["UWCommons/Fast.lean"])["ok"])

                slow_res: dict[str, object] = {}

                def _run_slow() -> None:
                    c = CompileServerClient(socket_path=sock)
                    slow_res["resp"] = c.check("ws-hot", ["UWCommons/Slow.lean"], timeout_s=10.0)

                bg = threading.Thread(target=_run_slow)
                bg.start()
                # Wait until ws-hot has occupied its 1 mailbox slot.
                deadline = time.monotonic() + 3.0
                while time.monotonic() < deadline:
                    with srv.engine._ws_pending_lock:
                        if srv.engine._ws_pending_checks.get("ws-hot", 0) >= 1:
                            break
                    time.sleep(0.01)

                # Concurrent check AND goal on ws-hot must fast-fail with 503 server_overloaded.
                t0 = time.monotonic()
                with self.assertRaises(ClientApiError) as chk_ctx:
                    cli.check("ws-hot", ["UWCommons/Fast.lean"], timeout_s=10.0)
                self.assertLess(time.monotonic() - t0, 0.3)
                self.assertEqual(chk_ctx.exception.status, 503)
                self.assertEqual(chk_ctx.exception.code, "server_overloaded")
                self.assertTrue(chk_ctx.exception.retryable)

                t1 = time.monotonic()
                with self.assertRaises(ClientApiError) as goal_ctx:
                    cli.goal("ws-hot", "UWCommons/Fast.lean", 2, 5, timeout_s=10.0)
                self.assertLess(time.monotonic() - t1, 0.3)
                self.assertEqual(goal_ctx.exception.status, 503)
                self.assertEqual(goal_ctx.exception.code, "server_overloaded")
                self.assertTrue(goal_ctx.exception.retryable)

                # Meanwhile ws-other is unaffected and succeeds immediately!
                other_resp = cli.check("ws-other", ["UWCommons/Fast.lean"], timeout_s=10.0)
                self.assertTrue(other_resp["ok"])

                bg.join(timeout=5.0)
                self.assertTrue(slow_res["resp"]["ok"])

                # After slow check finishes, ws-hot mailbox counter returns to 0 and accepts work.
                self.assertTrue(cli.check("ws-hot", ["UWCommons/Fast.lean"], timeout_s=10.0)["ok"])
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_ephemeral_content_hash_lru_cache_disable_and_lazy_invalidation(self) -> None:
        counting_lsp = r"""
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
flaky_seen = set()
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
    elif m == "textDocument/didClose":
        docs.pop(msg["params"]["textDocument"]["uri"], None)
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver, text = docs[uri]
        log({"op": "check", "uri": uri, "text": text})
        if "FLAKY_RECOVER" in text and text not in flaky_seen:
            flaky_seen.add(text)
            send({"jsonrpc": "2.0", "id": msg["id"], "error": {"code": -32003, "message": "worker crashed"}})
            continue
        diags = []
        if "BAD_TERM" in text:
            diags.append({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 8}}, "severity": 1, "message": "unknown identifier 'BAD_TERM'"})
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": diags}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "counting_lsp.py"
            fake_lsp.write_text(counting_lsp, encoding="utf-8")

            # 1. Bounded LRU cache (size=2): hits skip LSP, errors cached, recovered NOT cached, LRU evicts oldest.
            log1 = root / "count1.jsonl"
            sock1 = root / "srv1" / "api.sock"
            cfg1 = ServerConfig(
                work_root=root / "srv1",
                socket_path=sock1,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir, sha256="sha-v1"),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(log1)),
                cpus=(0, 1),
                ephemeral_cache_size=2,
            )
            srv1 = CompileHttpServer(cfg1)
            t1 = threading.Thread(target=srv1.serve_forever, daemon=True)
            t1.start()
            try:
                cli1 = CompileServerClient(socket_path=sock1)
                def _lsp_checks(log_file: Path) -> int:
                    if not log_file.is_file():
                        return 0
                    return sum(1 for ln in log_file.read_text(encoding="utf-8").splitlines() if json.loads(ln)["op"] == "check")

                # Miss -> Hit on valid snippet.
                r1 = cli1.ephemeral_check("uwc-base", "theorem a : True := trivial\n")
                self.assertTrue(r1["ok"])
                self.assertFalse(r1["cache_hit"])
                self.assertEqual(_lsp_checks(log1), 1)

                r1_hit = cli1.ephemeral_check("uwc-base", "theorem a : True := trivial\n")
                self.assertTrue(r1_hit["ok"])
                self.assertTrue(r1_hit["cache_hit"])
                self.assertEqual(r1_hit["lsp_elapsed_ms"], 0.0)
                self.assertTrue(r1_hit["results"][0]["cache_hit"])
                self.assertEqual(_lsp_checks(log1), 1)

                # Deterministic Lean error result is also cached.
                r2 = cli1.ephemeral_check("uwc-base", "theorem b : True := BAD_TERM\n")
                self.assertFalse(r2["ok"])
                self.assertFalse(r2["cache_hit"])
                self.assertEqual(_lsp_checks(log1), 2)

                r2_hit = cli1.ephemeral_check("uwc-base", "theorem b : True := BAD_TERM\n")
                self.assertFalse(r2_hit["ok"])
                self.assertTrue(r2_hit["cache_hit"])
                self.assertEqual(r2_hit["error_count"], 1)
                self.assertEqual(_lsp_checks(log1), 2)

                # Insert 3rd snippet -> evicts oldest (snippet a) because cache_size=2.
                r3 = cli1.ephemeral_check("uwc-base", "theorem c : True := trivial\n")
                self.assertFalse(r3["cache_hit"])
                self.assertEqual(_lsp_checks(log1), 3)

                # Snippet b is still cached, snippet a was evicted and misses.
                self.assertTrue(cli1.ephemeral_check("uwc-base", "theorem b : True := BAD_TERM\n")["cache_hit"])
                self.assertFalse(cli1.ephemeral_check("uwc-base", "theorem a : True := trivial\n")["cache_hit"])
                self.assertEqual(_lsp_checks(log1), 4)

                # Crash-recovered result must NOT be cached.
                r_rec = cli1.ephemeral_check("uwc-base", "-- FLAKY_RECOVER\ntheorem f : True := trivial\n")
                self.assertTrue(r_rec["ok"])
                self.assertTrue(r_rec["results"][0]["recovered"])
                self.assertFalse(r_rec["cache_hit"])
                checks_after_rec = _lsp_checks(log1)
                r_rec2 = cli1.ephemeral_check("uwc-base", "-- FLAKY_RECOVER\ntheorem f : True := trivial\n")
                self.assertFalse(r_rec2["cache_hit"])
                self.assertEqual(_lsp_checks(log1), checks_after_rec + 1)
            finally:
                srv1.close()
                t1.join(timeout=5.0)

            # 2. ephemeral_cache_size=0 disables caching completely.
            log2 = root / "count2.jsonl"
            sock2 = root / "srv2" / "api.sock"
            cfg2 = ServerConfig(
                work_root=root / "srv2",
                socket_path=sock2,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(log2)),
                cpus=(0, 1),
                ephemeral_cache_size=0,
            )
            srv2 = CompileHttpServer(cfg2)
            t2 = threading.Thread(target=srv2.serve_forever, daemon=True)
            t2.start()
            try:
                cli2 = CompileServerClient(socket_path=sock2)
                d1 = cli2.ephemeral_check("uwc-base", "theorem x : True := trivial\n")
                d2 = cli2.ephemeral_check("uwc-base", "theorem x : True := trivial\n")
                self.assertFalse(d1["cache_hit"])
                self.assertFalse(d2["cache_hit"])
                checks2 = sum(1 for ln in log2.read_text(encoding="utf-8").splitlines() if json.loads(ln)["op"] == "check")
                self.assertEqual(checks2, 2)
            finally:
                srv2.close()
                t2.join(timeout=5.0)

            # 3. Lazy layer eviction invalidates cached ephemeral entries for that layer.
            _, _, archive_a = _make_fake_layer_archive(root, "lazy-cache-a")
            _, _, archive_b = _make_fake_layer_archive(root, "lazy-cache-b")
            log3 = root / "count3.jsonl"
            sock3 = root / "srv3" / "api.sock"
            cfg3 = ServerConfig(
                work_root=root / "srv3",
                socket_path=sock3,
                toolchains={"v4.36.0": tc_dir},
                lazy_layers=(
                    LazyLayerSpec(name="lazy-cache-a", toolchain="v4.36.0", archive_path=archive_a),
                    LazyLayerSpec(name="lazy-cache-b", toolchain="v4.36.0", archive_path=archive_b),
                ),
                max_lazy_layers=1,
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(log3)),
                cpus=(0, 1),
                ephemeral_cache_size=16,
            )
            srv3 = CompileHttpServer(cfg3)
            t3 = threading.Thread(target=srv3.serve_forever, daemon=True)
            t3.start()
            try:
                cli3 = CompileServerClient(socket_path=sock3)
                # Populate cache for lazy-cache-a.
                l1 = cli3.ephemeral_check("lazy-cache-a", "theorem lz : True := trivial\n")
                self.assertFalse(l1["cache_hit"])
                self.assertTrue(cli3.ephemeral_check("lazy-cache-a", "theorem lz : True := trivial\n")["cache_hit"])

                # Remove the ephemeral workspace pinning lazy-cache-a, then mount lazy-cache-b -> evicts lazy-cache-a!
                for ws in cli3.list_workspaces():
                    cli3.delete_workspace(ws["workspace_id"])
                cli3.ephemeral_check("lazy-cache-b", "theorem lb : True := trivial\n")
                self.assertFalse({r["name"]: r for r in cli3.layers()}["lazy-cache-a"]["mounted"])

                # Re-checking lazy-cache-a after eviction & re-unpack must NOT hit stale cache.
                l2 = cli3.ephemeral_check("lazy-cache-a", "theorem lz : True := trivial\n")
                self.assertFalse(l2["cache_hit"])
            finally:
                srv3.close()
                t3.join(timeout=5.0)

    def test_ephemeral_base_module_shadowing_rejected_seeding_and_custom_files_cleaned_up(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            # Prebuilt base-layer .oleans under both lib/lean/ and lib/.
            sylow_olean = layer_dir / ".lake/build/lib/lean/CFSG/Sylow.olean"
            sylow_olean.parent.mkdir(parents=True, exist_ok=True)
            sylow_olean.write_bytes(b"prebuilt-sylow-olean")
            legacy_olean = layer_dir / ".lake/build/lib/LegacyMod.olean"
            legacy_olean.parent.mkdir(parents=True, exist_ok=True)
            legacy_olean.write_bytes(b"prebuilt-legacy-olean")
            # Extra sentinel/git/symlink entries in layer root that MUST NOT be seeded into ephemeral slots.
            (layer_dir / ".lk-layer.ok").write_text("ok\n", encoding="utf-8")
            (layer_dir / ".git").mkdir(exist_ok=True)
            (layer_dir / ".git" / "HEAD").write_text("ref: refs/heads/main\n", encoding="utf-8")
            os.symlink(layer_dir / "lakefile.toml", layer_dir / "symlinked.lean")

            fake_inbox = _make_fake_inbox(root)
            ev_log = root / "ephemeral_guard.jsonl"
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            sock = root / "srv" / "api.sock"

            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(ev_log)),
                cpus=(0, 1),
                max_lsp_sessions=1,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)

                # 1. Warm the ephemeral slot with default Scratch.lean; it stays warm in LSP & on disk.
                r_scratch = cli.ephemeral_check("uwc-base", "theorem s : True := trivial\n")
                self.assertTrue(r_scratch["ok"])
                ws_id = "ephemeral-uwc-base-v4_36_0-0"
                eph_rec = srv.engine._workspaces[ws_id]
                eph_sess = srv.engine._lsp_pool._entries[ws_id].session
                self.assertTrue((eph_rec.path / "Scratch.lean").is_file())
                self.assertEqual(eph_sess.open_files, ("Scratch.lean",))
                # Ephemeral slot inherited prebuilt base-layer .oleans AND seeded base-layer root sources
                # while skipping .git, .lk-*, and symlinks.
                slot_sylow_olean = eph_rec.path / ".lake/build/lib/lean/CFSG/Sylow.olean"
                slot_legacy_olean = eph_rec.path / ".lake/build/lib/LegacyMod.olean"
                self.assertTrue(slot_sylow_olean.is_file())
                self.assertTrue(slot_legacy_olean.is_file())
                self.assertTrue((eph_rec.path / "UWCommons" / "Base.lean").is_file())
                self.assertFalse((eph_rec.path / ".lk-layer.ok").exists())
                self.assertFalse((eph_rec.path / ".git").exists())
                self.assertFalse((eph_rec.path / "symlinked.lean").exists())

                # 2. Ephemeral check/goal shadowing a prebuilt base-layer .olean MUST be rejected (400)
                #    without deleting or corrupting the slot's prebuilt .olean!
                for shadow_name in ("CFSG/Sylow.lean", "LegacyMod.lean"):
                    with self.assertRaises(ClientApiError) as chk_ctx:
                        cli.ephemeral_check("uwc-base", "theorem hijack : True := trivial\n", file_name=shadow_name)
                    self.assertEqual(chk_ctx.exception.status, 400)
                    self.assertEqual(chk_ctx.exception.code, "invalid_request")
                    self.assertIn("shadow a prebuilt base-layer module", str(chk_ctx.exception))

                    with self.assertRaises(ClientApiError) as goal_ctx:
                        cli.ephemeral_goal("uwc-base", "theorem hijack : True := trivial\n", 1, 1, file_name=shadow_name)
                    self.assertEqual(goal_ctx.exception.status, 400)
                    self.assertEqual(goal_ctx.exception.code, "invalid_request")
                    self.assertIn("shadow a prebuilt base-layer module", str(goal_ctx.exception))

                self.assertTrue(slot_sylow_olean.is_file())
                self.assertTrue(slot_legacy_olean.is_file())
                self.assertFalse((eph_rec.path / "CFSG/Sylow.lean").exists())
                self.assertFalse((eph_rec.path / "LegacyMod.lean").exists())

                # 3. Non-default custom scratch file in check_ephemeral & query_goal_ephemeral is closed
                #    in LSP and removed from disk in finally: while Scratch.lean stays warm.
                r_custom = cli.ephemeral_check("uwc-base", "theorem c1 : True := trivial\n", file_name="CustomCheck.lean")
                self.assertTrue(r_custom["ok"])
                self.assertFalse((eph_rec.path / "CustomCheck.lean").exists())
                self.assertNotIn("CustomCheck.lean", eph_sess.open_files)
                self.assertEqual(eph_sess.open_files, ("Scratch.lean",))

                g_custom = cli.ephemeral_goal(
                    "uwc-base",
                    "theorem c2 : True := by trivial\n",
                    1,
                    10,
                    file_name="Sub/CustomGoal.lean",
                )
                self.assertTrue(g_custom["ok"])
                self.assertFalse((eph_rec.path / "Sub/CustomGoal.lean").exists())
                self.assertNotIn("Sub/CustomGoal.lean", eph_sess.open_files)
                self.assertEqual(eph_sess.open_files, ("Scratch.lean",))

                events = [json.loads(ln) for ln in ev_log.read_text(encoding="utf-8").splitlines()]
                closed_uris = [e["uri"] for e in events if e.get("op") == "close"]
                self.assertTrue(any(u.endswith("/CustomCheck.lean") for u in closed_uris))
                self.assertTrue(any(u.endswith("/Sub/CustomGoal.lean") for u in closed_uris))
                self.assertFalse(any(u.endswith("/Scratch.lean") for u in closed_uris))
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_line_only_goal_workspace_ephemeral_client_and_cli_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            sock = root / "srv" / "api.sock"
            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.jsonl")),
                cpus=(0, 1),
                max_lsp_sessions=2,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                co = root / "co"
                (co / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                unicode_line = "theorem w (x : 𝔽) : True := by"
                utf16_eol = len(unicode_line.encode("utf-16-le")) // 2
                self.assertEqual(utf16_eol, len(unicode_line) + 1)
                (co / "UWCommons" / "Work.lean").write_text(
                    f"module\n{unicode_line}\n  trivial\n",
                    encoding="utf-8",
                )

                cli.sync("ws-goal", co, toolchain="v4.36.0", base_layer="uwc-base")

                # 1. Workspace goal with col (exact existing shape) vs without col (goals_before + goals_after).
                g_col = cli.goal("ws-goal", "UWCommons/Work.lean", 2, 5)
                self.assertTrue(g_col["ok"])
                self.assertEqual(g_col["col"], 5)
                self.assertEqual(g_col["goals"], ["⊢ True @ 1:4"])
                self.assertEqual(g_col["goal_count"], 1)
                self.assertNotIn("goals_before", g_col)

                g_line = cli.goal("ws-goal", "UWCommons/Work.lean", 2)
                self.assertTrue(g_line["ok"])
                self.assertNotIn("col", g_line)
                self.assertNotIn("goals", g_line)
                self.assertEqual(g_line["line"], 2)
                self.assertEqual(g_line["goals_before"], ["⊢ True @ 1:0"])
                self.assertEqual(g_line["goals_after"], [f"⊢ True @ 1:{utf16_eol}"])

                # 2. Ephemeral goal with col vs without col.
                eph_src = f"{unicode_line}\n  trivial\n"
                eg_col = cli.ephemeral_goal("uwc-base", eph_src, 1, 5)
                self.assertTrue(eg_col["ok"])
                self.assertEqual(eg_col["base_layer"], "uwc-base")
                self.assertEqual(eg_col["col"], 5)
                self.assertEqual(eg_col["goals"], ["⊢ True @ 0:4"])
                self.assertEqual(eg_col["goal_count"], 1)

                eg_line = cli.ephemeral_goal("uwc-base", eph_src, 1)
                self.assertTrue(eg_line["ok"])
                self.assertEqual(eg_line["base_layer"], "uwc-base")
                self.assertEqual(eg_line["toolchain"], "v4.36.0")
                self.assertNotIn("col", eg_line)
                self.assertEqual(eg_line["line"], 1)
                self.assertEqual(eg_line["goals_before"], ["⊢ True @ 0:0"])
                self.assertEqual(eg_line["goals_after"], [f"⊢ True @ 0:{utf16_eol}"])

                # Boolean line/col rejected with 400.
                with self.assertRaises(ClientApiError) as bool_ctx:
                    cli._request("POST", "/v1/workspaces/ws-goal/goal", {"file": "UWCommons/Work.lean", "line": True})
                self.assertEqual(bool_ctx.exception.status, 400)

                # 3. CLI `lean-klone work goal` for workspace and ephemeral (JSON + compact text).
                def _run_work(extra_args: list[str], *, stdin_text: str | None = None) -> tuple[int, str]:
                    buf = io.StringIO()
                    orig_stdin = sys.stdin
                    try:
                        if stdin_text is not None:
                            sys.stdin = io.StringIO(stdin_text)
                        with contextlib.redirect_stdout(buf):
                            rc = cli_main(
                                [
                                    "work",
                                    *extra_args,
                                    "--socket",
                                    str(sock),
                                ]
                            )
                    finally:
                        sys.stdin = orig_stdin
                    return rc, buf.getvalue()

                rc_gl, out_gl = _run_work(["goal", "UWCommons/Work.lean", "2", "--project", str(co), "--workspace", "ws-goal", "--json"])
                self.assertEqual(rc_gl, 0)
                parsed_gl = json.loads(out_gl)
                self.assertEqual(parsed_gl["goals_before"], ["⊢ True @ 1:0"])
                self.assertEqual(parsed_gl["goals_after"], [f"⊢ True @ 1:{utf16_eol}"])

                rc_gl_txt, out_gl_txt = _run_work(["goal", "UWCommons/Work.lean", "2", "--project", str(co), "--workspace", "ws-goal"])
                self.assertEqual(rc_gl_txt, 0)
                self.assertIn("-- before --", out_gl_txt)
                self.assertIn("-- after --", out_gl_txt)

                rc_eph, out_eph = _run_work(["goal", "--base-layer", "uwc-base", "--stdin", "1", "--json"], stdin_text=eph_src)
                self.assertEqual(rc_eph, 0)
                parsed_eph = json.loads(out_eph)
                self.assertEqual(parsed_eph["goals_before"], ["⊢ True @ 0:0"])
                self.assertEqual(parsed_eph["goals_after"], [f"⊢ True @ 0:{utf16_eol}"])

                rc_eph_file, out_eph_file = _run_work(["goal", "--base-layer", "uwc-base", str(co / "UWCommons" / "Work.lean"), "2", "--json"])
                self.assertEqual(rc_eph_file, 0)
                self.assertEqual(json.loads(out_eph_file)["goals_after"], [f"⊢ True @ 1:{utf16_eol}"])
            finally:
                srv.close()
                t.join(timeout=5.0)


    def test_promoted_layer_export_sanitizes_and_reloads_lazily_on_fresh_server(self) -> None:
        import shutil
        from lean_klone.hashing import file_sha256
        from lean_klone.packs.verify import _scan_tar

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, base_dir = _make_fake_layer(root, name="uwc-base", toolchain="v4.36.0")
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            export_dir = root / "gpfs-promoted-exports"

            # Verify CLI parser accepts --promoted-layers-export-dir, work promote-layer --export,
            # and work export-layer.
            parser = build_parser()
            srun_args = parser.parse_args(
                [
                    "server",
                    "run",
                    "--work-root",
                    str(root / "srv1"),
                    "--socket",
                    str(root / "srv1" / "api.sock"),
                    "--toolchain",
                    f"v4.36.0={tc_dir}",
                    "--layer",
                    f"uwc-base:v4.36.0={base_dir}",
                    "--promoted-layers-export-dir",
                    str(export_dir),
                ]
            )
            self.assertEqual(srun_args.promoted_layers_export_dir, export_dir)
            prom_args = parser.parse_args(
                ["work", "promote-layer", "--socket", str(root / "s.sock"), "--workspace", "ws1", "--name", "warm-v2", "--export"]
            )
            self.assertTrue(prom_args.export)
            exp_args = parser.parse_args(
                ["work", "export-layer", "--socket", str(root / "s.sock"), "warm-v2", "--toolchain", "v4.36.0"]
            )
            self.assertEqual(exp_args.layer_name, "warm-v2")

            # Prepare a thin project checkout compatible with uwc-base.
            co = root / "project"
            (co / "UWCommons").mkdir(parents=True)
            for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                (co / meta).write_text((base_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
            (co / "UWCommons" / "Promoted.lean").write_text("module\ntheorem p : True := trivial\n", encoding="utf-8")

            # 1. Server WITHOUT promoted_layers_export_dir refuses export with 400 invalid_request.
            work_no_exp = root / "srv-no-export"
            sock_no_exp = work_no_exp / "api.sock"
            srv_no_exp = CompileHttpServer(
                ServerConfig(
                    work_root=work_no_exp,
                    socket_path=sock_no_exp,
                    layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=base_dir),),
                    toolchains={"v4.36.0": tc_dir},
                    inbox=fake_inbox,
                    isolated=True,
                    lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp-noexp.jsonl")),
                    cpus=(0, 1),
                )
            )
            t_no_exp = threading.Thread(target=srv_no_exp.serve_forever, daemon=True)
            t_no_exp.start()
            try:
                cli0 = CompileServerClient(socket_path=sock_no_exp)
                self.assertTrue(cli0.sync("ws0", co, toolchain="v4.36.0", base_layer="uwc-base")["applied"])
                with self.assertRaises(ClientApiError) as no_exp_prom:
                    cli0.promote_layer("ws0", name="p0", export=True)
                self.assertEqual(no_exp_prom.exception.status, 400)
                self.assertEqual(no_exp_prom.exception.code, "invalid_request")

                cli0.promote_layer("ws0", name="p0")
                with self.assertRaises(ClientApiError) as no_exp_err:
                    cli0.export_layer("p0")
                self.assertEqual(no_exp_err.exception.status, 400)
                self.assertEqual(no_exp_err.exception.code, "invalid_request")
            finally:
                srv_no_exp.close()
                t_no_exp.join(timeout=5.0)

            # 2. Server 1 with promoted_layers_export_dir promotes & exports poisoned layer.
            work1 = root / "srv1"
            sock1 = work1 / "api.sock"
            srv1 = CompileHttpServer(
                ServerConfig(
                    work_root=work1,
                    socket_path=sock1,
                    layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=base_dir),),
                    toolchains={"v4.36.0": tc_dir},
                    inbox=fake_inbox,
                    isolated=True,
                    lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp1.jsonl")),
                    promoted_layers_export_dir=export_dir,
                    cpus=(0, 1),
                )
            )
            t1 = threading.Thread(target=srv1.serve_forever, daemon=True)
            t1.start()
            try:
                cli1 = CompileServerClient(socket_path=sock1)

                # Exporting a non-promoted base layer is rejected with 400 invalid_request.
                with self.assertRaises(ClientApiError) as base_exp_err:
                    cli1.export_layer("uwc-base")
                self.assertEqual(base_exp_err.exception.status, 400)
                self.assertEqual(base_exp_err.exception.code, "invalid_request")

                self.assertTrue(cli1.sync("ws1", co, toolchain="v4.36.0", base_layer="uwc-base")["applied"])

                # Populate workspace .lake/build with a real artifact, poisoned traces, setup.json,
                # and untrusted symlinks (simulating INBOX_RW_LAKE=1 untrusted agent writes).
                ws1_build = work1 / "workspaces" / "ws1" / ".lake" / "build"
                ws1_lib = ws1_build / "lib" / "lean" / "UWCommons"
                ws1_ir = ws1_build / "ir" / "UWCommons"
                ws1_lib.mkdir(parents=True, exist_ok=True)
                ws1_ir.mkdir(parents=True, exist_ok=True)
                (ws1_lib / "Promoted.olean").write_bytes(b"PROMOTED-OLEAN-V2")
                (ws1_lib / "Promoted.olean.trace").write_text(
                    json.dumps(
                        {
                            "depHash": "1234",
                            "outputs": [f"{work1 / 'workspaces' / 'ws1'}/.lake/build/lib/lean/UWCommons/Promoted.olean"],
                            "log": [{"message": "/scr/node01/scratch/build/UWCommons/Promoted.lean:1:0: note"}],
                        }
                    )
                    + "\n",
                    encoding="utf-8",
                )
                (ws1_lib / "Unrelocatable.trace").write_text(
                    "raw non-json trace with /tmp/ephemeral-build/secret.lean\n",
                    encoding="utf-8",
                )
                (ws1_ir / "Promoted.setup.json").write_text(
                    json.dumps({"olean": "/scr/node01/ws1/Promoted.olean"}) + "\n",
                    encoding="utf-8",
                )
                secret_file = root / "host-secret.txt"
                secret_file.write_text("TOP_SECRET\n", encoding="utf-8")
                secret_dir = root / "host-secret-dir"
                secret_dir.mkdir()
                (secret_dir / "leak.txt").write_text("LEAK\n", encoding="utf-8")
                os.symlink(secret_file, ws1_build / "evil-ws-link")
                os.symlink(secret_dir, ws1_build / "evil-ws-dir")
                ws1_cfg = ws1_build.parent / "config" / "1"
                ws1_cfg.mkdir(parents=True, exist_ok=True)
                (ws1_cfg / "lakefile.olean").write_bytes(b"LAKEFILE-CFG-V2")
                os.symlink(secret_file, ws1_cfg / "evil-cfg-link")

                prom_res = cli1.promote_layer("ws1", name="warm-v2")
                self.assertTrue(prom_res["ok"])
                promoted_dir = work1 / "promoted-layers" / "warm-v2"
                # promote_workspace_layer must never copy symlinks from $ws/.lake/build onto the host.
                self.assertFalse((promoted_dir / ".lake" / "build" / "evil-ws-link").exists())
                self.assertFalse((promoted_dir / ".lake" / "build" / "evil-ws-link").is_symlink())
                self.assertFalse((promoted_dir / ".lake" / "build" / "evil-ws-dir").exists())
                self.assertFalse((promoted_dir / ".lake" / "build" / "evil-ws-dir").is_symlink())
                self.assertTrue((promoted_dir / ".lake" / "packages").is_symlink())
                self.assertEqual(
                    (promoted_dir / ".lake" / "build" / "lib" / "lean" / "UWCommons" / "Promoted.olean").read_bytes(),
                    b"PROMOTED-OLEAN-V2",
                )
                self.assertEqual(
                    (promoted_dir / ".lake" / "config" / "1" / "lakefile.olean").read_bytes(),
                    b"LAKEFILE-CFG-V2",
                )
                self.assertFalse((promoted_dir / ".lake" / "config" / "1" / "evil-cfg-link").exists())
                self.assertFalse((promoted_dir / ".lake" / "config" / "1" / "evil-cfg-link").is_symlink())

                # Also plant an untrusted symlink directly in promoted layer's .lake/build
                # to verify export_promoted_layer strips symlinks on its own too.
                os.symlink(secret_file, promoted_dir / ".lake" / "build" / "evil-export-link")

                exp_res = cli1.export_layer("warm-v2")
                self.assertTrue(exp_res["ok"])
                self.assertEqual(exp_res["layer"], "warm-v2")
                self.assertEqual(exp_res["toolchain"], "v4.36.0")
                self.assertIn(".lake/build/evil-export-link", exp_res["stripped_symlinks"])
                self.assertIn(".lake/build/ir/UWCommons/Promoted.setup.json", exp_res["removed_setup_json"])
                self.assertIn(".lake/build/lib/lean/UWCommons/Unrelocatable.trace", exp_res["removed_traces"])

                tar_path = export_dir / "warm-v2--v4_36_0.tar"
                ok_path = export_dir / "warm-v2--v4_36_0.tar.ok"
                self.assertEqual(Path(exp_res["archive_path"]), tar_path.resolve())
                self.assertEqual(Path(exp_res["receipt_path"]), ok_path.resolve())
                self.assertTrue(tar_path.is_file())
                self.assertTrue(ok_path.is_file())

                receipt = json.loads(ok_path.read_text(encoding="utf-8"))
                self.assertEqual(receipt["schema"], 1)
                self.assertEqual(receipt["kind"], "promoted-layer")
                self.assertEqual(receipt["name"], "warm-v2")
                self.assertEqual(receipt["toolchain"], "v4.36.0")
                self.assertEqual(receipt["parent_layer"], {"name": "uwc-base", "toolchain": "v4.36.0"})
                self.assertEqual(receipt["sha256"], file_sha256(tar_path))
                self.assertEqual(receipt["bytes"], tar_path.stat().st_size)
                self.assertGreater(receipt["entry_count"], 0)
                self.assertIsInstance(receipt["packages"], dict)

                # Inspect tar members directly: deterministic ownership, zero symlinks,
                # no .lake/packages, no .setup.json, promoted .olean preserved, zero host traces.
                with tarfile.open(tar_path, "r") as tf:
                    members = tf.getmembers()
                    self.assertEqual(len(members), receipt["entry_count"])
                    names = [m.name for m in members]
                    self.assertEqual([m.name for m in members if m.issym()], [])
                    self.assertTrue(all(m.uid == 0 and m.gid == 0 and m.uname == "" and m.gname == "" for m in members))
                    self.assertFalse(any(".lake/packages" in n for n in names))
                    self.assertFalse(any(n.endswith(".setup.json") for n in names))
                    self.assertFalse(any("evil-" in n for n in names))
                    self.assertIn("warm-v2/.lake/build/lib/lean/UWCommons/Promoted.olean", names)

                scan = _scan_tar(tar_path, "warm-v2")
                self.assertEqual(scan.non_relocatable_traces, [])

                # One-shot promote_layer(export=True) also exports cleanly.
                prom3 = cli1.promote_layer("ws1", name="warm-v3", export=True)
                self.assertTrue(prom3["ok"])
                self.assertTrue(prom3["export"]["ok"])
                self.assertTrue((export_dir / "warm-v3--v4_36_0.tar").is_file())
                self.assertTrue((export_dir / "warm-v3--v4_36_0.tar.ok").is_file())
            finally:
                srv1.close()
                t1.join(timeout=5.0)

            # Destroy Server 1's entire scratch work_root (simulating Slurm rollover to a fresh node).
            shutil.rmtree(work1)

            # 3. Boot a fresh second CompileHttpServer pointing at the same promoted_layers_export_dir.
            work2 = root / "srv2-fresh-node"
            sock2 = work2 / "api.sock"
            srv2 = CompileHttpServer(
                ServerConfig(
                    work_root=work2,
                    socket_path=sock2,
                    layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=base_dir),),
                    toolchains={"v4.36.0": tc_dir},
                    inbox=fake_inbox,
                    isolated=True,
                    lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp2.jsonl")),
                    promoted_layers_export_dir=export_dir,
                    cpus=(0, 1),
                    max_lsp_sessions=2,
                )
            )
            t2 = threading.Thread(target=srv2.serve_forever, daemon=True)
            t2.start()
            try:
                cli2 = CompileServerClient(socket_path=sock2)
                # Zero upfront unpacking on startup.
                self.assertEqual(list((work2 / "lazy-layers").iterdir()), [])
                inv = {row["name"]: row for row in cli2.layers()}
                self.assertIn("warm-v2", inv)
                self.assertIn("warm-v3", inv)
                self.assertTrue(inv["warm-v2"]["lazy"])
                self.assertFalse(inv["warm-v2"]["mounted"])
                self.assertEqual(inv["warm-v2"]["layer_kind"], "untrusted_derived")
                self.assertFalse(inv["warm-v2"]["trusted_for_materialize"])
                self.assertEqual(inv["warm-v2"]["parent_layer"], ["v4.36.0", "uwc-base"])

                # Ephemeral check materializes warm-v2 on demand and re-attaches .lake/packages from uwc-base.
                eph = cli2.ephemeral_check("warm-v2", "theorem ok : True := trivial\n")
                self.assertTrue(eph["ok"])
                unpack_v2 = work2 / "lazy-layers" / "warm-v2-v4_36_0"
                self.assertTrue((unpack_v2 / ".lk-layer.ok").is_file())
                self.assertTrue((unpack_v2 / ".lake" / "packages").is_symlink())
                self.assertTrue((unpack_v2 / ".lake" / "packages" / "dep" / "Dep.lean").is_file())
                self.assertEqual(
                    (unpack_v2 / ".lake" / "build" / "lib" / "lean" / "UWCommons" / "Promoted.olean").read_bytes(),
                    b"PROMOTED-OLEAN-V2",
                )
                inv_after = {row["name"]: row for row in cli2.layers()}
                self.assertTrue(inv_after["warm-v2"]["mounted"])
                self.assertEqual(inv_after["warm-v2"]["layer_kind"], "untrusted_derived")
                self.assertFalse(inv_after["warm-v2"]["trusted_for_materialize"])
                self.assertFalse(inv_after["warm-v3"]["mounted"])

                # Workspace sync + check against reloaded warm-v2 works cleanly with parent packages attached.
                self.assertTrue(cli2.sync("ws2", co, toolchain="v4.36.0", base_layer="warm-v2")["applied"])
                chk = cli2.check("ws2", ["UWCommons/Promoted.lean"])
                self.assertTrue(chk["ok"])
                ws2_dir = work2 / "workspaces" / "ws2"
                self.assertTrue((ws2_dir / ".lake" / "packages" / "dep" / "Dep.lean").is_file())
                self.assertEqual(
                    (ws2_dir / ".lake" / "build" / "lib" / "lean" / "UWCommons" / "Promoted.olean").read_bytes(),
                    b"PROMOTED-OLEAN-V2",
                )
            finally:
                srv2.close()
                t2.join(timeout=5.0)


if __name__ == "__main__":
    unittest.main()
