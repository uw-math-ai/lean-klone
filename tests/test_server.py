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
    UntrustedDerivedLayer,
    find_missing_upstream_imports,
    publish_package_build_artifacts,
    sha256_bytes,
)
from lean_klone.validation import ValidationError
from lean_klone.slurm import render_job_script

FAKE_SERVER_LSP = r"""
import base64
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

    def test_promote_layer_is_strictly_immutable_and_rejects_duplicate(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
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
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                proj = root / "proj"
                (proj / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (proj / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (proj / "UWCommons" / "Snap.lean").write_text("module\ndef v := 1\n", encoding="utf-8")

                self.assertTrue(cli.sync("ws-prom", proj, toolchain="v4.36.0", base_layer="uwc-base")["applied"])
                prom1 = cli.promote_layer("ws-prom", name="snap-v1")
                self.assertTrue(prom1["ok"])
                snap_dir = work_root / "promoted-layers" / "snap-v1"
                self.assertTrue(snap_dir.is_dir())
                sentinel = snap_dir / ".immutable-sentinel"
                sentinel.write_text("do-not-overwrite\n", encoding="utf-8")
                orig_ino = snap_dir.stat().st_ino

                # Mutating workspace and promoting under the same name MUST fail with 409 layer_already_exists
                # and leave the existing snapshot directory completely untouched.
                (proj / "UWCommons" / "Snap.lean").write_text("module\ndef v := 2\n", encoding="utf-8")
                self.assertTrue(cli.sync("ws-prom", proj, toolchain="v4.36.0", base_layer="uwc-base")["applied"])
                with self.assertRaises(ClientApiError) as dup_err:
                    cli.promote_layer("ws-prom", name="snap-v1")
                self.assertEqual(dup_err.exception.status, 409)
                self.assertEqual(dup_err.exception.code, "layer_already_exists")
                self.assertIn("immutable", dup_err.exception.message)
                self.assertTrue(sentinel.is_file())
                self.assertEqual(snap_dir.stat().st_ino, orig_ino)
                self.assertIn("def v := 1", (snap_dir / "UWCommons" / "Snap.lean").read_text(encoding="utf-8"))

                # Colliding with an existing base layer name also fails with 409 layer_already_exists.
                with self.assertRaises(ClientApiError) as base_err:
                    cli.promote_layer("ws-prom", name="uwc-base")
                self.assertEqual(base_err.exception.status, 409)
                self.assertEqual(base_err.exception.code, "layer_already_exists")

                # Pre-existing directory on disk under promoted-layers must never be deleted either.
                preexisting = work_root / "promoted-layers" / "preexisting-dir"
                preexisting.mkdir(parents=True)
                marker = preexisting / "keep.txt"
                marker.write_text("keep", encoding="utf-8")
                with self.assertRaises(ClientApiError) as disk_err:
                    cli.promote_layer("ws-prom", name="preexisting-dir")
                self.assertEqual(disk_err.exception.status, 409)
                self.assertEqual(disk_err.exception.code, "layer_already_exists")
                self.assertTrue(marker.is_file())
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_moving_layer_aliases_isolate_active_workspaces_and_route_new_requests(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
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
                max_lsp_sessions=3,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                self.assertEqual(cli.list_layer_aliases(), [])

                # Build two distinct promoted snapshots: cfsg-v1 and cfsg-v2.
                proj = root / "proj"
                (proj / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (proj / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (proj / "UWCommons" / "Snap.lean").write_text("module\ndef ver := 1\n", encoding="utf-8")
                self.assertTrue(cli.sync("ws-builder", proj, toolchain="v4.36.0", base_layer="uwc-base")["applied"])
                ws_builder_dir = work_root / "workspaces" / "ws-builder"
                v1_olean = ws_builder_dir / ".lake" / "build" / "lib" / "lean" / "UWCommons" / "V1.olean"
                v1_olean.parent.mkdir(parents=True, exist_ok=True)
                v1_olean.write_bytes(b"v1-artifact")
                cli.promote_layer("ws-builder", name="cfsg-v1")

                (proj / "UWCommons" / "Snap.lean").write_text("module\ndef ver := 2\n", encoding="utf-8")
                self.assertTrue(cli.sync("ws-builder", proj, toolchain="v4.36.0", base_layer="uwc-base")["applied"])
                v2_olean = ws_builder_dir / ".lake" / "build" / "lib" / "lean" / "UWCommons" / "V2.olean"
                v2_olean.write_bytes(b"v2-artifact")
                cli.promote_layer("ws-builder", name="cfsg-v2")

                # Reject alias colliding with concrete layer, unknown target, or bad identifier.
                with self.assertRaises(ClientApiError) as col_err:
                    cli.set_layer_alias("cfsg-v1", "cfsg-v2")
                self.assertEqual(col_err.exception.status, 409)
                self.assertEqual(col_err.exception.code, "alias_conflicts_with_layer")

                with self.assertRaises(ClientApiError) as unk_err:
                    cli.set_layer_alias("cfsg-latest", "no-such-layer")
                self.assertEqual(unk_err.exception.status, 404)
                self.assertEqual(unk_err.exception.code, "unknown_layer")

                with self.assertRaises(ClientApiError) as bad_err:
                    cli.set_layer_alias("bad alias!", "cfsg-v1")
                self.assertEqual(bad_err.exception.status, 400)

                # Set cfsg-latest -> cfsg-v1.
                set1 = cli.set_layer_alias("cfsg-latest", "cfsg-v1")
                self.assertEqual(set1, {"ok": True, "alias": "cfsg-latest", "layer": "cfsg-v1", "toolchain": "v4.36.0"})
                self.assertEqual(
                    cli.list_layer_aliases(),
                    [{"alias": "cfsg-latest", "layer": "cfsg-v1", "toolchain": "v4.36.0"}],
                )

                # Promoting a concrete layer with an active alias name is rejected.
                with self.assertRaises(ClientApiError) as prom_alias_err:
                    cli.promote_layer("ws-builder", name="cfsg-latest")
                self.assertEqual(prom_alias_err.exception.status, 409)
                self.assertEqual(prom_alias_err.exception.code, "alias_conflicts_with_layer")

                # Active workspace created via alias resolves and pins to immutable cfsg-v1.
                self.assertTrue(cli.sync("ws-v1-worker", proj, toolchain="v4.36.0", base_layer="cfsg-latest")["applied"])
                ws_map = {w["workspace_id"]: w for w in cli.list_workspaces()}
                self.assertEqual(ws_map["ws-v1-worker"]["base_layer"], "cfsg-v1")
                self.assertTrue(
                    (work_root / "workspaces" / "ws-v1-worker" / ".lake/build/lib/lean/UWCommons/V1.olean").is_file()
                )
                self.assertFalse(
                    (work_root / "workspaces" / "ws-v1-worker" / ".lake/build/lib/lean/UWCommons/V2.olean").exists()
                )
                eph1 = cli.ephemeral_check("cfsg-latest", "theorem ok : True := trivial\n")
                self.assertEqual(eph1["base_layer"], "cfsg-v1")

                # Move alias cfsg-latest -> cfsg-v2.
                set2 = cli.set_layer_alias("cfsg-latest", "cfsg-v2", toolchain="v4.36.0")
                self.assertEqual(set2["layer"], "cfsg-v2")

                # Existing workspace pinned to cfsg-v1 stays completely untouched!
                ws_map2 = {w["workspace_id"]: w for w in cli.list_workspaces()}
                self.assertEqual(ws_map2["ws-v1-worker"]["base_layer"], "cfsg-v1")
                self.assertTrue(cli.check("ws-v1-worker", ["UWCommons/Snap.lean"])["ok"])
                self.assertTrue(
                    (work_root / "workspaces" / "ws-v1-worker" / ".lake/build/lib/lean/UWCommons/V1.olean").is_file()
                )

                # New workspace and ephemeral requests via cfsg-latest land on cfsg-v2!
                self.assertTrue(cli.sync("ws-v2-worker", proj, toolchain="v4.36.0", base_layer="cfsg-latest")["applied"])
                ws_map3 = {w["workspace_id"]: w for w in cli.list_workspaces()}
                self.assertEqual(ws_map3["ws-v2-worker"]["base_layer"], "cfsg-v2")
                self.assertTrue(
                    (work_root / "workspaces" / "ws-v2-worker" / ".lake/build/lib/lean/UWCommons/V2.olean").is_file()
                )
                eph2 = cli.ephemeral_check("cfsg-latest", "theorem ok2 : True := trivial\n")
                self.assertEqual(eph2["base_layer"], "cfsg-v2")
                goal2 = cli.ephemeral_goal("cfsg-latest", "theorem ok2 : True := trivial\n", 1, 1)
                self.assertEqual(goal2["base_layer"], "cfsg-v2")

                # CLI alias commands work end-to-end.
                out_buf = io.StringIO()
                with contextlib.redirect_stdout(out_buf):
                    rc_list = cli_main(["work", "layer-aliases", "--socket", str(sock)])
                self.assertEqual(rc_list, 0)
                self.assertEqual(json.loads(out_buf.getvalue())["aliases"][0]["layer"], "cfsg-v2")

                out_buf2 = io.StringIO()
                with contextlib.redirect_stdout(out_buf2):
                    rc_set = cli_main(
                        ["work", "set-layer-alias", "--socket", str(sock), "--json", "cfsg-stable", "cfsg-v1"]
                    )
                self.assertEqual(rc_set, 0)
                self.assertEqual(json.loads(out_buf2.getvalue())["layer"], "cfsg-v1")

                # Delete aliases (including via CLI).
                out_del_alias = io.StringIO()
                with contextlib.redirect_stdout(out_del_alias):
                    rc_da = cli_main(
                        ["work", "delete-layer-alias", "--socket", str(sock), "--json", "cfsg-stable"]
                    )
                self.assertEqual(rc_da, 0)
                self.assertEqual(json.loads(out_del_alias.getvalue()), {"ok": True, "deleted": "cfsg-stable"})
                self.assertEqual(cli.delete_layer_alias("cfsg-latest"), {"ok": True, "deleted": "cfsg-latest"})
                self.assertEqual(cli.list_layer_aliases(), [])
                with self.assertRaises(ClientApiError) as del_missing:
                    cli.delete_layer_alias("cfsg-latest")
                self.assertEqual(del_missing.exception.status, 404)
                self.assertEqual(del_missing.exception.code, "unknown_layer_alias")
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_delete_layer_refcounting_and_max_promoted_layers_lru_gc(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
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
                max_promoted_layers=2,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                proj = root / "proj"
                (proj / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (proj / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (proj / "UWCommons" / "M.lean").write_text("module\ndef m := 1\n", encoding="utf-8")
                self.assertTrue(cli.sync("ws-src", proj, toolchain="v4.36.0", base_layer="uwc-base")["applied"])

                # 1. Refuses deleting trusted base layer with 403 and unknown layer with 404.
                with self.assertRaises(ClientApiError) as base_del:
                    cli.delete_layer("uwc-base")
                self.assertEqual(base_del.exception.status, 403)
                self.assertEqual(base_del.exception.code, "cannot_delete_base_layer")

                with self.assertRaises(ClientApiError) as unk_del:
                    cli.delete_layer("does-not-exist")
                self.assertEqual(unk_del.exception.status, 404)
                self.assertEqual(unk_del.exception.code, "unknown_layer")

                # 2. Refcount enforcement: workspace ref, alias ref, and derived-layer dependency ref.
                cli.promote_layer("ws-src", name="p1")
                self.assertTrue(cli.sync("ws-hold", proj, toolchain="v4.36.0", base_layer="p1")["applied"])
                cli.set_layer_alias("active-alias", "p1")

                with self.assertRaises(ClientApiError) as in_use_both:
                    cli.delete_layer("p1")
                self.assertEqual(in_use_both.exception.status, 409)
                self.assertEqual(in_use_both.exception.code, "layer_in_use")
                self.assertIn("ws-hold", in_use_both.exception.details["workspaces"])
                self.assertIn("active-alias", in_use_both.exception.details["aliases"])

                cli.delete_workspace("ws-hold")
                with self.assertRaises(ClientApiError) as in_use_alias:
                    cli.delete_layer("p1")
                self.assertEqual(in_use_alias.exception.status, 409)
                self.assertEqual(in_use_alias.exception.code, "layer_in_use")

                # Add a derived layer whose parent_layer points directly to p1.
                child_dir = work_root / "promoted-layers" / "p1-child"
                child_dir.mkdir(parents=True)
                srv.engine.register_layer(
                    UntrustedDerivedLayer(
                        name="p1-child",
                        toolchain="v4.36.0",
                        path=child_dir,
                        parent_layer=("v4.36.0", "p1"),
                    )
                )
                cli.delete_layer_alias("active-alias")
                with self.assertRaises(ClientApiError) as in_use_child:
                    cli.delete_layer("p1")
                self.assertEqual(in_use_child.exception.status, 409)
                self.assertEqual(in_use_child.exception.code, "layer_in_use")
                self.assertIn("p1-child", in_use_child.exception.details["derived_layers"])

                # Once dependent child is deleted, p1 can be deleted cleanly (including via CLI).
                self.assertEqual(cli.delete_layer("p1-child", toolchain="v4.36.0")["deleted"], "p1-child")
                self.assertFalse(child_dir.exists())
                out_dl = io.StringIO()
                with contextlib.redirect_stdout(out_dl):
                    rc_dl = cli_main(["work", "delete-layer", "--socket", str(sock), "--json", "p1"])
                self.assertEqual(rc_dl, 0)
                self.assertEqual(json.loads(out_dl.getvalue())["deleted"], "p1")
                self.assertFalse((work_root / "promoted-layers" / "p1").exists())
                self.assertNotIn("p1", {r["name"] for r in cli.layers()})

                # 3. Automatic LRU GC above max_promoted_layers=2, never evicting referenced layers.
                cli.promote_layer("ws-src", name="lru-1")
                time.sleep(0.01)
                cli.promote_layer("ws-src", name="lru-2")
                time.sleep(0.01)
                cli.promote_layer("ws-src", name="lru-3")
                names = {r["name"] for r in cli.layers()}
                self.assertNotIn("lru-1", names)
                self.assertFalse((work_root / "promoted-layers" / "lru-1").exists())
                self.assertIn("lru-2", names)
                self.assertIn("lru-3", names)

                # Pin lru-2 via workspace and lru-3 via alias; promoting lru-4 must NOT evict them.
                self.assertTrue(cli.sync("ws-pin-2", proj, toolchain="v4.36.0", base_layer="lru-2")["applied"])
                cli.set_layer_alias("pin-3", "lru-3")
                time.sleep(0.01)
                cli.promote_layer("ws-src", name="lru-4")
                names2 = {r["name"] for r in cli.layers()}
                self.assertTrue({"lru-2", "lru-3", "lru-4"}.issubset(names2))

                # Promoting lru-5 evicts unreferenced lru-4 while preserving pinned lru-2 and lru-3.
                time.sleep(0.01)
                cli.promote_layer("ws-src", name="lru-5")
                names3 = {r["name"] for r in cli.layers()}
                self.assertNotIn("lru-4", names3)
                self.assertFalse((work_root / "promoted-layers" / "lru-4").exists())
                self.assertTrue({"lru-2", "lru-3", "lru-5"}.issubset(names3))

                # Releasing workspace and alias allows watchdog / GC to trim back to max_promoted_layers=2.
                cli.delete_workspace("ws-pin-2")
                cli.delete_layer_alias("pin-3")
                srv.engine.run_watchdog_tick()
                promoted_remaining = [
                    r["name"] for r in cli.layers() if r.get("layer_kind") == "untrusted_derived"
                ]
                self.assertEqual(len(promoted_remaining), 2)
                self.assertIn("lru-5", promoted_remaining)
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_cow_workspace_fork_isolates_edits_and_shares_artifacts(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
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
                max_lsp_sessions=3,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                proj = root / "proj"
                (proj / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (proj / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (proj / "UWCommons" / "Work.lean").write_text("module\ntheorem ok : True := trivial\n", encoding="utf-8")

                s1 = cli.sync("ws-src", proj, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertTrue(s1["applied"])
                src_dir = work_root / "workspaces" / "ws-src"
                src_olean = src_dir / ".lake" / "build" / "lib" / "lean" / "UWCommons" / "Work.olean"
                src_olean.parent.mkdir(parents=True, exist_ok=True)
                src_olean.write_bytes(b"compiled-work-olean")

                # Fork ws-src -> ws-fork.
                fork_res = cli.fork_workspace("ws-src", "ws-fork")
                self.assertTrue(fork_res["ok"])
                self.assertEqual(fork_res["source_workspace_id"], "ws-src")
                self.assertEqual(fork_res["workspace_id"], "ws-fork")
                self.assertEqual(fork_res["workspace"]["base_layer"], "uwc-base")
                self.assertEqual(fork_res["workspace"]["manifest_sha256"], s1["manifest_sha256"])

                fork_dir = work_root / "workspaces" / "ws-fork"
                fork_olean = fork_dir / ".lake" / "build" / "lib" / "lean" / "UWCommons" / "Work.olean"
                self.assertTrue(fork_olean.is_file())
                self.assertEqual(fork_olean.read_bytes(), b"compiled-work-olean")
                self.assertTrue((fork_dir / ".lake" / "packages").is_symlink())
                self.assertEqual(
                    (fork_dir / ".lake" / "packages").resolve(),
                    (src_dir / ".lake" / "packages").resolve(),
                )

                # Reject duplicate target ID and missing source ID.
                with self.assertRaises(ClientApiError) as exists_err:
                    cli.fork_workspace("ws-src", "ws-fork")
                self.assertEqual(exists_err.exception.status, 409)
                self.assertEqual(exists_err.exception.code, "workspace_exists")

                with self.assertRaises(ClientApiError) as missing_err:
                    cli.fork_workspace("ws-missing", "ws-fork-2")
                self.assertEqual(missing_err.exception.status, 404)
                self.assertEqual(missing_err.exception.code, "workspace_not_found")

                # Mutating fork does NOT touch source, and mutating source does NOT touch fork.
                proj_fork = root / "proj-fork"
                (proj_fork / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (proj_fork / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (proj_fork / "UWCommons" / "Work.lean").write_text(
                    "module\ntheorem ok_fork : True := trivial\n", encoding="utf-8"
                )
                self.assertTrue(cli.sync("ws-fork", proj_fork, toolchain="v4.36.0", base_layer="uwc-base")["applied"])
                fork_olean.write_bytes(b"fork-modified-olean")

                self.assertIn("theorem ok :", (src_dir / "UWCommons" / "Work.lean").read_text(encoding="utf-8"))
                self.assertEqual(src_olean.read_bytes(), b"compiled-work-olean")
                self.assertIn("theorem ok_fork :", (fork_dir / "UWCommons" / "Work.lean").read_text(encoding="utf-8"))

                # Independent checks succeed on both source and fork.
                self.assertTrue(cli.check("ws-src", ["UWCommons/Work.lean"])["ok"])
                self.assertTrue(cli.check("ws-fork", ["UWCommons/Work.lean"])["ok"])

                # CLI `work fork` works end-to-end.
                out_buf = io.StringIO()
                with contextlib.redirect_stdout(out_buf):
                    rc_fork = cli_main(
                        ["work", "fork", "--socket", str(sock), "--workspace", "ws-src", "--json", "ws-fork-cli"]
                    )
                self.assertEqual(rc_fork, 0)
                self.assertEqual(json.loads(out_buf.getvalue())["workspace_id"], "ws-fork-cli")

                # Forking a workspace on a promoted layer shares its immutable layer and preserves refcounting.
                cli.promote_layer("ws-src", name="prom-fork-base")
                self.assertTrue(
                    cli.sync("ws-prom-src", proj, toolchain="v4.36.0", base_layer="prom-fork-base")["applied"]
                )
                prom_fork = cli.fork_workspace("ws-prom-src", "ws-prom-child")
                self.assertEqual(prom_fork["workspace"]["base_layer"], "prom-fork-base")
                with self.assertRaises(ClientApiError) as ref_err:
                    cli.delete_layer("prom-fork-base")
                self.assertEqual(ref_err.exception.status, 409)
                self.assertEqual(ref_err.exception.code, "layer_in_use")
                self.assertEqual(
                    sorted(ref_err.exception.details["workspaces"]),
                    ["ws-prom-child", "ws-prom-src"],
                )
                cli.delete_workspace("ws-prom-src")
                with self.assertRaises(ClientApiError) as ref_err2:
                    cli.delete_layer("prom-fork-base")
                self.assertEqual(ref_err2.exception.status, 409)
                self.assertEqual(ref_err2.exception.details["workspaces"], ["ws-prom-child"])
                cli.delete_workspace("ws-prom-child")
                self.assertEqual(cli.delete_layer("prom-fork-base")["deleted"], "prom-fork-base")

                # Forking is rejected while draining.
                cli.drain()
                with self.assertRaises(ClientApiError) as drain_err:
                    cli.fork_workspace("ws-src", "ws-after-drain")
                self.assertEqual(drain_err.exception.status, 503)
                self.assertEqual(drain_err.exception.code, "backend_draining")
            finally:
                srv.close()
                t.join(timeout=5.0)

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
                    "--max-promoted-layers",
                    "4",
                    "--blob-ttl",
                    "3600",
                    "--max-blob-store-gb",
                    "2.5",
                ]
            )
            self.assertEqual(ns.max_promoted_layers, 4)
            self.assertEqual(ns.blob_ttl, 3600.0)
            self.assertEqual(ns.max_blob_store_gb, 2.5)

            # ServerConfig rejects invalid GC bounds.
            for bad_kwargs in (
                {"max_promoted_layers": 0},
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
                orig_apply = srv.engine._apply_workspace_mutations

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

                with mock.patch.object(srv.engine, "_apply_workspace_mutations", side_effect=_interleaved_apply):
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

    def test_delete_layer_and_lru_gc_auto_reap_idle_ephemeral_workspaces(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            work_root = root / "srv-eph-gc"
            sock = work_root / "api.sock"

            cfg = ServerConfig(
                work_root=work_root,
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp-eph.jsonl")),
                cpus=(0, 1),
                max_lsp_sessions=3,
                max_promoted_layers=1,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                proj = root / "proj"
                (proj / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (proj / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (proj / "UWCommons" / "M.lean").write_text("module\ndef m := 1\n", encoding="utf-8")
                self.assertTrue(cli.sync("ws-src", proj, toolchain="v4.36.0", base_layer="uwc-base")["applied"])

                # 1. Promote p-eph-1 and run ephemeral_check -> creates an ephemeral-* workspace.
                cli.promote_layer("ws-src", name="p-eph-1")
                self.assertTrue(cli.ephemeral_check("p-eph-1", "theorem ok : True := trivial\n")["ok"])
                eph_ws_id = "ephemeral-p-eph-1-v4_36_0-0"
                self.assertIn(eph_ws_id, {w["workspace_id"] for w in cli.list_workspaces()})
                self.assertTrue((work_root / "workspaces" / eph_ws_id).is_dir())

                # 2. While an ephemeral slot is BUSY in flight, DELETE /v1/layers/p-eph-1 MUST fail with 409!
                entered_eph = threading.Event()
                release_eph = threading.Event()
                orig_prepare = srv.engine._prepare_ephemeral_file

                def _blocking_prepare(*args: Any, **kwargs: Any) -> str:
                    entered_eph.set()
                    self.assertTrue(release_eph.wait(timeout=5.0))
                    return orig_prepare(*args, **kwargs)

                eph_result: dict[str, Any] = {}

                def _run_busy_eph() -> None:
                    eph_result["res"] = cli.ephemeral_check("p-eph-1", "theorem busy : True := trivial\n")

                with mock.patch.object(srv.engine, "_prepare_ephemeral_file", side_effect=_blocking_prepare):
                    eph_thread = threading.Thread(target=_run_busy_eph, daemon=True)
                    eph_thread.start()
                    self.assertTrue(entered_eph.wait(timeout=5.0))

                    with self.assertRaises(ClientApiError) as busy_del:
                        cli.delete_layer("p-eph-1")
                    self.assertEqual(busy_del.exception.status, 409)
                    self.assertEqual(busy_del.exception.code, "layer_in_use")
                    self.assertIn(eph_ws_id, busy_del.exception.details["workspaces"])

                    release_eph.set()
                    eph_thread.join(timeout=5.0)

                self.assertTrue(eph_result["res"]["ok"])

                # 3. A real user workspace alongside an idle ephemeral slot MUST still block DELETE with 409.
                self.assertTrue(cli.sync("ws-real", proj, toolchain="v4.36.0", base_layer="p-eph-1")["applied"])
                with self.assertRaises(ClientApiError) as real_del:
                    cli.delete_layer("p-eph-1")
                self.assertEqual(real_del.exception.status, 409)
                self.assertEqual(real_del.exception.code, "layer_in_use")
                self.assertEqual(real_del.exception.details["workspaces"], ["ws-real"])
                cli.delete_workspace("ws-real")

                # 4. Now only the IDLE ephemeral workspace remains -> DELETE auto-reaps it and succeeds!
                self.assertIn(eph_ws_id, {w["workspace_id"] for w in cli.list_workspaces()})
                del_res = cli.delete_layer("p-eph-1")
                self.assertEqual(del_res["deleted"], "p-eph-1")
                self.assertNotIn("p-eph-1", {r["name"] for r in cli.layers()})
                self.assertNotIn(eph_ws_id, {w["workspace_id"] for w in cli.list_workspaces()})
                self.assertFalse((work_root / "workspaces" / eph_ws_id).exists())
                self.assertFalse((work_root / "promoted-layers" / "p-eph-1").exists())

                # 5. max_promoted_layers=1 LRU GC auto-reaps idle ephemeral slots on the evicted layer.
                cli.promote_layer("ws-src", name="p-lru-1")
                self.assertTrue(cli.ephemeral_check("p-lru-1", "theorem lru1 : True := trivial\n")["ok"])
                lru1_eph_ws = "ephemeral-p-lru-1-v4_36_0-0"
                self.assertIn(lru1_eph_ws, {w["workspace_id"] for w in cli.list_workspaces()})

                time.sleep(0.01)
                cli.promote_layer("ws-src", name="p-lru-2")
                self.assertNotIn("p-lru-1", {r["name"] for r in cli.layers()})
                self.assertNotIn(lru1_eph_ws, {w["workspace_id"] for w in cli.list_workspaces()})
                self.assertFalse((work_root / "workspaces" / lru1_eph_ws).exists())
                self.assertFalse((work_root / "promoted-layers" / "p-lru-1").exists())
                self.assertIn("p-lru-2", {r["name"] for r in cli.layers()})

                # 6. While an ephemeral check is BUSY on p-lru-2, promoting p-lru-3 does NOT evict p-lru-2;
                # once it finishes, watchdog auto-reaps its idle ephemeral slot and evicts p-lru-2!
                entered_eph2 = threading.Event()
                release_eph2 = threading.Event()

                def _blocking_prepare2(*args: Any, **kwargs: Any) -> str:
                    entered_eph2.set()
                    self.assertTrue(release_eph2.wait(timeout=5.0))
                    return orig_prepare(*args, **kwargs)

                eph_result2: dict[str, Any] = {}

                def _run_busy_eph2() -> None:
                    eph_result2["res"] = cli.ephemeral_check("p-lru-2", "theorem busy2 : True := trivial\n")

                with mock.patch.object(srv.engine, "_prepare_ephemeral_file", side_effect=_blocking_prepare2):
                    eph_thread2 = threading.Thread(target=_run_busy_eph2, daemon=True)
                    eph_thread2.start()
                    self.assertTrue(entered_eph2.wait(timeout=5.0))

                    time.sleep(0.01)
                    cli.promote_layer("ws-src", name="p-lru-3")
                    self.assertIn("p-lru-2", {r["name"] for r in cli.layers()})
                    self.assertIn("p-lru-3", {r["name"] for r in cli.layers()})

                    release_eph2.set()
                    eph_thread2.join(timeout=5.0)

                self.assertTrue(eph_result2["res"]["ok"])
                srv.engine.run_watchdog_tick()
                self.assertNotIn("p-lru-2", {r["name"] for r in cli.layers()})
                self.assertNotIn("ephemeral-p-lru-2-v4_36_0-0", {w["workspace_id"] for w in cli.list_workspaces()})
                self.assertIn("p-lru-3", {r["name"] for r in cli.layers()})
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_work_client_alias_pinning_survives_alias_move_and_auto_selects_aliases(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            work_root = root / "srv-wc-alias"
            sock = work_root / "api.sock"

            cfg = ServerConfig(
                work_root=work_root,
                socket_path=sock,
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp-wc.jsonl")),
                cpus=(0, 1),
                max_lsp_sessions=3,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)

                def _make_checkout(dirname: str, body: str) -> Path:
                    co = root / dirname
                    (co / "UWCommons").mkdir(parents=True)
                    (co / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
                    (co / "lakefile.toml").write_text('name = "cfsg"\n', encoding="utf-8")
                    (co / "lake-manifest.json").write_text(
                        (layer_dir / "lake-manifest.json").read_text(encoding="utf-8"), encoding="utf-8"
                    )
                    (co / "UWCommons" / "Snap.lean").write_text(body, encoding="utf-8")
                    return co

                builder_co = _make_checkout("builder", "module\ndef ver := 1\n")
                self.assertTrue(
                    cli.sync(
                        "ws-builder",
                        builder_co,
                        toolchain="v4.36.0",
                        base_layer="uwc-base",
                        allow_metadata_overlay=True,
                    )["applied"]
                )
                ws_bdir = work_root / "workspaces" / "ws-builder"
                v1_olean = ws_bdir / ".lake" / "build" / "lib" / "lean" / "UWCommons" / "V1.olean"
                v1_olean.parent.mkdir(parents=True, exist_ok=True)
                v1_olean.write_bytes(b"v1")
                cli.promote_layer("ws-builder", name="cfsg-v1")

                (builder_co / "UWCommons" / "Snap.lean").write_text("module\ndef ver := 2\n", encoding="utf-8")
                self.assertTrue(
                    cli.sync(
                        "ws-builder",
                        builder_co,
                        toolchain="v4.36.0",
                        base_layer="uwc-base",
                        allow_metadata_overlay=True,
                    )["applied"]
                )
                v2_olean = ws_bdir / ".lake" / "build" / "lib" / "lean" / "UWCommons" / "V2.olean"
                v2_olean.write_bytes(b"v2")
                cli.promote_layer("ws-builder", name="cfsg-v2")

                # Point alias cfsg-current -> cfsg-v1.
                cli.set_layer_alias("cfsg-current", "cfsg-v1")

                # 1. WorkClient.discover resolves cfsg-current ONCE to concrete snapshot cfsg-v1
                #    and inherits allow_metadata_overlay=True from cfsg-v1.
                co1 = _make_checkout("co1", "module\ntheorem one : True := trivial\n")
                wc1 = WorkClient.discover(cli, project_dir=co1, workspace_id="ws-wc1", base_layer="cfsg-current")
                self.assertEqual(wc1.context.base_layer, "cfsg-v1")
                self.assertTrue(wc1.context.allow_metadata_overlay)
                self.assertTrue(wc1.sync()["applied"])
                self.assertTrue(
                    (work_root / "workspaces" / "ws-wc1" / ".lake/build/lib/lean/UWCommons/V1.olean").is_file()
                )
                self.assertFalse(
                    (work_root / "workspaces" / "ws-wc1" / ".lake/build/lib/lean/UWCommons/V2.olean").exists()
                )

                # 2. Move cfsg-current -> cfsg-v2.
                cli.set_layer_alias("cfsg-current", "cfsg-v2")

                # 3. Active wc1 keeps syncing and checking cleanly on cfsg-v1 without 409!
                (co1 / "UWCommons" / "Snap.lean").write_text("module\ntheorem one_updated : True := trivial\n", encoding="utf-8")
                sync_after_move = wc1.sync()
                self.assertTrue(sync_after_move["applied"])
                self.assertTrue(wc1.check(["UWCommons/Snap.lean"])["ok"])
                ws_info = {w["workspace_id"]: w for w in cli.list_workspaces()}
                self.assertEqual(ws_info["ws-wc1"]["base_layer"], "cfsg-v1")

                # 4. Fresh WorkClient.discover(..., base_layer="cfsg-current") lands on cfsg-v2!
                co2 = _make_checkout("co2", "module\ntheorem two : True := trivial\n")
                wc2 = WorkClient.discover(cli, project_dir=co2, workspace_id="ws-wc2", base_layer="cfsg-current")
                self.assertEqual(wc2.context.base_layer, "cfsg-v2")
                self.assertTrue(wc2.context.allow_metadata_overlay)
                self.assertTrue(wc2.sync()["applied"])
                self.assertTrue(wc2.check(["UWCommons/Snap.lean"])["ok"])
                self.assertTrue(
                    (work_root / "workspaces" / "ws-wc2" / ".lake/build/lib/lean/UWCommons/V2.olean").is_file()
                )

                # 5. LEAN_KLONE_LAYER env var and auto-discovery both resolve aliases to concrete snapshots.
                self.assertEqual(
                    select_base_layer(cli, co2, "v4.36.0", env={"LEAN_KLONE_LAYER": "cfsg-current"}),
                    "cfsg-v2",
                )
                # Auto-selection with multiple cfsg-* snapshots uses alias cfsg-current -> cfsg-v2 cleanly!
                self.assertEqual(select_base_layer(cli, co2, "v4.36.0"), "cfsg-v2")
            finally:
                srv.close()
                t.join(timeout=5.0)


if __name__ == "__main__":
    unittest.main()
