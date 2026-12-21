"""Targeted regression tests for PR #9 review hardening:
- Sync preflight & partial-write dirty invalidation (no stale digest on failed apply)
- Overlay metadata deletion policy (no silent ignore)
- Unified fail-closed archive extraction across .tar.gz and .tar.zst (links, chained links, FIFOs)
- Lossless delta trace recording & replay_trace.py round-trip
- Lexical ambient env scrubbing (LAKE_CONFIG / LAKE_ARTIFACT_CACHE)
- cancel_build terminal-state deadlock fix
- Delete/recreate tombstone & in-flight LSP spawn eviction
- Within-package mixed artifact_mode & strict malformed metadata rejection
"""

from __future__ import annotations

import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import unittest
from unittest import mock

from lean_klone.client import ClientApiError, CompileServerClient
from lean_klone.custodian import _LspPool, WorkspaceCustodian
from lean_klone.http_api import CompileHttpServer
from lean_klone.packs import extract_archive_portable
import lean_klone.server as server_mod
from lean_klone.server import ServerConfig
from lean_klone.store import (
    ApiError,
    TrustedBaseLayer,
    UpstreamMaterializer,
    detect_layer_artifact_mode,
    validate_hermetic_project_closure,
)
from lean_klone.validation import ValidationError

from tests.test_architecture_refactor import _make_fake_toolchain, _make_layer
from tests.test_server import FAKE_SERVER_LSP

REPO_ROOT = Path(__file__).resolve().parents[1]


def _load_replay_module():
    spec = importlib.util.spec_from_file_location("replay_trace", REPO_ROOT / "scripts" / "replay_trace.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["replay_trace"] = mod
    spec.loader.exec_module(mod)
    return mod


class TestSyncTransactionsAndOverlayPolicy(unittest.TestCase):
    def _start_server(
        self,
        root: Path,
        *,
        allow_overlay: bool = False,
        trace_jsonl: Path | None = None,
        trace_blob_dir: Path | None = None,
    ) -> tuple[CompileHttpServer, threading.Thread, CompileServerClient, Path]:
        tc = _make_fake_toolchain(root / "tc")
        base_dir = _make_layer(root / "layers" / "base")
        fake_lsp = root / "fake_lsp.py"
        fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
        sock = root / "srv" / "server.sock"
        cfg = ServerConfig(
            work_root=root / "srv",
            socket_path=sock,
            layers=(TrustedBaseLayer(name="base", toolchain="v4.36.0", path=base_dir, allow_metadata_overlay=allow_overlay),),
            toolchains={"v4.36.0": tc},
            isolated=False,
            lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.log")),
            build_slots=1,
            max_lsp_sessions=2,
            trace_jsonl=trace_jsonl,
            trace_blob_dir=trace_blob_dir,
        )
        srv = CompileHttpServer(cfg)
        t = threading.Thread(target=srv.serve_forever, daemon=True)
        t.start()
        return srv, t, CompileServerClient(socket_path=sock), base_dir

    def test_keep_dir_conflict_preflight_and_partial_io_failure_invalidates_digest(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            srv, t, cli, base_dir = self._start_server(root)
            try:
                proj = root / "proj"
                proj.mkdir()
                for m in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (proj / m).write_bytes((base_dir / m).read_bytes())
                (proj / "A.lean").write_text("def a := 1\n", encoding="utf-8")
                (proj / "B.lean").write_text("def b := 2\n", encoding="utf-8")
                (proj / "C.lean").write_text("def c := 3\n", encoding="utf-8")

                s1 = cli.sync("ws-tx", proj, toolchain="v4.36.0", base_layer="base")
                self.assertTrue(s1["applied"])
                ws_dir = root / "srv" / "workspaces" / "ws-tx"

                # 1. keep_dirs colliding with file B.lean fails preflight BEFORE touching A.lean on disk!
                (proj / "A.lean").write_text("def a := 999\n", encoding="utf-8")
                with self.assertRaises(ClientApiError) as kd_err:
                    cli.sync_manifest(
                        "ws-tx",
                        toolchain="v4.36.0",
                        base_layer="base",
                        manifest={
                            "A.lean": server_mod.sha256_bytes(b"def a := 999\n"),
                            "B.lean": server_mod.sha256_bytes(b"def b := 2\n"),
                            "C.lean": server_mod.sha256_bytes(b"def c := 3\n"),
                        },
                        blob_lookup=lambda sha: b"def a := 999\n",
                        keep_dirs=["B.lean"],
                    )
                self.assertEqual(kd_err.exception.status, 400)
                self.assertEqual(kd_err.exception.code, "invalid_path")
                # A.lean on disk was NOT mutated by the rejected sync!
                self.assertEqual((ws_dir / "A.lean").read_text(encoding="utf-8"), "def a := 1\n")

                # 2. Inject an I/O error on the 2nd write during a multi-file delta apply.
                (proj / "A.lean").write_text("def a := 100\n", encoding="utf-8")
                (proj / "C.lean").write_text("def c := 300\n", encoding="utf-8")
                orig_replace = server_mod.replace_file
                call_count = {"n": 0}

                def _flaky_replace(src: Path, dst: Path) -> None:
                    call_count["n"] += 1
                    if call_count["n"] == 2:
                        raise OSError("simulated ENOSPC on 2nd write")
                    orig_replace(src, dst)

                with mock.patch.object(server_mod, "replace_file", side_effect=_flaky_replace):
                    with self.assertRaises(ClientApiError) as io_err:
                        cli.sync("ws-tx", proj, toolchain="v4.36.0", base_layer="base")
                    self.assertEqual(io_err.exception.status, 500)

                # Workspace MUST be marked dirty; check refuses to run on half-written tree.
                self.assertTrue(srv.engine._workspaces["ws-tx"].dirty)
                with self.assertRaises(ClientApiError) as dirty_chk:
                    cli.check("ws-tx", ["A.lean"])
                self.assertEqual(dirty_chk.exception.status, 409)
                self.assertEqual(dirty_chk.exception.code, "workspace_dirty")

                # Reverting A.lean & C.lean locally: client tries delta -> server rejects with 409
                # manifest_base_mismatch (because dirty!) -> client automatically falls back to full sync,
                # which re-hashes disk and repairs A.lean back to `def a := 1`!
                (proj / "A.lean").write_text("def a := 1\n", encoding="utf-8")
                (proj / "C.lean").write_text("def c := 3\n", encoding="utf-8")
                repaired = cli.sync("ws-tx", proj, toolchain="v4.36.0", base_layer="base")
                self.assertTrue(repaired["applied"])
                self.assertFalse(repaired["delta_applied"])
                self.assertFalse(srv.engine._workspaces["ws-tx"].dirty)
                self.assertEqual((ws_dir / "A.lean").read_text(encoding="utf-8"), "def a := 1\n")
                self.assertEqual((ws_dir / "C.lean").read_text(encoding="utf-8"), "def c := 3\n")
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_overlay_metadata_deletion_rejected_while_lakefile_swap_succeeds(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            srv, t, cli, base_dir = self._start_server(root, allow_overlay=True)
            try:
                proj = root / "proj"
                proj.mkdir()
                for m in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (proj / m).write_bytes((base_dir / m).read_bytes())
                (proj / "A.lean").write_text("def a := 1\n", encoding="utf-8")
                cli.sync("ws-ov", proj, toolchain="v4.36.0", base_layer="base", allow_metadata_overlay=True)

                # Deleting lake-manifest.json must fail 409 (NEVER silently return applied=True!).
                (proj / "lake-manifest.json").unlink()
                with self.assertRaises(ClientApiError) as mf_del:
                    cli.sync("ws-ov", proj, toolchain="v4.36.0", base_layer="base", allow_metadata_overlay=True)
                self.assertEqual(mf_del.exception.status, 409)
                self.assertEqual(mf_del.exception.code, "metadata_change_requires_layer_rebuild")
                (proj / "lake-manifest.json").write_bytes((base_dir / "lake-manifest.json").read_bytes())

                # Deleting the sole lakefile.toml must fail 409.
                (proj / "lakefile.toml").unlink()
                with self.assertRaises(ClientApiError) as lf_del:
                    cli.sync("ws-ov", proj, toolchain="v4.36.0", base_layer="base", allow_metadata_overlay=True)
                self.assertEqual(lf_del.exception.status, 409)
                self.assertEqual(lf_del.exception.code, "metadata_change_requires_layer_rebuild")

                # Swapping lakefile.toml -> lakefile.lean succeeds and reports lakefile.toml deleted.
                (proj / "lakefile.lean").write_text('import Lake\nopen Lake DSL\npackage base\n', encoding="utf-8")
                swapped = cli.sync("ws-ov", proj, toolchain="v4.36.0", base_layer="base", allow_metadata_overlay=True)
                self.assertTrue(swapped["applied"])
                self.assertIn("lakefile.toml", swapped["deleted"])
                ws_dir = root / "srv" / "workspaces" / "ws-ov"
                self.assertTrue((ws_dir / "lakefile.lean").is_file())
                self.assertFalse((ws_dir / "lakefile.toml").exists())
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_delta_trace_recording_and_replay_preserves_edits_and_deletes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            trace_jsonl = root / "trace" / "trace.jsonl"
            trace_blobs = root / "trace" / "blobs"
            srv1, t1, cli1, base_dir = self._start_server(
                root / "s1", trace_jsonl=trace_jsonl, trace_blob_dir=trace_blobs
            )
            try:
                proj = root / "proj"
                proj.mkdir()
                for m in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (proj / m).write_bytes((base_dir / m).read_bytes())
                (proj / "A.lean").write_text("def a := 1\n", encoding="utf-8")
                (proj / "B.lean").write_text("def b := 2\n", encoding="utf-8")

                # 1. Initial full sync
                s1 = cli1.sync("ws-rep", proj, toolchain="v4.36.0", base_layer="base")
                self.assertFalse(s1["delta_applied"])
                # 2. Warm delta edit on A.lean
                (proj / "A.lean").write_text("def a := 42\n", encoding="utf-8")
                s2 = cli1.sync("ws-rep", proj, toolchain="v4.36.0", base_layer="base")
                self.assertTrue(s2["delta_applied"])
                # 3. Warm delta delete of B.lean + check
                (proj / "B.lean").unlink()
                s3 = cli1.sync("ws-rep", proj, toolchain="v4.36.0", base_layer="base")
                self.assertTrue(s3["delta_applied"])
                cli1.check("ws-rep", ["A.lean"])
            finally:
                srv1.close()
                t1.join(timeout=5.0)

            # Replay trace against a fresh server and verify final bytes & deletion!
            srv2, t2, cli2, _ = self._start_server(root / "s2")
            try:
                replay = _load_replay_module()
                report = replay.replay_trace(cli2, trace_jsonl, trace_blobs, scale=1, cleanup=False)
                self.assertTrue(report["ok"], f"replay errors: {report}")
                self.assertEqual(report["counts"]["sync"], 3)
                self.assertEqual(report["counts"]["check"], 1)
                ws2 = root / "s2" / "srv" / "workspaces" / "ws-rep"
                self.assertEqual((ws2 / "A.lean").read_text(encoding="utf-8"), "def a := 42\n")
                self.assertFalse((ws2 / "B.lean").exists())

                # Malformed applied sync trace missing manifest/delta must fail loudly (not silent continue).
                bad_trace = root / "bad_trace.jsonl"
                bad_trace.write_text(
                    json.dumps(
                        {
                            "t_s": 0.1,
                            "kind": "http",
                            "method": "POST",
                            "path": "/v1/workspaces/ws-bad/sync",
                            "workspace_id": "ws-bad",
                            "action": "sync",
                            "status": 200,
                            "ok": True,
                            "meta": {"toolchain": "v4.36.0", "base_layer": "base", "delta_applied": True},
                        }
                    )
                    + "\n",
                    encoding="utf-8",
                )
                bad_rep = replay.replay_trace(cli2, bad_trace, trace_blobs, scale=1, cleanup=False)
                self.assertFalse(bad_rep["ok"])
                self.assertTrue(bad_rep["unexpected_errors"])
            finally:
                srv2.close()
                t2.join(timeout=5.0)


class TestArchiveSecurityStageLocksAndStrictParsing(unittest.TestCase):
    def _build_malicious_tar(self, path: Path, *, mode: str, kind: str) -> None:
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w:gz" if mode == "gz" else "w") as tf:
            # Put a valid file first to verify zero partial writes on subsequent rejection!
            good = tarfile.TarInfo("top/good.txt")
            good_bytes = b"should-not-land-on-error\n"
            good.size = len(good_bytes)
            tf.addfile(good, io.BytesIO(good_bytes))

            if kind == "abs_symlink":
                bad = tarfile.TarInfo("top/link")
                bad.type = tarfile.SYMTYPE
                bad.linkname = "/etc/passwd"
                tf.addfile(bad)
            elif kind == "rel_symlink":
                bad = tarfile.TarInfo("top/link")
                bad.type = tarfile.SYMTYPE
                bad.linkname = "../../outside"
                tf.addfile(bad)
            elif kind == "chained_symlink":
                a = tarfile.TarInfo("top/a")
                a.type = tarfile.SYMTYPE
                a.linkname = "b"
                tf.addfile(a)
                b = tarfile.TarInfo("top/b")
                b.type = tarfile.SYMTYPE
                b.linkname = "../../outside"
                tf.addfile(b)
            elif kind == "fifo":
                bad = tarfile.TarInfo("top/myfifo")
                bad.type = tarfile.FIFOTYPE
                tf.addfile(bad)

        raw = buf.getvalue()
        if mode == "zst":
            zstd_bin = shutil.which("zstd")
            if zstd_bin is not None:
                res = subprocess.run([zstd_bin, "-q", "-c"], input=raw, capture_output=True, check=True)
                path.write_bytes(res.stdout)
            else:
                path.write_bytes(raw)
        else:
            path.write_bytes(raw)

    def test_extract_archive_portable_blocks_links_and_fifos_identically_for_gz_and_zst(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            fake_bin = root / "bin"
            fake_bin.mkdir()
            use_fake_zstd = shutil.which("zstd") is None
            if use_fake_zstd:
                fake_zstd = fake_bin / "zstd"
                fake_zstd.write_text("#!/bin/sh\ncat \"$2\"\n", encoding="utf-8")
                os.chmod(fake_zstd, 0o755)

            env_patch = {"PATH": f"{fake_bin}:{os.environ.get('PATH', '')}"} if use_fake_zstd else {}
            with mock.patch.dict(os.environ, env_patch):
                for fmt, suffix in (("gz", ".tar.gz"), ("zst", ".tar.zst")):
                    for kind in ("abs_symlink", "rel_symlink", "chained_symlink", "fifo"):
                        arch = root / f"{kind}{suffix}"
                        self._build_malicious_tar(arch, mode=fmt, kind=kind)
                        dest = root / f"dest-{fmt}-{kind}"
                        with self.assertRaises(ValidationError, msg=f"{fmt}/{kind} should fail"):
                            extract_archive_portable(arch, dest, strip_components=1)
                        # Private staging guarantees zero partial extraction into dest!
                        self.assertEqual(list(dest.iterdir()), [], f"partial extraction leaked for {fmt}/{kind}")

    def test_within_package_mixed_artifact_mode_and_malformed_closure_metadata(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            layer_dir = _make_layer(root / "mixed-single")
            pkg_lib = layer_dir / ".lake" / "packages" / "dep" / ".lake" / "build" / "lib" / "lean"
            # Dep.olean has Dep.olean.private, but ZPub.olean lacks .olean.private -> public_only!
            (pkg_lib / "ZPub.olean").write_bytes(b"pub-only")
            self.assertEqual(detect_layer_artifact_mode(layer_dir), "public_only")

            with self.assertRaises(ApiError) as bad_toml:
                validate_hermetic_project_closure(toml_bytes=b"[[require\nbroken")
            self.assertEqual(bad_toml.exception.status, 400)
            self.assertEqual(bad_toml.exception.code, "invalid_project_metadata")

            with self.assertRaises(ApiError) as bad_json:
                validate_hermetic_project_closure(manifest_bytes=b"{not-valid-json")
            self.assertEqual(bad_json.exception.status, 400)
            self.assertEqual(bad_json.exception.code, "invalid_project_metadata")


class TestEnvScrubbingDeadlockAndCustodianRaces(unittest.TestCase):
    def test_ambient_lake_config_and_artifact_cache_are_scrubbed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc = _make_fake_toolchain(root / "tc")
            layer_dir = _make_layer(root / "layer")
            (layer_dir / ".lake" / "packages" / "dep" / ".lake" / "build" / "lib" / "lean" / "Dep.olean").unlink()
            env_dump = root / "env_dump.txt"
            fake_inbox = root / "fake-inbox"
            fake_inbox.write_text(
                f"#!/bin/sh\n"
                f"printf 'LAKE_CONFIG=%s\\nLAKE_ARTIFACT_CACHE=%s\\n' \"${{LAKE_CONFIG:-<UNSET>}}\" \"${{LAKE_ARTIFACT_CACHE:-<UNSET>}}\" > {env_dump}\n"
                f"exit 0\n",
                encoding="utf-8",
            )
            os.chmod(fake_inbox, 0o755)

            layer = TrustedBaseLayer(
                name="syn", toolchain="v4.36.0", path=layer_dir, allow_metadata_overlay=True, lake_config_file=None
            )
            mat = UpstreamMaterializer(
                root / "work",
                inbox=fake_inbox,
                default_lake_config_file=root / "global.toml",
                toolchain_resolver=lambda _: tc,
                layer_resolver=lambda _: layer,
            )
            with mock.patch.dict(
                os.environ,
                {
                    "LAKE_CONFIG": "/ambient/leak.toml",
                    "APPTAINERENV_LAKE_CONFIG": "/ambient/leak.toml",
                    "LAKE_ARTIFACT_CACHE": "true",
                },
            ):
                ws = WorkspaceCustodian(workspace_id="ws-env", layer=layer, path=layer_dir)
                mat.ensure_modules(ws, ["Dep"], cpu_slice=(0,), timeout_s=10.0)
                dumped = env_dump.read_text(encoding="utf-8")
                self.assertIn("LAKE_CONFIG=<UNSET>", dumped)

                # Also verify _default_build_synthetic_env scrubs BOTH LAKE_CONFIG and LAKE_ARTIFACT_CACHE.
                cfg = ServerConfig(
                    work_root=root / "srv",
                    socket_path=root / "srv" / "api.sock",
                    layers=(layer,),
                    toolchains={"v4.36.0": tc},
                    inbox=fake_inbox,
                    isolated=False,
                )
                eng = server_mod.CompileServerEngine(cfg)
                try:
                    env_dir = root / "syn-env"
                    env_dir.mkdir()
                    eng._default_build_synthetic_env(env_dir, "v4.36.0", [], tc, False)
                    dumped2 = env_dump.read_text(encoding="utf-8")
                    self.assertIn("LAKE_CONFIG=<UNSET>", dumped2)
                    self.assertIn("LAKE_ARTIFACT_CACHE=<UNSET>", dumped2)
                finally:
                    eng.shutdown()

    def test_cancel_build_on_terminal_build_does_not_deadlock(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc = _make_fake_toolchain(root / "tc")
            base_dir = _make_layer(root / "base")
            fake_inbox = root / "fake-inbox"
            fake_inbox.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            os.chmod(fake_inbox, 0o755)
            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=root / "srv" / "api.sock",
                layers=(TrustedBaseLayer(name="base", toolchain="v4.36.0", path=base_dir),),
                toolchains={"v4.36.0": tc},
                inbox=fake_inbox,
                isolated=False,
            )
            eng = server_mod.CompileServerEngine(cfg)
            try:
                eng.sync_workspace("ws-c", toolchain="v4.36.0", base_layer="base", manifest={})
                job = eng.submit_build("ws-c", argv=["lake", "build"])
                deadline = time.monotonic() + 5.0
                while time.monotonic() < deadline:
                    if eng.get_build(job.build_id)["state"] == "succeeded":
                        break
                    time.sleep(0.02)
                self.assertEqual(eng.get_build(job.build_id)["state"], "succeeded")

                # Previously deadlocked permanently on non-reentrant job.lock!
                done = threading.Event()
                out_state: list[str] = []

                def _cancel() -> None:
                    info = eng.cancel_build(job.build_id)
                    out_state.append(info.state)
                    done.set()

                th = threading.Thread(target=_cancel)
                th.start()
                self.assertTrue(done.wait(timeout=2.0), "cancel_build deadlocked on terminal build!")
                self.assertEqual(out_state, ["succeeded"])
            finally:
                eng.shutdown()

    def test_delete_tombstone_blocks_recreate_race_and_inflight_lsp_spawn_is_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc = _make_fake_toolchain(root / "tc")
            base_dir = _make_layer(root / "base")
            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=root / "srv" / "api.sock",
                layers=(TrustedBaseLayer(name="base", toolchain="v4.36.0", path=base_dir),),
                toolchains={"v4.36.0": tc},
                isolated=False,
                lsp_server_argv=(sys.executable, "-c", "pass"),
            )
            eng = server_mod.CompileServerEngine(cfg)
            try:
                eng.sync_workspace("ws-race", toolchain="v4.36.0", base_layer="base", manifest={})
                rec = eng._workspaces["ws-race"]

                # 1. Pause reclaim mid-delete; concurrent sync_workspace must get 409 workspace_busy!
                entered = threading.Event()
                release = threading.Event()
                orig_reclaim = rec.reclaim

                def _slow_reclaim(**kwargs):
                    entered.set()
                    release.wait(timeout=5.0)
                    return orig_reclaim(**kwargs)

                rec.reclaim = _slow_reclaim  # type: ignore[method-assign]
                t_del = threading.Thread(target=lambda: eng.delete_workspace("ws-race"))
                t_del.start()
                self.assertTrue(entered.wait(timeout=3.0))

                with self.assertRaises(ApiError) as busy_err:
                    eng.sync_workspace("ws-race", toolchain="v4.36.0", base_layer="base", manifest={})
                self.assertEqual(busy_err.exception.status, 409)
                self.assertEqual(busy_err.exception.code, "workspace_busy")
                self.assertTrue(busy_err.exception.retryable)

                release.set()
                t_del.join(timeout=5.0)
                self.assertNotIn("ws-race", eng._workspaces)
                self.assertNotIn("ws-race", eng._deleting_workspaces)

                # 2. In-flight LSP spawn evicted mid-spawn must close session and NOT enter pool!
                spawn_entered = threading.Event()
                spawn_release = threading.Event()
                closed_flag = {"closed": False}

                class _FakeSess:
                    def is_alive(self) -> bool:
                        return not closed_flag["closed"]

                    def close(self) -> None:
                        closed_flag["closed"] = True

                    def memory_pss_bytes(self) -> int:
                        return 0

                def _slow_spawn(_rec):
                    spawn_entered.set()
                    spawn_release.wait(timeout=5.0)
                    return _FakeSess()

                pool = _LspPool(max_sessions=2, spawn_fn=_slow_spawn)  # type: ignore[arg-type]
                ws_cust = WorkspaceCustodian(
                    workspace_id="ws-spawn",
                    layer=TrustedBaseLayer(name="base", toolchain="v4.36.0", path=base_dir),
                    path=root / "ws-spawn",
                )
                acq_err: list[ApiError] = []

                def _run_acq() -> None:
                    try:
                        with pool.acquire(ws_cust, timeout_s=5.0):
                            pass
                    except ApiError as exc:
                        acq_err.append(exc)

                t_acq = threading.Thread(target=_run_acq)
                t_acq.start()
                self.assertTrue(spawn_entered.wait(timeout=3.0))
                self.assertTrue(pool.evict("ws-spawn", only_if_idle=False))
                spawn_release.set()
                t_acq.join(timeout=5.0)

                self.assertTrue(closed_flag["closed"])
                self.assertEqual(pool.warm_workspace_ids(), set())
                self.assertEqual(len(acq_err), 1)
                self.assertEqual(acq_err[0].status, 404)
            finally:
                eng.shutdown()


if __name__ == "__main__":
    unittest.main()
