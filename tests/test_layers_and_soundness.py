"""Tests for immutable promoted layers, refcounted layer GC, and soundness gates."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import stat
import sys
import tempfile
import threading
import time
from typing import Any
import unittest
from unittest import mock

from lean_klone.cli import build_parser, main as cli_main
from lean_klone.client import ClientApiError, CompileServerClient, WorkClient
from lean_klone.http_api import CompileHttpServer
from lean_klone.server import CompileServerEngine, ServerConfig
from lean_klone.soundness import (
    compute_reverse_import_closure,
    parse_axioms_output,
    render_axioms_driver,
)
from lean_klone.store import TrustedBaseLayer, UntrustedDerivedLayer
from lean_klone.validation import ValidationError

from tests.test_server import FAKE_SERVER_LSP, _make_fake_inbox, _make_fake_layer


class ImmutableLayersAndSoundnessTests(unittest.TestCase):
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

                # 2. Refcount enforcement: workspace ref and derived-layer dependency ref.
                cli.promote_layer("ws-src", name="p1")
                self.assertTrue(cli.sync("ws-hold", proj, toolchain="v4.36.0", base_layer="p1")["applied"])

                with self.assertRaises(ClientApiError) as in_use_ws:
                    cli.delete_layer("p1")
                self.assertEqual(in_use_ws.exception.status, 409)
                self.assertEqual(in_use_ws.exception.code, "layer_in_use")
                self.assertIn("ws-hold", in_use_ws.exception.details["workspaces"])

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
                cli.delete_workspace("ws-hold")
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

                # Pin lru-2 and lru-3 via workspaces; promoting lru-4 must NOT evict them.
                self.assertTrue(cli.sync("ws-pin-2", proj, toolchain="v4.36.0", base_layer="lru-2")["applied"])
                self.assertTrue(cli.sync("ws-pin-3", proj, toolchain="v4.36.0", base_layer="lru-3")["applied"])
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

                # Releasing workspaces allows GC / watchdog to trim back to max_promoted_layers=2.
                cli.delete_workspace("ws-pin-2")
                cli.delete_workspace("ws-pin-3")
                srv.engine.run_watchdog_tick()
                promoted_remaining = [
                    r["name"] for r in cli.layers() if r.get("layer_kind") == "untrusted_derived"
                ]
                self.assertEqual(len(promoted_remaining), 2)
                self.assertIn("lru-5", promoted_remaining)

                # CLI parser flag & ServerConfig validation for max_promoted_layers.
                parser = build_parser()
                ns = parser.parse_args(
                    [
                        "server", "run",
                        "--work-root", str(root / "w"),
                        "--socket", str(root / "s.sock"),
                        "--toolchain", f"v4.36.0={tc_dir}",
                        "--layer", f"uwc-base:v4.36.0={layer_dir}",
                        "--max-promoted-layers", "4",
                    ]
                )
                self.assertEqual(ns.max_promoted_layers, 4)
                with self.assertRaises(ValidationError):
                    ServerConfig(
                        work_root=root / "bad-cfg",
                        socket_path=root / "bad.sock",
                        layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                        toolchains={"v4.36.0": tc_dir},
                        isolated=False,
                        max_promoted_layers=0,
                    )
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
                orig_prepare = srv.engine._ephemeral._prepare_ephemeral_file

                def _blocking_prepare(*args: Any, **kwargs: Any) -> str:
                    entered_eph.set()
                    self.assertTrue(release_eph.wait(timeout=5.0))
                    return orig_prepare(*args, **kwargs)

                eph_result: dict[str, Any] = {}

                def _run_busy_eph() -> None:
                    eph_result["res"] = cli.ephemeral_check("p-eph-1", "theorem busy : True := trivial\n")

                with mock.patch.object(srv.engine._ephemeral, "_prepare_ephemeral_file", side_effect=_blocking_prepare):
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

                with mock.patch.object(srv.engine._ephemeral, "_prepare_ephemeral_file", side_effect=_blocking_prepare2):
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

    def test_compute_reverse_import_closure_chains_diamonds_deleted_and_srcdir(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = Path(td)
            (ws / "Mod").mkdir()
            (ws / "Mod" / "A.lean").write_text("module\ndef a := 1\n", encoding="utf-8")
            (ws / "Mod" / "B.lean").write_text("module\npublic import Mod.A\ndef b := a\n", encoding="utf-8")
            (ws / "Mod" / "C.lean").write_text("import Mod.B\ndef c := b\n", encoding="utf-8")
            (ws / "Mod" / "D.lean").write_text("def d := 99\n", encoding="utf-8")
            # Excluded directories must never enter the graph.
            (ws / ".lake" / "packages" / "dep").mkdir(parents=True)
            (ws / ".lake" / "packages" / "dep" / "Dep.lean").write_text("import Mod.A\n", encoding="utf-8")

            # 1. Multi-hop chain A -> B -> C (unrelated D excluded).
            res_chain = compute_reverse_import_closure(ws, ["Mod/A.lean"])
            self.assertEqual(res_chain["changed_files"], ["Mod/A.lean"])
            self.assertEqual(res_chain["changed_modules"], ["Mod.A"])
            self.assertEqual(res_chain["affected_modules"], ["Mod.A", "Mod.B", "Mod.C"])
            self.assertEqual(res_chain["affected_files"], ["Mod/A.lean", "Mod/B.lean", "Mod/C.lean"])

            # 2. Diamond graph: A -> B, A -> C2, B & C2 -> E (topological + lexicographical order).
            (ws / "Mod" / "C2.lean").write_text("import Mod.A\ndef c2 := a\n", encoding="utf-8")
            (ws / "Mod" / "E.lean").write_text("import Mod.C2\nimport Mod.B\ndef e := b + c2\n", encoding="utf-8")
            res_diamond = compute_reverse_import_closure(ws, ["Mod/A.lean"])
            mods = res_diamond["affected_modules"]
            self.assertEqual(mods[0], "Mod.A")
            self.assertNotIn("Mod.D", mods)
            self.assertLess(mods.index("Mod.A"), mods.index("Mod.B"))
            self.assertLess(mods.index("Mod.A"), mods.index("Mod.C2"))
            self.assertLess(mods.index("Mod.B"), mods.index("Mod.C"))
            self.assertLess(mods.index("Mod.B"), mods.index("Mod.E"))
            self.assertLess(mods.index("Mod.C2"), mods.index("Mod.E"))
            self.assertLess(mods.index("Mod.B"), mods.index("Mod.C2"))

            # 3. Deleted module file: Mod/A.lean removed from disk still discovers downstream B, C, C2, E.
            (ws / "Mod" / "A.lean").unlink()
            res_del = compute_reverse_import_closure(ws, ["Mod/A.lean"])
            self.assertEqual(res_del["changed_modules"], ["Mod.A"])
            self.assertNotIn("Mod.A", res_del["affected_modules"])
            self.assertEqual(res_del["affected_modules"], ["Mod.B", "Mod.C", "Mod.C2", "Mod.E"])
            self.assertEqual(
                res_del["affected_files"],
                [f"{m.replace('.', '/')}.lean" for m in res_del["affected_modules"]],
            )

            # 4. Custom source_roots (`src/`) resolves module names cleanly.
            ws_src = Path(td) / "with-srcdir"
            (ws_src / "src" / "Pkg").mkdir(parents=True)
            (ws_src / "src" / "Pkg" / "Base.lean").write_text("def x := 1\n", encoding="utf-8")
            (ws_src / "src" / "Pkg" / "Top.lean").write_text("import Pkg.Base\ndef y := x\n", encoding="utf-8")
            res_src = compute_reverse_import_closure(
                ws_src,
                ["src/Pkg/Base.lean"],
                source_roots=[Path("src")],
            )
            self.assertEqual(res_src["affected_modules"], ["Pkg.Base", "Pkg.Top"])
            self.assertEqual(res_src["affected_files"], ["src/Pkg/Base.lean", "src/Pkg/Top.lean"])

    def test_sync_workspace_purges_deleted_base_layer_ghost_oleans(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            base_lib = layer_dir / ".lake" / "build" / "lib" / "lean" / "UWCommons"
            base_ir = layer_dir / ".lake" / "build" / "ir" / "UWCommons"
            (base_lib / "Base.olean").write_bytes(b"base-olean")
            (base_lib / "Base.olean.private").write_bytes(b"base-priv")
            (base_lib / "Base.ilean").write_bytes(b"base-ilean")
            (base_ir / "Base.c").write_bytes(b"base-c")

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

                # Case A: Full sync omitting base-layer UWCommons/Base.lean purges inherited ghost .oleans.
                co_full = root / "co-full"
                (co_full / "UWCommons").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (co_full / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (co_full / "UWCommons" / "Work.lean").write_text("module\ntheorem w : True := trivial\n", encoding="utf-8")

                res_full = cli.sync("ws-full-ghost", co_full, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertTrue(res_full["applied"])
                self.assertIn(".lake/build/lib/lean/UWCommons/Base.olean", res_full["purged_artifacts"])
                ws_full_dir = work_root / "workspaces" / "ws-full-ghost"
                self.assertFalse((ws_full_dir / ".lake/build/lib/lean/UWCommons/Base.olean").exists())
                self.assertFalse((ws_full_dir / ".lake/build/lib/lean/UWCommons/Base.olean.private").exists())
                self.assertFalse((ws_full_dir / ".lake/build/ir/UWCommons/Base.c").exists())

                # Case B: Base-layer file exists on disk in workspace (untracked in rec.files) and is deleted
                # via delta sync `deleted_files` -> must unlink file AND purge ghost .oleans!
                res_seed = cli.sync("ws-delta-ghost", co_full, toolchain="v4.36.0", base_layer="uwc-base")
                self.assertTrue(res_seed["applied"])
                ws_delta_dir = work_root / "workspaces" / "ws-delta-ghost"
                base_on_disk = ws_delta_dir / "UWCommons" / "Base.lean"
                base_on_disk.write_text("module\ntheorem base_thm : True := trivial\n", encoding="utf-8")
                delta_olean = ws_delta_dir / ".lake/build/lib/lean/UWCommons/Base.olean"
                delta_olean.parent.mkdir(parents=True, exist_ok=True)
                delta_olean.write_bytes(b"ghost-base-olean")

                res_delta = cli._request(
                    "POST",
                    "/v1/workspaces/ws-delta-ghost/sync",
                    {
                        "toolchain": "v4.36.0",
                        "base_layer": "uwc-base",
                        "base_manifest_sha256": res_seed["manifest_sha256"],
                        "delta_manifest": {},
                        "deleted_files": ["UWCommons/Base.lean"],
                    },
                )
                self.assertTrue(res_delta["applied"])
                self.assertTrue(res_delta["delta_applied"])
                self.assertIn("UWCommons/Base.lean", res_delta["deleted"])
                self.assertIn(".lake/build/lib/lean/UWCommons/Base.olean", res_delta["purged_artifacts"])
                self.assertFalse(base_on_disk.exists())
                self.assertFalse(delta_olean.exists())
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_build_invalidate_dependents_of_purges_closure_and_appends_targets(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            fake_inbox = _make_fake_inbox(root)
            ev_log = root / "lsp_events.jsonl"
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
                lsp_server_argv=(sys.executable, str(fake_lsp), str(ev_log)),
                cpus=(0, 1),
                max_lsp_sessions=2,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                proj = root / "proj"
                (proj / "Mod").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (proj / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (proj / "Mod" / "A.lean").write_text("module\ndef a := 1\n", encoding="utf-8")
                (proj / "Mod" / "B.lean").write_text("module\npublic import Mod.A\ndef b := a\n", encoding="utf-8")
                (proj / "Mod" / "C.lean").write_text("import Mod.B\ndef c := b\n", encoding="utf-8")
                (proj / "Mod" / "D.lean").write_text("def d := 0\n", encoding="utf-8")

                cli.sync("ws-dep", proj, toolchain="v4.36.0", base_layer="uwc-base")
                ws_dir = work_root / "workspaces" / "ws-dep"

                def _seed_oleans() -> dict[str, Path]:
                    lib = ws_dir / ".lake" / "build" / "lib" / "lean" / "Mod"
                    lib.mkdir(parents=True, exist_ok=True)
                    paths = {}
                    for name in ("A", "B", "C", "D"):
                        p = lib / f"{name}.olean"
                        p.write_bytes(f"olean-{name}".encode("utf-8"))
                        paths[name] = p
                    return paths

                oleans = _seed_oleans()
                self.assertTrue(cli.check("ws-dep", ["Mod/B.lean"])["ok"])
                entry = srv.engine._lsp_pool._entries.get("ws-dep")
                self.assertIsNotNone(entry)
                self.assertEqual(len(entry.session._versions), 1)

                # Standalone /dependents endpoint is intentionally NOT exposed.
                with self.assertRaises(ClientApiError) as not_found_err:
                    cli._request("POST", "/v1/workspaces/ws-dep/dependents", {"files": ["Mod/A.lean"]})
                self.assertEqual(not_found_err.exception.status, 404)

                # submit_build(..., invalidate_dependents_of=["Mod/A.lean"]) purges A/B/C, keeps D,
                # closes warm LSP docs, and appends affected modules to build targets.
                bld = cli.submit_build(
                    "ws-dep",
                    targets=["Mod.D"],
                    invalidate_dependents_of=["Mod/A.lean"],
                )
                self.assertEqual(bld["targets"], ["Mod.D", "Mod.A", "Mod.B", "Mod.C"])
                self.assertEqual(
                    bld["argv"],
                    ["lake", "--old", "build", "--no-ansi", "Mod.D", "Mod.A", "Mod.B", "Mod.C"],
                )
                self.assertFalse(oleans["A"].exists())
                self.assertFalse(oleans["B"].exists())
                self.assertFalse(oleans["C"].exists())
                self.assertTrue(oleans["D"].exists())
                self.assertEqual(len(entry.session._versions), 0)

                done = cli.wait_build(bld["build_id"], poll_interval_s=0.05)
                self.assertEqual(done["state"], "succeeded")
                self.assertIn("lake --old build --no-ansi Mod.D Mod.A Mod.B Mod.C", done["log"])

                # CLI `lean-klone work build --invalidate-dependents-of` works end-to-end.
                oleans2 = _seed_oleans()
                out_buf = io.StringIO()
                with contextlib.redirect_stdout(out_buf):
                    rc = cli_main(
                        [
                            "work", "build",
                            "--socket", str(sock),
                            "--project", str(proj),
                            "--workspace", "ws-dep",
                            "--no-sync",
                            "--json",
                            "--invalidate-dependents-of", "Mod/A.lean",
                        ]
                    )
                self.assertEqual(rc, 0)
                cli_bld = json.loads(out_buf.getvalue())
                self.assertEqual(cli_bld["state"], "succeeded")
                self.assertEqual(cli_bld["targets"], ["Mod.A", "Mod.B", "Mod.C"])
                self.assertFalse(oleans2["A"].exists())
                self.assertFalse(oleans2["C"].exists())
                self.assertTrue(oleans2["D"].exists())
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_axioms_endpoint_validation_driver_isolation_and_policy_free_facts(self) -> None:
        # 1. Pure driver generation & validation tests (including Lean 4.37 CoreM annotation).
        driver = render_axioms_driver("Mod.Foo", ["Mod.Foo.thm", "Mod.Foo.thm'", "Mod.Foo.missing"])
        self.assertIn("import Lean\n", driver)
        self.assertNotIn("import Mod.Foo", driver)
        self.assertIn("Lean.importModules #[{ module := modName }] {} 0 (loadExts := false)", driver)
        self.assertIn("((Lean.collectAxioms decl : CoreM (Array Name))).toIO coreCtx coreState", driver)
        self.assertIn("Array.map (fun n => Json.str n.toString) axioms", driver)
        self.assertIn('lkNameOfParts ["Mod", "Foo"]', driver)
        self.assertIn('lkNameOfParts ["Mod", "Foo", "thm\'"]', driver)

        for bad_mod in (
            "", "Mod Foo", 'Mod.Foo"; #eval 1', "Mod.Foo\nimport Evil",
            "Mod..Foo", ".Mod.Foo", "123Bad", "Mod.Foo;id",
        ):
            with self.assertRaises(Exception):
                render_axioms_driver(bad_mod, ["foo"])

        for bad_decl in (
            "", "foo bar", 'foo"; IO.println "pwn', "foo\n#eval 1",
            "foo$(id)", "foo`bar", "foo\\bar", "foo;bar", ".foo", "foo.", "foo..bar",
        ):
            with self.assertRaises(Exception):
                render_axioms_driver("Mod.Foo", [bad_decl])

        # parse_axioms_output sanity check
        parsed = parse_axioms_output(
            'noise\nLK_AXIOMS_JSON:{"name":"a","found":true,"axioms":["propext","propext","sorryAx"]}\n',
            ["a"],
            module="Mod.Foo",
        )
        self.assertEqual(parsed, {"a": {"found": True, "axioms": ["propext", "sorryAx"]}})

        # 2. End-to-end via fake inbox verifying --isolated, INBOX_RW_LAKE=0, lake env lean --stdin,
        # and policy-free raw kernel facts.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            capture_json = root / "captured_inbox.json"
            fake_inbox = root / "fake-axioms-inbox"
            fake_inbox.write_text(
                "#!/usr/bin/env python3\n"
                "import json, os, pathlib, sys\n"
                "stdin_text = sys.stdin.read()\n"
                f"pathlib.Path({str(capture_json)!r}).write_text(json.dumps({{\n"
                "  'argv': sys.argv[1:],\n"
                "  'rw_lake': os.environ.get('INBOX_RW_LAKE'),\n"
                "  'stdin': stdin_text,\n"
                "}), encoding='utf-8')\n"
                "if 'FAIL_MOD' in stdin_text:\n"
                "  sys.stderr.write('unknown module FAIL_MOD\\n')\n"
                "  sys.exit(1)\n"
                "print('warning: harmless lake banner line')\n"
                "rows = [\n"
                "  {'name': 'Mod.Foo.sorry_thm', 'found': True, 'axioms': ['propext', 'sorryAx', 'Classical.choice']},\n"
                "  {'name': 'Mod.Foo.native_thm', 'found': True, 'axioms': ['Lean.ofReduceBool', 'propext']},\n"
                "  {'name': 'Mod.Foo.pure_thm', 'found': True, 'axioms': []},\n"
                "  {'name': 'Mod.Foo.absent_thm', 'found': False, 'axioms': []},\n"
                "]\n"
                "for r in rows:\n"
                "  print('LK_AXIOMS_JSON:' + json.dumps(r))\n",
                encoding="utf-8",
            )
            fake_inbox.chmod(fake_inbox.stat().st_mode | stat.S_IXUSR)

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
                (proj / "Mod").mkdir(parents=True)
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (proj / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
                (proj / "Mod" / "Foo.lean").write_text("module\ntheorem pure_thm : True := trivial\n", encoding="utf-8")
                cli.sync("ws-ax", proj, toolchain="v4.36.0", base_layer="uwc-base")

                # Reject injection attempts via HTTP with 400 invalid_request.
                with self.assertRaises(ClientApiError) as bad_mod_ctx:
                    cli.axioms("ws-ax", "Mod.Foo; #eval 1", ["Mod.Foo.pure_thm"])
                self.assertEqual(bad_mod_ctx.exception.status, 400)
                self.assertEqual(bad_mod_ctx.exception.code, "invalid_request")

                with self.assertRaises(ClientApiError) as bad_decl_ctx:
                    cli.axioms("ws-ax", "Mod.Foo", ['foo"; IO.println "pwn'])
                self.assertEqual(bad_decl_ctx.exception.status, 400)
                self.assertEqual(bad_decl_ctx.exception.code, "invalid_request")

                with self.assertRaises(ClientApiError) as empty_decl_ctx:
                    cli.axioms("ws-ax", "Mod.Foo", [])
                self.assertEqual(empty_decl_ctx.exception.status, 400)
                self.assertEqual(empty_decl_ctx.exception.code, "invalid_request")

                decls = [
                    "Mod.Foo.sorry_thm",
                    "Mod.Foo.native_thm",
                    "Mod.Foo.pure_thm",
                    "Mod.Foo.absent_thm",
                ]
                res = cli.axioms("ws-ax", "Mod.Foo", decls)
                self.assertTrue(res["ok"])
                self.assertEqual(res["module"], "Mod.Foo")
                for forbidden_key in ("passed", "valid", "has_sorry", "allowed_axioms", "disallowed_axioms"):
                    self.assertNotIn(forbidden_key, res)
                self.assertEqual(
                    res["declarations"]["Mod.Foo.sorry_thm"],
                    {"found": True, "axioms": ["Classical.choice", "propext", "sorryAx"]},
                )
                self.assertEqual(
                    res["declarations"]["Mod.Foo.native_thm"],
                    {"found": True, "axioms": ["Lean.ofReduceBool", "propext"]},
                )
                self.assertEqual(
                    res["declarations"]["Mod.Foo.pure_thm"],
                    {"found": True, "axioms": []},
                )
                self.assertEqual(
                    res["declarations"]["Mod.Foo.absent_thm"],
                    {"found": False, "axioms": []},
                )

                captured = json.loads(capture_json.read_text(encoding="utf-8"))
                self.assertEqual(captured["rw_lake"], "0")
                self.assertEqual(captured["argv"][0], "--isolated")
                self.assertEqual(captured["argv"][2:], ["lake", "env", "lean", "--stdin"])
                self.assertIn("(loadExts := false)", captured["stdin"])
                self.assertNotIn("import Mod.Foo", captured["stdin"])

                with self.assertRaises(ClientApiError) as fail_ctx:
                    cli.axioms("ws-ax", "FAIL_MOD", ["Mod.Foo.pure_thm"])
                self.assertEqual(fail_ctx.exception.status, 502)
                self.assertEqual(fail_ctx.exception.code, "axioms_inspection_failed")

                # WorkClient.axioms accepts `.lean` file path as module.
                wc = WorkClient.discover(cli, project_dir=proj, workspace_id="ws-ax")
                wc_res = wc.axioms("Mod/Foo.lean", ["Mod.Foo.pure_thm"])
                self.assertTrue(wc_res["ok"])
                self.assertEqual(wc_res["module"], "Mod.Foo")

                # CLI `lean-klone work axioms --json` end-to-end.
                out_buf = io.StringIO()
                with contextlib.redirect_stdout(out_buf):
                    rc = cli_main(
                        [
                            "work", "axioms",
                            "--socket", str(sock),
                            "--workspace", "ws-ax",
                            "--json",
                            "Mod.Foo",
                            "Mod.Foo.sorry_thm",
                            "Mod.Foo.absent_thm",
                        ]
                    )
                self.assertEqual(rc, 0)
                cli_ax = json.loads(out_buf.getvalue())
                self.assertTrue(cli_ax["ok"])
                self.assertEqual(cli_ax["declarations"]["Mod.Foo.absent_thm"]["found"], False)
            finally:
                srv.close()
                t.join(timeout=5.0)

        # 3. Injectable `axioms_runner` hook works without external inbox/lake.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            seen_drivers: list[str] = []

            def _fake_runner(ws_path: Path, driver_src: str, lean_home: Path, timeout_s: float, cpus: tuple[int, ...]):
                seen_drivers.append(driver_src)
                line = 'LK_AXIOMS_JSON:{"name": "foo", "found": true, "axioms": ["propext"]}\n'
                return 0, line, ""

            work_root = root / "srv-hook"
            cfg = ServerConfig(
                work_root=work_root,
                socket_path=work_root / "api.sock",
                layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc_dir},
                isolated=False,
                cpus=(0,),
            )
            eng = CompileServerEngine(cfg, axioms_runner=_fake_runner)
            try:
                eng.sync_workspace("ws-hook", toolchain="v4.36.0", base_layer="uwc-base", manifest={})
                out = eng.inspect_axioms("ws-hook", "UWCommons.Base", ["foo"])
                self.assertTrue(out["ok"])
                self.assertEqual(out["declarations"], {"foo": {"found": True, "axioms": ["propext"]}})
                self.assertEqual(len(seen_drivers), 1)
                self.assertIn("(loadExts := false)", seen_drivers[0])
            finally:
                eng.shutdown()


if __name__ == "__main__":
    unittest.main()
