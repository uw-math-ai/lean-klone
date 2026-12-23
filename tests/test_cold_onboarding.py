"""Offline unit, security, and scale tests for Phase 1 cold-onboarding, chunked sync, and HPC advisor."""

from __future__ import annotations

import hashlib
import io
import json
import os
from pathlib import Path
import tarfile
import tempfile
import threading
import unittest

from lean_klone.client import (
    ClientApiError,
    CompileServerClient,
    WorkClient,
    scan_workspace_manifest,
    select_base_layer,
)
from lean_klone.packs import (
    lean_file_to_module,
    manifest_pins_are_subset,
    module_to_local_lean_path,
    project_source_roots,
    read_manifest_package_pins,
)
from lean_klone.http_api import CompileHttpServer
from lean_klone.server import ServerConfig
from lean_klone.slurm import advise_cluster_capacity
from lean_klone.store import LayerSpec, TrustedBaseLayer, UntrustedDerivedLayer

from tests.test_server import FAKE_SERVER_LSP


def _make_fake_toolchain(root: Path, toolchain: str = "v4.36.0") -> Path:
    tc_dir = root / toolchain
    (tc_dir / "bin").mkdir(parents=True, exist_ok=True)
    (tc_dir / "bin" / "lean").write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
    os.chmod(tc_dir / "bin" / "lean", 0o755)
    return tc_dir


def _make_fake_layer(layer_dir: Path, toolchain: str = "v4.36.0") -> Path:
    (layer_dir / ".lake" / "packages" / "dep").mkdir(parents=True, exist_ok=True)
    (layer_dir / ".lake" / "build" / "lib" / "lean").mkdir(parents=True, exist_ok=True)
    (layer_dir / "lean-toolchain").write_text(f"leanprover/lean4:{toolchain}\n", encoding="utf-8")
    (layer_dir / "lakefile.toml").write_text('name = "Base"\n', encoding="utf-8")
    (layer_dir / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}\n', encoding="utf-8")
    return layer_dir


def _write_fake_lsp_server(path: Path) -> Path:
    path.write_text(FAKE_SERVER_LSP, encoding="utf-8")
    return path


class TestLakefileLeanAndManifestPins(unittest.TestCase):
    def test_project_source_roots_parses_lakefile_lean_and_toml(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "lakefile.lean").write_text(
                'import Lake\nopen Lake DSL\npackage foo where\n  srcDir := "src"\n'
                'lean_lib Extra where\n  srcDir := System.FilePath.mk "extra/lib"\n',
                encoding="utf-8",
            )
            roots = [p.as_posix() for p in project_source_roots(root)]
            self.assertEqual(roots[0], "extra/lib")
            self.assertIn("src", roots)
            self.assertEqual(roots[-1], ".")
            self.assertEqual(lean_file_to_module(root, "src/Stacks/Basic.lean"), "Stacks.Basic")
            self.assertEqual(lean_file_to_module(root, "extra/lib/Helper/One.lean"), "Helper.One")

            (root / "src" / "Stacks").mkdir(parents=True)
            target = root / "src" / "Stacks" / "Basic.lean"
            target.write_text("def x := 1\n", encoding="utf-8")
            self.assertEqual(module_to_local_lean_path(root, "Stacks.Basic"), target)

    def test_manifest_pin_subset_matching(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "lake-manifest.json").write_text(
                json.dumps(
                    {
                        "version": "1.1.0",
                        "packages": [
                            {"name": "«mathlib»", "rev": "aaaa1111"},
                            {"name": "batteries", "rev": "bbbb2222"},
                        ],
                    }
                ),
                encoding="utf-8",
            )
            pins = read_manifest_package_pins(root)
            self.assertEqual(pins, {"mathlib": "aaaa1111", "batteries": "bbbb2222"})
            self.assertTrue(manifest_pins_are_subset({"mathlib": "aaaa1111"}, pins))
            self.assertFalse(manifest_pins_are_subset({"mathlib": "deadbeef"}, pins))
            self.assertFalse(manifest_pins_are_subset({"TauCeti": "cccc3333"}, pins))


class TestColdOnboardingSecurityAndScale(unittest.TestCase):
    def _start_server(
        self,
        root: Path,
        *,
        layers: tuple[LayerSpec, ...],
        toolchains: dict[str, Path],
        fake_lsp: Path,
        trace_jsonl: Path | None = None,
        trace_blob_dir: Path | None = None,
        toolchain_packs_dir: Path | None = None,
        mem_gb: int = 64,
        memory_reader=None,
        env_builder=None,
        auto_materialize: bool = False,
        min_ensure_scratch_free_bytes: int = 0,
    ) -> tuple[CompileHttpServer, threading.Thread, CompileServerClient]:
        sock = root / "srv" / "api.sock"
        cfg = ServerConfig(
            work_root=root / "srv",
            socket_path=sock,
            layers=layers,
            toolchains=toolchains,
            isolated=False,
            lsp_server_argv=("python3", str(fake_lsp), str(root / "lsp-events.jsonl")),
            mem_gb=mem_gb,
            build_slots=1,
            max_lsp_sessions=2,
            auto_materialize_imports=auto_materialize,
            trace_jsonl=trace_jsonl,
            trace_blob_dir=trace_blob_dir,
            toolchain_packs_dir=toolchain_packs_dir,
            min_ensure_scratch_free_bytes=min_ensure_scratch_free_bytes,
            watchdog_interval_s=30.0,
        )
        srv = CompileHttpServer(cfg, memory_reader=memory_reader, env_builder=env_builder)
        t = threading.Thread(target=srv.serve_forever, daemon=True)
        t.start()
        cli = CompileServerClient(socket_path=sock)
        return srv, t, cli

    def test_metadata_overlay_and_promoted_layer_trust_boundary(self) -> None:
        """Trap 1: safe metadata overlay + untrusted lakefile.lean NEVER enters trusted materializer."""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc = _make_fake_toolchain(root / "tc", "v4.36.0")
            layer_dir = _make_fake_layer(root / "layers" / "mathlib-env", "v4.36.0")
            (layer_dir / "lake-manifest.json").write_text(
                json.dumps({"version": "1.1.0", "packages": [{"name": "mathlib", "rev": "11111111"}]}),
                encoding="utf-8",
            )
            # Add an upstream mathlib source file lacking `.olean` to test materializer boundary.
            up_src = layer_dir / ".lake" / "packages" / "mathlib" / "Mathlib" / "NewMod.lean"
            up_src.parent.mkdir(parents=True, exist_ok=True)
            up_src.write_text("def upstreamVal := 42\n", encoding="utf-8")

            fake_lsp = _write_fake_lsp_server(root / "fake_lsp.py")
            base_layer = TrustedBaseLayer(
                name="mathlib-env",
                toolchain="v4.36.0",
                path=layer_dir,
                allow_metadata_overlay=True,
            )
            srv, t, cli = self._start_server(
                root,
                layers=(base_layer,),
                toolchains={"v4.36.0": tc},
                fake_lsp=fake_lsp,
            )
            try:
                proj = root / "stacks-proj"
                proj.mkdir()
                (proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
                (proj / "lakefile.lean").write_text(
                    'import Lake\nopen Lake DSL\n-- UNTRUSTED_MARKER\npackage stacks where\n  srcDir := "src"\n',
                    encoding="utf-8",
                )
                (proj / "lake-manifest.json").write_text(
                    json.dumps({"version": "1.1.0", "packages": [{"name": "mathlib", "rev": "11111111"}]}),
                    encoding="utf-8",
                )
                (proj / "src" / "Stacks").mkdir(parents=True)
                (proj / "src" / "Stacks" / "Main.lean").write_text(
                    "import Mathlib.NewMod\ndef ok := 1\n", encoding="utf-8"
                )

                # Subset pin auto-matching via select_base_layer!
                matched = select_base_layer(cli, proj, "v4.36.0")
                self.assertEqual(matched, "mathlib-env")

                # Sync succeeds on overlay layer and replaces base lakefile.toml with lakefile.lean.
                res = cli.sync("ws-stacks", proj, toolchain="v4.36.0", base_layer="mathlib-env")
                self.assertTrue(res["applied"])
                ws_dir = root / "srv" / "workspaces" / "ws-stacks"
                self.assertTrue((ws_dir / "lakefile.lean").is_file())
                self.assertFalse((ws_dir / "lakefile.toml").exists())

                # Adversarial 1: mutating lean-toolchain is ALWAYS rejected (409).
                (proj / "lean-toolchain").write_text("leanprover/lean4:v4.37.0\n", encoding="utf-8")
                with self.assertRaises(ClientApiError) as tc_err:
                    cli.sync("ws-stacks", proj, toolchain="v4.36.0", base_layer="mathlib-env")
                self.assertEqual(tc_err.exception.code, "metadata_change_requires_layer_rebuild")
                (proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")

                # Adversarial 2: lake-manifest.json introducing an unsatisfied package pin is rejected (409).
                (proj / "lake-manifest.json").write_text(
                    json.dumps({"version": "1.1.0", "packages": [{"name": "mathlib", "rev": "99999999"}]}),
                    encoding="utf-8",
                )
                with self.assertRaises(ClientApiError) as mf_err:
                    cli.sync("ws-stacks", proj, toolchain="v4.36.0", base_layer="mathlib-env")
                self.assertEqual(mf_err.exception.code, "metadata_change_requires_layer_rebuild")
                # Restore valid subset manifest.
                (proj / "lake-manifest.json").write_text(
                    json.dumps({"version": "1.1.0", "packages": [{"name": "mathlib", "rev": "11111111"}]}),
                    encoding="utf-8",
                )

                # Promote workspace into a live layer.
                prom = cli.promote_layer("ws-stacks", name="stacks-warm")
                self.assertFalse(prom["layer"]["trusted_for_materialize"])
                self.assertEqual(prom["layer"]["parent_layer"], ["v4.36.0", "mathlib-env"])
                # Verify promoted layer symlinks `.lake/packages` to shared packages (no deep copy!).
                prom_pkgs = Path(prom["layer"]["path"]) / ".lake" / "packages"
                self.assertTrue(prom_pkgs.is_symlink())

                # Attach second workspace on promoted layer and trigger materialize.
                res2 = cli.sync("ws-stacks-2", proj, toolchain="v4.36.0", base_layer="stacks-warm")
                self.assertTrue(res2["applied"])
                # Materializer MUST stage from trusted parent (`mathlib-env`), NEVER copying untrusted lakefile.lean!
                try:
                    cli.materialize("ws-stacks-2", modules=["Mathlib.NewMod"])
                except ClientApiError:
                    pass  # Fake lake exits or succeeds; we care about what entered upstream-stage.
                stage_dirs = list((root / "srv" / "upstream-stage").glob("*"))
                self.assertTrue(stage_dirs)
                for sd in stage_dirs:
                    if sd.is_dir():
                        self.assertFalse(
                            (sd / "lakefile.lean").exists(),
                            f"SECURITY VIOLATION: untrusted lakefile.lean leaked into {sd}",
                        )

                # Negative test: an untrusted layer with NO trusted parent is refused with 403.
                orphan_dir = _make_fake_layer(root / "layers" / "orphan", "v4.36.0")
                (orphan_dir / "lake-manifest.json").write_text(
                    json.dumps({"version": "1.1.0", "packages": [{"name": "mathlib", "rev": "11111111"}]}),
                    encoding="utf-8",
                )
                (orphan_dir / ".lake" / "packages" / "mathlib" / "Mathlib").mkdir(parents=True, exist_ok=True)
                (orphan_dir / ".lake" / "packages" / "mathlib" / "Mathlib" / "NewMod.lean").write_text(
                    "def x := 1\n", encoding="utf-8"
                )
                srv.engine.register_layer(
                    UntrustedDerivedLayer(
                        name="orphan-untrusted",
                        toolchain="v4.36.0",
                        path=orphan_dir,
                        allow_metadata_overlay=True,
                        parent_layer=None,
                    )
                )
                cli.sync("ws-orphan", proj, toolchain="v4.36.0", base_layer="orphan-untrusted")
                with self.assertRaises(ClientApiError) as untrusted_err:
                    cli.materialize("ws-orphan", modules=["Mathlib.NewMod"])
                self.assertEqual(untrusted_err.exception.status, 403)
                self.assertEqual(untrusted_err.exception.code, "untrusted_layer_for_materialize")
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_chunked_blob_upload_compact_trace_and_stat_cache(self) -> None:
        """Trap 2: chunked POST /v1/blobs + compact trace.jsonl + (mtime_ns, size) stat cache."""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc = _make_fake_toolchain(root / "tc", "v4.36.0")
            layer_dir = _make_fake_layer(root / "layers" / "base", "v4.36.0")
            fake_lsp = _write_fake_lsp_server(root / "fake_lsp.py")
            trace_jsonl = root / "trace" / "requests.jsonl"
            blob_dir = root / "trace" / "blobs"
            srv, t, cli = self._start_server(
                root,
                layers=(TrustedBaseLayer(name="base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc},
                fake_lsp=fake_lsp,
                trace_jsonl=trace_jsonl,
                trace_blob_dir=blob_dir,
                auto_materialize=True,
            )
            try:
                # Build a 600-file synthetic project (> TRACE_INLINE_MANIFEST_MAX_FILES=500 & > chunk_files=64).
                proj = root / "big-repo"
                proj.mkdir()
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (proj / meta).write_bytes((layer_dir / meta).read_bytes())
                mod_dir = proj / "Big"
                mod_dir.mkdir()
                for i in range(600):
                    (mod_dir / f"M{i:04d}.lean").write_text(f"def val_{i} : Nat := {i}\n", encoding="utf-8")

                cache_file = root / "scan-cache.json"
                manifest, blobs_by_sha, keep_dirs = scan_workspace_manifest(proj, stat_cache_path=cache_file)
                self.assertEqual(len(manifest), 603)
                self.assertTrue(cache_file.is_file())

                # Modify 1 file and verify stat cache detects exact change.
                (mod_dir / "M0042.lean").write_text("def val_42 : Nat := 9999\n", encoding="utf-8")
                manifest2, blobs2, _ = scan_workspace_manifest(proj, stat_cache_path=cache_file)
                self.assertNotEqual(manifest["Big/M0042.lean"], manifest2["Big/M0042.lean"])
                self.assertEqual(manifest["Big/M0000.lean"], manifest2["Big/M0000.lean"])

                # Upload using small chunks (chunk_files=64) to force multi-chunk POST /v1/blobs.
                res = cli.sync_manifest(
                    "ws-big",
                    toolchain="v4.36.0",
                    base_layer="base",
                    manifest=manifest2,
                    blob_lookup=lambda sha: blobs2[sha].read_bytes(),
                    keep_dirs=keep_dirs,
                    chunk_files=64,
                )
                self.assertTrue(res["applied"])
                self.assertEqual(len(res["written"]), 600)

                # Verify trace.jsonl stayed compact (used manifest_blob_sha256, NOT inline 600-entry manifest!).
                rows = [json.loads(ln) for ln in trace_jsonl.read_text(encoding="utf-8").splitlines()]
                blob_posts = [r for r in rows if r["path"] == "/v1/blobs"]
                self.assertGreaterEqual(len(blob_posts), 9)  # 600 / 64 >= 9 chunks
                sync_applied = [
                    r for r in rows if r["action"] == "sync" and r["meta"].get("file_count") == 603
                ]
                self.assertEqual(len(sync_applied), 1)
                meta = sync_applied[0]["meta"]
                self.assertNotIn("manifest", meta)
                self.assertIn("manifest_blob_sha256", meta)
                self.assertEqual(meta["written_count"], 600)
                self.assertLessEqual(len(meta["written"]), 50)
                # Verify the manifest blob itself was saved losslessly in blob_dir.
                msha = meta["manifest_blob_sha256"]
                mpath = blob_dir / msha[:2] / msha
                self.assertTrue(mpath.is_file())
                self.assertEqual(len(json.loads(mpath.read_text(encoding="utf-8"))), 603)
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_analyze_transitive_local_dag_with_cycle_and_srcdir(self) -> None:
        """Trap 6: transitive DAG walk respects lakefile.lean srcDir and survives import cycles."""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc = _make_fake_toolchain(root / "tc", "v4.36.0")
            layer_dir = _make_fake_layer(root / "layers" / "base", "v4.36.0")
            # Seed one ready upstream olean and one missing upstream source.
            ready_olean = layer_dir / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib" / "Ready.olean"
            ready_olean.parent.mkdir(parents=True, exist_ok=True)
            ready_olean.write_bytes(b"olean")
            miss_up = layer_dir / ".lake" / "packages" / "mathlib" / "Mathlib" / "MissingUp.lean"
            miss_up.parent.mkdir(parents=True, exist_ok=True)
            miss_up.write_text("def u := 1\n", encoding="utf-8")

            fake_lsp = _write_fake_lsp_server(root / "fake_lsp.py")
            srv, t, cli = self._start_server(
                root,
                layers=(TrustedBaseLayer(name="base", toolchain="v4.36.0", path=layer_dir, allow_metadata_overlay=True),),
                toolchains={"v4.36.0": tc},
                fake_lsp=fake_lsp,
            )
            try:
                proj = root / "dag-proj"
                proj.mkdir()
                (proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
                (proj / "lakefile.lean").write_text('package dag where\n  srcDir := "src"\n', encoding="utf-8")
                (proj / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}\n', encoding="utf-8")
                sdir = proj / "src" / "Dag"
                sdir.mkdir(parents=True)
                (sdir / "Top.lean").write_text(
                    "import Dag.A\nimport Mathlib.Ready\nimport Bogus.Nope\ndef top := 1\n", encoding="utf-8"
                )
                (sdir / "A.lean").write_text("import Dag.B\nimport Mathlib.MissingUp\ndef a := 1\n", encoding="utf-8")
                (sdir / "B.lean").write_text("import Dag.A\ndef b := 1\n", encoding="utf-8")  # Cycle!

                cli.sync("ws-dag", proj, toolchain="v4.36.0", base_layer="base")
                report = cli.analyze("ws-dag", files=["src/Dag/Top.lean"])
                self.assertEqual(report["ready_count"], 1)
                self.assertEqual(report["missing_local"], ["Dag.A", "Dag.B"])
                self.assertEqual(report["missing_upstream"], ["Mathlib.MissingUp"])
                self.assertEqual(report["unknown_imports"], ["Bogus.Nope"])
                self.assertTrue(report["cold_local_closure"])
                self.assertEqual(report["recommended_build_targets"], ["Dag.Top"])
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_ensure_environment_dynamic_toolchain_advisory_and_url_security(self) -> None:
        """Trap 5: dynamic toolchain unpack, 409 capacity_advisory, force override, and URL allowlist."""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc36 = _make_fake_toolchain(root / "tc36", "v4.36.0")
            layer36 = _make_fake_layer(root / "layers" / "base36", "v4.36.0")
            fake_lsp = _write_fake_lsp_server(root / "fake_lsp.py")

            # Pack a fake v4.37.0 toolchain tarball in toolchain_packs_dir.
            packs_dir = root / "tc-packs"
            packs_dir.mkdir()
            tc37_src = _make_fake_toolchain(root / "tc37-src", "v4.37.0")
            with tarfile.open(packs_dir / "toolchain-v4.37.0.tar", "w") as tf:
                tf.add(tc37_src, arcname="v4.37.0")

            # Also pack a malicious traversal tarball to verify rejection.
            with tarfile.open(packs_dir / "toolchain-v4.99.0.tar", "w") as tf:
                info = tarfile.TarInfo(name="../escape.txt")
                data = b"boom"
                info.size = len(data)
                tf.addfile(info, io.BytesIO(data))

            mem_state = {"bytes": 55 * (1024**3)}  # 55/64 GiB = 85.9% > 75% ensure threshold!

            def fake_env_builder(env_dir: Path, toolchain: str, packages, lean_home: Path, fetch_cache: bool) -> None:
                (env_dir / "lean-toolchain").write_text(f"leanprover/lean4:{toolchain}\n", encoding="utf-8")
                (env_dir / "lakefile.toml").write_text('name = "lk_env"\n', encoding="utf-8")
                (env_dir / "lake-manifest.json").write_text(
                    json.dumps({"version": "1.1.0", "packages": [{"name": p["name"], "rev": p["rev"]} for p in packages]}),
                    encoding="utf-8",
                )
                (env_dir / ".lake" / "packages" / "mathlib").mkdir(parents=True, exist_ok=True)

            srv, t, cli = self._start_server(
                root,
                layers=(TrustedBaseLayer(name="base36", toolchain="v4.36.0", path=layer36),),
                toolchains={"v4.36.0": tc36},
                fake_lsp=fake_lsp,
                toolchain_packs_dir=packs_dir,
                mem_gb=64,
                memory_reader=lambda: mem_state["bytes"],
                env_builder=fake_env_builder,
            )
            try:
                # 1. Untrusted URL rejected (400).
                with self.assertRaises(ClientApiError) as bad_url:
                    cli.ensure_environment(
                        toolchain="v4.37.0",
                        packages=[{"name": "mathlib", "url": "http://evil.example/mathlib.git", "rev": "abcdef1234567"}],
                    )
                self.assertEqual(bad_url.exception.status, 400)
                self.assertEqual(bad_url.exception.code, "untrusted_upstream_url")

                # 2. High memory triggers 409 capacity_advisory when force=False.
                pkg_spec = [
                    {
                        "name": "mathlib",
                        "url": "https://github.com/leanprover-community/mathlib4.git",
                        "rev": "b19a33db1234",
                    }
                ]
                with self.assertRaises(ClientApiError) as adv_err:
                    cli.ensure_environment(toolchain="v4.37.0", packages=pkg_spec, force=False)
                self.assertEqual(adv_err.exception.status, 409)
                self.assertEqual(adv_err.exception.code, "capacity_advisory")
                self.assertIn("options", adv_err.exception.details)

                # 3. Malicious tar traversal rejected.
                with self.assertRaises(ClientApiError) as tar_err:
                    cli.ensure_environment(toolchain="v4.99.0", packages=pkg_spec, force=True)
                self.assertEqual(tar_err.exception.code, "invalid_toolchain_pack")

                # 4. With force=True (or lower RAM), dynamically unpacks v4.37.0 and creates reusable layer.
                created = cli.ensure_environment(toolchain="v4.37.0", packages=pkg_spec, name="stacks-env", force=True)
                self.assertFalse(created["reused"])
                self.assertEqual(created["layer"]["name"], "stacks-env")
                self.assertEqual(created["layer"]["toolchain"], "v4.37.0")
                self.assertTrue(created["layer"]["trusted_for_materialize"])
                self.assertTrue(created["layer"]["allow_metadata_overlay"])

                # 5. Second ensure with identical/subset pins returns reused=True immediately!
                reused = cli.ensure_environment(toolchain="v4.37.0", packages=pkg_spec, force=False)
                self.assertTrue(reused["reused"])
                self.assertEqual(reused["layer"]["name"], "stacks-env")
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_advise_cluster_capacity_recommendations(self) -> None:
        sinfo_sample = "ckpt-all|up|330|1000/5800/0/6800\ncpu-g2|up|40|110/20/0/130\n"
        squeue_busy = "101|cpu-g2|labmate1|RUNNING|96|500G\n102|cpu-g2|labmate2|PENDING|16|110G\n"
        # 1. Existing compatible layer -> reuse_current_node.
        adv1 = advise_cluster_capacity(
            server_health={"scratch_free_bytes": 500 * 1024**3, "memory_used_bytes": 20 * 1024**3, "memory_soft_limit_bytes": 100 * 1024**3},
            server_layers=[{"name": "uwc", "toolchain": "v4.36.0", "packages": {"mathlib": "aaaa1111"}}],
            requested_toolchain="v4.36.0",
            requested_packages={"mathlib": "aaaa1111"},
            sinfo_output=sinfo_sample,
            squeue_output=squeue_busy,
            current_user="me",
        )
        self.assertEqual(adv1.recommendation, "reuse_current_node")

        # 2. Ample headroom on current node -> ensure_on_current_node.
        adv2 = advise_cluster_capacity(
            server_health={"scratch_free_bytes": 500 * 1024**3, "memory_used_bytes": 20 * 1024**3, "memory_soft_limit_bytes": 100 * 1024**3, "warm_lsp_sessions": 2, "max_lsp_sessions": 6, "active_builds": 0},
            server_layers=[{"name": "uwc", "toolchain": "v4.36.0", "packages": {"mathlib": "aaaa1111"}}],
            requested_toolchain="v4.37.0",
            requested_packages={"mathlib": "bbbb2222"},
            sinfo_output=sinfo_sample,
            squeue_output=squeue_busy,
            current_user="me",
        )
        self.assertEqual(adv2.recommendation, "ensure_on_current_node")

        # 3. Tight headroom + ckpt-all idle + labmates on cpu-g2 -> launch_overflow_node_on_ckpt_all.
        adv3 = advise_cluster_capacity(
            server_health={"scratch_free_bytes": 10 * 1024**3, "memory_used_bytes": 96 * 1024**3, "memory_soft_limit_bytes": 102 * 1024**3, "warm_lsp_sessions": 6, "max_lsp_sessions": 6, "active_builds": 2},
            server_layers=[],
            requested_toolchain="v4.37.0",
            sinfo_output=sinfo_sample,
            squeue_output=squeue_busy,
            current_user="me",
        )
        self.assertEqual(adv3.recommendation, "launch_overflow_node_on_ckpt_all")
        self.assertTrue(adv3.slurm_available)
        self.assertEqual(adv3.account_jobs["labmate_running_cpus"], 96)

        # 4. Oversubscribed LSP churn: busy_lsp == max_lsp even while warm_lsp transiently dips (< max_lsp) and active_builds == 0.
        adv4 = advise_cluster_capacity(
            server_health={
                "scratch_free_bytes": 900 * 1024**3,
                "memory_used_bytes": 18 * 1024**3,
                "memory_soft_limit_bytes": 102 * 1024**3,
                "warm_lsp_sessions": 4,
                "busy_lsp_sessions": 6,
                "max_lsp_sessions": 6,
                "active_builds": 0,
            },
            server_layers=[],
            requested_toolchain="v4.37.0",
            sinfo_output=sinfo_sample,
            squeue_output=squeue_busy,
            current_user="me",
        )
        self.assertEqual(adv4.recommendation, "launch_overflow_node_on_ckpt_all")
        self.assertIn("LSP pool saturated", adv4.reason)

        # 5. Idle warm sessions (warm == max, busy == 0, active_builds == 0) should NOT trigger false overflow.
        adv5 = advise_cluster_capacity(
            server_health={
                "scratch_free_bytes": 900 * 1024**3,
                "memory_used_bytes": 18 * 1024**3,
                "memory_soft_limit_bytes": 102 * 1024**3,
                "warm_lsp_sessions": 6,
                "busy_lsp_sessions": 0,
                "max_lsp_sessions": 6,
                "active_builds": 0,
            },
            server_layers=[],
            requested_toolchain="v4.37.0",
            sinfo_output=sinfo_sample,
            squeue_output=squeue_busy,
            current_user="me",
        )
        self.assertEqual(adv5.recommendation, "ensure_on_current_node")

    def test_synthetic_env_precloses_proofwidgets_with_slash_target(self) -> None:
        """Regression test for v2 stress catch: Lake package target uses `/` not `:`."""
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc = _make_fake_toolchain(root / "tc", "v4.37.0")
            layer_dir = _make_fake_layer(root / "layers" / "base", "v4.37.0")
            fake_lsp = _write_fake_lsp_server(root / "fake_lsp.py")
            srv, t, _cli = self._start_server(
                root,
                layers=(TrustedBaseLayer(name="base", toolchain="v4.37.0", path=layer_dir),),
                toolchains={"v4.37.0": tc},
                fake_lsp=fake_lsp,
            )
            recorded_cmds: list[list[str]] = []

            def fake_run_trusted(cwd, log_path, cmd, **kwargs):
                recorded_cmds.append(list(cmd))
                if list(cmd) == ["lake", "update"]:
                    (Path(cwd) / ".lake" / "packages" / "proofwidgets").mkdir(parents=True, exist_ok=True)
                return 0

            try:
                env_dir = root / "synthetic-env"
                env_dir.mkdir()
                with mock.patch("lean_klone.server.run_trusted_command", side_effect=fake_run_trusted):
                    srv.engine._default_build_synthetic_env(
                        env_dir,
                        "v4.37.0",
                        [{"name": "mathlib", "url": "https://github.com/leanprover-community/mathlib4.git", "rev": "a" * 40}],
                        tc,
                        True,
                    )
                self.assertIn(["lake", "--old", "build", "proofwidgets/widgetPackageLock"], recorded_cmds)
                self.assertNotIn(["lake", "--old", "build", "proofwidgets:widgetPackageLock"], recorded_cmds)
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_deleted_module_closes_open_lsp_files_preventing_ghost_olean(self) -> None:
        """Regression test for live Phase C catch: purging deleted .olean closes open LSP FileWorkers."""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc = _make_fake_toolchain(root / "tc", "v4.36.0")
            layer_dir = _make_fake_layer(root / "layers" / "base", "v4.36.0")
            fake_lsp = _write_fake_lsp_server(root / "fake_lsp.py")
            srv, t, cli = self._start_server(
                root,
                layers=(TrustedBaseLayer(name="base", toolchain="v4.36.0", path=layer_dir),),
                toolchains={"v4.36.0": tc},
                fake_lsp=fake_lsp,
            )
            try:
                proj = root / "ghost-proj"
                proj.mkdir()
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (proj / meta).write_bytes((layer_dir / meta).read_bytes())
                (proj / "Pkg").mkdir()
                (proj / "Pkg" / "Helper.lean").write_text("def x := 1\n", encoding="utf-8")
                (proj / "Pkg" / "User.lean").write_text("import Pkg.Helper\n#check x\n", encoding="utf-8")

                cli.sync("ws-ghost", proj, toolchain="v4.36.0", base_layer="base")
                # Seed a compiled `.olean` for Helper and open User.lean in warm LSP.
                ws_dir = root / "srv" / "workspaces" / "ws-ghost"
                olean = ws_dir / ".lake" / "build" / "lib" / "lean" / "Pkg" / "Helper.olean"
                olean.parent.mkdir(parents=True, exist_ok=True)
                olean.write_bytes(b"fake-olean")
                cli.check("ws-ghost", ["Pkg/User.lean"])
                entry = srv.engine._lsp_pool._entries.get("ws-ghost")
                self.assertIsNotNone(entry)
                self.assertEqual(len(entry.session._versions), 1)

                # Delete Helper.lean and sync -> must purge `.olean` AND send didClose for User.lean!
                (proj / "Pkg" / "Helper.lean").unlink()
                res = cli.sync("ws-ghost", proj, toolchain="v4.36.0", base_layer="base")
                self.assertTrue(res["purged_artifacts"])
                self.assertFalse(olean.exists())
                # Verify the warm LSP session closed open documents so next check re-runs setup-file.
                self.assertEqual(len(entry.session._versions), 0)
            finally:
                srv.close()
                t.join(timeout=5.0)


if __name__ == "__main__":
    unittest.main()
