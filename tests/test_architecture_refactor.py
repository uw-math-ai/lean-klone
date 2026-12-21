"""Contract and architecture regression tests for typed trust layers, lexical hygiene,
hermetic closure validation, public_only interface warnings, blame classification,
and WorkspaceCustodian lifecycle ownership.
"""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import time
import unittest

from lean_klone.client import ClientApiError, CompileServerClient
from lean_klone.custodian import WorkspaceCustodian, file_uses_module_system
from lean_klone.http_api import CompileHttpServer
from lean_klone.server import ServerConfig
from lean_klone.store import (
    ApiError,
    LayerSpec,
    TrustedBaseLayer,
    UntrustedDerivedLayer,
    UpstreamMaterializer,
    detect_layer_artifact_mode,
    validate_hermetic_project_closure,
)
from lean_klone.validation import ValidationError

from tests.test_server import FAKE_SERVER_LSP


def _make_fake_toolchain(root: Path, toolchain: str = "v4.36.0") -> Path:
    tc = root / toolchain
    (tc / "bin").mkdir(parents=True, exist_ok=True)
    (tc / "bin" / "lean").write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
    os.chmod(tc / "bin" / "lean", 0o755)
    return tc


def _make_layer(layer_dir: Path, toolchain: str = "v4.36.0", *, public_only: bool = False) -> Path:
    pkg_lib = layer_dir / ".lake" / "packages" / "dep" / ".lake" / "build" / "lib" / "lean"
    pkg_lib.mkdir(parents=True, exist_ok=True)
    (layer_dir / ".lake" / "packages" / "dep" / "Dep.lean").write_text("def depVal : Nat := 1\n", encoding="utf-8")
    (pkg_lib / "Dep.olean").write_bytes(b"olean-pub")
    if not public_only:
        (pkg_lib / "Dep.olean.private").write_bytes(b"olean-priv")
    (layer_dir / ".lake" / "build" / "lib" / "lean").mkdir(parents=True, exist_ok=True)
    (layer_dir / "lean-toolchain").write_text(f"leanprover/lean4:{toolchain}\n", encoding="utf-8")
    (layer_dir / "lakefile.toml").write_text('name = "Base"\n', encoding="utf-8")
    (layer_dir / "lake-manifest.json").write_text(
        '{"version": "1.1.0", "packages": [{"name": "dep", "rev": "11112222"}]}\n',
        encoding="utf-8",
    )
    return layer_dir


class TestTypedLayersAndLexicalHygiene(unittest.TestCase):
    def test_layer_hierarchy_is_abstract_and_statically_typed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            base_dir = _make_layer(root / "base", public_only=False)
            pub_dir = _make_layer(root / "pub", public_only=True)

            # LayerSpec is abstract and cannot be instantiated directly.
            with self.assertRaises(TypeError):
                LayerSpec(name="base", toolchain="v4.36.0", path=base_dir)

            t_layer = TrustedBaseLayer(name="base", toolchain="v4.36.0", path=base_dir)
            self.assertTrue(t_layer.trusted_for_materialize)
            self.assertEqual(t_layer.artifact_mode, "full")
            self.assertEqual(t_layer.to_dict()["layer_kind"], "trusted_base")

            u_layer = UntrustedDerivedLayer(name="derived", toolchain="v4.36.0", path=pub_dir)
            self.assertFalse(u_layer.trusted_for_materialize)
            self.assertEqual(u_layer.artifact_mode, "public_only")
            self.assertEqual(u_layer.to_dict()["layer_kind"], "untrusted_derived")

            # Boolean trust overrides and cross-variant fields are statically unrepresentable.
            with self.assertRaises(TypeError):
                TrustedBaseLayer(name="bad1", toolchain="v4.36.0", path=base_dir, trusted_for_materialize=False)  # type: ignore[call-arg]
            with self.assertRaises(TypeError):
                UntrustedDerivedLayer(name="bad2", toolchain="v4.36.0", path=base_dir, trusted_for_materialize=True)  # type: ignore[call-arg]
            with self.assertRaises(TypeError):
                UntrustedDerivedLayer(name="bad3", toolchain="v4.36.0", path=base_dir, lake_config_file=root / "x.toml")  # type: ignore[call-arg]

            # UpstreamMaterializer refuses UntrustedDerivedLayer directly with layer_contract blame.
            tc = _make_fake_toolchain(root / "tc")
            mat = UpstreamMaterializer(
                root / "work",
                inbox=None,
                default_lake_config_file=None,
                toolchain_resolver=lambda _: tc,
                layer_resolver=lambda _: None,
            )
            with self.assertRaises(ApiError) as err:
                mat._get_lock_and_stage(u_layer)  # type: ignore[arg-type]
            self.assertEqual(err.exception.status, 403)
            self.assertEqual(err.exception.code, "untrusted_layer_for_materialize")
            self.assertEqual(err.exception.blame, "layer_contract")

    def test_lexical_lake_config_does_not_leak_between_layers(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc = _make_fake_toolchain(root / "tc")
            cfg_a = root / "lake-a.toml"
            cfg_global = root / "lake-global.toml"
            cfg_a.write_text("# A\n", encoding="utf-8")
            cfg_global.write_text("# global\n", encoding="utf-8")

            dir_a = _make_layer(root / "layer-a")
            dir_b = _make_layer(root / "layer-b")
            dir_c = _make_layer(root / "layer-c")
            # Remove Dep.olean so ensure_modules invokes _materialize_in_stage.
            for d in (dir_a, dir_b, dir_c):
                (d / ".lake" / "packages" / "dep" / ".lake" / "build" / "lib" / "lean" / "Dep.olean").unlink()

            layer_a = TrustedBaseLayer(name="a", toolchain="v4.36.0", path=dir_a, lake_config_file=cfg_a)
            layer_b = TrustedBaseLayer(
                name="b", toolchain="v4.36.0", path=dir_b, allow_metadata_overlay=True, lake_config_file=None
            )
            layer_c = TrustedBaseLayer(
                name="c", toolchain="v4.36.0", path=dir_c, allow_metadata_overlay=False, lake_config_file=None
            )
            layers_map = {
                (l.toolchain, l.name): l for l in (layer_a, layer_b, layer_c)
            }
            mat = UpstreamMaterializer(
                root / "work",
                inbox=None,
                default_lake_config_file=cfg_global,
                toolchain_resolver=lambda _: tc,
                layer_resolver=lambda k: layers_map.get(k),
            )

            seen_cfgs: list[tuple[str, Path | None]] = []

            def _fake_materialize(stage_dir, lean_home, modules, *, cpu_slice, timeout_s, lake_config_file):
                seen_cfgs.append((stage_dir.name, lake_config_file))

            mat._materialize_in_stage = _fake_materialize  # type: ignore[method-assign]

            for lyr in (layer_a, layer_b, layer_c):
                ws = WorkspaceCustodian(workspace_id=f"ws-{lyr.name}", layer=lyr, path=lyr.path)
                mat.ensure_modules(ws, ["Dep"], cpu_slice=(0,), timeout_s=10.0)

            by_name = dict(seen_cfgs)
            self.assertEqual(by_name["a-v4.36.0"], cfg_a)
            self.assertIsNone(by_name["b-v4.36.0"])  # overlay synthetic env must NOT inherit global lake_config
            self.assertEqual(by_name["c-v4.36.0"], cfg_global)


class TestHermeticClosureAndInterfaceWarnings(unittest.TestCase):
    def test_validate_hermetic_project_closure_flags_parent_escapes(self) -> None:
        good_toml = b'name = "Good"\n[[require]]\nname = "sub"\npath = "sub/pkg"\n'
        self.assertEqual(validate_hermetic_project_closure(toml_bytes=good_toml), [])

        bad_toml = b'name = "Bad"\n[[require]]\nname = "cond"\npath = "../conditional"\n'
        bad_mf = b'{"version":"1.1.0","packages":[{"name":"cond","dir":"./../conditional"}]}\n'
        escapes = validate_hermetic_project_closure(toml_bytes=bad_toml, manifest_bytes=bad_mf)
        self.assertEqual(len(escapes), 2)
        self.assertTrue(any("lakefile.toml:cond=../conditional" == e for e in escapes))
        self.assertTrue(any("lake-manifest.json:cond=./../conditional" == e for e in escapes))

    def test_file_uses_module_system_and_artifact_mode_detection(self) -> None:
        self.assertTrue(file_uses_module_system("/- doc /- nested -/ -/\n-- comment\n\nmodule\nimport Dep\n"))
        self.assertFalse(file_uses_module_system("-- no module keyword\nimport Dep\n"))
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            pub_dir = _make_layer(root / "pub", public_only=True)
            full_dir = _make_layer(root / "full", public_only=False)
            self.assertEqual(detect_layer_artifact_mode(pub_dir), "public_only")
            self.assertEqual(detect_layer_artifact_mode(full_dir), "full")
            # Mixed layer (e.g., CFSG: small dep has .olean.private, main dep is public_only) -> public_only.
            mixed_dir = _make_layer(root / "mixed", public_only=False)
            pub_pkg = mixed_dir / ".lake" / "packages" / "z_main" / ".lake" / "build" / "lib" / "lean"
            pub_pkg.mkdir(parents=True, exist_ok=True)
            (pub_pkg / "Main.olean").write_bytes(b"olean-pub")
            self.assertEqual(detect_layer_artifact_mode(mixed_dir), "public_only")

    def test_server_sync_rejects_escaping_path_dep_and_analyze_warns_public_only(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc = _make_fake_toolchain(root / "tc")
            pub_dir = _make_layer(root / "layers" / "pub", public_only=True)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            sock = root / "srv" / "server.sock"

            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(TrustedBaseLayer(name="pub", toolchain="v4.36.0", path=pub_dir, allow_metadata_overlay=True),),
                toolchains={"v4.36.0": tc},
                isolated=False,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.log")),
                build_slots=1,
                max_lsp_sessions=2,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)

                # 1. Non-hermetic ../ path dep in overlay lakefile.toml fails BEFORE disk write.
                bad_proj = root / "bad-proj"
                bad_proj.mkdir()
                (bad_proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
                (bad_proj / "lakefile.toml").write_text(
                    'name = "Bad"\n[[require]]\nname = "cond"\npath = "../conditional"\n',
                    encoding="utf-8",
                )
                (bad_proj / "lake-manifest.json").write_text(
                    '{"version": "1.1.0", "packages": []}\n',
                    encoding="utf-8",
                )
                (bad_proj / "Bad.lean").write_text("def x := 1\n", encoding="utf-8")

                with self.assertRaises(ClientApiError) as sync_err:
                    cli.sync("ws-bad", bad_proj, toolchain="v4.36.0", base_layer="pub", allow_metadata_overlay=True)
                self.assertEqual(sync_err.exception.status, 400)
                self.assertEqual(sync_err.exception.code, "non_hermetic_path_dependency")
                self.assertFalse((root / "srv" / "workspaces" / "ws-bad" / "Bad.lean").exists())

                # 2. public_only layer warns on non-module file importing upstream Dep, silent on `module` file.
                good_proj = root / "good-proj"
                good_proj.mkdir()
                (good_proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
                (good_proj / "lakefile.toml").write_text('name = "Good"\n', encoding="utf-8")
                (good_proj / "lake-manifest.json").write_text(
                    '{"version": "1.1.0", "packages": [{"name": "dep", "rev": "11112222"}]}\n',
                    encoding="utf-8",
                )
                (good_proj / "NonMod.lean").write_text("import Dep\ndef a := depVal\n", encoding="utf-8")
                (good_proj / "GoodMod.lean").write_text("module\npublic import Dep\ndef b := depVal\n", encoding="utf-8")

                cli.sync("ws-good", good_proj, toolchain="v4.36.0", base_layer="pub", allow_metadata_overlay=True)
                an_nonmod = cli.analyze("ws-good", files=["NonMod.lean"])
                self.assertEqual(len(an_nonmod["interface_warnings"]), 1)
                self.assertIn("public_only", an_nonmod["interface_warnings"][0])
                self.assertIn(".olean.private", an_nonmod["interface_warnings"][0])

                an_mod = cli.analyze("ws-good", files=["GoodMod.lean"])
                self.assertEqual(an_mod["interface_warnings"], [])
            finally:
                srv.close()
                t.join(timeout=5.0)


class TestBlameCustodianAndInboxThreads(unittest.TestCase):
    def test_api_error_blame_classification(self) -> None:
        cases = [
            (ApiError(400, "invalid_path", "bad"), "client_contract"),
            (ApiError(409, "metadata_change_requires_layer_rebuild", "drift"), "client_contract"),
            (ApiError(403, "untrusted_layer_for_materialize", "untrusted"), "layer_contract"),
            (ApiError(400, "non_hermetic_path_dependency", "escape"), "layer_contract"),
            (ApiError(404, "unknown_layer", "missing"), "layer_contract"),
            (ApiError(409, "capacity_advisory", "tight"), "capacity_advisory"),
            (ApiError(503, "worker_oom_killed", "oom"), "host_fault"),
            (ApiError(507, "scratch_full", "enospc"), "host_fault"),
            (ApiError(409, "workspace_busy", "busy"), "host_fault"),
        ]
        for err, expected_blame in cases:
            self.assertEqual(err.blame, expected_blame)
            self.assertEqual(err.to_dict()["error"]["blame"], expected_blame)

    def test_workspace_custodian_reclaim_cancels_builds_evicts_lsp_and_is_idempotent(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc = _make_fake_toolchain(root / "tc")
            base_dir = _make_layer(root / "layers" / "base")
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            sock = root / "srv" / "server.sock"

            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=(TrustedBaseLayer(name="base", toolchain="v4.36.0", path=base_dir),),
                toolchains={"v4.36.0": tc},
                isolated=False,
                lsp_server_argv=(sys.executable, str(fake_lsp), str(root / "lsp.log")),
                build_slots=1,
                max_lsp_sessions=2,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                proj = root / "proj"
                proj.mkdir()
                for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    (proj / meta).write_bytes((base_dir / meta).read_bytes())
                (proj / "A.lean").write_text("def a := 1\n", encoding="utf-8")

                cli.sync("ws-cust", proj, toolchain="v4.36.0", base_layer="base")
                cli.check("ws-cust", ["A.lean"])
                self.assertEqual(cli.health()["warm_lsp_sessions"], 1)

                custodian = srv.engine._workspaces["ws-cust"]
                ws_path = custodian.path
                self.assertTrue(ws_path.is_dir())

                cli.delete_workspace("ws-cust")
                self.assertTrue(custodian.reclaimed)
                self.assertFalse(ws_path.exists())
                self.assertEqual(cli.health()["warm_lsp_sessions"], 0)
                self.assertEqual(cli.health()["workspaces"], 0)

                # Idempotent second reclaim returns empty list and never raises.
                self.assertEqual(
                    custodian.reclaim(
                        cancel_builds=lambda ws, r: [],
                        evict_lsp=lambda ws: False,
                        acquire_non_build=lambda ws, w: srv.engine._scheduler.acquire_non_build_access(ws, wait_s=w),
                    ),
                    [],
                )
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_inbox_isolated_defaults_lean_num_threads_from_slurm_cpus_per_task(self) -> None:
        repo_root = Path(__file__).resolve().parent.parent
        inbox = repo_root / "shell" / "inbox"
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            fake_apptainer = root / "fake-apptainer"
            fake_apptainer.write_text("#!/bin/sh\nprintf '%s\\n' \"$@\"\n", encoding="utf-8")
            os.chmod(fake_apptainer, 0o755)
            ws = root / "ws"
            ws.mkdir()
            tc = _make_fake_toolchain(root / "tc")
            sif = root / "fake.sif"
            sif.write_bytes(b"sif")

            base_env = {
                "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
                "LEAN_KLONE_APPTAINER": str(fake_apptainer),
                "LEAN_KLONE_SIF": str(sif),
                "LEAN_KLONE_SCRATCH": str(root / "scr"),
                "LEAN_KLONE_TMPDIR": str(root / "tmp"),
                "LEAN_HOME": str(tc),
                "SLURM_CPUS_PER_TASK": "16",
            }
            res_default = subprocess.run(
                [str(inbox), "--isolated", str(ws), "lean", "--version"],
                env=base_env,
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertIn("LEAN_NUM_THREADS=16", res_default.stdout.splitlines())

            override_env = {**base_env, "LEAN_NUM_THREADS": "4"}
            res_override = subprocess.run(
                [str(inbox), "--isolated", str(ws), "lean", "--version"],
                env=override_env,
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertIn("LEAN_NUM_THREADS=4", res_override.stdout.splitlines())
            self.assertNotIn("LEAN_NUM_THREADS=16", res_override.stdout.splitlines())


if __name__ == "__main__":
    unittest.main()
