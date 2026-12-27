"""Unit tests for Rust `lean-server` daemon resolution, argv translation, Slurm rendering, and CLI dispatch."""

from __future__ import annotations

import contextlib
import io
import json
import os
import socket
import stat
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from lean_klone.cli import main as cli_main
from lean_klone.config import load_config
from lean_klone.proxy import PointerTarget
from lean_klone.rust_backend import (
    DEFAULT_BACKEND,
    ENV_BACKEND,
    ENV_RUST_BIN,
    build_rust_serve_argv,
    exec_rust_daemon,
    resolve_backend,
    resolve_rust_binary,
    run_rust_daemon,
)
from lean_klone.slurm import render_job_script
from lean_klone.validation import ValidationError

REPO_ROOT = Path(__file__).resolve().parents[1]


def _make_exec(path: Path, content: str = "#!/bin/sh\nexit 0\n") -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return path


def _run_cli(argv: list[str], *, env: dict[str, str] | None = None) -> tuple[int, str, str]:
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    cm = mock.patch.dict(os.environ, env, clear=False) if env is not None else contextlib.nullcontext()
    with cm, contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
        rc = cli_main(argv)
    return rc, out_buf.getvalue(), err_buf.getvalue()


class RustBinaryResolutionTests(unittest.TestCase):
    def test_resolve_backend_precedence_and_validation(self) -> None:
        self.assertEqual(resolve_backend(None, env={}), DEFAULT_BACKEND)
        self.assertEqual(resolve_backend(None, env={ENV_BACKEND: "rust"}), "rust")
        self.assertEqual(resolve_backend("python", env={ENV_BACKEND: "rust"}), "python")
        self.assertEqual(resolve_backend("RUST", env={}), "rust")
        with self.assertRaises(ValidationError):
            resolve_backend("wasm", env={})
        with self.assertRaises(ValidationError):
            resolve_backend(None, env={ENV_BACKEND: "bogus"})

    def test_binary_resolution_order_and_errors(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            cli_bin = _make_exec(root / "cli" / "lean-server")
            env_bin = _make_exec(root / "env" / "lean-server")
            asset_root = root / "assets"
            asset_bin = _make_exec(asset_root / "bin" / "lean-server")
            path_bin = _make_exec(root / "path" / "lean-server")

            # 1. Explicit --rust-bin wins over everything.
            found = resolve_rust_binary(
                cli_bin,
                asset_root=asset_root,
                env={ENV_RUST_BIN: str(env_bin), "LEAN_KLONE_ASSET_ROOT": str(asset_root)},
                which_fn=lambda _: str(path_bin),
            )
            self.assertEqual(found, cli_bin.resolve())

            # 2. LEAN_KLONE_RUST_BIN wins over <asset_root>/bin/lean-server and PATH.
            found_env = resolve_rust_binary(
                None,
                asset_root=asset_root,
                env={ENV_RUST_BIN: str(env_bin)},
                which_fn=lambda _: str(path_bin),
            )
            self.assertEqual(found_env, env_bin.resolve())

            # 3. <asset_root>/bin/lean-server wins over PATH (both explicit arg and env var).
            found_asset = resolve_rust_binary(
                None,
                asset_root=asset_root,
                env={},
                which_fn=lambda _: str(path_bin),
            )
            self.assertEqual(found_asset, asset_bin.resolve())

            found_asset_env = resolve_rust_binary(
                None,
                asset_root=None,
                env={"LEAN_KLONE_ASSET_ROOT": str(asset_root)},
                which_fn=lambda _: str(path_bin),
            )
            self.assertEqual(found_asset_env, asset_bin.resolve())

            # 4. PATH fallback when asset_root has no binary.
            empty_assets = root / "empty-assets"
            found_path = resolve_rust_binary(
                None,
                asset_root=empty_assets,
                env={},
                which_fn=lambda name: str(path_bin) if name == "lean-server" else None,
            )
            self.assertEqual(found_path, path_bin.resolve())

            # Missing everywhere raises a clear ValidationError mentioning fallback.
            with self.assertRaises(ValidationError) as missing_ctx:
                resolve_rust_binary(None, asset_root=empty_assets, env={}, which_fn=lambda _: None)
            msg = str(missing_ctx.exception)
            self.assertIn("lean-server", msg)
            self.assertIn("--backend python", msg)

            # Explicit --rust-bin missing or non-executable fails closed (no silent fallback).
            with self.assertRaises(ValidationError) as bad_explicit:
                resolve_rust_binary(
                    root / "does-not-exist",
                    asset_root=asset_root,
                    env={ENV_RUST_BIN: str(env_bin)},
                    which_fn=lambda _: str(path_bin),
                )
            self.assertIn("--rust-bin", str(bad_explicit.exception))

            non_exec = root / "non-exec-bin"
            non_exec.write_text("#!/bin/sh\n", encoding="utf-8")
            non_exec.chmod(0o644)
            with self.assertRaises(ValidationError) as non_exec_ctx:
                resolve_rust_binary(non_exec, asset_root=asset_root, env={}, which_fn=lambda _: str(path_bin))
            self.assertIn("not executable", str(non_exec_ctx.exception))

            # Non-executable LEAN_KLONE_RUST_BIN also fails closed.
            with self.assertRaises(ValidationError) as bad_env_ctx:
                resolve_rust_binary(
                    None,
                    asset_root=asset_root,
                    env={ENV_RUST_BIN: str(non_exec)},
                    which_fn=lambda _: str(path_bin),
                )
            self.assertIn(ENV_RUST_BIN, str(bad_env_ctx.exception))


class RustServeArgvTranslationTests(unittest.TestCase):
    def test_unix_socket_mode_disables_tcp_and_translates_all_flags(self) -> None:
        argv = build_rust_serve_argv(
            "/opt/bin/lean-server",
            work_root="/scr/alice/server/123",
            socket_path="/scr/alice/server/123/api.sock",
            inbox="/scr/alice/server/123/shell/inbox",
            isolated=True,
            base_layers=("uwc=/scr/alice/layers/uwc",),
            layers=("cfsg:v4.36.0=/scr/alice/layers/cfsg", "stacks:v4.37.0=/scr/alice/layers/stacks"),
            toolchains=(
                "v4.36.0=/scr/alice/toolchains/v4.36.0",
                "v4.37.0=/scr/alice/toolchains/v4.37.0",
            ),
            max_lsp_sessions=6,
            max_concurrent_checks=4,
            ephemeral_slots_per_layer=3,
            lsp_threads=2,
            lsp_max_memory_mb=4096,
            lsp_max_heartbeats=500000,
            max_session_mem_mb=12288,
            build_slots=2,
            build_memory_headroom_mb=4096,
            lsp_idle_ttl=600.0,
            file_idle_ttl=90.0,
            workspace_ttl=3600.0,
            ephemeral_cache_size=512,
            metrics_jsonl="/scr/alice/server/123/metrics.jsonl",
            extra_ro_binds=("/scr/alice/shared-a", "/scr/alice/shared-b"),
        )
        self.assertEqual(
            argv,
            [
                "/opt/bin/lean-server",
                "serve",
                "--work-root",
                "/scr/alice/server/123",
                "--socket",
                "/scr/alice/server/123/api.sock",
                "--host",
                "",
                "--port",
                "0",
                "--sandbox",
                "inbox",
                "--inbox",
                "/scr/alice/server/123/shell/inbox",
                "--project",
                "uwc=/scr/alice/layers/uwc",
                "--project",
                "cfsg=/scr/alice/layers/cfsg",
                "--project",
                "stacks=/scr/alice/layers/stacks",
                "--toolchain",
                "v4.36.0=/scr/alice/toolchains/v4.36.0",
                "--toolchain",
                "v4.37.0=/scr/alice/toolchains/v4.37.0",
                "--max-lsp-sessions",
                "6",
                "--max-concurrent-checks",
                "4",
                "--ephemeral-slots",
                "3",
                "--lsp-threads",
                "2",
                "--lsp-max-memory-mb",
                "4096",
                "--lsp-max-heartbeats",
                "500000",
                "--build-slots",
                "2",
                "--max-session-mem-mb",
                "12288",
                "--build-memory-headroom-mb",
                "4096",
                "--lsp-idle-ttl",
                "600.0",
                "--file-idle-ttl",
                "90.0",
                "--workspace-ttl",
                "3600.0",
                "--ephemeral-cache-size",
                "512",
                "--metrics-jsonl",
                "/scr/alice/server/123/metrics.jsonl",
                "--extra-ro-bind",
                "/scr/alice/shared-a",
                "--extra-ro-bind",
                "/scr/alice/shared-b",
            ],
        )

    def test_tcp_with_token_file_and_derived_session_mem_mb(self) -> None:
        argv = build_rust_serve_argv(
            "/usr/local/bin/lean-server",
            work_root="/tmp/ls-work",
            host="127.0.0.1",
            port=8765,
            token_file="/tmp/secret.tok",
            layers=("demo:v4.36.0=/tmp/demo",),
            toolchains=("v4.36.0=/tmp/tc",),
            mem_gb=64,
            max_lsp_session_mem_pct=20,
        )
        self.assertEqual(
            argv,
            [
                "/usr/local/bin/lean-server",
                "serve",
                "--work-root",
                "/tmp/ls-work",
                "--host",
                "127.0.0.1",
                "--port",
                "8765",
                "--token-file",
                "/tmp/secret.tok",
                "--project",
                "demo=/tmp/demo",
                "--toolchain",
                "v4.36.0=/tmp/tc",
                "--max-session-mem-mb",
                "13107",
            ],
        )

    def test_validation_guards(self) -> None:
        with self.assertRaises(ValidationError):
            build_rust_serve_argv("/bin/lean-server", work_root="/tmp/w")
        with self.assertRaises(ValidationError):
            build_rust_serve_argv(
                "/bin/lean-server",
                work_root="/tmp/w",
                host="127.0.0.1",
                port=8765,
                token="abc",
                token_file="/tmp/tok",
            )
        with self.assertRaises(ValidationError):
            build_rust_serve_argv(
                "/bin/lean-server",
                work_root="/tmp/w",
                socket_path="/tmp/w/api.sock",
                sandbox="inbox",
            )
        with self.assertRaises(ValidationError):
            build_rust_serve_argv(
                "/bin/lean-server",
                work_root="/tmp/w",
                socket_path="/tmp/w/api.sock",
                isolated=True,
            )
        with self.assertRaises(ValidationError):
            build_rust_serve_argv(
                "/bin/lean-server",
                work_root="/tmp/w",
                socket_path="/tmp/w/api.sock",
                layers=("missing-equals",),
            )

    def test_exec_rust_daemon_invokes_launcher(self) -> None:
        captured: dict[str, object] = {}

        def fake_exec(exe: str, argv: list[str], env: dict[str, str]) -> int:
            captured["exe"] = exe
            captured["argv"] = argv
            captured["env"] = env
            return 0

        rc = exec_rust_daemon(["/opt/lean-server", "serve", "--work-root", "/tmp/w"], env={"FOO": "bar"}, exec_fn=fake_exec)
        self.assertEqual(rc, 0)
        self.assertEqual(captured["exe"], "/opt/lean-server")
        self.assertEqual(captured["argv"], ["/opt/lean-server", "serve", "--work-root", "/tmp/w"])
        self.assertEqual(captured["env"], {"FOO": "bar"})


class SlurmRustBackendRenderTests(unittest.TestCase):
    def test_compile_server_python_default_vs_rust_backend(self) -> None:
        cfg = load_config(REPO_ROOT / "examples/lean-klone.toml", env={"USER": "alice"})

        # Default (backend="python") renders classic `server run`.
        py_script = render_job_script(
            "compile-server",
            cfg,
            toolchain="v4.36.0",
            base_layer="uw-commons-v4360",
            shell_dir=REPO_ROOT / "shell",
        )
        self.assertIn("server run", py_script)
        self.assertNotIn("SERVER_BACKEND=", py_script)
        res_py = subprocess.run(["bash", "-n"], input=py_script, text=True, capture_output=True)
        self.assertEqual(res_py.returncode, 0, res_py.stderr)

        # Rust backend stages shell/inbox on /scr, runs `lean_klone serve`, and keeps Python fallback selectable.
        rust_script = render_job_script(
            "compile-server",
            cfg,
            profile_name="medium",
            toolchain="v4.36.0",
            base_layer="uw-commons-v4360",
            shell_dir=REPO_ROOT / "shell",
            use_ckpt=True,
            pointer_file="/gscratch/amath/runs/active-server.json",
            backend="rust",
            rust_bin="/gscratch/amath/alice/lean-klone/bin/lean-server",
        )
        res_rs = subprocess.run(["bash", "-n"], input=rust_script, text=True, capture_output=True)
        self.assertEqual(res_rs.returncode, 0, res_rs.stderr)
        self.assertIn("#SBATCH --signal=B:TERM@60", rust_script)
        self.assertIn("#SBATCH --requeue", rust_script)
        self.assertIn('cp -L "$INBOX_SRC" "$SERVER_ROOT/shell/inbox"', rust_script)
        self.assertIn('cp -L "$(dirname "$INBOX_SRC")/env.sh" "$SERVER_ROOT/shell/env.sh"', rust_script)
        self.assertIn('export LEAN_KLONE_ENV_SH="$SERVER_ROOT/shell/env.sh"', rust_script)
        self.assertIn('SERVER_BACKEND="${LEAN_KLONE_BACKEND:-rust}"', rust_script)
        self.assertIn('RUST_BIN="${LEAN_KLONE_RUST_BIN:-/gscratch/amath/alice/lean-klone/bin/lean-server}"', rust_script)
        self.assertIn('"$LEAN_KLONE_PY" -m lean_klone serve \\', rust_script)
        self.assertIn('  --ready-file "$READY_FILE" \\', rust_script)
        self.assertIn('  --job-id "$JOB_ID" \\', rust_script)
        self.assertIn('  --walltime-s "', rust_script)
        self.assertIn('POINTER_FILE="${POINTER_FILE:-/gscratch/amath/runs/active-server.json}"', rust_script)
        self.assertIn('if [[ -n "$POINTER_FILE" ]]; then SERVER_ARGS+=(--pointer-file "$POINTER_FILE"); fi', rust_script)
        self.assertIn('if [[ "$SERVER_BACKEND" == "python" ]]; then', rust_script)
        # Discovery flags must appear outside the Python-only guard.
        py_branch_idx = rust_script.index('if [[ "$SERVER_BACKEND" == "python" ]]; then')
        self.assertLess(
            rust_script.index('POINTER_FILE="${POINTER_FILE:-/gscratch/amath/runs/active-server.json}"'),
            py_branch_idx,
        )

        # Invalid backend / non-compile-server kind rejected cleanly.
        with self.assertRaises(ValidationError):
            render_job_script("compile-server", cfg, toolchain="v4.36.0", base_layer="base", backend="invalid")
        with self.assertRaises(ValidationError):
            render_job_script("pack-repo", cfg, repo="brouwer", backend="rust")
        with self.assertRaises(ValidationError):
            render_job_script("compile-server", cfg, toolchain="v4.36.0", base_layer="base", backend="rust", rust_bin="  ")

    def test_compile_server_rust_script_stages_inbox_and_supports_python_fallback(self) -> None:
        cfg = load_config(REPO_ROOT / "examples/lean-klone.toml", env={"USER": "alice"})
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            shell_dir = root / "shell"
            shell_dir.mkdir()
            (shell_dir / "env.sh").write_text(
                "sif_setup() { :; }\n"
                "lk_timer_start() { :; }\n"
                "lk_timer_end() { :; }\n"
                f'toolchain_setup() {{ export LEAN_HOME="{root}/tc"; }}\n'
                f'base_layer_setup() {{ export LEAN_KLONE_BASE_LAYER="{root}/layer"; }}\n',
                encoding="utf-8",
            )
            _make_exec(shell_dir / "inbox", "#!/usr/bin/env bash\nexit 0\n")

            args_file = root / "argv.json"
            fake_py = _make_exec(
                root / "fake_py.py",
                f"#!{sys.executable}\n"
                "import json, os, pathlib, sys\n"
                "inbox_path = pathlib.Path(sys.argv[sys.argv.index('--inbox') + 1])\n"
                "rec = {\n"
                "    'argv': sys.argv[1:],\n"
                "    'inbox_exists': inbox_path.is_file(),\n"
                "    'env_sh': os.environ.get('LEAN_KLONE_ENV_SH'),\n"
                "    'env_sh_exists': pathlib.Path(os.environ.get('LEAN_KLONE_ENV_SH', '')).is_file(),\n"
                "}\n"
                f"pathlib.Path({str(args_file)!r}).write_text(json.dumps(rec), encoding='utf-8')\n",
            )

            script = render_job_script(
                "compile-server",
                cfg,
                toolchain="v4.36.0",
                base_layer="uw-commons-v4360",
                shell_dir=shell_dir,
                pointer_file=str(root / "active-server.json"),
                backend="rust",
                rust_bin="/opt/bin/lean-server",
            )
            script_path = root / "rust-server.job"
            script_path.write_text(script, encoding="utf-8")

            base_env = {
                **os.environ,
                "SLURM_JOB_ID": "4242",
                "LEAN_KLONE_PROJECT_ROOT": str(root / "proj"),
                "LEAN_KLONE_SCRATCH": str(root / "scr"),
                "LEAN_KLONE_ASSET_ROOT": str(root / "assets"),
                "LEAN_KLONE_PY": str(fake_py),
            }
            base_env.pop(ENV_BACKEND, None)
            base_env.pop(ENV_RUST_BIN, None)

            # 1. Default executes with --backend rust, node-local staged shell/inbox, and discovery flags.
            res_rust = subprocess.run(["bash", str(script_path)], env=base_env, capture_output=True, text=True)
            self.assertEqual(res_rust.returncode, 0, res_rust.stderr)
            rec_rust = json.loads(args_file.read_text(encoding="utf-8"))
            argv_rust = rec_rust["argv"]
            self.assertTrue(rec_rust["inbox_exists"])
            self.assertTrue(rec_rust["env_sh_exists"])
            self.assertIn("/scr/server/4242/shell/inbox", argv_rust[argv_rust.index("--inbox") + 1])
            self.assertEqual(argv_rust[argv_rust.index("--backend") + 1], "rust")
            self.assertEqual(argv_rust[argv_rust.index("--rust-bin") + 1], "/opt/bin/lean-server")
            self.assertIn("--ready-file", argv_rust)
            self.assertIn("--job-id", argv_rust)
            self.assertIn("--walltime-s", argv_rust)
            self.assertIn("--pointer-file", argv_rust)
            self.assertEqual(argv_rust[argv_rust.index("--pointer-file") + 1], str(root / "active-server.json"))
            # Python-only flags must not be passed in Rust mode.
            self.assertNotIn("--max-open-files", argv_rust)
            self.assertNotIn("--min-scratch-free-gb", argv_rust)
            self.assertNotIn("--min-ensure-scratch-free-gb", argv_rust)
            self.assertNotIn("--toolchain-packs-dir", argv_rust)
            self.assertNotIn("--idle-timeout", argv_rust)

            # 2. Setting LEAN_KLONE_BACKEND=python falls back to Python with full Python flags.
            res_py = subprocess.run(
                ["bash", str(script_path)],
                env={**base_env, ENV_BACKEND: "python"},
                capture_output=True,
                text=True,
            )
            self.assertEqual(res_py.returncode, 0, res_py.stderr)
            rec_py = json.loads(args_file.read_text(encoding="utf-8"))
            argv_py = rec_py["argv"]
            self.assertEqual(argv_py[argv_py.index("--backend") + 1], "python")
            self.assertIn("--ready-file", argv_py)
            self.assertIn("--pointer-file", argv_py)
            self.assertIn("--max-open-files", argv_py)
            self.assertIn("--min-scratch-free-gb", argv_py)
            self.assertIn("--idle-timeout", argv_py)


class CliServeDispatchTests(unittest.TestCase):
    def test_cli_serve_backend_rust_dispatches_to_exec(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            rust_bin = _make_exec(root / "bin" / "lean-server")
            inbox = _make_exec(root / "inbox")
            sock = root / "work" / "api.sock"

            with (
                mock.patch("lean_klone.cli.require_compute_node"),
                mock.patch("lean_klone.cli.exec_rust_daemon", return_value=0) as mock_exec,
                mock.patch("lean_klone.cli.CompileHttpServer") as mock_py_srv,
            ):
                rc, _, err = _run_cli(
                    [
                        "serve",
                        "--backend",
                        "rust",
                        "--rust-bin",
                        str(rust_bin),
                        "--work-root",
                        str(root / "work"),
                        "--socket",
                        str(sock),
                        "--base-layer",
                        f"uwc={root / 'layer-uwc'}",
                        "--layer",
                        f"extra:v4.36.0={root / 'layer-extra'}",
                        "--toolchain",
                        f"v4.36.0={root / 'tc'}",
                        "--inbox",
                        str(inbox),
                        "--isolated",
                        "--max-lsp-sessions",
                        "4",
                        "--lsp-threads",
                        "2",
                        "--build-slots",
                        "2",
                        "--max-session-mem-mb",
                        "8192",
                        "--metrics-jsonl",
                        str(root / "metrics.jsonl"),
                    ]
                )
                self.assertEqual(rc, 0, err)
                mock_py_srv.assert_not_called()
                mock_exec.assert_called_once()
                argv = mock_exec.call_args.args[0]
                self.assertEqual(argv[0], str(rust_bin.resolve()))
                self.assertEqual(argv[1], "serve")
                self.assertIn("--socket", argv)
                self.assertEqual(argv[argv.index("--host") + 1], "")
                self.assertEqual(argv[argv.index("--port") + 1], "0")
                self.assertEqual(argv[argv.index("--sandbox") + 1], "inbox")
                self.assertEqual(argv[argv.index("--inbox") + 1], str(inbox))
                self.assertIn(f"uwc={root / 'layer-uwc'}", argv)
                self.assertIn(f"extra={root / 'layer-extra'}", argv)
                self.assertIn(f"v4.36.0={root / 'tc'}", argv)
                self.assertEqual(argv[argv.index("--max-lsp-sessions") + 1], "4")
                self.assertEqual(argv[argv.index("--lsp-threads") + 1], "2")
                self.assertEqual(argv[argv.index("--build-slots") + 1], "2")
                self.assertEqual(argv[argv.index("--max-session-mem-mb") + 1], "8192")
                self.assertEqual(argv[argv.index("--metrics-jsonl") + 1], str(root / "metrics.jsonl"))

    def test_cli_serve_env_backend_rust_and_missing_binary_error(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            rust_bin = _make_exec(root / "bin" / "lean-server")

            with (
                mock.patch("lean_klone.cli.require_compute_node"),
                mock.patch("lean_klone.cli.exec_rust_daemon", return_value=0) as mock_exec,
            ):
                rc, _, err = _run_cli(
                    [
                        "server",
                        "run",
                        "--work-root",
                        str(root / "work"),
                        "--host",
                        "127.0.0.1",
                        "--port",
                        "8765",
                        "--token-file",
                        str(root / "tok"),
                    ],
                    env={ENV_BACKEND: "rust", ENV_RUST_BIN: str(rust_bin)},
                )
                self.assertEqual(rc, 0, err)
                argv = mock_exec.call_args.args[0]
                self.assertEqual(argv[0], str(rust_bin.resolve()))
                self.assertEqual(argv[argv.index("--host") + 1], "127.0.0.1")
                self.assertEqual(argv[argv.index("--port") + 1], "8765")
                self.assertEqual(argv[argv.index("--token-file") + 1], str(root / "tok"))

            # Missing binary produces clean exit code 2 with helpful stderr.
            with mock.patch("lean_klone.cli.require_compute_node"):
                rc_miss, _, err_miss = _run_cli(
                    [
                        "serve",
                        "--backend",
                        "rust",
                        "--rust-bin",
                        str(root / "missing-lean-server"),
                        "--work-root",
                        str(root / "work"),
                        "--socket",
                        str(root / "api.sock"),
                    ]
                )
                self.assertEqual(rc_miss, 2)
                self.assertIn("lean-klone: error:", err_miss)
                self.assertIn("--backend python", err_miss)

    def test_cli_serve_python_default_fallback(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc = root / "tc"
            (tc / "bin").mkdir(parents=True)
            _make_exec(tc / "bin" / "lean")
            layer = root / "layer"
            (layer / ".lake/packages/dep/.lake/build/lib/lean").mkdir(parents=True)
            (layer / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (layer / "lakefile.toml").write_text('name = "Base"\n', encoding="utf-8")
            (layer / "lake-manifest.json").write_text('{"version":"1.1.0","packages":[]}\n', encoding="utf-8")

            with (
                mock.patch("lean_klone.cli.require_compute_node"),
                mock.patch("lean_klone.cli.exec_rust_daemon") as mock_exec,
                mock.patch("lean_klone.cli.CompileHttpServer") as mock_py_srv,
            ):
                # Default (no --backend and no LEAN_KLONE_BACKEND) uses Python fallback.
                clean_env = {k: v for k, v in os.environ.items() if k != ENV_BACKEND}
                with mock.patch.dict(os.environ, clean_env, clear=True):
                    rc, _, err = _run_cli(
                        [
                            "serve",
                            "--work-root",
                            str(root / "work"),
                            "--socket",
                            str(root / "work" / "api.sock"),
                            "--toolchain",
                            f"v4.36.0={tc}",
                            "--layer",
                            f"base:v4.36.0={layer}",
                        ]
                    )
                self.assertEqual(rc, 0, err)
                mock_exec.assert_not_called()
                mock_py_srv.assert_called_once()
                mock_py_srv.return_value.serve_forever.assert_called_once()

                # Explicit --backend python rejects Rust-only --host/--port cleanly.
                rc_tcp, _, err_tcp = _run_cli(
                    [
                        "serve",
                        "--backend",
                        "python",
                        "--work-root",
                        str(root / "work"),
                        "--socket",
                        str(root / "work" / "api.sock"),
                        "--host",
                        "127.0.0.1",
                        "--port",
                        "8765",
                        "--toolchain",
                        f"v4.36.0={tc}",
                    ]
                )
                self.assertEqual(rc_tcp, 2)
                self.assertIn("--backend rust", err_tcp)

    def test_cli_serve_backend_rust_with_discovery_files_dispatches_to_supervisor(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            rust_bin = _make_exec(root / "bin" / "lean-server")
            sock = root / "work" / "api.sock"
            ready_file = root / "runs" / "99.ready.json"
            pointer_file = root / "runs" / "active.json"

            with (
                mock.patch("lean_klone.cli.require_compute_node"),
                mock.patch("lean_klone.cli.exec_rust_daemon") as mock_exec,
                mock.patch("lean_klone.cli.run_rust_daemon", return_value=0) as mock_run,
            ):
                rc, _, err = _run_cli(
                    [
                        "serve",
                        "--backend",
                        "rust",
                        "--rust-bin",
                        str(rust_bin),
                        "--work-root",
                        str(root / "work"),
                        "--socket",
                        str(sock),
                        "--ready-file",
                        str(ready_file),
                        "--pointer-file",
                        str(pointer_file),
                        "--job-id",
                        "job-99",
                        "--walltime-s",
                        "3600",
                        "--mem-gb",
                        "64",
                        "--toolchain",
                        f"v4.36.0={root / 'tc'}",
                        "--layer",
                        f"uwc:v4.36.0={root / 'layer'}",
                    ]
                )
                self.assertEqual(rc, 0, err)
                mock_exec.assert_not_called()
                mock_run.assert_called_once()
                kwargs = mock_run.call_args.kwargs
                self.assertEqual(kwargs["ready_file"], ready_file)
                self.assertEqual(kwargs["pointer_file"], pointer_file)
                self.assertEqual(kwargs["job_id"], "job-99")
                self.assertEqual(kwargs["walltime_s"], 3600)
                self.assertEqual(kwargs["mem_gb"], 64)
                self.assertEqual(kwargs["socket_path"], sock)

    def test_cli_job_render_backend_rust_and_rejection_for_other_kinds(self) -> None:
        rc, out, err = _run_cli(
            [
                "job",
                "render",
                "compile-server",
                "--config",
                str(REPO_ROOT / "examples/lean-klone.toml"),
                "--toolchain",
                "v4.36.0",
                "--base-layer",
                "uw-commons-v4360",
                "--backend",
                "rust",
                "--rust-bin",
                "/opt/lean-server",
            ]
        )
        self.assertEqual(rc, 0, err)
        self.assertIn("lean_klone serve", out)
        self.assertIn("/opt/lean-server", out)

        rc_bad, _, err_bad = _run_cli(
            [
                "job",
                "render",
                "pack-repo",
                "--config",
                str(REPO_ROOT / "examples/lean-klone.toml"),
                "--repo",
                "brouwer",
                "--backend",
                "rust",
            ]
        )
        self.assertEqual(rc_bad, 2)
        self.assertIn("--backend", err_bad)


MOCK_HEALTH_SERVER_SCRIPT = r"""
import argparse
import http.server
import json
import os
import pathlib
import signal
import socketserver
import sys
import threading


class _Handler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        _ = (fmt, args)

    def _send(self, code, payload):
        body = json.dumps(payload).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Connection", "close")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        req_tok = self.server.require_token
        if req_tok:
            auth = self.headers.get("Authorization", "")
            if auth != f"Bearer {req_tok}":
                self._send(401, {"ok": False, "error": {"code": "unauthorized", "message": "bad token"}})
                return
        if self.path == "/v1/health":
            self._send(
                200,
                {
                    "ok": True,
                    "host": "mock-node-01",
                    "cpus": 8,
                    "toolchains": ["v4.36.0"],
                },
            )
            return
        if self.path == "/v1/layers":
            self._send(
                200,
                {
                    "ok": True,
                    "layers": [
                        {"name": "uwc", "toolchain": "v4.36.0", "path": "/scr/layers/uwc"}
                    ],
                },
            )
            return
        self._send(404, {"ok": False, "error": {"code": "not_found", "message": self.path}})


class _UnixSrv(socketserver.ThreadingMixIn, socketserver.UnixStreamServer):
    daemon_threads = True


class _TcpSrv(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--socket")
    p.add_argument("--host")
    p.add_argument("--port", type=int)
    p.add_argument("--require-token")
    p.add_argument("--pointer-observe")
    p.add_argument("--draining-log")
    p.add_argument("--sigterm-mode", choices=("clean", "default"), default="clean")
    args = p.parse_args()

    if args.socket:
        sp = pathlib.Path(args.socket)
        sp.parent.mkdir(parents=True, exist_ok=True)
        sp.unlink(missing_ok=True)
        srv = _UnixSrv(str(sp), _Handler)
        os.chmod(sp, 0o600)
    else:
        srv = _TcpSrv((args.host or "127.0.0.1", args.port), _Handler)
    srv.require_token = args.require_token

    if args.sigterm_mode == "clean":
        def _on_term(_signum, _frame):
            if args.pointer_observe and args.draining_log:
                try:
                    data = json.loads(pathlib.Path(args.pointer_observe).read_text(encoding="utf-8"))
                    obs = str(data.get("state", ""))
                except Exception as exc:
                    obs = f"ERR:{exc}"
                pathlib.Path(args.draining_log).write_text(obs, encoding="utf-8")
            threading.Thread(target=srv.shutdown, daemon=True).start()

        signal.signal(signal.SIGTERM, _on_term)

    try:
        srv.serve_forever(poll_interval=0.02)
    finally:
        srv.server_close()


if __name__ == "__main__":
    main()
"""

SUPERVISOR_DRIVER_SCRIPT = r"""
import json
import pathlib
import sys
from lean_klone.rust_backend import run_rust_daemon

cfg = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
rc = run_rust_daemon(
    cfg["argv"],
    work_root=cfg["work_root"],
    socket_path=cfg.get("socket_path"),
    host=cfg.get("host"),
    port=cfg.get("port"),
    token=cfg.get("token"),
    token_file=cfg.get("token_file"),
    ready_file=cfg.get("ready_file"),
    pointer_file=cfg.get("pointer_file"),
    job_id=cfg.get("job_id", "local"),
    walltime_s=cfg.get("walltime_s"),
    mem_gb=cfg.get("mem_gb"),
    toolchains=cfg.get("toolchains", ()),
    layers=cfg.get("layers", ()),
    startup_timeout_s=cfg.get("startup_timeout_s", 10.0),
    health_poll_interval_s=cfg.get("health_poll_interval_s", 0.02),
    instance_id=cfg.get("instance_id"),
)
sys.exit(rc)
"""


def _wait_for(predicate, *, timeout_s: float = 5.0, interval_s: float = 0.02) -> bool:
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        if predicate():
            return True
        time.sleep(interval_s)
    return bool(predicate())


def _free_tcp_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return int(s.getsockname()[1])


class RustDaemonSupervisorTests(unittest.TestCase):
    def _spawn_supervisor(self, root: Path, cfg: dict[str, object]) -> subprocess.Popen[str]:
        driver = root / "supervisor_driver.py"
        if not driver.exists():
            driver.write_text(SUPERVISOR_DRIVER_SCRIPT, encoding="utf-8")
        cfg_path = root / f"cfg-{time.monotonic_ns()}.json"
        cfg_path.write_text(json.dumps(cfg), encoding="utf-8")
        env = {**os.environ, "PYTHONPATH": str(REPO_ROOT / "src")}
        return subprocess.Popen(
            [sys.executable, str(driver), str(cfg_path)],
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )

    def test_run_rust_daemon_unix_socket_ready_pointer_draining_and_stopped(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mock_srv = root / "mock_rust_srv.py"
            mock_srv.write_text(MOCK_HEALTH_SERVER_SCRIPT, encoding="utf-8")
            sock = root / "work" / "api.sock"
            ready_file = root / "runs" / "77.ready.json"
            pointer_file = root / "runs" / "active.json"
            draining_log = root / "draining.txt"

            sup = self._spawn_supervisor(
                root,
                {
                    "argv": [
                        sys.executable,
                        str(mock_srv),
                        "--socket",
                        str(sock),
                        "--pointer-observe",
                        str(pointer_file),
                        "--draining-log",
                        str(draining_log),
                        "--sigterm-mode",
                        "clean",
                    ],
                    "work_root": str(root / "work"),
                    "socket_path": str(sock),
                    "ready_file": str(ready_file),
                    "pointer_file": str(pointer_file),
                    "job_id": "job-77",
                    "walltime_s": 7200,
                    "mem_gb": 64,
                },
            )
            try:
                self.assertTrue(
                    _wait_for(lambda: ready_file.is_file() and pointer_file.is_file(), timeout_s=5.0),
                    f"ready/pointer files not published; poll={sup.poll()}",
                )
                self.assertEqual(stat.S_IMODE(ready_file.stat().st_mode), 0o600)
                self.assertEqual(stat.S_IMODE(pointer_file.stat().st_mode), 0o600)

                ready = json.loads(ready_file.read_text(encoding="utf-8"))
                pointer = json.loads(pointer_file.read_text(encoding="utf-8"))
                expected_keys = {
                    "schema",
                    "state",
                    "backend",
                    "job_id",
                    "instance_id",
                    "host",
                    "socket_path",
                    "started_utc",
                    "walltime_s",
                    "cpus",
                    "mem_gb",
                    "toolchains",
                    "layers",
                }
                self.assertEqual(set(ready.keys()), expected_keys)
                self.assertEqual(set(pointer.keys()), expected_keys)
                self.assertEqual(ready["schema"], 1)
                self.assertEqual(ready["state"], "ready")
                self.assertEqual(ready["backend"], "rust")
                self.assertEqual(ready["job_id"], "job-77")
                self.assertTrue(ready["instance_id"])
                self.assertEqual(ready["host"], "mock-node-01")
                self.assertEqual(ready["socket_path"], str(sock))
                self.assertEqual(ready["walltime_s"], 7200)
                self.assertEqual(ready["cpus"], 8)
                self.assertEqual(ready["mem_gb"], 64)
                self.assertEqual(ready["toolchains"], ["v4.36.0"])
                self.assertEqual(
                    ready["layers"],
                    [{"name": "uwc", "toolchain": "v4.36.0", "path": "/scr/layers/uwc"}],
                )
                self.assertEqual(pointer, ready)

                # Must parse cleanly with RolloverProxyServer's PointerTarget contract.
                parsed_target = PointerTarget.from_dict(pointer)
                self.assertTrue(parsed_target.is_ready)
                self.assertEqual(parsed_target.job_id, "job-77")
                self.assertEqual(parsed_target.instance_id, pointer["instance_id"])

                # SIGTERM must mark state="draining" BEFORE forwarding SIGTERM, then state="stopped" on exit.
                sup.terminate()
                out, err = sup.communicate(timeout=5.0)
                self.assertEqual(sup.returncode, 0, f"stdout={out!r} stderr={err!r}")
                self.assertEqual(draining_log.read_text(encoding="utf-8"), "draining")
                self.assertFalse(ready_file.exists())

                final_pointer = json.loads(pointer_file.read_text(encoding="utf-8"))
                self.assertEqual(stat.S_IMODE(pointer_file.stat().st_mode), 0o600)
                self.assertEqual(final_pointer["state"], "stopped")
                self.assertEqual(final_pointer["instance_id"], pointer["instance_id"])
                self.assertEqual(final_pointer["backend"], "rust")
            finally:
                if sup.poll() is None:
                    sup.kill()
                    sup.wait(timeout=2.0)

    def test_run_rust_daemon_pointer_owner_protection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mock_srv = root / "mock_rust_srv.py"
            mock_srv.write_text(MOCK_HEALTH_SERVER_SCRIPT, encoding="utf-8")
            sock = root / "work" / "api.sock"
            pointer_file = root / "runs" / "active.json"

            sup = self._spawn_supervisor(
                root,
                {
                    "argv": [sys.executable, str(mock_srv), "--socket", str(sock)],
                    "work_root": str(root / "work"),
                    "socket_path": str(sock),
                    "pointer_file": str(pointer_file),
                    "job_id": "job-88",
                    "instance_id": "inst-old-a",
                },
            )
            try:
                self.assertTrue(_wait_for(pointer_file.is_file, timeout_s=5.0))
                initial = json.loads(pointer_file.read_text(encoding="utf-8"))
                self.assertEqual(initial["instance_id"], "inst-old-a")
                self.assertEqual(initial["state"], "ready")

                # A newer server takes ownership of pointer_file (even with same job_id & socket_path).
                newer_payload = {**initial, "instance_id": "inst-new-b", "state": "ready"}
                pointer_file.write_text(json.dumps(newer_payload, indent=2) + "\n", encoding="utf-8")
                os.chmod(pointer_file, 0o600)

                sup.terminate()
                out, err = sup.communicate(timeout=5.0)
                self.assertEqual(sup.returncode, 0, f"stdout={out!r} stderr={err!r}")

                after = json.loads(pointer_file.read_text(encoding="utf-8"))
                self.assertEqual(after["instance_id"], "inst-new-b")
                self.assertEqual(after["state"], "ready")
            finally:
                if sup.poll() is None:
                    sup.kill()
                    sup.wait(timeout=2.0)

    def test_run_rust_daemon_early_crash_and_startup_timeout(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            ready_file = root / "runs" / "crash.ready.json"
            pointer_file = root / "runs" / "crash.pointer.json"

            err_buf = io.StringIO()
            with contextlib.redirect_stderr(err_buf):
                rc = run_rust_daemon(
                    [sys.executable, "-c", "import sys; sys.exit(17)"],
                    work_root=root / "work",
                    socket_path=root / "work" / "api.sock",
                    ready_file=ready_file,
                    pointer_file=pointer_file,
                    job_id="job-crash",
                    startup_timeout_s=5.0,
                    health_poll_interval_s=0.02,
                )
            self.assertEqual(rc, 17)
            self.assertIn("exit code 17", err_buf.getvalue())
            self.assertFalse(ready_file.exists())
            self.assertFalse(pointer_file.exists())

            with self.assertRaises(TimeoutError):
                run_rust_daemon(
                    [sys.executable, "-c", "import time; time.sleep(30)"],
                    work_root=root / "work-timeout",
                    socket_path=root / "work-timeout" / "api.sock",
                    ready_file=ready_file,
                    pointer_file=pointer_file,
                    job_id="job-timeout",
                    startup_timeout_s=0.25,
                    health_poll_interval_s=0.02,
                )
            self.assertFalse(ready_file.exists())
            self.assertFalse(pointer_file.exists())

    def test_run_rust_daemon_tcp_bearer_token_zero_secret_and_signal_exit_code(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mock_srv = root / "mock_rust_srv.py"
            mock_srv.write_text(MOCK_HEALTH_SERVER_SCRIPT, encoding="utf-8")
            port = _free_tcp_port()
            token_file = root / "secret.tok"
            token_file.write_text("super-secret-token\n", encoding="utf-8")
            os.chmod(token_file, 0o600)
            ready_file = root / "runs" / "tcp.ready.json"
            pointer_file = root / "runs" / "tcp.pointer.json"

            sup = self._spawn_supervisor(
                root,
                {
                    "argv": [
                        sys.executable,
                        str(mock_srv),
                        "--host",
                        "127.0.0.1",
                        "--port",
                        str(port),
                        "--require-token",
                        "super-secret-token",
                        "--sigterm-mode",
                        "default",
                    ],
                    "work_root": str(root / "work"),
                    "host": "127.0.0.1",
                    "port": port,
                    "token_file": str(token_file),
                    "ready_file": str(ready_file),
                    "pointer_file": str(pointer_file),
                    "job_id": "job-tcp",
                },
            )
            try:
                self.assertTrue(
                    _wait_for(lambda: ready_file.is_file() and pointer_file.is_file(), timeout_s=5.0),
                    f"TCP ready/pointer not published; poll={sup.poll()}",
                )
                ready_raw = ready_file.read_text(encoding="utf-8")
                pointer_raw = pointer_file.read_text(encoding="utf-8")
                self.assertNotIn("super-secret-token", ready_raw)
                self.assertNotIn("super-secret-token", pointer_raw)
                self.assertEqual(stat.S_IMODE(ready_file.stat().st_mode), 0o600)

                # Unhandled SIGTERM in child -> return code 128 + 15 = 143 and pointer state="stopped".
                sup.terminate()
                out, err = sup.communicate(timeout=5.0)
                self.assertEqual(sup.returncode, 143, f"stdout={out!r} stderr={err!r}")
                final_pointer = json.loads(pointer_file.read_text(encoding="utf-8"))
                self.assertEqual(final_pointer["state"], "stopped")
            finally:
                if sup.poll() is None:
                    sup.kill()
                    sup.wait(timeout=2.0)


if __name__ == "__main__":
    unittest.main()
