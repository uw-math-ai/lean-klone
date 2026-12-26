"""End-to-end offline tests for the `lean-klone` CLI."""

from __future__ import annotations

import io
import json
import tarfile
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

from lean_klone.cli import main

REPO_ROOT = Path(__file__).resolve().parents[1]


def _run_cli(argv: list[str]) -> tuple[int, str]:
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = main(argv)
    return rc, buf.getvalue()


def _run_cli_both(argv: list[str]) -> tuple[int, str, str]:
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    with redirect_stdout(out_buf), redirect_stderr(err_buf):
        rc = main(argv)
    return rc, out_buf.getvalue(), err_buf.getvalue()


class CliTests(unittest.TestCase):
    def test_config_show(self) -> None:
        rc, out = _run_cli(["config", "show", "--config", str(REPO_ROOT / "examples/lean-klone.toml")])
        self.assertEqual(rc, 0)
        data = json.loads(out)
        self.assertEqual(data["project"]["name"], "example-lean-project")
        self.assertEqual(data["slurm"]["profiles"]["mathlib"]["mem_gb"], 320)

    def test_hash_cli_single_and_layered(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp) / "tool"
            tc = base / "toolchains/v4.37.0-rc1"
            tc.mkdir(parents=True)
            (base / "Main.lean").write_text("def main : IO Unit := pure ()\n", encoding="utf-8")
            (tc / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n", encoding="utf-8")

            rc1, out1 = _run_cli(["hash", str(base), "--exclude", "toolchains", "--extra", f"v4.37.0-rc1={tc}"])
            self.assertEqual(rc1, 0)
            self.assertEqual(len(out1.strip()), 12)

            rc2, out2 = _run_cli(["hash", str(base), "--exclude", "toolchains", "--extra", f"v4.37.0-rc1={tc}"])
            self.assertEqual(rc2, 0)
            self.assertEqual(out1, out2)

    def test_job_render_writes_executable_compile_server_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_file = Path(tmp) / "server.job"
            rc, _ = _run_cli(
                [
                    "job",
                    "render",
                    "compile-server",
                    "--config",
                    str(REPO_ROOT / "examples/uw-commons.toml"),
                    "--profile",
                    "build",
                    "--toolchain",
                    "v4.36.0",
                    "--base-layer",
                    "uw-commons-v4360",
                    "--out",
                    str(out_file),
                ]
            )
            self.assertEqual(rc, 0)
            self.assertTrue(out_file.is_file())
            text = out_file.read_text(encoding="utf-8")
            self.assertIn("#SBATCH --mem=64G", text)
            self.assertIn("uw-commons-v4360", text)
            self.assertIn("server run", text)

    def test_pack_verify_cli_mathlib_conditional_and_explicit_flags(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pack_name = "lean-graph-4fffac3"
            base = root / pack_name
            (base / ".lake/build/lib/lean/LeanGraph").mkdir(parents=True)
            (base / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n", encoding="utf-8")
            (base / ".lake/build/lib/lean/LeanGraph/Types.trace").write_text("{}", encoding="utf-8")
            (base / ".lake/build/lib/lean/LeanGraph/Types.olean").write_bytes(b"olean")
            tar_path = root / f"{pack_name}.tar"
            with tarfile.open(tar_path, "w") as tf:
                tf.add(base, arcname=pack_name)

            # Standalone pin (no mathlib_rev in examples/repos.json) passes.
            rc1, out1 = _run_cli(
                [
                    "pack",
                    "verify",
                    str(tar_path),
                    "--repos-file",
                    str(REPO_ROOT / "examples/repos.json"),
                    "--repo",
                    "lean-graph",
                    "--no-receipt",
                ]
            )
            self.assertEqual(rc1, 0, out1)
            d1 = json.loads(out1)
            self.assertTrue(d1["ok"])
            self.assertFalse(d1["mathlib_required"])

            # Explicit --require-mathlib fails on the same standalone pack.
            rc2, out2 = _run_cli(["pack", "verify", str(tar_path), "--no-receipt", "--require-mathlib"])
            self.assertEqual(rc2, 1)
            d2 = json.loads(out2)
            self.assertFalse(d2["ok"])
            self.assertTrue(d2["mathlib_required"])

            # Explicit --no-require-mathlib passes.
            rc3, out3 = _run_cli(["pack", "verify", str(tar_path), "--no-receipt", "--no-require-mathlib"])
            self.assertEqual(rc3, 0, out3)
            self.assertFalse(json.loads(out3)["mathlib_required"])

    def test_cli_hardening_rejects_ambiguous_and_invalid_inputs_cleanly(self) -> None:
        # --repo without --repos-file must fail cleanly (rc=2), never silently ignore.
        rc, _, err = _run_cli_both(["pack", "verify", "missing.tar", "--repo", "brouwer"])
        self.assertEqual(rc, 2)
        self.assertIn("--repos-file and --repo must be passed together", err)

        # Empty label in --extra =path must be rejected cleanly.
        rc2, _, err2 = _run_cli_both(["hash", str(REPO_ROOT / "examples"), "--extra", "=/tmp"])
        self.assertEqual(rc2, 2)
        self.assertIn("invalid --extra", err2)

        # Out-of-range --length must be rejected cleanly.
        rc3, _, err3 = _run_cli_both(["hash", str(REPO_ROOT / "examples"), "--length", "0"])
        self.assertEqual(rc3, 2)
        self.assertIn("--length", err3)

        # --base-layer on non-compile-server job must be rejected cleanly.
        rc4, _, err4 = _run_cli_both(
            ["job", "render", "pack-repo", "--repo", "brouwer", "--base-layer", "some-layer"]
        )
        self.assertEqual(rc4, 2)
        self.assertIn("--base-layer", err4)

        # Missing config file returns rc=2 with clean stderr instead of raw traceback.
        rc5, _, err5 = _run_cli_both(["config", "show", "--config", "/nonexistent/lean-klone.toml"])
        self.assertEqual(rc5, 2)
        self.assertIn("lean-klone: error:", err5)

    def test_server_proxy_refuses_listen_port_on_login_node_unless_allowed(self) -> None:
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            ptr = Path(td) / "active-server.json"
            sock = Path(td) / "proxy.sock"
            with mock.patch("lean_klone.cli.is_login_node", return_value=True):
                rc, _, err = _run_cli_both(
                    ["server", "proxy", "--pointer-file", str(ptr), "--listen-port", "8740"]
                )
                self.assertEqual(rc, 2)
                self.assertIn("--listen-socket", err)
                self.assertIn("--allow-login-tcp", err)

                with mock.patch("lean_klone.cli.RolloverProxyServer") as mock_proxy:
                    rc_allow, _, err_allow = _run_cli_both(
                        [
                            "server",
                            "proxy",
                            "--pointer-file",
                            str(ptr),
                            "--listen-port",
                            "8740",
                            "--allow-login-tcp",
                        ]
                    )
                    self.assertEqual(rc_allow, 0, err_allow)
                    mock_proxy.assert_called_once()
                    mock_proxy.return_value.serve_forever.assert_called_once()

                with mock.patch("lean_klone.cli.RolloverProxyServer") as mock_unix:
                    rc_sock, _, err_sock = _run_cli_both(
                        ["server", "proxy", "--pointer-file", str(ptr), "--listen-socket", str(sock)]
                    )
                    self.assertEqual(rc_sock, 0, err_sock)
                    mock_unix.assert_called_once()
                    mock_unix.return_value.serve_forever.assert_called_once()


if __name__ == "__main__":
    unittest.main()
