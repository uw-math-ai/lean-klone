"""Unit tests for Slurm job script templates."""

from __future__ import annotations

import contextlib
import io
import subprocess
import unittest
from pathlib import Path

from lean_klone.cli import main as cli_main
from lean_klone.config import load_config
from lean_klone.slurm import JOB_KINDS, render_job_script
from lean_klone.validation import ValidationError

REPO_ROOT = Path(__file__).resolve().parents[1]


class SlurmTemplateTests(unittest.TestCase):
    def test_all_rendered_job_scripts_pass_bash_syntax_check(self) -> None:
        cfg = load_config(REPO_ROOT / "examples/lean-klone.toml", env={"USER": "alice"})
        self.assertEqual(set(JOB_KINDS), {"compile-server", "pack-toolchain", "pack-repo"})
        kwargs_by_kind = {
            "pack-toolchain": {"toolchain": "v4.37.0-rc1"},
            "pack-repo": {"repo": "brouwer"},
            "compile-server": {
                "toolchain": "v4.36.0",
                "base_layer": "uw-commons-v4360",
            },
        }
        for kind in JOB_KINDS:
            script = render_job_script(kind, cfg, shell_dir=REPO_ROOT / "shell", **kwargs_by_kind[kind])
            self.assertIn("#!/usr/bin/env bash", script)
            self.assertIn("#SBATCH --account=", script)
            self.assertIn("set -euo pipefail", script)
            self.assertIn('export PYTHONPATH="${LEAN_KLONE_SRC:-', script)
            res = subprocess.run(["bash", "-n"], input=script, text=True, capture_output=True)
            self.assertEqual(res.returncode, 0, f"bash -n failed for {kind}: {res.stderr}")
            if kind == "pack-repo":
                self.assertIn('STAGE=$(mktemp -d', script)
                self.assertIn('rm -rf -- "$STAGE"', script)
                self.assertIn("flock 8", script)
                self.assertIn('LEAN_KLONE_PACK_ELAN_HOME="$W/.elan"', script)
                self.assertIn('--repos-file "$REPOS_JSON" --repo "$REPO_ID" --no-receipt', script)
                self.assertIn('if [[ -n "$MATHLIB_REV" ]]; then', script)
                self.assertNotIn("#SBATCH --signal=B:TERM@60", script)
            if kind == "pack-toolchain":
                self.assertNotIn("#SBATCH --signal=B:TERM@60", script)
            if kind == "compile-server":
                self.assertNotIn("#SBATCH --requeue", script)
                self.assertNotIn("--pointer-file", script)
                self.assertIn("#SBATCH --signal=B:TERM@60", script)
                self.assertIn('--idle-timeout "${IDLE_TIMEOUT_S:-3600}"', script)
                self.assertIn(
                    'if [[ -n "${METRICS_JSONL:-}" ]]; then SERVER_ARGS+=(--metrics-jsonl "$METRICS_JSONL"); fi',
                    script,
                )
                self.assertIn("server run", script)
                self.assertIn("--isolated", script)

    def test_compile_server_courtesy_defaults_and_pointer_file_requeue(self) -> None:
        cfg = load_config(REPO_ROOT / "examples/lean-klone.toml", env={"USER": "alice"})

        # Without pointer_file, even --ckpt keeps allow_requeue=False.
        ckpt_no_ptr = render_job_script(
            "compile-server",
            cfg,
            toolchain="v4.36.0",
            base_layer="uw-commons-v4360",
            use_ckpt=True,
        )
        self.assertIn("#SBATCH --signal=B:TERM@60", ckpt_no_ptr)
        self.assertIn('--idle-timeout "${IDLE_TIMEOUT_S:-3600}"', ckpt_no_ptr)
        self.assertNotIn("#SBATCH --requeue", ckpt_no_ptr)
        self.assertNotIn("--pointer-file", ckpt_no_ptr)
        res = subprocess.run(["bash", "-n"], input=ckpt_no_ptr, text=True, capture_output=True)
        self.assertEqual(res.returncode, 0, res.stderr)

        # With pointer_file on non-ckpt partition, forward --pointer-file but do not emit --requeue.
        ptr_path = "/gscratch/amath/runs/active-server.json"
        non_ckpt_ptr = render_job_script(
            "compile-server",
            cfg,
            toolchain="v4.36.0",
            base_layer="uw-commons-v4360",
            use_ckpt=False,
            pointer_file=ptr_path,
        )
        self.assertIn("#SBATCH --signal=B:TERM@60", non_ckpt_ptr)
        self.assertNotIn("#SBATCH --requeue", non_ckpt_ptr)
        self.assertIn(f'POINTER_FILE="${{POINTER_FILE:-{ptr_path}}}"', non_ckpt_ptr)
        self.assertIn('--pointer-file "$POINTER_FILE"', non_ckpt_ptr)
        res = subprocess.run(["bash", "-n"], input=non_ckpt_ptr, text=True, capture_output=True)
        self.assertEqual(res.returncode, 0, res.stderr)

        # With use_ckpt=True AND pointer_file, emit #SBATCH --requeue and --pointer-file.
        ckpt_ptr = render_job_script(
            "compile-server",
            cfg,
            toolchain="v4.36.0",
            base_layer="uw-commons-v4360",
            use_ckpt=True,
            pointer_file=Path(ptr_path),
        )
        self.assertIn("#SBATCH --signal=B:TERM@60", ckpt_ptr)
        self.assertIn("#SBATCH --requeue", ckpt_ptr)
        self.assertIn(f'POINTER_FILE="${{POINTER_FILE:-{ptr_path}}}"', ckpt_ptr)
        self.assertIn('--pointer-file "$POINTER_FILE"', ckpt_ptr)
        self.assertIn(
            'if [[ -n "${METRICS_JSONL:-}" ]]; then SERVER_ARGS+=(--metrics-jsonl "$METRICS_JSONL"); fi',
            ckpt_ptr,
        )
        res = subprocess.run(["bash", "-n"], input=ckpt_ptr, text=True, capture_output=True)
        self.assertEqual(res.returncode, 0, res.stderr)

        with self.assertRaises(ValidationError):
            render_job_script(
                "compile-server",
                cfg,
                toolchain="v4.36.0",
                base_layer="uw-commons-v4360",
                pointer_file="   ",
            )

        # CLI `job render` passes --pointer-file through and rejects it for non-compile-server kinds.
        stdout = io.StringIO()
        with contextlib.redirect_stdout(stdout):
            rc = cli_main(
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
                    "--ckpt",
                    "--pointer-file",
                    ptr_path,
                ]
            )
        self.assertEqual(rc, 0)
        cli_script = stdout.getvalue()
        self.assertIn("#SBATCH --requeue", cli_script)
        self.assertIn('--pointer-file "$POINTER_FILE"', cli_script)
        self.assertIn("#SBATCH --signal=B:TERM@60", cli_script)
        res = subprocess.run(["bash", "-n"], input=cli_script, text=True, capture_output=True)
        self.assertEqual(res.returncode, 0, res.stderr)

        stderr = io.StringIO()
        with contextlib.redirect_stderr(stderr):
            rc_bad = cli_main(
                [
                    "job",
                    "render",
                    "pack-repo",
                    "--config",
                    str(REPO_ROOT / "examples/lean-klone.toml"),
                    "--repo",
                    "brouwer",
                    "--pointer-file",
                    ptr_path,
                ]
            )
        self.assertEqual(rc_bad, 2)
        self.assertIn("--pointer-file", stderr.getvalue())


if __name__ == "__main__":
    unittest.main()
