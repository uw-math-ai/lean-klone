"""Unit tests for Slurm job script templates."""

from __future__ import annotations

import contextlib
import io
import json
import os
import signal
import stat
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

from lean_klone.cli import main as cli_main
from lean_klone.config import load_config
from lean_klone.slurm import JOB_KINDS, parse_slurm_time_seconds, render_job_script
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
                self.assertIn('JOB_ID="${SLURM_JOB_ID:-local}${SLURM_RESTART_COUNT:+-r$SLURM_RESTART_COUNT}"', script)
                self.assertIn('--walltime-s "14400"', script)
                self.assertIn('--max-lsp-session-mem-pct "${MAX_LSP_SESSION_MEM_PCT:-20}"', script)
                self.assertIn('--idle-timeout "${IDLE_TIMEOUT_S:-3600}"', script)
                self.assertIn(
                    'if [[ -n "${METRICS_JSONL:-}" ]]; then SERVER_ARGS+=(--metrics-jsonl "$METRICS_JSONL"); fi',
                    script,
                )
                self.assertIn("server run", script)
                self.assertIn("--isolated", script)

    def test_parse_slurm_time_seconds(self) -> None:
        self.assertEqual(parse_slurm_time_seconds("45:30"), 2730)
        self.assertEqual(parse_slurm_time_seconds("04:00:00"), 14400)
        self.assertEqual(parse_slurm_time_seconds("12:00:00"), 43200)
        self.assertEqual(parse_slurm_time_seconds("1-00:00:00"), 86400)
        self.assertEqual(parse_slurm_time_seconds("2-06:30:15"), 2 * 86400 + 6 * 3600 + 30 * 60 + 15)
        self.assertEqual(parse_slurm_time_seconds("1-12:30"), 86400 + 12 * 3600 + 30 * 60)
        for bad in ("00:00:00", "00:00", "not-a-time", ""):
            with self.assertRaises(ValidationError):
                parse_slurm_time_seconds(bad)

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

        # With pointer_file on non-ckpt partition, forward --pointer-file, default IDLE_TIMEOUT_S=0, do not emit --requeue.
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
        self.assertIn('--idle-timeout "${IDLE_TIMEOUT_S:-0}"', non_ckpt_ptr)
        self.assertIn('--max-lsp-session-mem-pct "${MAX_LSP_SESSION_MEM_PCT:-20}"', non_ckpt_ptr)
        self.assertIn('--walltime-s "14400"', non_ckpt_ptr)
        res = subprocess.run(["bash", "-n"], input=non_ckpt_ptr, text=True, capture_output=True)
        self.assertEqual(res.returncode, 0, res.stderr)

        # With use_ckpt=True AND pointer_file, emit #SBATCH --requeue, --pointer-file, IDLE_TIMEOUT_S=0, and --walltime-s.
        ckpt_ptr = render_job_script(
            "compile-server",
            cfg,
            profile_name="medium",
            toolchain="v4.36.0",
            base_layer="uw-commons-v4360",
            use_ckpt=True,
            pointer_file=Path(ptr_path),
        )
        self.assertIn("#SBATCH --signal=B:TERM@60", ckpt_ptr)
        self.assertIn("#SBATCH --requeue", ckpt_ptr)
        self.assertIn(f'POINTER_FILE="${{POINTER_FILE:-{ptr_path}}}"', ckpt_ptr)
        self.assertIn('--pointer-file "$POINTER_FILE"', ckpt_ptr)
        self.assertIn('--idle-timeout "${IDLE_TIMEOUT_S:-0}"', ckpt_ptr)
        self.assertIn('--walltime-s "43200"', ckpt_ptr)
        self.assertIn('--max-lsp-session-mem-pct "${MAX_LSP_SESSION_MEM_PCT:-20}"', ckpt_ptr)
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

    def test_compile_server_sigterm_waits_for_child_drain_before_cleanup_and_restart_count_id(self) -> None:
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
            started_marker = root / "started"
            drained_marker = root / "drained"
            args_file = root / "argv.json"
            fake_py = root / "fake_py.py"
            fake_py.write_text(
                f"#!{sys.executable}\n"
                "import json, pathlib, signal, sys, time\n"
                f"args_file = pathlib.Path({str(args_file)!r})\n"
                f"started = pathlib.Path({str(started_marker)!r})\n"
                f"drained = pathlib.Path({str(drained_marker)!r})\n"
                "argv = sys.argv[1:]\n"
                "args_file.write_text(json.dumps(argv), encoding='utf-8')\n"
                "work_root = pathlib.Path(argv[argv.index('--work-root') + 1])\n"
                "ready_file = pathlib.Path(argv[argv.index('--ready-file') + 1])\n"
                "ready_file.write_text('{}', encoding='utf-8')\n"
                "stopping = {'flag': False}\n"
                "def _on_term(_signum, _frame):\n"
                "    stopping['flag'] = True\n"
                "signal.signal(signal.SIGTERM, _on_term)\n"
                "started.write_text('ready', encoding='utf-8')\n"
                "while not stopping['flag']:\n"
                "    time.sleep(0.02)\n"
                "# Simulate slow Python shutdown drain (flushing pointer/heartbeat/LSPs).\n"
                "time.sleep(0.35)\n"
                "if not work_root.is_dir():\n"
                "    sys.stderr.write('PREMATURE_CLEANUP: work_root deleted before child exited!\\n')\n"
                "    sys.exit(99)\n"
                "drained.write_text('ok', encoding='utf-8')\n"
                "sys.exit(0)\n",
                encoding="utf-8",
            )
            fake_py.chmod(fake_py.stat().st_mode | stat.S_IXUSR)

            ptr_file = root / "runs" / "active-server.json"
            script = render_job_script(
                "compile-server",
                cfg,
                profile_name="small",
                toolchain="v4.36.0",
                base_layer="uw-commons-v4360",
                shell_dir=shell_dir,
                use_ckpt=True,
                pointer_file=ptr_file,
            )
            script_path = root / "compile-server.job"
            script_path.write_text(script, encoding="utf-8")

            env = {
                **os.environ,
                "SLURM_JOB_ID": "98765",
                "SLURM_RESTART_COUNT": "2",
                "LEAN_KLONE_PROJECT_ROOT": str(root / "proj"),
                "LEAN_KLONE_SCRATCH": str(root / "scr"),
                "LEAN_KLONE_ASSET_ROOT": str(root / "assets"),
                "LEAN_KLONE_PY": str(fake_py),
            }
            proc = subprocess.Popen(
                ["bash", str(script_path)],
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            try:
                deadline = time.monotonic() + 5.0
                while not started_marker.is_file():
                    if proc.poll() is not None:
                        out, err = proc.communicate(timeout=2)
                        self.fail(f"script exited before child started (rc={proc.returncode}): {out}\n{err}")
                    if time.monotonic() > deadline:
                        self.fail("timed out waiting for child server stub to start")
                    time.sleep(0.02)

                server_root = root / "scr" / "server" / "98765-r2"
                ready_file = root / "proj" / "runs" / "server" / "98765-r2.ready.json"
                self.assertTrue(server_root.is_dir())
                self.assertTrue(ready_file.is_file())

                proc.send_signal(signal.SIGTERM)
                out, err = proc.communicate(timeout=10)
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait(timeout=5)

            self.assertEqual(proc.returncode, 0, f"expected clean child exit 0 after SIGTERM drain, got {proc.returncode}: {err}")
            self.assertTrue(drained_marker.is_file(), f"child did not complete drain before EXIT trap cleanup: {err}")
            self.assertFalse(server_root.exists(), "EXIT trap must remove SERVER_ROOT after child exits")
            self.assertFalse(ready_file.exists(), "EXIT trap must remove READY_FILE after child exits")

            recorded = json.loads(args_file.read_text(encoding="utf-8"))
            self.assertEqual(recorded[recorded.index("--job-id") + 1], "98765-r2")
            self.assertEqual(recorded[recorded.index("--walltime-s") + 1], "14400")
            self.assertEqual(recorded[recorded.index("--max-lsp-session-mem-pct") + 1], "20")
            self.assertEqual(recorded[recorded.index("--idle-timeout") + 1], "0")
            self.assertEqual(recorded[recorded.index("--pointer-file") + 1], str(ptr_file))


if __name__ == "__main__":
    unittest.main()
