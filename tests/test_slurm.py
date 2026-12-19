"""Unit tests for Slurm job script templates."""

from __future__ import annotations

import subprocess
import unittest
from pathlib import Path

from lean_klone.config import load_config
from lean_klone.slurm import JOB_KINDS, render_job_script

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
            if kind == "compile-server":
                self.assertNotIn("#SBATCH --requeue", script)
                self.assertIn("server run", script)
                self.assertIn("--isolated", script)


if __name__ == "__main__":
    unittest.main()
