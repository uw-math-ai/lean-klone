"""Unit tests for process-group-safe Runner, env scrubbing, PSS, and cgroup/host resource probes."""

from __future__ import annotations

import os
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path

from lean_klone.runtime import (
    Runner,
    _with_affinity,
    scrub_container_env,
)


class RuntimeTests(unittest.TestCase):
    def test_runner_build_env_packages_bind_and_symlink_resolution(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            standalone = Path(tmp) / "standalone"
            standalone.mkdir()
            runner_env = Runner("/bin/true", taskset_bin=None)._build_env(
                project=standalone,
                isolated=False,
                rw_lake=False,
                ro=(),
                readonly_packages=True,
            )
            self.assertNotIn(".lake/packages", runner_env.get("INBOX_BIND", ""))

            shared_pkgs = (Path(tmp) / "shared-packages").resolve()
            shared_pkgs.mkdir()
            sym_proj = Path(tmp) / "sym-proj"
            (sym_proj / ".lake").mkdir(parents=True)
            os.symlink(shared_pkgs, sym_proj / ".lake/packages")

            runner_sym_env = Runner("/bin/true", taskset_bin=None)._build_env(
                project=sym_proj,
                isolated=False,
                rw_lake=False,
                ro=(),
                readonly_packages=True,
            )
            self.assertIn(f"{shared_pkgs}:{shared_pkgs}:ro", runner_sym_env.get("INBOX_BIND", ""))

    def test_scrub_container_env(self) -> None:
        cleaned = scrub_container_env(
            {
                "PATH": "/usr/bin",
                "APPTAINER_BIND": "/secret",
                "APPTAINERENV_TOKEN": "leak",
                "SINGULARITY_CACHEDIR": "/x",
                "SINGULARITYENV_FOO": "bar",
            }
        )
        self.assertEqual(cleaned, {"PATH": "/usr/bin"})

    def test_with_affinity_explicit_cpus(self) -> None:
        self.assertEqual(
            _with_affinity(["lake", "build"], taskset_bin="/usr/bin/taskset", cpus=[2, 3]),
            ["/usr/bin/taskset", "-c", "2,3", "lake", "build"],
        )
        self.assertEqual(
            _with_affinity(["lake", "build"], taskset_bin="/usr/bin/taskset", cpus=None),
            ["lake", "build"],
        )
        self.assertEqual(
            _with_affinity(["lake", "build"], taskset_bin=None, cpus=[0, 1]),
            ["lake", "build"],
        )

    def test_runner_timeout_kills_process_group_and_captures_output(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            fake_inbox = tmp_path / "fake-inbox"
            fake_inbox.write_text(
                "#!/usr/bin/env bash\n"
                "if [[ \"$1\" == \"--isolated\" ]]; then shift; fi\n"
                "dir=\"$1\"; shift\n"
                "cd \"$dir\" && exec \"$@\"\n",
                encoding="utf-8",
            )
            fake_inbox.chmod(fake_inbox.stat().st_mode | stat.S_IXUSR)

            proj = tmp_path / "proj"
            proj.mkdir()
            log = tmp_path / "run.log"
            runner = Runner(fake_inbox, default_timeout=5, taskset_bin=None)

            out = runner.output(proj, log, "python3", "-c", "print('ok-output')")
            self.assertEqual(out, b"ok-output\n")

            # Spawn a child that spawns a grandchild; verify timeout kills the whole group.
            marker = tmp_path / "grandchild-survived"
            with self.assertRaises(subprocess.TimeoutExpired):
                runner.run(
                    proj,
                    log,
                    "bash",
                    "-c",
                    f"(sleep 5 && touch {marker}) & wait",
                    timeout=0.3,
                )
            self.assertFalse(marker.exists())

if __name__ == "__main__":
    unittest.main()
