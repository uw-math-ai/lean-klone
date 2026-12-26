"""Unit tests for process-group-safe Runner, env scrubbing, PSS, and cgroup/host resource probes."""

from __future__ import annotations

import os
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path

from lean_klone.runtime import (
    HostResourceLimits,
    Runner,
    _read_cgroup_v1_working_set,
    _read_cgroup_v2_working_set,
    _with_affinity,
    read_host_resource_limits,
    read_process_tree_max_vmas,
    read_process_tree_pss_bytes,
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

    def test_pss_reader(self) -> None:
        self.assertGreater(read_process_tree_pss_bytes(os.getpid()), 0)

    def test_read_process_tree_max_vmas_synthetic_and_live(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake_proc = Path(td)
            # Root PID 100 -> children 101, 102; child 101 -> grandchild 103.
            (fake_proc / "100" / "task" / "100").mkdir(parents=True)
            (fake_proc / "100" / "task" / "100" / "children").write_text("101 102\n", encoding="ascii")
            (fake_proc / "100" / "maps").write_text("a\nb\nc\nd\ne\n", encoding="ascii")

            (fake_proc / "101" / "task" / "101").mkdir(parents=True)
            (fake_proc / "101" / "task" / "101" / "children").write_text("103\n", encoding="ascii")
            (fake_proc / "101" / "maps").write_text("m\n" * 42, encoding="ascii")

            # Child 102 exists without a maps file (simulates exited/unreadable proc).
            (fake_proc / "102" / "task" / "102").mkdir(parents=True)

            # Grandchild 103 has the peak VMA count (120 lines, without trailing newline).
            (fake_proc / "103" / "task" / "103").mkdir(parents=True)
            (fake_proc / "103" / "maps").write_text("\n".join(f"map-{i}" for i in range(120)), encoding="ascii")

            self.assertEqual(read_process_tree_max_vmas(100, proc_root=fake_proc), 120)
            self.assertIsNone(read_process_tree_max_vmas(999, proc_root=fake_proc))
            self.assertIsNone(read_process_tree_max_vmas(0, proc_root=fake_proc))

        if Path("/proc/self/maps").is_file():
            live_vmas = read_process_tree_max_vmas(os.getpid())
            self.assertIsInstance(live_vmas, int)
            assert live_vmas is not None
            self.assertGreater(live_vmas, 0)

    def test_cgroup_working_set_subtracts_inactive_file_page_cache(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            v2 = Path(td) / "v2"
            v2.mkdir()
            (v2 / "memory.current").write_text("50000000000\n", encoding="ascii")
            (v2 / "memory.stat").write_text(
                "anon 12000000000\nactive_file 8000000000\ninactive_file 25000000000\n",
                encoding="ascii",
            )
            self.assertEqual(_read_cgroup_v2_working_set(v2), 25000000000)

            v1 = Path(td) / "v1"
            v1.mkdir()
            (v1 / "memory.usage_in_bytes").write_text("40000000000\n", encoding="ascii")
            (v1 / "memory.stat").write_text(
                "inactive_file 1000000000\ntotal_inactive_file 15000000000\n",
                encoding="ascii",
            )
            self.assertEqual(_read_cgroup_v1_working_set(v1), 25000000000)

            v2_nostat = Path(td) / "v2_nostat"
            v2_nostat.mkdir()
            (v2_nostat / "memory.current").write_text("12345\n", encoding="ascii")
            self.assertEqual(_read_cgroup_v2_working_set(v2_nostat), 12345)

    def test_read_host_resource_limits_reads_cgroup_v2_and_vm_maps(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            cg = Path(td) / "cg"
            cg.mkdir()
            (cg / "memory.max").write_text("137438953472\n", encoding="ascii")
            (cg / "memory.events").write_text("low 0\nhigh 2\noom 1\noom_kill 3\n", encoding="ascii")
            (cg / "pids.current").write_text("42\n", encoding="ascii")
            (cg / "pids.max").write_text("4096\n", encoding="ascii")
            vm_maps = Path(td) / "max_map_count"
            vm_maps.write_text("65530\n", encoding="ascii")

            limits = read_host_resource_limits(cgroup_dir=cg, vm_max_map_count_path=vm_maps)
            self.assertIsInstance(limits, HostResourceLimits)
            self.assertEqual(limits.vm_max_map_count, 65530)
            self.assertEqual(limits.cgroup_memory_max_bytes, 137438953472)
            self.assertEqual(limits.cgroup_oom_kills, 3)
            self.assertEqual(limits.cgroup_pids_current, 42)
            self.assertEqual(limits.cgroup_pids_max, 4096)
            self.assertIsNotNone(limits.open_fds)
            self.assertIsNotNone(limits.fd_soft_limit)

            # "max" values map cleanly to None.
            (cg / "pids.max").write_text("max\n", encoding="ascii")
            self.assertIsNone(read_host_resource_limits(cgroup_dir=cg, vm_max_map_count_path=vm_maps).cgroup_pids_max)


if __name__ == "__main__":
    unittest.main()
