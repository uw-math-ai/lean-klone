"""Offline Bash unit tests for shell/env.sh and shell/inbox using fake apptainer/lean."""

from __future__ import annotations

import os
import stat
import subprocess
import tarfile
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
ENV_SH = REPO_ROOT / "shell/env.sh"
INBOX_BIN = REPO_ROOT / "shell/inbox"


class ShellRuntimeTests(unittest.TestCase):
    def test_bash_syntax_check(self) -> None:
        res = subprocess.run(["bash", "-n", str(ENV_SH), str(INBOX_BIN)], capture_output=True, text=True)
        self.assertEqual(res.returncode, 0, res.stderr)

    def test_isolated_inbox_scrubs_env_and_passes_hardened_flags(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            fake_apptainer = root / "fake-apptainer"
            fake_apptainer.write_text(
                "#!/usr/bin/env bash\n"
                "echo \"ARGV:$*\"\n"
                "echo \"LEAK_APP=${APPTAINER_BIND:-NONE}\"\n"
                "echo \"LEAK_SING=${SINGULARITYENV_FOO:-NONE}\"\n",
                encoding="utf-8",
            )
            fake_apptainer.chmod(fake_apptainer.stat().st_mode | stat.S_IXUSR)

            proj = root / "proj"
            (proj / ".lake/packages").mkdir(parents=True)
            lean_home = root / "toolchains/v4.37.0-rc1"
            lean_home.mkdir(parents=True)

            env = {
                **os.environ,
                "LEAN_KLONE_ASSET_ROOT": str(root / "assets"),
                "LEAN_KLONE_PROJECT_ROOT": str(root / "project"),
                "LEAN_KLONE_SCRATCH": str(root / "scr"),
                "LEAN_KLONE_TMPDIR": str(root / "tmp"),
                "LEAN_KLONE_SIF": str(root / "noble-scm.sif"),
                "LEAN_KLONE_ENV_SH": str(ENV_SH),
                "APPTAINER_BIN": str(fake_apptainer),
                "LEAN_HOME": str(lean_home),
                "INBOX_RW_LAKE": "1",
                "INBOX_RO": f"{root / 'trusted'}\n",
                "LEAN_NUM_THREADS": "4",
                "TZ": "UTC",
                "APPTAINER_BIND": "/should-be-scrubbed",
                "SINGULARITYENV_FOO": "secret",
            }
            res = subprocess.run(
                [str(INBOX_BIN), "--isolated", str(proj), "lake", "build"],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertIn("--containall --cleanenv --no-mount bind-paths,hostfs,home,cwd --net --network none", res.stdout)
            self.assertIn("--env LAKE_NO_CACHE=1", res.stdout)
            self.assertIn("--env LAKE_ARTIFACT_CACHE=false", res.stdout)
            self.assertIn("--env LEAN_NUM_THREADS=4", res.stdout)
            self.assertIn("--env TZ=UTC", res.stdout)
            self.assertIn(f"--bind {proj / '.lake'}:{proj / '.lake'}:rw", res.stdout)
            self.assertIn(f"--bind {proj / '.lake/packages'}:{proj / '.lake/packages'}:ro", res.stdout)
            self.assertIn(f"--bind {root / 'trusted'}:{root / 'trusted'}:ro", res.stdout)
            self.assertIn("LEAK_APP=NONE", res.stdout)
            self.assertIn("LEAK_SING=NONE", res.stdout)

            # Invalid LEAN_NUM_THREADS must be rejected cleanly by inbox --isolated.
            bad_threads = subprocess.run(
                [str(INBOX_BIN), "--isolated", str(proj), "lake", "build"],
                env={**env, "LEAN_NUM_THREADS": "4;echo pwned"},
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(bad_threads.returncode, 0)
            self.assertIn("LEAN_NUM_THREADS", bad_threads.stderr)

            # Calling inbox with DIR but no CMD must fail cleanly with a clear error.
            no_cmd = subprocess.run([str(INBOX_BIN), "--isolated", str(proj)], env=env, capture_output=True, text=True)
            self.assertNotEqual(no_cmd.returncode, 0)
            self.assertIn("requires CMD", no_cmd.stderr)

            # Symlinked .lake/packages must bind-mount its resolved physical path :ro.
            shared_pkgs = (root / "shared-packages").resolve()
            shared_pkgs.mkdir(parents=True)
            proj_sym = root / "proj-sym"
            (proj_sym / ".lake").mkdir(parents=True)
            os.symlink(shared_pkgs, proj_sym / ".lake/packages")
            sym_res = subprocess.run(
                [str(INBOX_BIN), "--isolated", str(proj_sym), "lake", "build"],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(sym_res.returncode, 0, sym_res.stderr)
            self.assertIn(f"--bind {shared_pkgs}:{shared_pkgs}:ro", sym_res.stdout)
            self.assertNotIn(f"--bind {proj_sym / '.lake/packages'}:", sym_res.stdout)

    def test_isolated_inbox_binds_symlinked_lake_build_and_config_ro(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            fake_apptainer = root / "fake-apptainer"
            fake_apptainer.write_text(
                "#!/usr/bin/env bash\n"
                "echo \"ARGV:$*\"\n",
                encoding="utf-8",
            )
            fake_apptainer.chmod(fake_apptainer.stat().st_mode | stat.S_IXUSR)

            lean_home = root / "toolchains/v4.36.0"
            lean_home.mkdir(parents=True)

            # External real targets for symlinked .lake/build (dir) and .lake/config (file).
            real_build = (root / "shared-build").resolve()
            real_build.mkdir(parents=True)
            real_config_file = (root / "shared-config" / "config.json").resolve()
            real_config_file.parent.mkdir(parents=True)
            real_config_file.write_text("{}\n", encoding="utf-8")

            ws = root / "ws-sym"
            (ws / ".lake").mkdir(parents=True)
            os.symlink(real_build, ws / ".lake/build")
            os.symlink(real_config_file, ws / ".lake/config")

            env = {
                **os.environ,
                "LEAN_KLONE_ASSET_ROOT": str(root / "assets"),
                "LEAN_KLONE_PROJECT_ROOT": str(root / "project"),
                "LEAN_KLONE_SCRATCH": str(root / "scr"),
                "LEAN_KLONE_TMPDIR": str(root / "tmp"),
                "LEAN_KLONE_SIF": str(root / "noble-scm.sif"),
                "LEAN_KLONE_ENV_SH": str(ENV_SH),
                "APPTAINER_BIN": str(fake_apptainer),
                "LEAN_HOME": str(lean_home),
            }
            res = subprocess.run(
                [str(INBOX_BIN), "--isolated", str(ws), "lake", "serve"],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertIn(f"--bind {real_build}:{real_build}:ro", res.stdout)
            self.assertIn(f"--bind {real_config_file}:{real_config_file}:ro", res.stdout)
            self.assertNotIn(f"--bind {ws / '.lake/build'}:", res.stdout)
            self.assertNotIn(f"--bind {ws / '.lake/config'}:", res.stdout)

            # Also verify symlinked .lake/config pointing to a directory.
            real_config_dir = (root / "shared-config-dir").resolve()
            real_config_dir.mkdir(parents=True)
            ws_dir_cfg = root / "ws-sym-dir"
            (ws_dir_cfg / ".lake").mkdir(parents=True)
            os.symlink(real_build, ws_dir_cfg / ".lake/build")
            os.symlink(real_config_dir, ws_dir_cfg / ".lake/config")
            res_dir = subprocess.run(
                [str(INBOX_BIN), "--isolated", str(ws_dir_cfg), "lake", "serve"],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(res_dir.returncode, 0, res_dir.stderr)
            self.assertIn(f"--bind {real_build}:{real_build}:ro", res_dir.stdout)
            self.assertIn(f"--bind {real_config_dir}:{real_config_dir}:ro", res_dir.stdout)

            # Non-symlinked local .lake/build and .lake/config should not add redundant :ro binds.
            ws_local = root / "ws-local"
            (ws_local / ".lake/build").mkdir(parents=True)
            (ws_local / ".lake/config").write_text("{}\n", encoding="utf-8")
            res_local = subprocess.run(
                [str(INBOX_BIN), "--isolated", str(ws_local), "lake", "serve"],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(res_local.returncode, 0, res_local.stderr)
            self.assertNotIn(f"--bind {ws_local.resolve() / '.lake/build'}:", res_local.stdout)
            self.assertNotIn(f"--bind {ws_local.resolve() / '.lake/config'}:", res_local.stdout)

    def test_base_layer_setup_refreshes_package_git_index(self) -> None:
        if subprocess.run(["which", "git"], capture_output=True).returncode != 0:
            self.skipTest("git not available")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            layer_name = "git-idx-layer"
            stage = root / "build-layer" / layer_name
            pkg = stage / ".lake/packages/dep"
            (pkg / ".lake/build/lib/lean").mkdir(parents=True)
            (stage / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (pkg / ".lake/build/lib/lean/Dep.trace").write_text("{}", encoding="utf-8")
            (pkg / "Dep.lean").write_text("def x := 1\n", encoding="utf-8")

            git_env = {
                **os.environ,
                "GIT_AUTHOR_NAME": "test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_COMMITTER_NAME": "test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
            }
            subprocess.run(["git", "-C", str(pkg), "init", "-q"], env=git_env, check=True)
            subprocess.run(["git", "-C", str(pkg), "add", "Dep.lean"], env=git_env, check=True)
            subprocess.run(["git", "-C", str(pkg), "commit", "-q", "-m", "init"], env=git_env, check=True)

            orig_ino = (pkg / "Dep.lean").stat().st_ino
            orig_index_bytes = (pkg / ".git/index").read_bytes()

            tar_path = root / f"{layer_name}.tar"
            with tarfile.open(tar_path, "w") as tf:
                tf.add(stage, arcname=layer_name)

            import hashlib, json

            sha = hashlib.sha256(tar_path.read_bytes()).hexdigest()
            (root / f"{layer_name}.tar.ok").write_text(
                json.dumps({"verified": True, "bytes": tar_path.stat().st_size, "sha256": sha}) + "\n",
                encoding="utf-8",
            )

            env = {
                **os.environ,
                "LEAN_KLONE_ASSET_ROOT": str(root / "assets"),
                "LEAN_KLONE_PROJECT_ROOT": str(root / "project"),
                "LEAN_KLONE_SCRATCH": str(root / "scr"),
                "LEAN_KLONE_TMPDIR": str(root / "tmp"),
                "LEAN_KLONE_SIF": str(root / "noble-scm.sif"),
                "LEAN_KLONE_HOSTNAME": "n3493",
            }
            res = subprocess.run(
                [
                    "bash",
                    "-c",
                    f'set -euo pipefail; source "{ENV_SH}"; base_layer_setup "{layer_name}" "{tar_path}"; echo "DEST=$LEAN_KLONE_BASE_LAYER"',
                ],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            dest_line = next(ln for ln in res.stdout.splitlines() if ln.startswith("DEST="))
            dest = Path(dest_line.split("=", 1)[1])
            extracted_pkg = dest / ".lake/packages/dep"
            extracted_ino = (extracted_pkg / "Dep.lean").stat().st_ino
            self.assertNotEqual(extracted_ino, orig_ino)

            # .git/index must have been refreshed with the extracted file's inode!
            refreshed_index_bytes = (extracted_pkg / ".git/index").read_bytes()
            self.assertNotEqual(refreshed_index_bytes, orig_index_bytes)
            dbg = subprocess.run(
                ["git", "-C", str(extracted_pkg), "ls-files", "--debug", "Dep.lean"],
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertIn(f"ino: {extracted_ino}", dbg.stdout)

    def test_toolchain_setup_flock_exact_version_and_login_guard(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            assets = root / "assets"
            tc_dir = assets / "packs/toolchains"
            tc_dir.mkdir(parents=True)

            # Build a fake toolchain-v4.36.0.tar whose bin/lean reports 4.36.0-rc1 (should fail!)
            def write_tc_tar(tag: str, reported_version: str) -> Path:
                stage = root / f"stage-{tag}-{reported_version.split()[2]}"
                bin_dir = stage / tag / "bin"
                bin_dir.mkdir(parents=True, exist_ok=True)
                lean = bin_dir / "lean"
                lean.write_text(f"#!/usr/bin/env bash\necho '{reported_version}'\n", encoding="utf-8")
                lean.chmod(0o755)
                out_tar = tc_dir / f"toolchain-{tag}.tar"
                with tarfile.open(out_tar, "w") as tf:
                    tf.add(stage / tag, arcname=tag)
                return out_tar

            # Fake apptainer that simply runs the command after SIF arg.
            fake_app = root / "fake-apptainer"
            fake_app.write_text(
                "#!/usr/bin/env bash\n"
                "while [[ $# -gt 0 ]]; do\n"
                "  if [[ \"$1\" == *.sif ]]; then shift; break; fi\n"
                "  shift\n"
                "done\n"
                "exec \"$@\"\n",
                encoding="utf-8",
            )
            fake_app.chmod(0o755)

            base_env = {
                **os.environ,
                "LEAN_KLONE_ASSET_ROOT": str(assets),
                "LEAN_KLONE_PROJECT_ROOT": str(root / "proj"),
                "LEAN_KLONE_SCRATCH": str(root / "scr"),
                "LEAN_KLONE_TMPDIR": str(root / "tmp"),
                "LEAN_KLONE_SIF": str(root / "noble-scm.sif"),
                "APPTAINER_BIN": str(fake_app),
                "LEAN_KLONE_HOSTNAME": "n3493",
            }

            # 1. Login node guard blocks toolchain_setup on klone-login03.
            write_tc_tar("v4.36.0", "Lean (version 4.36.0, x86_64-unknown-linux-gnu, Release)")
            login_res = subprocess.run(
                ["bash", "-c", f'source "{ENV_SH}" && toolchain_setup v4.36.0'],
                env={**base_env, "LEAN_KLONE_HOSTNAME": "klone-login03"},
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(login_res.returncode, 0)
            self.assertIn("login node", login_res.stderr)

            # 2. Exact match succeeds on compute node and creates .ok marker.
            ok_res = subprocess.run(
                ["bash", "-c", f'source "{ENV_SH}" && toolchain_setup v4.36.0 && echo "HOME=$LEAN_HOME"'],
                env=base_env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(ok_res.returncode, 0, ok_res.stderr)
            self.assertTrue((root / "scr/toolchains/v4.36.0/.ok").is_file())

            # 3. rc1 version masquerading as release v4.37.0 MUST be rejected.
            write_tc_tar("v4.37.0", "Lean (version 4.37.0-rc1, x86_64-unknown-linux-gnu, Release)")
            bad_res = subprocess.run(
                ["bash", "-c", f'source "{ENV_SH}" && toolchain_setup v4.37.0'],
                env=base_env,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(bad_res.returncode, 0)
            self.assertIn("toolchain tar is not v4.37.0", bad_res.stderr)


if __name__ == "__main__":
    unittest.main()
