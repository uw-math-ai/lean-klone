"""Offline first-run checks. No cluster, downloads or real container runtime."""

import os
import subprocess
import tarfile
import tempfile
import unittest
from pathlib import Path

from lean_klone.config import load_config
from lean_klone.slurm import render_job_script
from lean_klone.validation import ValidationError

ROOT = Path(__file__).resolve().parents[1]
JOB = ROOT / "examples/bootstrap/elan-minimal.sbatch"


class BootstrapTests(unittest.TestCase):
    def test_asset_root_precedence_and_rendered_defaults(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            config = root / "lean-klone.toml"
            config.write_text("[lab]\n")
            default = load_config(config, env={"USER": "alice"})
            self.assertEqual(default.lab.asset_root, Path("/gscratch/amath/alice/lean-klone"))
            with self.assertRaises(ValidationError):
                load_config(config, env={})
            config.write_text('[lab]\nasset_root = "/custom/${USER}"\n')
            cfg = load_config(config, env={"USER": "alice"})
            self.assertEqual(cfg.lab.asset_root, Path("/custom/alice"))
            job = render_job_script("pack-toolchain", cfg, toolchain="v4.37.0", shell_dir=ROOT / "shell")
            env = {
                "PATH": os.environ["PATH"], "USER": "alice",
                "LEAN_KLONE_SCRATCH": str(root / "scratch"), "LEAN_KLONE_TMPDIR": str(root / "tmp"),
                "LEAN_KLONE_ASSET_ROOT": str(root / "override"),
            }
            override = load_config(config, env=env)
            self.assertEqual(override.lab.container_image, root / "override/containers/noble-scm.sif")
            self.assertEqual(override.lab.elan_pack, root / "override/packs/elan-minimal.tar")
            preamble = job.split('V="v4.37.0"', 1)[0]
            self.assertNotIn("elan_setup", preamble)
            result = subprocess.run(
                ["bash", "-c", preamble + 'echo "$LEAN_KLONE_SIF $LEAN_KLONE_ELAN_PACK"'],
                env=env, check=True, text=True, capture_output=True,
            )
            self.assertEqual(result.stdout.splitlines()[-1], f"{override.lab.container_image} {override.lab.elan_pack}")
            config.write_text('[lab]\ncontainer_image="/custom/image.sif"\nelan_pack="/custom/elan.tar"\n')
            explicit = load_config(config, env=env)
            self.assertEqual(explicit.lab.container_image, Path("/custom/image.sif"))
            self.assertEqual(explicit.lab.elan_pack, Path("/custom/elan.tar"))
            for bad in ('""', 'false', '"../root"', '"/x/../y"', '"/x/$(oops)"'):
                config.write_text(f"[lab]\nasset_root = {bad}\n")
                with self.subTest(bad=bad), self.assertRaises(ValidationError):
                    load_config(config, env={"USER": "alice"})

    def test_minimal_pack_publication_and_failure(self) -> None:
        subprocess.run(["bash", "-n", str(JOB)], check=True)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            assets = root / "assets"
            image = assets / "containers/noble-scm.sif"
            image.parent.mkdir(parents=True)
            image.write_bytes(b"offline")
            fake = root / "fake-apptainer"
            fake.write_text("""#!/usr/bin/env bash
set -eu
[[ "$*" == *"--default-toolchain none"* ]]
[[ "$*" == *"elan-init.sh"* ]]
[[ "$*" == *"$LEAN_KLONE_ASSET_ROOT/containers/noble-scm.sif"* ]]
[[ "$INSTALL" == yes ]] || exit 23
while [[ "$1" != --pwd ]]; do shift; done
mkdir -p "$2/elan/bin"
echo shim > "$2/elan/bin/elan"
chmod +x "$2/elan/bin/elan"
""")
            fake.chmod(0o700)
            env = {
                "PATH": os.environ["PATH"], "USER": "alice", "SLURM_SUBMIT_DIR": str(ROOT),
                "LEAN_KLONE_APPTAINER": str(fake), "LEAN_KLONE_STAGE_SIF": "0",
                "LEAN_KLONE_ASSET_ROOT": str(assets), "LEAN_KLONE_HOSTNAME": "n0001",
                "LEAN_KLONE_SCRATCH": str(root / "scratch"), "LEAN_KLONE_TMPDIR": str(root / "tmp"),
            }

            def run(install: str) -> subprocess.CompletedProcess[str]:
                return subprocess.run(
                    ["bash", str(JOB)], env={**env, "INSTALL": install}, text=True,
                    capture_output=True, start_new_session=True,
                )

            pack = assets / "packs/elan-minimal.tar"
            self.assertEqual(run("no").returncode, 23)
            self.assertFalse(pack.exists())
            self.assertFalse(list(pack.parent.glob(".elan-stage.*")))
            success = run("yes")
            self.assertEqual(success.returncode, 0, success.stderr)
            with tarfile.open(pack) as archive:
                self.assertEqual(archive.getnames(), ["elan", "elan/bin", "elan/bin/elan"])
            before = pack.read_bytes()
            self.assertIn("refusing to replace", run("yes").stderr)
            self.assertEqual(pack.read_bytes(), before)
