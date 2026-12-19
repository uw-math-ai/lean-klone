"""Boundary tests for symlinks, layer receipts, and nightly toolchain job rendering."""

from __future__ import annotations

import subprocess
import tempfile
import unittest
from pathlib import Path

from lean_klone.config import load_config
from lean_klone.packs import BaseLayerReceipt, PackagePin, _copy_thin_project
from lean_klone.slurm import render_job_script
from lean_klone.validation import ValidationError


class Boundaries(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.ws = self.root / "ws"
        (self.ws / ".lake").mkdir(parents=True)

    def test_symlink_guard_in_thin_project_copy(self) -> None:
        (self.ws / "Foo").mkdir()
        link = self.ws / "Foo/link"
        link.symlink_to(self.root)
        with self.assertRaises(ValidationError):
            _copy_thin_project(self.ws, self.root / "thin")

    def test_receipt_roundtrip_and_nightly_pack_toolchain(self) -> None:
        pin = PackagePin(name="p", rev="abc", pkg_type="path", sub_dir="sub")
        rcpt = BaseLayerReceipt("base", "leanprover/lean4:v4.37.0", "0" * 64, (pin,), 10, "2026-01-01T00:00:00Z", "n", True)
        self.assertEqual(BaseLayerReceipt.from_dict(rcpt.to_dict()).packages, (pin,))

        repo_root = Path(__file__).resolve().parents[1]
        uw_cfg = load_config(repo_root / "examples/uw-commons.toml", env={"USER": "alice"})
        pt = render_job_script("pack-toolchain", uw_cfg, toolchain="nightly-2026-04-01", shell_dir=repo_root / "shell")
        self.assertIn("leanprover/lean4-nightly:$V", pt)
        self.assertEqual(subprocess.run(["bash", "-n"], input=pt, text=True, capture_output=True).returncode, 0)
