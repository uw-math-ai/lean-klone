"""Unit tests for configuration loading, validation, and host guards."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from lean_klone.config import load_config
from lean_klone.validation import (
    ValidationError,
    full_toolchain_string,
    is_login_node,
    matches_lean_version,
    require_compute_node,
    validate_identifier,
    validate_sbatch_export_value,
    validate_version_tag,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


class ConfigAndValidationTests(unittest.TestCase):
    def test_load_example_config_expands_user_and_relative_repos(self) -> None:
        cfg = load_config(
            REPO_ROOT / "examples/lean-klone.toml",
            env={"USER": "alice", "HOME": "/home/alice"},
        )
        self.assertEqual(cfg.lab.asset_root, Path("/gscratch/amath/alice/lean-klone"))
        self.assertEqual(cfg.project.root, Path("/gscratch/amath/alice/example-lean-project"))
        self.assertEqual(cfg.scratch.node_root, Path("/scr/alice/lean-klone"))
        self.assertEqual(cfg.scratch.tmpdir, Path("/scr/alice/tmp"))
        self.assertEqual(cfg.scratch.scrubbed_root, Path("/gscratch/scrubbed/alice/example-lean-project"))
        self.assertEqual(cfg.repos_path, (REPO_ROOT / "examples/repos.json").resolve())
        self.assertEqual(cfg.profile("mathlib").mem_gb, 320)
        self.assertEqual(cfg.profile("medium").mem_gb, 192)

    def test_env_overrides_beat_toml(self) -> None:
        cfg = load_config(
            REPO_ROOT / "examples/lean-klone.toml",
            env={
                "USER": "bob",
                "LEAN_KLONE_ASSET_ROOT": "/gscratch/amath/asset-override",
                "LEAN_KLONE_ACCOUNT": "stf",
                "LEAN_KLONE_PARTITION": "compute",
                "LEAN_KLONE_SCRATCH_ROOT": "/tmp/bob-scr",
            },
        )
        self.assertEqual(cfg.lab.asset_root, Path("/gscratch/amath/asset-override"))
        self.assertEqual(cfg.slurm.account, "stf")
        self.assertEqual(cfg.slurm.partition, "compute")
        self.assertEqual(cfg.scratch.node_root, Path("/tmp/bob-scr"))

    def test_gpfs_scratch_path_rejected(self) -> None:
        with self.assertRaises(ValidationError):
            load_config(
                REPO_ROOT / "examples/lean-klone.toml",
                env={"USER": "bob", "LEAN_KLONE_SCRATCH_ROOT": "/gscratch/amath/bob/bad-scratch"},
            )
        with self.assertRaises(ValidationError):
            load_config(
                REPO_ROOT / "examples/lean-klone.toml",
                env={"USER": "bob", "LEAN_KLONE_TMPDIR": "/mmfs1/gscratch/amath/bob/tmp"},
            )

    def test_defaults_without_toml_have_no_hardcoded_netid(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cfg = load_config(env={"USER": "researcher42", "HOME": tmp})
            self.assertEqual(cfg.project.root, Path("/gscratch/amath/researcher42/lean-project"))
            self.assertEqual(cfg.scratch.node_root, Path("/scr/researcher42/lean-klone"))
            self.assertNotIn("aurasoph", str(cfg.to_dict()))

    def test_toolchain_tag_and_exact_version_match(self) -> None:
        self.assertEqual(validate_version_tag("leanprover/lean4:v4.37.0-rc1"), "v4.37.0-rc1")
        self.assertEqual(validate_version_tag("leanprover/lean4-nightly:nightly-2026-12-19"), "nightly-2026-12-19")
        self.assertEqual(validate_version_tag("v4.37.0-beta1"), "v4.37.0-beta1")
        self.assertEqual(validate_version_tag("pr-release-9123"), "pr-release-9123")
        self.assertEqual(full_toolchain_string("leanprover/lean4-nightly:nightly-2026-12-19"), "leanprover/lean4-nightly:nightly-2026-12-19")
        self.assertEqual(validate_version_tag("v4.35.0"), "v4.35.0")
        with self.assertRaises(ValidationError):
            validate_version_tag("4.35.0")
        with self.assertRaises(ValidationError):
            validate_version_tag("v4.35.0; rm -rf /")

        self.assertTrue(
            matches_lean_version("Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit abc)", "v4.36.0")
        )
        # Critical regression test: substring match would wrongly accept 4.36.0-rc1 for v4.36.0!
        self.assertFalse(
            matches_lean_version("Lean (version 4.36.0-rc1, x86_64-unknown-linux-gnu, commit abc)", "v4.36.0")
        )

    def test_identifier_validation(self) -> None:
        self.assertEqual(validate_identifier("mathlib4-348837d"), "mathlib4-348837d")
        with self.assertRaises(ValidationError):
            validate_identifier("bad/name")

    def test_login_node_guard_and_sbatch_export_guard(self) -> None:
        self.assertTrue(is_login_node("klone-login03.hyak.local"))
        self.assertFalse(is_login_node("n3493"))
        with self.assertRaises(ValidationError):
            require_compute_node(allow_login=False, hostname="klone-login01")
        require_compute_node(allow_login=True, hostname="klone-login01")
        require_compute_node(allow_login=False, hostname="n3493")

        validate_sbatch_export_value("REPOS", "brouwer:pfr")
        with self.assertRaises(ValidationError):
            validate_sbatch_export_value("TARGET", "rcarleson'_restrict")
        with self.assertRaises(ValidationError):
            validate_sbatch_export_value("REPOS", "brouwer,pfr")

    def test_strict_toml_validation_rejects_typos_and_wrong_types(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            # Unknown top-level section typo (e.g. [slrum]) must fail fast.
            typo_top = root / "typo-top.toml"
            typo_top.write_text("schema = 1\n[slrum]\naccount = 'amath'\n", encoding="utf-8")
            with self.assertRaises(ValidationError) as ctx:
                load_config(typo_top, env={"USER": "alice"})
            self.assertIn("slrum", str(ctx.exception))

            # Unknown profile key typo (mem_g instead of mem_gb) must fail fast.
            typo_prof = root / "typo-prof.toml"
            typo_prof.write_text(
                "schema = 1\n[slurm.profiles.ci]\ncpus = 4\nmem_g = 16\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValidationError) as ctx2:
                load_config(typo_prof, env={"USER": "alice"})
            self.assertIn("mem_g", str(ctx2.exception))

            # Bool masquerading as int (int(True) == 1 in Python) must be rejected.
            bool_cpus = root / "bool-cpus.toml"
            bool_cpus.write_text("schema = 1\n[slurm.profiles.ci]\ncpus = true\n", encoding="utf-8")
            with self.assertRaises(ValidationError):
                load_config(bool_cpus, env={"USER": "alice"})

            # Invalid Slurm time string must be rejected.
            bad_time = root / "bad-time.toml"
            bad_time.write_text("schema = 1\n[slurm.profiles.ci]\ntime = 'forever'\n", encoding="utf-8")
            with self.assertRaises(ValidationError):
                load_config(bad_time, env={"USER": "alice"})


if __name__ == "__main__":
    unittest.main()
