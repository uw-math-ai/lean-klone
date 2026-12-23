"""Offline regression tests for layer search paths, artifact mismatches, and base_layer_setup."""

from __future__ import annotations

import io
import json
import os
import re
import subprocess
import tarfile
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

from lean_klone.cli import main as cli_main
from lean_klone.config import load_config
from lean_klone.hashing import file_sha256
from lean_klone.packs import compose_layered_workspace, verify_base_layer_tar, verify_pack_tar
from lean_klone.slurm import render_job_script
from lean_klone.validation import ValidationError

REPO_ROOT = Path(__file__).resolve().parents[1]
ENV_SH = REPO_ROOT / "shell/env.sh"
UW_EXAMPLE = REPO_ROOT / "examples/uw-commons.toml"


def _run_cli(argv: list[str]) -> tuple[int, str, str]:
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    with redirect_stdout(out_buf), redirect_stderr(err_buf):
        rc = cli_main(argv)
    return rc, out_buf.getvalue(), err_buf.getvalue()


class UwCommonsExampleTests(unittest.TestCase):
    def test_uw_commons_example_keeps_outputs_out_of_checkout_and_on_scrubbed(self) -> None:
        cfg = load_config(UW_EXAMPLE, env={"USER": "alice"})
        checkout = Path("/gscratch/amath/alice/uw-commons")
        self.assertNotEqual(cfg.project.root, checkout)
        self.assertFalse(cfg.project.root.is_relative_to(checkout))
        self.assertFalse(cfg.log_dir.is_relative_to(checkout))
        self.assertEqual(cfg.layer_output_dir, Path("/gscratch/scrubbed/alice/lean-klone/packs/layers"))
        self.assertEqual(cfg.layer_search_dirs[0], cfg.layer_output_dir)
        cs = render_job_script(
            "compile-server",
            cfg,
            profile_name="build",
            toolchain="v4.36.0",
            base_layer="uw-commons-v4360",
            shell_dir=REPO_ROOT / "shell",
        )
        self.assertIn(
            'export LEAN_KLONE_LAYER_OUTPUT_DIR="${LEAN_KLONE_LAYER_OUTPUT_DIR:-/gscratch/scrubbed/alice/lean-klone/packs/layers}"',
            cs,
        )
        self.assertIn(
            'LEAN_KLONE_LAYER_DIRS="${LEAN_KLONE_LAYER_DIRS-/gscratch/scrubbed/alice/lean-klone/packs/layers}"',
            cs,
        )
        syn = subprocess.run(["bash", "-n"], input=cs, text=True, capture_output=True)
        self.assertEqual(syn.returncode, 0, syn.stderr)


class DocsSyncTests(unittest.TestCase):
    def test_relative_markdown_links_resolve(self) -> None:
        md_files = [
            REPO_ROOT / "README.md",
            REPO_ROOT / "AGENTS.md",
            REPO_ROOT / "CONTRIBUTING.md",
            *sorted((REPO_ROOT / "docs").glob("*.md")),
        ]
        for md in md_files:
            for target in re.findall(r"\]\(([^)#\s]+)(?:#[^)]*)?\)", md.read_text(encoding="utf-8")):
                if "://" in target or target.startswith("mailto:"):
                    continue
                with self.subTest(doc=md.name, link=target):
                    self.assertTrue((md.parent / target).exists(), f"{md.name} links to missing {target}")

    def test_agent_docs_do_not_reference_removed_modules(self) -> None:
        text = (REPO_ROOT / "AGENTS.md").read_text(encoding="utf-8")
        for removed in ("LEAN-IDIOMS", "DerivedCache", "trust_tier"):
            self.assertNotIn(removed, text)
        for mod in ("tasks", "workloads", "derived", "batch", "scaffold", "diagnostics", "layers", "locks", "archive", "cache"):
            self.assertFalse((REPO_ROOT / "src/lean_klone" / f"{mod}.py").exists())


class LayerConfigTests(unittest.TestCase):
    def test_layer_dirs_config_env_and_validation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            cfg_path = Path(td) / "lean-klone.toml"
            cfg_path.write_text(
                'schema = 1\n[lab]\nlayer_dirs = ["/gscratch/scrubbed/${USER}/layers", "/gscratch/amath/shared/layers"]\n',
                encoding="utf-8",
            )
            cfg = load_config(cfg_path, env={"USER": "alice"})
            self.assertEqual(cfg.layer_output_dir, Path("/gscratch/scrubbed/alice/layers"))
            self.assertEqual(
                cfg.layer_search_dirs[:2],
                (Path("/gscratch/scrubbed/alice/layers"), Path("/gscratch/amath/shared/layers")),
            )
            env_cfg = load_config(cfg_path, env={"USER": "alice", "LEAN_KLONE_LAYER_DIRS": "/a/b:/c/d"})
            self.assertEqual(env_cfg.lab.layer_dirs, (Path("/a/b"), Path("/c/d")))
            for bad in ('["relative/dir"]', '["/x/$(whoami)"]', '["/x/../y"]', '["/has space"]', '"/not/a/list"'):
                cfg_path.write_text(f"schema = 1\n[lab]\nlayer_dirs = {bad}\n", encoding="utf-8")
                with self.assertRaises(ValidationError, msg=bad):
                    load_config(cfg_path, env={"USER": "alice"})

    def test_compose_exclude(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "checkout"
            (proj / "logs").mkdir(parents=True)
            (proj / "packs/layers").mkdir(parents=True)
            (proj / "src").mkdir()
            (proj / "logs/old.log").write_text("x", encoding="utf-8")
            (proj / "packs/layers/old.tar").write_text("x", encoding="utf-8")
            (proj / "src/A.lean").write_text("", encoding="utf-8")
            (proj / "lean-toolchain").write_text("leanprover/lean4:v4.37.0\n", encoding="utf-8")
            base = root / "base"
            base.mkdir()
            (base / "lean-toolchain").write_text("leanprover/lean4:v4.37.0\n", encoding="utf-8")
            (base / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}', encoding="utf-8")
            ws = compose_layered_workspace(base, proj, root / "ws", exclude=("logs", "packs"))
            self.assertTrue((ws.workspace / "src/A.lean").is_file())
            self.assertFalse((ws.workspace / "logs").exists())
            self.assertFalse((ws.workspace / "packs").exists())
            with self.assertRaises(ValidationError):
                compose_layered_workspace(base, proj, root / "ws2", exclude=("../x",))


class ArtifactMismatchTests(unittest.TestCase):
    def _tar(self, root: Path, name: str, *, olean: bool, pkg_trace_only: bool = False) -> Path:
        d = root / name
        lib = d / ".lake/build/lib/lean/Foo"
        lib.mkdir(parents=True)
        (d / "lean-toolchain").write_text("leanprover/lean4:v4.37.0\n", encoding="utf-8")
        (d / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}', encoding="utf-8")
        (lib / "A.trace").write_text("{}", encoding="utf-8")
        (lib / "A.ilean").write_text("{}", encoding="utf-8")
        if olean:
            (lib / "A.olean").write_bytes(b"o")
        if pkg_trace_only:
            plib = d / ".lake/packages/dep/.lake/build/lib/lean"
            plib.mkdir(parents=True)
            (plib / "Dep.trace").write_text("{}", encoding="utf-8")
        tar_path = root / f"{name}.tar"
        with tarfile.open(tar_path, "w") as tf:
            tf.add(d, arcname=name)
        return tar_path

    def test_traces_without_olean_are_errors_unless_allowed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            good = self._tar(root, "good", olean=True)
            self.assertTrue(verify_pack_tar(good, require_receipt=False).ok)
            self.assertTrue(verify_base_layer_tar(good, require_receipt=False).ok)

            bad = self._tar(root, "bad", olean=False)
            rep = verify_pack_tar(bad, require_receipt=False)
            self.assertFalse(rep.ok)
            self.assertTrue(any("no matching .olean" in e for e in rep.errors), rep.errors)
            self.assertFalse(verify_base_layer_tar(bad, require_receipt=False).ok)
            relaxed = verify_pack_tar(bad, require_receipt=False, allow_missing_artifacts=True)
            self.assertTrue(relaxed.ok, relaxed.errors)
            self.assertTrue(any("no matching .olean" in w for w in relaxed.warnings))

            # Per-module check: oleans present for the root package do not mask a dependency gap.
            partial = self._tar(root, "partial", olean=True, pkg_trace_only=True)
            prep = verify_pack_tar(partial, require_receipt=False)
            self.assertFalse(prep.ok)
            self.assertTrue(any("Dep" in e for e in prep.errors), prep.errors)

            rc, _, _ = _run_cli(["pack", "verify", str(bad), "--no-receipt"])
            self.assertEqual(rc, 1)
            rc2, _, _ = _run_cli(["pack", "verify", str(bad), "--no-receipt", "--allow-missing-artifacts"])
            self.assertEqual(rc2, 0)
            rc3, _, _ = _run_cli(["layer", "verify", str(bad), "--no-receipt", "--allow-missing-artifacts"])
            self.assertEqual(rc3, 0)


class BaseLayerExtractionTests(unittest.TestCase):
    def _env(self, root: Path) -> dict[str, str]:
        return {
            **os.environ,
            "LEAN_KLONE_SCRATCH": str(root / "scr"),
            "LEAN_KLONE_TMPDIR": str(root / "tmp"),
            "LEAN_KLONE_HOSTNAME": "n3432",
            "LEAN_KLONE_PY": "python3",
            "LEAN_KLONE_ASSET_ROOT": str(root / "assets"),
            "LEAN_KLONE_PROJECT_ROOT": str(root / "proj-root"),
        }

    def _publish(self, out_dir: Path, name: str, marker: str, *, receipt: bool = True) -> Path:
        stage = out_dir / f".src-{marker}" / name
        (stage / ".lake/build/lib/lean").mkdir(parents=True)
        (stage / "lean-toolchain").write_text("leanprover/lean4:v4.37.0\n", encoding="utf-8")
        (stage / ".lake/build/lib/lean/A.trace").write_text(marker, encoding="utf-8")
        tar_path = out_dir / f"{name}.tar"
        out_dir.mkdir(parents=True, exist_ok=True)
        with tarfile.open(tar_path, "w") as tf:
            tf.add(stage, arcname=name)
        ok = Path(str(tar_path) + ".ok")
        if receipt:
            ok.write_text(
                json.dumps({"verified": True, "bytes": tar_path.stat().st_size, "sha256": file_sha256(tar_path)}),
                encoding="utf-8",
            )
        else:
            ok.unlink(missing_ok=True)
        return tar_path

    def _setup(self, env: dict[str, str], name: str, extra: str = "") -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            ["bash", "-c", f'set -euo pipefail; source "{ENV_SH}"; {extra} base_layer_setup {name}; echo "LAYER=$LEAN_KLONE_BASE_LAYER"'],
            env=env,
            capture_output=True,
            text=True,
        )

    def test_search_path_receipt_keying_and_required_receipt(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            env = self._env(root)
            scrubbed_layers = root / "scrubbed/packs/layers"
            env["LEAN_KLONE_LAYER_DIRS"] = f"{root / 'nonexistent'}:{scrubbed_layers}"

            # Not found anywhere -> clear error listing the search path.
            r0 = self._setup(env, "demo")
            self.assertNotEqual(r0.returncode, 0)
            self.assertIn("no layer/pack tar found", r0.stderr)
            self.assertIn(str(scrubbed_layers), r0.stderr)

            # Found on the configured scrubbed layer dir; extraction keyed by receipt sha.
            t1 = self._publish(scrubbed_layers, "demo", "v1")
            sha1 = file_sha256(t1)
            r1 = self._setup(env, "demo")
            self.assertEqual(r1.returncode, 0, r1.stderr)
            dir1 = root / "scr/layers" / f"demo-{sha1[:12]}"
            self.assertIn(f"LAYER={dir1}", r1.stdout)
            self.assertEqual((dir1 / ".ok").read_text(encoding="utf-8").strip(), sha1)
            r1b = self._setup(env, "demo")
            self.assertIn("cache_hit=1", r1b.stdout)

            # Republish under the same name -> NEW extraction dir, never the stale one.
            t2 = self._publish(scrubbed_layers, "demo", "v2-different")
            sha2 = file_sha256(t2)
            self.assertNotEqual(sha1, sha2)
            r2 = self._setup(env, "demo")
            self.assertEqual(r2.returncode, 0, r2.stderr)
            dir2 = root / "scr/layers" / f"demo-{sha2[:12]}"
            self.assertIn(f"LAYER={dir2}", r2.stdout)
            self.assertEqual((dir2 / ".lake/build/lib/lean/A.trace").read_text(encoding="utf-8"), "v2-different")

            # Missing receipt (e.g. mid-publish) is refused unless explicitly overridden.
            self._publish(scrubbed_layers, "demo", "v3", receipt=False)
            r3 = self._setup(env, "demo")
            self.assertNotEqual(r3.returncode, 0)
            self.assertIn("missing receipt", r3.stderr)
            r3b = self._setup({**env, "LEAN_KLONE_ALLOW_UNRECEIPTED_LAYER": "1"}, "demo")
            self.assertEqual(r3b.returncode, 0, r3b.stderr)
            self.assertIn("/demo-nr", r3b.stdout)

            # OUTPUT_PACK_DIR is searched first.
            alt = root / "alt"
            self._publish(alt, "demo", "alt")
            r4 = self._setup({**env, "OUTPUT_PACK_DIR": str(alt)}, "demo")
            self.assertEqual(r4.returncode, 0, r4.stderr)
            self.assertIn(f"demo-{file_sha256(alt / 'demo.tar')[:12]}", r4.stdout)

    def test_receipt_digest_mismatch_and_bad_receipts_are_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            env = self._env(root)
            out = root / "layers"
            tar_path = self._publish(out, "demo", "AAAA")
            good_sha = file_sha256(tar_path)
            self._publish(out / "other", "demo", "BBBB")
            (out / "other/demo.tar").replace(tar_path)
            ok = Path(str(tar_path) + ".ok")
            ok.write_text(json.dumps({"verified": True, "bytes": tar_path.stat().st_size, "sha256": good_sha}), encoding="utf-8")
            r = self._setup(env, "demo", extra=f'OUTPUT_PACK_DIR="{out}";')
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("sha256", r.stderr)
            self.assertFalse(any(p.name.startswith("demo-") for p in (root / "scr/layers").iterdir()))

            for receipt in (
                {"verified": True, "bytes": tar_path.stat().st_size},
                {"verified": True, "bytes": tar_path.stat().st_size, "sha256": "zz"},
                {"verified": False, "bytes": tar_path.stat().st_size, "sha256": "0" * 64},
                {"verified": True, "sha256": "0" * 64},
            ):
                ok.write_text(json.dumps(receipt), encoding="utf-8")
                rr = self._setup(env, "demo", extra=f'OUTPUT_PACK_DIR="{out}";')
                self.assertNotEqual(rr.returncode, 0, receipt)
                self.assertIn("invalid layer/pack receipt", rr.stderr)


if __name__ == "__main__":
    unittest.main()
