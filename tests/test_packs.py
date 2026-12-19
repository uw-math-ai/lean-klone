"""Unit tests for immutable pack verification, registries, receipts, and workspace composition."""

from __future__ import annotations

import json
import tarfile
import tempfile
import unittest
from pathlib import Path

from lean_klone.packs import (
    RepoPin,
    compose_layered_workspace,
    lean_file_to_module,
    load_repo_pins,
    make_pack_receipt,
    project_source_roots,
    read_pack_receipt,
    verify_pack_tar,
    write_receipt,
)
from lean_klone.validation import ValidationError

REPO_ROOT = Path(__file__).resolve().parents[1]


def _make_fake_pack(
    dest_tar: Path,
    pack_name: str,
    *,
    toolchain: str = "leanprover/lean4:v4.35.0",
    include_trace: bool = True,
    include_olean: bool = True,
    include_pkg_git: bool = True,
    include_root_git: bool = False,
    is_mathlib: bool = False,
    include_mathlib_dep: bool = True,
    extra_package: str | None = None,
) -> int:
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp) / pack_name
        (base / ".lake/build/lib/lean/Foo").mkdir(parents=True)
        (base / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
        if include_trace:
            (base / ".lake/build/lib/lean/Foo/Basic.trace").write_text("{}", encoding="utf-8")
        if include_olean:
            (base / ".lake/build/lib/lean/Foo/Basic.olean").write_bytes(b"olean")
        if is_mathlib:
            (base / "Mathlib.lean").write_text("import Mathlib.Init\n", encoding="utf-8")
        elif include_mathlib_dep:
            (base / ".lake/packages/mathlib").mkdir(parents=True)
            (base / ".lake/packages/mathlib/lakefile.lean").write_text("-- mathlib\n", encoding="utf-8")
            if include_pkg_git:
                (base / ".lake/packages/mathlib/.git").mkdir(parents=True)
                (base / ".lake/packages/mathlib/.git/HEAD").write_text("ref: refs/heads/main\n", encoding="utf-8")
        if extra_package is not None:
            pkg_dir = base / ".lake/packages" / extra_package
            pkg_dir.mkdir(parents=True)
            (pkg_dir / "lakefile.toml").write_text(f'name = "{extra_package}"\n', encoding="utf-8")
            if include_pkg_git:
                (pkg_dir / ".git").mkdir(parents=True)
                (pkg_dir / ".git/HEAD").write_text("ref: refs/heads/main\n", encoding="utf-8")
        if include_root_git:
            (base / ".git").mkdir()
            (base / ".git/HEAD").write_text("ref: refs/heads/main\n", encoding="utf-8")

        with tarfile.open(dest_tar, "w") as tf:
            tf.add(base, arcname=pack_name)
    with tarfile.open(dest_tar, "r") as tf:
        return len(tf.getmembers())


class PackTests(unittest.TestCase):
    def test_load_example_repos(self) -> None:
        pins = load_repo_pins(REPO_ROOT / "examples/repos.json")
        self.assertIn("brouwer", pins)
        self.assertIn("mathlib4", pins)
        self.assertEqual(pins["mathlib4"].version_tag, "v4.37.0-rc1")

    def test_verify_good_pack_with_receipt_and_sha256(self) -> None:
        pins = load_repo_pins(REPO_ROOT / "examples/repos.json")
        pin = pins["brouwer"]
        with tempfile.TemporaryDirectory() as tmp:
            tar_path = Path(tmp) / f"{pin.pack}.tar"
            entries = _make_fake_pack(tar_path, pin.pack, toolchain=pin.lean_toolchain)
            receipt = make_pack_receipt(tar_path, pin, entry_count=entries, compute_sha256=True)
            write_receipt(str(tar_path) + ".ok", receipt)

            report = verify_pack_tar(tar_path, pin=pin, require_receipt=True, check_sha256=True)
            self.assertTrue(report.ok, report.errors)
            self.assertEqual(report.trace_count, 1)
            self.assertTrue(report.has_package_git)
            self.assertFalse(report.has_forbidden_root_git)

    def test_missing_traces_or_stripped_package_git_fails(self) -> None:
        pins = load_repo_pins(REPO_ROOT / "examples/repos.json")
        pin = pins["brouwer"]
        with tempfile.TemporaryDirectory() as tmp:
            no_trace = Path(tmp) / "no-trace.tar"
            _make_fake_pack(no_trace, pin.pack, include_trace=False)
            r1 = verify_pack_tar(no_trace, pin=pin, require_receipt=False)
            self.assertFalse(r1.ok)
            self.assertTrue(any("*.trace" in e for e in r1.errors))

            no_olean = Path(tmp) / "no-olean.tar"
            _make_fake_pack(no_olean, pin.pack, include_olean=False)
            r_pair = verify_pack_tar(no_olean, pin=pin, require_receipt=False)
            self.assertFalse(r_pair.ok)
            self.assertTrue(any("no matching .olean" in e for e in r_pair.errors))

            no_pkg_git = Path(tmp) / "no-pkg-git.tar"
            _make_fake_pack(no_pkg_git, pin.pack, include_pkg_git=False)
            r2 = verify_pack_tar(no_pkg_git, pin=pin, require_receipt=False)
            self.assertFalse(r2.ok)
            self.assertTrue(any(".lake/packages/*/.git" in e for e in r2.errors))

    def test_root_git_produces_warning(self) -> None:
        pins = load_repo_pins(REPO_ROOT / "examples/repos.json")
        pin = pins["mathlib4"]
        with tempfile.TemporaryDirectory() as tmp:
            tar_path = Path(tmp) / f"{pin.pack}.tar"
            _make_fake_pack(
                tar_path,
                pin.pack,
                toolchain=pin.lean_toolchain,
                is_mathlib=True,
                include_root_git=True,
            )
            rep = verify_pack_tar(tar_path, pin=pin, require_receipt=False)
            self.assertTrue(rep.ok)
            self.assertTrue(rep.has_forbidden_root_git)
            self.assertTrue(len(rep.warnings) >= 1)

    def test_mathlib_required_by_pin_receipt_or_flag_rejects_missing_mathlib(self) -> None:
        pins = load_repo_pins(REPO_ROOT / "examples/repos.json")
        brouwer = pins["brouwer"]
        self.assertEqual(brouwer.metadata["scopes"], ["GameTheory", "Gametheory"])
        self.assertEqual(brouwer.metadata["size_class"], "small")
        self.assertIn("mathlib_rev", brouwer.metadata)
        with tempfile.TemporaryDirectory() as tmp:
            tar_path = Path(tmp) / f"{brouwer.pack}.tar"
            entries = _make_fake_pack(
                tar_path,
                brouwer.pack,
                toolchain=brouwer.lean_toolchain,
                include_mathlib_dep=False,
            )
            # 1. Pin declares mathlib_rev -> missing Mathlib must fail!
            rep_pin = verify_pack_tar(tar_path, pin=brouwer, require_receipt=False)
            self.assertFalse(rep_pin.ok)
            self.assertTrue(rep_pin.mathlib_required)
            self.assertFalse(rep_pin.has_mathlib_or_dep)
            self.assertTrue(any("Mathlib" in e for e in rep_pin.errors))

            # 2. Receipt declares mathlib_rev (even without pin) -> must fail!
            receipt = make_pack_receipt(tar_path, brouwer, entry_count=entries, compute_sha256=False)
            self.assertEqual(receipt.metadata["mathlib_rev"], brouwer.metadata["mathlib_rev"])
            write_receipt(str(tar_path) + ".ok", receipt)
            rep_rcpt = verify_pack_tar(tar_path, require_receipt=True)
            self.assertFalse(rep_rcpt.ok)
            self.assertTrue(rep_rcpt.mathlib_required)
            self.assertTrue(any("Mathlib" in e for e in rep_rcpt.errors))

            # 3. No pin/receipt, explicit require_mathlib=True -> must fail!
            rep_flag = verify_pack_tar(tar_path, require_receipt=False, require_mathlib=True)
            self.assertFalse(rep_flag.ok)
            self.assertTrue(rep_flag.mathlib_required)

            # 4. Explicit require_mathlib=False overrides pin/receipt requirement.
            rep_override = verify_pack_tar(tar_path, pin=brouwer, require_receipt=True, require_mathlib=False)
            self.assertTrue(rep_override.ok, rep_override.errors)
            self.assertFalse(rep_override.mathlib_required)

    def test_standalone_non_mathlib_pack_passes_while_keeping_trace_and_pkg_git_checks(self) -> None:
        pins = load_repo_pins(REPO_ROOT / "examples/repos.json")
        lg = pins["lean-graph"]
        self.assertEqual(lg.commit, "4fffac34af4d2bbc9dddb98ad77b01f29d3edfd0")
        self.assertEqual(lg.metadata, {})
        with tempfile.TemporaryDirectory() as tmp:
            tar_pure = Path(tmp) / f"{lg.pack}.tar"
            entries = _make_fake_pack(
                tar_pure,
                lg.pack,
                toolchain=lg.lean_toolchain,
                include_mathlib_dep=False,
            )
            receipt = make_pack_receipt(tar_pure, lg, entry_count=entries, compute_sha256=True)
            self.assertEqual(receipt.metadata, {})
            self.assertNotIn("mathlib_rev", receipt.to_dict())
            write_receipt(str(tar_pure) + ".ok", receipt)

            r_pin = verify_pack_tar(tar_pure, pin=lg, require_receipt=True, check_sha256=True)
            self.assertTrue(r_pin.ok, r_pin.errors)
            self.assertFalse(r_pin.mathlib_required)
            self.assertFalse(r_pin.has_mathlib_or_dep)

            r_rcpt = verify_pack_tar(tar_pure, require_receipt=True)
            self.assertTrue(r_rcpt.ok, r_rcpt.errors)
            self.assertFalse(r_rcpt.mathlib_required)

            r_bare = verify_pack_tar(tar_pure, require_receipt=False)
            self.assertTrue(r_bare.ok, r_bare.errors)
            self.assertFalse(r_bare.mathlib_required)

            tar_dep_ok = Path(tmp) / "cli-ok.tar"
            _make_fake_pack(
                tar_dep_ok,
                lg.pack,
                toolchain=lg.lean_toolchain,
                include_mathlib_dep=False,
                extra_package="Cli",
                include_pkg_git=True,
            )
            self.assertTrue(verify_pack_tar(tar_dep_ok, pin=lg, require_receipt=False).ok)

            tar_dep_bad = Path(tmp) / "cli-bad.tar"
            _make_fake_pack(
                tar_dep_bad,
                lg.pack,
                toolchain=lg.lean_toolchain,
                include_mathlib_dep=False,
                extra_package="Cli",
                include_pkg_git=False,
            )
            r_bad_git = verify_pack_tar(tar_dep_bad, pin=lg, require_receipt=False)
            self.assertFalse(r_bad_git.ok)
            self.assertTrue(any(".lake/packages/*/.git" in e for e in r_bad_git.errors))

    def test_legacy_receipt_roundtrips_with_extra_metadata(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ok_path = Path(tmp) / "mathlib4-348837d.tar.ok"
            legacy = {
                "pack": "mathlib4-348837d",
                "repo_id": "mathlib4",
                "commit": "348837d3aa976624060d7c35c183fff587c5a24a",
                "lean_toolchain": "leanprover/lean4:v4.37.0-rc1",
                "mathlib_rev": "348837d3aa976624060d7c35c183fff587c5a24a",
                "bytes": 7623997440,
                "built": "2026-12-06T01:38:39Z",
                "node": "n3502",
                "verified": True,
            }
            ok_path.write_text(json.dumps(legacy) + "\n", encoding="utf-8")
            parsed = read_pack_receipt(ok_path)
            self.assertEqual(parsed.metadata["mathlib_rev"], legacy["mathlib_rev"])
            self.assertEqual(parsed.to_dict()["mathlib_rev"], legacy["mathlib_rev"])
            minimal = RepoPin(
                id="my-lib",
                pack="my-lib-abc1234",
                url="https://example.org/my-lib",
                commit="abc1234",
                lean_toolchain="leanprover/lean4:v4.37.0-rc1",
            )
            self.assertEqual(minimal.metadata, {})

    def test_corrupt_tar_and_malformed_registry_return_clean_errors(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            corrupt = root / "broken-abc.tar"
            corrupt.write_bytes(b"not a valid tar archive at all")
            report = verify_pack_tar(corrupt, require_receipt=False)
            self.assertFalse(report.ok)
            self.assertTrue(any("failed to read tar archive" in e for e in report.errors))

            bad_repos = root / "repos.json"
            bad_repos.write_text('{"repos": [{"id": "missing_fields"}]}', encoding="utf-8")
            with self.assertRaises(ValidationError) as ctx:
                load_repo_pins(bad_repos)
            self.assertIn("missing required field", str(ctx.exception))

            dup_repos = root / "dup.json"
            dup_repos.write_text(
                '{"repos": ['
                '{"id":"a","pack":"a-1","url":"u","commit":"c","lean_toolchain":"v4.37.0-rc1"},'
                '{"id":"a","pack":"a-2","url":"u","commit":"c","lean_toolchain":"v4.37.0-rc1"}'
                ']}',
                encoding="utf-8",
            )
            with self.assertRaises(ValidationError) as ctx2:
                load_repo_pins(dup_repos)
            self.assertIn("duplicate repo id", str(ctx2.exception))

    def test_compose_layered_workspace_with_shared_packages_dir(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base = root / "base"
            (base / ".lake/packages/dep").mkdir(parents=True)
            (base / ".lake/build/lib/lean").mkdir(parents=True)
            (base / ".lake/config").mkdir(parents=True)
            (base / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (base / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}\n', encoding="utf-8")
            (base / ".lake/packages/dep/Dep.lean").write_text("def from_base := 1\n", encoding="utf-8")
            (base / ".lake/build/lib/lean/Base.olean").write_bytes(b"base-olean")
            (base / ".lake/config/conf.toml").write_text("k = 1\n", encoding="utf-8")

            shared = root / "shared-packages"
            (shared / "dep").mkdir(parents=True)
            shared_file = shared / "dep/Dep.lean"
            shared_file.write_text("def from_shared := 2\n", encoding="utf-8")
            shared_ino = shared_file.stat().st_ino

            proj = root / "proj"
            proj.mkdir()
            (proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (proj / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}\n', encoding="utf-8")
            (proj / "Main.lean").write_text("def main := 0\n", encoding="utf-8")

            ws = compose_layered_workspace(
                base,
                proj,
                root / "dst",
                private_lake=True,
                shared_packages_dir=shared,
            )
            self.assertTrue(ws.packages_dir.is_symlink())
            self.assertEqual(ws.packages_dir.resolve(), shared.resolve())
            self.assertEqual((ws.packages_dir / "dep/Dep.lean").stat().st_ino, shared_ino)
            self.assertTrue((ws.workspace / ".lake/build/lib/lean/Base.olean").is_file())
            self.assertTrue((ws.workspace / ".lake/config/conf.toml").is_file())
            self.assertEqual(len(ws.base_digest), 64)

            with self.assertRaises(ValidationError):
                compose_layered_workspace(
                    base,
                    proj,
                    root / "dst-bad",
                    shared_packages_dir=root / "does-not-exist",
                )

    def test_project_source_roots_and_lean_file_to_module_respects_srcdir(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            proj = Path(td)
            (proj / "lakefile.toml").write_text(
                'name = "demo"\nsrcDir = "lean"\n\n'
                '[[lean_lib]]\nname = "MainLib"\n\n'
                '[[lean_lib]]\nname = "Extra"\nsrcDir = "extra"\n',
                encoding="utf-8",
            )
            roots = [p.as_posix() for p in project_source_roots(proj)]
            self.assertEqual(roots, ["lean/extra", "lean", "."])
            self.assertEqual(lean_file_to_module(proj, "lean/extra/Foo/Bar.lean"), "Foo.Bar")
            self.assertEqual(lean_file_to_module(proj, "lean/Core/Init.lean"), "Core.Init")
            self.assertEqual(lean_file_to_module(proj, "TopLevel.lean"), "TopLevel")
            self.assertIsNone(lean_file_to_module(proj, "README.md"))


if __name__ == "__main__":
    unittest.main()
