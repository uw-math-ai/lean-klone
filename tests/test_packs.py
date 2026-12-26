"""Unit tests for immutable pack verification, registries, receipts, and workspace composition."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
import json
import os
import shutil
import tarfile
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

from lean_klone.cli import main as cli_main
from lean_klone.packs import (
    ArchiveReceipt,
    ArchiveVerificationReport,
    ArchiveVerifier,
    BaseLayerReceipt,
    BaseLayerVerifier,
    DirectSourceTree,
    NodeLocalTree,
    PackNormalizeResult,
    PackReceipt,
    PackagePin,
    RepoPackVerifier,
    RepoPin,
    SourceMirrorTree,
    TarLayerTree,
    compose_layered_workspace,
    find_non_relocatable_traces,
    lean_file_to_module,
    load_repo_pins,
    make_pack_receipt,
    normalize_pack_archive,
    normalize_pack_tree,
    project_source_roots,
    read_pack_receipt,
    verify_base_layer_tar,
    verify_pack_tar,
    write_receipt,
)
from lean_klone.scratch import replace_file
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

    def test_archive_verifier_hierarchy_and_non_relocatable_trace_detection(self) -> None:
        self.assertTrue(issubclass(PackReceipt, ArchiveReceipt))
        self.assertTrue(issubclass(BaseLayerReceipt, ArchiveReceipt))
        self.assertTrue(issubclass(RepoPackVerifier, ArchiveVerifier))
        self.assertTrue(issubclass(BaseLayerVerifier, ArchiveVerifier))

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # 1. Pack with embedded /scr/... in root .lake/lakefile.olean.trace & package .trace (physlib scenario).
            stage = root / "physlib-abc"
            (stage / ".lake/build/lib/lean/PhysLib").mkdir(parents=True)
            (stage / ".lake/packages/dep/.lake/build/lib/lean").mkdir(parents=True)
            (stage / ".lake/packages/dep/.git").mkdir(parents=True)
            (stage / ".lake/packages/dep/.git/HEAD").write_text("ref: refs/heads/main\n", encoding="utf-8")
            (stage / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (stage / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}\n', encoding="utf-8")
            (stage / ".lake/lakefile.olean.trace").write_text(
                '{"inputs": ["/scr/user/tmp/pack-repo.xyz/physlib-abc/lakefile.lean"]}\n',
                encoding="utf-8",
            )
            (stage / ".lake/build/lib/lean/PhysLib/Basic.trace").write_text(
                '{"url": "https://example.org/tmp/ok", "depHash": 1}\n',
                encoding="utf-8",
            )
            (stage / ".lake/build/lib/lean/PhysLib/Basic.olean").write_bytes(b"olean")
            (stage / ".lake/packages/dep/.lake/build/lib/lean/Dep.trace").write_text(
                '{"buildDir": "/gscratch/amath/tmp/build"}\n',
                encoding="utf-8",
            )
            (stage / ".lake/packages/dep/.lake/build/lib/lean/Dep.olean").write_bytes(b"olean")

            # Unpacked scanner catches both embedded absolute paths, ignores URL /tmp/.
            unpacked_bad = find_non_relocatable_traces(stage)
            self.assertEqual(len(unpacked_bad), 2)
            self.assertTrue(any("lakefile.olean.trace (/scr/)" in x for x in unpacked_bad))
            self.assertTrue(any("Dep.trace (/gscratch/)" in x for x in unpacked_bad))

            tar_bad = root / "physlib-abc.tar"
            with tarfile.open(tar_bad, "w") as tf:
                tf.add(stage, arcname="physlib-abc")

            pack_rep = verify_pack_tar(tar_bad, require_receipt=False)
            self.assertIsInstance(pack_rep, ArchiveVerificationReport)
            self.assertFalse(pack_rep.ok)
            self.assertEqual(len(pack_rep.non_relocatable_traces), 2)
            self.assertTrue(any("non-relocatable Lake trace" in e for e in pack_rep.errors))

            # BaseLayerVerifier inherits the exact same relocatability check automatically.
            layer_rep = verify_base_layer_tar(tar_bad, require_receipt=False)
            self.assertIsInstance(layer_rep, ArchiveVerificationReport)
            self.assertFalse(layer_rep.ok)
            self.assertEqual(len(layer_rep.non_relocatable_traces), 2)
            self.assertTrue(any("non-relocatable Lake trace" in e for e in layer_rep.errors))

            # Explicit downgrade flag turns errors into warnings.
            warn_rep = verify_pack_tar(tar_bad, require_receipt=False, allow_non_relocatable_traces=True)
            self.assertTrue(warn_rep.ok, warn_rep.errors)
            self.assertTrue(any("non-relocatable Lake trace" in w for w in warn_rep.warnings))

            # CLI --allow-non-relocatable-traces works cleanly.
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc_fail = cli_main(["pack", "verify", str(tar_bad), "--no-receipt"])
            self.assertEqual(rc_fail, 1)
            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                rc_ok = cli_main(["pack", "verify", str(tar_bad), "--no-receipt", "--allow-non-relocatable-traces"])
            self.assertEqual(rc_ok, 0)

    def test_node_local_source_mirror_stages_once_under_concurrency_and_isolates_writes(self) -> None:
        self.assertTrue(issubclass(DirectSourceTree, NodeLocalTree))
        self.assertTrue(issubclass(SourceMirrorTree, NodeLocalTree))
        self.assertTrue(issubclass(TarLayerTree, NodeLocalTree))

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # Build a base layer tar and stage it via TarLayerTree.
            base_src = root / "base-stage" / "ml-layer"
            (base_src / ".lake/packages/dep/.lake/build/lib/lean").mkdir(parents=True)
            (base_src / ".lake/build/lib/lean").mkdir(parents=True)
            (base_src / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n", encoding="utf-8")
            (base_src / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}\n', encoding="utf-8")
            (base_src / ".lake/packages/dep/.lake/build/lib/lean/Dep.olean").write_bytes(b"dep")
            base_tar = root / "ml-layer.tar"
            with tarfile.open(base_tar, "w") as tf:
                tf.add(base_src, arcname="ml-layer")

            # Shared-FS source checkout (e.g. mathlib4 on Lustre).
            proj = root / "lustre-mathlib4"
            (proj / "Mathlib/Algebra").mkdir(parents=True)
            (proj / ".git").mkdir()
            (proj / ".git/HEAD").write_text("0123456789abcdef0123456789abcdef01234567\n", encoding="utf-8")
            (proj / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n", encoding="utf-8")
            (proj / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}\n', encoding="utf-8")
            (proj / "Mathlib/Algebra/Basic.lean").write_text("def orig := 1\n", encoding="utf-8")
            (proj / "logs").mkdir()
            (proj / "logs/ignore.txt").write_text("skip\n", encoding="utf-8")

            layers_root = root / "scr-layers"
            mirror_root = root / "scr-mirrors"
            base_tree = TarLayerTree(base_tar, layers_root)

            # 8 concurrent workers compose from the shared checkout -> mirror staged ONCE.
            import lean_klone.packs as packs_mod

            orig_copy = packs_mod._copy_thin_project
            call_count = 0

            def counting_copy(*args, **kwargs):
                nonlocal call_count
                call_count += 1
                return orig_copy(*args, **kwargs)

            with mock.patch.object(packs_mod, "_copy_thin_project", side_effect=counting_copy):
                def _worker(i: int):
                    return compose_layered_workspace(
                        base_tree,
                        proj,
                        root / f"ws-{i}",
                        exclude=("logs",),
                        source_mirror_root=mirror_root,
                    )

                with ThreadPoolExecutor(max_workers=8) as pool:
                    workspaces = list(pool.map(_worker, range(8)))

            self.assertEqual(call_count, 1)
            self.assertEqual(len(workspaces), 8)
            for ws in workspaces:
                self.assertTrue((ws.workspace / "Mathlib/Algebra/Basic.lean").is_file())
                self.assertFalse((ws.workspace / "logs").exists())
                self.assertFalse((ws.workspace / ".git").exists())
                self.assertFalse((ws.workspace / ".lk-tree.ok").exists())

            # Default source_mode="reflink" isolates in-place writes from the mirror and sibling workers.
            w0_file = workspaces[0].workspace / "Mathlib/Algebra/Basic.lean"
            w1_file = workspaces[1].workspace / "Mathlib/Algebra/Basic.lean"
            w0_file.write_text("def mutated_in_place := 999\n", encoding="utf-8")
            self.assertEqual(w1_file.read_text(encoding="utf-8"), "def orig := 1\n")

            # Explicit source_mode="hardlink" shares inodes with the mirror; replace_file breaks safely.
            mirror_tree = SourceMirrorTree(proj, mirror_root, exclude=("logs",))
            ws_hl = compose_layered_workspace(
                base_tree,
                mirror_tree,
                root / "ws-hl",
                source_mode="hardlink",
            )
            hl_file = ws_hl.workspace / "Mathlib/Algebra/Basic.lean"
            mirror_file = mirror_tree.stage() / "Mathlib/Algebra/Basic.lean"
            self.assertEqual(hl_file.stat().st_ino, mirror_file.stat().st_ino)

            patch_src = root / "patch.lean"
            patch_src.write_text("def patched := 2\n", encoding="utf-8")
            replace_file(patch_src, hl_file)
            self.assertNotEqual(hl_file.stat().st_ino, mirror_file.stat().st_ino)
            self.assertEqual(mirror_file.read_text(encoding="utf-8"), "def orig := 1\n")

            # Updating .git/HEAD produces a distinct mirror directory automatically.
            (proj / ".git/HEAD").write_text("fedcba9876543210fedcba9876543210fedcba98\n", encoding="utf-8")
            mirror_tree2 = SourceMirrorTree(proj, mirror_root, exclude=("logs",))
            self.assertNotEqual(mirror_tree2.stage_dir, mirror_tree.stage_dir)

            # Non-git directory edits invalidate the mirror key (no stale sources!).
            nongit = root / "nongit-proj"
            nongit.mkdir()
            (nongit / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n", encoding="utf-8")
            (nongit / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}\n', encoding="utf-8")
            (nongit / "A.lean").write_text("def v := 1\n", encoding="utf-8")
            (nongit / "scratch.txt").write_text("tmp\n", encoding="utf-8")
            m_ng1 = SourceMirrorTree(nongit, mirror_root)
            (nongit / "A.lean").write_text("def v := 2 -- edited\n", encoding="utf-8")
            m_ng2 = SourceMirrorTree(nongit, mirror_root)
            self.assertNotEqual(m_ng1.stage_dir, m_ng2.stage_dir)

            # Passing a pre-built SourceMirrorTree still honors caller-supplied extra `exclude`.
            ws_ex = compose_layered_workspace(base_tree, m_ng2, root / "ws-ex", exclude=("scratch.txt",))
            self.assertFalse((ws_ex.workspace / "scratch.txt").exists())
            self.assertTrue((ws_ex.workspace / "A.lean").is_file())

            # `.setup.json` with `/home/...` is also caught by relocatability scan.
            setup_dir = root / "setup-check"
            (setup_dir / ".lake/build/ir").mkdir(parents=True)
            (setup_dir / ".lake/build/ir/Foo.setup.json").write_text(
                '{"pluginPaths": ["/home/alice/build/Foo.so"]}\n',
                encoding="utf-8",
            )
            bad_setup = find_non_relocatable_traces(setup_dir)
            self.assertEqual(len(bad_setup), 1)
            self.assertIn("Foo.setup.json (/home/)", bad_setup[0])

    def test_normalize_pack_tree_strips_setup_json_and_respects_dry_run(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pack = Path(tmp) / "demo-pack"
            (pack / ".lake/build/ir").mkdir(parents=True)
            (pack / ".lake/packages/dep/.lake/build/ir").mkdir(parents=True)
            (pack / ".lake/build/lib/lean/Demo").mkdir(parents=True)
            setup1 = pack / ".lake/build/ir/Main.setup.json"
            setup2 = pack / ".lake/packages/dep/.lake/build/ir/Dep.setup.json"
            clean_trace = pack / ".lake/build/lib/lean/Demo/Basic.trace"
            setup1.write_text('{"pluginPaths": ["/home/alice/build/Main.so"]}\n', encoding="utf-8")
            setup2.write_text('{"dynlibs": ["/scr/u/build/libdep.so"]}\n', encoding="utf-8")
            clean_trace.write_text('{"depHash": "1234", "url": "https://example.org/tmp/ok"}\n', encoding="utf-8")
            orig_bytes = clean_trace.read_bytes()

            dry = normalize_pack_tree(pack, dry_run=True)
            self.assertIsInstance(dry, PackNormalizeResult)
            self.assertTrue(dry.ok)
            self.assertTrue(dry.dry_run)
            self.assertEqual(
                dry.removed_setup_json,
                (".lake/build/ir/Main.setup.json", ".lake/packages/dep/.lake/build/ir/Dep.setup.json"),
            )
            self.assertEqual(dry.rewritten_traces, ())
            self.assertEqual(dry.removed_traces, ())
            self.assertEqual(dry.remaining_violations, ())
            self.assertTrue(setup1.exists())
            self.assertTrue(setup2.exists())

            kept = normalize_pack_tree(pack, strip_setup_json=False)
            self.assertFalse(kept.ok)
            self.assertEqual(kept.removed_setup_json, ())
            self.assertEqual(len(kept.remaining_violations), 2)

            res = normalize_pack_tree(pack)
            self.assertTrue(res.ok)
            self.assertFalse(setup1.exists())
            self.assertFalse(setup2.exists())
            self.assertEqual(clean_trace.read_bytes(), orig_bytes)
            self.assertEqual(res.remaining_violations, ())

    def test_normalize_pack_tree_relativizes_source_root_and_log_entries(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pack = root / "phys-pack"
            (pack / ".lake/build/lib/lean/Phys").mkdir(parents=True)
            (pack / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            lakefile_trace = pack / ".lake/lakefile.olean.trace"
            mod_trace = pack / ".lake/build/lib/lean/Phys/Basic.trace"
            log_only_trace = pack / ".lake/build/lib/lean/Phys/Warn.trace"
            (pack / ".lake/build/lib/lean/Phys/Basic.olean").write_bytes(b"olean")
            (pack / ".lake/build/lib/lean/Phys/Warn.olean").write_bytes(b"olean")

            lakefile_trace.write_text(
                json.dumps(
                    {
                        "root": "/scr/u/build/phys-pack",
                        "inputs": {
                            "/scr/u/build/phys-pack/lakefile.lean": "abc",
                        },
                    }
                )
                + "\n",
                encoding="utf-8",
            )
            mod_trace.write_text(
                json.dumps(
                    {
                        "depHash": "999",
                        "inputs": ["/scr/u/build/phys-pack/Phys/Basic.lean"],
                        "log": [{"level": "warning", "message": "/scr/u/build/phys-pack/Phys/Basic.lean:4:0: sorry"}],
                    }
                )
                + "\n",
                encoding="utf-8",
            )
            log_only_trace.write_text(
                json.dumps(
                    {
                        "depHash": "888",
                        "log": [{"level": "warning", "message": "/scr/other-ci/work/Phys/Warn.lean:9:2: unused"}],
                    }
                )
                + "\n",
                encoding="utf-8",
            )

            res = normalize_pack_tree(pack, rewrite_roots=("/scr/u/build/phys-pack",))
            self.assertTrue(res.ok, res.remaining_violations)
            self.assertEqual(res.removed_traces, ())
            self.assertEqual(len(res.rewritten_traces), 3)

            lf_obj = json.loads(lakefile_trace.read_text(encoding="utf-8"))
            self.assertEqual(lf_obj["root"], ".")
            self.assertEqual(lf_obj["inputs"], {"lakefile.lean": "abc"})

            mod_obj = json.loads(mod_trace.read_text(encoding="utf-8"))
            self.assertEqual(mod_obj["inputs"], ["Phys/Basic.lean"])
            self.assertEqual(mod_obj["log"][0]["message"], "Phys/Basic.lean:4:0: sorry")

            warn_obj = json.loads(log_only_trace.read_text(encoding="utf-8"))
            self.assertEqual(warn_obj["log"][0]["message"], "<host>/Warn.lean:9:2: unused")

            tar_path = root / "phys-pack.tar"
            with tarfile.open(tar_path, "w") as tf:
                tf.add(pack, arcname="phys-pack")
            rep = verify_pack_tar(tar_path, require_receipt=False)
            self.assertTrue(rep.ok, rep.errors)
            self.assertEqual(rep.trace_count, 2)
            self.assertEqual(rep.non_relocatable_traces, ())

    def test_normalize_pack_tree_strips_unmapped_traces_while_keeping_clean_traces_untouched(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pack = Path(tmp) / "mixed-pack"
            (pack / ".lake/build/lib/lean/Foo").mkdir(parents=True)
            (pack / ".lake/packages/dep/.lake/build/lib/lean").mkdir(parents=True)

            clean = pack / ".lake/build/lib/lean/Foo/Clean.trace"
            clean.write_text('{"depHash": "ok", "url": "https://example.org/tmp/ok"}\n', encoding="utf-8")
            os.utime(clean, (1700000000, 1700000000))
            orig_stat = clean.stat()

            poisoned_json = pack / ".lake/lakefile.olean.trace"
            poisoned_json.write_text('{"inputs": ["/scr/other/host/lakefile.lean"]}\n', encoding="utf-8")

            poisoned_pkg = pack / ".lake/packages/dep/.lake/build/lib/lean/Dep.trace"
            poisoned_pkg.write_bytes(b"\x80\x81opaque-trace:/gscratch/amath/tmp/build/Dep.lean\n")

            res = normalize_pack_tree(pack, trace_policy="relativize-or-strip")
            self.assertTrue(res.ok, res.remaining_violations)
            self.assertEqual(res.rewritten_traces, ())
            self.assertEqual(
                res.removed_traces,
                (".lake/lakefile.olean.trace", ".lake/packages/dep/.lake/build/lib/lean/Dep.trace"),
            )
            self.assertFalse(poisoned_json.exists())
            self.assertFalse(poisoned_pkg.exists())
            self.assertTrue(clean.exists())
            self.assertEqual(clean.stat().st_mtime_ns, orig_stat.st_mtime_ns)

            # Explicit strip policy removes even relativizable traces while keeping clean traces.
            rel_trace = pack / ".lake/build/lib/lean/Foo/Rel.trace"
            rel_trace.write_text('{"inputs": ["/scr/u/build/mixed-pack/Foo/Rel.lean"]}\n', encoding="utf-8")
            res_strip = normalize_pack_tree(
                pack,
                rewrite_roots=("/scr/u/build/mixed-pack",),
                trace_policy="strip",
            )
            self.assertTrue(res_strip.ok)
            self.assertEqual(res_strip.removed_traces, (".lake/build/lib/lean/Foo/Rel.trace",))
            self.assertTrue(clean.exists())

    def test_normalize_pack_archive_relativize_only_fails_without_overwriting_source(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            stage = root / "stage" / "broken-pack"
            (stage / ".lake/build/lib/lean/Foo").mkdir(parents=True)
            (stage / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (stage / ".lake/build/lib/lean/Foo/Basic.trace").write_text('{"depHash": "1"}\n', encoding="utf-8")
            (stage / ".lake/build/lib/lean/Foo/Basic.olean").write_bytes(b"olean")
            (stage / ".lake/lakefile.olean.trace").write_text(
                '{"inputs": ["/scr/unknown-machine/build/lakefile.lean"]}\n',
                encoding="utf-8",
            )

            src_tar = root / "broken-pack.tar"
            with tarfile.open(src_tar, "w") as tf:
                tf.add(stage, arcname="broken-pack")
            orig_bytes = src_tar.read_bytes()
            dst_tar = root / "out-pack.tar"

            res_inplace = normalize_pack_archive(src_tar, trace_policy="relativize-only")
            self.assertFalse(res_inplace.ok)
            self.assertIsNone(res_inplace.output)
            self.assertEqual(res_inplace.removed_traces, ())
            self.assertEqual(res_inplace.remaining_violations, (".lake/lakefile.olean.trace (/scr/)",))
            self.assertEqual(src_tar.read_bytes(), orig_bytes)

            res_out = normalize_pack_archive(src_tar, dst_tar, trace_policy="relativize-only")
            self.assertFalse(res_out.ok)
            self.assertFalse(dst_tar.exists())
            self.assertEqual(src_tar.read_bytes(), orig_bytes)

            # If stripping removes all module traces so RepoPackVerifier fails, src_tar is still untouched.
            all_bad_stage = root / "stage2" / "all-bad"
            (all_bad_stage / ".lake/build/lib/lean/Foo").mkdir(parents=True)
            (all_bad_stage / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (all_bad_stage / ".lake/build/lib/lean/Foo/Only.trace").write_text(
                '{"inputs": ["/scr/unknown/Only.lean"]}\n',
                encoding="utf-8",
            )
            (all_bad_stage / ".lake/build/lib/lean/Foo/Only.olean").write_bytes(b"olean")
            all_bad_tar = root / "all-bad.tar"
            with tarfile.open(all_bad_tar, "w") as tf:
                tf.add(all_bad_stage, arcname="all-bad")
            orig_all_bad = all_bad_tar.read_bytes()

            res_verify_fail = normalize_pack_archive(all_bad_tar, trace_policy="relativize-or-strip")
            self.assertFalse(res_verify_fail.ok)
            self.assertIsNone(res_verify_fail.output)
            self.assertTrue(any("*.trace" in e for e in res_verify_fail.verification_errors))
            self.assertEqual(all_bad_tar.read_bytes(), orig_all_bad)

    def test_normalize_pack_archive_end_to_end_receipt_refresh_and_cli(self) -> None:
        pins = load_repo_pins(REPO_ROOT / "examples/repos.json")
        lg = pins["lean-graph"]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            stage = root / "stage" / lg.pack
            (stage / ".lake/build/lib/lean/Graph").mkdir(parents=True)
            (stage / ".lake/build/ir").mkdir(parents=True)
            (stage / "lean-toolchain").write_text(lg.lean_toolchain + "\n", encoding="utf-8")
            (stage / ".lake/build/ir/Graph.setup.json").write_text(
                '{"pluginPaths": ["/home/builder/Graph.so"]}\n',
                encoding="utf-8",
            )
            (stage / ".lake/build/lib/lean/Graph/Clean.trace").write_text('{"depHash": "clean"}\n', encoding="utf-8")
            (stage / ".lake/build/lib/lean/Graph/Clean.olean").write_bytes(b"olean")
            (stage / ".lake/build/lib/lean/Graph/Rel.trace").write_text(
                f'{{"inputs": ["/scr/build/{lg.pack}/Graph/Rel.lean"]}}\n',
                encoding="utf-8",
            )
            (stage / ".lake/build/lib/lean/Graph/Rel.olean").write_bytes(b"olean")
            (stage / ".lake/lakefile.olean.trace").write_text(
                '{"inputs": ["/scr/unmapped-host/lakefile.lean"]}\n',
                encoding="utf-8",
            )

            tar_path = root / f"{lg.pack}.tar"
            with tarfile.open(tar_path, "w") as tf:
                tf.add(stage, arcname=lg.pack)
            with tarfile.open(tar_path, "r") as tf:
                orig_entries = len(tf.getmembers())
            orig_receipt = make_pack_receipt(tar_path, lg, entry_count=orig_entries, compute_sha256=True)
            write_receipt(str(tar_path) + ".ok", orig_receipt)

            # Before normalization, RepoPackVerifier rejects the archive.
            self.assertFalse(verify_pack_tar(tar_path, pin=lg, require_receipt=True, check_sha256=True).ok)

            # CLI --output + --update-receipt + --json writes normalized archive and refreshed receipt.
            out_gz = root / f"{lg.pack}.tar.gz"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli_main(
                    [
                        "pack",
                        "normalize",
                        str(tar_path),
                        "--output",
                        str(out_gz),
                        "--source-root",
                        f"/scr/build/{lg.pack}",
                        "--update-receipt",
                        "--json",
                    ]
                )
            self.assertEqual(rc, 0, buf.getvalue())
            payload = json.loads(buf.getvalue())
            self.assertTrue(payload["ok"])
            self.assertTrue(payload["receipt_updated"])
            self.assertEqual(payload["removed_setup_json"], [".lake/build/ir/Graph.setup.json"])
            self.assertEqual(payload["rewritten_traces"], [".lake/build/lib/lean/Graph/Rel.trace"])
            self.assertEqual(payload["removed_traces"], [".lake/lakefile.olean.trace"])
            self.assertEqual(payload["remaining_violations"], [])

            rep_gz = verify_pack_tar(out_gz, pin=lg, require_receipt=True, check_sha256=True)
            self.assertTrue(rep_gz.ok, rep_gz.errors)
            new_receipt = read_pack_receipt(out_gz)
            self.assertNotEqual(new_receipt.sha256, orig_receipt.sha256)
            self.assertEqual(new_receipt.bytes, out_gz.stat().st_size)
            self.assertEqual(new_receipt.entry_count, rep_gz.entry_count)

            # In-place CLI normalization refreshes sibling .tar.ok automatically.
            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                rc2 = cli_main(
                    [
                        "pack",
                        "normalize",
                        str(tar_path),
                        "--source-root",
                        f"/scr/build/{lg.pack}",
                        "--json",
                    ]
                )
            self.assertEqual(rc2, 0, buf2.getvalue())
            payload2 = json.loads(buf2.getvalue())
            self.assertTrue(payload2["ok"])
            self.assertTrue(payload2["receipt_updated"])
            rep_inplace = verify_pack_tar(tar_path, pin=lg, require_receipt=True, check_sha256=True)
            self.assertTrue(rep_inplace.ok, rep_inplace.errors)

            # BaseLayer archive + BaseLayerReceipt refresh also passes BaseLayerVerifier.
            layer_stage = root / "layer-stage" / "base-v436"
            (layer_stage / ".lake/packages/dep/.lake/build/lib/lean").mkdir(parents=True)
            (layer_stage / ".lake/packages/dep/.git").mkdir(parents=True)
            (layer_stage / ".lake/packages/dep/.git/HEAD").write_text("ref: refs/heads/main\n", encoding="utf-8")
            (layer_stage / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            manifest_bytes = b'{"version": "1.1.0", "packages": [{"name": "dep", "rev": "abc123"}]}\n'
            (layer_stage / "lake-manifest.json").write_bytes(manifest_bytes)
            (layer_stage / ".lake/packages/dep/.lake/build/lib/lean/Dep.trace").write_text(
                '{"inputs": ["/scr/build/base-v436/Dep.lean"]}\n',
                encoding="utf-8",
            )
            (layer_stage / ".lake/packages/dep/.lake/build/lib/lean/Dep.olean").write_bytes(b"olean")

            layer_tar = root / "base-v436.tar"
            with tarfile.open(layer_tar, "w") as tf:
                tf.add(layer_stage, arcname="base-v436")
            with tarfile.open(layer_tar, "r") as tf:
                layer_entries = len(tf.getmembers())
            layer_rcpt = BaseLayerReceipt(
                layer="base-v436",
                lean_toolchain="leanprover/lean4:v4.36.0",
                manifest_sha256=hashlib.sha256(manifest_bytes).hexdigest(),
                packages=(PackagePin(name="dep", rev="abc123"),),
                bytes=layer_tar.stat().st_size,
                built="2026-12-25T00:00:00Z",
                node="n01",
                verified=True,
                sha256="0" * 64,
                entry_count=layer_entries,
            )
            write_receipt(str(layer_tar) + ".ok", layer_rcpt)

            layer_res = normalize_pack_archive(layer_tar, rewrite_roots=("/scr/build/base-v436",))
            self.assertTrue(layer_res.ok, layer_res.verification_errors)
            self.assertTrue(layer_res.receipt_updated)
            layer_rep = verify_base_layer_tar(layer_tar, require_receipt=True, check_sha256=True)
            self.assertTrue(layer_rep.ok, layer_rep.errors)

            # Unpacked directory CLI normalization works cleanly too.
            buf_dir = io.StringIO()
            with redirect_stdout(buf_dir):
                rc_dir = cli_main(
                    [
                        "pack",
                        "normalize",
                        str(stage),
                        "--source-root",
                        f"/scr/build/{lg.pack}",
                        "--json",
                    ]
                )
            self.assertEqual(rc_dir, 0, buf_dir.getvalue())
            dir_payload = json.loads(buf_dir.getvalue())
            self.assertTrue(dir_payload["ok"])
            self.assertEqual(dir_payload["remaining_violations"], [])

            # If zstd is on PATH, verify .tar.zst normalization and verification end-to-end.
            if shutil.which("zstd") is not None:
                zst_out = root / f"{lg.pack}.tar.zst"
                zst_res = normalize_pack_archive(tar_path, zst_out, update_receipt=True)
                self.assertTrue(zst_res.ok, zst_res.verification_errors)
                self.assertTrue(zst_res.receipt_updated)
                rep_zst = verify_pack_tar(zst_out, pin=lg, require_receipt=True, check_sha256=True)
                self.assertTrue(rep_zst.ok, rep_zst.errors)

    def test_promoted_layer_export_helpers_and_discovery(self) -> None:
        from lean_klone import (
            PromotedLayerExportReceipt,
            PromotedLayerReceipt,
            copy_tree_skipping_symlinks,
            discover_exported_promoted_layers,
            export_promoted_layer_archive,
            read_promoted_layer_receipt,
            scan_promoted_layer_exports,
        )

        self.assertIs(PromotedLayerExportReceipt, PromotedLayerReceipt)
        self.assertIs(discover_exported_promoted_layers, scan_promoted_layer_exports)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            # 1. copy_tree_skipping_symlinks skips symlinks while copying clean files and dirs.
            src = root / "src"
            (src / "sub").mkdir(parents=True)
            (src / "sub" / "keep.txt").write_text("ok\n", encoding="utf-8")
            secret = root / "secret.txt"
            secret.write_text("nope\n", encoding="utf-8")
            os.symlink(secret, src / "sub" / "bad-link")

            dst = root / "dst"
            skipped = copy_tree_skipping_symlinks(src, dst, rel_prefix="tree")
            self.assertEqual(skipped, ("tree/sub/bad-link",))
            self.assertEqual((dst / "sub" / "keep.txt").read_text(encoding="utf-8"), "ok\n")
            self.assertFalse((dst / "sub" / "bad-link").exists())
            self.assertFalse((dst / "sub" / "bad-link").is_symlink())

            # Clean directory (no symlinks) uses fast path and returns empty tuple.
            clean_dst = root / "clean-dst"
            self.assertEqual(copy_tree_skipping_symlinks(dst, clean_dst), ())
            self.assertEqual((clean_dst / "sub" / "keep.txt").read_text(encoding="utf-8"), "ok\n")

            # 2. Export a promoted layer directory and verify receipt reading + discovery filters.
            layer_dir = root / "promoted-src"
            (layer_dir / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
            (layer_dir / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (layer_dir / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}\n', encoding="utf-8")
            (layer_dir / ".lake" / "build" / "lib" / "lean" / "Foo.olean").write_bytes(b"OLEAN")
            os.symlink(root, layer_dir / ".lake" / "packages")

            export_dir = root / "exports"
            res = export_promoted_layer_archive(
                layer_dir,
                layer_name="warm-alpha",
                toolchain="v4.36.0",
                export_dir=export_dir,
                parent_layer=("v4.36.0", "base-v436"),
                packages={"dep": "abc1234"},
                artifact_mode="full",
                source_workspace="ws-alpha",
            )
            self.assertTrue(res["ok"])
            tar_path = Path(res["archive_path"])
            rcpt = read_promoted_layer_receipt(tar_path)
            self.assertEqual(rcpt.name, "warm-alpha")
            self.assertEqual(rcpt.toolchain, "v4.36.0")
            self.assertEqual(rcpt.parent_layer, ("v4.36.0", "base-v436"))
            self.assertEqual(rcpt.packages, {"dep": "abc1234"})
            self.assertEqual(rcpt.artifact_mode, "full")
            self.assertEqual(rcpt.source_workspace, "ws-alpha")

            # Plant invalid/unverified/size-mismatched receipts; discovery must ignore them.
            (export_dir / "bad-json.tar.ok").write_text("{not-json", encoding="utf-8")
            (export_dir / "other-kind.tar.ok").write_text('{"kind": "base-layer"}\n', encoding="utf-8")
            unverified = dict(rcpt.to_dict(), name="unverified-layer", verified=False)
            (export_dir / "unverified-layer--v4_36_0.tar").write_bytes(b"x" * rcpt.bytes)
            (export_dir / "unverified-layer--v4_36_0.tar.ok").write_text(json.dumps(unverified), encoding="utf-8")
            mismatch = dict(rcpt.to_dict(), name="size-mismatch", bytes=rcpt.bytes + 10)
            (export_dir / "size-mismatch--v4_36_0.tar").write_bytes(b"short")
            (export_dir / "size-mismatch--v4_36_0.tar.ok").write_text(json.dumps(mismatch), encoding="utf-8")

            discovered = discover_exported_promoted_layers(export_dir)
            self.assertEqual(len(discovered), 1)
            self.assertEqual(discovered[0][0], tar_path)
            self.assertEqual(discovered[0][1].name, "warm-alpha")


if __name__ == "__main__":
    unittest.main()
