"""Unit tests for cross-host deterministic content hashing."""

from __future__ import annotations

import os
import tempfile
import unittest
from pathlib import Path

from lean_klone.hashing import content_sha, layered_content_sha


class HashingTests(unittest.TestCase):
    def test_deterministic_and_ignores_mtime_and_excludes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "tool"
            (root / "Carve").mkdir(parents=True)
            (root / ".lake/build").mkdir(parents=True)
            (root / "Carve/Plan.lean").write_text("def x := 1\n", encoding="utf-8")
            (root / ".lake/build/ignored.olean").write_bytes(b"transient")

            h1 = content_sha(root)
            self.assertEqual(len(h1), 12)

            # Mutating excluded .lake and file mtime must NOT change the hash.
            (root / ".lake/build/ignored.olean").write_bytes(b"different-bytes")
            os.utime(root / "Carve/Plan.lean", (1_700_000_000, 1_700_000_000))
            self.assertEqual(content_sha(root), h1)

            # Mutating tracked source MUST change the hash.
            (root / "Carve/Plan.lean").write_text("def x := 2\n", encoding="utf-8")
            self.assertNotEqual(content_sha(root), h1)

    def test_layered_hash_isolates_per_toolchain_changes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "carve"
            (root / "Carve").mkdir(parents=True)
            (root / "toolchains/v4.35.0").mkdir(parents=True)
            (root / "toolchains/v4.37.0-rc1").mkdir(parents=True)
            (root / "Carve/Core.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
            (root / "toolchains/v4.35.0/lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
            (root / "toolchains/v4.37.0-rc1/lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n", encoding="utf-8")

            def hash_for(ver: str) -> str:
                return layered_content_sha(
                    [
                        ("shared", root, (".lake", "toolchains")),
                        (f"tc-{ver}", root / "toolchains" / ver, (".lake",)),
                    ]
                )

            h35_a = hash_for("v4.35.0")
            h37_a = hash_for("v4.37.0-rc1")
            self.assertNotEqual(h35_a, h37_a)

            # Changing v4.35.0's manifest must not invalidate v4.37.0-rc1's hash!
            (root / "toolchains/v4.35.0/lakefile.toml").write_text('name = "carve"\n', encoding="utf-8")
            self.assertNotEqual(hash_for("v4.35.0"), h35_a)
            self.assertEqual(hash_for("v4.37.0-rc1"), h37_a)

    def test_symlinks_and_exec_bit_are_hashed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "src"
            root.mkdir()
            script = root / "run.sh"
            script.write_text("#!/bin/sh\necho hi\n", encoding="utf-8")
            script.chmod(0o644)
            (root / "link").symlink_to("run.sh")
            h1 = content_sha(root)

            script.chmod(0o755)
            h2 = content_sha(root)
            self.assertNotEqual(h1, h2)

            (root / "link").unlink()
            (root / "link").symlink_to("other.sh")
            self.assertNotEqual(content_sha(root), h2)


if __name__ == "__main__":
    unittest.main()
