"""Unit tests for core scratch primitives: hardlink/reflink copy, replace_file, and atomic_publish_file."""

from __future__ import annotations

import errno
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from lean_klone.scratch import (
    _hardlink_copy,
    _reflink_copy,
    atomic_publish_file,
    replace_file,
)


class ScratchTests(unittest.TestCase):
    def test_hardlink_copy_and_replace_file_isolates_baseline(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            src = tmp_path / "src"
            src.mkdir()
            orig = src / "Basic.lean"
            orig.write_text("theorem t : True := trivial\n", encoding="utf-8")

            dst = tmp_path / "dst"
            _hardlink_copy(src, dst)
            self.assertEqual(orig.stat().st_ino, (dst / "Basic.lean").stat().st_ino)

            edited = tmp_path / "edited.lean"
            edited.write_text("theorem t : True := sorry\n", encoding="utf-8")
            replace_file(edited, dst / "Basic.lean")
            self.assertIn("trivial", orig.read_text(encoding="utf-8"))
            self.assertIn("sorry", (dst / "Basic.lean").read_text(encoding="utf-8"))

    def test_reflink_copy_and_atomic_publish_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            src_dir = tmp_path / "build"
            src_dir.mkdir()
            (src_dir / "A.olean").write_bytes(b"olean-data")
            dst_dir = tmp_path / "build-copy"
            _reflink_copy(src_dir, dst_dir)
            self.assertEqual((dst_dir / "A.olean").read_bytes(), b"olean-data")

            src_f = tmp_path / "src.txt"
            src_f.write_text("hello\n", encoding="utf-8")
            dst_f = tmp_path / "out/sub/dst.txt"
            atomic_publish_file(src_f, dst_f)
            self.assertEqual(dst_f.read_text(encoding="utf-8"), "hello\n")

    def test_hardlink_copy_exdev_fallback_and_enospc_error(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            src = tmp_path / "src"
            src.mkdir()
            (src / "a.txt").write_text("hello", encoding="utf-8")

            dst_exdev = tmp_path / "dst_exdev"
            def _fake_exdev(cmd, **kw):
                return subprocess.CompletedProcess(cmd, 1, b"", b"cp: cannot create link: Invalid cross-device link")

            with mock.patch("lean_klone.scratch.subprocess.run", side_effect=_fake_exdev):
                _hardlink_copy(src, dst_exdev)
            self.assertEqual((dst_exdev / "a.txt").read_text(encoding="utf-8"), "hello")

            dst_enospc = tmp_path / "dst_enospc"
            def _fake_enospc(cmd, **kw):
                return subprocess.CompletedProcess(cmd, 1, b"", b"cp: error writing: No space left on device")

            with mock.patch("lean_klone.scratch.subprocess.run", side_effect=_fake_enospc):
                with self.assertRaises(OSError) as ctx:
                    _hardlink_copy(src, dst_enospc)
                self.assertEqual(ctx.exception.errno, errno.ENOSPC)


if __name__ == "__main__":
    unittest.main()
