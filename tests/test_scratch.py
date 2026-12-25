"""Unit tests for core scratch primitives: hardlink/reflink copy, replace_file, and atomic_publish_file."""

from __future__ import annotations

import errno
import os
import subprocess
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from lean_klone.scratch import (
    SERVER_LOCK_NAME,
    _hardlink_copy,
    _reflink_copy,
    acquire_server_dir_lock,
    atomic_publish_file,
    release_server_dir_lock,
    replace_file,
    sweep_dead_server_dirs,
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

    def test_server_dir_lock_and_sweep_dead_server_dirs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            parent = Path(tmp) / "servers"
            parent.mkdir()
            old_ts = time.time() - 3600.0

            # 1. Dead unlocked server dir older than min_age_s -> swept.
            dead_old = parent / "job-dead-old"
            dead_old.mkdir()
            (dead_old / "marker.txt").write_text("stale\n", encoding="utf-8")
            dead_lock = dead_old / SERVER_LOCK_NAME
            dead_lock.write_text("pid=999999\n", encoding="utf-8")
            os.utime(dead_lock, (old_ts, old_ts))

            # 2. Dead unlocked server dir newer than min_age_s -> kept.
            dead_fresh = parent / "job-dead-fresh"
            dead_fresh.mkdir()
            (dead_fresh / SERVER_LOCK_NAME).write_text("pid=999998\n", encoding="utf-8")

            # 3. Live locked server dir (even with old mtime) -> kept.
            live_dir = parent / "job-live"
            live_fh = acquire_server_dir_lock(live_dir)
            os.utime(live_dir / SERVER_LOCK_NAME, (old_ts, old_ts))

            # 4. Unmanaged dir without .server.lock -> never touched.
            unmanaged = parent / "manual-scratch-dir"
            unmanaged.mkdir()
            (unmanaged / "important.txt").write_text("keep\n", encoding="utf-8")
            os.utime(unmanaged, (old_ts, old_ts))

            # 5. Excluded dir with old unlocked lock -> kept.
            excluded_dir = parent / "job-excluded"
            excluded_dir.mkdir()
            excl_lock = excluded_dir / SERVER_LOCK_NAME
            excl_lock.write_text("pid=1\n", encoding="utf-8")
            os.utime(excl_lock, (old_ts, old_ts))

            # 6. Symlink directory -> never followed or deleted.
            outside = Path(tmp) / "outside-target"
            outside.mkdir()
            (outside / SERVER_LOCK_NAME).write_text("pid=2\n", encoding="utf-8")
            os.utime(outside / SERVER_LOCK_NAME, (old_ts, old_ts))
            symlink_dir = parent / "job-symlink"
            os.symlink(outside, symlink_dir)

            try:
                # Re-acquiring lock on a live dir fails non-blockingly.
                with self.assertRaises(BlockingIOError):
                    acquire_server_dir_lock(live_dir)

                swept = sweep_dead_server_dirs(parent, exclude=excluded_dir, min_age_s=60.0)
                self.assertEqual(swept, [dead_old])
                self.assertFalse(dead_old.exists())
                self.assertTrue(dead_fresh.is_dir())
                self.assertTrue(live_dir.is_dir())
                self.assertTrue(unmanaged.is_dir())
                self.assertTrue((unmanaged / "important.txt").is_file())
                self.assertTrue(excluded_dir.is_dir())
                self.assertTrue(symlink_dir.is_symlink())
                self.assertTrue(outside.is_dir())
            finally:
                release_server_dir_lock(live_fh)

            # Once released, the live dir can be locked again or swept when old.
            swept_after = sweep_dead_server_dirs(parent, exclude=excluded_dir, min_age_s=60.0)
            self.assertEqual(swept_after, [live_dir])
            self.assertFalse(live_dir.exists())


if __name__ == "__main__":
    unittest.main()
