"""Unit tests for 48-hour housekeeping improvements:
- `materialize.log` size cap and atomic `.1` rotation
- `UpstreamMaterializer` stage-directory eviction and orphan GC (busy-lock safe, log-preserving)
- `LayerManager` / watchdog integration for stage-directory cleanup
- Raised HTTP/Unix/TCP listen backlog (`request_queue_size == 128`)
"""

from __future__ import annotations

import os
from pathlib import Path
import tarfile
import tempfile
import threading
import unittest

from lean_klone.custodian import WorkspaceCustodian
from lean_klone.http_api import _ThreadingUnixHTTPServer
from lean_klone.proxy import _ThreadingTcpProxyServer, _ThreadingUnixProxyServer
from lean_klone.server import CompileServerEngine, ServerConfig
from lean_klone.store import (
    MAX_MATERIALIZE_LOG_BYTES,
    LazyLayerSpec,
    TrustedBaseLayer,
    UpstreamMaterializer,
    _rotate_materialize_log,
)
from lean_klone.validation import ValidationError

from tests.test_architecture_refactor import _make_fake_toolchain, _make_layer


def _pack_layer_tar(layer_dir: Path, archive_path: Path) -> Path:
    with tarfile.open(archive_path, "w") as tf:
        for entry in sorted(layer_dir.iterdir()):
            tf.add(entry, arcname=entry.name)
    return archive_path


class TestMaterializeLogRotation(unittest.TestCase):
    def test_default_cap_and_helper_rotation(self) -> None:
        self.assertEqual(MAX_MATERIALIZE_LOG_BYTES, 16 * 1024 * 1024)
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            log_path = root / "materialize.log"
            rotated_path = root / "materialize.log.1"

            # Missing file -> no-op.
            self.assertFalse(_rotate_materialize_log(log_path, 64))
            self.assertFalse(rotated_path.exists())

            # Below cap -> no-op.
            log_path.write_bytes(b"a" * 63)
            self.assertFalse(_rotate_materialize_log(log_path, 64))
            self.assertTrue(log_path.is_file())
            self.assertFalse(rotated_path.exists())

            # At/above cap -> atomically rotated to materialize.log.1.
            log_path.write_bytes(b"b" * 64)
            self.assertTrue(_rotate_materialize_log(log_path, 64))
            self.assertFalse(log_path.exists())
            self.assertEqual(rotated_path.read_bytes(), b"b" * 64)

            # Second rotation replaces previous .1 backup atomically.
            log_path.write_bytes(b"c" * 80)
            self.assertTrue(_rotate_materialize_log(log_path, 64))
            self.assertFalse(log_path.exists())
            self.assertEqual(rotated_path.read_bytes(), b"c" * 80)

    def test_materializer_rotates_log_at_configured_max_bytes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc = _make_fake_toolchain(root / "tc")
            layer_dir = _make_layer(root / "layer")
            (layer_dir / ".lake" / "packages" / "dep" / ".lake" / "build" / "lib" / "lean" / "Dep.olean").unlink()

            # Invalid max_log_bytes rejected.
            for bad in (0, -10, True):
                with self.assertRaises(ValidationError):
                    UpstreamMaterializer(
                        root / "work-bad",
                        inbox=None,
                        default_lake_config_file=None,
                        toolchain_resolver=lambda _: tc,
                        layer_resolver=lambda _: None,
                        max_log_bytes=bad,  # type: ignore[arg-type]
                    )

            fake_inbox = root / "fake-inbox"
            fake_inbox.write_text(
                "#!/bin/sh\n"
                "echo '0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef'\n"
                "exit 0\n",
                encoding="utf-8",
            )
            os.chmod(fake_inbox, 0o755)

            layer = TrustedBaseLayer(name="base", toolchain="v4.36.0", path=layer_dir)
            work_root = root / "work"
            mat = UpstreamMaterializer(
                work_root,
                inbox=fake_inbox,
                default_lake_config_file=None,
                toolchain_resolver=lambda _: tc,
                layer_resolver=lambda _: layer,
                max_log_bytes=64,
            )
            ws = WorkspaceCustodian(workspace_id="ws-rot", layer=layer, path=layer_dir)
            log_path = work_root / "upstream-stage" / "materialize.log"
            rotated_path = work_root / "upstream-stage" / "materialize.log.1"

            # First materialization writes > 64 bytes into materialize.log (no .1 yet).
            mat.ensure_modules(ws, ["Dep"], cpu_slice=(0,), timeout_s=10.0)
            self.assertTrue(log_path.is_file())
            first_bytes = log_path.read_bytes()
            self.assertGreaterEqual(len(first_bytes), 64)
            self.assertFalse(rotated_path.exists())

            # Second materialization rotates materialize.log -> materialize.log.1 before running.
            mat.ensure_modules(ws, ["Dep"], cpu_slice=(0,), timeout_s=10.0)
            self.assertTrue(rotated_path.is_file())
            self.assertEqual(rotated_path.read_bytes(), first_bytes)
            self.assertTrue(log_path.is_file())
            self.assertGreater(log_path.stat().st_size, 0)


class TestMaterializerStageDirGC(unittest.TestCase):
    def test_evict_and_gc_stage_dirs_skip_busy_and_preserve_logs(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc = _make_fake_toolchain(root / "tc")
            dir_active = _make_layer(root / "layer-active")
            dir_stale = _make_layer(root / "layer-stale")
            dir_busy = _make_layer(root / "layer-busy")

            lyr_active = TrustedBaseLayer(name="active", toolchain="v4.36.0", path=dir_active)
            lyr_stale = TrustedBaseLayer(name="stale", toolchain="v4.36.0", path=dir_stale)
            lyr_busy = TrustedBaseLayer(name="busy", toolchain="v4.36.0", path=dir_busy)
            layers_map = {(l.toolchain, l.name): l for l in (lyr_active, lyr_stale, lyr_busy)}

            work_root = root / "work"
            mat = UpstreamMaterializer(
                work_root,
                inbox=None,
                default_lake_config_file=None,
                toolchain_resolver=lambda _: tc,
                layer_resolver=lambda k: layers_map.get(k),
            )
            _, stage_active = mat._get_lock_and_stage(lyr_active)
            _, stage_stale = mat._get_lock_and_stage(lyr_stale)
            busy_lock, stage_busy = mat._get_lock_and_stage(lyr_busy)

            # Seed materialize.log, materialize.log.1, and an orphaned untracked stage dir.
            stage_root = work_root / "upstream-stage"
            log_file = stage_root / "materialize.log"
            log_bak = stage_root / "materialize.log.1"
            log_file.write_text("active log\n", encoding="utf-8")
            log_bak.write_text("rotated log\n", encoding="utf-8")
            orphan_dir = stage_root / "orphan-v4.35.0"
            orphan_dir.mkdir()
            (orphan_dir / "marker.txt").write_text("orphan\n", encoding="utf-8")

            # Hold busy_lock to simulate an active `lake` subprocess in stage_busy.
            with busy_lock:
                self.assertFalse(mat.evict_stage_dir("v4.36.0", "busy", only_if_idle=True))
                self.assertTrue(stage_busy.is_dir())

                removed = mat.gc_stage_dirs([("v4.36.0", "active")])
                self.assertEqual(set(removed), {stage_stale, orphan_dir})
                self.assertTrue(stage_active.is_dir())
                self.assertFalse(stage_stale.exists())
                self.assertFalse(orphan_dir.exists())
                # Busy stage dir and materialize logs MUST survive.
                self.assertTrue(stage_busy.is_dir())
                self.assertTrue(log_file.is_file())
                self.assertTrue(log_bak.is_file())

            # Once busy_lock is released, evict_stage_dir removes stage_busy and returns True once.
            self.assertTrue(mat.evict_stage_dir("v4.36.0", "busy", only_if_idle=True))
            self.assertFalse(stage_busy.exists())
            self.assertFalse(mat.evict_stage_dir("v4.36.0", "busy", only_if_idle=True))

            # Blocking eviction waits until lock is released.
            active_lock, stage_active2 = mat._get_lock_and_stage(lyr_active)
            self.assertEqual(stage_active2, stage_active)
            evict_done = threading.Event()
            evict_result: list[bool] = []

            def _blocking_evict() -> None:
                evict_result.append(mat.evict_stage_dir("v4.36.0", "active", only_if_idle=False))
                evict_done.set()

            with active_lock:
                t = threading.Thread(target=_blocking_evict, daemon=True)
                t.start()
                self.assertFalse(evict_done.wait(timeout=0.05))
                self.assertTrue(stage_active.is_dir())
            t.join(timeout=2.0)
            self.assertTrue(evict_done.is_set())
            self.assertEqual(evict_result, [True])
            self.assertFalse(stage_active.exists())
            # Logs still untouched.
            self.assertTrue(log_file.is_file())
            self.assertTrue(log_bak.is_file())

    def test_lazy_layer_eviction_and_watchdog_gc_stage_dirs(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tc = _make_fake_toolchain(root / "tc")
            dir_a = _make_layer(root / "src-a")
            dir_b = _make_layer(root / "src-b")
            tar_a = _pack_layer_tar(dir_a, root / "a.tar")
            tar_b = _pack_layer_tar(dir_b, root / "b.tar")

            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=root / "srv" / "api.sock",
                lazy_layers=(
                    LazyLayerSpec(name="repo-a", toolchain="v4.36.0", archive_path=tar_a),
                    LazyLayerSpec(name="repo-b", toolchain="v4.36.0", archive_path=tar_b),
                ),
                toolchains={"v4.36.0": tc},
                isolated=False,
                max_lazy_layers=1,
            )
            eng = CompileServerEngine(cfg)
            try:
                spec_a = eng._layer_manager.resolve_layer("v4.36.0", "repo-a")
                assert isinstance(spec_a, TrustedBaseLayer)
                _, stage_a = eng._materializer._get_lock_and_stage(spec_a)
                self.assertTrue(stage_a.is_dir())

                # Resolving repo-b evicts repo-a (max_lazy_layers=1), which must evict stage_a too.
                spec_b = eng._layer_manager.resolve_layer("v4.36.0", "repo-b")
                assert isinstance(spec_b, TrustedBaseLayer)
                self.assertFalse(stage_a.exists())

                # Stage repo-b, plant an orphan dir and materialize.log, then run watchdog tick.
                _, stage_b = eng._materializer._get_lock_and_stage(spec_b)
                stage_root = eng.work_root / "upstream-stage"
                orphan = stage_root / "stale-orphan-v4.36.0"
                orphan.mkdir()
                log_file = stage_root / "materialize.log"
                log_file.write_text("keep me\n", encoding="utf-8")

                eng.run_watchdog_tick()
                self.assertTrue(stage_b.is_dir())
                self.assertFalse(orphan.exists())
                self.assertTrue(log_file.is_file())
            finally:
                eng.shutdown()


class TestListenBacklogConfig(unittest.TestCase):
    def test_http_and_proxy_servers_use_128_listen_backlog(self) -> None:
        self.assertEqual(_ThreadingUnixHTTPServer.request_queue_size, 128)
        self.assertEqual(_ThreadingUnixProxyServer.request_queue_size, 128)
        self.assertEqual(_ThreadingTcpProxyServer.request_queue_size, 128)


if __name__ == "__main__":
    unittest.main()
