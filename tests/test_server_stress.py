"""Multi-agent, multi-repo concurrency, fairness, and scaling stress tests for `lean_klone.server`."""

from __future__ import annotations

import importlib.util
from pathlib import Path
import stat
import sys
import tempfile
import threading
import time
import unittest

from lean_klone.client import ClientApiError, CompileServerClient
from lean_klone.http_api import CompileHttpServer
from lean_klone.server import ServerConfig

REPO_ROOT = Path(__file__).resolve().parents[1]


def _load_emulator_module():
    spec = importlib.util.spec_from_file_location("emulate_agents", REPO_ROOT / "scripts" / "emulate_agents.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["emulate_agents"] = mod
    spec.loader.exec_module(mod)
    return mod


class MultiAgentServerStressTests(unittest.TestCase):
    def test_fair_scheduling_prevents_4x_burst_starving_other_repo(self) -> None:
        emu = _load_emulator_module()
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            toolchains, layers = emu._build_layers(root, emu.DEFAULT_REPOS[:2])
            fake_inbox = emu._make_simulated_inbox(root, base_build_s=0.12)
            fake_lsp = root / "sim_lsp.py"
            fake_lsp.write_text(emu.SIMULATED_LSP_PY, encoding="utf-8")

            sock = root / "srv" / "api.sock"
            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=layers,
                toolchains=toolchains,
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), "0.0"),
                cpus=(0, 1, 2, 3),
                lsp_cpus=1,
                build_slots=2,
                build_cpus_per_slot=1,
                max_lsp_sessions=2,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                uwc_fx, tau_fx = emu.DEFAULT_REPOS[0], emu.DEFAULT_REPOS[1]
                uwc_dir, tau_dir = root / "co_uwc", root / "co_tau"
                emu._init_checkout(root, uwc_fx, uwc_dir)
                emu._init_checkout(root, tau_fx, tau_dir)

                cli.sync("uwc-burst", uwc_dir, toolchain=uwc_fx.toolchain, base_layer=uwc_fx.layer_name)
                cli.sync("tau-fast", tau_dir, toolchain=tau_fx.toolchain, base_layer=tau_fx.layer_name)

                # Workspace A submits 4 HEAVY builds at once (~0.30s each).
                a_builds = [
                    cli.submit_build("uwc-burst", targets=[f"UWCommons.HEAVY_{i}"])
                    for i in range(4)
                ]
                # Workspace B submits 1 FAST build (~0.05s) right behind A's 4x burst.
                b_build = cli.submit_build("tau-fast", targets=["TauCeti.FAST_CANARY"])

                t_b_done = None
                t_a_all_done = None

                def _wait_b() -> None:
                    nonlocal t_b_done
                    res = cli.wait_build(b_build["build_id"], poll_interval_s=0.01)
                    self.assertEqual(res["state"], "succeeded")
                    t_b_done = time.monotonic()

                def _wait_a() -> None:
                    nonlocal t_a_all_done
                    for b in a_builds:
                        res = cli.wait_build(b["build_id"], poll_interval_s=0.01)
                        self.assertEqual(res["state"], "succeeded")
                    t_a_all_done = time.monotonic()

                tb = threading.Thread(target=_wait_b)
                ta = threading.Thread(target=_wait_a)
                tb.start()
                ta.start()
                tb.join()
                ta.join()

                assert t_b_done is not None and t_a_all_done is not None
                # Fast repo B must complete well before A's 4-build queue finishes!
                self.assertLess(t_b_done, t_a_all_done)
                self.assertEqual(cli.health()["peak_concurrent_builds"], 2)
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_concurrent_lsp_storm_above_max_lsp_sessions_never_crashes(self) -> None:
        emu = _load_emulator_module()
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            toolchains, layers = emu._build_layers(root, emu.DEFAULT_REPOS)
            fake_inbox = emu._make_simulated_inbox(root, base_build_s=0.02)
            fake_lsp = root / "sim_lsp.py"
            fake_lsp.write_text(emu.SIMULATED_LSP_PY, encoding="utf-8")

            sock = root / "srv" / "api.sock"
            # Intentionally tiny LSP capacity: 1 session, 2 open files, under 8 concurrent threads!
            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=layers,
                toolchains=toolchains,
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), "0.02"),
                cpus=(0, 1),
                lsp_cpus=1,
                build_slots=1,
                max_lsp_sessions=1,
                max_open_files=2,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                workspaces: list[tuple[str, str]] = []
                for idx, fx in enumerate(emu.DEFAULT_REPOS):
                    cdir = root / f"co_{idx}"
                    emu._init_checkout(root, fx, cdir)
                    ws_id = f"ws-{idx}"
                    cli.sync(ws_id, cdir, toolchain=fx.toolchain, base_layer=fx.layer_name)
                    workspaces.append((ws_id, next(iter(fx.base_files.keys()))))

                errors: list[str] = []
                err_lock = threading.Lock()

                def _hammer(worker_idx: int) -> None:
                    ws_id, rel = workspaces[worker_idx % len(workspaces)]
                    try:
                        for _ in range(3):
                            r = cli.check(ws_id, [rel], timeout_s=30.0)
                            if not r.get("ok"):
                                raise AssertionError(f"unexpected check failure: {r}")
                            g = cli.goal(ws_id, rel, 1, 1, timeout_s=30.0)
                            if not g.get("ok"):
                                raise AssertionError(f"unexpected goal failure: {g}")
                    except Exception as exc:
                        with err_lock:
                            errors.append(f"worker-{worker_idx} ({ws_id}): {exc}")

                threads = [threading.Thread(target=_hammer, args=(i,)) for i in range(8)]
                for th in threads:
                    th.start()
                for th in threads:
                    th.join()

                self.assertEqual(errors, [])
                self.assertLessEqual(cli.health()["warm_lsp_sessions"], 1)
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_non_blocking_status_busy_rejection_backpressure_and_supersede(self) -> None:
        emu = _load_emulator_module()
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            toolchains, layers = emu._build_layers(root, emu.DEFAULT_REPOS[:1])
            fake_inbox = emu._make_simulated_inbox(root, base_build_s=0.25)
            fake_lsp = root / "sim_lsp.py"
            fake_lsp.write_text(emu.SIMULATED_LSP_PY, encoding="utf-8")

            sock = root / "srv" / "api.sock"
            cfg = ServerConfig(
                work_root=root / "srv",
                socket_path=sock,
                layers=layers,
                toolchains=toolchains,
                inbox=fake_inbox,
                isolated=True,
                lsp_server_argv=(sys.executable, str(fake_lsp), "0.0"),
                cpus=(0, 1),
                build_slots=1,
                max_lsp_sessions=1,
                max_queued_builds=2,
                max_retained_builds=4,
            )
            srv = CompileHttpServer(cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = CompileServerClient(socket_path=sock)
                fx = emu.DEFAULT_REPOS[0]
                cdir = root / "co"
                emu._init_checkout(root, fx, cdir)
                cli.sync("ws-bp", cdir, toolchain=fx.toolchain, base_layer=fx.layer_name)

                # Start 1 running HEAVY build (~0.625s) + 2 queued builds (fills max_queued_builds=2).
                b0 = cli.submit_build("ws-bp", targets=["UWCommons.HEAVY_0"])
                for _ in range(100):
                    if cli.get_build(b0["build_id"])["state"] == "running":
                        break
                    time.sleep(0.01)

                # Non-blocking GET /workspaces must return rapidly while b0 is running!
                t0 = time.monotonic()
                ws_list = cli.list_workspaces()
                self.assertLess(time.monotonic() - t0, 0.25)
                self.assertEqual(ws_list[0]["active_build_id"], b0["build_id"])

                # Zero-wait sync during running build must cleanly raise retryable workspace_busy.
                with self.assertRaises(ClientApiError) as busy_ctx:
                    cli.sync("ws-bp", cdir, toolchain=fx.toolchain, base_layer=fx.layer_name, busy_wait_s=0.0)
                self.assertEqual(busy_ctx.exception.code, "workspace_busy")
                self.assertTrue(busy_ctx.exception.retryable)

                # Fill remaining 2 queue slots; 3rd queued build must hit 503 server_overloaded.
                _ = cli.submit_build("ws-bp", targets=["UWCommons.FAST_1"])
                _ = cli.submit_build("ws-bp", targets=["UWCommons.FAST_2"])
                with self.assertRaises(ClientApiError) as ov_ctx:
                    cli.submit_build("ws-bp", targets=["UWCommons.FAST_3"])
                self.assertEqual(ov_ctx.exception.code, "server_overloaded")
                self.assertTrue(ov_ctx.exception.retryable)

                # Supersede cancels b0 + both queued builds and succeeds cleanly!
                b_sup = cli.submit_build("ws-bp", targets=["UWCommons.FAST_SUPER"], supersede=True)
                self.assertEqual(cli.wait_build(b_sup["build_id"], poll_interval_s=0.02)["state"], "succeeded")
                self.assertEqual(cli.wait_build(b0["build_id"], poll_interval_s=0.02)["state"], "cancelled")
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_multi_agent_emulation_robust_across_tiny_and_large_presets(self) -> None:
        emu = _load_emulator_module()
        tiny_report = emu.run_emulation(
            preset=emu.SIZE_PRESETS["tiny"],
            rounds=2,
            base_build_s=0.04,
            lsp_delay_s=0.005,
        )
        large_report = emu.run_emulation(
            preset=emu.SIZE_PRESETS["large"],
            rounds=2,
            base_build_s=0.04,
            lsp_delay_s=0.005,
        )
        self.assertTrue(tiny_report["ok"], f"tiny preset errors: {tiny_report['unexpected_errors']}")
        self.assertTrue(large_report["ok"], f"large preset errors: {large_report['unexpected_errors']}")
        self.assertTrue(tiny_report["base_layer_intact"])
        self.assertTrue(large_report["base_layer_intact"])
        self.assertEqual(tiny_report["peak_concurrent_builds"], 1)
        self.assertGreaterEqual(large_report["peak_concurrent_builds"], 2)
        self.assertLess(large_report["wall_s"], tiny_report["wall_s"])


if __name__ == "__main__":
    unittest.main()
