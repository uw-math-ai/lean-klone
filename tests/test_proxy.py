"""Unit and end-to-end tests for atomic active-server pointer files and `RolloverProxyServer`."""

from __future__ import annotations

import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import threading
import time
import unittest

from lean_klone.cli import build_parser
from lean_klone.client import ClientApiError, CompileServerClient, WorkClient
from lean_klone.http_api import CompileHttpServer
from lean_klone.proxy import PointerTarget, RolloverProxyServer, build_ssh_tunnel_command
from lean_klone.server import ServerConfig
from lean_klone.store import TrustedBaseLayer
from lean_klone.validation import ValidationError

from tests.test_server import FAKE_SERVER_LSP, _make_fake_layer

FAKE_TUNNEL_SCRIPT = r"""
import json
import os
import pathlib
import signal
import subprocess
import sys
import time

pid_log = pathlib.Path(sys.argv[1])
ssh_cmd = sys.argv[2:]
fwd_idx = ssh_cmd.index("-L") + 1
local_sock, remote_sock = ssh_cmd[fwd_idx].split(":", 1)

grandchild = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"])
with pid_log.open("a", encoding="utf-8") as fh:
    fh.write(
        json.dumps(
            {
                "pid": os.getpid(),
                "pgid": os.getpgrp(),
                "grandchild_pid": grandchild.pid,
                "cmd": ssh_cmd,
            }
        )
        + "\n"
    )

# Expose the remote Unix socket at local_sock so HTTP traffic flows end-to-end.
os.symlink(remote_sock, local_sock)

def _stop(signum, frame):
    sys.exit(0)

signal.signal(signal.SIGTERM, _stop)
while True:
    time.sleep(1.0)
"""


def _pid_alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False
    except PermissionError:
        return True


def _wait_until(pred, *, timeout_s: float = 5.0, interval_s: float = 0.02) -> bool:
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        if pred():
            return True
        time.sleep(interval_s)
    return bool(pred())


class RolloverProxyTests(unittest.TestCase):
    def _make_server(
        self,
        root: Path,
        *,
        name: str,
        job_id: str,
        tc_dir: Path,
        layer_dir: Path,
        lsp_script: Path,
        lsp_log: Path,
        pointer_file: Path,
        ready_file: Path | None = None,
    ) -> tuple[CompileHttpServer, threading.Thread, Path]:
        work_root = root / f"work-{name}"
        sock_path = root / f"{name}.sock"
        cfg = ServerConfig(
            work_root=work_root,
            socket_path=sock_path,
            layers=(TrustedBaseLayer(name="uwc-base", toolchain="v4.36.0", path=layer_dir),),
            toolchains={"v4.36.0": tc_dir},
            isolated=False,
            lsp_server_argv=(sys.executable, str(lsp_script), str(lsp_log)),
            ready_file=ready_file,
            pointer_file=pointer_file,
            job_id=job_id,
            host="127.0.0.1",
            walltime_s=3600,
            build_slots=1,
            max_lsp_sessions=2,
        )
        srv = CompileHttpServer(cfg)
        thread = threading.Thread(target=srv.serve_forever, daemon=True)
        thread.start()
        return srv, thread, sock_path

    def test_pointer_file_lifecycle_and_owner_protection(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lk-ptr-") as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            lsp_script = root / "fake_lsp.py"
            lsp_script.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            lsp_log = root / "lsp.jsonl"
            pointer_file = root / "shared" / "active-server.json"
            ready_a = root / "ready-a.json"
            ready_b = root / "ready-b.json"

            srv_a, t_a, sock_a = self._make_server(
                root,
                name="a",
                job_id="job-a",
                tc_dir=tc_dir,
                layer_dir=layer_dir,
                lsp_script=lsp_script,
                lsp_log=lsp_log,
                pointer_file=pointer_file,
                ready_file=ready_a,
            )
            srv_b = None
            t_b = None
            try:
                # Server A publishes 0600 zero-secret pointer with state="ready".
                self.assertTrue(pointer_file.is_file())
                self.assertEqual(stat.S_IMODE(pointer_file.stat().st_mode), 0o600)
                ptr_a = json.loads(pointer_file.read_text(encoding="utf-8"))
                self.assertEqual(ptr_a["schema"], 1)
                self.assertEqual(ptr_a["state"], "ready")
                self.assertEqual(ptr_a["job_id"], "job-a")
                self.assertEqual(ptr_a["host"], "127.0.0.1")
                self.assertEqual(ptr_a["socket_path"], str(sock_a))
                self.assertEqual(ptr_a["walltime_s"], 3600)
                self.assertEqual(ptr_a["toolchains"], ["v4.36.0"])
                self.assertEqual(len(ptr_a["layers"]), 1)
                self.assertNotIn("token", json.dumps(ptr_a).lower())

                # Draining Server A updates pointer to state="draining" since it owns it.
                srv_a.engine.drain()
                ptr_draining = json.loads(pointer_file.read_text(encoding="utf-8"))
                self.assertEqual(ptr_draining["state"], "draining")
                self.assertEqual(ptr_draining["job_id"], "job-a")

                # Server B starts and atomically takes over pointer_file.
                srv_b, t_b, sock_b = self._make_server(
                    root,
                    name="b",
                    job_id="job-b",
                    tc_dir=tc_dir,
                    layer_dir=layer_dir,
                    lsp_script=lsp_script,
                    lsp_log=lsp_log,
                    pointer_file=pointer_file,
                    ready_file=ready_b,
                )
                ptr_b = json.loads(pointer_file.read_text(encoding="utf-8"))
                self.assertEqual(ptr_b["state"], "ready")
                self.assertEqual(ptr_b["job_id"], "job-b")
                self.assertEqual(ptr_b["socket_path"], str(sock_b))

                # Server A drains again and shuts down: MUST NOT clobber Server B's pointer!
                srv_a.engine.drain()
                srv_a.close()
                t_a.join(timeout=5.0)
                self.assertFalse(ready_a.exists())
                ptr_after_a_close = json.loads(pointer_file.read_text(encoding="utf-8"))
                self.assertEqual(ptr_after_a_close["state"], "ready")
                self.assertEqual(ptr_after_a_close["job_id"], "job-b")
                self.assertEqual(ptr_after_a_close["socket_path"], str(sock_b))

                # When Server B itself shuts down, it owns the pointer so state becomes "stopped".
                srv_b.close()
                t_b.join(timeout=5.0)
                srv_b = None
                self.assertFalse(ready_b.exists())
                self.assertTrue(pointer_file.is_file())
                ptr_stopped = json.loads(pointer_file.read_text(encoding="utf-8"))
                self.assertEqual(ptr_stopped["state"], "stopped")
                self.assertEqual(ptr_stopped["job_id"], "job-b")
                self.assertEqual(ptr_stopped["socket_path"], str(sock_b))
            finally:
                srv_a.close()
                if srv_b is not None:
                    srv_b.close()

    def test_live_rollover_e2e_with_real_servers_and_client(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lk-ro-") as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            lsp_script = root / "fake_lsp.py"
            lsp_script.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            lsp_log = root / "lsp.jsonl"
            pointer_file = root / "active-server.json"

            # Start proxy BEFORE any server exists -> returns retryable 503 backend_rollover.
            proxy = RolloverProxyServer(
                pointer_file,
                listen_host="127.0.0.1",
                listen_port=0,
                poll_interval_s=0.05,
            )
            proxy_thread = threading.Thread(target=proxy.serve_forever, daemon=True)
            proxy_thread.start()
            srv_a = None
            srv_b = None
            try:
                assert proxy.url is not None
                cli = CompileServerClient(url=proxy.url)

                with self.assertRaises(ClientApiError) as err0:
                    cli.health()
                self.assertEqual(err0.exception.status, 503)
                self.assertEqual(err0.exception.code, "backend_rollover")
                self.assertTrue(err0.exception.retryable)

                # 1. Start Server A -> proxy routes requests to job-a.
                srv_a, t_a, _ = self._make_server(
                    root,
                    name="a",
                    job_id="job-a",
                    tc_dir=tc_dir,
                    layer_dir=layer_dir,
                    lsp_script=lsp_script,
                    lsp_log=lsp_log,
                    pointer_file=pointer_file,
                )
                h_a = cli.health()
                self.assertEqual(h_a["job_id"], "job-a")
                self.assertEqual(h_a["state"], "ready")
                chk_a = cli.ephemeral_check("uwc-base", "theorem from_a : True := trivial\n")
                self.assertTrue(chk_a["ok"])

                # 2. Server A shuts down -> pointer transitions to "stopped" -> retryable 503.
                srv_a.close()
                t_a.join(timeout=5.0)
                srv_a = None

                with self.assertRaises(ClientApiError) as err1:
                    cli.health()
                self.assertEqual(err1.exception.status, 503)
                self.assertEqual(err1.exception.code, "backend_rollover")
                self.assertTrue(err1.exception.retryable)

                with self.assertRaises(ClientApiError) as err2:
                    cli.ephemeral_check("uwc-base", "theorem during_rollover : True := trivial\n")
                self.assertEqual(err2.exception.status, 503)
                self.assertEqual(err2.exception.code, "backend_rollover")
                self.assertTrue(err2.exception.retryable)

                # 3. Server B starts and publishes pointer -> proxy switches with zero restart!
                srv_b, t_b, _ = self._make_server(
                    root,
                    name="b",
                    job_id="job-b",
                    tc_dir=tc_dir,
                    layer_dir=layer_dir,
                    lsp_script=lsp_script,
                    lsp_log=lsp_log,
                    pointer_file=pointer_file,
                )
                h_b = cli.health()
                self.assertEqual(h_b["job_id"], "job-b")
                self.assertEqual(h_b["state"], "ready")
                chk_b = cli.ephemeral_check("uwc-base", "theorem from_b : True := trivial\n")
                self.assertTrue(chk_b["ok"])
                self.assertEqual(chk_b["base_layer"], "uwc-base")

                # Local proxy status endpoint works too.
                status = cli._request("GET", "/_proxy/status")
                self.assertTrue(status["ok"])
                self.assertTrue(status["backend_ready"])
                self.assertEqual(status["transport"], "direct")
                self.assertEqual(status["target"]["job_id"], "job-b")

                srv_b.close()
                t_b.join(timeout=5.0)
                srv_b = None
            finally:
                proxy.close()
                proxy_thread.join(timeout=5.0)
                if srv_a is not None:
                    srv_a.close()
                if srv_b is not None:
                    srv_b.close()

    def test_unix_socket_listener_and_corrupt_pointer_handling(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lk-ux-") as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            lsp_script = root / "fake_lsp.py"
            lsp_script.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            lsp_log = root / "lsp.jsonl"
            pointer_file = root / "active-server.json"
            proxy_sock = root / "proxy.sock"

            proxy = RolloverProxyServer(
                pointer_file,
                listen_socket=proxy_sock,
                poll_interval_s=0.05,
            )
            proxy_thread = threading.Thread(target=proxy.serve_forever, daemon=True)
            proxy_thread.start()
            srv = None
            try:
                self.assertEqual(stat.S_IMODE(proxy_sock.stat().st_mode), 0o600)
                cli = CompileServerClient(socket_path=proxy_sock)

                # Corrupt pointer JSON -> retryable 503.
                pointer_file.write_text("{not-valid-json", encoding="utf-8")
                with self.assertRaises(ClientApiError) as err:
                    cli.health()
                self.assertEqual(err.exception.status, 503)
                self.assertEqual(err.exception.code, "backend_rollover")
                self.assertTrue(err.exception.retryable)

                # Real server starts -> Unix proxy forwards cleanly.
                srv, t_srv, _ = self._make_server(
                    root,
                    name="u",
                    job_id="job-unix",
                    tc_dir=tc_dir,
                    layer_dir=layer_dir,
                    lsp_script=lsp_script,
                    lsp_log=lsp_log,
                    pointer_file=pointer_file,
                )
                self.assertEqual(cli.health()["job_id"], "job-unix")

                # Server enters draining -> pointer state="draining" -> proxy returns 503 rollover.
                srv.engine.drain()
                with self.assertRaises(ClientApiError) as err_drain:
                    cli.health()
                self.assertEqual(err_drain.exception.status, 503)
                self.assertEqual(err_drain.exception.code, "backend_rollover")
                self.assertTrue(err_drain.exception.retryable)

                srv.close()
                t_srv.join(timeout=5.0)
                srv = None
            finally:
                proxy.close()
                proxy_thread.join(timeout=5.0)
                self.assertFalse(proxy_sock.exists())
                if srv is not None:
                    srv.close()

    def test_ssh_tunnel_command_and_process_group_lifecycle(self) -> None:
        # Verify SSH command construction modes.
        target = PointerTarget(
            schema=1,
            state="ready",
            job_id="job-101",
            host="n3042",
            socket_path="/scr/user/srv/api.sock",
        )
        local_sock = Path("/tmp/lk-px-test/t-1.sock")
        cmd_explicit = build_ssh_tunnel_command(local_sock, target, ssh_target="klone")
        self.assertEqual(
            cmd_explicit,
            [
                "ssh",
                "-N",
                "-o",
                "ExitOnForwardFailure=yes",
                "-o",
                "ServerAliveInterval=15",
                "-o",
                "ServerAliveCountMax=3",
                "-L",
                f"{local_sock}:/scr/user/srv/api.sock",
                "klone",
            ],
        )
        cmd_auto = build_ssh_tunnel_command(local_sock, target, ssh_target="auto")
        self.assertEqual(cmd_auto[-1], "n3042")
        cmd_fmt = build_ssh_tunnel_command(local_sock, target, ssh_target="alice@{host}")
        self.assertEqual(cmd_fmt[-1], "alice@n3042")

        # Verify managed tunnel lifecycle + process-group teardown on rollover and close().
        with tempfile.TemporaryDirectory(prefix="lk-ssh-") as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            lsp_script = root / "fake_lsp.py"
            lsp_script.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            lsp_log = root / "lsp.jsonl"
            tunnel_script = root / "fake_tunnel.py"
            tunnel_script.write_text(FAKE_TUNNEL_SCRIPT, encoding="utf-8")
            pid_log = root / "tunnels.jsonl"
            pointer_file = root / "active-server.json"

            # Start two real servers (without pointer_file so test controls remote host fields).
            srv_a, t_a, sock_a = self._make_server(
                root,
                name="ra",
                job_id="job-remote-a",
                tc_dir=tc_dir,
                layer_dir=layer_dir,
                lsp_script=lsp_script,
                lsp_log=lsp_log,
                pointer_file=root / "unused-a.json",
            )
            srv_b, t_b, sock_b = self._make_server(
                root,
                name="rb",
                job_id="job-remote-b",
                tc_dir=tc_dir,
                layer_dir=layer_dir,
                lsp_script=lsp_script,
                lsp_log=lsp_log,
                pointer_file=root / "unused-b.json",
            )

            launched_cmds: list[list[str]] = []

            def fake_launcher(cmd: list[str]) -> subprocess.Popen[bytes]:
                launched_cmds.append(list(cmd))
                return subprocess.Popen(
                    [sys.executable, str(tunnel_script), str(pid_log), *cmd],
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                    start_new_session=True,
                )

            def write_remote_pointer(job_id: str, host: str, sock: Path, state: str = "ready") -> None:
                tmp = root / f".ptr-{job_id}-{time.monotonic_ns()}.json"
                tmp.write_text(
                    json.dumps(
                        {
                            "schema": 1,
                            "state": state,
                            "job_id": job_id,
                            "host": host,
                            "socket_path": str(sock),
                        }
                    )
                    + "\n",
                    encoding="utf-8",
                )
                tmp.replace(pointer_file)

            write_remote_pointer("job-remote-a", "compute-n3001.hyak.local", sock_a)

            proxy = RolloverProxyServer(
                pointer_file,
                listen_host="127.0.0.1",
                listen_port=0,
                ssh_target="klone",
                poll_interval_s=0.05,
                tunnel_connect_timeout_s=5.0,
                tunnel_launcher=fake_launcher,
            )
            proxy_thread = threading.Thread(target=proxy.serve_forever, daemon=True)
            proxy_thread.start()
            try:
                assert proxy.url is not None
                cli = CompileServerClient(url=proxy.url)

                # Traffic reaches Server A through managed tunnel #1.
                self.assertEqual(cli.health()["job_id"], "job-remote-a")
                self.assertEqual(proxy.status()["transport"], "ssh_tunnel")
                self.assertEqual(len(launched_cmds), 1)
                self.assertEqual(launched_cmds[0][:8], [
                    "ssh",
                    "-N",
                    "-o",
                    "ExitOnForwardFailure=yes",
                    "-o",
                    "ServerAliveInterval=15",
                    "-o",
                    "ServerAliveCountMax=3",
                ])
                self.assertEqual(launched_cmds[0][-1], "klone")

                records_1 = [json.loads(line) for line in pid_log.read_text(encoding="utf-8").splitlines() if line]
                self.assertEqual(len(records_1), 1)
                t1_pid = records_1[0]["pid"]
                t1_grandchild = records_1[0]["grandchild_pid"]
                self.assertTrue(_pid_alive(t1_pid))
                self.assertTrue(_pid_alive(t1_grandchild))

                # Switch pointer to Server B on a new compute host -> tunnel #1 PG killed, tunnel #2 launched.
                write_remote_pointer("job-remote-b", "compute-n3002.hyak.local", sock_b)
                self.assertTrue(
                    _wait_until(
                        lambda: proxy.status()["backend_ready"]
                        and (proxy.status()["target"] or {}).get("job_id") == "job-remote-b",
                        timeout_s=5.0,
                    )
                )
                self.assertEqual(cli.health()["job_id"], "job-remote-b")
                self.assertEqual(len(launched_cmds), 2)

                # Both tunnel #1 and its grandchild must be terminated by process-group kill.
                self.assertTrue(_wait_until(lambda: not _pid_alive(t1_pid), timeout_s=3.0))
                self.assertTrue(_wait_until(lambda: not _pid_alive(t1_grandchild), timeout_s=3.0))

                records_2 = [json.loads(line) for line in pid_log.read_text(encoding="utf-8").splitlines() if line]
                self.assertEqual(len(records_2), 2)
                t2_pid = records_2[1]["pid"]
                t2_grandchild = records_2[1]["grandchild_pid"]
                self.assertTrue(_pid_alive(t2_pid))
                self.assertTrue(_pid_alive(t2_grandchild))

                # Closing proxy terminates tunnel #2 and its entire process group.
                proxy.close()
                proxy_thread.join(timeout=5.0)
                self.assertTrue(_wait_until(lambda: not _pid_alive(t2_pid), timeout_s=3.0))
                self.assertTrue(_wait_until(lambda: not _pid_alive(t2_grandchild), timeout_s=3.0))
            finally:
                proxy.close()
                srv_a.close()
                srv_b.close()
                t_a.join(timeout=5.0)
                t_b.join(timeout=5.0)

    def test_work_client_auto_retries_and_resyncs_across_live_rollover(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lk-wc-") as td:
            root = Path(td)
            tc_dir, layer_dir = _make_fake_layer(root)
            lsp_script = root / "fake_lsp.py"
            lsp_script.write_text(FAKE_SERVER_LSP, encoding="utf-8")
            lsp_log = root / "lsp.jsonl"
            pointer_file = root / "active-server.json"

            co = root / "checkout"
            (co / "UWCommons").mkdir(parents=True)
            for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                (co / meta).write_text((layer_dir / meta).read_text(encoding="utf-8"), encoding="utf-8")
            (co / "UWCommons" / "Demo.lean").write_text("theorem demo : True := trivial\n", encoding="utf-8")

            srv_a, t_a, _ = self._make_server(
                root,
                name="wa",
                job_id="job-wa",
                tc_dir=tc_dir,
                layer_dir=layer_dir,
                lsp_script=lsp_script,
                lsp_log=lsp_log,
                pointer_file=pointer_file,
            )
            proxy = RolloverProxyServer(
                pointer_file,
                listen_host="127.0.0.1",
                listen_port=0,
                poll_interval_s=0.05,
            )
            proxy_thread = threading.Thread(target=proxy.serve_forever, daemon=True)
            proxy_thread.start()
            srv_b_holder: list[tuple[CompileHttpServer, threading.Thread]] = []
            try:
                assert proxy.url is not None
                cli = CompileServerClient(url=proxy.url)
                wc = WorkClient.discover(cli, project_dir=co, workspace_id="rollover-ws")
                res_a = wc.check(["UWCommons/Demo.lean"])
                self.assertTrue(res_a["ok"])

                # Simulate preemption: stop Server A, then launch Server B after a short gap.
                srv_a.close()
                t_a.join(timeout=5.0)

                def _start_replacement() -> None:
                    time.sleep(0.15)
                    srv_b, t_b, _ = self._make_server(
                        root,
                        name="wb",
                        job_id="job-wb",
                        tc_dir=tc_dir,
                        layer_dir=layer_dir,
                        lsp_script=lsp_script,
                        lsp_log=lsp_log,
                        pointer_file=pointer_file,
                    )
                    srv_b_holder.append((srv_b, t_b))

                starter = threading.Thread(target=_start_replacement, daemon=True)
                starter.start()

                # WorkClient automatically retries through 503 backend_rollover + 404 resync!
                res_b = wc.check(["UWCommons/Demo.lean"], auto_sync=False)
                self.assertTrue(res_b["ok"])
                starter.join(timeout=5.0)
                self.assertEqual(cli.health()["job_id"], "job-wb")

                # Verify stale/refusing Unix socket file also returns retryable 503.
                stale_sock = root / "stale.sock"
                stale_sock.write_text("", encoding="utf-8")
                pointer_file.write_text(
                    json.dumps(
                        {
                            "schema": 1,
                            "state": "ready",
                            "job_id": "job-dead",
                            "host": "127.0.0.1",
                            "socket_path": str(stale_sock),
                        }
                    ),
                    encoding="utf-8",
                )
                with self.assertRaises(ClientApiError) as err_stale:
                    cli.health()
                self.assertEqual(err_stale.exception.status, 503)
                self.assertEqual(err_stale.exception.code, "backend_rollover")
                self.assertTrue(err_stale.exception.retryable)
            finally:
                proxy.close()
                proxy_thread.join(timeout=5.0)
                srv_a.close()
                for srv_b, t_b in srv_b_holder:
                    srv_b.close()
                    t_b.join(timeout=5.0)

    def test_cli_server_proxy_and_pointer_file_args(self) -> None:
        parser = build_parser()
        args_run = parser.parse_args(
            [
                "server",
                "run",
                "--work-root",
                "/tmp/w",
                "--socket",
                "/tmp/api.sock",
                "--toolchain",
                "v4.36.0=/tmp/tc",
                "--layer",
                "base:v4.36.0=/tmp/layer",
                "--pointer-file",
                "/tmp/active-server.json",
            ]
        )
        self.assertEqual(args_run.pointer_file, Path("/tmp/active-server.json"))

        args_tcp = parser.parse_args(
            [
                "server",
                "proxy",
                "--pointer-file",
                "/tmp/active-server.json",
                "--listen-port",
                "8740",
                "--listen-host",
                "127.0.0.1",
                "--ssh-target",
                "klone",
                "--poll-interval",
                "0.5",
            ]
        )
        self.assertEqual(args_tcp.pointer_file, Path("/tmp/active-server.json"))
        self.assertEqual(args_tcp.listen_port, 8740)
        self.assertIsNone(args_tcp.listen_socket)
        self.assertEqual(args_tcp.listen_host, "127.0.0.1")
        self.assertEqual(args_tcp.ssh_target, "klone")
        self.assertEqual(args_tcp.poll_interval, 0.5)

        args_unix = parser.parse_args(
            [
                "server",
                "proxy",
                "--pointer-file",
                "/tmp/active-server.json",
                "--listen-socket",
                "/tmp/proxy.sock",
            ]
        )
        self.assertEqual(args_unix.listen_socket, Path("/tmp/proxy.sock"))
        self.assertIsNone(args_unix.listen_port)

        with self.assertRaises(ValidationError):
            RolloverProxyServer("/tmp/p.json")
        with self.assertRaises(ValidationError):
            RolloverProxyServer("/tmp/p.json", listen_socket="/tmp/a.sock", listen_port=8740)


if __name__ == "__main__":
    unittest.main()
