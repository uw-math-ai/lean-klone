"""Phase-2 architecture refactor tests:
- `http_api.py` and `slurm.py` separation + AST stdlib-only & forbidden-dependency verification
- Strict no-shim enforcement on `server.py` (no HTTP/Slurm/legacy aliases)
- Manifest-delta fast-path sync (edit, delete + ghost-.olean purge + LSP didClose, 409 fallback, negative guards)
- Portable archive extraction (`extract_archive_portable`, including GNU tar 1.30 `zstd -dc` streaming)
"""

from __future__ import annotations

import ast
import gzip
import io
import json
import os
from pathlib import Path
import shutil
import stat
import sys
import tarfile
import tempfile
import threading
import unittest

import lean_klone
from lean_klone.client import ClientApiError, CompileServerClient, WorkClient
from lean_klone.http_api import CompileHttpServer, write_ready_metadata
from lean_klone.packs import extract_archive_portable
from lean_klone.server import ServerConfig
from lean_klone.slurm import CapacityAdvice, advise_cluster_capacity
from lean_klone.store import TrustedBaseLayer
from lean_klone.validation import ValidationError

from tests.test_architecture_refactor import _make_fake_toolchain, _make_layer
from tests.test_server import FAKE_SERVER_LSP


def _collect_imports(py_path: Path) -> tuple[set[str], set[str]]:
    """Return `(external_root_modules, internal_submodules)` imported by `py_path`."""
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    external: set[str] = set()
    internal: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".", 1)[0]
                if root == "lean_klone":
                    sub = alias.name.split(".", 1)[1].split(".", 1)[0] if "." in alias.name else ""
                    if sub:
                        internal.add(sub)
                else:
                    external.add(alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.level > 0:
                if node.module:
                    internal.add(node.module.split(".", 1)[0])
                else:
                    for alias in node.names:
                        internal.add(alias.name)
            elif node.module:
                root = node.module.split(".", 1)[0]
                if root == "lean_klone":
                    parts = node.module.split(".")
                    if len(parts) > 1:
                        internal.add(parts[1])
                else:
                    external.add(node.module)
    return external, internal


class TestModuleBoundariesAndReExports(unittest.TestCase):
    def test_ast_stdlib_only_and_forbidden_dependencies(self) -> None:
        pkg_dir = Path(__file__).resolve().parent.parent / "src" / "lean_klone"
        py_files = sorted(pkg_dir.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 10)

        stdlib = sys.stdlib_module_names
        for py_path in py_files:
            ext, _ = _collect_imports(py_path)
            for mod in ext:
                root = mod.split(".", 1)[0]
                self.assertIn(
                    root,
                    stdlib,
                    f"{py_path.name} imports non-stdlib module {mod!r}",
                )

        # server.py MUST NOT import http.server, socketserver, http_api, or slurm.
        server_ext, server_int = _collect_imports(pkg_dir / "server.py")
        self.assertFalse(
            any(m == "http" or m.startswith("http.") or m == "socketserver" for m in server_ext),
            f"server.py must not import http/socketserver: {server_ext}",
        )
        self.assertNotIn("slurm", server_int)
        self.assertNotIn("http_api", server_int)

        # store.py MUST NOT import custodian, server, http_api, or lsp.
        _, store_int = _collect_imports(pkg_dir / "store.py")
        for forbidden in ("custodian", "server", "http_api", "lsp"):
            self.assertNotIn(forbidden, store_int)

        # client.py MUST NOT import server or http_api.
        _, client_int = _collect_imports(pkg_dir / "client.py")
        for forbidden in ("server", "http_api"):
            self.assertNotIn(forbidden, client_int)

        # lsp.py MUST NOT import http.server, socketserver, server, http_api, or slurm.
        lsp_ext, lsp_int = _collect_imports(pkg_dir / "lsp.py")
        self.assertFalse(any(m == "http" or m.startswith("http.") or m == "socketserver" for m in lsp_ext))
        for forbidden in ("server", "http_api", "slurm"):
            self.assertNotIn(forbidden, lsp_int)

    def test_server_module_has_no_http_or_slurm_compat_shims(self) -> None:
        import lean_klone.server as server_mod

        for removed in (
            "CompileHttpServer",
            "write_ready_metadata",
            "CapacityAdvice",
            "advise_cluster_capacity",
            "_WorkspaceRecord",
            "_UpstreamMaterializer",
            "_TraceRecorder",
            "_publish_package_build_artifacts",
        ):
            self.assertFalse(hasattr(server_mod, removed), f"legacy shim {removed!r} should not live on server.py")

        self.assertIs(lean_klone.CompileHttpServer, CompileHttpServer)
        self.assertIs(lean_klone.write_ready_metadata, write_ready_metadata)
        self.assertIs(lean_klone.CapacityAdvice, CapacityAdvice)
        self.assertIs(lean_klone.advise_cluster_capacity, advise_cluster_capacity)
        self.assertIs(lean_klone.extract_archive_portable, extract_archive_portable)


class TestManifestDeltaSyncFastPath(unittest.TestCase):
    def _make_server(self, root: Path, *, allow_overlay: bool = False) -> tuple[CompileHttpServer, threading.Thread, Path, Path, Path]:
        tc = _make_fake_toolchain(root / "tc")
        base_dir = _make_layer(root / "layers" / "base")
        fake_lsp = root / "fake_lsp.py"
        fake_lsp.write_text(FAKE_SERVER_LSP, encoding="utf-8")
        lsp_log = root / "lsp.log"
        sock = root / "srv" / "server.sock"
        trace_jsonl = root / "srv" / "trace.jsonl"
        cfg = ServerConfig(
            work_root=root / "srv",
            socket_path=sock,
            layers=(
                TrustedBaseLayer(
                    name="base",
                    toolchain="v4.36.0",
                    path=base_dir,
                    allow_metadata_overlay=allow_overlay,
                ),
            ),
            toolchains={"v4.36.0": tc},
            isolated=False,
            lsp_server_argv=(sys.executable, str(fake_lsp), str(lsp_log)),
            build_slots=1,
            max_lsp_sessions=2,
            trace_jsonl=trace_jsonl,
        )
        srv = CompileHttpServer(cfg)
        t = threading.Thread(target=srv.serve_forever, daemon=True)
        t.start()
        return srv, t, sock, base_dir, lsp_log

    def _seed_project(self, proj: Path, base_dir: Path) -> None:
        proj.mkdir(parents=True, exist_ok=True)
        for meta in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            (proj / meta).write_bytes((base_dir / meta).read_bytes())
        (proj / "A.lean").write_text("def a := 1\n", encoding="utf-8")
        (proj / "B.lean").write_text("def b := 2\n", encoding="utf-8")
        (proj / "C.lean").write_text("def c := 3\n", encoding="utf-8")

    def test_warm_edit_and_delete_use_delta_purge_oleans_and_close_lsp(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            srv, t, sock, base_dir, lsp_log = self._make_server(root)
            try:
                proj = root / "proj"
                self._seed_project(proj, base_dir)
                cli = CompileServerClient(socket_path=sock)

                # Initial sync uses full manifest.
                r1 = cli.sync("ws-delta", proj, toolchain="v4.36.0", base_layer="base")
                self.assertTrue(r1["applied"])
                self.assertFalse(r1["delta_applied"])

                # Warm LSP on A.lean and B.lean, and plant fake .olean artifacts for B.lean.
                chk = cli.check("ws-delta", ["A.lean", "B.lean"])
                self.assertTrue(chk["ok"])
                ws_dir = root / "srv" / "workspaces" / "ws-delta"
                olean_b = ws_dir / ".lake" / "build" / "lib" / "lean" / "B.olean"
                olean_priv_b = ws_dir / ".lake" / "build" / "lib" / "lean" / "B.olean.private"
                ir_b = ws_dir / ".lake" / "build" / "ir" / "B.c"
                olean_b.parent.mkdir(parents=True, exist_ok=True)
                ir_b.parent.mkdir(parents=True, exist_ok=True)
                olean_b.write_bytes(b"olean")
                olean_priv_b.write_bytes(b"priv")
                ir_b.write_bytes(b"ir")

                # Intercept client payloads to verify unchanged files are NOT resent!
                seen_payloads: list[dict] = []
                orig_req = cli._request

                def _spy(method: str, path: str, payload=None, **kw):
                    if method == "POST" and path.endswith("/sync") and isinstance(payload, dict):
                        seen_payloads.append(dict(payload))
                    return orig_req(method, path, payload, **kw)

                cli._request = _spy  # type: ignore[method-assign]

                # 1-file edit -> delta fast-path!
                (proj / "A.lean").write_text("def a := 42\n", encoding="utf-8")
                r2 = cli.sync("ws-delta", proj, toolchain="v4.36.0", base_layer="base")
                self.assertTrue(r2["applied"])
                self.assertTrue(r2["delta_applied"])
                self.assertEqual(r2["written"], ["A.lean"])
                self.assertEqual((ws_dir / "A.lean").read_text(encoding="utf-8"), "def a := 42\n")
                self.assertTrue(seen_payloads)
                for p in seen_payloads:
                    self.assertNotIn("manifest", p)
                    self.assertEqual(p["base_manifest_sha256"], r1["manifest_sha256"])
                    self.assertEqual(list(p["delta_manifest"].keys()), ["A.lean"])
                    self.assertEqual(p["deleted_files"], [])

                # 1-file delete -> delta fast-path purges artifacts AND closes LSP doc!
                seen_payloads.clear()
                (proj / "B.lean").unlink()
                r3 = cli.sync("ws-delta", proj, toolchain="v4.36.0", base_layer="base")
                self.assertTrue(r3["applied"])
                self.assertTrue(r3["delta_applied"])
                self.assertEqual(r3["deleted"], ["B.lean"])
                self.assertFalse((ws_dir / "B.lean").exists())
                self.assertFalse(olean_b.exists())
                self.assertFalse(olean_priv_b.exists())
                self.assertFalse(ir_b.exists())
                self.assertIn(".lake/build/lib/lean/B.olean", r3["purged_artifacts"])
                self.assertEqual(seen_payloads[0]["deleted_files"], ["B.lean"])
                self.assertEqual(seen_payloads[0]["delta_manifest"], {})

                # Verify LSP received didClose and didChangeWatchedFiles (deleted) for B.lean after disk delete.
                lsp_events = [json.loads(line) for line in lsp_log.read_text(encoding="utf-8").splitlines() if line.strip()]
                self.assertTrue(
                    any(e.get("op") == "close" and e.get("uri", "").endswith("/B.lean") for e in lsp_events),
                    f"expected didClose for B.lean in {lsp_events}",
                )
                self.assertTrue(
                    any(
                        e.get("op") == "watched"
                        and any(c.get("name") == "B.lean" and c.get("type") == 3 and c.get("exists") is False for c in e.get("checks", []))
                        for e in lsp_events
                    ),
                    f"expected didChangeWatchedFiles(deleted, exists=False) for B.lean in {lsp_events}",
                )
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_stale_base_returns_409_and_client_falls_back_to_full_manifest(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            srv, t, sock, base_dir, _ = self._make_server(root)
            try:
                proj = root / "proj"
                self._seed_project(proj, base_dir)
                cli1 = CompileServerClient(socket_path=sock)
                cli2 = CompileServerClient(socket_path=sock)

                r1 = cli1.sync("ws-stale", proj, toolchain="v4.36.0", base_layer="base")
                self.assertTrue(r1["applied"])

                # Raw API with bogus base_manifest_sha256 returns 409 manifest_base_mismatch.
                with self.assertRaises(ClientApiError) as raw_err:
                    cli1._request(
                        "POST",
                        "/v1/workspaces/ws-stale/sync",
                        {
                            "toolchain": "v4.36.0",
                            "base_layer": "base",
                            "base_manifest_sha256": "0" * 64,
                            "delta_manifest": {},
                            "deleted_files": [],
                        },
                    )
                self.assertEqual(raw_err.exception.status, 409)
                self.assertEqual(raw_err.exception.code, "manifest_base_mismatch")
                self.assertTrue(raw_err.exception.retryable)
                self.assertEqual(raw_err.exception.details["expected_manifest_sha256"], "0" * 64)
                self.assertEqual(raw_err.exception.details["actual_manifest_sha256"], r1["manifest_sha256"])

                # Raw API against non-existent workspace also returns 409 manifest_base_mismatch.
                with self.assertRaises(ClientApiError) as missing_err:
                    cli1._request(
                        "POST",
                        "/v1/workspaces/ws-does-not-exist/sync",
                        {
                            "toolchain": "v4.36.0",
                            "base_layer": "base",
                            "base_manifest_sha256": "a" * 64,
                            "delta_manifest": {},
                            "deleted_files": [],
                        },
                    )
                self.assertEqual(missing_err.exception.status, 409)
                self.assertEqual(missing_err.exception.code, "manifest_base_mismatch")

                # Concurrent modification by cli2 makes cli1's cached base stale.
                (proj / "C.lean").write_text("def c := 99\n", encoding="utf-8")
                cli2.sync("ws-stale", proj, toolchain="v4.36.0", base_layer="base")

                # cli1 edits A.lean: attempts delta, hits 409, transparently falls back to full sync!
                (proj / "A.lean").write_text("def a := 100\n", encoding="utf-8")
                r_fallback = cli1.sync("ws-stale", proj, toolchain="v4.36.0", base_layer="base")
                self.assertTrue(r_fallback["applied"])
                self.assertFalse(r_fallback["delta_applied"])
                ws_dir = root / "srv" / "workspaces" / "ws-stale"
                self.assertEqual((ws_dir / "A.lean").read_text(encoding="utf-8"), "def a := 100\n")

                # Subsequent edit by cli1 is back on the delta fast-path!
                (proj / "A.lean").write_text("def a := 101\n", encoding="utf-8")
                r_next = cli1.sync("ws-stale", proj, toolchain="v4.36.0", base_layer="base")
                self.assertTrue(r_next["applied"])
                self.assertTrue(r_next["delta_applied"])
            finally:
                srv.close()
                t.join(timeout=5.0)

    def test_delta_rejects_protected_metadata_and_non_hermetic_overlay_before_write(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            srv, t, sock, base_dir, _ = self._make_server(root, allow_overlay=True)
            try:
                proj = root / "proj"
                self._seed_project(proj, base_dir)
                cli = CompileServerClient(socket_path=sock)
                ws_dir = root / "srv" / "workspaces" / "ws-guard"

                r1 = cli.sync("ws-guard", proj, toolchain="v4.36.0", base_layer="base", allow_metadata_overlay=True)
                self.assertTrue(r1["applied"])

                # 1. Delta mutating protected lean-toolchain is rejected with 409 before disk write.
                (proj / "lean-toolchain").write_text("leanprover/lean4:v4.99.0\n", encoding="utf-8")
                with self.assertRaises(ClientApiError) as tc_err:
                    cli.sync("ws-guard", proj, toolchain="v4.36.0", base_layer="base", allow_metadata_overlay=True)
                self.assertEqual(tc_err.exception.status, 409)
                self.assertEqual(tc_err.exception.code, "metadata_change_requires_layer_rebuild")
                self.assertEqual((ws_dir / "lean-toolchain").read_text(encoding="utf-8").strip(), "leanprover/lean4:v4.36.0")
                (proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")

                # 2. Delta trying to delete lean-toolchain is rejected with 409.
                with self.assertRaises(ClientApiError) as del_tc_err:
                    cli._request(
                        "POST",
                        "/v1/workspaces/ws-guard/sync",
                        {
                            "toolchain": "v4.36.0",
                            "base_layer": "base",
                            "base_manifest_sha256": r1["manifest_sha256"],
                            "delta_manifest": {},
                            "deleted_files": ["lean-toolchain"],
                            "allow_metadata_overlay": True,
                        },
                    )
                self.assertEqual(del_tc_err.exception.status, 409)
                self.assertEqual(del_tc_err.exception.code, "metadata_change_requires_layer_rebuild")

                # 3. Delta introducing non-hermetic ../ path dep in lakefile.toml is rejected BEFORE disk write.
                orig_toml = (ws_dir / "lakefile.toml").read_text(encoding="utf-8")
                (proj / "lakefile.toml").write_text(
                    'name = "Bad"\n[[require]]\nname = "esc"\npath = "../outside"\n',
                    encoding="utf-8",
                )
                with self.assertRaises(ClientApiError) as herm_err:
                    cli.sync("ws-guard", proj, toolchain="v4.36.0", base_layer="base", allow_metadata_overlay=True)
                self.assertEqual(herm_err.exception.status, 400)
                self.assertEqual(herm_err.exception.code, "non_hermetic_path_dependency")
                self.assertEqual((ws_dir / "lakefile.toml").read_text(encoding="utf-8"), orig_toml)

                # 4. Ambiguous request (path in both delta_manifest and deleted_files) rejected with 400.
                with self.assertRaises(ClientApiError) as amb_err:
                    cli._request(
                        "POST",
                        "/v1/workspaces/ws-guard/sync",
                        {
                            "toolchain": "v4.36.0",
                            "base_layer": "base",
                            "base_manifest_sha256": r1["manifest_sha256"],
                            "delta_manifest": {"A.lean": "1" * 64},
                            "deleted_files": ["A.lean"],
                        },
                    )
                self.assertEqual(amb_err.exception.status, 400)
                self.assertEqual(amb_err.exception.code, "invalid_request")

                # 5. WorkClient works smoothly across delta edits.
                (proj / "lakefile.toml").write_text(orig_toml, encoding="utf-8")
                work = WorkClient.discover(cli, project_dir=proj, workspace_id="ws-work")
                w1 = work.sync()
                self.assertFalse(w1["delta_applied"])
                (proj / "A.lean").write_text("def a := 777\n", encoding="utf-8")
                w2 = work.sync()
                self.assertTrue(w2["delta_applied"])
                chk = work.check(["A.lean"], auto_sync=False)
                self.assertTrue(chk["ok"])

                # 6. Cross-process short-lived CLI clients persist delta state via stat cache!
                stat_cache = root / "cli-stat-cache.json"
                cli_proc1 = CompileServerClient(socket_path=sock)
                p1 = cli_proc1.sync("ws-cli-delta", proj, toolchain="v4.36.0", base_layer="base", stat_cache_path=stat_cache)
                self.assertFalse(p1["delta_applied"])

                (proj / "A.lean").write_text("def a := 888\n", encoding="utf-8")
                cli_proc2 = CompileServerClient(socket_path=sock)
                p2 = cli_proc2.sync("ws-cli-delta", proj, toolchain="v4.36.0", base_layer="base", stat_cache_path=stat_cache)
                self.assertTrue(p2["delta_applied"])
                self.assertEqual(p2["written"], ["A.lean"])

                # Delete workspace on server -> fresh CLI client transparently recovers from 409 mismatch!
                cli_proc2.delete_workspace("ws-cli-delta")
                (proj / "A.lean").write_text("def a := 999\n", encoding="utf-8")
                cli_proc3 = CompileServerClient(socket_path=sock)
                p3 = cli_proc3.sync("ws-cli-delta", proj, toolchain="v4.36.0", base_layer="base", stat_cache_path=stat_cache)
                self.assertFalse(p3["delta_applied"])

                (proj / "A.lean").write_text("def a := 1000\n", encoding="utf-8")
                cli_proc4 = CompileServerClient(socket_path=sock)
                p4 = cli_proc4.sync("ws-cli-delta", proj, toolchain="v4.36.0", base_layer="base", stat_cache_path=stat_cache)
                self.assertTrue(p4["delta_applied"])
                self.assertEqual(p4["written"], ["A.lean"])
            finally:
                srv.close()
                t.join(timeout=5.0)


class TestPortableArchiveExtract(unittest.TestCase):
    def _write_tar(self, path: Path, entries: list[tuple[str, bytes | None, str | None]], *, mode: str = "w") -> None:
        with tarfile.open(path, mode) as tf:
            for name, content, sym_target in entries:
                info = tarfile.TarInfo(name=name)
                if sym_target is not None:
                    info.type = tarfile.SYMTYPE
                    info.linkname = sym_target
                    tf.addfile(info)
                else:
                    data = content or b""
                    info.size = len(data)
                    tf.addfile(info, io.BytesIO(data))

    def test_extract_archive_portable_tar_gz_and_strip_components(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tar_path = root / "sample.tar"
            tgz_path = root / "sample.tar.gz"
            entries = [
                ("top/sub/hello.txt", b"hello-world\n", None),
                ("top/sub/link.txt", None, "hello.txt"),
            ]
            self._write_tar(tar_path, entries, mode="w")
            self._write_tar(tgz_path, entries, mode="w:gz")

            d1 = extract_archive_portable(tar_path, root / "out1")
            self.assertEqual((d1 / "top/sub/hello.txt").read_text(encoding="utf-8"), "hello-world\n")
            self.assertTrue((d1 / "top/sub/link.txt").is_symlink())

            d2 = extract_archive_portable(tgz_path, root / "out2", strip_components=1)
            self.assertEqual((d2 / "sub/hello.txt").read_text(encoding="utf-8"), "hello-world\n")

    def test_extract_archive_portable_rejects_traversal_and_unsafe_links(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bad_dotdot = root / "dotdot.tar"
            self._write_tar(bad_dotdot, [("../escape.txt", b"boom", None)])
            with self.assertRaises(ValidationError):
                extract_archive_portable(bad_dotdot, root / "d1")
            self.assertFalse((root / "escape.txt").exists())

            bad_abs = root / "abs.tar"
            self._write_tar(bad_abs, [("/tmp/abs-escape.txt", b"boom", None)])
            with self.assertRaises(ValidationError):
                extract_archive_portable(bad_abs, root / "d2")

            bad_sym = root / "sym.tar"
            self._write_tar(bad_sym, [("sub/evil", None, "../../../etc/passwd")])
            with self.assertRaises(ValidationError):
                extract_archive_portable(bad_sym, root / "d3")

            bad_ext = root / "archive.zip"
            bad_ext.write_bytes(b"PK")
            with self.assertRaises(ValidationError):
                extract_archive_portable(bad_ext, root / "d4")

    def test_extract_archive_portable_zstd_pipeline_with_mock_and_traversal_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            # Build a gzip-compressed tar and a mock `zstd` binary that decompresses via Python gzip,
            # guaranteeing we exercise the exact `zstd -dc | tar -xf -` pipeline regardless of host zstd!
            fake_bin = root / "bin"
            fake_bin.mkdir()
            mock_zstd = fake_bin / "zstd"
            mock_zstd.write_text(
                f"#!{sys.executable}\n"
                "import gzip, sys\n"
                "if len(sys.argv) != 3 or sys.argv[1] != '-dc':\n"
                "    sys.stderr.write('bad zstd args\\n')\n"
                "    sys.exit(2)\n"
                "with gzip.open(sys.argv[2], 'rb') as f:\n"
                "    sys.stdout.buffer.write(f.read())\n",
                encoding="utf-8",
            )
            os.chmod(mock_zstd, stat.S_IRWXU)

            good_zst = root / "layer.tar.zst"
            raw_tar = io.BytesIO()
            with tarfile.open(fileobj=raw_tar, mode="w") as tf:
                info = tarfile.TarInfo("pkg/A.lean")
                data = b"def ok := 1\n"
                info.size = len(data)
                tf.addfile(info, io.BytesIO(data))
            good_zst.write_bytes(gzip.compress(raw_tar.getvalue()))

            bad_zst = root / "evil.tar.zst"
            bad_raw_tar = io.BytesIO()
            with tarfile.open(fileobj=bad_raw_tar, mode="w") as tf:
                info = tarfile.TarInfo("../evil.txt")
                data = b"pwned\n"
                info.size = len(data)
                tf.addfile(info, io.BytesIO(data))
            bad_zst.write_bytes(gzip.compress(bad_raw_tar.getvalue()))

            old_path = os.environ.get("PATH", "")
            os.environ["PATH"] = f"{fake_bin}:{old_path}"
            try:
                out_dir = extract_archive_portable(good_zst, root / "zst-out", strip_components=1)
                self.assertEqual((out_dir / "A.lean").read_text(encoding="utf-8"), "def ok := 1\n")

                with self.assertRaises(ValidationError):
                    extract_archive_portable(bad_zst, root / "zst-bad")
                self.assertFalse((root / "evil.txt").exists())
            finally:
                os.environ["PATH"] = old_path

            # If real zstd is installed on this host, verify real zstd compression/extraction too.
            if shutil.which("zstd"):
                real_tar = root / "real.tar"
                self._write_tar(real_tar, [("real/Hello.lean", b"def hi := 2\n", None)])
                real_zst = root / "real.tar.zst"
                import subprocess
                subprocess.run(["zstd", "-q", "-f", str(real_tar), "-o", str(real_zst)], check=True)
                out_real = extract_archive_portable(real_zst, root / "real-out", strip_components=1)
                self.assertEqual((out_real / "Hello.lean").read_text(encoding="utf-8"), "def hi := 2\n")


if __name__ == "__main__":
    unittest.main()
