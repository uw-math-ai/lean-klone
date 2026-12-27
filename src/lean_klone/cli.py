"""Unified zero-dependency CLI for `lean-klone`."""

from __future__ import annotations

import argparse
import json
import shutil
import sys
import tomllib
from pathlib import Path
from typing import Any, Sequence

from . import __version__
from .cli_work import _add_conn_args, _make_client, register_work_subcommands
from .client import (
    ClientApiError,
    CompileServerClient,
    find_project_root,
    read_toolchain_tag,
    resolve_connection_args,
)
from .config import KloneConfig, load_config
from .hashing import DEFAULT_EXCLUDES, content_sha, layered_content_sha
from .http_api import CompileHttpServer
from .packs import (
    compose_layered_workspace,
    load_repo_pins,
    normalize_pack_archive,
    normalize_pack_tree,
    read_manifest_package_pins,
    verify_base_layer_tar,
    verify_pack_tar,
)
from .proxy import RolloverProxyServer
from .rust_backend import (
    DEFAULT_BACKEND,
    VALID_BACKENDS,
    VALID_SANDBOX_MODES,
    build_rust_serve_argv_from_namespace,
    exec_rust_daemon,
    resolve_backend,
    run_rust_daemon,
)
from .server import ServerConfig
from .slurm import JOB_KINDS, advise_cluster_capacity, render_job_script
from .store import LazyLayerSpec, TrustedBaseLayer
from .validation import ValidationError, is_login_node, require_compute_node


def _print_json(data: Any) -> None:
    print(json.dumps(data, indent=2, ensure_ascii=False))


def _cmd_config_show(args: argparse.Namespace) -> int:
    _print_json(load_config(args.config).to_dict())
    return 0


def _cmd_doctor(args: argparse.Namespace) -> int:
    cfg = load_config(args.config)
    checks: list[dict[str, Any]] = []

    def add(name: str, ok: bool, detail: str, severity: str = "info") -> None:
        checks.append({"check": name, "ok": ok, "severity": severity, "detail": detail})

    add("python_version", sys.version_info >= (3, 11), f"{sys.version_info.major}.{sys.version_info.minor}.{sys.version_info.micro}", "error")
    login = is_login_node()
    add("compute_node", not login, "running on login node (avoid heavy builds/tars here)" if login else "not a Klone login node", "warning")
    for tool in ("apptainer", "flock", "tar", "zstd", "taskset", "sbatch", "squeue"):
        found = shutil.which(tool)
        add(f"bin:{tool}", found is not None, found or "not on PATH", "warning")
    add("container_image", cfg.lab.container_image.is_file(), str(cfg.lab.container_image), "error")
    add("asset_root", cfg.lab.asset_root.is_dir(), str(cfg.lab.asset_root), "warning")
    add("project_root", cfg.project.root.is_dir(), str(cfg.project.root), "warning")
    add("scratch_parent", cfg.scratch.node_root.parent.is_dir(), str(cfg.scratch.node_root), "warning")
    map_count_path = Path("/proc/sys/vm/max_map_count")
    if map_count_path.is_file():
        try:
            mc = int(map_count_path.read_text(encoding="utf-8").strip())
            add("vm_max_map_count", mc >= 262144, f"{mc} (Lean mmaps each imported .olean*; <262144 can hit ENOMEM on very large corpora)", "warning")
        except (OSError, ValueError):
            pass
    if cfg.repos_path.is_file():
        pins = load_repo_pins(cfg.repos_path)
        add("repos_file", True, f"{cfg.repos_path} ({len(pins)} repos)", "info")
    else:
        add("repos_file", False, f"not found: {cfg.repos_path}", "warning")

    report = {"version": __version__, "ok": all(c["ok"] or c["severity"] != "error" for c in checks), "checks": checks}
    _print_json(report)
    return 0 if report["ok"] else 1


def _cmd_hash(args: argparse.Namespace) -> int:
    if not 1 <= args.length <= 64:
        raise ValidationError(f"--length must be between 1 and 64, got {args.length}")
    excludes = tuple(DEFAULT_EXCLUDES) + tuple(args.exclude or ())
    if args.extra:
        layers: list[tuple[str, Path, tuple[str, ...]]] = [("base", Path(args.path), excludes)]
        for spec in args.extra:
            if not spec or not spec.strip():
                raise ValidationError("--extra value cannot be empty")
            if "=" in spec:
                name, path_str = spec.split("=", 1)
                if not name.strip() or not path_str.strip():
                    raise ValidationError(f"invalid --extra {spec!r}; expected LABEL=PATH with non-empty label and path")
            else:
                path_str = spec
                name = Path(path_str).name
            layers.append((name, Path(path_str), DEFAULT_EXCLUDES))
        digest = layered_content_sha(layers, length=args.length)
    else:
        digest = content_sha(Path(args.path), excludes=excludes, length=args.length)
    print(digest)
    return 0


def _cmd_pack_verify(args: argparse.Namespace) -> int:
    if bool(args.repos_file) != bool(args.repo):
        raise ValidationError("--repos-file and --repo must be passed together")
    pin = None
    if args.repos_file and args.repo:
        pins = load_repo_pins(args.repos_file)
        if args.repo not in pins:
            raise ValidationError(f"unknown repo {args.repo!r} in {args.repos_file}")
        pin = pins[args.repo]
    report = verify_pack_tar(
        args.archive,
        pin=pin,
        require_receipt=not args.no_receipt,
        check_sha256=args.check_sha256,
        require_mathlib=args.require_mathlib,
        allow_missing_artifacts=args.allow_missing_artifacts,
        allow_non_relocatable_traces=args.allow_non_relocatable_traces,
    )
    _print_json(report.to_dict())
    return 0 if report.ok else 1


def _cmd_pack_normalize(args: argparse.Namespace) -> int:
    target = Path(args.path)
    if not target.exists():
        raise FileNotFoundError(f"path does not exist: {target}")
    if target.is_dir():
        if args.output is not None:
            raise ValidationError("--output is only supported for archive inputs, not directories")
        res = normalize_pack_tree(
            target,
            strip_setup_json=not args.keep_setup_json,
            rewrite_roots=tuple(args.source_roots or ()),
            trace_policy=args.trace_policy,
            dry_run=args.dry_run,
        )
    else:
        res = normalize_pack_archive(
            target,
            args.output,
            strip_setup_json=not args.keep_setup_json,
            rewrite_roots=tuple(args.source_roots or ()),
            trace_policy=args.trace_policy,
            dry_run=args.dry_run,
            update_receipt=args.update_receipt,
        )
    if args.json:
        _print_json(res.to_dict())
        return 0 if res.ok else 1
    mode = "dry-run " if res.dry_run else ""
    status = "OK" if res.ok else "FAILED"
    print(
        f"{status}: {mode}normalize {res.target} "
        f"(removed_setup_json={len(res.removed_setup_json)} "
        f"rewritten_traces={len(res.rewritten_traces)} "
        f"removed_traces={len(res.removed_traces)} "
        f"remaining_violations={len(res.remaining_violations)})"
    )
    for item in res.remaining_violations:
        print(f"  violation: {item}")
    for err in res.verification_errors:
        print(f"  verification: {err}")
    return 0 if res.ok else 1


def _cmd_pack_list(args: argparse.Namespace) -> int:
    cfg = load_config(args.config)
    toolchains = sorted(p.name for p in cfg.toolchain_packs_dir.glob("toolchain-*.tar")) if cfg.toolchain_packs_dir.is_dir() else []
    repos = sorted(p.name for p in cfg.repo_packs_dir.glob("*.tar")) if cfg.repo_packs_dir.is_dir() else []
    _print_json(
        {
            "asset_root": str(cfg.lab.asset_root),
            "toolchain_packs_dir": str(cfg.toolchain_packs_dir),
            "toolchains": toolchains,
            "repo_packs_dir": str(cfg.repo_packs_dir),
            "repos": repos,
        }
    )
    return 0


def _cmd_job_render(args: argparse.Namespace) -> int:
    if args.base_layer and args.kind != "compile-server":
        raise ValidationError("--base-layer is only supported for 'compile-server' jobs")
    if args.pointer_file and args.kind != "compile-server":
        raise ValidationError("--pointer-file is only supported for 'compile-server' jobs")
    if (args.backend != DEFAULT_BACKEND or args.rust_bin is not None) and args.kind != "compile-server":
        raise ValidationError("--backend and --rust-bin are only supported for 'compile-server' jobs")
    cfg: KloneConfig = load_config(args.config)
    script = render_job_script(
        args.kind,
        cfg,
        profile_name=args.profile,
        repo=args.repo,
        toolchain=args.toolchain,
        pack_name=args.pack_name,
        base_layer=args.base_layer,
        shell_dir=args.shell_dir,
        use_ckpt=args.ckpt,
        pointer_file=args.pointer_file,
        backend=args.backend,
        rust_bin=args.rust_bin,
    )
    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(script, encoding="utf-8")
        out_path.chmod(0o755)
        print(f"Wrote {out_path}")
    else:
        sys.stdout.write(script)
    return 0


def _cmd_layer_verify(args: argparse.Namespace) -> int:
    report = verify_base_layer_tar(
        args.archive,
        require_receipt=not args.no_receipt,
        check_sha256=args.check_sha256,
        allow_missing_artifacts=args.allow_missing_artifacts,
        allow_non_relocatable_traces=args.allow_non_relocatable_traces,
    )
    _print_json(report.to_dict())
    return 0 if report.ok else 1


def _cmd_layer_compose(args: argparse.Namespace) -> int:
    ws = compose_layered_workspace(
        args.base_dir,
        args.project_dir,
        args.destination,
        strict_manifest=not args.allow_extra_deps,
        private_lake=args.private_lake,
        exclude=tuple(args.exclude or ()),
        source_mirror_root=args.mirror_root,
        source_mirror_key=args.mirror_key,
        source_mode=args.source_mode,
    )
    _print_json(ws.to_dict())
    return 0


def _parse_toolchain_binding(raw: str) -> tuple[str, Path]:
    if "=" not in raw:
        raise ValidationError(f"--toolchain must be TAG=/path/to/lean_home, got {raw!r}")
    tag, path_str = raw.split("=", 1)
    return tag.strip(), Path(path_str.strip())


def _parse_layer_binding(raw: str) -> TrustedBaseLayer:
    if "=" not in raw or ":" not in raw.split("=", 1)[0]:
        raise ValidationError(f"--layer must be NAME:TOOLCHAIN=/path/to/layer, got {raw!r}")
    left, path_str = raw.split("=", 1)
    name, toolchain = left.split(":", 1)
    return TrustedBaseLayer(name=name.strip(), toolchain=toolchain.strip(), path=Path(path_str.strip()))


def _parse_lazy_layer_binding(raw: str) -> LazyLayerSpec:
    if "=" not in raw or ":" not in raw.split("=", 1)[0]:
        raise ValidationError(f"--lazy-layer must be NAME:TOOLCHAIN=/path/to/archive.tar, got {raw!r}")
    left, path_str = raw.split("=", 1)
    name, toolchain = left.split(":", 1)
    return LazyLayerSpec(name=name.strip(), toolchain=toolchain.strip(), archive_path=Path(path_str.strip()))


def _cmd_server_run(args: argparse.Namespace) -> int:
    require_compute_node()
    backend = resolve_backend(args.backend)
    if backend == "rust":
        argv = build_rust_serve_argv_from_namespace(args)
        if args.ready_file is None and args.pointer_file is None:
            return exec_rust_daemon(argv)
        return run_rust_daemon(
            argv,
            work_root=args.work_root,
            socket_path=args.socket,
            host=args.host,
            port=args.port,
            token=args.token,
            token_file=args.token_file,
            ready_file=args.ready_file,
            pointer_file=args.pointer_file,
            job_id=args.job_id,
            walltime_s=args.walltime_s,
            mem_gb=args.mem_gb,
            toolchains=tuple(args.toolchain or ()),
            layers=tuple(args.layer or ()),
            base_layers=tuple(args.base_layer or ()),
        )

    if args.socket is None:
        raise ValidationError("--socket is required when using --backend python")
    if args.host is not None or args.port is not None:
        raise ValidationError(
            "--host/--port TCP binding is only supported with --backend rust; use --socket with --backend python"
        )
    if args.token is not None or args.token_file is not None:
        raise ValidationError(
            "--token/--token-file is only supported with --backend rust; --backend python uses 0700 Unix sockets"
        )
    if not args.toolchain:
        raise ValidationError("--toolchain TAG=PATH is required when using --backend python")

    toolchains = dict(_parse_toolchain_binding(item) for item in args.toolchain)
    raw_layers = tuple(args.base_layer or ()) + tuple(args.layer or ())
    layers = tuple(_parse_layer_binding(item) for item in raw_layers)
    lazy_layers = tuple(_parse_lazy_layer_binding(item) for item in (args.lazy_layer or ()))
    cfg = ServerConfig(
        work_root=args.work_root,
        socket_path=args.socket,
        layers=layers,
        toolchains=toolchains,
        inbox=args.inbox,
        isolated=args.isolated,
        ready_file=args.ready_file,
        pointer_file=args.pointer_file,
        job_id=args.job_id,
        walltime_s=args.walltime_s,
        mem_gb=args.mem_gb,
        lsp_cpus=args.lsp_cpus,
        build_slots=1 if args.build_slots is None else args.build_slots,
        build_cpus_per_slot=args.build_cpus_per_slot,
        max_lsp_sessions=2 if args.max_lsp_sessions is None else args.max_lsp_sessions,
        lsp_threads_per_session=args.lsp_threads_per_session,
        max_concurrent_checks=args.max_concurrent_checks,
        ephemeral_slots_per_layer=args.ephemeral_slots_per_layer,
        max_open_files=args.max_open_files,
        max_queued_builds=args.max_queued_builds,
        default_build_timeout_s=args.build_timeout,
        memory_soft_limit_pct=args.memory_soft_limit_pct,
        max_lsp_session_mem_pct=35 if args.max_lsp_session_mem_pct is None else args.max_lsp_session_mem_pct,
        max_lsp_session_mem_bytes=(
            args.max_session_mem_mb * 1024 * 1024 if args.max_session_mem_mb is not None else None
        ),
        min_scratch_free_bytes=int(args.min_scratch_free_gb * (1024**3)),
        idle_timeout_s=args.idle_timeout,
        workspace_ttl_s=1800.0 if args.workspace_ttl is None else args.workspace_ttl,
        lsp_idle_ttl_s=0.0 if args.lsp_idle_ttl is None else args.lsp_idle_ttl,
        file_idle_ttl_s=0.0 if args.file_idle_ttl is None else args.file_idle_ttl,
        lsp_max_memory_mb=args.lsp_max_memory_mb,
        lsp_max_heartbeats=args.lsp_max_heartbeats,
        lsp_dependency_build_mode=args.lsp_dependency_build_mode,
        max_pending_checks_per_workspace=args.max_pending_checks_per_workspace,
        ephemeral_cache_size=256 if args.ephemeral_cache_size is None else args.ephemeral_cache_size,
        auto_materialize_imports=args.auto_materialize_imports,
        materialize_timeout_s=args.materialize_timeout,
        lake_config_file=args.lake_config_file,
        trace_jsonl=args.trace_jsonl,
        trace_blob_dir=args.trace_blob_dir,
        metrics_jsonl=args.metrics_jsonl,
        metrics_interval_s=args.metrics_interval,
        toolchain_packs_dir=args.toolchain_packs_dir,
        max_ensure_mem_pct=args.max_ensure_mem_pct,
        min_ensure_scratch_free_bytes=int(args.min_ensure_scratch_free_gb * (1024**3)),
        lazy_layers=lazy_layers,
        max_lazy_layers=args.max_lazy_layers,
        sweep_dead_servers=args.sweep_dead_servers,
        blob_ttl_s=args.blob_ttl,
        max_blob_store_bytes=int(args.max_blob_store_gb * (1024**3)),
        max_promoted_layers=args.max_promoted_layers,
        promoted_layers_export_dir=args.promoted_layers_export_dir,
    )
    server = CompileHttpServer(cfg)
    server.serve_forever()
    return 0


def _cmd_server_advise(args: argparse.Namespace) -> int:
    srv_health = None
    srv_layers: list[dict[str, Any]] = []
    if args.socket is not None or args.url is not None:
        cli = _make_client(args)
        srv_health = cli.health()
        srv_layers = cli.layers()
    else:
        try:
            sock, url = resolve_connection_args()
            cli = CompileServerClient(socket_path=sock, url=url)
            srv_health = cli.health()
            srv_layers = cli.layers()
        except Exception:
            pass

    req_tc: str | None = args.toolchain
    req_pins: dict[str, str] | None = None
    if args.project is not None:
        proj = find_project_root(args.project)
        req_tc = req_tc or read_toolchain_tag(proj)
        req_pins = read_manifest_package_pins(proj)

    advice = advise_cluster_capacity(
        server_health=srv_health,
        server_layers=srv_layers,
        requested_toolchain=req_tc,
        requested_packages=req_pins,
        account=args.account,
        min_scratch_gb=args.min_scratch_gb,
        max_mem_pct=args.max_mem_pct,
    )
    if args.json:
        _print_json(advice.to_dict())
        return 0
    print(f"recommendation: {advice.recommendation}")
    print(f"reason:         {advice.reason}")
    if advice.server_health is not None:
        sh = advice.server_health
        free_gb = float(sh.get("scratch_free_bytes", 0)) / (1024**3)
        mem_gb = float(sh.get("memory_used_bytes", 0)) / (1024**3)
        print(
            f"server:         {sh.get('host')} job={sh.get('job_id')} "
            f"ram={mem_gb:.1f}GiB scratch_free={free_gb:.1f}GiB "
            f"ws={sh.get('workspaces')} lsp={sh.get('warm_lsp_sessions')}/{sh.get('max_lsp_sessions')} "
            f"builds={sh.get('active_builds')}/{sh.get('build_slots')}"
        )
    if advice.slurm_available:
        for p in advice.partitions:
            print(f"partition:      {p['partition']} nodes={p['nodes']} idle_cpus={p['cpus_idle']}/{p['cpus_total']}")
        if advice.account_jobs:
            aj = advice.account_jobs
            print(
                f"account {args.account}:  running={aj.get('running_jobs')} pending={aj.get('pending_jobs')} "
                f"labmate_cpus={aj.get('labmate_running_cpus')} labmate_pending={aj.get('labmate_pending_jobs')}"
            )
    if advice.suggested_commands:
        print("next:")
        for cmd in advice.suggested_commands:
            print(f"  {cmd}")
    return 0


def _cmd_server_drain(args: argparse.Namespace) -> int:
    _print_json(_make_client(args).drain())
    return 0


def _cmd_server_shutdown(args: argparse.Namespace) -> int:
    _print_json(_make_client(args).shutdown())
    return 0


def _cmd_server_proxy(args: argparse.Namespace) -> int:
    if args.listen_port is not None and is_login_node() and not args.allow_login_tcp:
        raise ValidationError(
            "refusing unauthenticated loopback TCP (--listen-port) on a shared login node: "
            "use --listen-socket <path> (0600 inside a 0700 directory) instead, "
            "or pass --allow-login-tcp explicitly for debugging"
        )
    proxy = RolloverProxyServer(
        pointer_file=args.pointer_file,
        listen_socket=args.listen_socket,
        listen_host=args.listen_host,
        listen_port=args.listen_port,
        ssh_target=args.ssh_target,
        poll_interval_s=args.poll_interval,
    )
    proxy.serve_forever()
    return 0


def _register_pack_subcommands(sub: Any) -> None:
    p_pack = sub.add_parser("pack", help="Verify, normalize, and list immutable Lean repo/toolchain packs.")
    pack_sub = p_pack.add_subparsers(dest="pack_cmd", required=True)
    p_pv = pack_sub.add_parser("verify", help="Verify pack tar structure (.trace, .lake/packages/*/.git) & receipt.")
    p_pv.add_argument("archive", type=Path)
    p_pv.add_argument("--repos-file", type=Path)
    p_pv.add_argument("--repo")
    p_pv.add_argument("--no-receipt", action="store_true")
    p_pv.add_argument("--check-sha256", action="store_true")
    p_pv.add_argument("--allow-missing-artifacts", action="store_true", help="Downgrade trace-without-.olean errors to warnings.")
    p_pv.add_argument("--allow-non-relocatable-traces", action="store_true", help="Downgrade embedded host/scratch build paths in .trace files to warnings.")
    ml_group = p_pv.add_mutually_exclusive_group()
    ml_group.add_argument("--require-mathlib", dest="require_mathlib", action="store_true", default=None)
    ml_group.add_argument("--no-require-mathlib", dest="require_mathlib", action="store_false")
    p_pv.set_defaults(func=_cmd_pack_verify)

    p_pn = pack_sub.add_parser("normalize", help="Strip ephemeral setup.json and normalize non-relocatable Lake traces in a directory or archive.")
    p_pn.add_argument("path", type=Path, help="Unpacked pack directory or archive (.tar, .tar.zst, .tar.gz).")
    p_pn.add_argument("--output", type=Path, help="Output archive path (default: update archive in place).")
    p_pn.add_argument("--source-root", action="append", default=[], dest="source_roots", metavar="PATH", help="Host build root prefix to relativize in JSON .trace files (repeatable).")
    p_pn.add_argument("--trace-policy", choices=("relativize-or-strip", "strip", "relativize-only"), default="relativize-or-strip", help="Policy for non-relocatable .trace files (default: relativize-or-strip).")
    p_pn.add_argument("--keep-setup-json", action="store_true", help="Keep .lake/**/*.setup.json files instead of removing them.")
    p_pn.add_argument("--dry-run", action="store_true", help="Report planned changes without modifying files.")
    p_pn.add_argument("--update-receipt", action="store_true", default=None, help="Refresh sibling .tar.ok receipt (enabled by default for in-place archive normalization).")
    p_pn.add_argument("--json", action="store_true", help="Emit structured JSON output.")
    p_pn.set_defaults(func=_cmd_pack_normalize)

    p_pl = pack_sub.add_parser("list", help="List available toolchain and repo packs in your asset root.")
    p_pl.add_argument("--config", type=Path)
    p_pl.set_defaults(func=_cmd_pack_list)


def _register_layer_subcommands(sub: Any) -> None:
    p_layer = sub.add_parser("layer", help="Verify shared base dependency layers and compose layered workspaces.")
    layer_sub = p_layer.add_subparsers(dest="layer_cmd", required=True)
    p_lv = layer_sub.add_parser("verify", help="Verify an immutable base dependency layer tarball and receipt.")
    p_lv.add_argument("archive", type=Path)
    p_lv.add_argument("--no-receipt", action="store_true")
    p_lv.add_argument("--check-sha256", action="store_true")
    p_lv.add_argument("--allow-missing-artifacts", action="store_true", help="Downgrade trace-without-.olean errors to warnings.")
    p_lv.add_argument("--allow-non-relocatable-traces", action="store_true", help="Downgrade embedded host/scratch build paths in .trace files to warnings.")
    p_lv.set_defaults(func=_cmd_layer_verify)

    p_lc2 = layer_sub.add_parser("compose", help="Compose a shared base layer with a thin project checkout on /scr.")
    p_lc2.add_argument("base_dir", type=Path)
    p_lc2.add_argument("project_dir", type=Path)
    p_lc2.add_argument("destination", type=Path)
    p_lc2.add_argument("--allow-extra-deps", action="store_true")
    p_lc2.add_argument("--private-lake", action="store_true")
    p_lc2.add_argument("--exclude", action="append", metavar="REL", help="Project-relative path to skip when copying (repeatable).")
    p_lc2.add_argument("--mirror-root", type=Path, help="Node-local `/scr` directory to mirror `project_dir` once under flock (eliminates Lustre/GPFS contention).")
    p_lc2.add_argument("--mirror-key", help="Optional explicit cache key for `--mirror-root` (e.g. git commit SHA).")
    p_lc2.add_argument("--source-mode", choices=("copy", "reflink", "hardlink"), help="How to materialize project sources into the workspace (default: reflink when mirroring, copy otherwise).")
    p_lc2.set_defaults(func=_cmd_layer_compose)


def _add_server_run_args(p_srun: Any) -> None:
    p_srun.add_argument(
        "--backend",
        choices=VALID_BACKENDS,
        default=None,
        help="Server backend: 'python' (default burn-in fallback) or 'rust' (overrides LEAN_KLONE_BACKEND).",
    )
    p_srun.add_argument(
        "--rust-bin",
        type=Path,
        default=None,
        help="Path to the Rust `lean-server` binary (overrides LEAN_KLONE_RUST_BIN, <asset_root>/bin/lean-server, PATH).",
    )
    p_srun.add_argument("--work-root", type=Path, required=True)
    p_srun.add_argument("--socket", type=Path, default=None, help="Unix domain socket path (required for --backend python).")
    p_srun.add_argument("--host", default=None, help="TCP bind host (Rust backend only; omitted for Unix-socket-only mode).")
    p_srun.add_argument("--port", type=int, default=None, help="TCP bind port (Rust backend only).")
    p_srun.add_argument("--token", default=None, help="Bearer token for HTTP auth (Rust backend only).")
    p_srun.add_argument("--token-file", type=Path, default=None, help="Bearer token file path for HTTP auth (Rust backend only).")
    p_srun.add_argument("--toolchain", action="append", default=[], help="TAG=/path/to/lean_home (repeatable; required for --backend python).")
    p_srun.add_argument("--layer", action="append", default=[], help="NAME:TOOLCHAIN=/path/to/layer (or NAME=/path for --backend rust; repeatable).")
    p_srun.add_argument("--base-layer", action="append", default=[], help="Base project/layer spec (repeatable; alias for --layer).")
    p_srun.add_argument("--lazy-layer", action="append", default=[], help="NAME:TOOLCHAIN=/path/to/archive.tar (repeatable; unpacked on first use, Python backend).")
    p_srun.add_argument("--max-lazy-layers", type=int, help="Optional LRU cap on concurrently unpacked lazy layers on scratch (default: unlimited).")
    p_srun.add_argument("--sweep-dead-servers", action="store_true", help="At startup, remove dead sibling server dirs whose .server.lock is unheld and older than 60s.")
    p_srun.add_argument("--blob-ttl", type=float, default=0.0, help="Prune cached sync blobs older than this many seconds (0 disables).")
    p_srun.add_argument("--max-blob-store-gb", type=float, default=0.0, help="Cap on-disk sync blob store size in GiB, pruning oldest blobs first (0 disables).")
    p_srun.add_argument("--max-promoted-layers", type=int, help="Optional LRU cap on retained promoted layers on scratch (default: unlimited).")
    p_srun.add_argument("--promoted-layers-export-dir", type=Path, help="Optional shared directory for durable promoted-layer exports and auto-reload on boot.")
    p_srun.add_argument("--sandbox", choices=VALID_SANDBOX_MODES, default=None, help="Sandbox mode for --backend rust (defaults to 'inbox' when --inbox is set).")
    p_srun.add_argument("--inbox", type=Path, help="Path to `lean-klone/shell/inbox`.")
    p_srun.add_argument("--isolated", action="store_true", help="Run builds & LSP inside `inbox --isolated`.")
    p_srun.add_argument("--extra-ro-bind", action="append", type=Path, default=[], help="Extra read-only bind path for sandboxed workers (Rust backend, repeatable).")
    p_srun.add_argument("--ready-file", type=Path, help="Optional zero-secret 0600 .ready.json path.")
    p_srun.add_argument("--pointer-file", type=Path, help="Optional shared zero-secret 0600 active-server pointer JSON path.")
    p_srun.add_argument("--job-id", default="local")
    p_srun.add_argument("--walltime-s", type=int)
    p_srun.add_argument("--mem-gb", type=int)
    p_srun.add_argument("--lsp-cpus", type=int)
    p_srun.add_argument("--build-slots", type=int, default=None, help="Concurrent build slots (default: 1 on Python backend; auto-sized on Rust backend).")
    p_srun.add_argument("--build-cpus-per-slot", type=int)
    p_srun.add_argument("--build-memory-headroom-mb", type=int, default=None, help="Minimum available RAM headroom in MiB before launching a build (Rust backend).")
    p_srun.add_argument("--max-lsp-sessions", type=int, default=None, help="Max warm LSP sessions (default: 2 on Python backend; auto-sized on Rust backend).")
    p_srun.add_argument(
        "--lsp-threads-per-session",
        "--lsp-threads",
        dest="lsp_threads_per_session",
        type=int,
        help="Per-LSP-session LEAN_NUM_THREADS cap (default: max(1, len(lsp_cpus) // max_lsp_sessions)).",
    )
    p_srun.add_argument(
        "--max-concurrent-checks",
        type=int,
        help="Max concurrent check/goal requests allowed in flight (default: --max-lsp-sessions).",
    )
    p_srun.add_argument("--ephemeral-slots-per-layer", type=int, help="Max concurrent ephemeral LSP slots per (base_layer, toolchain) (default: --max-lsp-sessions).")
    p_srun.add_argument("--max-open-files", type=int, default=12)
    p_srun.add_argument("--max-queued-builds", type=int, default=128)
    p_srun.add_argument("--build-timeout", type=float, default=900.0)
    p_srun.add_argument("--memory-soft-limit-pct", type=int, default=80)
    p_srun.add_argument("--max-lsp-session-mem-pct", type=int, default=None, help="Per-LSP-session PSS ceiling as pct of --mem-gb (default: 35 on Python backend).")
    p_srun.add_argument("--max-session-mem-mb", type=int, default=None, help="Optional per-LSP-session PSS memory cap in MiB.")
    p_srun.add_argument("--min-scratch-free-gb", type=float, default=0.0, help="Reject new workspaces/builds below this free scratch floor (GiB).")
    p_srun.add_argument("--idle-timeout", type=float, default=0.0)
    p_srun.add_argument("--workspace-ttl", type=float, default=None, help="Workspace idle TTL in seconds (default: 1800).")
    p_srun.add_argument(
        "--lsp-idle-ttl",
        type=float,
        default=None,
        help="Evict idle warm LSP sessions after this many seconds without deleting workspace files (0 disables on Python backend).",
    )
    p_srun.add_argument(
        "--file-idle-ttl",
        type=float,
        default=None,
        help="Close idle open documents via textDocument/didClose after this many seconds without closing the LSP session (0 disables on Python backend).",
    )
    p_srun.add_argument(
        "--lsp-max-memory-mb",
        type=int,
        help="Optional Lean LSP per-process memory cap passed via lake serve -- -M <MB>.",
    )
    p_srun.add_argument(
        "--lsp-max-heartbeats",
        type=int,
        help="Optional Lean LSP maxHeartbeats cap passed via lake serve -- -Dweak.maxHeartbeats=<N>.",
    )
    p_srun.add_argument(
        "--lsp-dependency-build-mode",
        choices=("always", "once", "never"),
        default=None,
        help="Optional Lake dependencyBuildMode passed on textDocument/didOpen for regular workspaces (ephemeral slots always use 'never').",
    )
    p_srun.add_argument(
        "--max-pending-checks-per-workspace",
        type=int,
        help="Optional max pending check/goal requests per workspace before fast-failing with 503 server_overloaded.",
    )
    p_srun.add_argument(
        "--ephemeral-cache-size",
        type=int,
        default=None,
        help="Bounded in-memory LRU cache entries for stateless ephemeral checks (default: 256, 0 disables).",
    )
    p_srun.add_argument("--auto-materialize-imports", action="store_true", help="Automatically materialize missing upstream package `.olean`s on sync.")
    p_srun.add_argument("--materialize-timeout", type=float, default=600.0)
    p_srun.add_argument("--lake-config-file", type=Path, help="Optional LAKE_CONFIG file passed to trusted upstream fetches.")
    p_srun.add_argument("--trace-jsonl", type=Path, help="Optional JSONL path to record all requests and completed builds.")
    p_srun.add_argument("--trace-blob-dir", type=Path, help="Optional content-addressed directory to archive synced blobs for trace replay.")
    p_srun.add_argument("--metrics-jsonl", type=Path, help="Optional JSONL path to append periodic /v1/health heartbeat snapshots.")
    p_srun.add_argument("--metrics-interval", type=float, default=60.0, help="Seconds between periodic health heartbeat snapshots (default: 60).")
    p_srun.add_argument("--toolchain-packs-dir", type=Path, help="Optional directory containing toolchain-<tag>.tar packs for dynamic ensure.")
    p_srun.add_argument("--max-ensure-mem-pct", type=int, default=75, help="Emit 409 capacity_advisory above this RAM pct on ensure.")
    p_srun.add_argument("--min-ensure-scratch-free-gb", type=float, default=0.0, help="Emit 409 capacity_advisory below this free /scr floor (GiB) on ensure.")
    p_srun.set_defaults(func=_cmd_server_run)


def _register_server_subcommands(sub: Any) -> None:
    p_srv = sub.add_parser("server", help="Compute-node Lean 4 compile & incremental LSP server over Unix socket.")
    srv_sub = p_srv.add_subparsers(dest="server_cmd", required=True)
    p_srun = srv_sub.add_parser("run", help="Run the compile server inside a Klone Slurm allocation.")
    _add_server_run_args(p_srun)

    p_sadv = srv_sub.add_parser("advise", help="Inspect current server headroom and live Klone Slurm partitions before scaling out.")
    _add_conn_args(p_sadv)
    p_sadv.add_argument("--project", type=Path, help="Optional project directory to check layer compatibility.")
    p_sadv.add_argument("--toolchain", help="Optional target Lean toolchain tag.")
    p_sadv.add_argument("--account", default="amath", help="Slurm account to check for labmate contention.")
    p_sadv.add_argument("--min-scratch-gb", type=float, default=25.0)
    p_sadv.add_argument("--max-mem-pct", type=float, default=75.0)
    p_sadv.add_argument("--json", action="store_true")
    p_sadv.set_defaults(func=_cmd_server_advise)

    for sname, sfn, shelp in (
        ("drain", _cmd_server_drain, "Put the compile server into draining mode."),
        ("shutdown", _cmd_server_shutdown, "Gracefully shut down the compile server."),
    ):
        sp = srv_sub.add_parser(sname, help=shelp)
        _add_conn_args(sp)
        sp.set_defaults(func=sfn)

    p_sproxy = srv_sub.add_parser(
        "proxy",
        help="Run a local rollover HTTP proxy that watches an active-server pointer file and reconnects across Slurm requeues.",
    )
    p_sproxy.add_argument("--pointer-file", type=Path, required=True, help="Shared active-server pointer JSON path to watch.")
    listen_grp = p_sproxy.add_mutually_exclusive_group(required=True)
    listen_grp.add_argument("--listen-socket", type=Path, help="Local Unix domain socket path to listen on.")
    listen_grp.add_argument("--listen-port", type=int, help="Local loopback TCP port to listen on.")
    p_sproxy.add_argument("--listen-host", default="127.0.0.1", help="TCP bind host when using --listen-port (default: 127.0.0.1).")
    p_sproxy.add_argument(
        "--allow-login-tcp",
        action="store_true",
        help="Allow --listen-port loopback TCP binding on a shared login node (debugging only; prefer --listen-socket).",
    )
    p_sproxy.add_argument("--ssh-target", help="Optional SSH destination (e.g. 'klone' or 'auto') for managed SSH Unix-socket forwarding.")
    p_sproxy.add_argument("--poll-interval", type=float, default=1.0, help="Pointer file poll interval in seconds (default: 1.0).")
    p_sproxy.set_defaults(func=_cmd_server_proxy)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="lean-klone",
        description="Fast, safe, reusable Lean 4 infrastructure for UW Math AI Lab workloads on Klone.",
    )
    parser.add_argument("--version", action="version", version=f"%(prog)s {__version__}")
    sub = parser.add_subparsers(dest="cmd", required=True)

    # config
    p_cfg = sub.add_parser("config", help="Inspect resolved lean-klone configuration.")
    cfg_sub = p_cfg.add_subparsers(dest="config_cmd", required=True)
    p_cfg_show = cfg_sub.add_parser("show", help="Print resolved configuration as JSON.")
    p_cfg_show.add_argument("--config", type=Path)
    p_cfg_show.set_defaults(func=_cmd_config_show)

    # doctor
    p_doc = sub.add_parser("doctor", help="Check host tools, login-node guard, container, and paths.")
    p_doc.add_argument("--config", type=Path)
    p_doc.set_defaults(func=_cmd_doctor)

    # hash
    p_hash = sub.add_parser("hash", help="Compute a cross-host deterministic content hash of a tree.")
    p_hash.add_argument("path", type=Path)
    p_hash.add_argument("--exclude", action="append")
    p_hash.add_argument("--extra", action="append")
    p_hash.add_argument("--length", type=int, default=12)
    p_hash.set_defaults(func=_cmd_hash)

    _register_pack_subcommands(sub)
    _register_layer_subcommands(sub)

    # job
    p_job = sub.add_parser("job", help="Render standardized Slurm job scripts.")
    job_sub = p_job.add_subparsers(dest="job_cmd", required=True)
    p_jr = job_sub.add_parser("render", help="Render a Slurm job script to stdout or --out.")
    p_jr.add_argument("kind", choices=JOB_KINDS)
    p_jr.add_argument("--config", type=Path)
    p_jr.add_argument("--profile")
    p_jr.add_argument("--repo")
    p_jr.add_argument("--toolchain")
    p_jr.add_argument("--pack-name")
    p_jr.add_argument("--base-layer")
    p_jr.add_argument("--shell-dir", type=Path)
    p_jr.add_argument("--ckpt", action="store_true")
    p_jr.add_argument(
        "--pointer-file",
        type=Path,
        help="Optional shared active-server pointer JSON path for compile-server jobs (enables --requeue with --ckpt).",
    )
    p_jr.add_argument(
        "--backend",
        choices=VALID_BACKENDS,
        default=DEFAULT_BACKEND,
        help="Compile-server backend: 'python' (default burn-in fallback) or 'rust' (compile-server only).",
    )
    p_jr.add_argument(
        "--rust-bin",
        type=Path,
        default=None,
        help="Optional path to Rust `lean-server` binary for compile-server jobs with --backend rust.",
    )
    p_jr.add_argument("--out", type=Path)
    p_jr.set_defaults(func=_cmd_job_render)

    p_serve = sub.add_parser("serve", help="Run the Lean 4 compile & LSP server (Python default or Rust --backend rust).")
    _add_server_run_args(p_serve)

    _register_server_subcommands(sub)
    register_work_subcommands(sub)

    return parser


_USER_ERRORS = (
    ValidationError,
    ClientApiError,
    FileNotFoundError,
    FileExistsError,
    IsADirectoryError,
    TimeoutError,
    OSError,
    json.JSONDecodeError,
    tomllib.TOMLDecodeError,
    ValueError,
    RuntimeError,
)


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        return int(args.func(args))
    except _USER_ERRORS as exc:
        print(f"lean-klone: error: {exc}", file=sys.stderr)
        return 2
