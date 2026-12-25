"""Unified zero-dependency CLI for `lean-klone`."""

from __future__ import annotations

import argparse
import json
import os
import shutil
import sys
import tomllib
from pathlib import Path
from typing import Any, Sequence

from . import __version__
from .client import (
    ClientApiError,
    CompileServerClient,
    WorkClient,
    find_project_root,
    parse_line_col,
    parse_line_or_line_col,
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
    toolchains = dict(_parse_toolchain_binding(item) for item in args.toolchain)
    layers = tuple(_parse_layer_binding(item) for item in (args.layer or ()))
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
        build_slots=args.build_slots,
        build_cpus_per_slot=args.build_cpus_per_slot,
        max_lsp_sessions=args.max_lsp_sessions,
        lsp_threads_per_session=args.lsp_threads_per_session,
        max_concurrent_checks=args.max_concurrent_checks,
        ephemeral_slots_per_layer=args.ephemeral_slots_per_layer,
        max_open_files=args.max_open_files,
        max_queued_builds=args.max_queued_builds,
        default_build_timeout_s=args.build_timeout,
        memory_soft_limit_pct=args.memory_soft_limit_pct,
        max_lsp_session_mem_pct=args.max_lsp_session_mem_pct,
        min_scratch_free_bytes=int(args.min_scratch_free_gb * (1024**3)),
        idle_timeout_s=args.idle_timeout,
        workspace_ttl_s=args.workspace_ttl,
        lsp_idle_ttl_s=args.lsp_idle_ttl,
        auto_materialize_imports=args.auto_materialize_imports,
        materialize_timeout_s=args.materialize_timeout,
        lake_config_file=args.lake_config_file,
        trace_jsonl=args.trace_jsonl,
        trace_blob_dir=args.trace_blob_dir,
        toolchain_packs_dir=args.toolchain_packs_dir,
        max_ensure_mem_pct=args.max_ensure_mem_pct,
        min_ensure_scratch_free_bytes=int(args.min_ensure_scratch_free_gb * (1024**3)),
        lazy_layers=lazy_layers,
        max_lazy_layers=args.max_lazy_layers,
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


def _make_client(args: argparse.Namespace) -> CompileServerClient:
    sock, url = resolve_connection_args(socket_path=args.socket, url=args.url)
    return CompileServerClient(socket_path=sock, url=url)


def _make_work_client(args: argparse.Namespace) -> WorkClient:
    cli = _make_client(args)
    return WorkClient.discover(
        cli,
        project_dir=args.project,
        workspace_id=args.workspace,
        toolchain=args.toolchain,
        base_layer=args.layer,
        exclude=tuple(args.exclude or ()),
    )


def _cmd_work_health(args: argparse.Namespace) -> int:
    _print_json(_make_client(args).health())
    return 0


def _cmd_work_layers(args: argparse.Namespace) -> int:
    _print_json({"ok": True, "layers": _make_client(args).layers()})
    return 0


def _cmd_work_workspaces(args: argparse.Namespace) -> int:
    _print_json({"ok": True, "workspaces": _make_client(args).list_workspaces()})
    return 0


def _cmd_work_status(args: argparse.Namespace) -> int:
    res = _make_work_client(args).status()
    if args.json:
        _print_json(res)
        return 0
    ctx = res["context"]
    srv = res["server"]
    ws = res["workspace"]
    ws_state = f"warm={ws.get('lsp_warm')} files={ws.get('file_count')}" if ws else "not synced yet"
    print(f"project:   {ctx['project_dir']}")
    print(f"workspace: {ctx['workspace_id']} ({ws_state})")
    print(f"layer:     {ctx['base_layer']} ({ctx['toolchain']})")
    print(
        f"server:    {srv.get('host')} job={srv.get('job_id')} state={srv.get('state')} "
        f"lsp={srv.get('warm_lsp_sessions')}/{srv.get('max_lsp_sessions')} "
        f"builds={srv.get('active_builds')}/{srv.get('build_slots')} queued={srv.get('queued_builds')}"
    )
    return 0


def _cmd_work_sync(args: argparse.Namespace) -> int:
    wc = _make_work_client(args)
    res = wc.sync(cancel_active_builds=args.cancel_active_builds)
    if args.json:
        _print_json(res)
        return 0 if res.get("applied") else 1
    written = len(res.get("written") or ())
    deleted = len(res.get("deleted") or ())
    mat = res.get("materialized_imports") or ()
    extra = f" materialized={len(mat)}" if mat else ""
    print(f"synced {wc.context.workspace_id}: written={written} deleted={deleted}{extra}")
    return 0 if res.get("applied") else 1


def _cmd_work_check(args: argparse.Namespace) -> int:
    ephemeral_layer = args.base_layer or (args.layer if args.stdin else None)
    severities = args.severities or None
    if args.stdin or args.base_layer is not None:
        if not ephemeral_layer:
            raise ValidationError("--stdin requires --base-layer (or --layer)")
        if args.stdin:
            if args.files:
                raise ValidationError("cannot pass file paths together with --stdin")
            content = sys.stdin.read()
            file_name = args.file_name
        else:
            if len(args.files) != 1:
                raise ValidationError("--base-layer ephemeral check expects either --stdin or exactly one local .lean file")
            src_path = Path(args.files[0])
            if not src_path.is_file():
                raise ValidationError(f"file does not exist: {src_path}")
            content = src_path.read_text(encoding="utf-8")
            file_name = args.file_name if args.file_name != "Scratch.lean" else src_path.name
        res = _make_client(args).ephemeral_check(
            ephemeral_layer,
            content,
            toolchain=args.toolchain,
            file_name=file_name,
            timeout_s=args.timeout,
            start_line=args.start_line,
            end_line=args.end_line,
            severities=severities,
        )
    else:
        if not args.files:
            raise ValidationError("work check requires at least one file (or --base-layer with --stdin)")
        wc = _make_work_client(args)
        res = wc.check(
            args.files,
            timeout_s=args.timeout,
            auto_sync=not args.no_sync,
            start_line=args.start_line,
            end_line=args.end_line,
            severities=severities,
        )
    if args.json:
        _print_json(res)
        return 0 if res.get("ok") else 1
    for item in res.get("results") or ():
        diags = item.get("diagnostics") or ()
        for d in diags:
            print(f"{d.get('file')}:{d.get('line')}:{d.get('col')}: {d.get('severity')}: {d.get('message')}")
        if not diags and item.get("ok"):
            print(f"OK: {item.get('file')} ({float(item.get('elapsed_s', 0.0)):.2f}s)")
    return 0 if res.get("ok") else 1


def _cmd_work_goal(args: argparse.Namespace) -> int:
    ephemeral_layer = args.base_layer or (args.layer if args.stdin else None)
    if args.stdin or args.base_layer is not None:
        if not ephemeral_layer:
            raise ValidationError("--stdin requires --base-layer (or --layer)")
        if args.stdin:
            if args.pos is None:
                line, col = parse_line_col(args.file, args.col)
            else:
                line, col = parse_line_col(args.file, int(args.pos))
            content = sys.stdin.read()
            file_name = args.file_name
        else:
            if args.pos is None:
                raise ValidationError("work goal requires FILE LINE:COL (or --stdin LINE:COL)")
            line, col = parse_line_col(args.pos, args.col)
            src_path = Path(args.file)
            if not src_path.is_file():
                raise ValidationError(f"file does not exist: {src_path}")
            content = src_path.read_text(encoding="utf-8")
            file_name = args.file_name if args.file_name != "Scratch.lean" else src_path.name
        res = _make_client(args).ephemeral_goal(
            ephemeral_layer,
            content,
            line,
            col,
            toolchain=args.toolchain,
            file_name=file_name,
            timeout_s=args.timeout,
        )
    else:
        if args.pos is None:
            raise ValidationError("work goal requires FILE LINE[:COL] (or FILE LINE COL)")
        wc = _make_work_client(args)
        line, opt_col = parse_line_or_line_col(args.pos, args.col)
        res = wc.goal(args.file, line, opt_col, timeout_s=args.timeout, auto_sync=not args.no_sync)
    if args.json:
        _print_json(res)
        return 0
    if "goals_before" in res or "goals_after" in res:
        before = res.get("goals_before") or ()
        after = res.get("goals_after") or ()
        print("-- before --")
        print("\n\n".join(str(g) for g in before) if before else "no goals")
        print("-- after --")
        print("\n\n".join(str(g) for g in after) if after else "no goals")
        return 0
    goals = res.get("goals") or ()
    if not goals:
        print("no goals")
    else:
        print("\n\n".join(str(g) for g in goals))
    return 0


def _cmd_work_term_goal(args: argparse.Namespace) -> int:
    wc = _make_work_client(args)
    line, col = parse_line_col(args.pos, args.col)
    res = wc.term_goal(args.file, line, col, timeout_s=args.timeout, auto_sync=not args.no_sync)
    if args.json:
        _print_json(res)
        return 0
    goal_str = res.get("goal")
    print(goal_str if goal_str else "no term goal")
    return 0


def _cmd_work_hover(args: argparse.Namespace) -> int:
    wc = _make_work_client(args)
    line, col = parse_line_col(args.pos, args.col)
    res = wc.hover(args.file, line, col, timeout_s=args.timeout, auto_sync=not args.no_sync)
    if args.json:
        _print_json(res)
        return 0
    contents = res.get("contents")
    print(contents if contents else "no hover info")
    return 0


def _print_outline_tree(symbols: Sequence[dict[str, Any]], depth: int = 0) -> None:
    indent = "  " * depth
    for sym in symbols:
        detail = f" : {sym['detail']}" if sym.get("detail") else ""
        print(f"{indent}{sym.get('kind')} {sym.get('name')}{detail} (L{sym.get('line')}-L{sym.get('end_line')})")
        children = sym.get("children") or ()
        if children:
            _print_outline_tree(children, depth + 1)


def _cmd_work_outline(args: argparse.Namespace) -> int:
    wc = _make_work_client(args)
    res = wc.outline(args.file, timeout_s=args.timeout, auto_sync=not args.no_sync)
    if args.json:
        _print_json(res)
        return 0
    symbols = res.get("symbols") or ()
    if not symbols:
        print("no symbols")
    else:
        _print_outline_tree(symbols)
    return 0


def _cmd_work_definition(args: argparse.Namespace) -> int:
    wc = _make_work_client(args)
    line, col = parse_line_col(args.pos, args.col)
    res = wc.definition(args.file, line, col, timeout_s=args.timeout, auto_sync=not args.no_sync)
    if args.json:
        _print_json(res)
        return 0
    locs = res.get("locations") or ()
    if not locs:
        print("no definition found")
    else:
        for loc in locs:
            print(f"{loc.get('file')}:{loc.get('line')}:{loc.get('col')}")
    return 0


def _cmd_work_code_actions(args: argparse.Namespace) -> int:
    wc = _make_work_client(args)
    line, col = parse_line_col(args.pos, args.col)
    res = wc.code_actions(
        args.file,
        line,
        col,
        end_line=args.end_line,
        end_col=args.end_col,
        timeout_s=args.timeout,
        auto_sync=not args.no_sync,
    )
    if args.json:
        _print_json(res)
        return 0
    actions = res.get("actions") or ()
    if not actions:
        print("no code actions")
    else:
        for act in actions:
            kind = f" [{act['kind']}]" if act.get("kind") else ""
            edits = act.get("edits") or ()
            print(f"{act.get('title')}{kind} ({len(edits)} edits)")
    return 0


def _cmd_work_build(args: argparse.Namespace) -> int:
    wc = _make_work_client(args)
    on_log = None if (args.json or args.no_wait) else (lambda chunk: sys.stderr.write(chunk))
    res = wc.build(
        args.targets,
        old=not args.no_old,
        supersede=not args.no_supersede,
        timeout_s=args.timeout,
        wait=not args.no_wait,
        poll_interval_s=args.poll_interval,
        on_log=on_log,
        auto_sync=not args.no_sync,
    )
    if args.json:
        _print_json(res)
        if args.no_wait:
            return 0
        return 0 if res.get("state") == "succeeded" else 1
    if args.no_wait:
        print(f"queued build {res.get('build_id')} ({wc.context.workspace_id})")
        return 0
    state = str(res.get("state", "unknown"))
    elapsed = float(res.get("elapsed_s", 0.0))
    targets_txt = " ".join(res.get("targets") or ()) or "(default)"
    if state == "succeeded":
        print(f"OK: built {targets_txt} ({elapsed:.2f}s)")
        return 0
    print(f"FAILED ({state}, exit={res.get('exit_code')}): {targets_txt} ({elapsed:.2f}s)", file=sys.stderr)
    return 1


def _cmd_work_analyze(args: argparse.Namespace) -> int:
    wc = _make_work_client(args)
    res = wc.analyze(args.files or None, auto_sync=not args.no_sync)
    if args.json:
        _print_json(res)
        return 0
    print(
        f"analyze {wc.context.workspace_id}: ready={res.get('ready_count')} "
        f"missing_local={res.get('missing_local_count')} "
        f"missing_upstream={res.get('missing_upstream_count')} "
        f"unknown={len(res.get('unknown_imports') or ())} "
        f"cold_local_closure={res.get('cold_local_closure')} ({float(res.get('elapsed_s', 0.0)):.2f}s)"
    )
    if res.get("recommended_build_targets"):
        print(f"recommended targets: {' '.join(res['recommended_build_targets'])}")
    return 0


def _cmd_work_materialize(args: argparse.Namespace) -> int:
    if args.workspace and args.project is None:
        res = _make_client(args).materialize(args.workspace, modules=args.modules or None, timeout_s=args.timeout)
    else:
        wc = _make_work_client(args)
        res = wc.client.materialize(wc.context.workspace_id, modules=args.modules or None, timeout_s=args.timeout)
    _print_json(res)
    return 0


def _cmd_work_promote_layer(args: argparse.Namespace) -> int:
    if args.workspace and args.project is None:
        res = _make_client(args).promote_layer(args.workspace, name=args.name)
    else:
        res = _make_work_client(args).promote_layer(name=args.name)
    if args.json:
        _print_json(res)
        return 0
    layer = res.get("layer") or {}
    print(f"promoted layer {layer.get('name')} ({layer.get('toolchain')}) in {float(res.get('elapsed_s', 0.0)):.2f}s")
    return 0


def _cmd_work_ensure_env(args: argparse.Namespace) -> int:
    packages: list[dict[str, str]] = []
    if args.manifest is not None:
        raw = json.loads(Path(args.manifest).read_text(encoding="utf-8"))
        for entry in raw.get("packages") or ():
            if isinstance(entry, dict) and entry.get("url") and entry.get("rev") and entry.get("name"):
                packages.append(
                    {
                        "name": str(entry["name"]).strip().strip("«»"),
                        "url": str(entry["url"]).strip(),
                        "rev": str(entry["rev"]).strip(),
                    }
                )
    for raw_pkg in args.package or ():
        parts = raw_pkg.split("@", 2)
        if len(parts) != 3:
            raise ValidationError(f"--package must be NAME@URL@REV, got {raw_pkg!r}")
        packages.append({"name": parts[0].strip(), "url": parts[1].strip(), "rev": parts[2].strip()})
    res = _make_client(args).ensure_environment(
        toolchain=args.toolchain,
        packages=packages,
        name=args.name,
        force=args.force,
        fetch_mathlib_cache=not args.no_mathlib_cache,
        timeout_s=args.timeout,
    )
    _print_json(res)
    return 0


def _cmd_work_close(args: argparse.Namespace) -> int:
    ws_id = (args.workspace or os.environ.get("LEAN_KLONE_WORKSPACE") or "").strip() or None
    if ws_id:
        try:
            res = _make_client(args).delete_workspace(ws_id)
        except ClientApiError as exc:
            if exc.status == 404 and exc.code == "workspace_not_found":
                res = {"ok": True, "deleted": ws_id, "already_absent": True}
            else:
                raise
    else:
        res = _make_work_client(args).close()
    if args.json:
        _print_json(res)
        return 0
    suffix = " (already absent)" if res.get("already_absent") else ""
    print(f"closed workspace {res.get('deleted')}{suffix}")
    return 0


def _cmd_work_clean(args: argparse.Namespace) -> int:
    if args.workspace and args.project is None:
        try:
            res = _make_client(args).delete_workspace(args.workspace)
        except ClientApiError as exc:
            if exc.status == 404 and exc.code == "workspace_not_found":
                res = {"ok": True, "deleted": args.workspace, "already_absent": True}
            else:
                raise
    else:
        res = _make_work_client(args).clean()
    if args.json:
        _print_json(res)
        return 0
    suffix = " (already absent)" if res.get("already_absent") else ""
    print(f"deleted workspace {res.get('deleted')}{suffix}")
    return 0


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

    # pack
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

    # layer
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
    p_jr.add_argument("--out", type=Path)
    p_jr.set_defaults(func=_cmd_job_render)

    def _add_conn_args(sp: argparse.ArgumentParser) -> None:
        sp.add_argument("--socket", type=Path, help="Compute-node Unix domain socket path.")
        sp.add_argument("--url", help="Forwarded HTTP URL (e.g. http://127.0.0.1:8740).")

    # server
    p_srv = sub.add_parser("server", help="Compute-node Lean 4 compile & incremental LSP server over Unix socket.")
    srv_sub = p_srv.add_subparsers(dest="server_cmd", required=True)
    p_srun = srv_sub.add_parser("run", help="Run the compile server inside a Klone Slurm allocation.")
    p_srun.add_argument("--work-root", type=Path, required=True)
    p_srun.add_argument("--socket", type=Path, required=True)
    p_srun.add_argument("--toolchain", action="append", required=True, help="TAG=/path/to/lean_home (repeatable).")
    p_srun.add_argument("--layer", action="append", default=[], help="NAME:TOOLCHAIN=/path/to/layer (repeatable).")
    p_srun.add_argument("--lazy-layer", action="append", default=[], help="NAME:TOOLCHAIN=/path/to/archive.tar (repeatable; unpacked on first use).")
    p_srun.add_argument("--max-lazy-layers", type=int, help="Optional LRU cap on concurrently unpacked lazy layers on scratch (default: unlimited).")
    p_srun.add_argument("--inbox", type=Path, help="Path to `lean-klone/shell/inbox`.")
    p_srun.add_argument("--isolated", action="store_true", help="Run builds & LSP inside `inbox --isolated`.")
    p_srun.add_argument("--ready-file", type=Path, help="Optional zero-secret 0600 .ready.json path.")
    p_srun.add_argument("--pointer-file", type=Path, help="Optional shared zero-secret 0600 active-server pointer JSON path.")
    p_srun.add_argument("--job-id", default="local")
    p_srun.add_argument("--walltime-s", type=int)
    p_srun.add_argument("--mem-gb", type=int)
    p_srun.add_argument("--lsp-cpus", type=int)
    p_srun.add_argument("--build-slots", type=int, default=1)
    p_srun.add_argument("--build-cpus-per-slot", type=int)
    p_srun.add_argument("--max-lsp-sessions", type=int, default=2)
    p_srun.add_argument(
        "--lsp-threads-per-session",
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
    p_srun.add_argument("--max-lsp-session-mem-pct", type=int, default=35, help="Per-LSP-session PSS ceiling as pct of --mem-gb.")
    p_srun.add_argument("--min-scratch-free-gb", type=float, default=0.0, help="Reject new workspaces/builds below this free scratch floor (GiB).")
    p_srun.add_argument("--idle-timeout", type=float, default=0.0)
    p_srun.add_argument("--workspace-ttl", type=float, default=1800.0)
    p_srun.add_argument(
        "--lsp-idle-ttl",
        type=float,
        default=0.0,
        help="Evict idle warm LSP sessions after this many seconds without deleting workspace files (0 disables).",
    )
    p_srun.add_argument("--auto-materialize-imports", action="store_true", help="Automatically materialize missing upstream package `.olean`s on sync.")
    p_srun.add_argument("--materialize-timeout", type=float, default=600.0)
    p_srun.add_argument("--lake-config-file", type=Path, help="Optional LAKE_CONFIG file passed to trusted upstream fetches.")
    p_srun.add_argument("--trace-jsonl", type=Path, help="Optional JSONL path to record all requests and completed builds.")
    p_srun.add_argument("--trace-blob-dir", type=Path, help="Optional content-addressed directory to archive synced blobs for trace replay.")
    p_srun.add_argument("--toolchain-packs-dir", type=Path, help="Optional directory containing toolchain-<tag>.tar packs for dynamic ensure.")
    p_srun.add_argument("--max-ensure-mem-pct", type=int, default=75, help="Emit 409 capacity_advisory above this RAM pct on ensure.")
    p_srun.add_argument("--min-ensure-scratch-free-gb", type=float, default=0.0, help="Emit 409 capacity_advisory below this free /scr floor (GiB) on ensure.")
    p_srun.set_defaults(func=_cmd_server_run)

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
    p_sproxy.add_argument("--ssh-target", help="Optional SSH destination (e.g. 'klone' or 'auto') for managed SSH Unix-socket forwarding.")
    p_sproxy.add_argument("--poll-interval", type=float, default=1.0, help="Pointer file poll interval in seconds (default: 1.0).")
    p_sproxy.set_defaults(func=_cmd_server_proxy)

    # work (unified ergonomic compile-server CLI)
    p_work = sub.add_parser(
        "work",
        help="Ergonomic Lean 4 compile-server CLI (auto-detects project, toolchain, layer, workspace, and LEAN_KLONE_SOCKET/URL).",
    )
    work_sub = p_work.add_subparsers(dest="work_cmd", required=True)

    def _add_work_args(sp: argparse.ArgumentParser) -> None:
        _add_conn_args(sp)
        sp.add_argument("--project", type=Path, help="Project checkout root (defaults to enclosing Lean 4 project from CWD).")
        sp.add_argument("--workspace", help="Logical workspace ID (defaults to LEAN_KLONE_WORKSPACE or deterministic path hash).")
        sp.add_argument("--toolchain", help="Lean toolchain tag (defaults to lean-toolchain in project root).")
        sp.add_argument("--layer", help="Registered base layer name (defaults to LEAN_KLONE_LAYER or auto-matched from server).")
        sp.add_argument("--exclude", action="append", default=[], help="Extra relative paths to skip when syncing.")
        sp.add_argument("--json", action="store_true", help="Emit structured JSON instead of compact Lean-style output.")

    for wname, wfn, whelp in (
        ("health", _cmd_work_health, "Query compile-server health and capacity counters."),
        ("layers", _cmd_work_layers, "List registered base layers on the compile server."),
        ("workspaces", _cmd_work_workspaces, "List active workspaces on the compile server."),
    ):
        sp = work_sub.add_parser(wname, help=whelp)
        _add_conn_args(sp)
        sp.set_defaults(func=wfn)

    p_wstat = work_sub.add_parser("status", help="Show resolved project, workspace, layer, and compile-server status.")
    _add_work_args(p_wstat)
    p_wstat.set_defaults(func=_cmd_work_status)

    p_wsync = work_sub.add_parser("sync", help="Sync current Lean 4 project tree to the compile server.")
    _add_work_args(p_wsync)
    p_wsync.add_argument("--cancel-active-builds", action="store_true")
    p_wsync.set_defaults(func=_cmd_work_sync)

    p_wchk = work_sub.add_parser("check", help="Auto-sync and run incremental LSP check on `.lean` files, or check a standalone snippet against --base-layer.")
    _add_work_args(p_wchk)
    p_wchk.add_argument("files", nargs="*")
    p_wchk.add_argument("--base-layer", help="Stateless single-file check against a warm registered base layer (no workspace sync).")
    p_wchk.add_argument("--stdin", action="store_true", help="Read Lean file content from stdin (requires --base-layer).")
    p_wchk.add_argument("--file-name", default="Scratch.lean", help="Virtual filename inside the ephemeral scratch workspace (default: Scratch.lean).")
    p_wchk.add_argument("--start-line", type=int, help="Filter returned diagnostics to lines >= START_LINE (1-indexed).")
    p_wchk.add_argument("--end-line", type=int, help="Filter returned diagnostics to lines <= END_LINE (1-indexed).")
    p_wchk.add_argument(
        "--severity",
        action="append",
        dest="severities",
        choices=("error", "warning", "info", "hint"),
        help="Filter returned diagnostics by severity (repeatable).",
    )
    p_wchk.add_argument("--no-sync", action="store_true", help="Skip automatic sync before checking.")
    p_wchk.add_argument("--timeout", type=float, default=120.0)
    p_wchk.set_defaults(func=_cmd_work_check)

    p_wgoal = work_sub.add_parser("goal", help="Auto-sync and query tactic goal at 1-indexed FILE LINE[:COL] (or --base-layer --stdin LINE:COL).")
    _add_work_args(p_wgoal)
    p_wgoal.add_argument("file", help="Target `.lean` file (or LINE:COL / LINE when --stdin is set).")
    p_wgoal.add_argument("pos", nargs="?", help="1-indexed LINE:COL or LINE (omitting :COL returns goals before and after the line).")
    p_wgoal.add_argument("col", nargs="?", type=int, help="Optional 1-indexed column when POS is LINE.")
    p_wgoal.add_argument("--base-layer", help="Stateless single-file goal query against a warm registered base layer (no workspace sync).")
    p_wgoal.add_argument("--stdin", action="store_true", help="Read Lean file content from stdin (requires --base-layer).")
    p_wgoal.add_argument("--file-name", default="Scratch.lean", help="Virtual filename inside the ephemeral scratch workspace (default: Scratch.lean).")
    p_wgoal.add_argument("--no-sync", action="store_true", help="Skip automatic sync before querying goal.")
    p_wgoal.add_argument("--timeout", type=float, default=30.0)
    p_wgoal.set_defaults(func=_cmd_work_goal)

    p_wtgoal = work_sub.add_parser("term-goal", help="Auto-sync and query expected term type (`$/lean/plainTermGoal`) at 1-indexed FILE LINE:COL.")
    _add_work_args(p_wtgoal)
    p_wtgoal.add_argument("file", help="Target `.lean` file.")
    p_wtgoal.add_argument("pos", help="1-indexed LINE:COL or LINE.")
    p_wtgoal.add_argument("col", nargs="?", type=int, help="Optional 1-indexed column when POS is LINE.")
    p_wtgoal.add_argument("--no-sync", action="store_true", help="Skip automatic sync before querying term goal.")
    p_wtgoal.add_argument("--timeout", type=float, default=30.0)
    p_wtgoal.set_defaults(func=_cmd_work_term_goal)

    p_whov = work_sub.add_parser("hover", help="Auto-sync and query LSP hover info at 1-indexed FILE LINE:COL.")
    _add_work_args(p_whov)
    p_whov.add_argument("file", help="Target `.lean` file.")
    p_whov.add_argument("pos", help="1-indexed LINE:COL or LINE.")
    p_whov.add_argument("col", nargs="?", type=int, help="Optional 1-indexed column when POS is LINE.")
    p_whov.add_argument("--no-sync", action="store_true", help="Skip automatic sync before querying hover.")
    p_whov.add_argument("--timeout", type=float, default=30.0)
    p_whov.set_defaults(func=_cmd_work_hover)

    p_wout = work_sub.add_parser("outline", help="Auto-sync and list document symbols for a `.lean` file.")
    _add_work_args(p_wout)
    p_wout.add_argument("file", help="Target `.lean` file.")
    p_wout.add_argument("--no-sync", action="store_true", help="Skip automatic sync before querying outline.")
    p_wout.add_argument("--timeout", type=float, default=30.0)
    p_wout.set_defaults(func=_cmd_work_outline)

    p_wdef = work_sub.add_parser("definition", help="Auto-sync and query symbol definition locations at 1-indexed FILE LINE:COL.")
    _add_work_args(p_wdef)
    p_wdef.add_argument("file", help="Target `.lean` file.")
    p_wdef.add_argument("pos", help="1-indexed LINE:COL or LINE.")
    p_wdef.add_argument("col", nargs="?", type=int, help="Optional 1-indexed column when POS is LINE.")
    p_wdef.add_argument("--no-sync", action="store_true", help="Skip automatic sync before querying definition.")
    p_wdef.add_argument("--timeout", type=float, default=30.0)
    p_wdef.set_defaults(func=_cmd_work_definition)

    p_wca = work_sub.add_parser("code-actions", help="Auto-sync and query LSP code actions / quick fixes at 1-indexed FILE LINE:COL.")
    _add_work_args(p_wca)
    p_wca.add_argument("file", help="Target `.lean` file.")
    p_wca.add_argument("pos", help="1-indexed LINE:COL or LINE.")
    p_wca.add_argument("col", nargs="?", type=int, help="Optional 1-indexed column when POS is LINE.")
    p_wca.add_argument("--end-line", type=int, help="Optional 1-indexed end line for range selection.")
    p_wca.add_argument("--end-col", type=int, help="Optional 1-indexed end column for range selection.")
    p_wca.add_argument("--no-sync", action="store_true", help="Skip automatic sync before querying code actions.")
    p_wca.add_argument("--timeout", type=float, default=30.0)
    p_wca.set_defaults(func=_cmd_work_code_actions)

    p_wbld = work_sub.add_parser("build", help="Auto-sync and run isolated Lake build for targets or `.lean` file paths.")
    _add_work_args(p_wbld)
    p_wbld.add_argument("targets", nargs="*", help="Lake target names (`Foo.Bar`) or `.lean` file paths (`Foo/Bar.lean`).")
    p_wbld.add_argument("--no-sync", action="store_true", help="Skip automatic sync before building.")
    p_wbld.add_argument("--no-old", action="store_true", help="Run `lake build` instead of `lake --old build`.")
    p_wbld.add_argument("--no-supersede", action="store_true", help="Queue behind older builds instead of superseding them.")
    p_wbld.add_argument("--timeout", type=float)
    p_wbld.add_argument("--no-wait", action="store_true")
    p_wbld.add_argument("--poll-interval", type=float, default=0.3)
    p_wbld.set_defaults(func=_cmd_work_build)

    p_wana = work_sub.add_parser("analyze", help="Auto-sync and inspect transitive `.olean` readiness for target files.")
    _add_work_args(p_wana)
    p_wana.add_argument("files", nargs="*")
    p_wana.add_argument("--no-sync", action="store_true")
    p_wana.set_defaults(func=_cmd_work_analyze)

    p_wmat = work_sub.add_parser("materialize", help="Materialize missing upstream package `.olean`s for a workspace.")
    _add_work_args(p_wmat)
    p_wmat.add_argument("modules", nargs="*", help="Optional explicit upstream module names.")
    p_wmat.add_argument("--timeout", type=float, default=600.0)
    p_wmat.set_defaults(func=_cmd_work_materialize)

    p_wprom = work_sub.add_parser("promote-layer", help="Promote a warm workspace into a live read-only layer on the server.")
    _add_work_args(p_wprom)
    p_wprom.add_argument("--name", help="Optional registered layer name.")
    p_wprom.set_defaults(func=_cmd_work_promote_layer)

    p_wens = work_sub.add_parser("ensure-env", help="Ensure a dependency base layer exists for a toolchain + manifest packages.")
    _add_conn_args(p_wens)
    p_wens.add_argument("--toolchain", required=True)
    p_wens.add_argument("--manifest", type=Path, help="Optional lake-manifest.json path to extract pinned packages.")
    p_wens.add_argument("--package", action="append", help="Explicit NAME@HTTPS_URL@REV package spec (repeatable).")
    p_wens.add_argument("--name", help="Optional registered layer name.")
    p_wens.add_argument("--force", action="store_true", help="Proceed even if capacity_advisory reports tight headroom.")
    p_wens.add_argument("--no-mathlib-cache", action="store_true")
    p_wens.add_argument("--timeout", type=float, default=1800.0)
    p_wens.set_defaults(func=_cmd_work_ensure_env)

    p_wclean = work_sub.add_parser("clean", help="Delete this project's (or --workspace's) remote workspace on the server.")
    _add_work_args(p_wclean)
    p_wclean.set_defaults(func=_cmd_work_clean)

    p_wclose = work_sub.add_parser("close", help="Close and delete this project's (or --workspace's) remote workspace on the server.")
    _add_work_args(p_wclose)
    p_wclose.set_defaults(func=_cmd_work_close)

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
