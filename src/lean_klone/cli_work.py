"""Ergonomic `lean-klone work` subcommand handlers and parser registration."""

from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path
from typing import Any

from .client import ClientApiError, CompileServerClient
from .validation import ValidationError
from .work_client import WorkClient, parse_line_col, parse_line_or_line_col, resolve_connection_args


def _print_json(data: Any) -> None:
    print(json.dumps(data, indent=2, ensure_ascii=False))


def _add_conn_args(sp: argparse.ArgumentParser) -> None:
    sp.add_argument("--socket", type=Path, help="Compute-node Unix domain socket path.")
    sp.add_argument("--url", help="Forwarded HTTP URL (e.g. http://127.0.0.1:8740).")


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


def _cmd_work_delete_layer(args: argparse.Namespace) -> int:
    res = _make_client(args).delete_layer(args.name, toolchain=args.toolchain)
    if args.json:
        _print_json(res)
        return 0
    print(f"deleted layer {res.get('deleted')} ({res.get('toolchain')})")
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
        )
    else:
        if not args.files:
            raise ValidationError("work check requires at least one file (or --base-layer with --stdin)")
        wc = _make_work_client(args)
        res = wc.check(args.files, timeout_s=args.timeout, auto_sync=not args.no_sync)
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
                line, opt_col = parse_line_or_line_col(args.file, args.col)
            else:
                line, opt_col = parse_line_col(args.file, int(args.pos))
            content = sys.stdin.read()
            file_name = args.file_name
        else:
            if args.pos is None:
                raise ValidationError("work goal requires FILE LINE[:COL] (or --stdin LINE[:COL])")
            line, opt_col = parse_line_or_line_col(args.pos, args.col)
            src_path = Path(args.file)
            if not src_path.is_file():
                raise ValidationError(f"file does not exist: {src_path}")
            content = src_path.read_text(encoding="utf-8")
            file_name = args.file_name if args.file_name != "Scratch.lean" else src_path.name
        res = _make_client(args).ephemeral_goal(
            ephemeral_layer,
            content,
            line,
            opt_col,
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


def _cmd_work_build(args: argparse.Namespace) -> int:
    wc = _make_work_client(args)
    on_log = None if (args.json or args.no_wait) else (lambda chunk: sys.stderr.write(chunk))
    inv_of = args.invalidate_dependents_of or None
    res = wc.build(
        args.targets,
        old=not args.no_old,
        supersede=not args.no_supersede,
        timeout_s=args.timeout,
        wait=not args.no_wait,
        poll_interval_s=args.poll_interval,
        on_log=on_log,
        auto_sync=not args.no_sync,
        invalidate_dependents_of=inv_of,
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


def _cmd_work_axioms(args: argparse.Namespace) -> int:
    if args.workspace and args.project is None:
        res = _make_client(args).axioms(
            args.workspace,
            args.module,
            args.declarations,
            timeout_s=args.timeout,
        )
    else:
        wc = _make_work_client(args)
        res = wc.axioms(
            args.module,
            args.declarations,
            timeout_s=args.timeout,
            auto_sync=args.sync,
        )
    if args.json:
        _print_json(res)
        return 0
    decls = res.get("declarations") or {}
    for name, info in decls.items():
        if not info.get("found"):
            print(f"{name}: not found")
        else:
            axioms = info.get("axioms") or ()
            print(f"{name}: {', '.join(axioms) if axioms else '(none)'}")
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
        res = _make_client(args).promote_layer(args.workspace, name=args.name, export=args.export)
    else:
        res = _make_work_client(args).promote_layer(name=args.name, export=args.export)
    if args.json:
        _print_json(res)
        return 0
    layer = res.get("layer") or {}
    export_suffix = ""
    if isinstance(res.get("export"), dict) and res["export"].get("archive_path"):
        export_suffix = f" -> {res['export']['archive_path']}"
    print(
        f"promoted layer {layer.get('name')} ({layer.get('toolchain')}) "
        f"in {float(res.get('elapsed_s', 0.0)):.2f}s{export_suffix}"
    )
    return 0


def _cmd_work_export_layer(args: argparse.Namespace) -> int:
    res = _make_client(args).export_layer(
        args.layer_name,
        toolchain=args.toolchain,
        export_dir=args.export_dir,
        timeout_s=args.timeout,
    )
    if args.json:
        _print_json(res)
        return 0
    print(f"exported layer {res.get('layer')} ({res.get('toolchain')}) -> {res.get('archive_path')}")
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
            if exc.status == 404 and exc.code in ("workspace_not_found", "unknown_workspace"):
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
            if exc.status == 404 and exc.code in ("workspace_not_found", "unknown_workspace"):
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


def register_work_subcommands(sub: Any) -> None:
    """Register the `lean-klone work ...` subparser tree on `sub`."""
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

    p_wdl = work_sub.add_parser("delete-layer", help="Delete an unreferenced promoted layer from the server.")
    _add_conn_args(p_wdl)
    p_wdl.add_argument("name", help="Promoted layer name to delete.")
    p_wdl.add_argument("--toolchain", help="Optional toolchain tag when multiple layers share a name.")
    p_wdl.add_argument("--json", action="store_true")
    p_wdl.set_defaults(func=_cmd_work_delete_layer)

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
    p_wchk.add_argument("--no-sync", action="store_true", help="Skip automatic sync before checking.")
    p_wchk.add_argument("--timeout", type=float, default=120.0)
    p_wchk.set_defaults(func=_cmd_work_check)

    p_wgoal = work_sub.add_parser("goal", help="Auto-sync and query tactic goal at 1-indexed FILE LINE[:COL] (or --base-layer --stdin LINE[:COL]).")
    _add_work_args(p_wgoal)
    p_wgoal.add_argument("file", help="Target `.lean` file (or LINE[:COL] when --stdin is set).")
    p_wgoal.add_argument("pos", nargs="?", help="1-indexed LINE:COL or LINE (omitting :COL returns goals before and after the line).")
    p_wgoal.add_argument("col", nargs="?", type=int, help="Optional 1-indexed column when POS is LINE.")
    p_wgoal.add_argument("--base-layer", help="Stateless single-file goal query against a warm registered base layer (no workspace sync).")
    p_wgoal.add_argument("--stdin", action="store_true", help="Read Lean file content from stdin (requires --base-layer).")
    p_wgoal.add_argument("--file-name", default="Scratch.lean", help="Virtual filename inside the ephemeral scratch workspace (default: Scratch.lean).")
    p_wgoal.add_argument("--no-sync", action="store_true", help="Skip automatic sync before querying goal.")
    p_wgoal.add_argument("--timeout", type=float, default=30.0)
    p_wgoal.set_defaults(func=_cmd_work_goal)

    p_wbld = work_sub.add_parser("build", help="Auto-sync and run isolated Lake build for targets or `.lean` file paths.")
    _add_work_args(p_wbld)
    p_wbld.add_argument("targets", nargs="*", help="Lake target names (`Foo.Bar`) or `.lean` file paths (`Foo/Bar.lean`).")
    p_wbld.add_argument(
        "--invalidate-dependents-of",
        action="append",
        default=[],
        metavar="FILE",
        help="Purge reverse-import closure of changed `.lean` file and append affected modules to build targets (repeatable).",
    )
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

    p_wax = work_sub.add_parser("axioms", help="Inspect raw kernel axioms for declarations in a prebuilt module (read-only, policy-free).")
    _add_work_args(p_wax)
    p_wax.add_argument("module", help="Lean module name (`Mod.Foo`) or `.lean` file path.")
    p_wax.add_argument("declarations", nargs="+", help="Qualified Lean declaration names to inspect.")
    p_wax.add_argument("--timeout", type=float, default=60.0)
    p_wax.add_argument("--sync", action="store_true", help="Sync project files before running kernel axiom inspection.")
    p_wax.set_defaults(func=_cmd_work_axioms)

    p_wmat = work_sub.add_parser("materialize", help="Materialize missing upstream package `.olean`s for a workspace.")
    _add_work_args(p_wmat)
    p_wmat.add_argument("modules", nargs="*", help="Optional explicit upstream module names.")
    p_wmat.add_argument("--timeout", type=float, default=600.0)
    p_wmat.set_defaults(func=_cmd_work_materialize)

    p_wprom = work_sub.add_parser("promote-layer", help="Promote a warm workspace into a live read-only layer on the server.")
    _add_work_args(p_wprom)
    p_wprom.add_argument("--name", help="Optional registered layer name.")
    p_wprom.add_argument("--export", action="store_true", help="Also export the promoted layer to the server's durable export directory.")
    p_wprom.set_defaults(func=_cmd_work_promote_layer)

    p_wexp = work_sub.add_parser("export-layer", help="Export a promoted layer as a durable, relocatable tarball.")
    _add_conn_args(p_wexp)
    p_wexp.add_argument("layer_name", help="Name of the promoted layer to export.")
    p_wexp.add_argument("--toolchain", help="Optional toolchain tag when multiple toolchains share the layer name.")
    p_wexp.add_argument("--export-dir", type=Path, help="Optional export directory overriding the server default.")
    p_wexp.add_argument("--timeout", type=float, default=600.0)
    p_wexp.add_argument("--json", action="store_true")
    p_wexp.set_defaults(func=_cmd_work_export_layer)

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
