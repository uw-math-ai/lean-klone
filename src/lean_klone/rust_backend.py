"""Rust `lean-server` daemon discovery, argv translation, and exec launcher.

Provides a clean, zero-dependency bridge so `lean-klone serve` (and `lean-klone server run`
/ `compile-server` Slurm jobs) can launch the Rust `lean-server` daemon when `--backend rust`
or `LEAN_KLONE_BACKEND=rust` is selected, while keeping the Python `CompileHttpServer` as the
default burn-in fallback.
"""

from __future__ import annotations

import argparse
import os
import shutil
from pathlib import Path
from typing import Any, Callable, Mapping, Sequence

from .config import load_config
from .validation import ValidationError, validate_non_negative_int, validate_positive_int

VALID_BACKENDS = ("python", "rust")
DEFAULT_BACKEND = "python"
ENV_BACKEND = "LEAN_KLONE_BACKEND"
ENV_RUST_BIN = "LEAN_KLONE_RUST_BIN"
VALID_SANDBOX_MODES = ("auto", "bwrap", "direct", "inbox")


def resolve_backend(
    explicit: str | None = None,
    *,
    env: Mapping[str, str] | None = None,
) -> str:
    """Resolve the server backend (`python` or `rust`) from explicit arg or `LEAN_KLONE_BACKEND`."""
    if explicit is not None:
        raw = explicit.strip().lower()
    else:
        env_map = os.environ if env is None else env
        env_val = (env_map.get(ENV_BACKEND) or "").strip().lower()
        raw = env_val or DEFAULT_BACKEND
    if raw not in VALID_BACKENDS:
        raise ValidationError(
            f"unknown server backend {raw!r} (expected one of {', '.join(VALID_BACKENDS)})"
        )
    return raw


def _check_executable(path: Path, source_label: str) -> Path:
    if not path.exists():
        raise ValidationError(
            f"Rust lean-server binary from {source_label} does not exist: {path} "
            "(install lean-server or pass --backend python for the Python fallback)"
        )
    if not path.is_file():
        raise ValidationError(
            f"Rust lean-server binary from {source_label} is not a regular file: {path}"
        )
    if not os.access(path, os.X_OK):
        raise ValidationError(
            f"Rust lean-server binary from {source_label} is not executable: {path}"
        )
    return path.resolve()


def resolve_rust_binary(
    explicit: Path | str | None = None,
    *,
    asset_root: Path | str | None = None,
    env: Mapping[str, str] | None = None,
    which_fn: Callable[[str], str | None] = shutil.which,
) -> Path:
    """Resolve the Rust `lean-server` executable in strict precedence order:

    1. Explicit `--rust-bin` path
    2. `LEAN_KLONE_RUST_BIN` environment variable
    3. `<asset_root>/bin/lean-server`
    4. `lean-server` on `PATH`
    """
    env_map = os.environ if env is None else env

    if explicit is not None:
        raw = str(explicit).strip()
        if not raw:
            raise ValidationError("--rust-bin must not be empty")
        return _check_executable(Path(raw), "--rust-bin")

    env_bin = (env_map.get(ENV_RUST_BIN) or "").strip()
    if env_bin:
        return _check_executable(Path(env_bin), ENV_RUST_BIN)

    checked: list[str] = []
    eff_asset_root: Path | None
    if asset_root is not None:
        eff_asset_root = Path(asset_root)
    else:
        env_asset = (env_map.get("LEAN_KLONE_ASSET_ROOT") or "").strip()
        eff_asset_root = Path(env_asset) if env_asset else None

    if eff_asset_root is not None:
        cand = eff_asset_root / "bin" / "lean-server"
        if cand.exists():
            if cand.is_file() and os.access(cand, os.X_OK):
                return cand.resolve()
            checked.append(f"{cand} (not executable)")
        else:
            checked.append(str(cand))

    which_path = which_fn("lean-server")
    if which_path:
        cand = Path(which_path)
        if cand.is_file() and os.access(cand, os.X_OK):
            return cand.resolve()
        checked.append(f"{cand} (on PATH, not executable)")
    else:
        checked.append("PATH (lean-server not found)")

    raise ValidationError(
        "could not locate executable Rust `lean-server` binary; "
        f"checked --rust-bin, {ENV_RUST_BIN}, {', '.join(checked)}. "
        "Pass --rust-bin PATH, set LEAN_KLONE_RUST_BIN, install into <asset_root>/bin/lean-server, "
        "or use --backend python for the Python fallback."
    )


def _normalize_project_spec(raw: str) -> str:
    """Convert `NAME:TOOLCHAIN=/path` or `NAME=/path` into `lean-server --project NAME=PATH`."""
    if "=" not in raw:
        raise ValidationError(
            f"--layer/--base-layer must be NAME=PATH or NAME:TOOLCHAIN=PATH, got {raw!r}"
        )
    left, path_str = raw.split("=", 1)
    name = left.split(":", 1)[0].strip() if ":" in left else left.strip()
    path_clean = path_str.strip()
    if not name or not path_clean:
        raise ValidationError(
            f"--layer/--base-layer requires non-empty name and path, got {raw!r}"
        )
    return f"{name}={path_clean}"


def _normalize_toolchain_spec(raw: str) -> str:
    """Validate `TAG=/path/to/lean_home` for `lean-server --toolchain`."""
    if "=" not in raw:
        raise ValidationError(f"--toolchain must be TAG=/path/to/lean_home, got {raw!r}")
    tag, path_str = raw.split("=", 1)
    tag_clean = tag.strip()
    path_clean = path_str.strip()
    if not tag_clean or not path_clean:
        raise ValidationError(f"--toolchain requires non-empty TAG=PATH, got {raw!r}")
    return f"{tag_clean}={path_clean}"


def build_rust_serve_argv(
    rust_bin: Path | str,
    *,
    work_root: Path | str,
    socket_path: Path | str | None = None,
    host: str | None = None,
    port: int | None = None,
    token: str | None = None,
    token_file: Path | str | None = None,
    layers: Sequence[str] = (),
    base_layers: Sequence[str] = (),
    toolchains: Sequence[str] = (),
    sandbox: str | None = None,
    inbox: Path | str | None = None,
    isolated: bool = False,
    max_lsp_sessions: int | None = None,
    max_concurrent_checks: int | None = None,
    ephemeral_slots_per_layer: int | None = None,
    lsp_threads: int | None = None,
    lsp_max_memory_mb: int | None = None,
    lsp_max_heartbeats: int | None = None,
    max_session_mem_mb: int | None = None,
    mem_gb: int | None = None,
    max_lsp_session_mem_pct: int | None = None,
    build_slots: int | None = None,
    build_memory_headroom_mb: int | None = None,
    lsp_idle_ttl: float | None = None,
    file_idle_ttl: float | None = None,
    workspace_ttl: float | None = None,
    ephemeral_cache_size: int | None = None,
    metrics_jsonl: Path | str | None = None,
    extra_ro_binds: Sequence[Path | str] = (),
) -> list[str]:
    """Translate `lean-klone serve` options into exact `lean-server serve` argv."""
    if socket_path is None and host is None and port is None:
        raise ValidationError("serve requires --socket PATH or --host/--port")

    argv: list[str] = [str(rust_bin), "serve", "--work-root", str(work_root)]

    # Transport: when only --socket is requested, pass --host "" --port 0 so `lean-server`
    # binds strictly to the Unix socket and never opens a default TCP listener on shared nodes.
    if socket_path is not None:
        argv += ["--socket", str(socket_path)]
        if host is None and port is None:
            argv += ["--host", "", "--port", "0"]
        else:
            if host is not None:
                argv += ["--host", str(host)]
            if port is not None:
                validate_positive_int(port, "port")
                argv += ["--port", str(port)]
    else:
        if host is not None:
            argv += ["--host", str(host)]
        if port is not None:
            validate_positive_int(port, "port")
            argv += ["--port", str(port)]

    # Authentication (TCP or dual-listener mode).
    if token is not None and token_file is not None:
        raise ValidationError("--token and --token-file are mutually exclusive")
    if token is not None:
        if not token.strip():
            raise ValidationError("--token must not be empty")
        argv += ["--token", token]
    if token_file is not None:
        argv += ["--token-file", str(token_file)]

    # Sandbox & inbox isolation.
    eff_sandbox: str | None
    if sandbox is not None:
        eff_sandbox = sandbox.strip().lower()
        if eff_sandbox not in VALID_SANDBOX_MODES:
            raise ValidationError(
                f"unknown --sandbox mode {sandbox!r} (expected one of {', '.join(VALID_SANDBOX_MODES)})"
            )
    elif inbox is not None:
        eff_sandbox = "inbox"
    elif isolated:
        raise ValidationError(
            "--isolated with --backend rust requires --inbox PATH (or explicit --sandbox bwrap)"
        )
    else:
        eff_sandbox = None

    if eff_sandbox == "inbox" and inbox is None:
        raise ValidationError("--sandbox inbox requires --inbox PATH")
    if eff_sandbox is not None:
        argv += ["--sandbox", eff_sandbox]
    if inbox is not None:
        argv += ["--inbox", str(inbox)]

    # Projects (--base-layer / --layer -> --project NAME=PATH) and toolchains.
    for item in (*base_layers, *layers):
        argv += ["--project", _normalize_project_spec(item)]
    for item in toolchains:
        argv += ["--toolchain", _normalize_toolchain_spec(item)]

    # Resource limits & concurrency.
    for flag, val, label in (
        ("--max-lsp-sessions", max_lsp_sessions, "max_lsp_sessions"),
        ("--max-concurrent-checks", max_concurrent_checks, "max_concurrent_checks"),
        ("--ephemeral-slots", ephemeral_slots_per_layer, "ephemeral_slots_per_layer"),
        ("--lsp-threads", lsp_threads, "lsp_threads"),
        ("--lsp-max-memory-mb", lsp_max_memory_mb, "lsp_max_memory_mb"),
        ("--lsp-max-heartbeats", lsp_max_heartbeats, "lsp_max_heartbeats"),
        ("--build-slots", build_slots, "build_slots"),
    ):
        if val is not None:
            validate_positive_int(val, label)
            argv += [flag, str(val)]

    eff_session_mem_mb = max_session_mem_mb
    if eff_session_mem_mb is not None:
        validate_positive_int(eff_session_mem_mb, "max_session_mem_mb")
    elif mem_gb is not None and max_lsp_session_mem_pct is not None:
        validate_positive_int(mem_gb, "mem_gb")
        if not (1 <= max_lsp_session_mem_pct <= 99):
            raise ValidationError("max_lsp_session_mem_pct must be between 1 and 99")
        eff_session_mem_mb = max(1, (mem_gb * 1024 * max_lsp_session_mem_pct) // 100)
    if eff_session_mem_mb is not None:
        argv += ["--max-session-mem-mb", str(eff_session_mem_mb)]

    if build_memory_headroom_mb is not None:
        validate_non_negative_int(build_memory_headroom_mb, "build_memory_headroom_mb")
        argv += ["--build-memory-headroom-mb", str(build_memory_headroom_mb)]

    for flag, fval, label in (
        ("--lsp-idle-ttl", lsp_idle_ttl, "lsp_idle_ttl"),
        ("--file-idle-ttl", file_idle_ttl, "file_idle_ttl"),
        ("--workspace-ttl", workspace_ttl, "workspace_ttl"),
    ):
        if fval is not None:
            if fval < 0:
                raise ValidationError(f"{label} must be non-negative")
            if fval > 0:
                argv += [flag, str(fval)]

    if ephemeral_cache_size is not None:
        validate_non_negative_int(ephemeral_cache_size, "ephemeral_cache_size")
        argv += ["--ephemeral-cache-size", str(ephemeral_cache_size)]

    if metrics_jsonl is not None:
        argv += ["--metrics-jsonl", str(metrics_jsonl)]

    for bind in extra_ro_binds:
        argv += ["--extra-ro-bind", str(bind)]

    return argv


def build_rust_serve_argv_from_namespace(
    args: argparse.Namespace,
    *,
    asset_root: Path | str | None = None,
    env: Mapping[str, str] | None = None,
    which_fn: Callable[[str], str | None] = shutil.which,
) -> list[str]:
    """Resolve `lean-server` and build its argv from a parsed `serve`/`server run` Namespace."""
    env_map = os.environ if env is None else env
    if getattr(args, "lazy_layer", None):
        raise ValidationError(
            "--lazy-layer is not supported with --backend rust; unpack layers first or use --backend python"
        )

    eff_asset_root = asset_root
    if eff_asset_root is None:
        env_asset = (env_map.get("LEAN_KLONE_ASSET_ROOT") or "").strip()
        if env_asset:
            eff_asset_root = Path(env_asset)
        else:
            try:
                eff_asset_root = load_config(env=env_map).lab.asset_root
            except (ValidationError, OSError, FileNotFoundError):
                eff_asset_root = None

    rust_bin = resolve_rust_binary(
        getattr(args, "rust_bin", None),
        asset_root=eff_asset_root,
        env=env_map,
        which_fn=which_fn,
    )
    return build_rust_serve_argv(
        rust_bin,
        work_root=args.work_root,
        socket_path=getattr(args, "socket", None),
        host=getattr(args, "host", None),
        port=getattr(args, "port", None),
        token=getattr(args, "token", None),
        token_file=getattr(args, "token_file", None),
        layers=tuple(getattr(args, "layer", None) or ()),
        base_layers=tuple(getattr(args, "base_layer", None) or ()),
        toolchains=tuple(getattr(args, "toolchain", None) or ()),
        sandbox=getattr(args, "sandbox", None),
        inbox=getattr(args, "inbox", None),
        isolated=bool(getattr(args, "isolated", False)),
        max_lsp_sessions=getattr(args, "max_lsp_sessions", None),
        max_concurrent_checks=getattr(args, "max_concurrent_checks", None),
        ephemeral_slots_per_layer=getattr(args, "ephemeral_slots_per_layer", None),
        lsp_threads=getattr(args, "lsp_threads_per_session", None),
        lsp_max_memory_mb=getattr(args, "lsp_max_memory_mb", None),
        lsp_max_heartbeats=getattr(args, "lsp_max_heartbeats", None),
        max_session_mem_mb=getattr(args, "max_session_mem_mb", None),
        mem_gb=getattr(args, "mem_gb", None),
        max_lsp_session_mem_pct=getattr(args, "max_lsp_session_mem_pct", None),
        build_slots=getattr(args, "build_slots", None),
        build_memory_headroom_mb=getattr(args, "build_memory_headroom_mb", None),
        lsp_idle_ttl=getattr(args, "lsp_idle_ttl", None),
        file_idle_ttl=getattr(args, "file_idle_ttl", None),
        workspace_ttl=getattr(args, "workspace_ttl", None),
        ephemeral_cache_size=getattr(args, "ephemeral_cache_size", None),
        metrics_jsonl=getattr(args, "metrics_jsonl", None),
        extra_ro_binds=tuple(getattr(args, "extra_ro_bind", None) or ()),
    )


def exec_rust_daemon(
    argv: Sequence[str],
    *,
    env: Mapping[str, str] | None = None,
    exec_fn: Callable[[str, list[str], dict[str, str]], Any] | None = None,
) -> int:
    """Replace the current process image with the Rust `lean-server` daemon."""
    argv_list = [str(a) for a in argv]
    if not argv_list:
        raise ValidationError("cannot exec Rust daemon with empty argv")
    env_dict = dict(os.environ if env is None else env)
    launcher = os.execvpe if exec_fn is None else exec_fn
    res = launcher(argv_list[0], argv_list, env_dict)
    return 0 if res is None else int(res)
