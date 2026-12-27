"""Rust `lean-server` daemon discovery, argv translation, exec launcher, and discovery supervisor.

Provides a clean, zero-dependency bridge so `lean-klone serve` (and `lean-klone server run`
/ `compile-server` Slurm jobs) can launch the Rust `lean-server` daemon when `--backend rust`
or `LEAN_KLONE_BACKEND=rust` is selected, while keeping the Python `CompileHttpServer` as the
default burn-in fallback.

When neither `--ready-file` nor `--pointer-file` is passed, `exec_rust_daemon` replaces the
process directly via `os.execvpe` with zero wrapper overhead. When Slurm discovery or
`RolloverProxyServer` pointer management is requested, `run_rust_daemon` supervises the child
process, polls `/v1/health`, and publishes `0600` atomic `schema: 1` discovery metadata.
"""

from __future__ import annotations

import argparse
import contextlib
import http.client
import json
import os
from pathlib import Path
import select
import shutil
import signal
import socket
import subprocess
import sys
import threading
import time
from typing import Any, Callable, Mapping, Sequence
import uuid

from .blobs import utc_now
from .client import ClientApiError, CompileServerClient
from .config import load_config
from .http_api import _pointer_matches_owner
from .scratch import atomic_publish_file
from .validation import ValidationError, validate_non_negative_int, validate_positive_int

VALID_BACKENDS = ("python", "rust")
DEFAULT_BACKEND = "python"
ENV_BACKEND = "LEAN_KLONE_BACKEND"
ENV_RUST_BIN = "LEAN_KLONE_RUST_BIN"
VALID_SANDBOX_MODES = ("auto", "bwrap", "direct", "inbox")
SCRUBBED_SERVER_ENV_VARS = (
    "LEAN_SERVER_URL",
    "LEAN_SERVER_SOCKET",
    "LEAN_SERVER_TOKEN",
    "LEAN_SERVER_TOKEN_FILE",
)


def _scrub_rust_server_env(env: Mapping[str, str] | None) -> dict[str, str]:
    """Return a copy of `env` stripped of `LEAN_SERVER_*` vars so CLI flags are authoritative."""
    env_dict = dict(os.environ if env is None else env)
    for key in SCRUBBED_SERVER_ENV_VARS:
        env_dict.pop(key, None)
    return env_dict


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
    lsp_dependency_build_mode: str | None = None,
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
    seen_projects: dict[str, str] = {}
    for item in (*base_layers, *layers):
        spec = _normalize_project_spec(item)
        proj_name = spec.split("=", 1)[0]
        if proj_name in seen_projects:
            raise ValidationError(
                f"duplicate project/layer name {proj_name!r} for Rust lean-server "
                f"({seen_projects[proj_name]!r} and {item!r}); Rust --project names must be unique"
            )
        seen_projects[proj_name] = item
        argv += ["--project", spec]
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

    if lsp_dependency_build_mode is not None:
        dep_mode = lsp_dependency_build_mode.strip().lower()
        if dep_mode not in ("never", "once", "always"):
            raise ValidationError(
                f"--lsp-dependency-build-mode must be one of never, once, always; got {lsp_dependency_build_mode!r}"
            )
        argv += ["--lsp-dependency-build-mode", dep_mode]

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
        lsp_dependency_build_mode=getattr(args, "lsp_dependency_build_mode", None),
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
    env_dict = _scrub_rust_server_env(env)
    launcher = os.execvpe if exec_fn is None else exec_fn
    res = launcher(argv_list[0], argv_list, env_dict)
    return 0 if res is None else int(res)


def _normalize_exit_code(returncode: int) -> int:
    """Map `Popen.returncode` to a POSIX exit code (`128 + sig` for signal deaths)."""
    return 128 + (-returncode) if returncode < 0 else int(returncode)


def _resolve_bearer_token(
    token: str | None,
    token_file: Path | str | None,
) -> str | None:
    """Resolve optional HTTP bearer token for `/v1/health` polling (never persisted to discovery files)."""
    if token is not None and token_file is not None:
        raise ValidationError("--token and --token-file are mutually exclusive")
    if token is not None:
        cleaned = token.strip()
        if not cleaned:
            raise ValidationError("--token must not be empty")
        return cleaned
    if token_file is not None:
        raw = Path(token_file).read_text(encoding="utf-8").strip()
        return raw or None
    return None


def _resolve_health_endpoint(
    socket_path: Path | str | None,
    host: str | None,
    port: int | None,
) -> tuple[Path | None, str | None, str, str]:
    """Return `(client_socket, client_url, socket_path_field, endpoint_desc)`."""
    if socket_path is not None:
        sock = Path(socket_path)
        return sock, None, str(sock), str(sock)
    if host is not None or port is not None:
        raw_host = (host or "127.0.0.1").strip()
        connect_host = "127.0.0.1" if raw_host in ("", "0.0.0.0", "::", "[::]") else raw_host
        if ":" in connect_host and not connect_host.startswith("["):
            connect_host = f"[{connect_host}]"
        connect_port = 8765 if port is None else int(port)
        validate_positive_int(connect_port, "port")
        url = f"http://{connect_host}:{connect_port}"
        return None, url, url, url
    raise ValidationError("run_rust_daemon requires socket_path or host/port")


def _resolve_cpus(
    explicit_cpus: int | None,
    health_data: Mapping[str, Any],
    env: Mapping[str, str],
) -> int:
    if explicit_cpus is not None:
        validate_positive_int(explicit_cpus, "cpus")
        return int(explicit_cpus)
    health_cpus = health_data.get("cpus")
    if isinstance(health_cpus, int) and not isinstance(health_cpus, bool) and health_cpus > 0:
        return int(health_cpus)
    slurm_cpus = (env.get("SLURM_CPUS_PER_TASK") or "").strip()
    if slurm_cpus:
        try:
            parsed = int(slurm_cpus)
            if parsed > 0:
                return parsed
        except ValueError:
            pass
    if hasattr(os, "sched_getaffinity"):
        with contextlib.suppress(OSError):
            affinity = os.sched_getaffinity(0)
            if affinity:
                return len(affinity)
    return max(1, os.cpu_count() or 1)


def _fallback_layer_entries(
    base_layers: Sequence[str],
    layers: Sequence[str],
) -> list[dict[str, Any]]:
    """Build lightweight layer descriptors from CLI specs if `/v1/layers` is unavailable."""
    out: list[dict[str, Any]] = []
    for raw in (*base_layers, *layers):
        if "=" not in raw:
            continue
        left, path_str = raw.split("=", 1)
        if ":" in left:
            name, tc = left.split(":", 1)
        else:
            name, tc = left, ""
        name_clean = name.strip()
        path_clean = path_str.strip()
        if not name_clean or not path_clean:
            continue
        entry: dict[str, Any] = {"name": name_clean, "path": path_clean}
        if tc.strip():
            entry["toolchain"] = tc.strip()
        out.append(entry)
    return out


def _resolve_toolchains(
    health_data: Mapping[str, Any],
    layers_list: Sequence[Mapping[str, Any]],
    toolchains: Sequence[str],
    base_layers: Sequence[str],
    layers: Sequence[str],
) -> list[str]:
    tags: set[str] = set()
    raw_health_tcs = health_data.get("toolchains")
    if isinstance(raw_health_tcs, Sequence) and not isinstance(raw_health_tcs, (str, bytes)):
        for item in raw_health_tcs:
            if isinstance(item, str) and item.strip():
                tags.add(item.strip())
    for layer in layers_list:
        tc = layer.get("toolchain")
        if isinstance(tc, str) and tc.strip():
            tags.add(tc.strip())
    for raw in toolchains:
        if "=" in raw:
            tag = raw.split("=", 1)[0].strip()
            if tag:
                tags.add(tag)
    for raw in (*base_layers, *layers):
        if "=" in raw:
            left = raw.split("=", 1)[0]
            if ":" in left:
                tc = left.split(":", 1)[1].strip()
                if tc:
                    tags.add(tc)
    return sorted(tags)


def _build_discovery_payload(
    *,
    state: str,
    job_id: str,
    instance_id: str,
    host: str,
    socket_path: str,
    started_utc: str,
    walltime_s: int | None,
    cpus: int,
    mem_gb: int | None,
    toolchains: Sequence[str],
    layers: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    """Build a zero-secret `schema: 1` discovery payload matching `http_api.py`'s contract."""
    return {
        "schema": 1,
        "state": state,
        "backend": "rust",
        "job_id": job_id,
        "instance_id": instance_id,
        "host": host,
        "socket_path": socket_path,
        "started_utc": started_utc,
        "walltime_s": walltime_s,
        "cpus": cpus,
        "mem_gb": mem_gb,
        "toolchains": list(toolchains),
        "layers": [dict(item) for item in layers],
    }


def _atomic_write_json_0600(
    work_root: Path,
    destination: Path,
    payload: Mapping[str, Any],
) -> Path:
    """Atomically publish a `0600` JSON file via `atomic_publish_file`."""
    work_root.mkdir(parents=True, exist_ok=True)
    tmp = work_root / f".meta-{uuid.uuid4().hex[:8]}.json"
    try:
        tmp.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        os.chmod(tmp, 0o600)
        published = atomic_publish_file(tmp, destination)
        os.chmod(published, 0o600)
        return published
    finally:
        tmp.unlink(missing_ok=True)


def _write_rust_pointer_metadata(
    work_root: Path,
    pointer_file: Path,
    payload: Mapping[str, Any],
    *,
    only_if_owner: bool = False,
) -> Path | None:
    """Atomically publish a `0600` active-server pointer file with optional owner fencing."""
    if only_if_owner and not _pointer_matches_owner(
        pointer_file,
        job_id=str(payload["job_id"]),
        socket_path=str(payload["socket_path"]),
        instance_id=str(payload["instance_id"]),
    ):
        return None
    return _atomic_write_json_0600(work_root, pointer_file, payload)


def _terminate_child_safely(proc: subprocess.Popen[Any], *, grace_s: float = 5.0) -> None:
    if proc.poll() is not None:
        return
    with contextlib.suppress(ProcessLookupError, OSError):
        proc.terminate()
    try:
        proc.wait(timeout=grace_s)
    except subprocess.TimeoutExpired:
        with contextlib.suppress(ProcessLookupError, OSError):
            proc.kill()
        with contextlib.suppress(subprocess.TimeoutExpired):
            proc.wait(timeout=2.0)


def run_rust_daemon(
    argv: Sequence[str],
    *,
    work_root: Path | str,
    socket_path: Path | str | None = None,
    host: str | None = None,
    port: int | None = None,
    token: str | None = None,
    token_file: Path | str | None = None,
    ready_file: Path | str | None = None,
    pointer_file: Path | str | None = None,
    job_id: str = "local",
    walltime_s: int | None = None,
    mem_gb: int | None = None,
    cpus: int | None = None,
    toolchains: Sequence[str] = (),
    layers: Sequence[str] = (),
    base_layers: Sequence[str] = (),
    env: Mapping[str, str] | None = None,
    startup_timeout_s: float = 60.0,
    health_poll_interval_s: float = 0.05,
    shutdown_grace_s: float = 25.0,
    drain_poll_interval_s: float = 1.0,
    instance_id: str | None = None,
) -> int:
    """Supervise the Rust `lean-server` daemon with Slurm `.ready.json` & rollover pointer lifecycle.

    Spawns `argv` via `subprocess.Popen(..., start_new_session=True)` (inheriting stdout/stderr),
    polls `/v1/health` until `ok == True`, atomically publishes `0600` `schema: 1` `ready_file`
    and `pointer_file` metadata, forwards `SIGTERM`/`SIGINT` (marking `pointer_file`
    `state="draining"` owner-checked before forwarding and escalating to `SIGKILL` after
    `shutdown_grace_s`), observes `/v1/health` `state="draining"` transitions (e.g. from
    `POST /v1/admin/drain`), and marks `pointer_file` `state="stopped"` (owner-checked) and
    cleans up `ready_file` on exit.
    """
    argv_list = [str(a) for a in argv]
    if not argv_list:
        raise ValidationError("cannot run Rust daemon with empty argv")
    if pointer_file is not None and socket_path is None:
        raise ValidationError("--pointer-file requires --socket PATH")
    if startup_timeout_s <= 0:
        raise ValidationError(f"startup_timeout_s must be positive, got {startup_timeout_s}")
    if health_poll_interval_s <= 0:
        raise ValidationError(f"health_poll_interval_s must be positive, got {health_poll_interval_s}")
    if shutdown_grace_s <= 0:
        raise ValidationError(f"shutdown_grace_s must be positive, got {shutdown_grace_s}")
    if drain_poll_interval_s <= 0:
        raise ValidationError(f"drain_poll_interval_s must be positive, got {drain_poll_interval_s}")

    work_root_path = Path(work_root)
    client_socket, client_url, socket_path_str, endpoint_desc = _resolve_health_endpoint(
        socket_path, host, port
    )
    resolved_token = _resolve_bearer_token(token, token_file)
    ready_path = Path(ready_file) if ready_file is not None else None
    pointer_path = Path(pointer_file) if pointer_file is not None else None
    eff_job_id = (job_id or "local").strip() or "local"
    eff_instance_id = (instance_id or uuid.uuid4().hex).strip() or uuid.uuid4().hex
    started_utc = utc_now()
    env_dict = _scrub_rust_server_env(env)

    wake_r: int | None = None
    wake_w: int | None = None
    prev_term: Any = None
    prev_int: Any = None
    proc: subprocess.Popen[Any] | None = None
    ready_published = False
    pointer_published = False
    draining_marked = False
    shutdown_deadline: float | None = None
    published_payload: dict[str, Any] = {}

    if threading.current_thread() is threading.main_thread():
        wake_r, wake_w = os.pipe()
        os.set_blocking(wake_r, False)
        os.set_blocking(wake_w, False)

        def _on_signal(signum: int, _frame: Any) -> None:
            if wake_w is not None:
                with contextlib.suppress(OSError):
                    os.write(wake_w, bytes([signum & 0xFF]))

        prev_term = signal.signal(signal.SIGTERM, _on_signal)
        prev_int = signal.signal(signal.SIGINT, _on_signal)

    def _drain_signals() -> list[int]:
        if wake_r is None:
            return []
        sigs: list[int] = []
        while True:
            try:
                chunk = os.read(wake_r, 64)
            except BlockingIOError:
                break
            except OSError:
                break
            if not chunk:
                break
            sigs.extend(chunk)
        return sigs

    def _wait_slice(timeout_s: float) -> None:
        if timeout_s <= 0:
            return
        if wake_r is not None:
            with contextlib.suppress(InterruptedError, OSError):
                select.select([wake_r], [], [], timeout_s)
        else:
            time.sleep(timeout_s)

    def _forward_signal(signum: int) -> None:
        nonlocal draining_marked, shutdown_deadline
        if signum in (signal.SIGTERM, signal.SIGINT):
            if pointer_published and pointer_path is not None and not draining_marked:
                draining_marked = True
                with contextlib.suppress(Exception):
                    _write_rust_pointer_metadata(
                        work_root_path,
                        pointer_path,
                        {**published_payload, "state": "draining"},
                        only_if_owner=True,
                    )
            if shutdown_deadline is None:
                shutdown_deadline = time.monotonic() + shutdown_grace_s
        if proc is not None and proc.poll() is None:
            with contextlib.suppress(ProcessLookupError, OSError):
                proc.send_signal(signum)

    try:
        proc = subprocess.Popen(argv_list, env=env_dict, start_new_session=True)
        client = CompileServerClient(
            socket_path=client_socket,
            url=client_url,
            timeout=min(5.0, max(1.0, startup_timeout_s)),
            token=resolved_token,
        )

        # 1. Poll /v1/health until ok == True, guarding against early crash, signals, and timeout.
        deadline = time.monotonic() + startup_timeout_s
        health_data: dict[str, Any] | None = None
        last_err = "no response yet"
        signalled_during_startup = False

        while True:
            pending_sigs = _drain_signals()
            if pending_sigs:
                signalled_during_startup = True
                for sig in pending_sigs:
                    _forward_signal(sig)
                break

            rc = proc.poll()
            if rc is not None:
                exit_code = _normalize_exit_code(rc)
                if rc != 0:
                    print(
                        f"lean-klone: Rust lean-server exited before becoming healthy (exit code {exit_code})",
                        file=sys.stderr,
                    )
                    return exit_code
                raise RuntimeError("Rust lean-server exited with code 0 before /v1/health became ready")

            try:
                resp = client.health()
                if isinstance(resp, Mapping) and resp.get("ok") is True:
                    health_data = dict(resp)
                    break
                last_err = f"unexpected /v1/health payload: {resp!r}"
            except (OSError, http.client.HTTPException, ClientApiError, ValueError) as exc:
                last_err = f"{type(exc).__name__}: {exc}"

            remaining = deadline - time.monotonic()
            if remaining <= 0:
                _terminate_child_safely(proc)
                raise TimeoutError(
                    f"timed out after {startup_timeout_s:.1f}s waiting for Rust lean-server "
                    f"/v1/health at {endpoint_desc} (last error: {last_err})"
                )
            _wait_slice(min(health_poll_interval_s, remaining))

        # 2. Publish 0600 atomic schema: 1 discovery metadata once healthy.
        if not signalled_during_startup and health_data is not None:
            try:
                raw_layers = client.layers()
                layers_list: list[dict[str, Any]] = [
                    dict(item) for item in raw_layers if isinstance(item, Mapping)
                ]
            except Exception:
                layers_list = _fallback_layer_entries(base_layers, layers)

            raw_host = health_data.get("host")
            resolved_host = (
                raw_host.strip()
                if isinstance(raw_host, str) and raw_host.strip()
                else socket.gethostname()
            )
            resolved_cpus = _resolve_cpus(cpus, health_data, env_dict)
            resolved_toolchains = _resolve_toolchains(
                health_data, layers_list, toolchains, base_layers, layers
            )
            published_payload = _build_discovery_payload(
                state="ready",
                job_id=eff_job_id,
                instance_id=eff_instance_id,
                host=resolved_host,
                socket_path=socket_path_str,
                started_utc=started_utc,
                walltime_s=walltime_s,
                cpus=resolved_cpus,
                mem_gb=mem_gb,
                toolchains=resolved_toolchains,
                layers=layers_list,
            )
            if ready_path is not None:
                _atomic_write_json_0600(work_root_path, ready_path, published_payload)
                ready_published = True
            if pointer_path is not None:
                _write_rust_pointer_metadata(
                    work_root_path, pointer_path, published_payload, only_if_owner=False
                )
                pointer_published = True

        # 3. Supervise child process until exit, forwarding signals with bounded grace
        #    and polling /v1/health so /v1/admin/drain transitions pointer_file promptly.
        next_drain_poll = time.monotonic() + drain_poll_interval_s
        while proc.poll() is None:
            for sig in _drain_signals():
                _forward_signal(sig)
            if proc.poll() is not None:
                break

            now = time.monotonic()
            if shutdown_deadline is not None and now >= shutdown_deadline:
                _terminate_child_safely(proc, grace_s=min(0.05, shutdown_grace_s))
                break

            if (
                pointer_published
                and pointer_path is not None
                and not draining_marked
                and now >= next_drain_poll
            ):
                next_drain_poll = now + drain_poll_interval_s
                with contextlib.suppress(
                    OSError, http.client.HTTPException, ClientApiError, ValueError
                ):
                    resp = client.health()
                    if isinstance(resp, Mapping) and resp.get("state") == "draining":
                        draining_marked = True
                        with contextlib.suppress(Exception):
                            _write_rust_pointer_metadata(
                                work_root_path,
                                pointer_path,
                                {**published_payload, "state": "draining"},
                                only_if_owner=True,
                            )

            wait_s = 0.05
            if shutdown_deadline is not None:
                wait_s = min(wait_s, max(0.0, shutdown_deadline - time.monotonic()))
            _wait_slice(wait_s)

        return _normalize_exit_code(proc.wait())
    finally:
        if prev_term is not None:
            signal.signal(signal.SIGTERM, prev_term)
        if prev_int is not None:
            signal.signal(signal.SIGINT, prev_int)
        if wake_r is not None:
            with contextlib.suppress(OSError):
                os.close(wake_r)
        if wake_w is not None:
            with contextlib.suppress(OSError):
                os.close(wake_w)
        if proc is not None and proc.poll() is None:
            _terminate_child_safely(proc)
        if pointer_published and pointer_path is not None:
            with contextlib.suppress(Exception):
                _write_rust_pointer_metadata(
                    work_root_path,
                    pointer_path,
                    {**published_payload, "state": "stopped"},
                    only_if_owner=True,
                )
        if ready_published and ready_path is not None:
            with contextlib.suppress(OSError):
                ready_path.unlink(missing_ok=True)
