"""Ergonomic work-session client and project/layer/target discovery helpers for `lean_klone`."""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import socket
import time
import tomllib
from typing import TYPE_CHECKING, Any, Callable, Mapping, Sequence

from .packs import lean_file_to_module, manifest_pins_are_subset, read_manifest_package_pins
from .validation import ValidationError

if TYPE_CHECKING:
    from .client import CompileServerClient

_WS_SANITIZE_RE = re.compile(r"[^A-Za-z0-9._-]+")


def resolve_connection_args(
    *,
    socket_path: Path | str | None = None,
    url: str | None = None,
    env: Mapping[str, str] | None = None,
) -> tuple[Path | None, str | None]:
    """Resolve compile-server connection from explicit args or `LEAN_KLONE_SOCKET`/`LEAN_KLONE_URL`."""
    if socket_path is not None and url is not None:
        raise ValidationError("specify at most one of --socket or --url")
    if socket_path is not None:
        return Path(socket_path), None
    if url is not None:
        return None, url
    src = os.environ if env is None else env
    env_sock = (src.get("LEAN_KLONE_SOCKET") or "").strip()
    env_url = (src.get("LEAN_KLONE_URL") or "").strip()
    if env_sock and env_url:
        raise ValidationError("both LEAN_KLONE_SOCKET and LEAN_KLONE_URL are set; pass --socket or --url explicitly")
    if env_sock:
        return Path(env_sock), None
    if env_url:
        return None, env_url
    raise ValidationError(
        "compile-server endpoint required: pass --socket/--url or set LEAN_KLONE_SOCKET / LEAN_KLONE_URL"
    )


def find_project_root(start: Path | str | None = None) -> Path:
    """Walk upward from `start` (default CWD) to find the enclosing Lean 4 project root."""
    cur = Path.cwd().resolve() if start is None else Path(start).resolve()
    if cur.is_file():
        cur = cur.parent
    for candidate in (cur, *cur.parents):
        if (candidate / "lean-toolchain").is_file() and (
            (candidate / "lakefile.toml").is_file()
            or (candidate / "lakefile.lean").is_file()
            or (candidate / "lake-manifest.json").is_file()
        ):
            return candidate
    raise ValidationError(
        f"no Lean 4 project root (lean-toolchain + lakefile/lake-manifest.json) found at or above {cur}; "
        "pass --project explicitly"
    )


def read_toolchain_tag(project_dir: Path | str) -> str:
    """Parse `lean-toolchain` inside `project_dir` into a normalized tag (e.g. `v4.36.0`)."""
    tc_file = Path(project_dir) / "lean-toolchain"
    if not tc_file.is_file():
        raise ValidationError(f"missing lean-toolchain in {project_dir}")
    raw = tc_file.read_text(encoding="utf-8").strip().splitlines()
    if not raw or not raw[0].strip():
        raise ValidationError(f"empty lean-toolchain in {project_dir}")
    line = raw[0].strip()
    return line.split(":", 1)[1].strip() if ":" in line else line


def _read_project_package_name(project_dir: Path) -> str | None:
    manifest = project_dir / "lake-manifest.json"
    if manifest.is_file():
        try:
            data = json.loads(manifest.read_text(encoding="utf-8"))
            name = data.get("name")
            if isinstance(name, str) and name.strip():
                return name.strip().strip("«»")
        except Exception:
            pass
    lake_toml = project_dir / "lakefile.toml"
    if lake_toml.is_file():
        try:
            data = tomllib.loads(lake_toml.read_text(encoding="utf-8"))
            name = data.get("name")
            if isinstance(name, str) and name.strip():
                return name.strip().strip("«»")
        except Exception:
            pass
    return None


def _norm_token(text: str) -> str:
    return re.sub(r"[^a-z0-9]+", "", text.lower())


def derive_workspace_id(
    project_dir: Path | str,
    *,
    explicit: str | None = None,
    env: Mapping[str, str] | None = None,
) -> str:
    """Return explicit/`LEAN_KLONE_WORKSPACE` or a deterministic collision-free ID for `project_dir`."""
    if explicit:
        return explicit.strip()
    src = os.environ if env is None else env
    env_ws = (src.get("LEAN_KLONE_WORKSPACE") or "").strip()
    if env_ws:
        return env_ws
    resolved = Path(project_dir).resolve()
    raw_name = _read_project_package_name(resolved) or resolved.name or "ws"
    prefix = _WS_SANITIZE_RE.sub("-", raw_name).strip("-._")[:40] or "ws"
    digest = hashlib.sha256(f"{socket.gethostname()}:{resolved.as_posix()}".encode("utf-8")).hexdigest()[:8]
    return f"{prefix}-{digest}"


def select_base_layer(
    client: CompileServerClient,
    project_dir: Path | str,
    toolchain: str,
    *,
    explicit: str | None = None,
    env: Mapping[str, str] | None = None,
) -> str:
    """Resolve the registered base layer for `project_dir` and `toolchain`."""
    if explicit:
        return explicit.strip()
    src = os.environ if env is None else env
    env_layer = (src.get("LEAN_KLONE_LAYER") or "").strip()
    if env_layer:
        return env_layer

    all_layers = client.layers()
    matching = [row for row in all_layers if str(row.get("toolchain", "")) == toolchain]
    if len(matching) == 1:
        return str(matching[0]["name"])
    if not matching:
        avail = ", ".join(f"{r.get('name')}:{r.get('toolchain')}" for r in all_layers) or "(none)"
        raise ValidationError(
            f"no server base layer matches toolchain {toolchain!r} (available: {avail}); "
            "set LEAN_KLONE_LAYER or pass --layer"
        )

    resolved = Path(project_dir).resolve()
    candidates = [_read_project_package_name(resolved) or "", resolved.name]
    norm_candidates = [_norm_token(c) for c in candidates if _norm_token(c)]
    for cand in norm_candidates:
        narrowed = [
            row
            for row in matching
            if _norm_token(str(row.get("name", ""))).startswith(cand)
            or cand in _norm_token(str(row.get("name", "")))
        ]
        if len(narrowed) == 1:
            return str(narrowed[0]["name"])

    # Manifest-pin subset fallback: match any layer on this toolchain whose pinned packages
    # satisfy all `{pkg: rev}` pins in `project_dir/lake-manifest.json`.
    proj_pins = read_manifest_package_pins(resolved)
    if proj_pins:
        pin_matches = [
            row
            for row in matching
            if isinstance(row.get("packages"), Mapping)
            and manifest_pins_are_subset(proj_pins, row["packages"])
        ]
        if len(pin_matches) == 1:
            return str(pin_matches[0]["name"])
        if len(pin_matches) > 1:
            # Prefer a layer with the closest package count (fewest extra deps).
            pin_matches.sort(key=lambda r: len(r.get("packages") or {}))
            if len(pin_matches[0].get("packages") or {}) < len(pin_matches[1].get("packages") or {}):
                return str(pin_matches[0]["name"])

    names = ", ".join(str(r.get("name", "")) for r in matching)
    raise ValidationError(
        f"multiple server base layers match toolchain {toolchain!r} ({names}); "
        "set LEAN_KLONE_LAYER or pass --layer"
    )


def resolve_project_file(project_dir: Path | str, raw_path: str | Path) -> str:
    """Resolve a CWD-relative, project-relative, or absolute `.lean` path to a project-relative POSIX path."""
    root = Path(project_dir).resolve()
    p = Path(raw_path)
    if p.is_absolute():
        cand = p.resolve()
    else:
        by_root = (root / p).resolve()
        by_cwd = (Path.cwd() / p).resolve()
        if by_root.is_relative_to(root) and by_root.exists():
            cand = by_root
        elif by_cwd.is_relative_to(root) and by_cwd.exists():
            cand = by_cwd
        elif by_root.is_relative_to(root):
            cand = by_root
        else:
            cand = by_cwd
    if not cand.is_relative_to(root):
        raise ValidationError(f"path {raw_path!r} is outside project root {root}")
    return cand.relative_to(root).as_posix()


def resolve_build_target(project_dir: Path | str, raw_target: str) -> str:
    """Accept either a Lake module/target name (`Foo.Bar`) or a `.lean` file path (`src/Foo/Bar.lean`).

    Uses `lakefile.toml` source roots (`srcDir`) when resolving `.lean` paths so repos with moved
    library source roots map cleanly to Lake module names.
    """
    t = raw_target.strip()
    if not t:
        raise ValidationError("build target must be non-empty")
    if t.endswith(".lean") or "/" in t:
        rel = resolve_project_file(project_dir, t)
        mod = lean_file_to_module(project_dir, rel)
        if not mod:
            raise ValidationError(f"build target path must be a .lean file or Lake target name: {raw_target!r}")
        return mod
    return t


def parse_line_col(pos: str, col: int | None = None) -> tuple[int, int]:
    """Parse either `LINE:COL` (with `col=None`) or separate `LINE` and `COL` (1-indexed)."""
    if ":" in pos:
        if col is not None:
            raise ValidationError(f"unexpected extra column argument {col!r} when position {pos!r} already has ':'")
        left, right = pos.split(":", 1)
        try:
            line_num, col_num = int(left), int(right)
        except ValueError as exc:
            raise ValidationError(f"invalid LINE:COL position: {pos!r}") from exc
    else:
        if col is None:
            raise ValidationError(f"goal position requires LINE:COL or LINE COL, got {pos!r}")
        try:
            line_num, col_num = int(pos), int(col)
        except ValueError as exc:
            raise ValidationError(f"invalid LINE COL position: {pos!r} {col!r}") from exc
    if line_num < 1 or col_num < 1:
        raise ValidationError(f"line and col must be >= 1, got {line_num}:{col_num}")
    return line_num, col_num


@dataclass(frozen=True)
class WorkContext:
    """Resolved project + workspace + layer context for ergonomic `lean-klone work` commands."""

    project_dir: Path
    workspace_id: str
    toolchain: str
    base_layer: str
    excludes: tuple[str, ...] = ()
    allow_metadata_overlay: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "project_dir": str(self.project_dir),
            "workspace_id": self.workspace_id,
            "toolchain": self.toolchain,
            "base_layer": self.base_layer,
            "excludes": list(self.excludes),
            "allow_metadata_overlay": self.allow_metadata_overlay,
        }


class WorkClient:
    """Ergonomic, auto-syncing, retry-resilient wrapper over `CompileServerClient`."""

    def __init__(
        self,
        client: CompileServerClient,
        context: WorkContext,
        *,
        max_retries: int = 12,
    ) -> None:
        self.client = client
        self.context = context
        self.max_retries = max_retries

    @classmethod
    def discover(
        cls,
        client: CompileServerClient,
        *,
        project_dir: Path | str | None = None,
        workspace_id: str | None = None,
        toolchain: str | None = None,
        base_layer: str | None = None,
        exclude: Sequence[str] = (),
        allow_metadata_overlay: bool | None = None,
        env: Mapping[str, str] | None = None,
    ) -> WorkClient:
        root = find_project_root(project_dir)
        tc = toolchain.strip() if toolchain else read_toolchain_tag(root)
        ws = derive_workspace_id(root, explicit=workspace_id, env=env)
        layer = select_base_layer(client, root, tc, explicit=base_layer, env=env)
        overlay = bool(allow_metadata_overlay) if allow_metadata_overlay is not None else False
        if allow_metadata_overlay is None:
            for row in client.layers():
                if row.get("name") == layer and row.get("toolchain") == tc:
                    overlay = bool(row.get("allow_metadata_overlay", False))
                    break
        ctx = WorkContext(
            project_dir=root,
            workspace_id=ws,
            toolchain=tc,
            base_layer=layer,
            excludes=tuple(exclude),
            allow_metadata_overlay=overlay,
        )
        return cls(client, ctx)

    def _call_with_retry(
        self,
        op_fn: Callable[[], dict[str, Any]],
        *,
        allow_resync: bool = True,
    ) -> dict[str, Any]:
        resynced = False
        for attempt in range(self.max_retries):
            try:
                return op_fn()
            except ClientApiError as exc:
                if allow_resync and exc.status == 404 and exc.code == "workspace_not_found" and not resynced:
                    resynced = True
                    self.sync()
                    continue
                if exc.retryable and attempt + 1 < self.max_retries:
                    time.sleep(min(2.0, 0.25 * (attempt + 1)))
                    continue
                raise
        raise RuntimeError("unreachable retry exhaustion")

    def sync(self, *, cancel_active_builds: bool = False) -> dict[str, Any]:
        return self._call_with_retry(
            lambda: self.client.sync(
                self.context.workspace_id,
                self.context.project_dir,
                toolchain=self.context.toolchain,
                base_layer=self.context.base_layer,
                exclude=self.context.excludes,
                cancel_active_builds=cancel_active_builds,
                allow_metadata_overlay=self.context.allow_metadata_overlay,
                use_stat_cache=True,
            ),
            allow_resync=False,
        )

    def analyze(
        self,
        files: Sequence[str | Path] | None = None,
        *,
        auto_sync: bool = True,
    ) -> dict[str, Any]:
        rel_files = [resolve_project_file(self.context.project_dir, f) for f in files] if files else None
        if auto_sync:
            self.sync()
        return self._call_with_retry(
            lambda: self.client.analyze(self.context.workspace_id, files=rel_files),
            allow_resync=True,
        )

    def axioms(
        self,
        module: str,
        declarations: Sequence[str],
        *,
        timeout_s: float = 60.0,
        auto_sync: bool = False,
    ) -> dict[str, Any]:
        norm_mod = resolve_build_target(self.context.project_dir, module)
        if auto_sync:
            self.sync()
        return self._call_with_retry(
            lambda: self.client.axioms(
                self.context.workspace_id,
                norm_mod,
                declarations,
                timeout_s=timeout_s,
            ),
            allow_resync=False,
        )

    def promote_layer(self, *, name: str | None = None) -> dict[str, Any]:
        return self._call_with_retry(
            lambda: self.client.promote_layer(self.context.workspace_id, name=name),
            allow_resync=False,
        )

    def check(
        self,
        files: Sequence[str | Path],
        *,
        timeout_s: float = 120.0,
        auto_sync: bool = True,
    ) -> dict[str, Any]:
        rel_files = [resolve_project_file(self.context.project_dir, f) for f in files]
        if auto_sync:
            self.sync()
        return self._call_with_retry(
            lambda: self.client.check(self.context.workspace_id, rel_files, timeout_s=timeout_s),
            allow_resync=True,
        )

    def goal(
        self,
        file_path: str | Path,
        line: int,
        col: int,
        *,
        timeout_s: float = 30.0,
        auto_sync: bool = True,
    ) -> dict[str, Any]:
        rel = resolve_project_file(self.context.project_dir, file_path)
        if auto_sync:
            self.sync()
        return self._call_with_retry(
            lambda: self.client.goal(self.context.workspace_id, rel, line, col, timeout_s=timeout_s),
            allow_resync=True,
        )

    def build(
        self,
        targets: Sequence[str] = (),
        *,
        old: bool = True,
        supersede: bool = True,
        timeout_s: float | None = None,
        wait: bool = True,
        poll_interval_s: float = 0.3,
        on_log: Callable[[str], None] | None = None,
        auto_sync: bool = True,
        invalidate_dependents_of: Sequence[str | Path] | None = None,
    ) -> dict[str, Any]:
        norm_targets = [resolve_build_target(self.context.project_dir, t) for t in targets]
        norm_inv = (
            [resolve_project_file(self.context.project_dir, f) for f in invalidate_dependents_of]
            if invalidate_dependents_of is not None
            else None
        )
        if auto_sync:
            self.sync(cancel_active_builds=supersede)
        info = self._call_with_retry(
            lambda: self.client.submit_build(
                self.context.workspace_id,
                targets=norm_targets,
                old=old,
                timeout_s=timeout_s,
                supersede=supersede,
                invalidate_dependents_of=norm_inv,
            ),
            allow_resync=True,
        )
        if not wait:
            return info
        return self.client.wait_build(
            info["build_id"],
            poll_interval_s=poll_interval_s,
            on_log=on_log,
        )

    def clean(self) -> dict[str, Any]:
        try:
            return self.client.delete_workspace(self.context.workspace_id)
        except ClientApiError as exc:
            if exc.status == 404 and exc.code == "workspace_not_found":
                return {"ok": True, "deleted": self.context.workspace_id, "already_absent": True}
            raise

    def close(self) -> dict[str, Any]:
        return self.clean()

    def status(self) -> dict[str, Any]:
        health = self.client.health()
        workspaces = self.client.list_workspaces()
        mine = next((w for w in workspaces if w.get("workspace_id") == self.context.workspace_id), None)
        return {
            "ok": True,
            "context": self.context.to_dict(),
            "workspace": mine,
            "server": health,
        }


# Imported after definitions to allow safe bidirectional re-export from `lean_klone.client`.
from .client import ClientApiError  # noqa: E402
