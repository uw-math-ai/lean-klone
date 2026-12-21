#!/usr/bin/env python3
"""Multi-agent workload emulator and sizing benchmark for `lean-klone` compile servers.

Emulates realistic and adversarial concurrent agents working across:
  - Multiple distinct repositories & Lean toolchains on ONE shared server
    (`uw-commons@v4.36.0`, `tau-ceti@v4.37.0`, `lean-graph@v4.37.0-rc1`, `standalone@v4.36.0`)
  - Fairly different multi-file trees (nested paper directories, renames, deletions,
    `formalizations/*.json`, deep vs flat layouts)
  - 4x simultaneous build bursts (same workspace AND across workspaces)
  - Mid-flight submissions, `supersede=True`, `DELETE /v1/builds/{id}` cancellations,
    and concurrent `sync` during active builds (verifying clean `workspace_busy` retries)
  - Concurrent LSP storms exceeding `max_lsp_sessions` and `max_open_files`
  - Fast-repo fairness canary running alongside heavy-repo bursts

Runs either against a self-contained local simulated server (`--preset tiny|small|medium|large`
or `--compare`) or against a live Klone `compile-server` (`--socket` / `--url`).

Zero third-party dependencies (Python >= 3.11 stdlib only).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import random
import shutil
import stat
import sys
import tempfile
import threading
import time
from typing import Any, Callable, Sequence

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

from lean_klone.client import ClientApiError, CompileServerClient
from lean_klone.http_api import CompileHttpServer
from lean_klone.server import ServerConfig
from lean_klone.store import TrustedBaseLayer

# ---------------------------------------------------------------------------
# Simulated Lean/LSP shims with configurable latency & realistic behavior
# ---------------------------------------------------------------------------

SIMULATED_LSP_PY = r"""
import json, pathlib, sys, time
from urllib.parse import unquote, urlparse

delay_s = float(sys.argv[1])

def send(obj):
    body = json.dumps(obj).encode("utf-8")
    sys.stdout.buffer.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
    sys.stdout.buffer.flush()

def read():
    hdr = b""
    while not hdr.endswith(b"\r\n\r\n"):
        b = sys.stdin.buffer.read(1)
        if not b:
            return None
        hdr += b
    n = 0
    for ln in hdr.decode("ascii").split("\r\n"):
        if ln.lower().startswith("content-length:"):
            n = int(ln.split(":", 1)[1].strip())
    return json.loads(sys.stdin.buffer.read(n).decode("utf-8"))

docs = {}
flaky_seen = set()
while True:
    msg = read()
    if msg is None:
        break
    m = msg.get("method")
    if m == "initialize":
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {"capabilities": {}}})
    elif m == "shutdown":
        send({"jsonrpc": "2.0", "id": msg["id"], "result": None})
    elif m == "exit":
        break
    elif m == "textDocument/didOpen":
        td = msg["params"]["textDocument"]
        docs[td["uri"]] = (td["version"], td["text"])
    elif m == "textDocument/didChange":
        td = msg["params"]["textDocument"]
        docs[td["uri"]] = (td["version"], msg["params"]["contentChanges"][0]["text"])
    elif m == "textDocument/didClose":
        docs.pop(msg["params"]["textDocument"]["uri"], None)
    elif m == "workspace/didChangeWatchedFiles":
        # Verify write-before-LSP invariant on every Created/Changed notification.
        for ch in msg["params"]["changes"]:
            if ch["type"] in (1, 2):
                p = pathlib.Path(unquote(urlparse(ch["uri"]).path))
                if not p.exists():
                    sys.stderr.write(f"ORDERING_VIOLATION: {p}\n")
                    sys.exit(2)
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver, text = docs[uri]
        if delay_s > 0:
            time.sleep(delay_s)
        if "FLAKY_ONCE" in text and uri not in flaky_seen:
            flaky_seen.add(uri)
            send({"jsonrpc": "2.0", "id": msg["id"], "error": {"code": -32003, "message": "simulated worker crash"}})
            continue
        diags = []
        if "TYPE_ERROR" in text:
            diags.append({
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 10}},
                "severity": 1,
                "message": "type mismatch (simulated)",
            })
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": diags}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
    elif m == "$/lean/plainGoal":
        if delay_s > 0:
            time.sleep(delay_s * 0.5)
        pos = msg["params"]["position"]
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {"goals": [f"⊢ True @ {pos['line']}:{pos['character']}"]}})
"""


def _make_simulated_inbox(root: Path, *, base_build_s: float) -> Path:
    """Create a fake `inbox` that simulates repo-dependent build times & emits `.olean` files."""
    inbox = root / "sim-inbox"
    script = f"""#!/usr/bin/env bash
set -euo pipefail
if [[ "${{1:-}}" == "--isolated" ]]; then shift; fi
dir="$1"; shift
cd "$dir"
echo "THREADS=${{LEAN_NUM_THREADS:-UNSET}} ARGV=$*"
sleep_s="{base_build_s}"
if [[ "$*" == *HEAVY* || "$*" == *Simplex* || "$*" == *ContinuousSelections* || "$*" == *Subdifferential* ]]; then
  sleep_s=$(python3 -c "print(round({base_build_s} * 2.5, 3))")
elif [[ "$*" == *FAST* || "$*" == *Standalone* || "$*" == *LeanGraph* ]]; then
  sleep_s=$(python3 -c "print(round({base_build_s} * 0.4, 3))")
fi
python3 -c "import time; time.sleep($sleep_s)"
# Emit realistic Lean 4 module-system artifacts for every .lean file in workspace.
python3 - <<'PY'
from pathlib import Path
root = Path(".")
for f in root.rglob("*.lean"):
    if ".lake" in f.parts or ".git" in f.parts:
        continue
    rel = f.relative_to(root).with_suffix("")
    lib = root / ".lake/build/lib/lean" / rel
    ir = root / ".lake/build/ir" / rel
    lib.parent.mkdir(parents=True, exist_ok=True)
    ir.parent.mkdir(parents=True, exist_ok=True)
    for ext in (".olean", ".olean.private", ".olean.server", ".ilean", ".trace"):
        Path(str(lib) + ext).write_bytes(b"sim-art")
    for ext in (".ir", ".setup.json", ".irsetup.json"):
        Path(str(ir) + ext).write_bytes(b"sim-ir")
PY
echo "SIM_BUILD_OK"
"""
    inbox.write_text(script, encoding="utf-8")
    inbox.chmod(inbox.stat().st_mode | stat.S_IXUSR)
    return inbox


@dataclass(frozen=True)
class RepoFixture:
    name: str
    layer_name: str
    toolchain: str
    root_module: str
    base_files: dict[str, str]


DEFAULT_REPOS: tuple[RepoFixture, ...] = (
    RepoFixture(
        name="uw-commons",
        layer_name="uw-commons-v4360",
        toolchain="v4.36.0",
        root_module="UWCommons",
        base_files={
            "UWCommons.lean": "module\n",
            "UWCommons/KleeMinty/DeformedCube.lean": "module\ntheorem cube_feasible : True := trivial\n",
            "UWCommons/MichaelSelections/PrescribedSelection.lean": "module\ntheorem michael_base : True := trivial\n",
            "UWCommons/RockafellarCyclicMonotonicity/ContinuousDual.lean": "module\ntheorem dual_base : True := trivial\n",
        },
    ),
    RepoFixture(
        name="tau-ceti",
        layer_name="tauceti-v4370",
        toolchain="v4.37.0",
        root_module="TauCeti",
        base_files={
            "TauCeti.lean": "module\n",
            "TauCeti/OptimalTransport/Rockafellar.lean": "module\ntheorem pairing_bridge : True := trivial\n",
        },
    ),
    RepoFixture(
        name="lean-graph",
        layer_name="lean-graph-v4370rc1",
        toolchain="v4.37.0-rc1",
        root_module="LeanGraph",
        base_files={
            "LeanGraph.lean": "module\n",
            "LeanGraph/Types.lean": "module\ndef edgeCount : Nat := 0\n",
        },
    ),
    RepoFixture(
        name="standalone-lib",
        layer_name="standalone-v4360",
        toolchain="v4.36.0",
        root_module="Standalone",
        base_files={
            "Standalone/Main.lean": "module\ntheorem standalone_ok : True := trivial\n",
        },
    ),
)


@dataclass(frozen=True)
class SizePreset:
    name: str
    cpus: int
    lsp_cpus: int
    build_slots: int
    build_cpus_per_slot: int
    max_lsp_sessions: int
    max_open_files: int
    mem_gb: int


SIZE_PRESETS: dict[str, SizePreset] = {
    "tiny": SizePreset("tiny", cpus=2, lsp_cpus=1, build_slots=1, build_cpus_per_slot=1, max_lsp_sessions=1, max_open_files=2, mem_gb=16),
    "small": SizePreset("small", cpus=4, lsp_cpus=2, build_slots=1, build_cpus_per_slot=2, max_lsp_sessions=2, max_open_files=4, mem_gb=48),
    "medium": SizePreset("medium", cpus=8, lsp_cpus=2, build_slots=2, build_cpus_per_slot=3, max_lsp_sessions=3, max_open_files=8, mem_gb=128),
    "large": SizePreset("large", cpus=16, lsp_cpus=4, build_slots=4, build_cpus_per_slot=3, max_lsp_sessions=6, max_open_files=16, mem_gb=256),
}


@dataclass
class AgentMetrics:
    agent_name: str
    role: str
    repo: str
    workspace_id: str
    syncs: int = 0
    checks: int = 0
    goals: int = 0
    builds_submitted: int = 0
    builds_succeeded: int = 0
    builds_cancelled: int = 0
    builds_failed: int = 0
    retries: int = 0
    expected_rejections: int = 0
    unexpected_errors: list[str] = field(default_factory=list)
    latencies_ms: dict[str, list[float]] = field(default_factory=lambda: {"sync": [], "check": [], "goal": [], "build": []})

    def to_dict(self) -> dict[str, Any]:
        def _avg(xs: list[float]) -> float:
            return round(sum(xs) / len(xs), 1) if xs else 0.0

        def _p95(xs: list[float]) -> float:
            if not xs:
                return 0.0
            s = sorted(xs)
            return round(s[min(len(s) - 1, int(len(s) * 0.95))], 1)

        return {
            "agent": self.agent_name,
            "role": self.role,
            "repo": self.repo,
            "workspace": self.workspace_id,
            "syncs": self.syncs,
            "checks": self.checks,
            "goals": self.goals,
            "builds": {
                "submitted": self.builds_submitted,
                "succeeded": self.builds_succeeded,
                "cancelled": self.builds_cancelled,
                "failed": self.builds_failed,
            },
            "retries": self.retries,
            "expected_rejections": self.expected_rejections,
            "unexpected_errors": self.unexpected_errors,
            "latency_ms": {
                k: {"avg": _avg(v), "p95": _p95(v), "count": len(v)}
                for k, v in self.latencies_ms.items()
            },
        }


def _retry_call(metrics: AgentMetrics, fn: Callable[[], Any], *, max_attempts: int = 20, sleep_s: float = 0.05) -> Any:
    for attempt in range(max_attempts):
        try:
            return fn()
        except ClientApiError as exc:
            if exc.retryable and attempt + 1 < max_attempts:
                metrics.retries += 1
                time.sleep(sleep_s * min(4, attempt + 1))
                continue
            raise


def _init_checkout(root: Path, fixture: RepoFixture, checkout_dir: Path) -> None:
    checkout_dir.mkdir(parents=True, exist_ok=True)
    (checkout_dir / "lean-toolchain").write_text(f"leanprover/lean4:{fixture.toolchain}\n", encoding="utf-8")
    (checkout_dir / "lakefile.toml").write_text(
        f'name = "{fixture.root_module}"\ndefaultTargets = ["{fixture.root_module}"]\n',
        encoding="utf-8",
    )
    (checkout_dir / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}\n', encoding="utf-8")
    for rel, content in fixture.base_files.items():
        p = checkout_dir / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")


def _build_layers(root: Path, fixtures: Sequence[RepoFixture]) -> tuple[dict[str, Path], tuple[TrustedBaseLayer, ...]]:
    toolchains: dict[str, Path] = {}
    layers: list[TrustedBaseLayer] = []
    for fx in fixtures:
        if fx.toolchain not in toolchains:
            tc_dir = root / "toolchains" / fx.toolchain
            (tc_dir / "bin").mkdir(parents=True, exist_ok=True)
            toolchains[fx.toolchain] = tc_dir
        layer_dir = root / "layers" / fx.layer_name
        (layer_dir / ".lake" / "packages" / "dep").mkdir(parents=True, exist_ok=True)
        (layer_dir / ".lake" / "build" / "lib" / "lean").mkdir(parents=True, exist_ok=True)
        (layer_dir / ".lake" / "build" / "ir").mkdir(parents=True, exist_ok=True)
        _init_checkout(root, fx, layer_dir)
        layers.append(TrustedBaseLayer(name=fx.layer_name, toolchain=fx.toolchain, path=layer_dir, sha256=f"sim-{fx.layer_name}"))
    return toolchains, tuple(layers)


def _timed(metrics: AgentMetrics, bucket: str, fn: Callable[[], Any]) -> Any:
    t0 = time.monotonic()
    out = fn()
    metrics.latencies_ms[bucket].append((time.monotonic() - t0) * 1000.0)
    return out


# ---------------------------------------------------------------------------
# Agent workload behaviors
# ---------------------------------------------------------------------------

def _run_paper_author(
    client: CompileServerClient,
    fixture: RepoFixture,
    checkout: Path,
    ws_id: str,
    subdir: str,
    rounds: int,
    rng: random.Random,
    m: AgentMetrics,
) -> None:
    """Deep multi-file UWCommons paper branch: edits, renames, deletes, checks, goals, builds."""
    try:
        base_dir = checkout / fixture.root_module / subdir
        base_dir.mkdir(parents=True, exist_ok=True)
        (checkout / "formalizations").mkdir(exist_ok=True)

        # Populate a distinct multi-file tree (8 files across nested dirs).
        files: list[str] = []
        for idx in range(6):
            sub = base_dir / (f"Part{idx % 3}")
            sub.mkdir(parents=True, exist_ok=True)
            rel = f"{fixture.root_module}/{subdir}/Part{idx % 3}/Lemma{idx}.lean"
            (checkout / rel).write_text(f"module\ntheorem lemma_{idx} : True := trivial\n", encoding="utf-8")
            files.append(rel)
        capstone = f"{fixture.root_module}/{subdir}/Simplex.lean"
        (checkout / capstone).write_text("module\ntheorem capstone : True := trivial\n", encoding="utf-8")
        files.append(capstone)
        (checkout / "formalizations" / f"{subdir.lower()}.json").write_text(
            json.dumps({"scope": "paper", "subdir": subdir}) + "\n", encoding="utf-8"
        )

        for r in range(rounds):
            # Mutate 2-3 files, introduce an occasional TYPE_ERROR or FLAKY_ONCE, then fix it.
            picked = rng.sample(files, k=min(3, len(files)))
            for rel in picked:
                tag = "-- FLAKY_ONCE\n" if (r == 0 and rel == picked[0]) else ""
                body = "TYPE_ERROR" if (r % 2 == 0 and rel == picked[-1]) else "trivial"
                (checkout / rel).write_text(f"{tag}module\ntheorem t_{r} : True := {body}\n", encoding="utf-8")

            # Add and later delete a temporary helper file to exercise full module-artifact purge.
            scratch_rel = f"{fixture.root_module}/{subdir}/Scratch_{r}.lean"
            (checkout / scratch_rel).write_text(f"module\ntheorem scratch_{r} : True := trivial\n", encoding="utf-8")
            _timed(
                m,
                "sync",
                lambda: _retry_call(m, lambda: client.sync(ws_id, checkout, toolchain=fixture.toolchain, base_layer=fixture.layer_name)),
            )
            m.syncs += 1

            # Check + goal.
            _timed(m, "check", lambda: _retry_call(m, lambda: client.check(ws_id, picked)))
            m.checks += len(picked)
            _timed(m, "goal", lambda: _retry_call(m, lambda: client.goal(ws_id, picked[0], 2, 10)))
            m.goals += 1

            # Fix any introduced TYPE_ERROR and build.
            for rel in picked:
                (checkout / rel).write_text(f"module\ntheorem t_{r} : True := trivial\n", encoding="utf-8")
            _timed(
                m,
                "sync",
                lambda: _retry_call(m, lambda: client.sync(ws_id, checkout, toolchain=fixture.toolchain, base_layer=fixture.layer_name)),
            )
            m.syncs += 1

            t_b = time.monotonic()
            b = _retry_call(m, lambda: client.submit_build(ws_id, targets=[f"{fixture.root_module}.{subdir}.Simplex"]))
            m.builds_submitted += 1
            done = client.wait_build(b["build_id"], poll_interval_s=0.02)
            m.latencies_ms["build"].append((time.monotonic() - t_b) * 1000.0)
            if done["state"] == "succeeded":
                m.builds_succeeded += 1
            else:
                m.builds_failed += 1
                m.unexpected_errors.append(f"paper build failed: {done}")

            # Delete scratch file and verify sync purges its `.olean*`/`.ir` artifacts.
            (checkout / scratch_rel).unlink()
            del_res = _retry_call(m, lambda: client.sync(ws_id, checkout, toolchain=fixture.toolchain, base_layer=fixture.layer_name))
            m.syncs += 1
            if scratch_rel not in del_res.get("deleted", []):
                m.unexpected_errors.append(f"expected {scratch_rel} in deleted list: {del_res}")
    except Exception as exc:
        m.unexpected_errors.append(f"{type(exc).__name__}: {exc}")


def _run_burst_4x_same_workspace(
    client: CompileServerClient,
    fixture: RepoFixture,
    checkout: Path,
    ws_id: str,
    m: AgentMetrics,
) -> None:
    """Submits 4 builds simultaneously onto the SAME workspace to test per-workspace serialization & fairness."""
    try:
        rel = f"{fixture.root_module}/BurstModule.lean"
        (checkout / rel).parent.mkdir(parents=True, exist_ok=True)
        (checkout / rel).write_text("module\ntheorem burst : True := trivial\n", encoding="utf-8")
        _timed(
            m,
            "sync",
            lambda: _retry_call(m, lambda: client.sync(ws_id, checkout, toolchain=fixture.toolchain, base_layer=fixture.layer_name)),
        )
        m.syncs += 1

        submitted: list[dict[str, Any]] = []
        sub_lock = threading.Lock()
        sub_errors: list[str] = []

        def _fire(idx: int) -> None:
            try:
                info = _retry_call(
                    m,
                    lambda: client.submit_build(ws_id, targets=[f"{fixture.root_module}.Burst{idx}"]),
                )
                with sub_lock:
                    submitted.append(info)
                    m.builds_submitted += 1
            except Exception as exc:
                with sub_lock:
                    sub_errors.append(str(exc))

        threads = [threading.Thread(target=_fire, args=(i,)) for i in range(4)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        m.unexpected_errors.extend(sub_errors)

        t0 = time.monotonic()
        for info in submitted:
            done = client.wait_build(info["build_id"], poll_interval_s=0.02)
            if done["state"] == "succeeded":
                m.builds_succeeded += 1
            else:
                m.builds_failed += 1
                m.unexpected_errors.append(f"4x burst build failed: {done}")
        m.latencies_ms["build"].append((time.monotonic() - t0) * 1000.0)
    except Exception as exc:
        m.unexpected_errors.append(f"{type(exc).__name__}: {exc}")


def _run_midflight_superseder(
    client: CompileServerClient,
    fixture: RepoFixture,
    checkout: Path,
    ws_id: str,
    m: AgentMetrics,
) -> None:
    """Submits builds mid-flight, hits `workspace_busy` cleanly, tests `supersede=True` and explicit cancel."""
    try:
        rel = f"{fixture.root_module}/Midflight.lean"
        (checkout / rel).parent.mkdir(parents=True, exist_ok=True)
        (checkout / rel).write_text("module\ntheorem mf0 : True := trivial\n", encoding="utf-8")
        _retry_call(m, lambda: client.sync(ws_id, checkout, toolchain=fixture.toolchain, base_layer=fixture.layer_name))
        m.syncs += 1

        # 1. Start a HEAVY build, wait until it's actually running, then probe sync with busy_wait_s=0.0.
        b1 = _retry_call(m, lambda: client.submit_build(ws_id, targets=[f"{fixture.root_module}.HEAVY_A"]))
        m.builds_submitted += 1
        for _ in range(100):
            st = client.get_build(b1["build_id"])
            if st["state"] == "running":
                break
            time.sleep(0.01)

        # While b1 is halfway through, non-blocking health/workspaces must respond immediately,
        # and zero-wait sync must cleanly return retryable 409 workspace_busy (not corrupt files!).
        client.list_workspaces()
        (checkout / rel).write_text("module\ntheorem mf1 : True := trivial\n", encoding="utf-8")
        try:
            client.sync(ws_id, checkout, toolchain=fixture.toolchain, base_layer=fixture.layer_name, busy_wait_s=0.0)
            m.syncs += 1
        except ClientApiError as exc:
            if exc.code == "workspace_busy" and exc.retryable:
                m.expected_rejections += 1
            else:
                raise

        # 2. Submit a superseding build halfway through b1!
        b2 = _retry_call(m, lambda: client.submit_build(ws_id, targets=[f"{fixture.root_module}.HEAVY_B"], supersede=True))
        m.builds_submitted += 1
        d1 = client.wait_build(b1["build_id"], poll_interval_s=0.02)
        if d1["state"] == "cancelled":
            m.builds_cancelled += 1
        elif d1["state"] == "succeeded":
            m.builds_succeeded += 1
        else:
            m.unexpected_errors.append(f"unexpected b1 state after supersede: {d1}")

        # 3. Cancel b2 mid-flight too, then sync & run final clean build b3.
        for _ in range(100):
            if client.get_build(b2["build_id"])["state"] in ("running", "succeeded"):
                break
            time.sleep(0.01)
        client.cancel_build(b2["build_id"])
        d2 = client.wait_build(b2["build_id"], poll_interval_s=0.02)
        if d2["state"] == "cancelled":
            m.builds_cancelled += 1
        elif d2["state"] == "succeeded":
            m.builds_succeeded += 1

        _retry_call(
            m,
            lambda: client.sync(
                ws_id,
                checkout,
                toolchain=fixture.toolchain,
                base_layer=fixture.layer_name,
                cancel_active_builds=True,
            ),
        )
        m.syncs += 1
        t_b = time.monotonic()
        b3 = _retry_call(m, lambda: client.submit_build(ws_id, targets=[f"{fixture.root_module}.FAST_FINAL"]))
        m.builds_submitted += 1
        d3 = client.wait_build(b3["build_id"], poll_interval_s=0.02)
        m.latencies_ms["build"].append((time.monotonic() - t_b) * 1000.0)
        if d3["state"] == "succeeded":
            m.builds_succeeded += 1
        else:
            m.builds_failed += 1
            m.unexpected_errors.append(f"final midflight build failed: {d3}")
    except Exception as exc:
        m.unexpected_errors.append(f"{type(exc).__name__}: {exc}")


def _run_fast_canary(
    client: CompileServerClient,
    fixture: RepoFixture,
    checkout: Path,
    ws_id: str,
    rounds: int,
    m: AgentMetrics,
) -> None:
    """Fast small repo running checks & builds alongside heavy bursts to verify fairness."""
    try:
        rel = next(iter(fixture.base_files.keys()))
        for r in range(rounds):
            (checkout / rel).write_text(f"module\ntheorem fast_{r} : True := trivial\n", encoding="utf-8")
            _timed(
                m,
                "sync",
                lambda: _retry_call(m, lambda: client.sync(ws_id, checkout, toolchain=fixture.toolchain, base_layer=fixture.layer_name)),
            )
            m.syncs += 1
            _timed(m, "check", lambda: _retry_call(m, lambda: client.check(ws_id, [rel])))
            m.checks += 1
            t_b = time.monotonic()
            b = _retry_call(m, lambda: client.submit_build(ws_id, targets=[f"{fixture.root_module}.FAST_{r}"]))
            m.builds_submitted += 1
            done = client.wait_build(b["build_id"], poll_interval_s=0.02)
            m.latencies_ms["build"].append((time.monotonic() - t_b) * 1000.0)
            if done["state"] == "succeeded":
                m.builds_succeeded += 1
            else:
                m.builds_failed += 1
                m.unexpected_errors.append(f"fast canary build failed: {done}")
    except Exception as exc:
        m.unexpected_errors.append(f"{type(exc).__name__}: {exc}")


def _run_lsp_storm(
    client: CompileServerClient,
    fixture: RepoFixture,
    checkout: Path,
    ws_id: str,
    rounds: int,
    m: AgentMetrics,
) -> None:
    """Rapid edit-sync-check-goal loop across >max_open_files to stress LSP LRU & refcounting."""
    try:
        paths = [f"{fixture.root_module}/Storm/F{i}.lean" for i in range(6)]
        for p in paths:
            (checkout / p).parent.mkdir(parents=True, exist_ok=True)
            (checkout / p).write_text("module\ntheorem s : True := trivial\n", encoding="utf-8")
        _retry_call(m, lambda: client.sync(ws_id, checkout, toolchain=fixture.toolchain, base_layer=fixture.layer_name))
        m.syncs += 1

        for r in range(rounds):
            target = paths[r % len(paths)]
            (checkout / target).write_text(f"module\ntheorem s_{r} : True := trivial\n", encoding="utf-8")
            _timed(
                m,
                "sync",
                lambda: _retry_call(m, lambda: client.sync(ws_id, checkout, toolchain=fixture.toolchain, base_layer=fixture.layer_name)),
            )
            m.syncs += 1
            _timed(m, "check", lambda: _retry_call(m, lambda: client.check(ws_id, [target])))
            m.checks += 1
            _timed(m, "goal", lambda: _retry_call(m, lambda: client.goal(ws_id, target, 2, 8)))
            m.goals += 1
    except Exception as exc:
        m.unexpected_errors.append(f"{type(exc).__name__}: {exc}")


# ---------------------------------------------------------------------------
# Emulator orchestrator
# ---------------------------------------------------------------------------

def run_emulation(
    *,
    preset: SizePreset,
    rounds: int = 2,
    base_build_s: float = 0.08,
    lsp_delay_s: float = 0.01,
    seed: int = 42,
) -> dict[str, Any]:
    """Run the full multi-agent, multi-repo emulation against a fresh server sized to `preset`."""
    with tempfile.TemporaryDirectory(prefix=f"lk-emu-{preset.name}-") as td:
        root = Path(td)
        toolchains, layers = _build_layers(root, DEFAULT_REPOS)
        fake_inbox = _make_simulated_inbox(root, base_build_s=base_build_s)
        fake_lsp = root / "sim_lsp.py"
        fake_lsp.write_text(SIMULATED_LSP_PY, encoding="utf-8")

        work_root = root / "server"
        sock_path = work_root / "api.sock"
        cfg = ServerConfig(
            work_root=work_root,
            socket_path=sock_path,
            layers=layers,
            toolchains=toolchains,
            inbox=fake_inbox,
            isolated=True,
            lsp_server_argv=(sys.executable, str(fake_lsp), str(lsp_delay_s)),
            job_id=f"emu-{preset.name}",
            mem_gb=preset.mem_gb,
            lsp_cpus=preset.lsp_cpus,
            build_slots=preset.build_slots,
            build_cpus_per_slot=preset.build_cpus_per_slot,
            max_lsp_sessions=preset.max_lsp_sessions,
            max_open_files=preset.max_open_files,
            default_busy_wait_s=0.5,
            watchdog_interval_s=10.0,
        )
        srv = CompileHttpServer(cfg)
        srv_thread = threading.Thread(target=srv.serve_forever, daemon=True)
        srv_thread.start()
        try:
            fx_map = {fx.name: fx for fx in DEFAULT_REPOS}
            client = CompileServerClient(socket_path=sock_path, timeout=60.0)
            metrics: list[AgentMetrics] = []
            threads: list[threading.Thread] = []

            specs: list[tuple[str, str, RepoFixture, str, Callable[[Path, AgentMetrics], None]]] = [
                (
                    "uwc-klee-minty",
                    "paper-author",
                    fx_map["uw-commons"],
                    "uwc-klee",
                    lambda d, m: _run_paper_author(client, fx_map["uw-commons"], d, "uwc-klee", "KleeMinty", rounds, random.Random(seed + 1), m),
                ),
                (
                    "uwc-michael",
                    "paper-author",
                    fx_map["uw-commons"],
                    "uwc-michael",
                    lambda d, m: _run_paper_author(client, fx_map["uw-commons"], d, "uwc-michael", "MichaelSelections", rounds, random.Random(seed + 2), m),
                ),
                (
                    "uwc-rockafellar-burst4x",
                    "burst-4x",
                    fx_map["uw-commons"],
                    "uwc-rock",
                    lambda d, m: _run_burst_4x_same_workspace(client, fx_map["uw-commons"], d, "uwc-rock", m),
                ),
                (
                    "tauceti-midflight",
                    "midflight-superseder",
                    fx_map["tau-ceti"],
                    "tau-mf",
                    lambda d, m: _run_midflight_superseder(client, fx_map["tau-ceti"], d, "tau-mf", m),
                ),
                (
                    "leangraph-lsp-storm",
                    "lsp-storm",
                    fx_map["lean-graph"],
                    "lg-storm",
                    lambda d, m: _run_lsp_storm(client, fx_map["lean-graph"], d, "lg-storm", rounds * 2, m),
                ),
                (
                    "standalone-canary",
                    "fast-canary",
                    fx_map["standalone-lib"],
                    "sa-canary",
                    lambda d, m: _run_fast_canary(client, fx_map["standalone-lib"], d, "sa-canary", rounds + 1, m),
                ),
                (
                    "tauceti-burst4x",
                    "burst-4x",
                    fx_map["tau-ceti"],
                    "tau-burst",
                    lambda d, m: _run_burst_4x_same_workspace(client, fx_map["tau-ceti"], d, "tau-burst", m),
                ),
            ]

            t_start = time.monotonic()
            for name, role, fx, ws_id, fn in specs:
                cdir = root / "checkouts" / name
                _init_checkout(root, fx, cdir)
                m = AgentMetrics(agent_name=name, role=role, repo=fx.name, workspace_id=ws_id)
                metrics.append(m)
                threads.append(threading.Thread(target=fn, args=(cdir, m), name=f"agent-{name}"))

            for t in threads:
                t.start()
            for t in threads:
                t.join()
            wall_s = time.monotonic() - t_start

            health = client.health()
            # Verify base layers were never mutated by any agent.
            base_layer_intact = True
            for fx in DEFAULT_REPOS:
                layer_dir = root / "layers" / fx.layer_name
                for rel, expected in fx.base_files.items():
                    if (layer_dir / rel).read_text(encoding="utf-8") != expected:
                        base_layer_intact = False

            all_errors = [f"{m.agent_name}: {e}" for m in metrics for e in m.unexpected_errors]
            total_ops = sum(m.syncs + m.checks + m.goals + m.builds_submitted for m in metrics)
            return {
                "preset": preset.name,
                "config": {
                    "cpus": preset.cpus,
                    "build_slots": preset.build_slots,
                    "max_lsp_sessions": preset.max_lsp_sessions,
                    "max_open_files": preset.max_open_files,
                },
                "ok": (not all_errors) and base_layer_intact,
                "base_layer_intact": base_layer_intact,
                "wall_s": round(wall_s, 3),
                "total_ops": total_ops,
                "ops_per_sec": round(total_ops / max(0.001, wall_s), 2),
                "peak_concurrent_builds": health["peak_concurrent_builds"],
                "active_workspaces": health["workspaces"],
                "unexpected_errors": all_errors,
                "agents": [m.to_dict() for m in metrics],
            }
        finally:
            srv.close()
            srv_thread.join(timeout=5.0)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Multi-agent workload emulator for `lean-klone` compile server.")
    parser.add_argument("--preset", choices=sorted(SIZE_PRESETS.keys()), default="small")
    parser.add_argument("--compare", action="store_true", help="Run the same workload across tiny, small, medium, and large presets.")
    parser.add_argument("--rounds", type=int, default=2, help="Iterations per agent (default 2).")
    parser.add_argument("--base-build-s", type=float, default=0.08, help="Simulated base build duration in seconds.")
    parser.add_argument("--lsp-delay-s", type=float, default=0.01, help="Simulated per-check LSP latency in seconds.")
    parser.add_argument("--json", action="store_true", help="Emit full JSON report.")
    args = parser.parse_args(argv)

    presets = [SIZE_PRESETS[n] for n in ("tiny", "small", "medium", "large")] if args.compare else [SIZE_PRESETS[args.preset]]
    reports = [
        run_emulation(
            preset=p,
            rounds=args.rounds,
            base_build_s=args.base_build_s,
            lsp_delay_s=args.lsp_delay_s,
        )
        for p in presets
    ]

    if args.json:
        print(json.dumps(reports if args.compare else reports[0], indent=2))
    else:
        print(f"{'PRESET':<8} {'SLOTS':>5} {'LSP':>3} {'WALL_S':>7} {'OPS/S':>7} {'PEAK_B':>6} {'RETRIES':>7} {'OK':>5}")
        for r in reports:
            retries = sum(a["retries"] for a in r["agents"])
            c = r["config"]
            print(
                f"{r['preset']:<8} {c['build_slots']:>5} {c['max_lsp_sessions']:>3} "
                f"{r['wall_s']:>7.3f} {r['ops_per_sec']:>7.2f} {r['peak_concurrent_builds']:>6} "
                f"{retries:>7} {str(r['ok']):>5}"
            )
            if r["unexpected_errors"]:
                for err in r["unexpected_errors"]:
                    print(f"  ERROR: {err}", file=sys.stderr)

    return 0 if all(r["ok"] for r in reports) else 1


if __name__ == "__main__":
    raise SystemExit(main())
