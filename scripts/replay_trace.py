#!/usr/bin/env python3
"""Deterministic trace replayer for `lean-klone` compile-server JSONL recordings.

Replays real multi-agent request streams recorded by `lean-klone server run --trace-jsonl ...
--trace-blob-dir ...` against any live or simulated compile server (`--socket` or `--url`),
with configurable time compression (`--speedup`) and horizontal concurrency scaling (`--scale N`).

Zero third-party dependencies (Python >= 3.11 stdlib only).
"""

from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import sys
import threading
import time
from typing import Any, Sequence

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

from lean_klone.client import ClientApiError, CompileServerClient


def load_trace_streams(trace_jsonl: Path) -> dict[str, list[dict[str, Any]]]:
    """Load `kind == 'http'` workspace events from `trace_jsonl`, grouped by `workspace_id`."""
    streams: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for raw in trace_jsonl.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line:
            continue
        ev = json.loads(line)
        if ev.get("kind") != "http":
            continue
        ws_id = ev.get("workspace_id")
        if not ws_id:
            continue
        # Only replay applied syncs (skip the first need_blobs probe of a two-step sync).
        if ev.get("action") == "sync" and ev.get("meta", {}).get("applied") is False:
            continue
        if ev.get("status", 500) >= 400 and ev.get("error_code") not in ("workspace_busy", "server_overloaded"):
            continue
        streams[str(ws_id)].append(ev)
    for ws_id in streams:
        streams[ws_id].sort(key=lambda e: float(e.get("t_s", 0.0)))
    return dict(streams)


def _blob_loader(blob_dir: Path) -> Any:
    def _load(sha: str) -> bytes:
        p = blob_dir / sha[:2] / sha
        if not p.is_file():
            raise FileNotFoundError(f"trace blob missing for sha256 {sha}: {p}")
        return p.read_bytes()

    return _load


def replay_trace(
    client: CompileServerClient,
    trace_jsonl: Path,
    blob_dir: Path,
    *,
    speedup: float = 0.0,
    scale: int = 1,
    wait_builds: bool = True,
    wait_builds_inline: bool = False,
    cleanup: bool = False,
    max_retries: int = 60,
    check_timeout_s: float = 180.0,
) -> dict[str, Any]:
    """Replay all recorded workspace streams concurrently (`scale` copies) against `client`."""
    streams = load_trace_streams(trace_jsonl)
    if not streams:
        return {"ok": True, "replayed_ops": 0, "streams": 0, "unexpected_errors": []}

    load_blob = _blob_loader(blob_dir)
    min_t = min(float(ev.get("t_s", 0.0)) for evs in streams.values() for ev in evs)

    lock = threading.Lock()
    latencies_ms: dict[str, list[float]] = defaultdict(list)
    counts: dict[str, int] = defaultdict(int)
    retries = 0
    unexpected_errors: list[str] = []
    submitted_builds: list[str] = []
    inline_build_states: dict[str, int] = defaultdict(int)
    created_workspaces: list[str] = []

    def _call_with_retry(fn: Any) -> Any:
        nonlocal retries
        for attempt in range(max_retries):
            try:
                return fn()
            except ClientApiError as exc:
                if exc.retryable and attempt + 1 < max_retries:
                    with lock:
                        retries += 1
                    time.sleep(0.1 * min(10, attempt + 1))
                    continue
                raise

    t_origin = time.monotonic()

    def _run_stream(replica_idx: int, orig_ws: str, events: list[dict[str, Any]]) -> None:
        ws_id = orig_ws if scale == 1 else f"r{replica_idx}-{orig_ws}"
        stream_manifest: dict[str, str] = {}
        with lock:
            created_workspaces.append(ws_id)
        for ev in events:
            if speedup > 0:
                target_offset = (float(ev.get("t_s", 0.0)) - min_t) / speedup
                delay = (t_origin + target_offset) - time.monotonic()
                if delay > 0:
                    time.sleep(delay)

            action = str(ev.get("action", ""))
            method = str(ev.get("method", "POST"))
            meta = ev.get("meta") or {}
            t0 = time.monotonic()
            try:
                if method == "POST" and action == "sync":
                    if meta.get("applied") is False:
                        continue
                    if meta.get("delta_applied"):
                        delta_map = meta.get("delta_manifest")
                        if delta_map is None and meta.get("delta_manifest_blob_sha256"):
                            delta_map = json.loads(load_blob(str(meta["delta_manifest_blob_sha256"])).decode("utf-8"))
                        if not isinstance(delta_map, dict):
                            raise ValueError("recorded delta sync event missing delta_manifest payload")
                        del_files = meta.get("deleted_files")
                        if del_files is None:
                            del_files = meta.get("deleted") or []
                        for rel in del_files:
                            stream_manifest.pop(str(rel), None)
                        for rel, sha in delta_map.items():
                            stream_manifest[str(rel)] = str(sha)
                        sync_manifest_map = dict(stream_manifest)
                    else:
                        sync_manifest_map = meta.get("manifest")
                        if sync_manifest_map is None and meta.get("manifest_blob_sha256"):
                            sync_manifest_map = json.loads(load_blob(str(meta["manifest_blob_sha256"])).decode("utf-8"))
                        if not isinstance(sync_manifest_map, dict):
                            raise ValueError("recorded applied sync event missing manifest payload")
                        stream_manifest = {str(k): str(v) for k, v in sync_manifest_map.items()}
                    _call_with_retry(
                        lambda m=sync_manifest_map: client.sync_manifest(
                            ws_id,
                            toolchain=str(meta["toolchain"]),
                            base_layer=str(meta["base_layer"]),
                            manifest=m,
                            blob_lookup=load_blob,
                            keep_dirs=meta.get("keep_dirs") or (),
                            allow_metadata_overlay=bool(meta.get("allow_metadata_overlay", False)),
                        )
                    )
                elif method == "POST" and action == "materialize":
                    _call_with_retry(lambda: client.materialize(ws_id))
                elif method == "POST" and action == "check":
                    files = meta.get("files") or []
                    if files:
                        _call_with_retry(lambda: client.check(ws_id, files, timeout_s=check_timeout_s))
                elif method == "POST" and action == "goal":
                    _call_with_retry(lambda: client.goal(ws_id, str(meta["file"]), int(meta["line"]), int(meta["col"])))
                elif method == "POST" and action == "builds":
                    targets = meta.get("targets") or ()
                    argv = meta.get("argv") if not targets else None
                    info = _call_with_retry(
                        lambda: client.submit_build(
                            ws_id,
                            targets=targets,
                            argv=argv,
                            old=bool(meta.get("old", True)),
                            supersede=bool(meta.get("supersede", False)),
                        )
                    )
                    if wait_builds_inline:
                        final = client.wait_build(info["build_id"], poll_interval_s=0.1)
                        with lock:
                            inline_build_states[str(final.get("state", "unknown"))] += 1
                    else:
                        with lock:
                            submitted_builds.append(info["build_id"])
                elif method == "DELETE" and action.startswith("workspaces/"):
                    _call_with_retry(lambda: client.delete_workspace(ws_id))
                else:
                    continue
                elapsed = (time.monotonic() - t0) * 1000.0
                with lock:
                    counts[action] += 1
                    latencies_ms[action].append(elapsed)
            except Exception as exc:
                with lock:
                    unexpected_errors.append(f"{ws_id} {method} {action}: {type(exc).__name__}: {exc}")

    threads: list[threading.Thread] = []
    for replica in range(scale):
        for orig_ws, evs in sorted(streams.items()):
            threads.append(threading.Thread(target=_run_stream, args=(replica, orig_ws, evs)))
    for th in threads:
        th.start()
    for th in threads:
        th.join()

    build_states: dict[str, int] = defaultdict(int, inline_build_states)
    if wait_builds:
        for bid in submitted_builds:
            try:
                final = client.wait_build(bid, poll_interval_s=0.05)
                build_states[str(final.get("state", "unknown"))] += 1
            except Exception as exc:
                unexpected_errors.append(f"wait_build({bid}): {exc}")

    if cleanup:
        for ws_id in created_workspaces:
            try:
                client.delete_workspace(ws_id)
            except Exception:
                pass

    wall_s = time.monotonic() - t_origin
    total_ops = sum(counts.values())

    def _p95(xs: list[float]) -> float:
        if not xs:
            return 0.0
        s = sorted(xs)
        return round(s[min(len(s) - 1, int(len(s) * 0.95))], 1)

    return {
        "ok": not unexpected_errors,
        "streams": len(streams) * scale,
        "replayed_ops": total_ops,
        "wall_s": round(wall_s, 3),
        "ops_per_sec": round(total_ops / max(0.001, wall_s), 2),
        "retries": retries,
        "counts": dict(counts),
        "build_states": dict(build_states),
        "p95_ms": {k: _p95(v) for k, v in latencies_ms.items()},
        "unexpected_errors": unexpected_errors,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Replay recorded `lean-klone` compile-server JSONL traces.")
    parser.add_argument("--socket", type=Path, help="Compute-node Unix domain socket path.")
    parser.add_argument("--url", help="Forwarded HTTP URL (e.g. http://127.0.0.1:8740).")
    parser.add_argument("--trace-jsonl", type=Path, required=True)
    parser.add_argument("--trace-blob-dir", type=Path, required=True)
    parser.add_argument("--speedup", type=float, default=0.0, help="Time speedup factor (0 = max speed, 1.0 = real time).")
    parser.add_argument("--scale", type=int, default=1, help="Number of concurrent replicas of every recorded agent stream.")
    parser.add_argument("--no-wait-builds", action="store_true")
    parser.add_argument("--wait-builds-inline", action="store_true", help="Wait for each build inside its stream before continuing.")
    parser.add_argument("--cleanup", action="store_true", help="Delete replayed workspaces after replay completes.")
    parser.add_argument("--check-timeout", type=float, default=180.0, help="Per-check timeout in seconds.")
    args = parser.parse_args(argv)

    client = CompileServerClient(socket_path=args.socket, url=args.url)
    report = replay_trace(
        client,
        args.trace_jsonl,
        args.trace_blob_dir,
        speedup=args.speedup,
        scale=args.scale,
        wait_builds=not args.no_wait_builds,
        wait_builds_inline=args.wait_builds_inline,
        cleanup=args.cleanup,
        check_timeout_s=args.check_timeout,
    )
    print(json.dumps(report, indent=2))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
