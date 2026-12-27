# `lean-klone` Shared Compile Server Operations & API Reference

> **Status:** Production v2 architecture (modularized across `server.py`, `http_api.py`, `layer_manager.py`, `env_provisioner.py`, `workspace_sync.py`, `ephemeral.py`, `build_runner.py`, `soundness.py`, `lsp.py`, `lsp_pool.py`, `blobs.py`, `store.py`, `custodian.py`, `metrics.py`, `proxy.py`, `client.py`, `work_client.py`, `slurm.py`).
> **Scope:** Cluster-mechanics compile & incremental LSP server on UW Hyak **Klone** for multi-agent Lean 4.36/4.37+ library formalization (e.g., `uw-commons`, `TauCeti`, `CFSG`, `Stacks`, standalone packages).

---

## 1. Purpose, Goals, and Non-Goals

### Goals

- **One warm Klone compute-node compile server serving multiple named workspaces & stateless ephemeral queries:** Unpacks `noble-scm.sif`, Lean toolchain(s), and base dependency layer(s) (eagerly or lazily on first use) onto node-local NVMe `/scr` once, then serves isolated workspaces and pooled ephemeral scratch slots over a `0700` Unix domain socket (`api.sock`).
- **Lean 4.36/4.37 `module`-system native:** Handles `.olean`, `.olean.server`, `.olean.private`, `.ilean`, `.trace`, `.hash`, and `.lake/build/ir/*` properly — full artifact purge on file deletion/rename (including untracked base-layer files), reverse-import closure invalidation on builds, `workspace/didChangeWatchedFiles` refresh after syncs/builds, and `lake --old` for cached layers.
- **Zero-token, zero-TCP security on shared Klone nodes:** Binds only a `0700` Unix domain socket under `/scr/$USER/lean-klone/server/<job_id>/api.sock` (accessed via `lean-klone server proxy` or `ssh -L`). No TCP ports on shared compute nodes and no bearer tokens written to GPFS (`AGENTS.md` Invariant #3).
- **Preemption-resilient rollover:** `compile-server --ckpt --pointer-file ...` pairs with `lean-klone server proxy` and `WorkClient`'s rollover retry/re-sync loop to bridge Slurm requeues transparently.
- **Honest two-stage dependency model & policy-free soundness primitives:** Keeps *trusted* upstream materialization strictly isolated from *hardened offline* `inbox --isolated` candidate checks/builds, and exposes raw read-only `Lean.collectAxioms` inspection (`POST /v1/workspaces/{id}/axioms`) without embedding grading policy.
- **Userspace memory & scratch guards:** Async builds (`202 Accepted`) + `Pss`/cgroup watchdog + per-session LSP memory/heartbeat/idle caps + TOCTOU-safe blob pruning + `.server.lock` dead-server sweeping keep long-running (48 h+) allocations healthy without triggering step-wide `OOMKillStep`.

### Non-Goals

- **Not a login-node daemon:** Hyak Klone forbids persistent compute services on login nodes; `server run` enforces `require_compute_node()`, and `server proxy` refuses `--listen-port` on login nodes unless `--allow-login-tcp` is explicitly passed.
- **Not an unattended Duo-bypassing proxy:** Remote workstation callers forward over an authenticated SSH session or ControlMaster (`--ssh-target`).
- **Not a grading or policy engine:** Downstream repos interpret diagnostics and raw kernel axioms (`sorryAx`, etc.) themselves.

---

## 2. Architecture Overview

```text
  Agent / Client (workstation via `lean-klone server proxy` / `ssh -L`, or same Klone node)
    • `lean-klone work` auto-discovers project root, toolchain, base layer, and workspace ID
    • Sends full/delta `{rel_path: sha256}` manifest (or stateless `--base-layer --stdin` snippet)
          │
          │ HTTP/1.1 JSON over `0700` Unix socket (or local proxy / `ssh -L` tunnel)
          ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │ Klone Compute Node (`compile-server` Slurm job)                     │
  │ `lean-klone server run` (Python 3.12 stdlib, `CompileHttpServer`)   │
  │                                                                     │
  │  /scr/$USER/lean-klone/                                             │
  │    ├── toolchains/<V>/                 (ro, flock-staged once)      │
  │    ├── layers/<name>-<sha12>/          (ro, receipt-verified once)  │
  │    └── server/<job_id>/                (exclusive `.server.lock`)   │
  │          ├── api.sock                  (0600 inside 0700 dir)       │
  │          ├── shared-packages/<l>-<tc>/ (hardlinked once, :ro bound) │
  │          ├── lazy-layers/<l>-<tc>/     (unpacked on first use)      │
  │          ├── promoted-layers/<name>/   (immutable snapshots)        │
  │          ├── blobs/                    (content-addressed, pruned)  │
  │          └── workspaces/<ws_id>/       (private .lake + symlinked   │
  │                                         .lake/packages)             │
  │                                                                     │
  │  Disjoint CPU Budgets & Pools:                                      │
  │    • LSP Pool (`_LspPool` + `_CheckGate` + `EphemeralRunner`)       │
  │      - `lake --old serve` with ranged `didChange`, `editDelay=0`    │
  │      - per-session open-file LRU & idle file/session TTL eviction   │
  │      - pooled ephemeral slots with bounded content-hash LRU cache   │
  │    • Async Build Pool (`BuildRunner` + `_BuildScheduler`)           │
  │      - `inbox --isolated` (`LEAN_NUM_THREADS`, `TZ`, `LAKE_NO_CACHE`)│
  │      - `lake --old build --no-ansi`, reverse-import invalidation    │
  │    • Watchdog + Heartbeat Metrics (`MetricsHeartbeatWriter`)        │
  │      - cgroup/Pss soft & critical guards, blob pruning, `.1` rotate │
  └─────────────────────────────────────────────────────────────────────┘
```

---

## 3. Workspaces, Layers, Sync & Soundness Mechanics

### 3.1 Base layers, lazy layers, promoted layers & durable export

- **Shared per-layer `.lake/packages`:** Populated once per layer via `cp -al` hardlinks (with refreshed `.git/index` and `core.trustctime=false`) and bind-mounted `:ro` at its realpath inside `inbox --isolated`. Each workspace reflinks `.lake/build` and `.lake/config` and symlinks `.lake/packages`, making workspace setup/teardown `<0.2 s`.
- **Lazy layers (`--lazy-layer NAME:TOOLCHAIN=/path/to/archive.tar`):** Registered at boot without paying unpack latency until first use; bounded on `/scr` via `--max-lazy-layers`.
- **Strictly immutable promoted layers (`POST /v1/workspaces/{id}/promote-layer`):** Copies built `.lake/build` and **preserves `.lake/config`** (stripping any symlinks via `copy_tree_skipping_symlinks`) while symlinking `.lake/packages` to Tier 0 shared packages. Reusing an existing layer name fails closed with `409 layer_already_exists`.
- **Refcounted deletion & LRU GC:** `DELETE /v1/layers/{name}` (`work delete-layer`) and `--max-promoted-layers` delete only unreferenced promoted (`UntrustedDerivedLayer`) layers — auto-reaping idle `ephemeral-*` workspaces, rejecting active workspace/derived-layer/pin references with `409 layer_in_use`, and forbidding base-layer deletion with `403 cannot_delete_base_layer`.
- **Durable export & startup lazy auto-reload (`--promoted-layers-export-dir`):** `POST /v1/layers/{name}/export` (or `promote-layer --export` / `work export-layer`) normalizes traces (`normalize_pack_tree`), strips symlinks, omits node-local `.lake/packages` symlinks (recording `parent_layer` in `<name>--<tc_slug>.tar.ok`), and atomically publishes a relocatable `.tar` + `.tar.ok` receipt. On restart, any server configured with `--promoted-layers-export-dir` discovers verified receipts and registers them as lazy layers that re-attach their parent's shared packages on first use.

### 3.2 Manifest-addressed full & delta sync + ghost-`.olean` purge

1. Clients upload missing blobs in bounded chunks (`<=256` files / `<=12 MiB`) to `POST /v1/blobs` (server pins candidate digests via `BlobStore.pin_blobs` against concurrent pruning).
2. `POST /v1/workspaces/{id}/sync` accepts either a full `manifest` or a fast-path delta (`base_manifest_sha256` + `delta_manifest` + `deleted_files`; returns `409 manifest_base_mismatch` if stale so `CompileServerClient` transparently falls back to full sync).
3. **Ghost-`.olean` purge:** Removing a `.lean` file — including untracked base-layer `.lean` files omitted from a full sync or named in `deleted_files` — unlinks the source and purges all matching project-local artifacts (`.lake/build/lib/lean/<mod>.{olean,olean.server,olean.private,ilean,trace,hash}` and `.lake/build/ir/<mod>.{c,ir,o,c.o.export,c.o.noexport,setup.json,irsetup.json,hash}`), resolving `srcDir` from both `lakefile.toml` and `lakefile.lean`.
4. **Strict write-before-LSP ordering:** Atomic `replace_file` writes and artifact purges finish before notifying any warm `LeanLspSession`.

### 3.3 Reverse-import invalidation & policy-free kernel axiom inspection

- **Reverse-import closure invalidation (`invalidate_dependents_of`):** Passing `invalidate_dependents_of: ["Foo/Defs.lean", ...]` on `POST /v1/workspaces/{id}/builds` (or `lean-klone work build --invalidate-dependents-of Foo/Defs.lean`) scans local workspace imports (`compute_reverse_import_closure`), purges all affected `.olean`/`.ilean`/IR artifacts under `rec.fs_lock`, closes affected warm LSP files, and appends the topologically ordered affected modules to the Lake build targets.
- **Kernel axiom inspection (`POST /v1/workspaces/{id}/axioms` / `lean-klone work axioms`):** Runs a minimal read-only Lean 4 driver over `lake env lean --stdin` inside `inbox --isolated` (`rw_lake=False`) using `Lean.importModules ... (loadExts := false)` and `Lean.collectAxioms`, returning `{ok, workspace_id, module, declarations: {<name>: {found, axioms}}, elapsed_ms}` without running candidate macros/initializers or imposing grading policy.

---

## 4. LSP Pool, Ephemeral Checks, Line-Only Goals & Async Builds

### 4.1 Interactive LSP Pool (`LeanLspSession` & `_LspPool`)

- **Ranged `didChange` & low-latency init:** Initializes `lake --old serve` with `editDelay=0`, `hasWidgets=false`, and `-Dweak.server.reportDelayMs=0`. When re-checking an already-open document, `_sync_file` computes a line-aligned ranged edit (`_incremental_text_change`) so unchanged `import` headers stay cached in Lean's `FileWorker` instead of re-elaborating from line 0.
- **Line-only goal queries:** Omitting `col` on `/goal` or `/ephemeral/goal` (or passing `LINE` without `:COL` to `work goal`) runs `goal_for_line`, querying `$/lean/plainGoal` at character `0` and the UTF-16 end-of-line column and returning `{goals_before, goals_after}` under a single shared deadline.
- **Safety & resource guards:**
  - `--lsp-max-memory-mb` (`-M <MB>`) and `--lsp-max-heartbeats` (`-Dweak.maxHeartbeats=<N>`).
  - `--lsp-dependency-build-mode {always,once,never}` on regular workspaces (`ephemeral` sessions always pass `dependencyBuildMode='never'`).
  - `--max-open-files` (default `12`), `--file-idle-ttl` (closes idle docs via `didClose` without closing `lake serve`), `--lsp-idle-ttl` (evicts idle sessions without deleting `/scr` workspace files).
  - `--max-concurrent-checks` (`_CheckGate`), `--max-pending-checks-per-workspace` (fast-fails mailbox backlog with `503 server_overloaded`), client-disconnect cancellation (`499 client_disconnected` + `didClose`), bounded 4 MiB LSP stderr capture, and non-retrying `LspProtocolError` on malformed or `>64 MiB` frames.

### 4.2 Stateless Ephemeral Check & Goal (`EphemeralRunner`)

- `POST /v1/ephemeral/check` and `POST /v1/ephemeral/goal` (CLI: `work check --base-layer ... --stdin` / `work goal --base-layer ... --stdin <line>`) evaluate single-file Lean snippets against any warm registered base or promoted layer without creating or syncing a user workspace.
- Uses bounded per-layer scratch workspace pools (`--ephemeral-slots-per-layer`, default `--max-lsp-sessions`), CoW-seeds base-layer root source files so `lake setup-file --no-build` verifies root `.olean` traces cleanly, rejects virtual filenames that would shadow a prebuilt base-layer `.olean` (`400 invalid_request`), cleans up non-`Scratch.lean` virtual files after each call, and caches `check` results in an in-memory content-hash LRU (`--ephemeral-cache-size`, default `256`, invalidated on layer registration/eviction/deletion).

### 4.3 Async Build Pool (`BuildRunner`)

- `POST /v1/workspaces/{id}/builds` enqueues `lake --old build --no-ansi [targets...]` (or `lake build` with `old: false`, or allowlisted `["lake"|"lean", ...]` custom `argv`) onto a CPU-pinned build slot (`taskset -c <slice>`, disjoint from LSP CPUs) and returns `202 Accepted` with `build_id`.
- Bounds `LEAN_NUM_THREADS` inside the CPU slice (`min(2, len(slice))` for `lake build`), caps build logs at 64 MiB via a bounded stdout pump, supports `supersede: true` and `DELETE /v1/builds/{build_id}` (`os.killpg(..., SIGKILL)`), and notifies warm LSP sessions on completion.

---

## 5. Memory Guard, Heartbeat Metrics & Dead-Server Sweeping

- **Userspace memory guard:** Watchdog reads cgroup v2 `memory.current - inactive_file` (falling back to summed `Pss` from `/proc/<pid>/smaps_rollup`). Per-session bloat above `--max-lsp-session-mem-pct` recycles that LSP session; crossing `--memory-soft-limit-pct` (default `80%`) evicts idle LSP sessions and then aborts the newest/largest active build (`memory_limit_exceeded`); crossing the critical ceiling (`min(95%, max(88%, soft + 8%))`) force-kills the highest-PSS busy LSP session before Slurm's `OOMKillStep` can fire.
- **Rotating heartbeat metrics (`--metrics-jsonl`, `--metrics-interval`):** Appends compact JSONL `/v1/health` snapshots (`uptime_s`, `workspaces`, `warm_lsp_sessions`, `busy_lsp_sessions`, `in_flight_checks`, `queued_checks`, `active_builds`, `queued_builds`, `pss_gb`, `load_1m`, `open_fds`, `peak_child_vmas`, `cgroup_pids_current/max`, `cgroup_oom_kills`, `scratch_free_bytes`, `lsp_crashes`, `lsp_evictions`, `mounted_layers`) on each interval (default `60 s`), rotating to `<name>.1` at 10 MiB.
- **Dead-server `.server.lock` sweeping (`--sweep-dead-servers`):** Every server holds an exclusive non-blocking `flock` on `<work_root>/.server.lock`. With `--sweep-dead-servers`, a booting server inspects sibling directories under `work_root.parent` and removes only directories that contain a regular `.server.lock` whose lock is unheld and mtime is older than 60 s (never touching live servers, symlinks, or unmanaged directories).
- **Blob store pruning (`--blob-ttl`, `--max-blob-store-gb`):** Watchdog prunes expired/oldest sync blobs every 60 s while skipping any digest actively pinned via `BlobStore.pin_blobs`.

---

## 6. HTTP API Contract (over `0700` Unix Domain Socket)

All endpoints speak HTTP/1.1 JSON over `/scr/$USER/lean-klone/server/<job_id>/api.sock`:

| Method & Path | Purpose |
| --- | --- |
| `GET /v1/health` (`GET /v1/status`) | Non-blocking server counters (`state`, builds, warm/busy LSP, in-flight/queued checks, `/scr` free bytes, cgroup/`Pss`, open FDs, peak child VMAs, `mounted_layers`, walltime remaining) |
| `GET /v1/layers` | Registered eager, lazy, and promoted `(toolchain, name, path, sha256, packages, mounted, lazy, allow_metadata_overlay, trusted_for_materialize, artifact_mode)` entries |
| `POST /v1/layers/{name}/export` | Export a promoted layer as a normalized, relocatable `.tar` + `.tar.ok` receipt (`toolchain`, optional `export_dir`) |
| `DELETE /v1/layers/{name}[?toolchain=TAG]` | Delete an unreferenced promoted layer (`403` for base layers, `409 layer_in_use` if referenced) |
| `GET /v1/workspaces` | List active workspaces on `/scr` |
| `POST /v1/blobs` | Stage bounded chunks of base64 content-addressed blobs (`blobs: {sha256: b64}`) |
| `POST /v1/environments/ensure` | Reuse or dynamically provision a trusted dependency layer (`200` reused / `201` created; `409 capacity_advisory` when headroom is tight) |
| `POST /v1/ephemeral/check` | Stateless single-file LSP check (`base_layer`, `content`, optional `toolchain`, `file`, `timeout_s`) |
| `POST /v1/ephemeral/goal` | Stateless single-file tactic goal (`base_layer`, `content`, `line`, optional `col`, `toolchain`, `file`, `timeout_s`) |
| `POST /v1/work/close` | Close and delete workspace by body `{workspace_id}` |
| `POST /v1/workspaces/{id}/sync` | Full or delta manifest handshake (`toolchain`, `base_layer`, `manifest` or `base_manifest_sha256`+`delta_manifest`+`deleted_files`, optional `blobs`, `keep_dirs`, `allow_metadata_overlay`, `cancel_active_builds`) |
| `POST /v1/workspaces/{id}/analyze` | Cycle-safe transitive local/upstream `.olean` readiness & `interface_warnings` scan |
| `POST /v1/workspaces/{id}/axioms` | Policy-free isolated kernel axiom inspection (`module`, `declarations`, optional `timeout_s`) |
| `POST /v1/workspaces/{id}/promote-layer` | Promote a warm workspace's `.lake/build` + `.lake/config` into an immutable `UntrustedDerivedLayer` (`201`; optional `name`, `export: true`) |
| `POST /v1/workspaces/{id}/materialize` | Explicitly fetch/build missing upstream package `.olean`s via trusted base-layer staging |
| `POST /v1/workspaces/{id}/check` | Incremental LSP diagnostics on workspace `files` |
| `POST /v1/workspaces/{id}/goal` | Tactic goal at 1-indexed `(file, line, col)` or line-only `(file, line)` (`goals_before` / `goals_after`) |
| `POST /v1/workspaces/{id}/builds` | Enqueue async isolated build (`202 Accepted` → `build_id`; supports `targets`, `argv`, `old`, `supersede`, `timeout_s`, `invalidate_dependents_of`) |
| `DELETE /v1/workspaces/{id}` | Close LSP and remove `/scr` workspace |
| `GET /v1/builds/{build_id}[?offset=N&max_bytes=M]` | Poll build status, exit code, reason, and incremental log tail |
| `DELETE /v1/builds/{build_id}` | Cancel queued or running build (`os.killpg(..., SIGKILL)`) |
| `POST /v1/admin/drain` | Enter draining mode (`503 backend_draining` for new mutations), finish in-flight work |
| `POST /v1/admin/shutdown` | Graceful server shutdown |

Errors return `{ok: false, error: {code, blame, retryable, message, details}}`. Lean compiler errors remain normal `200 OK` responses (`ok: false`, `diagnostics: [...]` or `exit_code != 0`).

---

## 7. Slurm Lifecycle, Courtesy Defaults & Operational Notes

The `compile-server` Slurm template (`lean-klone job render compile-server`) enforces Klone courtesy and crash-hygiene defaults:

1. **Graceful preemption/walltime warning:** Always emits `#SBATCH --signal=B:TERM@60` and traps `TERM`/`INT` to forward `SIGTERM` cleanly to `server run` (which uses a signal-safe `os.pipe()` watcher).
2. **Conditional `--requeue`:** Emits `#SBATCH --requeue` **only** when `--ckpt` is paired with `--pointer-file`; without a pointer file, `--requeue` is omitted so a stale `<job_id>.ready.json` never points at an old host.
3. **Restart-safe `JOB_ID` & stale `.ready.json` purge:** Sets `JOB_ID="${SLURM_JOB_ID:-local}${SLURM_RESTART_COUNT:+-r$SLURM_RESTART_COUNT}"` and runs `rm -f -- "$READY_FILE"` at startup before `sif_setup`.
4. **Klone courtesy & resource defaults in rendered script:**
   - Raises `ulimit -s unlimited` (or `65536`) and `ulimit -n 65536`.
   - Passes `--walltime-s` parsed directly from the Slurm profile `time`.
   - Defaults `--max-lsp-sessions` to `6` (`>=96 GB`), `4` (`>=48 GB`), or `2` (`<48 GB`), `--build-slots 1`, `--max-open-files 12`, `--max-lsp-session-mem-pct 20` (server CLI default is `35`), `--min-scratch-free-gb 1`, `--min-ensure-scratch-free-gb 25`, `--max-ensure-mem-pct 75`, and `--idle-timeout 3600` (or `0` when `--pointer-file` is set).
   - Supports optional environment overrides: `EXTRA_LAYERS` (`layer:tc` space-separated), `AUTO_MATERIALIZE_IMPORTS` (default `1`), `LAKE_CONFIG`, `TRACE_JSONL`, `TRACE_BLOB_DIR`, `METRICS_JSONL`, `POINTER_FILE`, `TOOLCHAIN_PACKS_DIR`.
5. **Keep traces and metrics on node-local `/scr`:** Point `TRACE_JSONL`, `TRACE_BLOB_DIR`, and `METRICS_JSONL` at `/scr/$USER/lean-klone/...` rather than `/gscratch` to avoid GPFS metadata stalls; copy artifacts out on job exit if needed.
6. **Direct SSH-forwarded workstation connection (without proxy):**
   ```bash
   ssh -N -J klone -L 127.0.0.1:8740:/scr/$USER/lean-klone/server/<job_id>/api.sock <compute-node>
   export LEAN_KLONE_URL=http://127.0.0.1:8740
   lean-klone work check UWCommons/KleeMinty/DeformedCube.lean
   ```

---

## 8. Preemption-Resilient Rollover Proxy (`lean-klone server proxy`)

`RolloverProxyServer` (`proxy.py`) provides a stable local endpoint across Slurm `--ckpt` requeues or profile resizes:

1. Render and submit a checkpointable compile server with a shared pointer file:
   ```bash
   lean-klone job render compile-server --config examples/uw-commons.toml \
       --profile build --toolchain v4.36.0 --base-layer uw-commons-v4360 \
       --ckpt --pointer-file /gscratch/amath/$USER/lean-klone-projects/uw-commons/active-server.json \
       --out compile-server.job
   sbatch compile-server.job
   ```
2. Run the local rollover proxy (prefer `--listen-socket`; loopback TCP `--listen-port` is refused on shared Klone login nodes unless `--allow-login-tcp` is explicitly passed):
   ```bash
   lean-klone server proxy \
       --pointer-file /gscratch/amath/$USER/lean-klone-projects/uw-commons/active-server.json \
       --listen-socket /tmp/lk-klone.sock \
       --ssh-target klone \
       --poll-interval 1.0
   ```
3. **Fenced cutover & client convergence:**
   - Each server boot stamps a unique `instance_id` into the atomic `0600` pointer file and updates `state` to `"draining"` / `"stopped"` on exit only if `(job_id, socket_path, instance_id)` still match (so an exiting server never clobbers a newer server's pointer).
   - While no backend is `"ready"`, the proxy responds immediately with retryable `503 backend_rollover` JSON.
   - `WorkClient` retries rollover/transport failures with jittered backoff (up to 300 s) and transparently re-syncs on `404 workspace_not_found` or re-submits on `404 build_not_found`.

---

## 9. CLI Reference (`lean-klone serve`, `lean-klone server` & `lean-klone work`)

### Rust Daemon Backend (`--backend rust`) & Python Burn-In Fallback

During burn-in, `lean-klone serve` (and `lean-klone server run` / `lean-klone job render compile-server`) defaults to `--backend python` (`CompileHttpServer`) so existing scripts and Slurm workflows remain unchanged. Pass `--backend rust` (or set `LEAN_KLONE_BACKEND=rust`) to exec the compiled Rust `lean-server` daemon instead:

- **Binary resolution order:**
  1. Explicit `--rust-bin PATH`
  2. `LEAN_KLONE_RUST_BIN` environment variable
  3. `<asset_root>/bin/lean-server` (`LEAN_KLONE_ASSET_ROOT` or `lean-klone.toml`)
  4. `lean-server` on `PATH`
- **Flag translation:** `--layer` / `--base-layer` (`NAME:TC=PATH` or `NAME=PATH`) maps to `--project NAME=PATH`; `--inbox PATH` maps to `--sandbox inbox --inbox PATH`; `--socket PATH` (without `--host`/`--port`) passes `--host "" --port 0` so `lean-server` binds strictly to the Unix domain socket with zero TCP exposure; TCP listeners (`--host`/`--port`) optionally accept `--token` or `--token-file`.
- **Slurm discovery & rollover contract (`--ready-file` / `--pointer-file`):** When neither `--ready-file` nor `--pointer-file` is passed, `lean-klone serve --backend rust` replaces the process directly via `os.execvpe` with zero wrapper overhead. When `--ready-file` or `--pointer-file` is set, a thin supervisor waits for `/v1/health` (`ok == true`), atomically publishes the exact same `0600` zero-secret `schema: 1` `ready_file` and `pointer_file` metadata (`state: "ready"` → `"draining"` → `"stopped"`, owner-fenced by `(job_id, socket_path, instance_id)`, plus `backend: "rust"`), and integrates seamlessly with Slurm discovery and `RolloverProxyServer`.
- **Slurm `compile-server --backend rust`:** Stages `shell/inbox` and `shell/env.sh` onto node-local `/scr` (`$SERVER_ROOT/shell/`), passes `--ready-file`, `--job-id`, `--walltime-s`, and `--pointer-file` (when configured) to both `rust` and `python` backends, and launches `lean-klone serve --backend "${LEAN_KLONE_BACKEND:-rust}" ...`, so operators can fall back immediately at submission time via `sbatch --export=ALL,LEAN_KLONE_BACKEND=python compile-server.job`.
- **Installing `lean-server` on Klone (compute node only — never compile on login nodes):**
  ```bash
  # Request a short interactive compute allocation (do NOT run `cargo build` on klone-login nodes)
  salloc --account=amath --partition=cpu-g2 --cpus-per-task=8 --mem=16G --time=00:30:00
  cd /path/to/lean-server
  CARGO_TARGET_DIR=/scr/$USER/cargo-target cargo build --release --bin lean-server
  install -D -m 0755 /scr/$USER/cargo-target/release/lean-server "$LEAN_KLONE_ASSET_ROOT/bin/lean-server"
  ```

```bash
# Direct compute-node launch with Rust backend over Unix socket
lean-klone serve --backend rust --rust-bin /gscratch/amath/$USER/lean-klone/bin/lean-server \
    --work-root /scr/$USER/lean-klone/server/manual \
    --socket /scr/$USER/lean-klone/server/manual/api.sock \
    --toolchain v4.36.0=/scr/$USER/lean-klone/toolchains/v4.36.0 \
    --layer uw-commons:v4.36.0=/scr/$USER/lean-klone/layers/uw-commons-abc123 \
    --inbox /path/to/lean-klone/shell/inbox --isolated

# Render a Slurm compile-server job using the Rust backend (with LEAN_KLONE_BACKEND=python fallback)
lean-klone job render compile-server --backend rust --toolchain v4.36.0 \
    --base-layer uw-commons-v4360 --out compile-server-rust.job
```

### Server commands (`lean-klone serve` & `lean-klone server ...`)

- `lean-klone serve` / `lean-klone server run` — key flags:
  - Backend: `--backend {python,rust}` (default `python`, or `LEAN_KLONE_BACKEND`), `--rust-bin PATH` (or `LEAN_KLONE_RUST_BIN`)
  - Required: `--work-root`, `--socket` (or `--host`/`--port` on `--backend rust`), `--toolchain TAG=PATH` (repeatable; required on `--backend python`), plus `--layer` / `--base-layer` and/or `--lazy-layer NAME:TC=ARCHIVE`
  - Auth & isolation (Rust/Python): `--token`, `--token-file`, `--sandbox {auto,bwrap,direct,inbox}`, `--inbox`, `--isolated`, `--extra-ro-bind`, `--ready-file`, `--pointer-file`, `--job-id`, `--walltime-s`, `--mem-gb`
  - CPU & concurrency: `--lsp-cpus`, `--build-slots`, `--build-cpus-per-slot`, `--build-memory-headroom-mb`, `--max-lsp-sessions`, `--lsp-threads-per-session` (`--lsp-threads`), `--max-concurrent-checks`, `--ephemeral-slots-per-layer`, `--max-open-files`, `--max-queued-builds`, `--max-pending-checks-per-workspace`
  - LSP & ephemeral guards: `--lsp-idle-ttl`, `--file-idle-ttl`, `--lsp-max-memory-mb`, `--lsp-max-heartbeats`, `--lsp-dependency-build-mode {always,once,never}`, `--ephemeral-cache-size`
  - Memory, scratch & GC: `--memory-soft-limit-pct`, `--max-lsp-session-mem-pct`, `--max-session-mem-mb`, `--min-scratch-free-gb`, `--idle-timeout`, `--workspace-ttl`, `--max-lazy-layers`, `--max-promoted-layers`, `--promoted-layers-export-dir`, `--sweep-dead-servers`, `--blob-ttl`, `--max-blob-store-gb`
  - Provisioning & telemetry: `--auto-materialize-imports`, `--materialize-timeout`, `--lake-config-file`, `--toolchain-packs-dir`, `--max-ensure-mem-pct`, `--min-ensure-scratch-free-gb`, `--trace-jsonl`, `--trace-blob-dir`, `--metrics-jsonl`, `--metrics-interval`
- `lean-klone server advise [--project PATH] [--toolchain TAG] [--account amath] [--min-scratch-gb 25] [--max-mem-pct 75] [--json]`
- `lean-klone server proxy --pointer-file PATH (--listen-socket PATH | --listen-port PORT) [--listen-host 127.0.0.1] [--allow-login-tcp] [--ssh-target TARGET] [--poll-interval 1.0]`
- `lean-klone server drain` / `lean-klone server shutdown`

### Agent & developer commands (`lean-klone work ...`)

All `work` commands accept `--socket` / `--url` (or `LEAN_KLONE_SOCKET` / `LEAN_KLONE_URL`); workspace commands also accept `--project`, `--workspace`, `--toolchain`, `--layer`, `--exclude`, and `--json`:

```bash
lean-klone work health
lean-klone work layers
lean-klone work workspaces
lean-klone work status
lean-klone work sync [--cancel-active-builds]
lean-klone work analyze [files...] [--no-sync]
lean-klone work check [files...] [--no-sync] [--timeout 120]
lean-klone work check --base-layer LAYER (--stdin | FILE) [--file-name Scratch.lean] [--json]
lean-klone work goal  FILE LINE[:COL] [--no-sync] [--timeout 30]
lean-klone work goal  --base-layer LAYER --stdin LINE[:COL] [--file-name Scratch.lean] [--json]
lean-klone work build [targets...] [--invalidate-dependents-of FILE ...] [--no-sync] [--no-old] [--no-supersede] [--timeout S] [--no-wait] [--poll-interval 0.3]
lean-klone work axioms MODULE_OR_FILE DECL [DECL...] [--timeout 60] [--sync] [--json]
lean-klone work materialize [modules...] [--timeout 600]
lean-klone work promote-layer [--name NAME] [--export]
lean-klone work export-layer LAYER_NAME [--toolchain TAG] [--export-dir PATH] [--timeout 600]
lean-klone work delete-layer LAYER_NAME [--toolchain TAG]
lean-klone work ensure-env --toolchain TAG [--manifest lake-manifest.json] [--package NAME@URL@REV ...] [--name NAME] [--force] [--no-mathlib-cache] [--timeout 1800]
lean-klone work close   # or `lean-klone work clean`
```
