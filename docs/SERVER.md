# `lean-klone` Shared Compile Server Design (v2)

> **Status:** Audited v2 design (Phase 1 implemented in `lean_klone.server`, `lean_klone.client`, `lean_klone.lsp`, `lean_klone.slurm`).
> **Scope:** Cluster-mechanics compile & incremental LSP server on UW Hyak **Klone** for multi-agent Lean 4.36/4.37+ library formalization (e.g., `uw-commons`, `TauCeti`, `lean-to-`, standalone packages).

---

## 1. Purpose, Goals, and Non-Goals

### Problem statement

Agents formalizing papers into a Mathlib-scale Lean 4 library (such as `uw-commons`, depending on Mathlib, Tau Ceti, Lean Pool, and PaperLib on Lean `v4.36.0` / Lake 5) need fast incremental checks (`lake serve`) and full module builds (`lake build`) without paying ~10–16 s cold startup per edit or duplicating 20+ GB of compiled `.olean` trees per worktree.

### Goals

- **One warm Klone compute-node compile server serving multiple named workspaces:** Unpacks `noble-scm.sif`, Lean toolchain(s), and base dependency layer(s) onto node-local NVMe `/scr` once, then serves isolated per-branch/per-PR workspaces over a `0700` Unix domain socket (`api.sock`).
- **Lean 4.36/4.37 `module`-system native:** Handles `.olean`, `.olean.server`, `.olean.private`, `.ilean`, `.trace`, and `.lake/build/ir/*` properly (full artifact purge on file deletion/rename, `workspace/didChangeWatchedFiles` refresh after builds, `lake --old build` for cached layers).
- **Zero-token, zero-TCP security on shared Klone nodes:** Binds only a `0700` Unix domain socket under `/scr/$USER/lean-klone/server/<job_id>/api.sock` (forwarded over `ssh -L 127.0.0.1:<port>:/scr/$USER/.../api.sock` when accessed from a workstation). No TCP ports on shared compute nodes and no bearer tokens written to GPFS (`AGENTS.md` Invariant #2).
- **Honest two-stage dependency model:** Cleanly separates *trusted* dependency materialization (when a branch adds a brand-new upstream import missing from the base layer) from *hardened offline* `inbox --isolated` execution.
- **Asynchronous builds & userspace memory guard:** Long `lake build` calls return `202 Accepted` with a `build_id` (pollable logs + `killpg` cancellation) instead of blocking an HTTP request for 30–60 minutes, and a userspace `Pss` + cgroup memory watchdog aborts runaway builds before Slurm's step-wide `OOMKillStep` kills the whole node.
- **Strict `lean-klone` boundaries:** Python >= 3.11 stdlib only, cluster mechanics only (no hardcoded `sorry`/axiom verdict parsing—downstream repos run their own `AuditAxioms.lean` or `lake check` through generic commands), offline-testable.

### Non-Goals

- **Not a step-by-step tactic-tree REPL server:** Uses stock `lake serve` and `lake build` shipped in every Lean 4 toolchain.
- **Not a login-node daemon:** Hyak Klone forbids persistent services on login nodes; `server run` enforces `require_compute_node()`.
- **Not an unattended Azure-to-Klone Duo-bypassing proxy:** Hyak Klone login nodes require interactive UW NetID Duo 2FA. Remote callers connect over an established SSH tunnel (`ssh -L`), or run directly on a Klone-side host/allocation.
- **Not a multi-node cloud autoscaler (in Phase 1):** Phase 1 ships a rock-solid single-node Klone server. Optional caller-side make-before-break node rollover/resizing is scoped as Phase 2 once Phase 1 is live-validated (see §8).

---

## 2. Architecture Overview

```text
  Agent / Client (workstation via `ssh -L` or same Klone node)
    • Keeps full git worktree (+ optional read-only `.lake/packages` source mirror for grep)
    • `lean-klone client` walks workspace → sends `{rel_path: sha256}` manifest
          │
          │ HTTP/1.1 over `0700` Unix domain socket (or `ssh -L` local tunnel)
          ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │ Klone Compute Node (`compile-server` Slurm job, NO `--requeue`)     │
  │ `lean-klone server run` (Python 3.12 stdlib, `ThreadingUnixServer`) │
  │                                                                     │
  │  /scr/$USER/lean-klone/                                             │
  │    ├── toolchains/<V>/                 (ro, flock-staged once)      │
  │    ├── layers/<name>-<sha12>/          (ro, receipt-verified once,  │
  │    │                                    .git/index refreshed once)  │
  │    └── server/<job_id>/                                             │
  │          ├── api.sock                  (0700 Unix domain socket)    │
  │          ├── shared-packages/<l>-<tc>/ (hardlinked once, :ro bound) │
  │          └── workspaces/<ws_id>/       (private .lake + symlinked   │
  │                                         .lake/packages)             │
  │                                                                     │
  │  Disjoint CPU Budgets (allocated explicitly, never overlapping):    │
  │    • LSP Pool: Workspace LRU `LeanLspSession` (`lake --old serve`)  │
  │      - per-session open-file LRU (`didClose` eviction)              │
  │      - single silent file-worker crash recovery                     │
  │      - `workspace/didChangeWatchedFiles` after sync/build           │
  │    • Async Build Pool (`202 Accepted` → `build_id` + poll + cancel) │
  │      - `inbox --isolated` (`--env LEAN_NUM_THREADS=N`, `--env TZ`)  │
  │      - `lake --old build --no-ansi` + `killpg` timeout/cancel       │
  │    • Userspace Memory Guard (`smaps_rollup` Pss + cgroup current)   │
  └─────────────────────────────────────────────────────────────────────┘
```

---

## 3. Workspace Model, Dependencies & Sync Semantics

### 3.1 Workspace composition & the dependency-closure rule

Each `workspace_id` binds to a registered `(toolchain, base_layer)` on the server and is lazily composed under `/scr/$USER/lean-klone/server/<job_id>/workspaces/<workspace_id>/` using `compose_layered_workspace(..., private_lake=True, shared_packages_dir=...)`:

- **One-time `.git/index` refresh on unpack (`base_layer_setup`):** Right after `tar -xf` extracts a base layer (and before the atomic `mv -T`), `base_layer_setup` runs `git -C "$pkg" update-index --refresh -q` in parallel (bounded to 8 workers) across `.lake/packages/*`. Fresh tar inodes otherwise make `.git/index` stale, causing Lake's git checks inside `:ro` `.lake/packages` to re-SHA1 hundreds of thousands of tracked files (~25.5 s per `lake` call on `uw-commons`).
- **Shared per-layer `.lake/packages` (zero per-workspace copy):** The server lazily populates one server-private directory `shared-packages/<layer>-<toolchain>/packages` per layer via hardlinks (`cp -al`, preserving exact inodes so the refreshed `.git/index` stays 100% valid while keeping the base layer immutable; falling back to `_reflink_copy` + `.git/index` refresh across filesystems). Each workspace reflinks only its small `.lake/build` / `.lake/config` and symlinks `.lake/packages -> shared-packages/.../packages` (making workspace creation/deletion `<0.2 s` instead of copying ~392k files). In `inbox --isolated`, `.lake/packages` is resolved to its physical path (`pwd -P`) and bind-mounted `:ro` at that realpath so the symlink resolves read-only inside the container.
- **Handling missing upstream imports (e.g. `uw-commons` with empty `UWCommons.lean`):**
  - If a repo's base layer already includes the full dependency closure for the branch, offline `inbox --isolated` builds work immediately.
  - When a branch introduces a *new* upstream import missing from the base layer (e.g. a new `Mathlib`, `TauCeti`, `PaperLib`, or source-compiled `LeanPool` module), an offline container with `.lake/packages:ro` cannot fetch or compile it.
  - Therefore, the server keeps **trusted upstream materialization** strictly separate from **isolated candidate compilation**:
    - With `--auto-materialize-imports` (default on in `compile-server` via `AUTO_MATERIALIZE_IMPORTS=1`) or `POST /v1/workspaces/{id}/materialize`, the server parses Lean `import` headers in pure Python (<1 ms) and checks for upstream `.olean`s missing from `.lake/packages/*/.lake/build/lib/lean/`.
    - Only the validated upstream module names are fetched/built inside a **shared per-layer immutable-base staging directory** (`upstream-stage/<layer>-<tc>`) under trusted `inbox` (`LAKE_RESTORE_ARTIFACTS=true`, optional `LAKE_CONFIG`)—**zero agent code ever enters trusted mode**.
    - Newly materialized upstream `.olean`/`.trace` files are published into `shared-packages/<layer>-<toolchain>/packages` via atomic temp-file + `os.replace()` (add-only: existing files are skipped so hardlinked base-layer files in `layer.path` are never mutated in place). Because every workspace symlinks `.lake/packages` to `shared-packages`, newly materialized upstream `.olean`s are immediately visible across all workspaces on that layer without per-workspace copying; the agent's own `lake --old serve` and `lake --old build` remain 100% offline inside `inbox --isolated`.

### 3.2 Manifest-addressed sync (crash-proof, restart-proof)

Instead of fragile incremental "dirty diff" assumptions, sync uses a **two-step content-addressed manifest handshake**:

1. Client walks the local project (skipping `.git/`, `.lake/`, build outputs, and configured excludes) and sends `POST /v1/workspaces/{id}/sync`:
   ```json
   {
     "toolchain": "v4.36.0",
     "base_layer": "uw-commons-v4360",
     "manifest": {
       "UWCommons/KleeMinty/DeformedCube.lean": "<sha256>",
       "formalizations/klee-minty.json": "<sha256>"
     },
     "keep_dirs": ["UWCommons"],
     "blobs": {}
   }
   ```
2. Server compares `manifest` against its current workspace files and returns `need_blobs: [<sha256>, ...]` for any hash it does not yet have (zero re-uploads for unchanged files; instant recovery if the server restarted on a fresh node).
3. Client uploads only missing blobs (`blobs: {<sha256>: "<base64>"}`), and the server atomically applies the exact workspace state:
   - **Hardlink-safe writes:** Modified files are written via `scratch.replace_file()` (unlinks before writing) so untouched files retain their `mtime` and base-layer inodes are never modified.
   - **Strict path & metadata validation:** Rejects absolute paths, `..`, `.lake/*`, `.git/*`, symlinks escaping the workspace root, and live mutations to `lean-toolchain`, `lakefile.toml`, `lakefile.lean`, or `lake-manifest.json` (`409 metadata_change_requires_layer_rebuild`).
   - **Full Lean 4 `module`-system artifact purge on delete/rename:** When a tracked `.lean` file `A/B/Foo.lean` is removed from `manifest`, the server unlinks `A/B/Foo.lean` **and** removes every corresponding project-local artifact under `.lake/build/`:
     - `.lake/build/lib/lean/A/B/Foo.{olean,olean.server,olean.private,ilean,trace}`
     - `.lake/build/ir/A/B/Foo.{c,ir,o,setup.json,irsetup.json,hash}`
     This eliminates the "ghost `.olean` soundness hole" where deleted modules keep compiling locally.
   - **Empty globbed directory preservation:** Preserves directories listed in `keep_dirs` (e.g. `UWCommons/` when `lakefile.toml` declares `globs = ["UWCommons.*"]`) so Lake 5 never aborts with `ENOENT`.
   - **Strict write-before-LSP ordering:** All disk writes and deletions complete *before* notifying any warm `LeanLspSession` (`didClose` deleted URIs + `workspace/didChangeWatchedFiles`).

---

## 4. Container Hardening, LSP Pool & Async Builds

### 4.1 Safe env allowlist in `inbox --isolated`

`inbox --isolated` keeps all existing hardening (`--containall --cleanenv --no-mount bind-paths,hostfs,home,cwd --net --network none`, scrubbing `APPTAINER_*` / `SINGULARITY_*`, mounting `$LEAN_HOME` and `.lake/packages` `:ro`, hiding `/gscratch`) while adding an explicit, strictly validated allowlist for two safe runtime variables:

- `LEAN_NUM_THREADS` (validated positive integer) — prevents Lean inside the container from reading `/sys/devices/system/cpu/online` (64–192 host cores on Klone) and spawning a 100+ thread pool inside a 4-CPU `taskset` slice.
- `TZ` (validated timezone string, e.g. `UTC`) — preserves deterministic timezone inside `--cleanenv`.

No other variables pass through `--cleanenv`.

### 4.2 Interactive LSP Pool (`LeanLspSession`)

- **Workspace-level LRU pool (`--max-lsp-sessions`):** Bounds concurrent warm `lake --old serve` processes to fit available node RAM (`compile-server` defaults to `6` for `>= 96 GB`, `4` for `>= 48 GB`, or `2` below 48 GB, overridable via `MAX_LSP_SESSIONS`). Passing `--old` matches `lake --old build` and prevents trace-hash recomputation on cached layers. Evicts least-recently-used idle sessions cleanly (`close()` + `killpg`) while leaving `/scr` `.olean`s intact.
- **Writable workspace `.lake` (`rw_lake=True` on private CoW workspace):** Allows `lake setup-file` inside `inbox --isolated` (`INBOX_RW_LAKE=1`, `.lake/packages:ro`) to resolve multi-file workspace `importArts` without hitting `EROFS`.
- **Per-session open-file LRU cap (`--max-open-files`, configurable; default `12`):** Automatically sends `textDocument/didClose` for the oldest open URI when the cap is exceeded, bounding per-session `FileWorker` memory without thrashing small multi-file edits.
- **Silent file-worker crash recovery:** On a timeout or server crash for a specific URI, `LeanLspSession` executes at most **one** automatic `didClose` → `didOpen` retry and records `recovered: true` on `LspCheckResult`.
- **Live module refresh:** Exposes `notify_watched_files(changes)` sending `workspace/didChangeWatchedFiles` after workspace syncs and after `lake build` completes so dependent open files pick up new `.olean`s.

### 4.3 Async Build Pool (`POST /v1/workspaces/{id}/builds`)

- **Non-blocking `202 Accepted` lifecycle:**
  - `POST /v1/workspaces/{id}/builds` enqueues a build on a dedicated CPU-pinned build slot (`taskset -c <slice>`, disjoint from LSP CPUs!) and immediately returns `202` with `build_id`.
  - `GET /v1/builds/{build_id}` returns `{build_id, workspace_id, state, exit_code, elapsed_s, log_tail, log_offset}` (supports incremental log polling with `?offset=N`).
  - `DELETE /v1/builds/{build_id}` cancels a queued or running build immediately via `os.killpg(..., SIGKILL)`.
- **Build command mechanics:**
  - Defaults to `lake build --no-ansi [targets...]` (or `lake --old build --no-ansi` when `old: true` is passed for restored/cached layers, per `AGENTS.md` Tip #4).
  - Never passes nonexistent `lake build -j`; bounds parallelism via `--env LEAN_NUM_THREADS=<slot_cpus>` + `taskset -c <slice>`.
  - Optionally accepts a generic argv command (e.g. `["lake", "env", "lean", "..."]` or downstream audit scripts) so `lean-klone` stays 100% cluster-mechanics-only without embedding `sorry`/axiom policy (`AGENTS.md` Invariant #9).
- **Post-build LSP notification:** On build completion (`exit_code == 0`), notifies the workspace's active `LeanLspSession` via `workspace/didChangeWatchedFiles` for newly built artifacts/sources.

---

## 5. Honest Memory Sizing, CPU Partitioning & Userspace OOM Guard

### 5.1 Sizing by concurrency (not a fixed 128 GB tax)

Working on a single paper over prebuilt Mathlib/TauCeti fits comfortably in ~4–12 GB; what drives server RAM is **how many concurrent Lean processes** (`lake serve` `FileWorker`s + parallel `lake build` modules) you allow on one shared Slurm cgroup:

| Use case | Suggested Klone Profile | LSP CPUs / Sessions | Build Slots × CPUs | Target RAM budget |
| --- | --- | --- | --- | --- |
| Single agent / personal dev | `8 CPUs / 48–64 GB` | 4 CPUs / 4 sessions | 1 slot × 4 CPUs | ~6–10 GB/worker + headroom |
| Small multi-agent team (2–4 agents) | `16 CPUs / 128 GB` | 8 CPUs / 6 sessions | 2 slots × 4 CPUs | ~80% soft guard (~102 GB) |
| Heavy multi-agent (`uw-commons` burst) | `32 CPUs / 192–320 GB` | 16 CPUs / 6+ sessions | 2–3 slots × 8 CPUs | ~80% soft guard (~153–256 GB) |

Note: LSP CPUs and build-slot CPUs are **explicitly partitioned into disjoint core sets** (never 100% assigned to builds), fixing the `partition_cpus(1) == []` single-slot edge case cleanly. When `--lsp-cpus` is omitted on nodes with `>= 8` cores, `allocate_server_cpu_slices` splits cores roughly 50/50 between LSP and build slots (e.g., 16 cores with `build_slots=2` → `8` LSP CPUs + `2×4` build CPUs).

### 5.2 Userspace Memory Guard (`Pss` + Cgroup `memory.current`)

Under Slurm cgroups (`OOMKillStep` / `memory.oom.group=1`), hitting 100% of `mem_gb` kills the **entire** server job simultaneously. To prevent one runaway build from taking down every workspace:

1. **Accurate per-session accounting:** Read `Pss` (Proportional Set Size) from `/proc/<pid>/smaps_rollup` across child processes rather than summing `VmRSS` (which double-counts shared `mmap`'d `.olean` files across `FileWorker`s).
2. **Soft ceiling guard (`--memory-soft-limit-pct 80`):** A lightweight watchdog thread reads cgroup `memory.current` (falling back to summed tree `Pss`). Above the soft threshold, it first evicts idle LSP sessions; if still above the threshold, it aborts the newest/largest active build via `killpg`, marks that build `state = "failed"`, `reason = "memory_limit_exceeded"`, and keeps the server and all other workspaces alive!

---

## 6. HTTP API Contract (over `0700` Unix Domain Socket)

All endpoints speak HTTP/1.1 JSON over `/scr/$USER/lean-klone/server/<job_id>/api.sock`:

| Method & Path | Purpose |
| --- | --- |
| `GET /v1/health` | Non-blocking counters: `state` (`ready`/`draining`), active builds, warm LSP count, `/scr` free bytes, cgroup/`Pss` bytes, walltime remaining |
| `GET /v1/layers` | Registered `(toolchain, base_layer, path, sha256, packages, allow_metadata_overlay, trusted_for_materialize)` entries |
| `GET /v1/workspaces` | List active workspaces on `/scr` |
| `POST /v1/blobs` | Stage bounded chunks of content-addressed file blobs for large-repo (e.g. 64k-file) syncs |
| `POST /v1/environments/ensure` | Reuse or dynamically provision a trusted dependency layer (with `409 capacity_advisory` when node headroom is tight) |
| `POST /v1/workspaces/{id}/sync` | Manifest handshake (`manifest` + optional `blobs` + `keep_dirs` + `allow_metadata_overlay`) → returns `need_blobs` or applies atomically |
| `POST /v1/workspaces/{id}/analyze` | Transitive local/upstream `.olean` readiness scan (handles `lakefile.toml` & `lakefile.lean` `srcDir`, cycle-safe) |
| `POST /v1/workspaces/{id}/promote-layer` | Promote a warm workspace's `.lake/build` into a read-only live layer (`trusted_for_materialize=False`, symlinked shared packages) |
| `POST /v1/workspaces/{id}/materialize` | Explicitly fetch/build missing upstream package `.olean`s via the isolated base-layer staging dir |
| `POST /v1/workspaces/{id}/check` | Incremental LSP diagnostics on file(s) via warm `LeanLspSession` |
| `POST /v1/workspaces/{id}/goal` | Tactic goal (`$/lean/plainGoal`) at 1-indexed `(file, line, col)` |
| `POST /v1/workspaces/{id}/builds` | Enqueue async build (`202 Accepted` → `build_id`) |
| `GET /v1/builds/{build_id}` | Poll build status, exit code, and incremental log tail (`?offset=N`) |
| `DELETE /v1/builds/{build_id}` | Cancel queued or running build (`killpg`) |
| `DELETE /v1/workspaces/{id}` | Close LSP and remove `/scr` workspace |
| `POST /v1/admin/drain` | Stop accepting new mutations/builds (`503 backend_draining`), finish in-flight |
| `POST /v1/admin/shutdown` | Graceful server shutdown |

Errors return `{ok: false, error: {code, retryable, message, details}}`, cleanly separating retryable infrastructure states (`workspace_not_found`, `backend_draining`, `server_overloaded`, `worker_crashed`, `memory_limit_exceeded`, `timeout`) from terminal errors (`invalid_path`, `metadata_change_requires_layer_rebuild`, `unknown_layer`). Lean compilation errors remain normal `200 OK` responses (`ok: false`, `diagnostics: [...]` or `exit_code != 0`).

---

## 7. Slurm Lifecycle & `.ready.json` Hygiene

The `compile-server` Slurm template (`lean-klone job render compile-server`) enforces:

1. **No `--requeue`:** Prevents the same `job_id` from restarting on a new node while a stale `<job_id>.ready.json` still points to the old host.
2. **Immediate stale-file purge:** `rm -f -- "$READY_FILE"` runs at the very top of the script before `sif_setup`.
3. **Klone limits raised safely:** Raises `ulimit -s` (stack) and `ulimit -Sn` (open files) up to hard limits (`AGENTS.md` Tip #5) so large `module` files do not overflow `FileWorker` stacks.
4. **Zero-secret `.ready.json` (`0600`):** Contains only `schema`, `job_id`, `host`, `socket_path`, `started_utc`, `walltime_s`, `cpus`, `mem_gb`, `toolchains`, and `layers`—**no bearer tokens or credentials**.
5. **Keep trace recording on node-local `/scr`:** When enabling request tracing (`TRACE_JSONL` / `TRACE_BLOB_DIR`, i.e., `--trace-jsonl` / `--trace-blob-dir`), point both paths at node-local `/scr` (e.g., `/scr/$USER/lean-klone/traces/${JOB_ID}/`) rather than GPFS (`/gscratch`) to avoid GPFS metadata/fsync stalls on every HTTP request and blob write; copy the finished trace out to `/gscratch` on job exit if needed.
6. **Connecting from a workstation:**
   ```bash
   # Forward the compute node's 0700 Unix socket to a local port over your interactive SSH session:
   ssh -N -J klone -L 127.0.0.1:8740:/scr/$USER/lean-klone/server/<job_id>/api.sock <compute-node>

   # Use lean-klone client directly against the forwarded port (or --socket on-node):
   lean-klone client check --url http://127.0.0.1:8740 --workspace klee-minty \
       --project ./uw-commons --toolchain v4.36.0 --layer uw-commons-v4360 \
       UWCommons/KleeMinty/DeformedCube.lean
   ```

---

## 8. Future Phase 2: Optional Make-Before-Break Resize / Rollover

Once Phase 1 is validated live on Klone, a caller-side rollover helper can provide zero-downtime resizing between Slurm profiles (`small` ↔ `medium` ↔ `large`) or walltime rotation **without** data loss by using **manifest-version fencing**:

1. Submit replacement `Job B` while `Job A` continues serving 100% of traffic.
2. Wait for `Job B`'s `.ready.json` and `/v1/health == ready`.
3. Prewarm active workspaces on `B` using their latest manifest (manifest-addressed sync handles missing blobs cleanly).
4. **Fenced cutover:** Pause new mutations briefly (or drain `A`), verify `manifest_sha256` on `B` matches `A`'s final manifest (re-syncing any delta written during prewarm!), then atomically flip traffic to `B` and gracefully shut down `A`.

*(Note: Unattended rollover requires running the controller on a host with non-interactive Slurm access; interactive workstations can trigger `resize` on demand over an active Duo-authenticated SSH ControlMaster.)*

---

## 10. Ergonomic Agent CLI (`lean-klone work`)

For interactive agents and local developer loops, `lean-klone work` wraps `CompileServerClient` with automatic discovery, auto-sync, retry/re-sync resilience, and compact Lean-style output:

```bash
export LEAN_KLONE_SOCKET=/tmp/lk-klone.sock   # or LEAN_KLONE_URL=http://127.0.0.1:8740
# Optional overrides (auto-detected from CWD + server /v1/layers by default):
# export LEAN_KLONE_LAYER=uw-commons-v4360
# export LEAN_KLONE_WORKSPACE=my-branch

lean-klone work status
lean-klone work check UWCommons/KleeMinty/Vertices.lean
lean-klone work goal  UWCommons/KleeMinty/Vertices.lean 515:3
lean-klone work build UWCommons/KleeMinty/Vertices.lean   # accepts .lean path or Lake module
lean-klone work analyze UWCommons/KleeMinty/Vertices.lean # transitive .olean readiness scan
lean-klone work promote-layer --name uwc-warm             # promote warm workspace to live layer
lean-klone work clean
lean-klone server advise --project .                      # check server headroom + Klone partitions before scaling out
```

- Auto-detects the enclosing Lean 4 project root (`lean-toolchain` + `lakefile`/`lake-manifest.json`), parses the toolchain tag, derives a deterministic per-worktree workspace ID, and resolves the matching registered base layer from `/v1/layers`.
- Automatically syncs dirty files before `check` / `goal` / `build`, retries transient `409`/`503` responses, and transparently re-syncs on `404 workspace_not_found` (e.g. after TTL expiry or server restart).
- Emits concise `file:line:col: severity: message` diagnostics by default, or structured JSON with `--json`.
