# `lean-klone` Architecture & Design Principles

> **Purpose:** This is the canonical, evergreen architectural guide for `lean-klone` — a zero-dependency, HPC-native Lean 4 build, caching, and shared compute-node compile/LSP infrastructure for collaborative mathematical library formalization (e.g., `uw-commons`, `CFSG`, `Stacks`, `Carleson`).
>
> **How to read this document:** Following the `ARCHITECTURE.md` and GHC `Note [...]` conventions, this document defines the **mental model**, **core abstractions**, **module boundaries**, and **named invariants** (`Note [...]`) referenced directly by code and tests. It names **symbols, not line numbers**, and maps every invariant to its enforcing contract and negative test. Detailed operational manuals live in [`docs/DESIGN.md`](docs/DESIGN.md), [`docs/SERVER.md`](docs/SERVER.md), and [`docs/STORAGE.md`](docs/STORAGE.md).

---

## 1. Thesis & Design Philosophy

Lean 4 library verification at scale is **denotationally simple**: an immutable store of content-addressed build artifacts, a pure derivation graph `(Toolchain × Pins × SourceTree) → Artifacts`, and a stateful incremental query cache (`lake serve`) over a mutable leaf overlay.

A functional architectural model does not automatically make implementation easy: content-addressed storage, incremental invalidation, crash-safe synchronization, and OS sandboxing are themselves subtle engineering problems. Maintainability is therefore earned by pairing a small algebraic core with modular, size-bounded files (`<= 1,100` LoC per module), executable boundary contracts, and negative tests.

The ambition is bigger than latency benchmarks: **to build Lean 4 infrastructure that ten researchers and their AI agents can continue improving over several years without eventually needing a dedicated infrastructure engineering team just to keep it operational.**

`lean-klone` pursues that goal along five axes rather than burying Lean under cloud orchestration, relational databases, or VM image baking:

1. **Filesystem-native, content-addressed truth (no split-brain DB):** Immutable packs/layers with cryptographic receipts (`.ok`), manifest-addressed convergence, durable promoted-layer exports, and zero external database or fleet controller. If a compute node restarts or is preempted, the rollover proxy and next client sync converge state automatically.
2. **One direct hop with explicit contracts & blame:** Clients speak HTTP/1.1 JSON directly to a `0700` compute-node Unix domain socket (or through `RolloverProxyServer` / `ssh -L`). Every boundary assigns crisp blame — distinguishing Lean compiler diagnostics (`200 OK`, `ok: false`) from client contract violations (`400`/`409`, non-retryable), layer interface mismatches, and transient host resource faults (`503`/`507`, retryable).
3. **Hard OS isolation & typed trust boundaries:** Untrusted candidate/AI code always runs inside `inbox --isolated` (kernel/Apptainer `--containall --network none`, read-only toolchain & `.lake/packages`, `/gscratch` unmounted, Lake cache disabled). Trusted network/cache operations are strictly isolated from agent source trees.
4. **Built for living, multi-file libraries:** Combines **constructive traces** (immutable shareable layers across workspaces, durable export + lazy auto-reload) with **early-cutoff incrementalism** (warm `lake --old serve` LSP, ranged `didChange`, `didChangeWatchedFiles`, reverse-import invalidation, and ghost-`.olean` purging on file delete).
5. **Cluster mechanics only, zero third-party deps:** `src/lean_klone/` imports only the Python >= 3.11 standard library and contains zero grading, benchmark, or `sorry`/axiom verdict policy (`AGENTS.md` Invariants #1 & #9).

---

## 2. Core Algebraic Model (Four Orthogonal Primitives)

Everything in `lean-klone` decomposes into four orthogonal concepts:

| Primitive | Mutability & Scope | Role | Primary Symbols |
| --- | --- | --- | --- |
| **Immutable Snapshot** | Read-only, content-addressed | Toolchains, verified repo/base layers, lazy & exported promoted layers, staged file blobs | `TrustedBaseLayer`, `UntrustedDerivedLayer`, `LazyLayerSpec`, `ArtifactMode`, `BlobStore`, `PackReceipt`, `PromotedLayerExportReceipt`, `content_sha`, `verify_base_layer_tar` |
| **Pure Derivation** | Idempotent, receipt-checked | Produces an immutable Snapshot from `(toolchain, pins, lexical_config)` | `base_layer_setup`, `EnvironmentProvisioner`, `UpstreamMaterializer`, `LayerManager.promote_workspace_layer`, `export_promoted_layer_archive` |
| **Workspace Custodian** | Mutable leaf overlay, bounded resource tree | Owns one logical branch's `/scr` dir, refcounted LSP session, build queue slot, and PSS quota | `WorkspaceCustodian`, `_LspPool`, `_BuildScheduler`, `_CheckGate`, `WorkspaceSyncService`, `EphemeralRunner`, `BuildRunner`, `compose_layered_workspace` |
| **Capability-Typed Action** | Explicit effect class | `Analyze` (pure read), `Check`/`Goal`/`Axioms` (isolated read/LSP), `Build` (isolated write), `Materialize` (trusted parent only) | `analyze_workspace`, `check_files`, `check_ephemeral`, `query_goal`, `inspect_axioms`, `submit_build`, `materialize_workspace_imports` |

---

## 3. Durability Tiers & Dataflow (Salsa / Nix Lens)

Large Lean corpora (50k–64k modules, 150+ GB `.olean` trees) stay interactive only when **high-durability inputs are never re-validated on low-durability edits**:

```text
Tier 0 — Immutable Cluster & Toolchain Store (Durability: HIGH, Read-Only)
  • noble-scm.sif, toolchains/<V>/, shared-packages/<layer>-<V>/packages
  • Hardlinked once per layer (`cp -al`, `core.trustctime=false`, detached `.git/{config,index}`)
  • Bind-mounted `:ro` into every isolated container via realpath resolution

Tier 1 — Compiled Library Closure (Durability: MEDIUM, Copy-on-Write / Promotable / Exportable)
  • Base layer `.lake/build/` and `.lake/config/` reflink into workspaces (`cp --reflink=auto` on XFS `/scr`)
  • Lazy layers unpack on first use (with optional `--max-lazy-layers` LRU cap)
  • Warm built local closures promoted via `promote-layer` into strictly immutable read-only
    `UntrustedDerivedLayer`s (preserving `.lake/config` and symlinking `.lake/packages` to Tier 0
    so promotion copies 0 bytes of upstream packages), optionally exported to durable relocatable
    `.tar` + `.tar.ok` archives and auto-reloaded lazily on server restart

Tier 2 — Active Branch Overlay & Ephemeral Scratch Pool (Durability: LOW, Mutable per Workspace)
  • Content-addressed manifest sync (`POST /v1/blobs` chunked + full/delta `POST /v1/workspaces/{id}/sync`)
  • Client-side `(mtime_ns, size)` stat cache outside user checkouts (`scan_workspace_manifest`)
  • Hardlink-safe writes (`replace_file`), strict write-before-LSP ordering, line-aligned ranged
    `didChange`, full `module` artifact purge on delete (`purge_module_artifacts`) & reverse-import closure
  • Pooled stateless ephemeral scratch slots (`EphemeralRunner`) with bounded content-hash LRU cache
```

**Why this matters:** Editing 1 `.lean` file in a 477k-job corpus (`CFSG`) or `uw-commons` never re-hashes `.lake/packages`, never copies `.lake/packages`, and never re-elaborates unchanged imports or modules — yielding **~0.20–0.25 s** warm incremental checks.

---

## 4. Module Map & Strict Dependency Boundaries

After the PR #18–#24 modularization, `src/lean_klone/` is organized into focused, acyclic, stdlib-only modules, every one enforced to **`<= 1,100` LoC** by `tests/test_boundaries.py::test_module_line_count_budget`:

| Layer | Modules | Responsibility |
| --- | --- | --- |
| **0. Pure Primitives** | `validation.py`, `hashing.py` | Strict path/tag/Slurm/GPFS validation; cross-host deterministic content hashing |
| **1. Host & Scratch** | `scratch.py`, `runtime.py`, `config.py` | CoW/atomic `/scr` ops, `.server.lock` dead-server sweeper, process-group `Runner`, cgroup/PSS/VMA probes, TOML config |
| **2. Packs & Layers** | `packs/{models,verify,compose,normalize,export}.py` (`packs/__init__.py`) | Receipts/pins, relocatability verifier, thin workspace composition & portable archive extraction, trace normalizer, durable promoted-layer export & startup discovery |
| **3. Single-Session LSP** | `lsp.py` | Persistent single-workspace `lake --old serve` JSON-RPC session (ranged `didChange`, `goal_for_line`, `didClose` abort/idle eviction, framed-protocol safety) |
| **4. Blobs, Store & Custodian** | `blobs.py`, `store.py`, `lsp_pool.py`, `custodian.py`, `metrics.py` | TOCTOU-safe refcounted `BlobStore` + `TraceRecorder` + `ApiError`; typed trust layers & `UpstreamMaterializer`; refcounted LRU `_LspPool`; `WorkspaceCustodian`, `_BuildScheduler`, `_CheckGate`; rotating JSONL `MetricsHeartbeatWriter` |
| **5. Server Collaborators** | `env_provisioner.py`, `layer_manager.py`, `workspace_sync.py`, `ephemeral.py`, `build_runner.py`, `soundness.py` | Cold env provisioning; layer registry/lazy mounting/promotion/export/GC; full & delta sync + DAG analysis; pooled stateless ephemeral check/goal; async isolated builds; reverse-import closure invalidation & policy-free `Lean.collectAxioms` inspection |
| **6. Core Engine & Slurm** | `server.py`, `slurm.py` | `CompileServerEngine` facade & watchdog; Slurm job templates (`compile-server`, `pack-toolchain`, `pack-repo`) & live `advise_cluster_capacity` |
| **7. Transport & Proxy** | `http_api.py`, `proxy.py` | HTTP/1.1 Unix-socket wire transport (`CompileHttpServer`, `.ready.json`, instance-fenced pointer metadata); `RolloverProxyServer` |
| **8. Client & CLI** | `client.py`, `work_client.py`, `cli.py`, `cli_work.py` | Thin HTTP/Unix `CompileServerClient`; auto-discovering `WorkClient` with rollover retry/re-sync; unified `lean-klone` & `lean-klone work` CLI |

### Forbidden Dependencies & Boundary Rules (Non-Negotiable)
- **Stdlib-only & size-bounded (`tests/test_boundaries.py`):** `src/lean_klone/` imports only Python >= 3.11 stdlib or internal `lean_klone.*` modules, never imports any `lean_klone.tasks` layer, and every `.py` module stays `<= 1,100` LoC (`MAX_MODULE_LINES = 1100`).
- **Acyclic bottom-up layering:**
  - `lsp.py` MUST NOT know about HTTP, Slurm, or multi-workspace scheduling; it manages one `LeanLspSession`.
  - `blobs.py` and `store.py` MUST NOT import `custodian.py`, `server.py`, `http_api.py`, or `lsp.py`.
  - `server.py` MUST NOT import `http.server`, `socketserver`, `http_api.py`, `proxy.py`, or `slurm.py`.
  - `client.py` and `work_client.py` MUST NOT import `server.py` or `http_api.py`.
  - `proxy.py` MUST remain decoupled from `server.py` and `http_api.py` (imports only `validation.py`).
- **Typed trust boundary:** `UpstreamMaterializer` MUST NOT accept `UntrustedDerivedLayer` or ever read agent `.lean` files or untrusted `lakefile.lean` code (`Note [Typed Trust Boundary]`).

---

## 5. Boundary Contracts & Blame Model (Racket / Liquid Haskell Lens)

Every HTTP/CLI boundary classifies outcomes into four disjoint blame domains so thin clients and LLM agents never guess whether to retry or fix their input:

| Outcome Class | HTTP / Exit | `retryable` | Blame & Expected Caller Action |
| --- | --- | --- | --- |
| **Lean Semantic Result** | `200 OK` (`ok: true/false`, `diagnostics: [...]`) | `false` | Normal Lean compiler feedback — agent edits code |
| **Client Contract Violation** | `400` / `403` / `409` (`invalid_path`, `metadata_change_requires_layer_rebuild`, `layer_already_exists`, `layer_in_use`, `cannot_delete_base_layer`, `untrusted_upstream_url`) | `false` | Caller violated workspace/layer/manifest/URL contract — fix input, choose a new layer name, or rebuild layer |
| **Capacity Advisory** | `409 capacity_advisory` | `false` | Node RAM or `/scr` headroom tight — run `lean-klone server advise`, clean idle workspaces, or pass `force=true` |
| **Transient Host / Worker Fault** | `404 workspace_not_found`, `409 workspace_busy`/`workspace_dirty`, `499 client_disconnected`, `502`/`503`/`504`/`507` (`worker_crashed`, `worker_oom_killed`, `vma_or_memory_exhausted`, `scratch_full`, `backend_draining`, `backend_rollover`, `server_overloaded`) | `true` | Infrastructure/resource fault — `WorkClient` auto-resyncs or retries with jittered backoff |

---

## 6. Named Invariants (`Note [...]` Catalog)

Every non-obvious system invariant has a canonical name cited in code and pinned by automated negative tests:

### `Note [Typed Trust Boundary]`
- **Invariant:** Trusted `inbox` (`isolated=False`, rw `/gscratch`, network access) executes **only** `TrustedBaseLayer` instances carrying server-generated or pre-verified cluster metadata (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, and pre-registered non-overlay cluster layers). Agent `.lean` files and untrusted workspace `lakefile.lean` **never** enter `UpstreamMaterializer` or `EnvironmentProvisioner`. Promoted layers are unconditionally constructed as `UntrustedDerivedLayer` (statically ineligible for `_get_lock_and_stage`) and delegate materialization exclusively to their `TrustedBaseLayer` ancestor (`parent_layer`) or fail closed (`403 untrusted_layer_for_materialize`, `blame: "layer_contract"`).
- **Enforced by:** `TrustedBaseLayer`, `UntrustedDerivedLayer`, `UpstreamMaterializer.resolve_trusted_layer`, `LayerManager.promote_workspace_layer`.
- **Verified by:** `tests/test_cold_onboarding.py`, `tests/test_architecture_refactor.py::TestTypedLayersAndLexicalHygiene`, `tests/test_trust_layers.py`.

### `Note [Lexical Layer Hygiene]`
- **Invariant:** Per-layer environment settings (`TrustedBaseLayer.lake_config_file`, `LAKE_ARTIFACT_CACHE`, package pins, CPU thread limits) are **lexically scoped** to the specific layer/derivation, never leaked dynamically across unrelated repos or inherited from ambient host `nproc` (e.g., 192 host cores leaking into a 16-CPU Slurm cgroup). Both `inbox` and `inbox --isolated` default `LEAN_NUM_THREADS` to `${SLURM_CPUS_PER_TASK:-}` when unset, and `inbox --isolated` explicitly sets `LAKE_NO_CACHE=1` and `LAKE_ARTIFACT_CACHE=false`.
- **Enforced by:** `TrustedBaseLayer.lake_config_file`, `UpstreamMaterializer.ensure_modules`, `EnvironmentProvisioner.default_build_synthetic_env`, `shell/env.sh::inbox`.
- **Verified by:** `tests/test_architecture_refactor.py::TestTypedLayersAndLexicalHygiene`, `tests/test_shell.py`.

### `Note [Hermetic Closure & Metadata Overlay]`
- **Invariant:** Strict project layers (`allow_metadata_overlay=False`) reject all live mutations to `{lean-toolchain, lakefile.toml, lakefile.lean, lake-manifest.json}` (`409`). Overlay-capable layers (`ensure` synthetic envs, promoted layers) keep `lean-toolchain` strictly immutable, allow `lakefile.{toml,lean}` replacement (unlinking the opposite format and evicting warm LSP), validate that `lake-manifest.json` `{pkg: rev}` pins are an exact subset of the layer's pinned packages, and reject parent-escaping relative path dependencies (`../...`) with `400 non_hermetic_path_dependency` (`blame: "layer_contract"`) *before* any disk write.
- **Enforced by:** `WorkspaceSyncService.sync_workspace`, `manifest_pins_are_subset`, `validate_hermetic_project_closure`.
- **Verified by:** `tests/test_server.py`, `tests/test_cold_onboarding.py`, `tests/test_architecture_refactor.py::TestHermeticClosureAndInterfaceWarnings`.

### `Note [Write-Before-LSP, Ranged didChange & Ghost-.olean Soundness]`
- **Invariant:**
  - All workspace file writes and deletions complete atomically via `replace_file` *before* notifying `LeanLspSession`.
  - When updating an already-open document, `LeanLspSession._sync_file` computes a line-aligned ranged edit (`_incremental_text_change`) so unchanged leading `import` headers remain cached in Lean's `FileWorker` rather than triggering full header re-elaboration.
  - Removing a tracked `.lean` file (or an untracked base-layer `.lean` file omitted from a full/delta sync) unlinks the file and purges every corresponding Lean 4 `module`-system artifact (`.olean`, `.olean.server`, `.olean.private`, `.ilean`, `.trace`, `.hash`, `.lake/build/ir/*`), resolving `srcDir` authoritatively from both `lakefile.toml` and `lakefile.lean`.
  - `BuildRunner.submit_build(..., invalidate_dependents_of=...)` computes the local reverse-import closure (`compute_reverse_import_closure`), purges all affected artifacts under `rec.fs_lock`, closes affected warm LSP documents, and appends the topologically ordered affected modules to the build targets.
- **Enforced by:** `purge_module_artifacts`, `purge_reverse_import_closure_locked`, `WorkspaceSyncService.sync_workspace`, `LeanLspSession._sync_file`, `_incremental_text_change`.
- **Verified by:** `tests/test_lsp.py`, `tests/test_layers_and_soundness.py`, `tests/test_server.py`, `tests/test_sync_transactions.py`.

### `Note [Policy-Free Kernel Axiom Inspection]`
- **Invariant:** `POST /v1/workspaces/{id}/axioms` (`soundness.py`) inspects compiled `.olean` declarations strictly read-only inside `inbox --isolated` (`rw_lake=False`), running a generated Lean 4 driver over `lake env lean --stdin` that imports only `Lean`, loads the target module with `Lean.importModules ... (loadExts := false)` (never executing candidate macros, notations, or initializers), and queries `Lean.collectAxioms`. It returns raw kernel facts (`{found, axioms}`) without making grading or `sorry`-policy judgments.
- **Enforced by:** `render_axioms_driver`, `execute_axioms_inspection`, `parse_axioms_output`, `CompileServerEngine.inspect_axioms`.
- **Verified by:** `tests/test_layers_and_soundness.py`.

### `Note [Immutable Promoted Layers, .lake/config Preservation & Durable Export]`
- **Invariant:** Promoted layers (`UntrustedDerivedLayer`) are strictly immutable (`409 layer_already_exists` on duplicate name, staged atomically via `os.rename`), copy `.lake/build` and `.lake/config` while stripping symlinks (`copy_tree_skipping_symlinks`), and symlink `.lake/packages` to Tier 0 shared packages. Deleting a promoted layer (`DELETE /v1/layers/{name}`) or evicting via `--max-promoted-layers` is refcounted against active workspaces, derived layers, and layer pins (auto-reaping idle `ephemeral-*` workspaces, rejecting active references with `409 layer_in_use`, and forbidding base-layer deletion with `403 cannot_delete_base_layer`). Durable export (`packs/export.py::export_promoted_layer_archive`) normalizes all traces (`normalize_pack_tree`), verifies relocatability, omits node-local `.lake/packages` symlinks (recording `parent_layer` in `<name>--<tc>.tar.ok`), and publishes atomically; servers configured with `--promoted-layers-export-dir` discover verified receipts at boot and register them as lazy layers that re-attach their parent's shared packages on first use.
- **Enforced by:** `LayerManager.promote_workspace_layer`, `LayerManager.export_promoted_layer`, `LayerManager.delete_layer`, `export_promoted_layer_archive`, `discover_exported_promoted_layers`.
- **Verified by:** `tests/test_layers_and_soundness.py`, `tests/test_packs.py`, `tests/test_server.py`.

### `Note [Process-Group, Memory & Scratch Blast-Radius Containment]`
- **Invariant:** Every subprocess capable of spawning `lake`/`lean`/`apptainer` runs in its own session (`start_new_session=True`) and terminates via `os.killpg(..., SIGKILL)` on cancel, timeout, or eviction. Memory accounting uses `/proc/<pid>/smaps_rollup` `Pss` and cgroup v2 `memory.current - inactive_file` working set. The watchdog recycles bloated LSP sessions per-tenant (`--max-lsp-session-mem-pct`), aborts runaway builds above the soft ceiling (`memory_limit_exceeded`), force-kills the highest-PSS busy LSP above the critical ceiling, prunes old/oversized blobs safely via `BlobStore.pin_blobs` + `prune()`, and writes rotating JSONL health heartbeats (`MetricsHeartbeatWriter`, `.1` rotation at 10 MiB). Each server holds an exclusive `flock` on `<work_root>/.server.lock` so `--sweep-dead-servers` safely deletes only orphaned sibling server directories whose lock is unheld and older than 60 s.
- **Enforced by:** `Runner.popen`, `read_process_tree_pss_bytes`, `read_cgroup_memory_bytes`, `CompileServerEngine.run_watchdog_tick`, `BlobStore.pin_blobs`, `MetricsHeartbeatWriter`, `acquire_server_dir_lock`, `sweep_dead_server_dirs`.
- **Verified by:** `tests/test_server.py`, `tests/test_server_stress.py`, `tests/test_scratch.py`, `tests/test_runtime.py`.

### `Note [Bounded Streaming Sync & Compact Traces]`
- **Invariant:** Large repos (e.g., 64k-file `Stacks`) never load all blobs into one JSON payload or scan all files synchronously during `sync`. Clients stream bounded chunks (`<=256` files / `<=12 MiB` raw) to `POST /v1/blobs`, server pins candidate digests in `BlobStore` and applies one file at a time, `auto_materialize_imports` skips bulk initial scans (`>256` `.lean` files) in favor of targeted `check`/`goal` materialization, and `trace.jsonl` stores large manifests (`>500` entries) out-of-band by `manifest_blob_sha256`.
- **Enforced by:** `BlobStore`, `CompileServerClient.sync_manifest`, `MAX_SYNC_AUTO_MATERIALIZE_FILES`, `TRACE_INLINE_MANIFEST_MAX_FILES`.
- **Verified by:** `tests/test_cold_onboarding.py`, `tests/test_server.py`.

### `Note [Analysis Phase Before Execution]`
- **Invariant:** `POST /v1/workspaces/{id}/analyze` performs a pure, cycle-guarded transitive import walk (respecting `lakefile.toml` and `lakefile.lean` `srcDir`) to separate `ready_count`, `missing_local`, `missing_upstream`, and `unknown_imports` in milliseconds before committing build slots, and emits static `interface_warnings` when a non-`module` file imports upstream modules on a `public_only` layer (lacking `.olean.private`).
- **Enforced by:** `WorkspaceSyncService.analyze_workspace`, `module_to_local_lean_path`, `detect_layer_artifact_mode`, `file_uses_module_system`.
- **Verified by:** `tests/test_cold_onboarding.py`, `tests/test_architecture_refactor.py::TestHermeticClosureAndInterfaceWarnings`.

---

## 7. Known Architectural Debt & Elegance Roadmap

### Retired
- ~~**Typed trust/interface split (`TrustedBaseLayer`, `UntrustedDerivedLayer`, `ArtifactMode`, `ApiError.blame`).**~~
- ~~**Lexical per-layer `lake_config` & uniform `inbox` CPU cap.**~~
- ~~**Static closure pre-flight for escaping relative path deps (`validate_hermetic_project_closure`).**~~
- ~~**Gen-1 vs. Gen-2 slimming pass & core modularization (PR #18):**~~ Decomposed monolithic `packs.py`, `server.py`, `custodian.py`, `store.py`, `client.py`, and `cli.py` into focused `<= 1,100` LoC modules (`packs/{models,verify,compose,normalize,export}.py`, `blobs.py`, `lsp_pool.py`, `env_provisioner.py`, `layer_manager.py`, `workspace_sync.py`, `ephemeral.py`, `build_runner.py`, `soundness.py`, `metrics.py`, `http_api.py`, `proxy.py`, `work_client.py`, `cli_work.py`), pinned by `tests/test_boundaries.py`.
- ~~**48-hour reliability, soundness, and rollover hardening (PR #19–#24):**~~ Added Slurm courtesy defaults + rotating heartbeat metrics + `.server.lock` dead-server sweeper, immutable promoted-layer GC + durable export/lazy reload, reverse-import invalidation + `Lean.collectAxioms` inspection, LSP latency/memory/heartbeat guards + ranged `didChange` + line-only goal, TOCTOU-safe blob pruning, and `RolloverProxyServer` with `instance_id`-fenced pointers.

### Remaining
1. **Resumable stage-receipt derivations for large cold layers:** Add `.ok`-receipted derivation stages once a cold-layer bootstrap CLI command exists to use them (avoiding speculative abstractions without callers).
