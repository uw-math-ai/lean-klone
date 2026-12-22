# `lean-klone` Architecture & Design Principles

> **Purpose:** This is the canonical, evergreen architectural guide for `lean-klone` — a zero-dependency, HPC-native Lean 4 build, caching, and shared compute-node compile/LSP infrastructure for collaborative mathematical library formalization (e.g., `uw-commons`, `CFSG`, `Stacks`, `Carleson`).
>
> **How to read this document:** Following the `ARCHITECTURE.md` and GHC `Note [...]` conventions, this document defines the **mental model**, **core abstractions**, **module boundaries**, and **named invariants** (`Note [...]`) referenced directly by code and tests. It names **symbols, not line numbers**, and maps every invariant to its enforcing contract and negative test. Detailed operational manuals live in [`docs/DESIGN.md`](docs/DESIGN.md), [`docs/SERVER.md`](docs/SERVER.md), and [`docs/STORAGE.md`](docs/STORAGE.md).

---

## 1. Thesis & Design Philosophy

Lean 4 library verification at scale is **denotationally simple**: an immutable store of content-addressed build artifacts, a pure derivation graph `(Toolchain × Pins × SourceTree) → Artifacts`, and a stateful incremental query cache (`lake serve`) over a mutable leaf overlay.

A functional architectural model does not automatically make implementation easy: content-addressed storage, incremental invalidation, crash-safe synchronization, and OS sandboxing are themselves subtle engineering problems. Maintainability is therefore a **credible design objective, not an independently demonstrated outcome yet** — one we intend to earn by pairing a small algebraic core with executable boundary contracts and negative tests, and by systematically retiring the implementation debt tracked in §7.

The ambition is bigger than latency benchmarks: **to build Lean 4 infrastructure that ten researchers and their AI agents can continue improving over several years without eventually needing a dedicated infrastructure engineering team just to keep it operational.**

`lean-klone` pursues that goal along five axes rather than burying Lean under cloud orchestration, relational databases, or VM image baking:

1. **Filesystem-native, content-addressed truth (no split-brain DB):** Immutable packs/layers with cryptographic receipts (`.ok`), manifest-addressed convergence, and zero external database or fleet controller. If a compute node restarts or is preempted, the next client sync converges state automatically.
2. **One direct hop with explicit contracts & blame:** Clients speak HTTP/1.1 JSON directly to a `0700` compute-node Unix domain socket (forwarded via `ssh -L` from workstations). Every boundary assigns crisp blame — distinguishing Lean compiler diagnostics (`200 OK`, `ok: false`) from client contract violations (`400`/`409`, non-retryable), layer interface mismatches, and transient host resource faults (`503`/`507`, retryable).
3. **Hard OS isolation & typed trust boundaries:** Untrusted candidate/AI code always runs inside `inbox --isolated` (kernel/Apptainer `--containall --network none`, read-only toolchain & `.lake/packages`, `/gscratch` unmounted). Trusted network/cache operations are strictly isolated from agent source trees.
4. **Built for living, multi-file libraries:** Explores the sweet spot between **constructive traces** (immutable shareable layers across workspaces) and **early-cutoff incrementalism** (warm `lake --old serve` LSP + `didChangeWatchedFiles` + ghost-`.olean` purging on file delete).
5. **Cluster mechanics only, zero third-party deps:** `src/lean_klone/` imports only the Python ≥ 3.11 standard library and contains zero grading, benchmark, or proof-verdict policy (`AGENTS.md` Invariants #1 & #9).

---

## 2. Core Algebraic Model (Four Orthogonal Primitives)

Everything in `lean-klone` decomposes into four orthogonal concepts:

| Primitive | Mutability & Scope | Role | Primary Symbols |
| --- | --- | --- | --- |
| **Immutable Snapshot** | Read-only, content-addressed | Toolchains, verified repo/base layers, promoted `.lake/build` layers, staged file blobs | `TrustedBaseLayer`, `UntrustedDerivedLayer`, `ArtifactMode`, `BlobStore`, `PackReceipt`, `content_sha`, `verify_base_layer_tar` |
| **Pure Derivation** | Idempotent, receipt-checked | Produces an immutable Snapshot from `(toolchain, pins, lexical_config)` | `base_layer_setup`, `ensure_environment`, `UpstreamMaterializer`, `promote_workspace_layer` |
| **Workspace Custodian** | Mutable leaf overlay, bounded resource tree | Owns one logical branch's `/scr` dir, refcounted LSP session, build queue slot, and PSS quota | `WorkspaceCustodian`, `_LspPool`, `_BuildScheduler`, `compose_layered_workspace` |
| **Capability-Typed Action** | Explicit effect class | `Analyze` (pure read), `Check`/`Goal` (isolated LSP), `Build` (isolated write), `Materialize` (trusted parent only) | `analyze_workspace`, `check_files`, `query_goal`, `submit_build`, `materialize_workspace_imports` |

---

## 3. Durability Tiers & Dataflow (Salsa / Nix Lens)

Large Lean corpora (50k–64k modules, 150+ GB `.olean` trees) stay interactive only when **high-durability inputs are never re-validated on low-durability edits**:

```text
Tier 0 — Immutable Cluster & Toolchain Store (Durability: HIGH, Read-Only)
  • noble-scm.sif, toolchains/<V>/, shared-packages/<layer>-<V>/packages
  • Hardlinked once per layer (`cp -al`, `core.trustctime=false`, detached `.git/{config,index}`)
  • Bind-mounted `:ro` into every isolated container via realpath resolution

Tier 1 — Compiled Library Closure (Durability: MEDIUM, Copy-on-Write / Promotable)
  • Base layer `.lake/build/` reflinks into workspaces (`cp --reflink=auto` on XFS `/scr`)
  • Warm built local closures promoted via `promote-layer` into read-only live layers
    (symlinking `.lake/packages` to Tier 0 so promotion copies 0 bytes of upstream packages)

Tier 2 — Active Branch Overlay (Durability: LOW, Mutable per Workspace)
  • Content-addressed manifest sync (`POST /v1/blobs` chunked + `POST /v1/workspaces/{id}/sync`)
  • Client-side `(mtime_ns, size)` stat cache outside user checkouts (`scan_workspace_manifest`)
  • Hardlink-safe writes (`replace_file`), strict write-before-LSP ordering, full `module`
    artifact purge on delete (`purge_module_artifacts`)
```

**Why this matters:** Editing 1 `.lean` file in a 477k-job corpus (`CFSG`) or `uw-commons` never re-hashes `.lake/packages`, never copies `.lake/packages`, and never re-elaborates unchanged modules — yielding **~0.20–0.25 s** warm incremental checks.

---

## 4. Module Map & Strict Dependency Boundaries

`src/lean_klone/` is layered strictly bottom-up. **Forbidden dependencies** are as important as allowed ones:

```text
validation.py, hashing.py                 (pure primitives; zero subprocess/network/Slurm deps)
        │
        ▼
scratch.py, runtime.py, config.py         (FS CoW/atomic ops, cgroup/PSS/VMA probes, Runner)
        │
        ▼
packs.py                                  (immutable packs/layers, portable extract, srcDir/pins)
        │
        ▼
lsp.py                                    (single-workspace `lake --old serve` JSON-RPC session)
        │
        ▼
store.py                                  (typed trust layers, lexical config hygiene, `BlobStore`, `UpstreamMaterializer`)
        │
        ▼
custodian.py                              (`WorkspaceCustodian`, `_BuildScheduler`, `_LspPool`, pure workspace helpers)
        │
        ▼
server.py, client.py, slurm.py            (core `CompileServerEngine` state machine, thin delta/chunked client, Slurm templates & capacity advisor)
        │
        ▼
http_api.py                               (HTTP/1.1 Unix-socket wire transport, `_CompileRequestHandler`, `CompileHttpServer`, `.ready.json`)
        │
        ▼
cli.py                                    (unified `lean-klone work` / `server` / `job` / `pack` / `layer` CLI)
```

### Forbidden Dependencies (Non-Negotiable)
- **`src/lean_klone/` MUST NOT** import any third-party package (`AGENTS.md` #1) or embed benchmark, grading, `sorry`/axiom-policy, or agent-orchestration code (`AGENTS.md` #9).
- **`lsp.py` MUST NOT** know about HTTP, Slurm, or multi-workspace scheduling; it manages exactly one workspace's `LeanLspSession`.
- **`store.py` MUST NOT** import `custodian.py`, `server.py`, `http_api.py`, or `lsp.py` (keeps immutable storage & typed trust layers decoupled from live sessions and HTTP).
- **`server.py` MUST NOT** import `http.server`, `socketserver`, or `slurm.py` (keeps the core state machine decoupled from HTTP wire transport and Slurm queue inspection).
- **`client.py` MUST NOT** import `server.py` or `http_api.py` (clients remain thin and decoupled from server internals).
- **`UpstreamMaterializer` MUST NOT** accept `UntrustedDerivedLayer` or ever read agent `.lean` files or untrusted `lakefile.lean` code (`Note [Typed Trust Boundary]`).

---

## 5. Boundary Contracts & Blame Model (Racket / Liquid Haskell Lens)

Every HTTP/CLI boundary classifies outcomes into four disjoint blame domains so thin clients and LLM agents never guess whether to retry or fix their input:

| Outcome Class | HTTP / Exit | `retryable` | Blame & Expected Caller Action |
| --- | --- | --- | --- |
| **Lean Semantic Result** | `200 OK` (`ok: true/false`, `diagnostics: [...]`) | `false` | Normal Lean compiler feedback — agent edits code |
| **Client Contract Violation** | `400` / `403` / `409` (`invalid_path`, `metadata_change_requires_layer_rebuild`, `untrusted_upstream_url`) | `false` | Caller violated workspace/manifest/URL contract — fix input or rebuild layer |
| **Capacity Advisory** | `409 capacity_advisory` | `false` | Node RAM or `/scr` headroom tight — run `lean-klone server advise`, clean idle workspaces, or pass `force=true` |
| **Transient Host / Worker Fault** | `404 workspace_not_found`, `502`/`503`/`504`/`507` (`worker_crashed`, `worker_oom_killed`, `vma_or_memory_exhausted`, `scratch_full`, `backend_draining`) | `true` | Infrastructure/resource fault — `WorkClient` auto-resyncs or retries with backoff |

---

## 6. Named Invariants (`Note [...]` Catalog)

Every non-obvious system invariant has a canonical name cited in code and pinned by automated negative tests:

### `Note [Typed Trust Boundary]`
- **Invariant:** Trusted `inbox` (`isolated=False`, rw `/gscratch`, network access) executes **only** `TrustedBaseLayer` instances carrying server-generated or pre-verified cluster metadata (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, and pre-registered non-overlay cluster layers). Agent `.lean` files and untrusted workspace `lakefile.lean` **never** enter `UpstreamMaterializer` or `ensure_environment`. Promoted layers are unconditionally constructed as `UntrustedDerivedLayer` (statically ineligible for `_get_lock_and_stage`) and delegate materialization exclusively to their `TrustedBaseLayer` ancestor (`parent_layer`) or fail closed (`403 untrusted_layer_for_materialize`, `blame: "layer_contract"`).
- **Enforced by:** `TrustedBaseLayer`, `UntrustedDerivedLayer`, `UpstreamMaterializer.resolve_trusted_layer`, `promote_workspace_layer`.
- **Verified by:** `tests/test_cold_onboarding.py::test_metadata_overlay_and_promoted_layer_trust_boundary`, `tests/test_architecture_refactor.py::TestTypedLayersAndLexicalHygiene`.

### `Note [Lexical Layer Hygiene]`
- **Invariant:** Per-layer environment settings (`TrustedBaseLayer.lake_config_file`, `LAKE_ARTIFACT_CACHE`, package pins, CPU thread limits) are **lexically scoped** to the specific layer/derivation, never leaked dynamically across unrelated repos or inherited from ambient host `nproc` (e.g., 192 host cores leaking into a 16-CPU Slurm cgroup). Both `inbox` and `inbox --isolated` default `LEAN_NUM_THREADS` to `${SLURM_CPUS_PER_TASK:-}` when unset.
- **Enforced by:** `TrustedBaseLayer.lake_config_file`, `UpstreamMaterializer.ensure_modules`, `_default_build_synthetic_env`, `shell/env.sh::inbox`.
- **Verified by:** `tests/test_architecture_refactor.py::TestTypedLayersAndLexicalHygiene::test_lexical_lake_config_does_not_leak_between_layers`, `tests/test_architecture_refactor.py::TestBlameCustodianAndInboxThreads::test_inbox_isolated_defaults_lean_num_threads_from_slurm_cpus_per_task`.

### `Note [Hermetic Closure & Metadata Overlay]`
- **Invariant:** Strict project layers (`allow_metadata_overlay=False`) reject all live mutations to `{lean-toolchain, lakefile.toml, lakefile.lean, lake-manifest.json}` (`409`). Overlay-capable layers (`ensure` synthetic envs, promoted layers) keep `lean-toolchain` strictly immutable, allow `lakefile.{toml,lean}` replacement (unlinking the opposite format and evicting warm LSP), validate that `lake-manifest.json` `{pkg: rev}` pins are an exact subset of the layer's pinned packages, and reject parent-escaping relative path dependencies (`../...`) with `400 non_hermetic_path_dependency` (`blame: "layer_contract"`) *before* any disk write.
- **Enforced by:** `CompileServerEngine.sync_workspace`, `manifest_pins_are_subset`, `validate_hermetic_project_closure`.
- **Verified by:** `tests/test_server.py`, `tests/test_cold_onboarding.py`, `tests/test_architecture_refactor.py::TestHermeticClosureAndInterfaceWarnings`.

### `Note [Write-Before-LSP & Ghost-.olean Soundness]`
- **Invariant:** All workspace file writes and deletions complete atomically via `replace_file` *before* notifying `LeanLspSession`. Removing a tracked `.lean` file purges every corresponding Lean 4 `module`-system artifact (`.olean`, `.olean.server`, `.olean.private`, `.ilean`, `.trace`, `.ir/*`), resolving `srcDir` authoritatively from both `lakefile.toml` and `lakefile.lean`.
- **Enforced by:** `purge_module_artifacts`, `project_source_roots`, `CompileServerEngine.sync_workspace`.
- **Verified by:** `tests/test_server.py`, `tests/test_cold_onboarding.py`.

### `Note [Process-Group & Memory Blast-Radius Containment]`
- **Invariant:** Every subprocess capable of spawning `lake`/`lean`/`apptainer` runs in its own session (`start_new_session=True`) and terminates via `os.killpg(..., SIGKILL)` on cancel, timeout, or eviction. Memory accounting uses `/proc/<pid>/smaps_rollup` `Pss` (avoiding double-counting shared mmapped `.olean`s) and cgroup v2 `memory.current - inactive_file` working set. The watchdog recycles bloated LSP sessions per-tenant (`--max-lsp-session-mem-pct`) and aborts runaway builds (`memory_limit_exceeded`) before Slurm's step-wide `OOMKillStep` can fire (`cgroup_oom_kills == 0`).
- **Enforced by:** `Runner.popen`, `read_process_tree_pss_bytes`, `read_cgroup_memory_bytes`, `CompileServerEngine.run_watchdog_tick`.
- **Verified by:** `tests/test_server.py`, `tests/test_server_stress.py`, live Klone chaos testing.

### `Note [Bounded Streaming Sync & Compact Traces]`
- **Invariant:** Large repos (e.g., 64k-file `Stacks`) never load all blobs into one JSON payload or scan all files synchronously during `sync`. Clients stream bounded chunks (`<=256` files / `<=12 MiB` raw) to `POST /v1/blobs`, server applies one file at a time from `blob_store_dir`, `auto_materialize_imports` skips bulk initial scans (`>256` `.lean` files) in favor of targeted `check`/`goal` materialization, and `trace.jsonl` stores large manifests (`>500` entries) out-of-band by `manifest_blob_sha256`.
- **Enforced by:** `CompileServerEngine.store_blobs`, `CompileServerClient.sync_manifest`, `MAX_SYNC_AUTO_MATERIALIZE_FILES`, `TRACE_INLINE_MANIFEST_MAX_FILES`.
- **Verified by:** `tests/test_cold_onboarding.py::test_chunked_blob_upload_compact_trace_and_stat_cache`.

### `Note [Analysis Phase Before Execution]`
- **Invariant:** `POST /v1/workspaces/{id}/analyze` performs a pure, cycle-guarded transitive import walk (respecting `lakefile.toml` and `lakefile.lean` `srcDir`) to separate `ready_count`, `missing_local`, `missing_upstream`, and `unknown_imports` in milliseconds before committing build slots, and emits static `interface_warnings` when a non-`module` file imports upstream modules on a `public_only` layer (lacking `.olean.private`).
- **Enforced by:** `CompileServerEngine.analyze_workspace`, `module_to_local_lean_path`, `detect_layer_artifact_mode`, `file_uses_module_system`.
- **Verified by:** `tests/test_cold_onboarding.py::test_analyze_transitive_local_dag_with_cycle_and_srcdir`, `tests/test_architecture_refactor.py::TestHermeticClosureAndInterfaceWarnings`.

---

## 7. Known Architectural Debt & Elegance Roadmap

This section tracks where the current implementation does not yet fully live up to the principles above (kept short and concrete so each item can be retired cleanly):

### Retired
- ~~**Split `LayerSpec` boolean flags into distinct trust/interface types:**~~ Implemented `TrustedBaseLayer`, `UntrustedDerivedLayer`, `ArtifactMode` (`"full" | "public_only"`), explicit `ApiError.blame`, and `analyze_workspace` `interface_warnings` in `store.py` / `custodian.py` / `server.py`.
- ~~**Lexical per-layer `lake_config` & uniform `inbox` CPU cap:**~~ Scoped `lake_config_file` lexically onto `TrustedBaseLayer` (never leaking global config into overlay/synthetic envs) and defaulted `LEAN_NUM_THREADS=${SLURM_CPUS_PER_TASK:-}` uniformly in both `inbox` and `inbox --isolated`.
- ~~**Static closure pre-flight for escaping relative path deps:**~~ Added `validate_hermetic_project_closure` in `store.py`, enforced pre-write during overlay sync (`400 non_hermetic_path_dependency`, `blame: "layer_contract"`).
- ~~**Introduce `WorkspaceCustodian` & decompose `server.py`:**~~ Extracted `store.py` (immutable layers, `BlobStore`, `UpstreamMaterializer`) and `custodian.py` (kill-safe, idempotent `WorkspaceCustodian.reclaim()`, `_BuildScheduler`, `_LspPool`, pure workspace helpers) out of `server.py`, keeping zero third-party deps and crisp module boundaries.
- ~~**HTTP transport split (`http_api.py`) & Slurm advisor boundary (`slurm.py`):**~~ Extracted `_ThreadingUnixHTTPServer`, `_CompileRequestHandler`, `write_ready_metadata`, and `CompileHttpServer` into `http_api.py`, and moved `CapacityAdvice`, `_parse_sinfo_partitions`, `_parse_squeue_account`, and `advise_cluster_capacity` into `slurm.py` so `server.py` has zero HTTP/Slurm imports and zero compatibility shims.
- ~~**Manifest delta / digest fast-path for 64k-file warm syncs:**~~ Added `(base_manifest_sha256, delta_manifest, deleted_files)` delta sync in `CompileServerEngine.sync_workspace` / `POST /v1/workspaces/{id}/sync` (`SyncResult.delta_applied`, `409 manifest_base_mismatch` on stale base) with automatic client-side delta tracking and seamless full-manifest fallback in `CompileServerClient`.
- ~~**Portable `.tar.zst` archive extraction (`extract_archive_portable`):**~~ Added a single fail-closed streaming `tarfile` validator in `packs.py` (streaming `zstd -dc` straight into `tarfile.open(..., mode="r|")` for GNU tar 1.30 compatibility) and routed dynamic toolchain unpacking through it.

- ~~**Codebase slimming pass (Gen-1 vs. Gen-2 consolidation):**~~ Retired dead/Gen-1 modules (`locks.py`, `archive.py`, `cache.py`, standalone `lsp serve` daemon, Gen-1 batch Slurm templates, and duplicate `client` CLI surface in favor of unified `lean-klone work`), trimmed `shell/env.sh`, simplified `config.py` and `packs.py`, and decomposed `CompileServerEngine.sync_workspace` into explicit preflight/validation/apply helpers.

### Remaining
1. **Resumable stage-receipt derivations for large cold layers:** Add `.ok`-receipted derivation stages once a cold-layer bootstrap CLI command exists to use them (avoiding speculative abstractions without callers).
