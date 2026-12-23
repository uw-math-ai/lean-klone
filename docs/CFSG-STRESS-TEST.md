# Multi-Corpus Guiding Stress Test Report (`CFSG` + Cold `Stacks` + `uw-commons` + `Carleson`)

> **Date:** 2026-12-22 · **Cluster:** UW Hyak **Klone** (`ckpt-all`, `--constraint=gen2`, `16 CPUs / 128 GiB RAM`, `AMD EPYC 9654` Genoa, `1.19 TiB` NVMe XFS `/scr`, `SCR_REFLINK_ALWAYS=true`, `vm.max_map_count = 65530`, **0 bytes written to `/gscratch`**, **0 impact on labmates' `amath` `cpu-g2` queue**).
> **Primary Gen-2 Validation Run:** Slurm job **`44564833`** on `n3450` (commit `172ca78`, post-PR#9/PR#10 decomposed Gen-2 core, **36.0 minutes** continuous oversubscribed load across **13–14 concurrent tenants vs. 6 LSP slots**), alongside the uncontended steady-state reference run **`44552431`** on `n3469` (**24.5 minutes**, 5–6 tenants vs. 6 LSP slots).

---

## 1. Executive Summary & Acceptance Scorecard

We stress-tested a single `16c / 128 GiB` `lean-klone` shared compute-node compile & incremental LSP server across **four distinct Lean 4 corpora** and **three Lean toolchains** simultaneously:

1. **`AxiomMath/CFSG` (`v4.36.0`)** — 241,607 restored Lake artifacts (~150+ GiB unpacked on `/scr`), tested with both `module`-enabled consumers (`StressModule.lean`, `StressModuleB.lean`, cross-module `StressHelper → StressModule`) and a non-`module` `import Mathlib` consumer (`HerzogK3Groups.lean`).
2. **`uw-commons` (`v4.36.0`)** — UW Math AI Lab shared library (`Mathlib` + `TauCeti` + `LeanPool` + `FormalPapers`, with lexical `--lake-config-file` active), including a live agent adding an uncached upstream import (`Mathlib.Combinatorics.SimpleGraph.Matching`) to exercise trusted `auto_materialize_imports`.
3. **`Carleson` (`v4.36.0-rc1`)** — 50.2k LoC Mathlib downstream library on a distinct toolchain, cycling across 5 files inside one session (`MAX_OPEN_FILES=4`) to force per-session open-file eviction.
4. **`AxiomMath/Stacks` (`v4.37.0`, 64,216 `.lean` files)** — **zero server familiarity at boot** (neither `v4.37.0` nor `Stacks`'s Mathlib pin loaded at startup), onboarded cold mid-run via `server advise` → `environments/ensure` (streaming `.tar.zst` unpack via `extract_archive_portable()` on GNU tar 1.30) → chunked `POST /v1/blobs` sync → transitive `analyze` → `promote-layer` → 2 concurrent delta-sync tenants + a remote Hydrogen LLM agent proving new theorems over `ssh -L`.

### Pass / Fail Acceptance Table (`44564833`, Oversubscribed `13–14` Tenants / `6` LSP Slots)

| Criterion | Target | Measured Result (`44564833`, 36.0 min) | Verdict |
| --- | --- | --- | --- |
| **Slurm cgroup OOM kills (`cgroup_oom_kills`)** | `0` (even under 26 GiB memory bomb) | **`0`** (`worker_oom_kills = 0`, peak cgroup working set **`44.06 GiB / 128 GiB`**, `11` PSS recycles, **`1,098` LRU LSP evictions**) | **PASS** |
| **Unhandled 5xx / server crashes** | `0` across all tenants | **`0`** (**`2,962 / 2,963`** driver RPCs OK — the sole non-200 was an expected retryable `409 workspace_busy` during `load-cfsg-mod-1`'s own 8-build fairness burst — plus **`3 / 3` live Hydrogen agents**, **14/14 theorems proved**, `0` server errors) | **PASS** |
| **Warm latency envelope (uncontended vs. 2× oversubscribed)** | Uncontended `check` p50 `≤ 1.5 s`; graceful degradation under 2× LSP oversubscription | Uncontended (`44552431` / live `replay_trace`): `check` p50 **`245.5 ms`** (`p95 231.6 ms` on `uwc`), `goal` p50 **`7.1 ms`** (`p95 14.1 ms`). Under 2.2× oversubscription (`13` tenants / `6` slots, `1,098` evictions): **`0` errors**, `check` p50 **`6.8–11.1 s`** (re-warming evicted LSPs) | **PASS** |
| **Manifest-delta sync (persistent clients)** | `> 95%` hit rate; `< 500 ms` server-side on 64k files | **`982 / 982` (`100.0%`)** hit rate; warm sync p50 **`13.2 ms`** (`uw-commons`), **`20.8 ms`** (`Carleson`), **`83.6 ms`** (`CFSG`); 64,227-file `Stacks` server-side delta p50 **`138.0 ms`** (`n=111`, client wall `2.87 s`) | **PASS** |
| **64k-file `Stacks` cold onboarding & Python RSS** | `< 512 MiB` server Python RSS; `analyze < 5 s` | `ensure` **`418.9 s`**; cold 64k sync **`82.9 s`**; peak Python RSS **`264.7 MiB`** (with 3 simultaneous 64k `Stacks` workspaces); `analyze` **`7 ms`**; `promote-layer` **`5.33 s`** (`untrusted_derived`, `trusted_for_materialize=false`) | **PASS** |
| **Peak per-worker VMAs (`/proc/<pid>/maps`)** | `< 60,000` (`< 92%` of Klone `65530`) | Peak **`22,603`** (`p50 = 19,679`, `p95 = 22,570` — **34.5%** of kernel cliff, 42.9k margin) | **PASS** |
| **Concurrency, chaos & soundness probes** | Zero deadlocks, zero orphan PIDs, ghost-`.olean` blocked | 8-build fairness burst (`8/8` OK, rival `5.14 s`), cancel + 5× concurrent `cancel_build` race (`deadlock_free: true`, `0` orphans), delete-while-busy + recreate (`passed: true`), 26 GiB bomb (`11` recycles, `0` OOM), ghost-`.olean` (`7` purged, `soundness_passed: true`), `11 / 11` cross-module rebuild checks OK | **PASS** |
| **Live security, isolation & contract probes** | All negative probes blocked; Slurm template valid | `../` (`400`), `lean-toolchain` (`409`), strict `lakefile.toml` (`409`), `bash` (`400`), overlay `lake-manifest.json` delete (`409`), non-hermetic `../` dep (`400`), live isolation (`GSCRATCH_HIDDEN=true`, `NET_EXIT=5`), `409` mismatch fallback (`applied: true`), `job render compile-server` passes `bash -n` | **PASS** |
| **Live lossless trace replay (`scripts/replay_trace.py`)** | Lossless replay of real Klone delta trace | **`60 / 60` ops OK** (`1` full + `21` delta syncs + `22` checks + `16` goals, `0` retries, `sync p95 = 8.6 ms`, `check p95 = 231.6 ms`, `goal p95 = 14.1 ms`) | **PASS** |
| **`/scr` storage efficiency** | Peak `< 75%` bytes & inodes | Peak **`24.12%` bytes** (`308.6 GiB / 1.19 TiB`, `+21.2 GiB` above boot), **`3.06%` inodes** (`3.82M / 125M`), cleanly reclaimed to `23.75%` on workspace delete | **PASS** |

---

## 2. Workload Design (`9` Multi-File Bursty Workers + `3` Live Remote Hydrogen Agents)

To test both realistic agent workflows and genuine resource oversubscription (the target of ~10 researchers + AI agents sharing one node):

- **Server configuration (`n3450`, `44564833`, `rev=172ca78`):**
  - Disjoint CPU slices: **`8` LSP CPUs** + **`2` build slots × `4` CPUs**.
  - Limits: `MAX_LSP_SESSIONS=6`, `MAX_OPEN_FILES=4`, `MAX_LSP_SESSION_MEM_PCT=18` (`23.04 GiB`), `MEMORY_SOFT_LIMIT_PCT=80` (`102.4 GiB`), `MIN_SCRATCH_FREE_GB=50`, `AUTO_MATERIALIZE_IMPORTS=1`, lexical `--lake-config-file` active for `uw-commons`.
  - Preloaded layers at boot: `cfsg:v4.36.0`, `uw-commons-v4360:v4.36.0`, `carleson:v4.36.0-rc1`. **Zero `v4.37.0` / `Stacks` familiarity at boot.**
  - 10-second unbuffered telemetry sidecar sampling `/v1/health`, `/v1/workspaces`, per-`lean` PID `/proc/<pid>/maps` VMAs, cgroup v2 `memory.current`/`inactive_file`/`pids.current`/`memory.events`, server Python RSS, and `statvfs(/scr)`.
- **9 Deterministic Multi-File / Bursty Workers (on-node `AF_UNIX`, 3 rapid edits followed by 5–8 s thinking pauses, deliberate type errors every 5th step, `goal`, and `build`):**
  - `load-cfsg-mod-1` (cross-module `StressHelper.lean` edit → `build` → downstream `StressModule.lean` `check`, `11/11` cycles OK), `load-cfsg-mod-2` (`StressModuleB.lean`), `load-cfsg-nomod` (`HerzogK3Groups.lean`, non-`module` comparison).
  - `load-uwc-1` (2 files), `load-uwc-2`.
  - `load-carl-1` (**5 distinct `Carleson` files** forcing continuous `MAX_OPEN_FILES=4` eviction), `load-carl-2` (2 files).
  - *(Phase B onward)* `load-stacks-1` and `load-stacks-2` attached to promoted `stacks-v4370-warm` (`v4.37.0`, 64,227 files).
- **3 Real Remote Hydrogen LLM Agents (workstation → chained `ssh -L` → `/tmp/lk-stress-v2.sock` driving the unified `lean-klone work` CLI):**
  - `llm-cfsg` (`ws-llm-cfsg`): Proved **6 `public theorem`s (`0 sorry`)** in `CFSGOutsideClean/StressModule.lean` (`5` `work check`, `3` `work goal`, final `work build` `exit 0` in **`3.72 s`**).
  - `llm-uwc` (`ws-llm-uwc`): Created `UWCommons/StressGraphV2.lean` importing uncached `Mathlib.Combinatorics.SimpleGraph.Matching` (triggering live trusted `auto_materialize_imports`), proved **4 theorems (`0 sorry`)** (`4` `work check`, `3` `work goal`, final `work build` `exit 0` in **`2.77 s`** / `3.05 s` remote wall).
  - `llm-stacks` (`ws-llm-stacks`): After Phase B onboarded and promoted cold 64,227-file `Stacks` (`v4.37.0`), created `StacksCore/StressAgentTheorem.lean` importing `StacksCore.Tactic.StacksAttribute` and `Mathlib.Algebra.Ring.Basic`, proved **4 theorems (`0 sorry`)** (`3` `work check`, `2` `work goal`, cold 64k sync + check `63.8 s` over SSH tunnel, warm check `12.1 s` wall / `2.87 s` Lean elapsed under 13-tenant oversubscription).

---

## 3. Uncontended vs. 2× Oversubscribed Latency Envelope

Comparing the same Gen-2 server under **uncontended capacity** (`44552431`, 5–6 workspaces vs. 6 LSP slots, plus `44564833`'s live `replay_trace` soak) against **2.2× oversubscription** (`44564833`, 13–14 active workspaces vs. 6 LSP slots, `1,098` evictions):

| Regime | Active Workspaces / LSP Slots | LSP Evictions | `sync_warm` p50 | `check` p50 | `goal` p50 | `build_wait` p50 | Unhandled Errors |
| --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Uncontended (`44552431`, 24.5 min)** | `5–6 / 6` | `11` | **`21.2 ms`** | **`245.5 ms`** | **`7.1 ms`** | `4.02 s` | **`0 / 2,927`** |
| **Live `replay_trace` (`44564833`, `uw-commons`)** | `1 / 6` | `0` | **`8.6 ms`** *(p95)* | **`231.6 ms`** *(p95)* | **`14.1 ms`** *(p95)* | — | **`0 / 60`** |
| **2.2× Oversubscribed (`44564833`, 36.0 min)** | **`13–14 / 6`** | **`1,098`** | **`64.0 ms`** (`13.2 ms` `uwc`) | `8.67 s` (`6.8–11.1 s`) | `4.32 s` | **`3.22 s`** | **`0` 5xx** (`1` `409 busy` / `2,963`) |

**Key operational takeaway:** When active tenants stay within `max_lsp_sessions`, interactive checks run at **~210–250 ms** and tactic goals at **~7–14 ms** (`10–37×` faster than cold `lake env lean`, and avoiding the `24–146 s` private `.lake/packages` copy cost measured in `44564833`'s `inbox --isolated` cold baselines). When active tenants exceed `max_lsp_sessions` by 2×+, the server degrades gracefully with **zero crashes, zero OOMs, and 100% soundness**, while interactive latency shifts to LSP re-warm time (`~7–11 s`) — establishing the exact operating point where `lean-klone server advise` should recommend spawning an overflow node on `ckpt-all`.

### Per-Worker Warm Metrics (`44564833`, 36.0 Min Oversubscribed)

| Worker | Corpus & Pattern | `sync_warm` p50 (ms) | `check` p50 (ms) | Notes |
| --- | --- | ---: | ---: | --- |
| `load-uwc-1` / `load-uwc-2` | `uw-commons` (`v4.36.0`), 2-file / 1-file | **13.95 / 13.20** | 6,813 / 7,374 | 100% delta syncs |
| `load-carl-1` / `load-carl-2` | `Carleson` (`v4.36.0-rc1`), **5-file** / 2-file | **22.73 / 20.77** | 10,184 / 11,127 | Continuous `MAX_OPEN_FILES=4` eviction |
| `load-cfsg-mod-1` / `mod-2` | `CFSG` (`v4.36.0`, `module`), cross-module | **83.58 / 85.08** | 8,148 / 9,354 | `11 / 11` `StressHelper → StressModule` rebuild checks OK |
| `load-cfsg-nomod` | `CFSG` (`v4.36.0`, non-`module` `import Mathlib`) | **91.73** | 13,287 | Non-`module` penalty persists under churn |
| `load-stacks-1` / `stacks-2` | `Stacks` (`v4.37.0`, **64,227 files**), promoted | 2,871 / 2,880 *(client)* | 6,923 / 7,220 | **`138.0 ms` server-side delta p50** (`n=111`, p95 `164.3 ms`) |

---

## 4. Cold 64k-File `Stacks` Onboarding, Capacity Advisor & Chaos Verification

### Phase B: Cold `AxiomMath/Stacks` (`v4.37.0`) & Capacity Advisor
- **`server advise` live branches verified against Klone Slurm (`sinfo` + `squeue`):**
  - Existing layer (`v4.36.0` + `cfsg`) → **`reuse_current_node`**.
  - Unfamiliar corpus with headroom (`12.6 GiB` RAM, `654` idle `cpu-g2` / `2,765` idle `ckpt-all` CPUs, `205` labmate CPUs + `12` pending labmate jobs) → **`ensure_on_current_node`**.
  - Saturated threshold (`--max-mem-pct 10` at `12.9 GiB` working set, `2,773` idle `ckpt-all` CPUs, `amath` labmate contention) → **`launch_overflow_node_on_ckpt_all`** with exact `lean-klone job render compile-server --ckpt --profile medium` + `sbatch` next-step commands.
- **Dynamic `POST /v1/environments/ensure` (`v4.37.0` + `mathlib@b19a33db`):** Unpacked `toolchain-v4.37.0.tar` (built from `.tar.zst` via fail-closed streaming `extract_archive_portable()` on Klone's GNU tar 1.30) and fetched Mathlib cache in **`418.9 s`** with `uw-commons`'s `--lake-config-file` active (proving lexical layer hygiene).
- **64,226-file sync, `analyze`, & `promote-layer`:** Cold sync **`82.9 s`** (Python RSS `71.5 → 169.8 MiB`, peak **`264.7 MiB`** across 3 live 64k `Stacks` workspaces); transitive `analyze` **`7 ms`**; `promote-layer` (`stacks-v4370-warm`, `untrusted_derived`, `trusted_for_materialize=false`) **`5.33 s`**; non-hermetic `../` path dependency rejected with `400`.

### Phase C & D: Chaos, Concurrency Races, Trace Replay & Resource Ledger
- **C1 (8-Build Fairness Burst):** `8 / 8` CFSG builds succeeded (`27.18 s` total); rival `Carleson` build jumped ahead via round-robin in **`5.14 s`**.
- **C3 (Cancel + 5× Concurrent `cancel_build` Race):** Cancelled running `60 s` `#eval` build (`state: "cancelled"`, **`0` orphan `lean` PIDs**), followed by 5 quick builds raced against concurrent `cancel_build` threads (`cancel_race_deadlock_free: true`, verifying the PR #9 `job.lock` fix).
- **C4 (Delete-While-Busy + Immediate Recreate Race):** Fired in-flight `check`, immediately deleted and re-synced the same `workspace_id` (`recreate_attempts: 1`, `recreated_check_ok: true`, **`passed: true`**, `0` 500s).
- **C5 (26 GiB Memory-Spike Bomb):** Sacrificial `ws-chaos-oom` allocated ~26 GiB in touched 64 MiB `ByteArray` chunks. The 18% PSS watchdog recycled bloated workers **`11` times**, holding peak cgroup working-set RAM to **`44.06 GiB / 128 GiB`** with **`cgroup_oom_kills = 0`** and **`worker_oom_kills = 0`**.
- **C6 (Ghost-`.olean` Delta-Delete Soundness):** Deleting `Carleson/GhostHelper.lean` via delta sync (`delta_applied: true`) purged all `7` `.olean*` artifacts and closed open `FileWorker`s so `Carleson/GhostUser.lean` immediately failed (`soundness_passed: true`).
- **Phase D Live Lossless Trace Replay:** `scripts/replay_trace.py --speedup 0 --cleanup` replayed `60` live Klone events (`1` full sync + `21` delta syncs + `22` checks + `16` goals) directly against `n3450` with **`ok: true`**, `0` retries, and `0` unexpected errors.
- **Cost & Storage Ledger:** `16 CPUs × 1.24 h` (`01:14:24` walltime) ≈ **`19.8` opportunistic `ckpt-all` CPU-hours (`$0` marginal cost)**, **0 bytes written to `/gscratch`**, peak `/scr` **`24.12%` bytes / `3.06%` inodes** (`22,603 / 65,530` peak VMAs).

---

## 5. Production Bugs Discovered Live & Immediately Fixed

Running the oversubscribed v2 workload with real one-shot `lean-klone work` Hydrogen agents uncovered **3 genuine production bugs** that offline unit tests and the earlier uncontended run missed — all 3 fixed with regression tests immediately afterward:

1. **Lake package-target syntax typo in `ensure_environment` (`server.py`):**
   - *Observed:* Pre-closing ProofWidgets during synthetic environment creation ran `lake --old build proofwidgets:widgetPackageLock` (facet syntax `:`) instead of `proofwidgets/widgetPackageLock` (package-target syntax `/`) and suppressed the exit code, causing isolated `lake --old build` on cold-onboarded `Stacks` to fail on `proofwidgets/widgetPackageLock` against `:ro` `.lake/packages`.
   - *Fix:* Changed target to `proofwidgets/widgetPackageLock`, logged non-zero exit warnings to the ensure log, and added a unit regression test (`test_synthetic_env_precloses_proofwidgets_with_slash_target`).
2. **Capacity advisor blind to LSP-pool churn saturation (`slurm.py`):**
   - *Observed:* Under 13–14 active workspaces (`1,098` LRU evictions, `busy_lsp_sessions = 6/6`), `warm_lsp_sessions` transiently dipped to `3–5` during eviction/spawn churn. Because `advise_cluster_capacity()` checked `warm_lsp >= max_lsp and active_builds > 0`, it reported headroom even while every LSP slot was saturated and check latency had climbed from `~220 ms` to `~8.7 s`.
   - *Fix:* `advise_cluster_capacity()` now flags saturation whenever `busy_lsp_sessions >= max_lsp_sessions` (even if `warm_lsp_sessions` dips mid-churn or `active_builds == 0`), while preserving `ensure_on_current_node` when sessions are merely cached idle (`warm == max`, `busy == 0`, `active_builds == 0`).
3. **One-shot CLI invocations did not persist manifest-delta base across processes (`client.py`):**
   - *Observed:* Persistent Python workers achieved **`982 / 982` (`100.0%`)** manifest-delta syncs (`138 ms` server-side on 64k-file `Stacks`), whereas the 3 Hydrogen agents driving short-lived `lean-klone work check/goal` commands got `0` delta syncs because `CompileServerClient._last_synced` lived only in process RAM.
   - *Fix:* `CompileServerClient.sync()` now atomically persists `(manifest_sha256, manifest)` keyed by `(endpoint, workspace_id, toolchain, base_layer)` alongside the on-disk stat cache (`0o600`), automatically clearing and falling back on `409 manifest_base_mismatch` when a workspace is deleted or the server restarts — covered by cross-process regression tests in `tests/test_trust_layers.py`.
