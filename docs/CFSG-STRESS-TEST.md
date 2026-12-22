# Multi-Corpus Guiding Stress Test Report (`CFSG` + Cold `Stacks` + `uw-commons` + `Carleson`)

> **Date:** 2026-12-22 · **Cluster:** UW Hyak **Klone** (`ckpt-all`, `--constraint=gen2`, node `n3457`, Slurm job `44545602`)
> **Allocation:** `16 CPUs / 128 GiB RAM` (`AMD EPYC 9654` Genoa, `1.19 TiB` NVMe XFS `/scr`, `SCR_REFLINK_ALWAYS=true`, `vm.max_map_count = 65530`, **0 bytes written to `/gscratch`**, **0 impact on labmates' `amath` `cpu-g2` queue**).
> **Commit under test:** `9197707` (with 4 live-discovered bugs patched immediately afterward in the follow-up commit).

---

## 1. Executive Summary & Acceptance Scorecard

We stress-tested a single `16c / 128 GiB` `lean-klone` shared compute-node compile & incremental LSP server for **35.2 minutes continuous load** across **four distinct Lean 4 corpora** and **three Lean toolchains** simultaneously:

1. **`AxiomMath/CFSG` (`v4.36.0`)** — 241,607 restored Lake artifacts (~477,843 Lake jobs, ~150+ GiB unpacked on `/scr`), tested with both a `module`-enabled consumer (`StressModule.lean`) and a non-`module` `import Mathlib` consumer (`HerzogK3Groups.lean`).
2. **`uw-commons` (`v4.36.0`)** — UW Math AI Lab shared library (`Mathlib` + `TauCeti` + `LeanPool` + `FormalPapers`), with an agent intentionally adding a brand-new upstream import missing from the base layer.
3. **`Carleson` (`v4.36.0-rc1`)** — 50.2k LoC Mathlib downstream library on a distinct toolchain.
4. **`AxiomMath/Stacks` (`v4.37.0`, 64,216 `.lean` files)** — **zero server familiarity at boot** (neither `v4.37.0` nor `Stacks`'s Mathlib pin loaded at startup), onboarded cold mid-run via `server advise` → `environments/ensure` → chunked `POST /v1/blobs` sync → transitive `analyze` → `promote-layer`.

### Pass / Fail Acceptance Table

| Criterion | Target | Measured Result | Verdict |
| --- | --- | --- | --- |
| **Slurm cgroup OOM kills (`cgroup_oom_kills`)** | `0` (even under 26 GiB memory bomb) | **`0`** (`worker_oom_kills = 0`, peak working-set `103.78 GiB / 128 GiB`, 10 PSS recycles, 15 evictions) | **PASS** |
| **Collateral failure rate on healthy tenants** | `0.0%` unhandled 5xx / lost edits | **`0.00%`** (**3,140 / 3,140** driver RPCs + **26 / 26** live Hydrogen LLM RPCs = **3,166 / 3,166 OK**) | **PASS** |
| **Warm `check` / `goal` latency (`module` & targeted imports)** | Warm `check` p50 `≤ 1.5 s`, `≥ 10×` vs cold baseline | **`207.3 ms`** (`CFSG` `module`), **`246.5 ms`** (`Carleson`, **37.4×** vs `9.22 s` cold), **`204–210 ms`** (`uw-commons`, **14.3×** vs `2.94 s` cold); `goal` p50 **`4.6–9.8 ms`** | **PASS** |
| **64k-file `Stacks` cold sync & server Python RSS** | `< 512 MiB` server Python RSS | **`136.74 MiB`** post-64k sync (peak **`152.57 MiB`** across entire 35-min run); `82.7 s` for 64,226 files; warm 1-file sync `4.56 s` | **PASS (RSS) / Note (warm 64k JSON)** |
| **Cold `Stacks` `analyze` & `promote-layer`** | `analyze < 5 s`; zero duplicate `.lake/packages` | `analyze` **`0.009 s` (9 ms)**; `promote-layer` **`4.99 s`** (`trusted_for_materialize=False`, symlinked `.lake/packages`); promoted attach **`35.7 s`** (`2.3×` vs cold `82.7 s`) | **PASS** |
| **Peak per-worker VMAs (`/proc/<pid>/maps`)** | `< 60,000` (`< 92%` of Klone `65530`) | Peak **`22,479`** (`p50 = 22,468`, `p95 = 22,475` — **34.3%** of kernel cliff, 43k margin) | **PASS** |
| **Build fairness under 8-build burst** | Rival not starved behind 8 builds | 8 CFSG builds all succeeded (`21.5 s` total); rival `Carleson` jumped via round-robin in **`3.93 s`** | **PASS** |
| **Fault recovery (`SIGKILL`, cancel, memory bomb)** | Clean recovery, `0` orphan PIDs, `0` OOM kills | `SIGKILL` live LSP → auto-recovered `4.58 s`; build cancel → `cancelled`, **`0` orphan PIDs** (`cgroup_pids: 4 → 4`); 26 GiB bomb → **`lsp_memory_recycles: 1 → 8`**, `0` OOM kills | **PASS** |
| **Live sandbox & security isolation probes** | 6/6 blocked (`../`, tamper, argv, no-net, no-`/gscratch`) | **6 / 6 PASS** (`../` `400`, `lean-toolchain` `409`, strict `lakefile.toml` `409`, `bash` `400`, `GSCRATCH_EXISTS=false`, `NET_EXIT=5`) | **PASS** |
| **`/scr` storage efficiency** | Peak `< 75%` bytes & inodes | Peak **`25.01%` bytes** (`296.8 GiB / 1.19 TiB`), **`4.21%` inodes** (`5.16M / 125M`) across all 4 corpora | **PASS** |
| **Ghost-`.olean` soundness under open `FileWorker`** | Deleted module fails immediately | **CAUGHT REAL BUG** (`purged_artifacts = 7` on disk, but open LSP `FileWorker` kept stale `.olean` in RAM) → **fixed immediately** (`close_open_files=bool(materialized or purged_artifacts)`) + offline regression test added | **CAUGHT & FIXED** |

---

## 2. Test Architecture & Hybrid "3 + 4 + 1" Workload

Pure LLM-agent swarms spend 70–90% of wall-clock time waiting on model tokens (~0.2 req/s), under-loading a 16-core compile server while burning redundant API budget. We therefore ran a **Hybrid workload** combining authentic LLM proving with high-frequency deterministic load and scheduled fault injection:

- **Server configuration on `n3457` (`44545602`):**
  - Disjoint CPU slices: **`8` LSP CPUs** (`[80..87]`) + **`2` build slots × `4` CPUs** (`[72..75]`, `[76..79]`).
  - Limits: `MAX_LSP_SESSIONS=6`, `MAX_OPEN_FILES=6`, `MAX_LSP_SESSION_MEM_PCT=18` (`23.04 GiB`), `MEMORY_SOFT_LIMIT_PCT=80` (`102.4 GiB`), `MIN_SCRATCH_FREE_GB=50`, `AUTO_MATERIALIZE_IMPORTS=1`.
  - Preloaded layers at boot: `cfsg:v4.36.0`, `uw-commons-v4360:v4.36.0`, `carleson:v4.36.0-rc1`. **Zero `v4.37.0` / `Stacks` loaded at boot.**
  - 10-second on-node telemetry sidecar sampling `/v1/health`, `/v1/workspaces`, per-`lean` PID `/proc/<pid>/maps` VMAs, cgroup v2 `memory.current`/`inactive_file`/`pids.current`/`memory.events`, and `statvfs(/scr)`.
- **Real Hydrogen LLM Agents (remote workstation over chained `ssh -L` → `/tmp/lk-klone.sock`):**
  - `llm-cfsg`: Proved 5 number-theory lemmas (`0 sorry`) in `CFSGOutsideClean/StressModule.lean` (`module` importing `CFSG.LinearAlgebra.SL2MinimalFaithfulZsigmondy`).
  - `llm-uwc`: Created `UWCommons/StressGraphLemma.lean` importing `Mathlib.Combinatorics.SimpleGraph.Matching` (missing from the base layer) to exercise live trusted `auto_materialize_imports`, and proved 4 matching lemmas (`0 sorry`).
- **Deterministic Load Workers (on-node `AF_UNIX`, 3–4.5 s pacing, valid edits + deliberate type errors + `goal` + `build`):**
  - `load-cfsg-1` (`CFSGOutsideClean/StressModule.lean`, `module` file), `load-cfsg-2` (`CFSGOutsideClean/HerzogK3Groups.lean`, non-`module` `import Mathlib` file), `load-carleson` (`Carleson/Calculations.lean`, `v4.36.0-rc1`).
- **Cold 64,226-file `Stacks` (`v4.37.0`) Onboarding Runner** + **Scheduled Chaos Runner** (fairness burst, `SIGKILL`, build cancel, 26 GiB memory bomb, ghost-`.olean` soundness probe).

---

## 3. Control Baseline vs. Warm Server Speedups

Measured on the exact same Genoa node (`n3457`) before launching the server (`inbox --isolated`, `LEAN_NUM_THREADS=4`):

| Corpus / File | Cold `compose` | Cold `lake env lean` | Cold `lake build` | Warm Server `check` p50 | Warm Server `goal` p50 | Warm Check Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `uw-commons` (`DeformedCube.lean` / `StressGraphLemma.lean`) | `0.134 s` | `2.939 s` | `2.144 s` | **`0.206 s`** (`llm-uwc`) | `~10 ms` | **14.3×** |
| `Carleson` (`Calculations.lean`, `v4.36.0-rc1`) | `0.149 s` | `9.217 s` | `5.366 s` | **`0.247 s`** (`n=522`) | **`6.8 ms`** (`n=418`) | **37.4×** |
| `CFSG` (`StressModule.lean`, `module` + `CFSG.LinearAlgebra.*`) | `0.654 s` | `2.786 s`* | `4.964 s`* | **`0.207 s`** (`n=357`) | **`4.6 ms`** (`n=286`) | **13.5×** |
| `CFSG` (`HerzogK3Groups.lean`, non-`module` `import Mathlib`) | `0.654 s` | `2.786 s`* | `4.964 s`* | `4.895 s` (`n=190`) | `9.8 ms` (`n=152`) | *(23.6× slower than `module`!)* |

*\*Note: `HerzogK3Groups.lean` omits `module` and runs bare `import Mathlib`; comparing `load-cfsg-1` (`207.3 ms` p50) against `load-cfsg-2` (`4,895.0 ms` p50) on the same server provides direct empirical evidence of why Lean 4's `module` system + targeted imports yield a **23.6× interactive check speedup**.*

### Transport Overhead (`AF_UNIX` vs. Chained `ssh -L` Tunnel)
- **On-node `AF_UNIX` (`/v1/health`, 10 pings):** p50 = **`1.14 ms`** (`1.03–2.65 ms`).
- **Workstation chained `ssh -L` (`local → klone → n3457 api.sock`, 10 pings):** p50 = **`6.29 ms`** (`4.89–49.05 ms`, only **+5.15 ms** median tunnel overhead).

---

## 4. Detailed Latency, Throughput & Real-Agent Results (35.2 Minutes)

### Deterministic Load Workers (3,140 RPCs, 0 Failures)

| Operation | Count | p50 (ms) | p95 (ms) | p99 (ms) | Max (ms) | Notes |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `sync_warm` | 1,069 | **119.2** | 137.4 | 157.0 | 916.6 | `Carleson`: **22.8 ms** p50; `CFSG`: **123.8 ms** p50 |
| `check` (warm) | 1,069 | **246.6** | 5,108.3 | 5,592.4 | 6,529.9 | `Carleson`: **246.5 ms** p50 / **263.6 ms** p95; `CFSG module`: **207.3 ms** p50 |
| `goal` (`$/lean/plainGoal`) | 856 | **6.7** | 12.5 | 38.5 | 289.1 | Sub-10 ms across all 3 active repos |
| `build_submit` (`202 Accepted`) | 70 | **2.6** | 3.4 | 3.9 | 3.9 | Non-blocking enqueue |
| `build_wait` (full `lake --old build`) | 70 | **4,013.3** | 5,616.7 | 5,618.2 | 6,018.4 | `CFSG module`: **3.61 s** p50 (`n=48`) |

- **Per-phase error counts:** `phase_a_steady`: `771 ok / 0 fail` · `phase_b_cold_stacks`: `766 ok / 0 fail` · `phase_c_chaos`: `394 ok / 0 fail` · `phase_d_recovery`: `1,209 ok / 0 fail`.

### Real Hydrogen LLM Agents (Remote via `/tmp/lk-klone.sock`)

| Agent | Repo & Task | Result | Warm `check` | `goal` | Final `work build` | Server Errors |
| --- | --- | --- | --- | --- | --- | ---: |
| `llm-cfsg` | 5 number-theory lemmas in `CFSGOutsideClean/StressModule.lean` (`module` + `CFSG`) | **5/5 proved, 0 `sorry`** | `0.20–0.21 s` (`0.46–0.50 s` wall) | 4× (`0.49–0.64 s` wall) | **`3.92 s`** (7,564 Lake jobs, `1.3 s` compile) | **0** |
| `llm-uwc` | New file `UWCommons/StressGraphLemma.lean` adding uncached `Mathlib.Combinatorics.SimpleGraph.Matching` | **4/4 proved, 0 `sorry`**; `auto_materialize_imports` fired live (`66 s`) | `0.204–0.210 s` (8 calls) | 4× (`ok: true`) | **`2.22 s`** (`exit 0`) | **0** |

---

## 5. Cold 64,226-File `AxiomMath/Stacks` (`v4.37.0`) Onboarding

At T+10m, `Stacks` arrived with **zero server familiarity** (neither `v4.37.0` nor `mathlib@b19a33db` loaded at boot):

1. **`lean-klone server advise --project Stacks --json`:** Live-queried both `n3457` (`59.6 GiB / 128 GiB` working-set RAM, `976.6 GiB` free `/scr`, 5 warm workspaces) and Slurm (`cpu-g2`: 240 labmate CPUs + 14 pending labmate jobs; `ckpt-all`: 2,573 idle CPUs) → recommended **`ensure_on_current_node`** ("avoid allocating an extra Klone node").
2. **Dynamic `POST /v1/environments/ensure` (`v4.37.0` + `mathlib@b19a33db`):**
   - Unpacked `toolchain-v4.37.0.tar` dynamically from `--toolchain-packs-dir` and ran `lake update` in **`40.6 s`**.
   - Initial `mathlib/cache get` hit a live lexical-hygiene bug (see §7 #2); once run without `uw-commons`'s global `LAKE_CONFIG`, `lake exe mathlib/cache get` decompressed all **9,210 Mathlib `v4.37.0` `.olean`s in `29.6 s`** (`18.5 s` decompress).
3. **Chunked 64,226-file sync (`POST /v1/blobs` + `sync`):**
   - Cold sync of all **64,226 files:** **`82.7 s`**, server Python RSS rose from `68.1 MiB` → **`136.7 MiB`** (proving bounded chunked streaming keeps Python RAM well below the `512 MiB` ceiling, vs. ~2.5 GiB pre-chunking).
   - Warm 1-file edit sync (`use_stat_cache=True`): **`4.56 s`** (`written=1` — bounded by transmitting and stat-checking the 64k-entry JSON manifest; flagged in `ARCHITECTURE.md` §7 for a future delta-manifest fast-path).
4. **Transitive `POST /v1/workspaces/ws-llm-stacks/analyze`:** **`0.009 s` (9 ms)** — accurately identified `ready_count = 3`, `missing_local_count = 2`, `missing_upstream_count = 0`, `cold_local_closure = true`, `recommended_build_targets = ["StacksCore.Algebra.Algebra.Defs"]`.
5. **Live layer promotion & attach (`POST /v1/workspaces/ws-llm-stacks/promote-layer`):**
   - Promoted `stacks-v4370-warm` in **`4.99 s`** (`trusted_for_materialize = false`, `.lake/packages` symlinked directly to Tier 0 shared packages = **0 bytes duplicated**).
   - Second workspace `ws-stacks-promoted` attached + checked in **`35.7 s`** (`2.3×` faster than cold `82.7 s`), warm LSP check **`0.612 s`**.

---

## 6. Chaos Injection, VMA Headroom & Resource Ledger

### Phase C Chaos Timeline (`T+18m` to `T+27m`)
- **T+18m (8-Build Fairness Burst):** `load-cfsg-1` queued 8 builds (`supersede=False`); all 8 succeeded in `21.5 s`, while rival `load-carleson` jumped immediately via round-robin and completed in **`3.93 s`** with zero check stalls on sibling tenants.
- **T+19m (`SIGKILL` Live LSP Workers):** Killed both `lean` PIDs (`[2486032, 2486037]`) for `ws-load-carleson`; next `check` seamlessly respawned LSP and returned **`ok: true` in `4.58 s`**.
- **T+20m (Build Cancel + Orphan PID Audit):** Cancelled running build `b-040743bba12b` (`60 s` `#eval` sleep) → `state: "cancelled"`, **`orphan_lean_pids: []`**, `cgroup_pids`: **`4 → 4`** (0 leaked processes).
- **T+22m (26 GiB Memory-Spike Bomb):** Sacrificial `ws-chaos-oom` allocated ~26 GiB in touched 64 MiB `ByteArray` chunks inside `#eval`. Peak server working-set RAM reached **`103.78 GiB`** (cgroup working set `99.04 GiB`, cgroup current `104.74 GiB`); the per-session 18% PSS watchdog recycled bloated sessions **`7` times (`lsp_memory_recycles: 1 → 8`, `10` total over 35 min)** with **`cgroup_oom_kills = 0`** and **`0` collateral failures** across all healthy tenants!
- **T+23m (Ghost-`.olean` Soundness Probe):** Caught a real LSP invalidation bug (see §7 #1 below).

### VMA & `/scr` Telemetry (201 Samples @ 10 s Interval)
- **Peak per-worker VMAs:** **`22,479`** (`p50 = 22,468`, `p95 = 22,475`) vs. Klone's `vm.max_map_count = 65,530` (**34.3% utilized**, 43,051 VMA headroom).
- **Peak server Python RSS:** **`152.57 MiB`** (including 64k-file chunked sync).
- **Peak `/scr` usage:** **`296.83 GiB` (`24.91%` of `1.19 TiB`)**, **`5.16M` inodes (`4.13%` of `125M`)** — only **`+16.3 GiB` total delta** above the `280.55 GiB` pre-stress baseline for dynamic `v4.37.0` Mathlib + promoted `Stacks` + 7 active workspaces.
- **Cost & Efficiency Ledger:** `16 CPUs × ~1.4 h` total allocation (boot + 35-min test) ≈ **`22.4` opportunistic `ckpt-all` CPU-hours (`$0` marginal cost)**, delivering **3,166 RPCs** (~`337` RPCs / active server core-hour) with only 2 lightweight Hydrogen LLM agent runs.

---

## 7. Real Bugs Discovered Live & Immediately Fixed

Running this stress test live uncovered **4 genuine production issues** that offline unit tests missed — every one of them diagnosed to root cause and fixed right after the run:

1. **Ghost-`.olean` Open-`FileWorker` Cache Bug (`server.py`):**
   - *Observed:* Deleting `Carleson/GhostHelper.lean` purged all 7 `.olean*` artifacts on disk (`purged_artifacts_count = 7`), yet an already-open `FileWorker` for `Carleson/GhostUser.lean` kept the deleted `.olean` mapped in memory and still returned `ok: true`.
   - *Fix:* Changed `close_open_files=bool(materialized)` to `close_open_files=bool(materialized or purged_artifacts)` in `sync_workspace()`, plus added an offline regression test (`test_deleted_module_closes_open_lsp_files_preventing_ghost_olean`).
2. **Global `LAKE_CONFIG` Lexical-Hygiene Leak (`server.py`):**
   - *Observed:* `ServerConfig.lake_config_file` (configured for `uw-commons`'s `scripts/lake-cache.toml`) leaked dynamically into `Stacks`'s `v4.37.0` `ensure_environment` call and caused `lake exe mathlib/cache get` to exit `1`.
   - *Fix:* Stripped global `lake_config_file` and `LAKE_ARTIFACT_CACHE` from `_default_build_synthetic_env()` (documented in `ARCHITECTURE.md` `Note [Lexical Layer Hygiene]`).
3. **Read-Only `proofwidgets` Facet Closure (`server.py`):**
   - *Observed:* During `Stacks`'s isolated `lake --old build StacksCore.Algebra.Algebra.Defs`, `StacksCore.Tactic.EgaSgaAttribute` (`1.2 s`) and `StacksCore.Tactic.StacksAttribute` (`662 ms`) built cleanly, but `proofwidgets/widgetPackageLock` failed with `EROFS` writing `widget/package-lock.json.hash` inside `:ro` `.lake/packages`.
   - *Fix:* `_default_build_synthetic_env()` now pre-closes `proofwidgets:widgetPackageLock` in trusted staging before sealing `.lake/packages` read-only.
4. **Uncapped Concurrency in Trusted `inbox` (`shell/env.sh`) & Cold Ephemeral Bootstrap Fragility:**
   - *Observed:* Trusted `inbox` left `LEAN_NUM_THREADS` unset on a 192-core Genoa node inside a 16-CPU allocation, spawning ~130 competing `lean` processes during CFSG layer prep; and re-downloading 241,607 CFSG artifacts over HTTP onto ephemeral `/scr` took ~25–30 minutes (vs. `46.3 s` for pre-packed verified `uw-commons` + `Carleson` layers).
   - *Fix:* `shell/env.sh`'s trusted `inbox` now defaults `LEAN_NUM_THREADS` to `${SLURM_CPUS_PER_TASK}` when unset. Operational recommendation: pre-pack routinely used 100+ GB corpora into verified layer archives (or stage on persistent NVMe) rather than running 30-minute cold HTTP restores per Slurm job.
