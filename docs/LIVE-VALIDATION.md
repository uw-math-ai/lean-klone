# Live Klone Validation Record (2026-12-19)

> **Historical record (pre-`0369d03`).** This validation ran before the trim that removed `lean-klone new`, the workload runners, `DerivedCache`, and `layers.py` (merged into `packs.py`). References to those commands and modules describe the code as it was then. It also predates the 2026-12-20 `build-repo` changes (no implicit `lake update`/manifest write-back, prepare-hook target contract, receipt-keyed layer extraction), which have **not** been validated live yet.

This record documents the staged live validation of `lean-klone` on UW Hyak **Klone** (`cpu-g2`, account `amath`, user `aurasoph`), isolated entirely under the purgeable tier at `/gscratch/scrubbed/aurasoph/lean-klone-live-20261219` with zero writes to `/gscratch/amath` or `/gscratch/amath/mathai`.

- **Date:** 2026-12-19 UTC
- **Starting commit:** `dc54bea`
- **Bug-fix commits produced during live validation:** `d4d91ae`, `4834895`, `e729adf`
- **Read-only assets reused via symlinks (zero large copies):**
  - Container: `/gscratch/amath/aurasoph/lean-remote/containers/noble-scm.sif` (81 MB)
  - Toolchain pack: `/gscratch/amath/aurasoph/lean-to/packs/toolchain-v4.37.0-rc1.tar{,.ok}` (3.3 GB)
  - Repo pack: `/gscratch/amath/aurasoph/lean-to/packs/brouwer-7ad618b.tar{,.ok}` (7.1 GB)
- **Cluster storage impact:** `/gscratch/amath` remained identical before and after (`14860 GB / 15360 GB`, personal `806 GB / 705015 files`). Validation tree on `/gscratch/scrubbed`: `3.4 GB` total (`3.3 GB` `toolchain-v4.37.0.tar` + `14.5 MB` `elan-minimal.tar` + logs/manifests/small standalone pack).

---

## 1. Login-Node Preflight & Cross-Host Determinism

- `lean-klone doctor --config /gscratch/scrubbed/aurasoph/lean-klone-live-20261219/lean-klone.toml` on `klone-login03`:
  - Passed (`"ok": true`): Python `3.12.16`, `apptainer`, `flock`, `tar`, `zstd`, `taskset`, `sbatch`, `squeue`, `noble-scm.sif`, `shared_root`, `project_root`, `scratch_parent`; accurately warned `compute_node: false` on `klone-login03`.
- Cross-host deterministic hashing (`lean-klone hash` on `src/`):
  - k17 (Python 3.13): `5db3885c947b`
  - Klone `klone-login03` (Python 3.12.16): `5db3885c947b` — **exact match**.

---

## 2. Slurm Validation Jobs & `sacct` Results

| Stage | Job ID | Job Name | Node | Profile | State / Exit | Elapsed | MaxRSS | Outcome & Key Evidence |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1a | `44367233` | `lk-run-batch` | — | `2c / 8G` | Cancelled (pending) | — | — | Cancelled our own pending job before start to fix `bash` vs `source` in test wrapper. |
| 1a | `44367244` | `lk-run-batch` | `n3432` | `2c / 8G` | `FAILED` (`1:0`) | `00:01:16` | `3.42 GiB` | Validated `toolchain_setup` (`72.382s`), `cache_setup` + `CACHE retained reason=policy_never`, trusted `lake build` (`0.630s`), and `inbox --isolated` (`lean --version` + `/gscratch` absent). Failed only our own `test -z "${APPTAINER_BIND:-}"` check because Apptainer sets `APPTAINER_BIND` inside the container to its own `--bind` list. |
| 1b | `44367312` | `lk-run-batch` | `n3432` | `2c / 8G` | `COMPLETED` (`0:0`) | `00:01:04` | `3.43 GiB` | **PASS.** Verified `toolchain_setup` (`60.158s`), `lean-klone cache list` live `in_use: true` over `flock`, trusted build (`0.696s`), hardened `inbox --isolated` (`SINGULARITYENV_LEAK` & host `APPTAINER_BIND=/etc` scrubbed, `/gscratch/amath` hidden, isolated incremental `lake build` in `1.028s`), mid-job `ephemeral` `cache_phase after_build` removal, and outbound HTTPS via `klone-dip1:3128` (`github.com` 200, `releases.lean-lang.org` 302, `cache.taucetiproject.org` 404). |
| 2a | `44367344` | `lk-build-lk-live-val` | `n3432` | `2c / 8G` | `COMPLETED` (`0:0`) | `00:00:55` | `3.43 GiB` | **PASS (surfaced 3 bugs fixed in `d4d91ae`).** Validated `lean-klone new` + `build-repo` on standalone `v4.37.0-rc1` project (`stage_project` `0.029s`, `fetch` `0.319s`, `build` `0.736s`), atomic `lake-manifest.json` sync, emitted `stage2-standalone-v4370rc1.tar` (`51200 B`, `32` entries, `2` traces) passing `lean-klone pack verify` (`mathlib_required: false`), and persistent cache creation on `/gscratch/scrubbed`. |
| 2b | `44367390` | `lk-run-batch` | `n3465` | `2c / 8G` | `FAILED` (`1:0`) | `00:00:20` | `3.43 GiB` | Confirmed cross-job persistent cache reuse across different nodes (`n3432` → `n3465`, `created_utc` preserved, `in_use: true`) and XFS `/scr` (`nvme0n1p3`). **Caught real Lake 5.0 bug in `layers.py`**: dependency-only base layers store `*.trace` under `.lake/packages/<pkg>/.lake/build/lib/lean/` (fixed in `4834895`). |
| 2b (retry) | `44367525` | `lk-run-batch` | `n3436` | `2c / 8G` | `COMPLETED` (`0:0`) | `00:00:19` | `3.43 GiB` | **PASS.** Confirmed `synth-base-v4370rc1.tar` passed `lean-klone layer verify --check-sha256` (`trace_count: 2`, `has_package_git: true`, `has_lake_manifest: true`), `base_layer_setup` (`0.009s` cold / `0.002s` warm hit), `lean-klone layer compose` (`0.092s`), and real incremental `ThinApp` `lake build` (`0.511s`, `132ms` compile) with `.lake/packages:ro`. |
| 3a | `44367395` | `lk-elan-min` | `n3465` | `2c / 8G` | `FAILED` (`255:0`) | `00:00:14` | `51 MiB` | **Caught Apptainer `bash -lc` login-profile trap**: `bash -lc` sourced `~/.bash_profile` and spawned `ssh-agent` causing `Terminating squashfuse_ll after timeout`. Fixed `build-tool` in `4834895` (`bash -c`). |
| 3a (retry) | `44367526` | `lk-elan-min` | `n3436` | `2c / 8G` | `COMPLETED` (`0:0`) | `00:00:16` | `64 MiB` | **PASS.** Built slim `elan-minimal.tar` (`elan 4.5.0`, **14,499,840 bytes ≈ 14.5 MB**, 2,600× smaller than legacy 38 GB `elan.tar`) under scrubbed store. |
| 3b | `44367527` | `lk-tc-v4.37.0` | `n3432` | `2c / 8G` | `COMPLETED` (`0:0`) | `00:01:06` | `3.99 GiB` | **PASS.** Unmodified `lean-klone job render pack-toolchain --toolchain v4.37.0` (chained `afterok:44367526`) installed `Lean (version 4.37.0, commit 8ace68f...)`, verified exact version, and published `toolchain-v4.37.0.tar` (3.3 GB) + `.tar.ok` (`sha256=dd6ea475...`). |
| 3c | `44367822` | `lk-build-tauceti-live` | `n3476` | `8c / 32G` | `COMPLETED` (`0:0`) | `00:19:40` | `9.90 GiB` | **PASS.** Full real **Tau Ceti `v4.37.0`** `lean-klone new` + `build-repo`: `lake update` resolved `TauCeti@689eb36` + `mathlib@b19a33d` + transitive deps, downloaded & decompressed **9,211/9,211** Mathlib cache files, and synced `lake-manifest.json`; `lake cache get --service tauceti` read our generated `LAKE_CONFIG` cleanly and downloaded **71,792** Tau Ceti `.ltar` artifacts from `https://cache.taucetiproject.org/artifacts/TauCetiProject/TauCeti/...` (`fetch` `1147.048s`); `cache_phase after_fetch` cleaned ephemeral cache mid-job; `lake build --no-ansi` succeeded in `2.153s`. |
| 4 | `44367529` | `lk-run-batch` | `n3440` | `4c / 16G` | `FAILED` (`1:0`) | `00:00:20` | `3.43 GiB` | **Caught real bug in `runtime.py`**: `readonly_packages=True` emitted `--bind <proj>/.lake/packages:...:ro` even on standalone projects with no `.lake/packages` dir, causing Apptainer exit 255 (fixed in `e729adf`). |
| 4 (retry) | `44367711` | `lk-run-batch` | `n3432` | `4c / 16G` | `COMPLETED` (`0:0`) | `00:01:17` | `3.01 GiB` | **PASS (`ALL_FOUR_WORKLOADS_LIVE_VERIFIED_OK`).** Verified all 4 workloads live on `n3432` with real Lean `v4.37.0-rc1` isolated builds (`clone` `0.010s`/attempt, isolated compile `~1.1s`/attempt, real Lean 4 type-mismatch diagnostics parsed cleanly), clearly-labeled mock separate-process checker/analyzer contracts, `DerivedCache` cross-model deduplication & audit hits, `sorryAx` rejection, missing-module `skipped`, and resumable analytics JSONL (`units_resumed: 3`). |

---

## 3. Bugs Discovered & Fixed During Live Validation

1. **Missing `PYTHONPATH` in rendered Slurm scripts (`d4d91ae`, `src/lean_klone/slurm.py`):** `_env_preamble` now exports `PYTHONPATH="${LEAN_KLONE_SRC:-<repo>/src}${PYTHONPATH:+:$PYTHONPATH}"` so rendered jobs invoke `python3 -m lean_klone` directly without a virtualenv or manual edits.
2. **Commitless repo receipt corruption (`d4d91ae`, `src/lean_klone/slurm.py`):** `git rev-parse HEAD || echo uncommitted` printed `"HEAD\nuncommitted"` on freshly `git init`'d repos; switched to `git rev-parse --verify -q HEAD || echo uncommitted` and fixed `repo_id` to use `$PROJECT_DIR` rather than `$LEAN_KLONE_PROJECT_ROOT`.
3. **Package-local `*.trace` detection in base dependency layers (`4834895`, `src/lean_klone/layers.py`):** Real Lake 5.0 stores dependency traces under `.lake/packages/<pkg>/.lake/build/lib/lean/*.trace`, not root `.lake/build/lib/lean/`; updated `verify_base_layer_tar` and `_has_lake_traces` to inspect both.
4. **Apptainer `bash -lc` login-profile side effects (`4834895`, `src/lean_klone/slurm.py`):** Replaced `bash -lc` with `bash -c` in `build-tool` so container runs never source `~/.bash_profile` or spawn background `ssh-agent` daemons.
5. **Unconditional `.lake/packages:ro` bind on standalone projects (`e729adf`, `src/lean_klone/runtime.py`):** Guarded `readonly_packages=True` with `if packages.is_dir():` in both `build_inbox_command` and `Runner._build_env`, matching `--isolated` mode and preventing Apptainer exit 255 on dependency-free projects.

---

## 4. Key Live Klone Operational Findings

- **Klone `/scr` epilog lifecycle:** `/scr` is fast local XFS NVMe (`/dev/nvme0n1p3`, supporting reflinks), but Klone's Slurm epilog cleans `/scr/$USER` when a user's last job exits a node. Use `scope = "node"` for intra-allocation/concurrent sharing, and `scope = "persistent"` pointing at `/gscratch/scrubbed/$USER/...` for cross-job persistence (verified across `n3432` → `n3465` → `n3436`, then safely removed via `lean-klone cache clean`).
- **Lake 5.0 artifact cache cleanup phase (`after_build` vs `after_fetch`):** Real `lake cache get --service tauceti` stores `.ltar` blobs inside `$LAKE_CACHE_DIR/artifacts/` until `lake build` (`LAKE_ARTIFACT_CACHE=true`) consumes them. Projects importing Tau Ceti modules should use `--cache-cleanup-phase after_build` rather than `after_fetch` when dropping an ephemeral cache mid-job.
- **Compute-node outbound HTTPS:** Compute nodes reach `github.com`, `releases.lean-lang.org`, `cache.mathlib.org`, and `cache.taucetiproject.org` through Klone's proxy (`http://klone-dip1:3128`), while `inbox --isolated` (`--net --network none`) cleanly blocks network access.

---

## 5. What Was Validated Live vs Still Mock-Only / Remaining Blockers

- **Validated live with real Klone + Apptainer + Lean 4 (`v4.37.0-rc1` & `v4.37.0`):**
  - `lean-klone doctor`, cross-host `lean-klone hash`, `lean-klone new`, `lean-klone lake-config`, `lean-klone pack list/verify`, `lean-klone layer verify/compose`, `lean-klone cache list/clean`, `lean-klone job render` (`run-batch`, `build-repo`, `pack-toolchain`).
  - Slim 14.5 MB `elan-minimal.tar` + `pack-toolchain` for `v4.37.0` (66 s).
  - Real Tau Ceti `v4.37.0` `build-repo` end-to-end (Mathlib 9,211 files + Tau Ceti 71,792 `.ltar` artifacts + `lake build`).
  - Real `inbox` trusted and `--isolated` hardening (env scrubbing, `/gscratch` hidden, zero-network incremental Lean 4 builds + real diagnostic parsing).
  - Synthetic base dependency layer verification, `base_layer_setup` cold/warm extraction, `layer compose`, and incremental delta build with `.lake/packages:ro`.
  - Dynamic cache lifecycle (`node`, `ephemeral` mid-job `after_phase`, cross-job `persistent` over GPFS `flock`, and safe `lean-klone cache clean`).
  - Real Tau Ceti root import, verified base layer and isolated downstream build (Stage 5 below).
- **Still mock-only / pending approval:**
  - **Real trusted soundness checker (`comparator` / `lean4checker`) and real analyzer (`lean-graph` / `jixia`) binaries:** Stage 4 (`44367711`) validated the exact workload mechanics, isolation, `DerivedCache` trust-tier/dedup behavior, `sorryAx` gate, and JSONL resume using real Lean 4 isolated builds paired with clearly-labeled mock external checker/analyzer scripts (`mock-comparator`, `mock-analyzer`). Wiring real `comparator`/`lean4checker` and `lean-graph`/`jixia` binaries via `build-tool` remains the next step.

## Stage 5 — Tau Ceti root import and cross-node reuse (2026-12-19)

- I/O stall in job `44387991` on `n3432` during Mathlib cache setup. Canceled after 9m45s. The retry set `MATHLIB_CACHE_DIR="$work/mathlib-cache"` and `XDG_CACHE_HOME="$work/xdg-cache"` inside the job on local scratch. The node also changed, so the cause remains uncertain.
- Build job `44388268` on `n3465` completed in 7m32s (exit 0, MaxRSS 15,812,168 KiB). The project imported `TauCeti` at Lean v4.37.0. Lake downloaded 71,792 artifacts, logged 10 Tau Ceti unpack steps including the root and Jordan matrix module, and built `TaucetiLive`. Fetch took 277.661s and build took 35.940s. Ephemeral cache cleanup ran at `after_build`.
- The original `build-repo` pack receipt lacked the layer name and manifest digest. The retry used the revised receipt writer, adding those fields and package revisions from the staged manifest before publishing the pack. Both verifiers used the same receipt.
- Verification job `44388565` on `n3489` completed in 2m09s (exit 0, MaxRSS 13,814,704 KiB). Both `pack verify --check-sha256` and `layer verify --check-sha256` passed. The layer contained 239,375 entries, 9,241 traces, package Git metadata and no root Git directory.
- `base_layer_setup` took 16.174s cold and 0.001s warm. Composition took 4.092s with matching toolchain and manifest. The composed Tau Ceti olean shared its inode with the base. Inside `inbox --isolated`, mountinfo confirmed read-only packages and the job checked that `/gscratch/amath` was absent. A new `ThinApp` importing `TauCeti` built in 6.642s (763ms compilation). A second build took 5.845s with no reported recompilation. No ThinApp olean appeared in the base.

The purgeable pack and adjacent `.ok` receipt are under `/gscratch/scrubbed/$USER/lean-klone-live-20261219/runs/tau5b/project/packs/tauceti-v4370-base.tar` (9,476,884,480 bytes). SHA-256 is `2b4ac8078dae95e6bfc10020846d9c1fedd4b47e17fca0430b1a58c1151bb1f4`. This covers the root import's dependency closure. Other Tau Ceti modules may require additional artifacts.
