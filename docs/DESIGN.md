# `lean-klone` Design & Architecture

## 1. Purpose, Goals, and Non-Goals

### Problem statement

UW Math AI Lab Lean 4 workloads on Hyak Klone — standalone Lean libraries and tools (`lean-graph`, `jixia`), theorem-proving evaluations (`LeanRefactor`), dataset pipelines (`lean-to-`), and future RL/prover runs — all hit the same cluster-specific realities:

1. **Host glibc mismatch:** Klone ships glibc 2.28, which cannot run modern Lean 4 toolchains' bundled clang/binaries. Every `lake`/`lean` command must run inside an Apptainer container (`noble-scm.sif`).
2. **GPFS metadata latency:** Reading thousands of `.olean` and `.trace` files off `/gscratch` turns a 3-second incremental build into a 23-second to >5-minute stall, and synchronous writes to GPFS stall worker pools.
3. **Inode and byte quota pressure:** `/gscratch/amath` is a shared 15 TB / 15M-file budget running near capacity. Duplicated unpacked Lean repos (~154k files each) and Python virtualenvs (~35k–40k files each) quickly exhaust group quotas.
4. **Script drift and cross-host mismatch:** Copy-pasted `env.sh` snippets, hardcoded personal NetIDs, coupling to a 38 GB legacy `elan.tar`, and GNU `tar` version drift between k17 (tar 1.35) and Klone (tar 1.30) cause silent regressions.
5. **Concurrency and Slurm pitfalls:** Concurrent writers corrupt shared outputs; eager loading of multi-GB JSONL files OOMs Python; unpinned worker threads thrash Lean's internal thread pool; `sbatch --export` breaks on Lean names containing `'`; socket timeouts can double-submit jobs.

### Primary goals

- **Streamlined Klone foundation for any Lean 4 workload:** work equally cleanly for a small standalone Lean library (no Mathlib, no repo pack) and for Mathlib-scale multi-worker batch pipelines.
- **Cluster mechanics only:** task carving, overlay deltas, candidate grading, trusted checkers, and workload runners live in downstream repositories (the former `lean_klone.tasks`, `workloads`, `derived`, `batch`, `scaffold`, and `diagnostics` modules were removed in `0369d03`). For sandboxed proof checking, look to upstream Lake (`lake check`, `leanchecker`) run inside `inbox --isolated`; this combination has not yet been validated on Klone.
- **Multi-user, multi-project defaults:** separate a per-user asset root from per-user/per-project roots and node-local `/scr/$USER` scratch; zero hardcoded personal NetIDs.
- **Zero third-party runtime dependencies:** Python >= 3.11 stdlib only (`tomllib`, `dataclasses`, `tarfile`, `fcntl`, `unittest`), running directly with Klone's `/usr/bin/python3.12`.
- **Offline-testable:** every primitive runs unit tests locally on a workstation in ~1 second with fake container/tool binaries and no Klone SSH or Lean toolchain required.

### Non-goals

- **Not a theorem carver, dependency analyzer, prover, or RL trainer:** `CarveCorpus`, `lean-graph`, `jixia`, dataset schemas, and agent harnesses stay in their own repositories.
- **Not a generic multi-cloud HPC orchestrator:** intentionally tailored to Hyak Klone (GPFS `/gscratch`, purgeable `/gscratch/scrubbed`, NVMe `/scr`, Apptainer, Slurm `cpu-g2`/`ckpt-all`).
- **Not a daemon or credential manager:** no background services, SSH key handling, or secret storage.

---

## 2. Architecture & Implementation Status

`lean-klone` is a single stdlib-only Python package plus a shell runtime:

```text
┌────────────────────────────────────────────────────────────────────────────┐
│  CLI (`lean-klone` / `python3 -m lean_klone`)                              │
│  cache · lake-config · config · doctor · hash · pack · layer · job · archive│
└──────────────────────────────────┬─────────────────────────────────────────┘
                                   ▼
┌────────────────────────────────────────────────────────────────────────────┐
│  Core Python stdlib library (`src/lean_klone/`)                            │
│  config · validation · cache · hashing · packs (incl. layers) · scratch ·  │
│  runtime · locks · slurm · archive                                         │
└──────────────────────────────────┬─────────────────────────────────────────┘
                                   ▼
┌────────────────────────────────────────────────────────────────────────────┐
│  Shell runtime (`shell/env.sh`, `shell/inbox`) + rendered Slurm jobs        │
│  Apptainer trusted/--isolated · flock toolchain/layer/cache setup ·         │
│  login-node guard · phase timings                                           │
└────────────────────────────────────────────────────────────────────────────┘
```

### Layer status (implemented vs planned/downstream)

| Layer / Capability | Status | Location |
| --- | --- | --- |
| Core Klone config, validation, login-node guard | **Implemented** | `config.py`, `validation.py` |
| Cross-host deterministic tree & layered hashing | **Implemented** | `hashing.py` |
| Minimal `RepoPin` / `PackReceipt`, toolchain receipts, conditional-Mathlib tar verification, per-module trace/`.olean` check | **Implemented** | `packs.py` |
| Shared base dependency layers (receipts, compatibility check, warm-manifest check, thin compose with output excludes) | **Implemented** | `packs.py`, `shell/env.sh` (`base_layer_setup`, `find_layer_or_pack_tar`) |
| Dynamic Lake cache lifecycle (`LakeCachePolicy`, `flock` shared/exclusive leases, `.lean-klone-cache.json` marker, `cache show/list/clean`) | **Implemented** | `cache.py`, `config.py`, `shell/env.sh`, `slurm.py`, `cli.py` |
| Lake `[[cache.service]]` config (`lake-config`), repo prepare hooks, `build-repo` template | **Implemented (offline-tested)** | `cache.py`, `config.py`, `slurm.py`, `cli.py` |
| Fast node-local `clone_project`, atomic GPFS publish, `IndexedJsonl` | **Implemented** | `scratch.py` |
| Apptainer trusted & `--isolated` command builder, `Runner` (`killpg` + `taskset`), `ScopedCache` | **Implemented** | `runtime.py`, `shell/env.sh`, `shell/inbox` |
| Advisory `flock` locks, `squeue` duplicate-writer check, Slurm templates & parsers | **Implemented** | `locks.py`, `slurm.py` |
| Lossless `tar.zst` + `tar -df` verified archiving, hardlink check, `hyakstorage` parser | **Implemented** | `archive.py` |
| CLI (`cache`, `lake-config`, `config`, `doctor`, `hash`, `pack`, `layer`, `job`, `archive`) | **Implemented** | `cli.py` |
| Live cluster `status` / `submit` CLI wrappers calling `squeue`/`sbatch`/`hyakstorage` directly | **Planned (future)** | Parsing & command-builder helpers exist in `slurm.py`, `locks.py`, `archive.py` |
| Per-user runtime assets | **Documented** | [Bootstrap on Klone](BOOTSTRAP.md) |
| Task carving/grading, trusted checkers, workload runners, Lean diagnostics parsing, new-repo scaffolding | **Removed in `0369d03` (downstream)** | Downstream repositories (`lean-to-`, `LeanRefactor`, `lean-graph`, …) |
| `lean-graph` `LGSN` binary snapshots, `jixia --setup`, full-env `grow` semaphores | **Downstream (out of scope)** | `uw-math-ai/lean-graph`, `jixia`, `uw-math-ai/lean-to-` |

---

## 3. Configuration & Multi-User Layout Model

### Precedence

Configuration resolves deterministically in order (highest wins):

1. Explicit CLI flags on a subcommand (e.g. `--config`, `--profile`, `--ckpt`, `--out`)
2. Environment variables (`LEAN_KLONE_CONFIG`, `LEAN_KLONE_ASSET_ROOT`, `LEAN_KLONE_PROJECT_ROOT`, `LEAN_KLONE_PROJECT_NAME`, `LEAN_KLONE_CONTAINER`, `LEAN_KLONE_ELAN_PACK`, `LEAN_KLONE_TRUSTED_BINDS`, `LEAN_KLONE_REPOS_FILE`, `LEAN_KLONE_ARCHIVE_ROOT`, `LEAN_KLONE_SCRATCH_ROOT`, `LEAN_KLONE_TMPDIR`, `LEAN_KLONE_SCRUBBED_ROOT`, `LEAN_KLONE_LAYER_DIRS`, `LEAN_KLONE_CACHE_PREPARE_SCRIPT`, `LEAN_KLONE_CACHE_PREPARE_MODE`, `LEAN_KLONE_CACHE_PREPARE_ARGS`, `LEAN_KLONE_ACCOUNT`, `LEAN_KLONE_PARTITION`, `LEAN_KLONE_PYTHON`, `LEAN_KLONE_LOG_DIR`)
3. TOML configuration file (`lean-klone.toml` passed via `--config`, `LEAN_KLONE_CONFIG`, or discovered in cwd/parents)
4. Safe multi-user defaults derived from `$USER` (never a hardcoded personal NetID)

`config.py` explicitly rejects GPFS paths (`/gscratch/...`, `/mmfs1/gscratch/...`) for `scratch.node_root` and `scratch.tmpdir`.

### Storage tiers

See [STORAGE.md](STORAGE.md) for the full general Klone storage plan (tier placement, per-user asset-root tradeoffs, asset lifecycles, active-job-safe cleanup, quotas/inodes, and open lab decisions).

```text
Per-user runtime assets (persistent GPFS, outside the GitHub checkout)
  e.g. /gscratch/amath/${USER}/lean-klone/
  ├── containers/noble-scm.sif             # ~81 MB Ubuntu Noble Apptainer image
  ├── packs/
  │   ├── .staging/                        # Atomic staging dir for pack builders
  │   ├── elan-minimal.tar                 # <50 MB elan bootstrap (pack builders only)
  │   ├── toolchains/toolchain-<V>.tar{,.ok}
  │   ├── layers/<layer>.tar{,.ok}         # Optional reusable dependency layers (prefer scrubbed, below)
  │   └── repos/<pack>.tar{,.ok}           # Optional: only needed for large/shared repos
  └── tools/<tool-name>/<V>/<content_sha>/ # Optional reusable Lean tool binary bundles

Project Workspace (persistent GPFS, small metadata & durable outputs)
  e.g. /gscratch/amath/$USER/lean-klone-projects/<project>/   # NOT your git checkout
  ├── lean-klone.toml
  ├── repos.json                           # Optional: only needed if using repo packs
  ├── locks/                               # Advisory flock files (e.g. writer-<repo>.lock)
  ├── logs/                                # Slurm %x-%j.out logs
  └── runs/                                # Project-specific durable outputs

Purgeable High-Capacity Tier (optional; ~21-day purge policy on Klone)
  e.g. /gscratch/scrubbed/$USER/lean-klone/   # = scratch.scrubbed_root; regenerable bulk artifacts only
  └── packs/layers/<layer>.tar{,.ok}         # Default `build-repo --output-pack` destination when set

Node-Local NVMe Scratch (ephemeral per compute node; fast I/O)
  /scr/$USER/lean-klone/
  ├── toolchains/<V>/                      # Shared per-node read-only cache (flock + .ok)
  ├── cache/<name>/                        # Optional shared node-local Lake caches (flock + .lean-klone-cache.json)
  ├── layers/<name>-<sha12>/               # Extracted base layers, keyed by receipt sha256 (flock + .ok)
  ├── elan/                                # Extracted only for pack-toolchain / pack-repo
  └── work/<job-id>/                       # Job-private scratch (cleaned via trap)
  /scr/$USER/tmp/                          # Forced TMPDIR (and job-private work/ephemeral caches)
```

---

## 4. Two First-Class Klone Workflows (Packs Optional!)

An important design question for Klone is whether every Lean project must build an immutable `.tar` repo pack first. **No:**

1. **Lightweight / standalone Lean project path (no repo pack required):**
   - Projects with small or zero external dependencies (such as `lean-graph`, `jixia`, or a custom Lean 4 package) only need your container (`noble-scm.sif`) and matching toolchain pack (`toolchain-<V>.tar`).
   - `lean-klone job render run-batch --project-dir <checkout> --toolchain <V> ...` stages the checkout onto node-local `/scr` (excluding `.lake` and `.git`), sets up `$LEAN_HOME` via `flock`, and runs `lake build` / `lake test` inside `inbox`. See `examples/standalone-lib.toml`.
2. **Immutable repo pack path (recommended for Mathlib-scale or repeated multi-worker runs):**
   - Large repositories (~7–8 GB built, ~150k files) are too expensive to unpack onto GPFS or rebuild per job. Building a single immutable `<pack>.tar` + `.tar.ok` once lets every job extract in one ~13 s sequential read onto `/scr` and hardlink/reflink clones across workers.

### Minimal core `RepoPin` & `PackReceipt` (`packs.py`)

Core `RepoPin` requires only five universal fields:

```json
{
  "id": "lean-graph",
  "pack": "lean-graph-4fffac3",
  "url": "https://github.com/uw-math-ai/lean-graph",
  "commit": "4fffac34af4d2bbc9dddb98ad77b01f29d3edfd0",
  "lean_toolchain": "leanprover/lean4:v4.37.0-rc1"
}
```

Any project-specific keys (`mathlib_rev`, `scopes`, `exclude_modules`, `size_class`, `require_mathlib`, `excluded`, etc.) are preserved verbatim in `pin.metadata` (and similarly in `PackReceipt.metadata`, round-tripping transparently at top level in JSON). Existing `lean-to` `repos.json` files and `.tar.ok` receipts load without modification.

### Pack verification invariants (`verify_pack_tar`)

- **Always checked:** `<pack>/lean-toolchain` exists (and matches pin/receipt when known); Lake `*.trace` files exist under `.lake/build/lib/lean/`; every module `*.trace` has a matching `.olean` (an error unless `--allow-missing-artifacts`, because an artifact-cache build without restore leaves traces but no `.olean`s); `.lake/packages/*/.git` exists whenever `.lake/packages/` is present; root `<pack>/.git` triggers a warning; `.tar.ok` receipt matches byte size, commit, toolchain, entry count, and optional SHA-256.
- **Conditionally checked (Mathlib):** `<pack>/Mathlib.lean` or `<pack>/.lake/packages/mathlib/...` is required when `require_mathlib=True` (`--require-mathlib`), or by default (`require_mathlib=None`) whenever the pin or receipt declares `mathlib_rev` or `mathlib4` (unless `metadata["require_mathlib"]` is `false`). Standalone non-Mathlib packs pass cleanly.

### Toolchain packs (elan-free runtime)

Runtime jobs never invoke `elan` (which causes network update checks and proxy failures). `pack-toolchain` builds `toolchain-<V>.tar` + `.tar.ok` once; compute jobs call `toolchain_setup <V>`, which extracts atomically under `flock`, verifies `lean --version` starts with exact `Lean (version ${V#v},` (rejecting `4.36.0-rc1` for `v4.36.0`), touches `.ok`, and puts `$LEAN_HOME/bin` on `PATH`.

### Cross-host deterministic content hashing (`hashing.py`)

Replaces `tar --sort=name ... | sha256sum` (which drifted between k17 GNU tar 1.35 and Klone GNU tar 1.30) with pure-Python SHA-256 over sorted relative paths, executable bit, symlink targets, and streamed file bytes, plus `layered_content_sha` for per-toolchain overrides.

---

## 4b. Dynamic Lake Cache Lifecycle & Generic Cache Services (`cache.py`, `shell/env.sh`)

Lake artifact caches can be multi-GB (Mathlib + Tau Ceti) and different workloads have opposing needs: some users want a shared node-local cache kept across runs, some want an explicit persistent cache, and others want a job-private cache dropped immediately after `lake cache get` or `lake build` to free `/scr` space.

### Policy model (`[lake.cache]`)

Resolved per project in `lean-klone.toml` and overridable per job via `LEAN_KLONE_CACHE_*` environment variables, `lean-klone job render --cache-*`, or `sbatch --export=ALL,LEAN_KLONE_CACHE_...`:

| Field | Values | Semantics |
| --- | --- | --- |
| `scope` | `ephemeral` (default) · `node` · `persistent` | `ephemeral` = `$work/lake-cache`; `node` = `<scratch.node_root>/cache/<name>` (never GPFS); `persistent` = explicit validated `path` |
| `name` | identifier (default `default`) | Node-local cache bucket name under `<scratch.node_root>/cache/<name>` |
| `path` | absolute path | Required iff `scope = "persistent"` (rejects `..`, symlinks, shallow roots, `$HOME`, shell chars) |
| `cleanup` | `on_exit` · `on_success` · `after_phase` · `never` | Default `on_exit` for `ephemeral`, `never` for `node`/`persistent`; `never` and `on_success` are rejected for `ephemeral` because `$work` is always removed on exit |
| `cleanup_phase` | `after_fetch` · `after_build` · `after_pack` | Required iff `cleanup = "after_phase"`; drops the cache mid-job at that phase and redirects any post-phase `LAKE_CACHE_DIR` to `$work/lake-cache-post`. *(Use `after_build` — not `after_fetch` — when `LAKE_ARTIFACT_CACHE=true`, because Lake 5.0's `lake cache get` stores `.ltar` blobs in `$LAKE_CACHE_DIR/artifacts/` until `lake build` consumes them.)* |
| `max_age_hours` | positive int (optional) | TTL threshold used by `lean-klone cache clean --expired`. Only meaningful for `persistent` caches in practice: `node` caches on `/scr` are wiped by Klone's epilog when your last job leaves the node, and `cache list/clean` on a login node cannot see compute-node `/scr`. |

> **Klone `/scr` persistence note (live-verified):** Hyak Klone's Slurm epilog cleans `/scr/$USER` after a user's last job exits a compute node. Therefore `scope = "node"` shares `/scr` across workers/steps within an allocation or concurrent jobs on the same node, while cross-job cache persistence across separate non-overlapping Slurm jobs uses `scope = "persistent"` pointing to an explicit directory on `/gscratch/scrubbed/$USER/...` (never `/gscratch/amath`).

### Ownership & concurrency safety

1. **Managed ownership marker (`.lean-klone-cache.json`):** `cache_setup` (shell) and `init_managed_cache` (Python) write an atomic JSON marker (`schema = 1`, `managed_by = "lean-klone"`, `scope`, `name`, `created_utc`, `last_used_utc`). Setup refuses to adopt an existing non-empty directory lacking this marker, and cleanup refuses to delete any symlink or unmanaged directory.
2. **Deadlock-free `flock` shared/exclusive leases:** For `node` and `persistent` scopes, the lock file lives *outside* the cache directory at `<parent>/.<basename>.lock` so deleting the cache never races on the lock inode.
   - Active jobs hold a **shared lock** (`flock -s` on FD 6) during `cache_setup` so concurrent jobs on a node share the cache without blocking each other.
   - When cleanup triggers (`cache_phase`, `cache_finish`, or `lean-klone cache clean`), the job releases FD 6 and attempts a **non-blocking exclusive lock** (`flock -n -x` in a subshell). If another active job still holds a shared lock, deletion is skipped cleanly (`CACHE retained reason=in_use`). Kernel `flock` releases automatically on crash/`SIGKILL`/OOM, eliminating stale PID lockfiles.
3. **Universal Lake cache service wiring, fetch options & repo prepare hooks:**
   - All Lake-running Slurm templates (`pack-repo`, `build-repo`, `build-tool`, `run-batch`, `remote-worker`) emit the shared `cache_setup` / `cache_finish` lifecycle (setting both `LAKE_CACHE_DIR` and `MATHLIB_CACHE_DIR` under the managed cache root unless `MATHLIB_CACHE_DIR` is already set), `LAKE_ARTIFACT_CACHE` (when `lake.enable_artifact_cache = true`), `LAKE_RESTORE_ARTIFACTS` (when `lake.restore_artifacts` is set), and `$work/lake-config.toml` → `LAKE_CONFIG` (when `[[lake.cache_services]]` is configured).
   - Each `[[lake.cache_services]]` entry supports optional generic `lake cache get` controls: `mappings_only = true` (`--mappings-only`), `max_revs = N` (`--max-revs=N`), `rev = "..."` (`--rev`), and `fallback_revs = [...]` (ordered fallback `--rev` retries before `ALLOW_CACHE_MISS` / fail-fast). None of these fetch-only options leak into `LAKE_CONFIG`.
   - Repositories with custom multi-package or import-scoped cache logic can configure an optional generic `prepare_script` (project-relative path, e.g. `"scripts/cache.sh"`), `prepare_mode` (`"replace"` default, `"before"`, or `"after"` relative to the built-in fetches), and `prepare_args` (`"none"` default, `"files"`, `"modules"`) under `[lake]` (overridable via `LEAN_KLONE_CACHE_PREPARE_{SCRIPT,MODE,ARGS}`, `--cache-prepare-{script,mode,args}`, or runtime `CACHE_PREPARE_{SCRIPT,MODE,ARGS}`).

### Repository cache prepare hook contract

In `build-repo`, `pack-repo`, and `build-tool` the hook runs as `bash <script> [ARGS...]` inside trusted `inbox` (never `--isolated`), with cwd = the staged project on `/scr`, during the timed `fetch` phase. It receives:

| Input | Value |
| --- | --- |
| `LAKE_CONFIG`, `LAKE_CACHE_DIR`, `MATHLIB_CACHE_DIR`, `LAKE_ARTIFACT_CACHE`, `LAKE_RESTORE_ARTIFACTS` | As configured for the job |
| `MATHLIB_NO_CACHE_ON_UPDATE=1` | Always, so a `lake update` inside the hook does not download the whole Mathlib cache |
| `LEAN_KLONE_BUILD_TARGETS` | Space-separated `--build-target` / `BUILD_TARGETS` values (may be empty) |
| `LEAN_KLONE_BUILD_TARGET_FILES` | Space-separated project-relative `.lean` paths for those targets; empty if there are no targets **or any target is not file-mappable** (`@pkg`, `pkg/lib`, missing file) |
| Positional args | `prepare_args = "none"`: nothing (default). `"files"`: `LEAN_KLONE_BUILD_TARGET_FILES` (nothing, plus a warning, when unmappable, so the hook does a full fetch rather than a partial one). `"modules"`: the raw targets (pre-2026-12-20 behaviour). |

Module targets map as `A.B.C` / `+A.B.C` / `A.B.C:facet` → `A/B/C.lean`; `path/File.lean` targets are passed through when the file exists inside the project. Hooks that read files (like uw-commons' `scripts/cache.sh`, which passes each argument to `IO.FS.readFile`) must use `prepare_args = "files"`.

A failing hook aborts the job unless `ALLOW_CACHE_MISS=1`. The hook is equivalent to `lakefile.lean` code execution with read-write `/gscratch` and network access: run it only for checkouts you trust, and give untrusted checkouts a separate cache `name` (or `scope = "ephemeral"`) so they cannot poison a shared cache.

### `build-repo` update and manifest policy

`build-repo` builds from the checkout's pinned `lake-manifest.json` (Lake materializes missing dependencies during `lake build`) and **never** runs `lake update` or writes into the checkout by default:

- `--update` (or runtime `LAKE_UPDATE=1`; legacy `SKIP_UPDATE=0` still works) runs `lake update` on the `/scr` copy with `MATHLIB_NO_CACHE_ON_UPDATE=1` (unless no prepare hook is configured and `MATHLIB_CACHE_GET=0`), then prints a diff when the manifest changed.
- `--write-manifest` (requires `--update`; runtime `WRITE_MANIFEST=1`) atomically copies a changed manifest back to `--project-dir`.
- Without a prepare hook in `replace` mode, the built-in fetch runs `lake exe cache get` when the manifest depends on `mathlib` and the base layer is not already warm (`MATHLIB_CACHE_GET=auto|0|1`), then any `[[lake.cache_services]]`.
- For local iterative work, `--build-target` (and runtime `BUILD_TARGETS="..."`) is passed to `lake build --no-ansi` and, per the contract above, to the prepare hook.

---

## 5. Klone Fast-Path Performance Reasoning

| Klone bottleneck | Slow path | Implemented `lean-klone` fast path | Expected / measured impact |
| --- | --- | --- | --- |
| GPFS `.olean` I/O | Compile directly on `/gscratch` | Stage project or extract single sequential `.tar` onto node-local `/scr`; force `TMPDIR` & `LAKE_CACHE_DIR` onto `/scr` | 23 s–>5 min → **3–6 s** incremental compiles; ~13 s sequential tar vs >1 h per-file rsync |
| Multi-worker project clones | `cp -r` or hardlinking/unlinking 140k+ build files | `clone_project`: `cp -al` for immutable sources & `.lake/packages`, `cp -a --reflink=auto` for `.lake/build` & `.lake/config` | Avoids copying GBs of packages and avoids hardlink-unlink churn on build artifacts |
| Multi-GB JSONL metadata | Eager `list(jsonl(...))` in Python RAM | `IndexedJsonl`: single streaming scan builds atomic `.index.json` (`key -> byte offset`), validated by `(st_size, st_mtime_ns)` | Avoids 23 GB+ Python OOMs; instant warm restarts |
| Multi-worker CPU contention | N workers each spawn threads across all cores | `partition_cpus` + `Runner` wraps subprocesses with `taskset -c <slice>` | Predictable latency; eliminates cross-worker thread thrashing |
| Repeated failing analyses / `lake setup-file` | Workers repeat 900 s doomed commands | `ScopedCache`: thread-safe per-key single-flight positive + negative caching | Eliminates repeated timeout doom loops |
| GPFS write stalls & inode bloat | Per-row `fsync`; 35k-file Python venvs; unpacked old runs | `atomic_publish_file`/`dir` via sibling `.staging-*`; zero-dep stdlib Python; `create_verified_archive` (`tar.zst` + `tar -df`) | Zero GPFS sync stalls; saves hundreds of thousands of inodes |

---

## 6. Container Execution & Security

### Container modes (`shell/env.sh`, `shell/inbox`, `runtime.py`)

1. **Trusted mode (`inbox DIR CMD...`)** — for lab code & tools: binds `trusted_binds` (`/mmfs1,/gscratch,/scr`), sets `PATH=$LEAN_HOME/bin:$PATH` and `GIT_LFS_SKIP_SMUDGE=1`, supports optional `INBOX_BIND` (e.g., mounting `.lake/packages` read-only).
2. **Isolated mode (`inbox --isolated DIR CMD...`)** — for untrusted candidate/AI code: unsets all `APPTAINER_*`, `APPTAINERENV_*`, `SINGULARITY_*`, and `SINGULARITYENV_*` variables; passes `--containall --cleanenv --no-mount bind-paths,hostfs,home,cwd --net --network none`; mounts `$LEAN_HOME` ro, `DIR` ro, optional `DIR/.lake` rw (`INBOX_RW_LAKE=1`), `DIR/.lake/packages` ro, and `INBOX_RO` paths ro. No `/gscratch`, no network, no `elan`.

### Trust boundary

Trusted `inbox` (used by `build-repo`, `pack-repo`, `build-tool`, prepare hooks and `lake update`) can read and write `/gscratch` and reach the network, so it is only for code you trust. Untrusted candidate or AI-generated code must run under `inbox --isolated`; never mount shared `node`/`persistent` Lake caches into isolated runs. Trusted proof checking (formerly the `tasks`/`workloads` layer) is downstream; upstream Lake's `lake check` and `leanchecker` are the candidates to run inside `inbox --isolated` (not yet validated on Klone; Lake's own bubblewrap sandbox may not nest inside Apptainer).

### Secret hygiene

`lean-klone` never reads, stores, or logs credentials, tokens, SSH keys, or private agent directories. `.gitignore` blocks `.env*` and `*.local.toml`.

---

## 7. Slurm Lifecycle, Concurrency, & Failure Handling

### Resource profiles (`config.py`)

Default profiles (`toolchain`, `pack`, `tool`, `small`, `medium`, `mathlib`, `archive`, `worker`) are grounded in empirical Klone `sacct` usage (`medium` at 192 GB after 128 GB OOMs on medium-large repos; `mathlib` at 16 CPUs / 320 GB). Projects can define custom profiles (e.g., `ci` with 4 CPUs / 16 GB in `examples/standalone-lib.toml`).

### Job templates (`slurm.py`)

`lean-klone job render <kind>` renders `set -euo pipefail` Slurm scripts sourcing `shell/env.sh`:
- `pack-toolchain` — build `toolchain-<V>.tar` + `.tar.ok` under `flock`
- `pack-repo` — build pinned repo pack (runs configured `[lake.cache_services]` + Mathlib `lake exe cache get` when `mathlib_rev` is set; uses dynamic `cache_setup`/`cache_phase`/`cache_finish`; verifies via `lean-klone pack verify --repos-file ... --repo ... --no-receipt`)
- `build-repo` — build a local Lean 4 checkout on `/scr` in trusted `inbox` mode: stages the checkout (excluding `.lake`, `.git`, and any lean-klone `logs/`/`packs/` output dirs that live inside it) or composes it over a `--base-layer`, runs `cache_setup`, writes job-private `LAKE_CONFIG`, optionally runs `lake update` (`--update`; see §4b), fetches caches (prepare hook / `lake exe cache get` / `lake cache get --service ...`), runs `lake build --no-ansi`, invokes `cache_phase`, and optionally emits a verified immutable layer (`--output-pack`, which forces `LAKE_RESTORE_ARTIFACTS=true`) to `OUTPUT_PACK_DIR`, else `[lab].layer_dirs[0]`, else `<scratch.scrubbed_root>/packs/layers`, else `<project.root>/packs`
- `build-tool` — build per-toolchain Lean binary bundle keyed by deterministic `content_sha` (with `cache_setup`, `LAKE_CONFIG`, `LAKE_ARTIFACT_CACHE`, and configured cache-service fetches)
- `run-batch` — run a batch command with `toolchain_setup`, `cache_setup`, `LAKE_CONFIG`, and `LAKE_ARTIFACT_CACHE`; acquires `writer-<repo>.lock` when `--repo` is set, and optionally stages `--project-dir` onto `/scr` for pack-free standalone projects
- `archive-tree` — run `lean-klone archive create` on a compute node
- `remote-worker` — hold a compute node with unpacked toolchain + pack on `/scr`, configured Lake cache policy, and signal-safe `cache_finish` cleanup on cancellation/preemption

### Base layer lookup and extraction (`shell/env.sh`)

- `find_layer_or_pack_tar NAME` searches, in order: `$OUTPUT_PACK_DIR`, `$LEAN_KLONE_LAYER_DIRS` (rendered from `[lab].layer_dirs` and `<scratch.scrubbed_root>/packs/layers`), `$LEAN_KLONE_LAYER_OUTPUT_DIR`, `$LEAN_KLONE_ASSET_ROOT/packs/{layers,repos}`, `$LEAN_KLONE_PROJECT_ROOT/packs{/layers,}`.
- `base_layer_setup NAME` requires `<tar>.ok` (a missing receipt usually means a publish is in progress; `LEAN_KLONE_ALLOW_UNRECEIPTED_LAYER=1` overrides), opens the tar before reading the receipt, checks the receipt's byte count against the open file, extracts to `$LEAN_KLONE_SCRATCH/layers/<NAME>-<sha256[:12]>` under `flock`, and verifies the full sha256 while extracting (`LEAN_KLONE_LAYER_VERIFY_SHA256=0` skips this). Republishing a layer under the same name therefore never reuses a stale extraction.

### Concurrency & failure guards

1. **Node-local cache locking:** `toolchain_setup` and `elan_setup` coordinate per-node `/scr` extraction via `flock` + staging dir + `mv -T` + `.ok`.
2. **Per-repo single-writer locking (`locks.py`):** `repo_writer_lock` acquires a non-blocking `flock` on `<project>/locks/writer-<repo>.lock`; `find_conflicting_jobs` checks parsed `squeue` rows for active writers before submission.
3. **Quote-safe `sbatch` & idempotency (`slurm.py`):** `build_sbatch_command` rejects commas/quotes/newlines in `--export` values and attaches `--comment=lean-klone;...;token=<id>` to detect socket-timeout double submits.
4. **Process-group cleanup (`runtime.py`):** `Runner` uses `start_new_session=True` and `os.killpg(..., SIGKILL)` on timeout or exception so `lake`/`lean` grandchildren are never orphaned.
5. **Login-node guard (`validation.py`, `shell/env.sh`):** `is_login_node()` inspects the hostname (`klone-login*` / `*login*`) and `require_compute_node()` refuses heavy operations on login nodes unless `LEAN_KLONE_ALLOW_LOGIN=1`.

---

## 8. Testing Strategy

All tests run offline on Python >= 3.11 without Klone, Apptainer, Lean, or network access:
- Core unit tests: `test_config.py`, `test_hashing.py`, `test_packs.py`, `test_scratch.py`, `test_runtime.py`, `test_locks_and_slurm.py`, `test_archive.py`, `test_shell.py`, `test_cli.py`, `test_cache.py`, `test_cache_improvements.py`.
- `test_boundaries.py`: AST + runtime import checks that core modules never import a task/grading layer.
- `test_standalone_workload.py`: end-to-end offline workflow for a standalone non-Mathlib Lean 4 library (pack-free `run-batch --project-dir` rendering + `bash -n`).
- `test_isolation.py`: renders every README `job render` command against its example config; runs rendered `build-repo` jobs against fake `apptainer`/`lake` binaries (prepare-hook target contract, no implicit `lake update`, manifest write-back opt-in, staging excludes, scrubbed output placement, base-layer round trip); and covers receipt-keyed layer extraction and trace/`.olean` mismatch handling.

---

## 9. Open Questions for Lab Approval

1. **Repository name, org, and visibility:** Proposed `uw-math-ai/lean-klone`, Apache-2.0, initially **private** (or **public** if preferred; contains no secrets).
2. **Live cluster CLI subcommands:** Decide whether to add direct `lean-klone status` / `lean-klone job submit` wrappers around `squeue`/`sacct`/`hyakstorage`/`sbatch` in a follow-up pass once the repo is tested live on Klone.
