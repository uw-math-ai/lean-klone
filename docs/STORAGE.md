# Klone Storage Plan for `lean-klone` Runtime Assets

This document is a general storage plan for **all users and Lean 4 projects** using `lean-klone` on UW Hyak **Klone** for local development, interactive or batch Slurm builds, and research workloads. It covers storage tiers, asset-root tradeoffs, asset lifecycles, active-job-safe cleanup, quotas/inodes, and open lab decisions.

---

## 1. Klone Storage Tiers & What Belongs Where

Hyak Klone exposes three distinct storage tiers with very different durability, quota, and metadata-I/O profiles:

| Tier | Typical Path | Durability | Quota / Pressure | I/O Profile | What Belongs Here | What Does **Not** Belong Here |
| --- | --- | --- | --- | --- | --- | --- |
| **Persistent group GPFS** | `/gscratch/<account>/${USER}/...` (e.g. `/gscratch/amath/${USER}/...`) | Durable (not auto-purged) | Strict shared group byte **and** inode quotas (e.g. `amath`: 15 TB / 15M files, often near capacity) | Good for sequential reads/writes and small metadata; **slow** for random `.olean`/`.trace` I/O | Git source checkouts (without `.lake/`), a separate lean-klone `project.root` (never the checkout itself) holding `lean-klone.toml`, `repos.json`, `locks/`, Slurm logs, compact/durable results, verified `.tar.zst` archives, small/long-lived runtime assets (`noble-scm.sif`, `elan-minimal.tar`, active `toolchain-<V>.tar{,.ok}`) | Unpacked Mathlib/dependency `.lake/` trees (~150k–240k inodes each), Python virtualenvs (~35k–40k inodes), `TMPDIR`, active build scratch, large multi-GB Lake artifact caches (unless explicitly budgeted) |
| **Purgeable high-capacity GPFS** | `/gscratch/scrubbed/${USER}/...` | **Purgeable** (~21-day inactivity scrub by Hyak; treat as regenerable) | Separate from group `/gscratch/<account>` quota | Sequential GPFS I/O; safe for multi-GB tarballs and cross-job caches | Regenerable multi-GB assets: base dependency layers (`layers/<name>.tar{,.ok}`), large repo packs (`repos/<pack>.tar{,.ok}`), cross-job `scope = "persistent"` Lake caches (`[lake.cache]`), large intermediate run outputs awaiting archiving/reduction | Sole copies of irreplaceable research outputs, unpushed git work, unbacked-up datasets |
| **Node-local NVMe scratch** | `/scr/${USER}/lean-klone/` and `/scr/${USER}/tmp/` | **Ephemeral** — Klone's Slurm epilog cleans `/scr/$USER` after a user's last job exits that compute node | Local node NVMe; zero GPFS byte/inode quota impact | Local XFS NVMe with reflink support (`cp --reflink=auto`); fast random `.olean`/`.trace` I/O | `TMPDIR`, per-node staged container (`containers/noble-scm.sif`), extracted toolchains (`toolchains/<V>/`), extracted base layers/packs (`layers/<name>-<sha12>/`, keyed by receipt digest), job-private `$work` trees, `ephemeral` and `node`-scoped Lake caches | Anything that must survive after all of your jobs leave that compute node |

> **Never use `$HOME` for Lean toolchains, caches, or builds.** Home quotas are small; `shell/env.sh` forces `TMPDIR` onto `/scr/$USER/tmp` and `cache_setup` redirects both `LAKE_CACHE_DIR` and `MATHLIB_CACHE_DIR` onto the managed cache root so Lake/Mathlib never spill into `~/.cache/`.

---

## 2. Asset-Root Choice, Per-User Layout, and Default Tradeoffs

`lean-klone` separates **source code** (your Git checkout, e.g. `~/src/lean-klone`) from **runtime assets** (`LEAN_KLONE_ASSET_ROOT` or `[lab].asset_root` in `lean-klone.toml`).

### Per-user asset-root layout

```text
$LEAN_KLONE_ASSET_ROOT/
├── containers/
│   └── noble-scm.sif                        # ~81 MB, 1 inode
├── packs/
│   ├── .staging/                            # Atomic staging dir for pack builders
│   ├── elan-minimal.tar                     # ~14.5 MB, 1 inode (pack builders only)
│   ├── toolchains/
│   │   └── toolchain-<V>.tar{,.ok}          # ~3.3 GB, 2 inodes per Lean version V
│   ├── layers/
│   │   └── <layer>.tar{,.ok}                # Optional ~7–10 GB, 2 inodes (prefer scrubbed)
│   └── repos/
│       └── <pack>.tar{,.ok}                 # Optional ~7–10 GB, 2 inodes (prefer scrubbed)
└── tools/
    └── <tool>/<V>/<content_sha>/            # Versioned binary tar + revisions.json
```

### Tradeoffs of the current default (`/gscratch/amath/${USER}/lean-klone`)

The current default `DEFAULT_ASSET_ROOT = "/gscratch/amath/${USER}/lean-klone"` is intentionally per-user and persistent:

- **Strengths:**
  - Works out of the box without waiting for a shared group directory or cross-user permissions setup.
  - Durable across idle weeks (no surprise 21-day scrub of `noble-scm.sif`, `elan-minimal.tar`, or your active toolchain pack).
  - Extremely low inode cost when kept strictly packed: container + minimal elan + 1–2 toolchain packs use **< 20 inodes** total.
- **Pressure & scaling limits on `/gscratch/amath`:**
  - `/gscratch/amath` is a shared 15 TB / 15M-file allocation that routinely runs near capacity.
  - Per-user copies duplicate bytes linearly: `N` users × (`3.3 GB` per toolchain + `7–10 GB` per base layer/repo pack) adds up quickly.
  - Even one unpacked dependency tree (~150k–240k inodes) or a persistent Lake cache (~70k+ `.ltar` files) placed accidentally on `/gscratch/amath` consumes significant group inode headroom.

### Recommended placement patterns

Users can choose among three patterns using config/env controls (`LEAN_KLONE_ASSET_ROOT`, `[scratch].scrubbed_root`, `[lab].layer_dirs` / `LEAN_KLONE_LAYER_DIRS`, `OUTPUT_PACK_DIR`, `[lake.cache]`).

Layer placement and lookup are tied together: `build-repo --output-pack` writes to `OUTPUT_PACK_DIR`, else `[lab].layer_dirs[0]`, else `<scrubbed_root>/packs/layers`, else `<project.root>/packs`, and `--base-layer` searches all of those (plus `$LEAN_KLONE_ASSET_ROOT/packs/{layers,repos}`). Setting `scrubbed_root` is therefore enough to put layers on scrubbed storage *and* find them again.

Keep `project.root` **outside** your git checkout (e.g. `/gscratch/amath/${USER}/lean-klone-projects/<project>`). If it is the checkout, `build-repo` now excludes its `logs/` and `packs/` from staging, but they still clutter `git status`.

1. **Split persistent + scrubbed (recommended default for active local development on Klone):**
   - Keep small/long-lived runtime assets (`noble-scm.sif`, `elan-minimal.tar`, and 1–2 active `toolchain-<V>.tar{,.ok}`) in `/gscratch/amath/${USER}/lean-klone` (~3.4–6.7 GB, <20 inodes).
   - Store large regenerable packs/layers on scrubbed storage by setting `[scratch] scrubbed_root = "/gscratch/scrubbed/${USER}/lean-klone"` (layers then default to `.../packs/layers` and are found by `--base-layer`), and cross-job persistent Lake caches (`[lake.cache] scope = "persistent"`, `path = "/gscratch/scrubbed/${USER}/lean-klone/cache/<project>"`) on `/gscratch/scrubbed`.
2. **All-scrubbed asset root (lowest `/gscratch/amath` footprint):**
   - Set `LEAN_KLONE_ASSET_ROOT="/gscratch/scrubbed/${USER}/lean-klone"` (and `[lab].asset_root` in `lean-klone.toml`).
   - Uses **0 bytes / 0 inodes** on `/gscratch/amath`; if scrubbed after inactivity, re-running [docs/BOOTSTRAP.md](BOOTSTRAP.md) rebuilds `noble-scm.sif` + `elan-minimal.tar` + one toolchain pack in a few minutes.
3. **Shared lab asset root (future option; see Open Decisions):**
   - Pointing `LEAN_KLONE_ASSET_ROOT` at a shared read-only group directory deduplicates containers and toolchain packs across users, once permissions and maintenance ownership are agreed upon.

---

## 3. Asset Lifecycle, Footprint, and Regenerability

| Asset Class | Typical Size / Inodes | Regenerable? | Recommended Tier | Retention & Pruning Guidance |
| --- | --- | --- | --- | --- |
| Container image (`noble-scm.sif`) | ~81 MB / 1 inode | **Yes** (from pinned OCI digest; record `sha256sum`) | Persistent GPFS (staged to `/scr` per node by `sif_setup`) | Keep 1 active image; remove superseded images after confirming no running jobs reference them |
| Minimal elan pack (`elan-minimal.tar`) | ~14.5 MB / 1 inode | **Yes** (~16 s via `examples/bootstrap/elan-minimal.sbatch`) | Persistent GPFS | Keep 1 copy (replaces legacy 38 GB `elan.tar`) |
| Toolchain packs (`toolchain-<V>.tar{,.ok}`) | ~3.3 GB / 2 inodes each | **Yes** (~1–2 min via `pack-toolchain`) | Persistent GPFS (or scrubbed if quota tight) | Keep only versions actively used by current projects; prune obsolete `-rc` / legacy tags when idle |
| Base dependency layers (`layers/<name>.tar{,.ok}`) | ~7–10 GB / 2 inodes each | **Yes** (minutes to ~20 min via `build-repo --output-pack` + upstream caches) | **Scrubbed GPFS** (persistent only if actively needed beyond 21 days) | Keep the current pinned layer per project; delete superseded pins once no active jobs use them |
| Repo packs (`repos/<pack>.tar{,.ok}`) | ~7–10 GB / 2 inodes each | **Yes** (from `repos.json` commit + upstream caches via `pack-repo`) | **Scrubbed GPFS** (or persistent if actively shared) | Treat as immutable snapshots; prune superseded commits after verifying no active jobs depend on them |
| Versioned Lean tool bundles (`tools/<name>/<V>/<sha>/`) | ~5–100 MB / 2–3 inodes each | **Yes** (via `build-tool`) | Persistent GPFS | Keep active tool/toolchain hashes; prune old `<sha>` dirs after upgrading |
| Managed Lake caches (`LAKE_CACHE_DIR` + `MATHLIB_CACHE_DIR`) | 1–15+ GB / **10k–80k+ inodes** | **Yes** (100% regenerable from upstream caches/services) | **Node `/scr`** (`ephemeral` or `node`); **Scrubbed GPFS** if cross-job `persistent` | Never silently placed on GPFS; for `persistent` caches configure `max_age_hours` and prune with `lean-klone cache clean --expired` (a TTL on `node` caches rarely fires because Klone wipes `/scr/$USER` when your last job leaves the node, and login nodes cannot see compute-node `/scr`); use `mappings_only = true` or a repo `prepare_script` to avoid downloading unneeded artifacts |
| Project sources, manifests, logs, durable results | Small (KB–GB) | **No** (or expensive to reproduce) | Persistent GPFS (`<project.root>`) | Keep `.lake/` out of persistent GPFS; archive finished run trees losslessly to `.tar.zst` |

---

## 4. Safe Cleanup, Active-Job Protection, and Archiving Workflow

### Preflight before touching any storage

Always check active jobs and live quota first (never run unbounded `find`/`du` or multi-GB `tar` on `klone-login*`):

```bash
squeue -u "$USER" -o "%.18i %.12P %.25j %.10T %.10M %k"
hyakstorage --gscratch
```

### Protecting assets used by active jobs

1. **Managed Lake caches (`flock` lease + ownership marker):**
   - Active jobs acquire a shared `flock` (`LOCK_SH`) on `<parent>/.<name>.lock` while using any `node` or `persistent` managed cache.
   - `lean-klone cache list --config lean-klone.toml` reports `"in_use": true` for any locked cache.
   - `lean-klone cache clean` acquires a non-blocking exclusive `flock` (`LOCK_EX | LOCK_NB`), cleanly skips locked caches (`skipped_in_use`), and refuses to delete symlinks or any directory lacking a valid `.lean-klone-cache.json` marker.
   - Always preview first with `--dry-run`:
     ```bash
     lean-klone cache list --config lean-klone.toml
     lean-klone cache clean --config lean-klone.toml --expired --dry-run
     lean-klone cache clean --config lean-klone.toml --path /gscratch/scrubbed/$USER/lean-klone/cache/myproj --dry-run
     ```
2. **Packs, layers, containers, and tool bundles:**
   - Republishing a layer under the same name (`FORCE=1`) is safe for later jobs: `/scr` extractions are keyed by the receipt's sha256, so nodes never reuse a stale extraction. Jobs that start while a publish is between `rm .ok` and `mv .ok` fail fast with "missing receipt" rather than using an unverified tar.
   - Before deleting a `toolchain-<V>.tar{,.ok}`, `layers/<name>.tar{,.ok}`, `repos/<pack>.tar{,.ok}`, or `noble-scm.sif`, verify `squeue -u "$USER"` shows no running or pending job referencing that asset (check job names/comments and rendered scripts).
   - Never delete files inside `packs/.staging/` or `.lock` files while a pack/tool builder job is running.
   - Never run `rsync --delete` onto an asset root, project root, or shared root.
3. **Node-local `/scr`:**
   - Ephemeral job scratch (`$work`) is cleaned by each job's `EXIT` trap; Klone's Slurm epilog automatically cleans `/scr/$USER` when your last job leaves a node.

### Lossless archiving for completed directories on persistent GPFS

When retiring finished experiment/run trees on `/gscratch/<account>`:

1. **Check hardlinks first** (if files share inodes with another tree, removing one copy will not reclaim bytes):
   ```bash
   lean-klone archive check-hardlinks /gscratch/amath/$USER/myproj/runs/old-run
   ```
2. **Dry-run, then archive on a compute node** via `archive-tree`:
   ```bash
   lean-klone archive create /gscratch/amath/$USER/myproj/runs/old-run \
       /gscratch/amath/$USER/archive/old-run.tar.zst --dry-run

   lean-klone job render archive-tree --config lean-klone.toml \
       --source-path /gscratch/amath/$USER/myproj/runs/old-run \
       --archive-path /gscratch/amath/$USER/archive/old-run.tar.zst \
       --out archive-old-run.job
   ```
   `lean-klone archive create` never deletes the source by default. Even with `REMOVE_SOURCE=1` / `--remove-source`, deletion happens **only** after verifying matching entry counts, running `tar -df` with exit 0 and 0 diff bytes, and atomically writing the `.sha256` receipt.

---

## 5. Quotas, Inodes, and Per-User Budget Considerations

- **Monitor both bytes and files (inodes):** `hyakstorage --gscratch` reports both. In practice, inode pressure on `/gscratch/amath` often bites before raw bytes because:
  - One unpacked Mathlib/dependency `.lake/` tree ≈ **150,000–240,000 inodes**.
  - One Python virtualenv ≈ **35,000–40,000 inodes** (why `lean-klone` stays strictly stdlib-only).
  - One Lake artifact cache directory ≈ **10,000–80,000+ inodes** (why `lean-klone` keeps caches on `/scr` or explicit `/gscratch/scrubbed`, never silently on `/gscratch/amath`).
  - One packed `.tar` + `.tar.ok` ≈ **2 inodes** regardless of whether it contains 240,000 files.
- **Warning thresholds:** `lean_klone.archive.parse_hyakstorage` flags **>= 85%** utilization as `warning` and **>= 95%** as `critical`. Treat >= 85% group utilization as a stop-and-check signal before writing multi-GB files to `/gscratch/<account>`.
- **Practical per-user hygiene checklist (informal guidance, not enforced policy):**
  - Keep **0** unpacked `.lake/` trees and **0** Python virtualenvs on `/gscratch/amath`.
  - Keep persistent runtime assets on `/gscratch/amath` compact (container + minimal elan + 1–2 active toolchains ≈ 3.4–6.7 GB, <20 inodes).
  - Place multi-GB base layers, repo packs, and cross-job persistent Lake caches under `/gscratch/scrubbed/${USER}/...` (persistent caches with a TTL via `max_age_hours`).
  - Archive finished run directories with many small files into verified `.tar.zst` bundles on a compute node.

---

## 6. Open Decisions (For Lab Discussion)

The items below are intentionally left open rather than hardcoded as policy:

1. **Shared read-only group asset root vs per-user asset roots:** Should the lab maintain a single shared root (e.g. `/gscratch/amath/<lab>/lean-klone`) for deduplicating `noble-scm.sif`, `elan-minimal.tar`, and `toolchain-<V>.tar` across members — and if so, what UNIX group permissions, update cadence, and maintainer responsibilities apply?
2. **Default `asset_root` tier:** Should `DEFAULT_ASSET_ROOT` remain `/gscratch/amath/${USER}/lean-klone` (durable, per-user) or move to `/gscratch/scrubbed/${USER}/lean-klone` (zero group quota impact, subject to 21-day scrub)? (Layers already move to `scratch.scrubbed_root` when it is configured; should `scrubbed_root` get a default?)
3. **Per-user soft budgets & retention windows:** Should the group adopt explicit soft byte/inode targets per member on `/gscratch/amath` and a standard retention window for old Lean toolchain packs and repo packs?
4. **Optional read-only storage audit CLI:** Would a `lean-klone storage status` helper (combining `hyakstorage --gscratch` parsing with a fast top-level inventory of `$LEAN_KLONE_ASSET_ROOT` and managed caches, without recursive GPFS `find`) be worthwhile in a future pass?
