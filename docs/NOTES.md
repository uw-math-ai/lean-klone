# Research Notes: Lessons from `lean-to-carve`, `lean-graph`, and Klone Operations

Captured read-only on 2026-12-19 from `/home/evan/Projects/lean-to-carve/` (`repo` HEAD `17d429d`, `lean-graph` HEAD `4fffac3`, `jixia` HEAD `259e71c`), `/home/evan/lean-klone-agy/notes.md`, and Klone `/gscratch/amath/aurasoph/{AGENTS.md,lean-ops/,lean-archive/,lean-to/,lean-remote/}`.

## Key lessons that directly shaped `lean-klone`

1. **Phase A efficiency breakthroughs (`lean-to` commit `7e84ef1`, `82e7500`):**
   - **Drop `*.setup.json` from overlays:** Lake writes ephemeral `*.setup.json` files embedding temporary `/scr/...` paths. Packs contain none; archiving them bloated task overlays by **100–400×**. Baked into `scratch.is_ephemeral_build_file()` (the former optional `lean_klone.tasks.overlays.save_overlay()` was removed in `0369d03`).
   - **Fast clone (`cp -al` + `--reflink=auto`):** Hardlinking sources & `.lake/packages` while reflinking `.lake/build` & `.lake/config` avoids hardlinking and unlinking 140k+ build artifacts per task. Baked into core `scratch.clone_project()`.
   - **mtime_ns diff fast-path:** Comparing `st_size` + `st_mtime_ns` for files >1 s old skips reading gigabytes of untouched reflinked `.olean` files. Baked into core `scratch.same_file()`.
   - **Lazy streaming JSONL index (`IndexedJsonl`):** Loading Mathlib's 23 GB `plans.jsonl` eagerly caused OOMs (`82e7500`). Building a byte-offset `.index.json` keyed by `(st_size, st_mtime_ns)` keeps memory flat and makes restarts instant. Generalized into core `scratch.IndexedJsonl`.
   - **Per-worker CPU affinity (`taskset -c`):** Partitioning `os.sched_getaffinity(0)` across workers prevents N Lean builds from fighting over all cores. Generalized into core `runtime.partition_cpus()` and `Runner`.
   - **Negative caching of failing modules & `lake setup-file` caching:** Prevents multiple workers from repeating 900 s timeouts on the same failing module. Generalized into core `runtime.ScopedCache`.

2. **Phase B & `lean-graph` / `jixia` integration (`dc8793a`..`17d429d`):**
   - `lean-graph` provides `LGSN` binary `IndexedSnapshot` (`plans.graph.bin`) for zero-`Environment` reverse-dependency queries, avoiding 45 GB full-Mathlib `.olean` loads.
   - `jixia` and `apply` now accept `--setup <setup.json>` (from `lake setup-file`) and typed `-D` flags. Those stay downstream in `lean-graph`, `jixia`, and `lean-to-`, while `lean-klone` stays general and builds/runs them via `build-tool`, `run-batch`, `inbox`, and `ScopedCache`.

3. **GNU `tar` version drift between k17 and Klone (`CURRENT-WORK.md`):**
   - k17 runs GNU `tar 1.35`; Klone runs GNU `tar 1.30`.
   - `env.sh`'s `tool_sha` used `tar --sort=name ... | sha256sum`, which produced *different* 12-character hashes on k17 vs Klone for identical files!
   - `lean_klone.hashing.content_sha` fixes this permanently with pure-Python canonical tree hashing.

4. **Empirical Klone Slurm memory sizing (`sacct` Dec 17–18, jobs `44317509`–`44317517`):**
   - `carve-bm-file` and `carve-fn-def` both hit `OUT_OF_MEMORY` at 128 GB (`MaxRSS` ~134 GB).
   - `carve-ml-thm` completed in 10h01m (16 CPUs, 256 GB req, MaxRSS ~87 GB); `carve-ml-def` completed in 6h00m (16 CPUs, 224 GB req, MaxRSS ~102 GB); `carve-ml-file` ran with 16 CPUs / 320 GB req.
   - `lean-klone`'s default `medium` (192 GB) and `mathlib` (320 GB) Slurm profiles reflect these real measurements.

5. **Inode & storage crisis lessons (`INODE-PLAN.md`, `ARCHIVE-LOG.md`):**
   - `/gscratch/amath` sat at 97% bytes (14.85 / 15.36 TB) and 86% inodes (12.93M / 15M).
   - Unpacked Python venvs (`lean-refactor-training/venv`: 38,093 files; `reprover-eval/pylib`: 34,569 files) were among the worst inode offenders → motivates **zero-dependency Python stdlib** in `lean-klone`.
   - The P0/P1/P2 lossless archive pass (`tar -I "zstd -T8 -3"` + entry-count check + `tar -I zstd -df` + `sha256sum`) reclaimed **126 GB and 184,313 files** safely with 0 diff bytes → codified directly in `lean_klone.archive` and the `archive-tree` job template.
   - `lean-remote/packs/elan.tar` is 38 GB only because it accrued historical toolchains; `lean-klone` decouples runtime from `elan` completely and uses a slim `elan-minimal.tar` only for pack builders.

6. **Container & correctness pitfalls (`HANDOFF.md`, `README.txt`, `SPEC.md`):**
   - `warn.sorry = false` breaks warning-based sorry checks; `check-solution` exits 0 on rejection and reports verdicts in JSON → verdicts must be parsed from JSON explicitly (the former `lean_klone.tasks.parse_verdict_json` now lives downstream).
   - `sbatch --export` breaks on quoted Lean names (`rcarleson'_restrict`) and `sbatch` can time out at the socket yet still submit → `slurm.py` guards against unsafe `--export` chars and embeds `--comment` idempotency tokens.
   - `toolchain_setup` must match `Lean (version ${V#v},` exactly (a substring test accepts `4.36.0-rc1` for `4.36.0`).
   - Hardlinks between `runs/*/tasks` and `drop/v2` (and across `runs/mathlib4/plans/*`) require `st_nlink` awareness before archiving or deleting originals.
