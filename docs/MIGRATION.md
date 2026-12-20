# Adoption & Migration Guide

This guide outlines incremental adoption paths for both **existing lab projects** (`lean-to-`, `lean-remote`, `lean-graph`) and **new standalone Lean 4 libraries/tools** on Hyak Klone.

## First run

Use a personal checkout from GitHub for the Python CLI and shell scripts. Follow
[Bootstrap on Klone](BOOTSTRAP.md) to create your own runtime assets. Keep
project data in its existing location. In older configs replace the former
lab store setting with `[lab]` key `asset_root` or omit it for the default.
Remove stale `container_image` and `elan_pack` overrides and render jobs again
from the checkout. Record the Git revision used for reproducible runs.

## Path A — Brand-new or standalone Lean 4 libraries & tools (e.g. Tau Ceti downstream projects, `lean-graph`, `jixia`)

For a **brand-new** Lean 4 repository, create it with upstream tooling (`lake new` / `lake init`, run via `inbox` on a compute node), then follow [Bootstrap on Klone](BOOTSTRAP.md) for `pack-toolchain` and use `lean-klone job render build-repo --project-dir <checkout>` (see the README and `examples/uw-commons.toml`). The former `lean-klone new` scaffolder was removed in `0369d03`.

For an **existing** standalone library with small or no Mathlib dependencies (no repo packs needed):

1. Copy `examples/standalone-lib.toml`, set `project.name` and `project.root` to a lean-klone working directory **outside your git checkout** (e.g. `/gscratch/amath/${USER}/lean-klone-projects/<project>`), so logs and packs are never staged into builds.
2. Run `PYTHONPATH=/path/to/lean-klone/src python3.12 -m lean_klone doctor --config lean-klone.toml`.
3. Render a pack-free batch job that stages your checkout onto node-local `/scr` and runs `lake build` / `lake test` inside Apptainer:
   ```bash
   PYTHONPATH=/path/to/lean-klone/src python3.12 -m lean_klone job render run-batch \
       --config lean-klone.toml --profile ci --toolchain v4.37.0-rc1 \
       --project-dir /gscratch/amath/$USER/lean-graph \
       --command 'inbox "$LEAN_KLONE_PROJECT" lake build && inbox "$LEAN_KLONE_PROJECT" lake test'
   ```
4. To publish reusable compiled binaries (e.g., `lean-graph` executables) for other jobs, use `lean-klone job render build-tool --tool-name lean-graph --toolchain v4.37.0-rc1 --tool-source ...`.
5. If you later want a pinned immutable repo pack for a standalone library, add a minimal 5-field entry (`id`, `pack`, `url`, `commit`, `lean_toolchain` — no `mathlib_rev`) to `repos.json` and render `pack-repo`.

## Path B — Adopting `lean-klone` in `uw-math-ai/lean-to-`

`lean-to-` can adopt core `lean_klone` in low-risk, reversible steps. (The optional `lean_klone.tasks` grading/overlay layer and `lean_klone.diagnostics` were removed from this repository in `0369d03`; those primitives stay in `lean-to-`.)

1. **Configuration & container decoupling (first win):**
   - Add a `lean-klone.toml` with `project.root = "/gscratch/amath/${USER}/lean-to"`.
   - Replace `klone/lib/env.sh` + `klone/bin/inbox` with `lean-klone/shell/env.sh` + `shell/inbox`.
   - This decouples `lean-to` from `lean-remote` (unblocking P3 archival of the 151 GB `lean-remote` tree).
2. **Replace duplicated Python primitives in `klone/bin/pipeline.py` & `fileset.py`:**
   - Core primitives: replace `Runner`, `set_worker_cpus`, `clone`, `publish_file`, `publish_task`, `lean_path`, `version_tag`, and `shard` with `lean_klone.{runtime,scratch,validation,slurm}`. Keep `parse_diagnostics` in `lean-to-`.
   - Replace `scan_plans` + `load_plan_ref` in `make_tasks.py` with `lean_klone.scratch.IndexedJsonl`.
   - Task/grading primitives (`save_overlay`, `restore_overlay`, `load_file_set`, `apply_file_set`, `audit_build_artifacts`, `forget_module`, `solution_result`, `snapshot_build`) remain project-specific in `lean-to-`.
   - Keep `lean-to`-specific carving logic (`CarveCorpus`, `make_tasks.py` repair/gate orchestration, `recipe.py`, `drop.py`, `LGSN` snapshot handling) inside `lean-to-`.
   - Existing `klone/repos.json` entries (`scopes`, `exclude_modules`, `mathlib_rev`, etc.) and `.tar.ok` receipts load directly via `lean_klone.packs` with extra fields preserved in `metadata`.
3. **Cross-host `tool_sha` transition (planned cutover):**
   - Switching from `tar | sha256sum` to `lean_klone.hashing.content_sha` / `layered_content_sha` changes the 12-char hash string.
   - Perform the cutover at the next planned tool rebuild: build toolchains under the new `content_sha` and hard-link unchanged plans (`cp -al runs/<repo>/plans/<old> runs/<repo>/plans/<new>`) if planner semantics did not change.
4. **Add per-repo writer locking:**
   - Wrap `plan.job` and `carve.job` plan generation in `lean_klone.locks.repo_writer_lock(cfg.lock_dir, repo)`.

## Path C — Retiring `lean-remote` (P3) & modernizing remote workers

`lean-remote` (151 GB) is currently retained only because `lean-to` references `containers/noble-scm.sif` and `packs/elan.tar`.

1. Once `lean-to` uses your `noble-scm.sif` and `elan-minimal.tar`, smoke-test `pack-toolchain` and a small `carve` job.
2. If any project still needs a held-node interactive `lake` worker, render one via:
   ```bash
   lean-klone job render remote-worker --config lean-klone.toml --toolchain v4.37.0-rc1 --pack-name brouwer-7ad618b
   ```
3. Archive `lean-remote/` losslessly with `lean-klone job render archive-tree` (`tar.zst` + entry count + `tar -df` + `.sha256`) before retiring unpacked files.
