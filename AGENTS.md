# AGENTS.md — Working on and with `lean-klone`

Instructions for coding agents maintaining this repository or using `lean-klone` on UW Hyak Klone.

## Core invariants (do not break)

1. **Zero third-party runtime dependencies.** `src/lean_klone/` must import only Python >= 3.11 standard library modules so it runs directly under Klone's `/usr/bin/python3.12` without creating large virtualenvs on `/gscratch/amath`.
2. **No hardcoded personal paths or secrets.** Never hardcode `/gscratch/amath/<netid>` in library code or default templates; derive user paths from `$USER` or explicit config (`lean-klone.toml` / `LEAN_KLONE_*` env vars). Never read, print, or commit tokens, SSH keys, or credentials (including inside `[[lake.cache_services]]` or rendered `LAKE_CONFIG` files).
3. **Never weaken `--isolated` container hardening.** Isolated mode must always strip `APPTAINER_*`/`SINGULARITY_*` env vars, use `--containall --cleanenv --no-mount bind-paths,hostfs,home,cwd --net --network none`, mount `$LEAN_HOME` and `.lake/packages` read-only, and never expose `/gscratch`.
4. **Preserve Lake traces and package `.git` in packs.** Pack creation must exclude only `<pack>/.git`, never `--exclude=.git`, and must never strip `*.trace` files.
5. **Process-group cleanup is mandatory.** Any subprocess that may spawn `lake`/`lean`/`apptainer` must start in its own session (`start_new_session=True`) and terminate via `os.killpg(..., SIGKILL)` on timeout or error.
6. **Cross-host deterministic hashing.** Never re-introduce `tar | sha256sum` for content hashes; GNU tar versions differ between workstations (1.35) and Klone (1.30).
7. **Lossless storage discipline.** Archiving never deletes source directories by default. Deletion requires explicit opt-in *after* matching entry counts, `tar -df` returning exit 0 with 0 diff bytes, and a written `.sha256` receipt.
8. **Never `rsync --delete` onto shared Klone roots.** Sync explicit code paths only; other users and active jobs write runs, logs, and caches under shared roots.
9. **Cluster mechanics only.** `src/lean_klone/` is container, toolchain, pack/layer, `/scr` staging, Lake cache, Slurm, locking and archiving infrastructure. Do not add benchmark, carver, grading, checker-orchestration, workload-runner, or Lean-diagnostics policy (the former `tasks`, `workloads`, `derived`, `batch`, `scaffold`, and `diagnostics` modules were deliberately removed in `0369d03`; they live downstream). Keep `RepoPin` minimal (5 core fields + `metadata`).
10. **Engineering standards.** Return typed frozen dataclasses rather than untyped dicts, validate TOML/JSON/CLI inputs strictly upfront (no silent fallbacks or bare `except Exception: pass`), write receipts atomically before any destructive step, and add negative/adversarial tests for every boundary.
11. **Managed cache ownership and locking safety.** Never silently place Lake caches on GPFS (`node` caches stay under `/scr`; GPFS requires explicit `scope = "persistent"` + `path`). Every managed cache carries `.lean-klone-cache.json`; never adopt non-empty unmanaged directories, never delete unmanaged directories or symlinks, and always respect the sibling `flock` lease (`<parent>/.<name>.lock`) so active jobs never have a shared cache deleted out from under them.
12. **Trust boundary.** Trusted `inbox` (used by `build-repo`, `pack-repo`, `build-tool`, repo prepare hooks and `lake update`) has read-write `/gscratch` and network access, so it is only for code the user trusts. Untrusted candidate/AI code runs under `inbox --isolated`; never mount shared `node`/`persistent` Lake caches into isolated runs, and give untrusted checkouts a separate cache `name` or `scope = "ephemeral"`. Never report a proof as checked from an exit code alone.
13. **Never write into the user's checkout by default.** `build-repo` must not run `lake update` or write `lake-manifest.json` back unless the user opts in (`--update`, `--write-manifest`), and must never stage lean-klone `logs/`/`packs/` from a checkout into `/scr`. Keep the prepare-hook contract in `docs/DESIGN.md` §4b (targets via `LEAN_KLONE_BUILD_TARGETS`/`LEAN_KLONE_BUILD_TARGET_FILES`; positional args per `lake.prepare_args`) stable.
14. **Layer identity and completeness.** `base_layer_setup` must require a `<tar>.ok` receipt by default, key `/scr` extractions by receipt sha256, and verify the digest. Anything that publishes a pack or layer must force `LAKE_RESTORE_ARTIFACTS=true`, and pack/layer verification must reject module `*.trace` files without a matching `.olean`.

## Fast Lean iteration tips for agents on Klone

When proving or editing Lean 4 files inside a warm compute-node allocation (on `/scr`), avoid paying ~10–16s of cold `lake build` + container startup on every edit:

1. **Use the persistent LSP check/goal loop (`lean-klone lsp`) instead of repeated `lake build`s.**
   Start one warm `lake serve` daemon inside your allocation and send file checks / tactic-goal queries over its Unix socket (~0.2–1s per edit via Lean 4 incremental elaboration, reusing mapped `.olean`s):
   ```bash
   # Once per warm workspace (backgrounded on the compute node):
   lean-klone lsp serve --project "$WORK" --socket "$WORK/.lean-lsp.sock" --inbox "$LEAN_KLONE_DIR/shell/inbox" &
   # On every edit:
   lean-klone lsp check --socket "$WORK/.lean-lsp.sock" UWCommons/Foo/Bar.lean
   lean-klone lsp goal  --socket "$WORK/.lean-lsp.sock" UWCommons/Foo/Bar.lean 42 4
   # When done:
   lean-klone lsp stop  --socket "$WORK/.lean-lsp.sock"
   ```
   You can also stream newline-delimited JSON or bare paths via `lean-klone lsp loop --project "$WORK" --inbox ...`. Run `lake build` only when you need to emit `.olean` files for downstream imports or run final verification.
2. **Without LSP, cache `lake env` once and invoke `lean File.lean` directly** while iterating on a leaf file. This skips Lake's dependency-graph walk (~6–10s on Mathlib+TauCeti repos) and only runs Lean.
3. **Import specific modules — avoid `import Mathlib` — and start new files with `module`.**
   - `import Mathlib` maps ~40k+ VMAs and adds ~3s to every cold `lean` startup; targeted imports take `<1s`.
   - Lean's `module` system avoids mapping `.olean.private`/`.server`/`.ir` transitively, preventing both multi-minute Lake trace replays and Linux's `vm.max_map_count = 65530` `ENOMEM` ceiling on Klone compute nodes.
4. **Reuse warm `--base-layer` builds and set `lake.config_file`.**
   - For multi-dependency repos like `uw-commons`, configure `lake.config_file = "scripts/lake-cache.toml"` so `LAKE_CONFIG` persists past `prepare_script` into `lake build`.
   - `build-repo --base-layer` skips `prepare_script` automatically when the manifest is satisfied; pass `FORCE_FETCH=1` only if you add a brand-new upstream import missing from the base layer.
   - When building against restored/cached Lake artifacts (e.g. CFSG/TauCeti caches), always pass `lake --old build` so trace hash differences don't trigger upstream recompilation.
5. **Know Klone's node limits (check `lean-klone doctor`).**
   - Compute nodes have `vm.max_map_count = 65530` and hard `ulimit -Hn = 131072` — keep imports modular and raise `ulimit -s` / `ulimit -Sn` up to hard limits for large corpora.
   - Keep checkouts, caches, and unpacked layers on node-local `/scr` (1+ TB NVMe) or `/gscratch/scrubbed`, never on shared `/gscratch/amath`.

## Klone operational rules

- Check live state (`squeue -u "$USER"`, `hyakstorage --gscratch`) before submitting jobs or touching storage.
- Never run `lake build`, `lean`, multi-GB tar extraction, or unbounded `find`/`du` on a `klone-login*` node.
- Always pass Lean declaration names (which may contain `'`, `«»`, etc.) via files, never via `sbatch --export`.
- Remember `sbatch` can time out on the socket yet still submit: check `squeue` for your idempotency comment before retrying.
- Never cancel or modify Slurm jobs you did not submit.

## Testing before committing

Run the full offline test suite (including `shell/env.sh` syntax and functional tests):

```bash
PYTHONPATH=src python3 -m unittest discover -s tests -v
bash -n shell/env.sh shell/inbox
```

Keep tests completely offline (no Klone SSH, no network, no global installs).
