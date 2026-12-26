# AGENTS.md — Working on and with `lean-klone`

Instructions for coding agents maintaining `lean-klone` or using it to check and build Lean 4 repositories (such as `uw-commons`) on UW Hyak Klone.

## Core invariants (do not break)

1. **Zero third-party runtime dependencies.** `src/lean_klone/` must import only Python >= 3.11 standard library modules so it runs directly under Klone's `/usr/bin/python3.12` without virtualenvs on `/gscratch/amath`. Enforced by `tests/test_boundaries.py`.
2. **Module size & acyclic architecture boundaries.** Every `.py` file under `src/lean_klone/` must stay **<= 1,100 lines** (`MAX_MODULE_LINES = 1100` in `tests/test_boundaries.py`), keep imports strictly acyclic bottom-up (see [ARCHITECTURE.md](ARCHITECTURE.md) §4), and never import any `lean_klone.tasks` layer.
3. **No hardcoded personal paths or secrets.** Never hardcode `/gscratch/amath/<netid>` in library code or default templates; derive user paths from `$USER` or explicit config (`lean-klone.toml` / `LEAN_KLONE_*` env vars). Never read, print, or commit tokens, SSH keys, or credentials.
4. **Never weaken `--isolated` container hardening.** Isolated mode must always strip `APPTAINER_*`/`SINGULARITY_*` env vars, use `--containall --cleanenv --no-mount bind-paths,hostfs,home,cwd --net --network none`, mount `$LEAN_HOME` and `.lake/packages` read-only, disable Lake cache lookup (`LAKE_NO_CACHE=1`, `LAKE_ARTIFACT_CACHE=false`), and never expose `/gscratch`.
5. **Preserve Lake traces and package `.git` in packs.** Pack creation must exclude only `<pack>/.git` (and ephemeral `*.setup.json`), never `--exclude=.git`, and must never strip valid relocatable `*.trace` files.
6. **Process-group cleanup is mandatory.** Any subprocess that may spawn `lake`/`lean`/`apptainer` must start in its own session (`start_new_session=True`) and terminate via `os.killpg(..., SIGKILL)` on timeout, cancel, or error.
7. **Cross-host deterministic hashing.** Never re-introduce `tar | sha256sum` for content hashes; GNU tar versions differ between workstations (1.35) and Klone (1.30).
8. **Never `rsync --delete` onto shared Klone roots.** Sync explicit code paths only; other users and active jobs write runs, logs, and caches under shared roots.
9. **Cluster mechanics only (policy-free).** `src/lean_klone/` is container, toolchain, pack/layer, `/scr` staging, Slurm, and compile/LSP server infrastructure. Do not add benchmark, grading, or `sorry`/axiom-policy decisions (`work axioms` returns raw `Lean.collectAxioms` facts only; policy lives downstream). Keep `RepoPin` minimal (5 core fields + `metadata`).
10. **Engineering standards.** Return typed frozen dataclasses rather than untyped dicts, validate TOML/JSON/CLI inputs strictly upfront (no silent fallbacks or bare `except Exception: pass`), write receipts/pointers atomically before any destructive step, and add negative/adversarial tests for every boundary.
11. **Trust boundary.** Trusted `inbox` (used by `pack-repo`, `ensure-env`, and `UpstreamMaterializer`) has read-write `/gscratch` and network access and must **never** receive agent `.lean` files, untrusted `lakefile.lean`, or `UntrustedDerivedLayer` inputs. Untrusted candidate/AI code runs exclusively under `inbox --isolated`. Never report a proof as checked from an exit code alone.
12. **Layer identity, immutability, and completeness.** `base_layer_setup` requires a `<tar>.ok` receipt by default, keys `/scr` extractions by receipt sha256, and verifies the digest. Promoted layers are strictly immutable (`409 layer_already_exists` on reuse; `.lake/config` preserved; `.lake/packages` symlinked to shared packages). Anything publishing a pack or layer forces `LAKE_RESTORE_ARTIFACTS=true`, and verification rejects module `*.trace` files without matching `.olean`s.

## Module map (`src/lean_klone/`)

- **Primitives & host runtime:** `validation.py`, `hashing.py`, `scratch.py` (CoW ops + `.server.lock` dead-server sweeper), `runtime.py` (`Runner`, cgroup/PSS/VMA probes), `config.py`
- **Packs & layers (`packs/`):** `packs/models.py`, `packs/verify.py`, `packs/compose.py`, `packs/normalize.py`, `packs/export.py`
- **LSP & pooling:** `lsp.py` (`LeanLspSession`, ranged `didChange`, `goal_for_line`), `lsp_pool.py` (`_LspPool`)
- **Storage, custodian & metrics:** `blobs.py` (`BlobStore`, `TraceRecorder`, `ApiError`), `store.py` (typed trust layers, `UpstreamMaterializer`), `custodian.py` (`WorkspaceCustodian`, `_BuildScheduler`, `_CheckGate`), `metrics.py` (`MetricsHeartbeatWriter`)
- **Server collaborators & engine:** `env_provisioner.py`, `layer_manager.py`, `workspace_sync.py`, `ephemeral.py`, `build_runner.py`, `soundness.py`, `server.py` (`CompileServerEngine`), `http_api.py` (`CompileHttpServer`), `proxy.py` (`RolloverProxyServer`)
- **Client, Slurm & CLI:** `client.py` (`CompileServerClient`), `work_client.py` (`WorkClient`), `slurm.py`, `cli.py`, `cli_work.py`

## Agent CLI workflow (`lean-klone work` & `lean-klone server proxy`)

Point at a running compute-node compile server (either via `LEAN_KLONE_SOCKET` or `LEAN_KLONE_URL`; never run `lake build` or `lean` on `klone-login*`):

```bash
export LEAN_KLONE_SOCKET=/tmp/lk-klone.sock   # or LEAN_KLONE_URL=http://127.0.0.1:8740

# 1. Stateless single-file check / goal against a warm base layer (zero workspace sync)
lean-klone work check --base-layer uw-commons-v4360 --stdin --json < Scratch.lean
lean-klone work goal  --base-layer uw-commons-v4360 --stdin 12 < Scratch.lean

# 2. Multi-file project iteration (auto-detects project root, toolchain, layer, and workspace ID)
lean-klone work status
lean-klone work check UWCommons/Foo/Bar.lean --json
lean-klone work goal  UWCommons/Foo/Bar.lean 42       # goals before & after line 42
lean-klone work goal  UWCommons/Foo/Bar.lean 42:4     # goal at 1-indexed line 42, col 4

# 3. Isolated Lake builds (use --invalidate-dependents-of when changing shared definitions)
lean-klone work build UWCommons/Foo/Bar.lean
lean-klone work build --invalidate-dependents-of UWCommons/Foo/Defs.lean

# 4. Policy-free kernel axiom inspection (reads prebuilt .olean via Lean.collectAxioms)
lean-klone work axioms UWCommons/Foo/Bar.lean Foo.my_theorem --json

# 5. Snapshot a warm workspace into an immutable layer, export durably, or clean up
lean-klone work promote-layer --name my-warm-layer --export
lean-klone work export-layer my-warm-layer
lean-klone work delete-layer my-warm-layer
lean-klone work close    # or `lean-klone work clean`
```

For preemption-resilient multi-hour sessions on `--ckpt`, start a local rollover proxy watching the server's `--pointer-file`:

```bash
lean-klone server proxy --pointer-file /gscratch/amath/$USER/active-server.json \
    --listen-socket /tmp/lk-klone.sock --ssh-target klone
```

*(Prefer `--listen-socket` over `--listen-port` on shared login nodes; `server proxy` refuses loopback TCP on login nodes unless `--allow-login-tcp` is explicitly passed.)*

## Fast Lean iteration tips on Klone

1. **Prefer `work check` / `work goal` over repeated `work build`s.** Warm `lake --old serve` sessions reuse mapped `.olean`s and send line-aligned ranged `didChange` edits so unchanged `import` headers stay cached (~0.2–1 s per edit). Run `work build` only when emitting `.olean`s for downstream imports or before `work axioms`.
2. **Import specific modules — avoid `import Mathlib` — and start new files with `module`.**
   - `import Mathlib` maps ~40k+ VMAs and adds ~3 s to cold startup; targeted imports take `<1 s`.
   - Lean's `module` system avoids mapping `.olean.private`/`.server`/`.ir` transitively, staying below Klone's `vm.max_map_count = 65530` `ENOMEM` ceiling.
3. **Keep `lake --old build` on cached layers** (the default in `work build`; pass `--no-old` only when intentionally rebuilding upstream traces).
4. **Know Klone's node limits (check `lean-klone doctor`).** Keep checkouts, unpacked layers, traces, and metrics on node-local `/scr` (1+ TB NVMe) or `/gscratch/scrubbed`, never on shared `/gscratch/amath`.

## Klone operational rules

- Check live state (`squeue -u "$USER"`, `hyakstorage --gscratch`, `lean-klone server advise`) before submitting jobs or touching storage.
- Never run `lake build`, `lean`, multi-GB tar extraction, or unbounded `find`/`du` on a `klone-login*` node.
- Always pass Lean declaration names (which may contain `'`, `«»`, etc.) via files or JSON bodies, never via `sbatch --export`.
- Remember `sbatch` can time out on the socket yet still submit: check `squeue` for your idempotency comment before retrying.
- Never cancel or modify Slurm jobs you did not submit.

## Testing before committing

Run the full offline test suite (including boundary checks and shell syntax checks):

```bash
PYTHONPATH=src:. python3 -m unittest tests/test_boundaries.py
PYTHONPATH=src python3 -m unittest discover -s tests -v
bash -n shell/env.sh shell/inbox
```

Keep tests completely offline (no Klone SSH, no network, no global installs).
