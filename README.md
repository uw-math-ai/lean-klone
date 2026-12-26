# `lean-klone`

Zero-dependency Lean 4 execution, staging, and shared compute-node compile/LSP infrastructure for [UW Math AI Lab](https://github.com/uw-math-ai) repositories on UW Hyak **Klone**.

`lean-klone` stays intentionally focused on **cluster and storage mechanics** — Apptainer containers (`inbox` / `inbox --isolated`), elan-free toolchain packs, node-local `/scr` staging, shared prebuilt dependency base layers, Slurm templates, cross-host content hashing, policy-free soundness primitives, and the shared compute-node compile & incremental LSP server. Downstream repositories (`uw-commons`, `lean-graph`, `jixia`) own their own Lean semantics, checkers, and build scripts.

## Why this exists

- **Old host glibc (2.28):** Modern Lean toolchains run inside an Apptainer container (`noble-scm.sif`), with an `--isolated` mode (no network, no `/gscratch`, read-only `.lake/packages`) for untrusted code.
- **GPFS vs node-local `/scr`:** Reading `.olean` and `.trace` files off `/gscratch` is slow and burns shared inode quotas; staging immutable tar packs/layers and active workspaces onto `/scr/$USER` keeps compiles NVMe-fast.
- **Shared dependency base layers & incremental LSP:** Large multi-dependency repos (`uw-commons`, `CFSG`, `Stacks`) mount immutable `.lake/packages` read-only across concurrent workspaces, reflink `.lake/build`, and serve warm `lake --old serve` LSP sessions over a `0700` compute-node Unix socket.
- **Zero-dependency Python:** Uses Python >= 3.11 stdlib only, running directly under Klone's `/usr/bin/python3.12` without a virtualenv.

## Quickstart

- **Architecture & design principles:** [ARCHITECTURE.md](ARCHITECTURE.md)
- **Coding-agent & maintainer rules:** [AGENTS.md](AGENTS.md)
- **First time on Klone:** [docs/BOOTSTRAP.md](docs/BOOTSTRAP.md)
- **Shared compile server & live PI stress-test report:** [docs/SERVER.md](docs/SERVER.md) · [docs/CFSG-STRESS-TEST.md](docs/CFSG-STRESS-TEST.md)

```bash
# Run directly from a checkout (no virtualenv needed)
PYTHONPATH=src python3 -m lean_klone --help

# Or install editable locally
pip install -e .
lean-klone --help
```

### 1. Shared compute-node compile & incremental LSP server

Reserve one Klone compute node and serve multiple concurrent agents/worktrees over a `0700` Unix socket (see [docs/SERVER.md](docs/SERVER.md)):

```bash
# Render a compile-server Slurm job against a base layer (add --ckpt --pointer-file for rollover)
lean-klone job render compile-server --config examples/uw-commons.toml \
    --profile build --toolchain v4.36.0 --base-layer uw-commons-v4360 \
    --out compile-server.job

# Optional: run a local rollover proxy watching a shared pointer file across Slurm requeues
lean-klone server proxy \
    --pointer-file /gscratch/amath/$USER/lean-klone-projects/uw-commons/active-server.json \
    --listen-socket /tmp/lk-klone.sock --ssh-target klone

# Inspect node & Slurm capacity before scaling out
lean-klone server advise --project /path/to/uw-commons

# From an agent/dev checkout (against a proxy, SSH-forwarded port, or node-local socket):
export LEAN_KLONE_SOCKET=/tmp/lk-klone.sock
lean-klone work health
lean-klone work layers
lean-klone work status

# Stateless single-file check & goal against a warm base layer (no workspace sync)
lean-klone work check --base-layer uw-commons-v4360 --stdin --json < Scratch.lean
lean-klone work goal  --base-layer uw-commons-v4360 --stdin 12 < Scratch.lean

# Project workspace checks, goals (line-only before/after or line:col), builds, and kernel axioms
lean-klone work analyze UWCommons/KleeMinty/DeformedCube.lean
lean-klone work check   UWCommons/KleeMinty/DeformedCube.lean
lean-klone work goal    UWCommons/KleeMinty/DeformedCube.lean 35        # goals before & after line 35
lean-klone work goal    UWCommons/KleeMinty/DeformedCube.lean 35:3      # goal at line 35, col 3
lean-klone work build   UWCommons/KleeMinty/DeformedCube.lean
lean-klone work axioms  UWCommons/KleeMinty/DeformedCube.lean MyNamespace.myTheorem

# Immutable promoted layers, durable export, and cleanup
lean-klone work promote-layer --name my-warm-layer
lean-klone work export-layer my-warm-layer
lean-klone work delete-layer my-warm-layer
lean-klone work ensure-env --toolchain v4.36.0 --manifest lake-manifest.json
lean-klone work clean
```

### 2. Packs, base layers, hashing, and cluster hygiene

```bash
lean-klone doctor --config examples/lean-klone.toml
lean-klone hash /path/to/lean-project
lean-klone job render pack-toolchain --config examples/lean-klone.toml --toolchain v4.37.0-rc1
lean-klone job render pack-repo --config examples/lean-klone.toml --repo brouwer
lean-klone pack verify /gscratch/amath/$USER/lean-klone/packs/repos/brouwer-7ad618b.tar
lean-klone pack normalize /gscratch/amath/$USER/lean-klone/packs/repos/brouwer-7ad618b.tar --dry-run
lean-klone layer verify /gscratch/scrubbed/$USER/lean-klone/packs/layers/uw-commons-v4360.tar
# On a compute node, after base_layer_setup extracted it to /scr/$USER/lean-klone/layers/<name>-<sha12>:
lean-klone layer compose "$LEAN_KLONE_BASE_LAYER" ./uw-commons-pr /scr/$USER/work/ws --exclude logs
```

## Layout

- `shell/env.sh`, `shell/inbox` — Apptainer `inbox` / `inbox --isolated`, `sif_setup`, `toolchain_setup`, `base_layer_setup`, `elan_setup`
- `src/lean_klone/validation.py`, `hashing.py` — strict input/path/toolchain/GPFS validation and cross-host deterministic hashing
- `src/lean_klone/scratch.py`, `runtime.py`, `config.py` — CoW/atomic `/scr` ops, `.server.lock` dead-server sweeper, process-group-safe `Runner`, cgroup/PSS/VMA probes, TOML config
- `src/lean_klone/packs/` — modular pack & layer subsystem:
  - `models.py` — `RepoPin`, `PackReceipt`, `BaseLayerReceipt`, `lake-manifest.json` pin parsing
  - `verify.py` — relocatability trace scanner and structural pack/layer tar verifiers
  - `compose.py` — node-local staging trees, thin workspace composition, `srcDir` resolution, portable `.tar`/`.tar.zst` extraction
  - `normalize.py` — relocatable pack normalizer (strips `*.setup.json`, relativizes/strips non-relocatable `.trace` paths)
  - `export.py` — durable promoted-layer export (`export_promoted_layer_archive`), symlink sanitization, and startup receipt discovery
- `src/lean_klone/lsp.py`, `lsp_pool.py` — persistent single-workspace `lake --old serve` JSON-RPC session (ranged `didChange`, line-only `goal_for_line`) and refcounted workspace LRU `_LspPool`
- `src/lean_klone/blobs.py`, `store.py`, `custodian.py`, `metrics.py` — `BlobStore` (pinning + TTL/size pruning), `TraceRecorder`, `ApiError`, typed trust layers (`TrustedBaseLayer`, `UntrustedDerivedLayer`, `LazyLayerSpec`), `UpstreamMaterializer`, `WorkspaceCustodian`, `_BuildScheduler`, `_CheckGate`, and rotating JSONL `MetricsHeartbeatWriter`
- `src/lean_klone/env_provisioner.py`, `layer_manager.py`, `workspace_sync.py`, `ephemeral.py`, `build_runner.py`, `soundness.py` — cold environment provisioning, layer registry/lazy mounting/promotion/GC, full & delta workspace sync + DAG analysis, pooled stateless ephemeral checks/goals, async isolated build execution, reverse-import closure invalidation, and policy-free `Lean.collectAxioms` inspection
- `src/lean_klone/server.py`, `http_api.py`, `proxy.py` — `CompileServerEngine` state machine, Unix-socket HTTP/1.1 transport & `.ready.json`/pointer lifecycle, and `RolloverProxyServer`
- `src/lean_klone/client.py`, `work_client.py` — delta/chunked `CompileServerClient` and ergonomic auto-discovering `WorkClient`
- `src/lean_klone/slurm.py`, `cli.py`, `cli_work.py` — Slurm job templates (`compile-server`, `pack-toolchain`, `pack-repo`), live capacity advisor, and unified `lean-klone` / `lean-klone work` CLI
- `scripts/emulate_agents.py`, `scripts/replay_trace.py` — multi-agent load emulator and deterministic JSONL trace replayer

## Tests

```bash
PYTHONPATH=src python3 -m unittest discover -s tests
bash -n shell/env.sh shell/inbox
```
