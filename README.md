# `lean-klone`

Zero-dependency Lean 4 execution, staging, and shared compute-node compile/LSP infrastructure for [UW Math AI Lab](https://github.com/uw-math-ai) repositories on UW Hyak **Klone**.

`lean-klone` stays intentionally focused on **cluster and storage mechanics** — Apptainer containers (`inbox` / `inbox --isolated`), elan-free toolchain packs, node-local `/scr` staging, shared prebuilt dependency base layers, Slurm templates, cross-host content hashing, and the shared compute-node compile & incremental LSP server. Downstream repositories (`uw-commons`, `lean-graph`, `jixia`) own their own Lean semantics, checkers, and build scripts.

## Why this exists

- **Old host glibc (2.28):** Modern Lean toolchains run inside an Apptainer container (`noble-scm.sif`), with an `--isolated` mode (no network, no `/gscratch`, read-only `.lake/packages`) for untrusted code.
- **GPFS vs node-local `/scr`:** Reading `.olean` and `.trace` files off `/gscratch` is slow and burns shared inode quotas; staging immutable tar packs/layers and active workspaces onto `/scr/$USER` keeps compiles NVMe-fast.
- **Shared dependency base layers & incremental LSP:** Large multi-dependency repos (`uw-commons`, `CFSG`, `Stacks`) mount immutable `.lake/packages` read-only across concurrent workspaces, reflink `.lake/build`, and serve warm `lake --old serve` LSP sessions over a `0700` compute-node Unix socket.
- **Zero-dependency Python:** Uses Python >= 3.11 stdlib only, running directly under Klone's `/usr/bin/python3.12` without a virtualenv.

## Quickstart

- **Architecture & design principles:** [ARCHITECTURE.md](ARCHITECTURE.md)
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

Reserve one interactive Klone compute node and serve multiple concurrent agents/worktrees over a `0700` Unix socket (see [docs/SERVER.md](docs/SERVER.md)):

```bash
# Render a compile-server Slurm job against a base layer
lean-klone job render compile-server --config examples/uw-commons.toml \
    --profile build --toolchain v4.36.0 --base-layer uw-commons-v4360 \
    --out compile-server.job

# Inspect node & Slurm capacity before scaling out
lean-klone server advise --project /path/to/uw-commons

# From an agent/dev checkout (with SSH-forwarded or node-local socket):
export LEAN_KLONE_SOCKET=/tmp/lk-klone.sock
lean-klone work health
lean-klone work layers
lean-klone work status
lean-klone work analyze UWCommons/KleeMinty/DeformedCube.lean
lean-klone work check UWCommons/KleeMinty/DeformedCube.lean
lean-klone work goal  UWCommons/KleeMinty/DeformedCube.lean 35:3
lean-klone work build UWCommons/KleeMinty/DeformedCube.lean
lean-klone work promote-layer --name my-warm-layer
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
lean-klone layer verify /gscratch/scrubbed/$USER/lean-klone/packs/layers/uw-commons-v4360.tar
# On a compute node, after base_layer_setup extracted it to /scr/$USER/lean-klone/layers/<name>-<sha12>:
lean-klone layer compose "$LEAN_KLONE_BASE_LAYER" ./uw-commons-pr /scr/$USER/work/ws --exclude logs
```

## Layout

- `shell/env.sh`, `shell/inbox` — Apptainer `inbox` / `inbox --isolated`, `sif_setup`, `toolchain_setup`, `base_layer_setup`, `elan_setup`
- `src/lean_klone/validation.py`, `hashing.py` — strict input/path/toolchain/GPFS validation and cross-host deterministic hashing
- `src/lean_klone/scratch.py`, `runtime.py`, `config.py` — CoW/atomic `/scr` ops, process-group-safe `Runner`, cgroup/PSS/VMA probes, TOML config
- `src/lean_klone/packs.py` — repo packs, base dependency layers, thin workspace composition, `srcDir` resolution, and portable archive extraction
- `src/lean_klone/lsp.py` — persistent single-workspace `lake --old serve` JSON-RPC session
- `src/lean_klone/store.py`, `custodian.py` — typed trust layers, `BlobStore`, `UpstreamMaterializer`, `WorkspaceCustodian`, `_BuildScheduler`, `_LspPool`
- `src/lean_klone/server.py`, `http_api.py`, `client.py` — shared compute-node compile server, Unix-socket HTTP transport, and delta/chunked `CompileServerClient` / `WorkClient`
- `src/lean_klone/slurm.py`, `cli.py` — Slurm job templates (`compile-server`, `pack-toolchain`, `pack-repo`), live capacity advisor, and unified `lean-klone` CLI
- `scripts/emulate_agents.py`, `scripts/replay_trace.py` — multi-agent load emulator and deterministic JSONL trace replayer

## Tests

```bash
PYTHONPATH=src python3 -m unittest discover -s tests
bash -n shell/env.sh shell/inbox
```
