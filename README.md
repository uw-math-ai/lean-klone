# `lean-klone`

Zero-dependency Lean 4 execution, staging, and cluster infrastructure for
[UW Math AI Lab](https://github.com/uw-math-ai) repositories on UW Hyak **Klone**.

## Goals

- Keep all toolchains, packs, layers, and active workspaces on node-local `/scr`.
- Keep `lean-klone` restricted to Python >= 3.11 standard library modules so it runs
  directly with Klone's `/usr/bin/python3.12`.
- Keep untrusted Lean work isolated inside Apptainer (`inbox --isolated`) with no
  network, no `/gscratch`, and read-only dependency packages.
- Use deterministic content hashing that agrees across workstations and Klone.

## Layout

- `shell/env.sh`, `shell/inbox` — Apptainer `inbox` / `inbox --isolated` and setup helpers.
- `src/lean_klone/` — validation, hashing, config, scratch/runtime, packs, LSP, server,
  client, Slurm templates, and CLI modules.
- `tests/` — offline unit and boundary tests.
- `docs/` — design, storage, bootstrap, and migration documentation.

## Tests

```bash
PYTHONPATH=src python3 -m unittest discover -s tests
bash -n shell/env.sh shell/inbox
```
