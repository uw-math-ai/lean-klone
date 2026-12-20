# Contributing to `lean-klone`

## Design ethos

`lean-klone` is shared infrastructure for the UW Math AI Lab (`uw-math-ai`). Changes should keep **the fast, safe Klone path the easy path** while avoiding project-specific policy.

- **Belongs here:** Klone container/toolchain runtimes, immutable pack/layer & receipt contracts, node-local `/scr` staging & cloning primitives, Lake cache lifecycle & cache-service wiring, Slurm templates & resource sizing, advisory locks, lossless verified archiving.
- **Stays in downstream projects:** dataset schemas, theorem/definition carving logic (`lean-to-`), dependency graph internals (`lean-graph`), benchmark/agent prompts (`LeanRefactor`), grading/overlay/FileSet utilities, trusted-checker orchestration, Lean diagnostic parsing, and new-repo scaffolding (all removed from this repo in `0369d03`).

## Local development

Python >= 3.11 is required. No external packages are needed to run the CLI or tests.

```bash
# Run unit tests
PYTHONPATH=src python3 -m unittest discover -s tests -v

# Check shell runtime syntax
bash -n shell/env.sh shell/inbox

# Run CLI from checkout
PYTHONPATH=src python3 -m lean_klone --help
```

## Adding or modifying modules

1. Keep modules small, typed, and stdlib-only: return typed frozen dataclasses rather than untyped dicts, validate TOML/JSON/CLI inputs strictly upfront (no silent fallbacks or bare `except Exception: pass`), and write receipts atomically before any destructive step.
2. Any change to container flags, pack verification rules, or overlay/archive safety checks must include regression unit tests covering both the happy path and the failure/rejection case.
3. Update `docs/DESIGN.md` if you change an on-disk schema (receipts, config keys, lock paths, Slurm job contract, prepare-hook contract), and keep README commands renderable: `tests/test_isolation.py` renders every `lean-klone job render` command in `README.md`.
4. Never commit real cluster logs, secrets, tokens, or multi-MB binaries.
