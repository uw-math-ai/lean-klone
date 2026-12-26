# Architecture

`lean-klone` separates trusted kernel verification from untrusted candidate compilation and keeps every Python module small (`<= 650` LoC), stdlib-only, and strictly acyclic.

## Python Package Layout (`src/lean_klone/eval/`)

| Module | Responsibility |
|---|---|
| `types.py` | Immutable verdict and scope dataclasses (`Finding`, `Verdict`, `ScopePlan`) |
| `host_runtime.py` | Stdlib process/cgroup PSS readers, container env scrubbing, Lake root discovery |
| `project.py` | Lake config parsing (`lakefile.toml` / `lakefile.lean`), module DAG & source hashing |
| `runner_common.py` | `RunResult`, `FileLock`, toolchain resolution, verifier source hash/build cache |
| `runner.py` | `LocalEvalRunner` and Apptainer `InboxEvalRunner` (`--isolated` sandbox) |
| `verifier_client.py` | Typed JSON-lines client for persistent `lean-eval-verifier serve` sessions |
| `semantic_compare.py` | Offline export comparison, axiom/shadowing audit, extension allowlists |
| `semantic.py` | `inspect`, `defeq`, and `env-check` orchestration over CLI or persistent RPC |
| `entailment.py` | Strengthening (`T_new → T_old`), alpha-deduplication, and compat-witness resolution |
| `hygiene.py` | `lake lint`, `lake check`, import-clash probe, and static code-quality deltas |
| `leak_check.py` | Source leak audit (`.git`, symlinks, lexical) and split-env kernel leak check |
| `gate.py` | Maintainer API gate (`gate_maintainer`) and `.lake` cache seeding |
| `validate_helpers.py` | Snapshot/config checks, affected-module slices, `compile_module`, trace parsers |
| `validate.py` | Phase A (`validate_candidate`) with persistent verifier session and finding collection |
| `measure_baseline.py` | Full-library baseline measurement, concurrent PSS/cgroup probe, `per-decl` |
| `measure.py` | Phase B (`measure_validated`) paired timings and full-library normalization |
| `evaluate.py` | Top-level `evaluate_improvement` and cross-toolchain `evaluate_port` drivers |
| `bench.py` | Benchmark manifest loader, workspace staging, grading, multi-axis reporting |
| `cli_bench.py` | `bench` and `leak-check` CLI subcommands |
| `cli.py` | Standalone `lean-klone eval` argument parser and entrypoint |

## Compiled Lean 4 Verifier (`src/lean_klone/eval/verifier/`)

A single Lake package (`lean-eval-verifier`) built once per `(lean-toolchain, source-hash)` and cached under `$LEAN_EVAL_VERIFIER_CACHE` (default `~/.cache/lean-eval/verifier`):

- `Main.lean` — dispatches `inspect`, `defeq`, `entail`, `env-check`, `leak`, `per-decl`, and `serve`.
- `Verifier/Common.lean` — shared expression DAG codec, search paths, alpha-normalization, explicit recursive axiom walk, and generated-support restoration.
- `Verifier/Inspect.lean` — `export`, `export_no_replay` (for trusted unmodified baselines), `aliases`, `alias_inventory`, `classify`, `spans`, and `original_component`.
- `Verifier/DefEq.lean` — kernel `Lean.Kernel.check` + `Lean.Kernel.isDefEq` with generated support restored under fresh names.
- `Verifier/Entailment.lean` — core-only (`loadExts := false`) strengthening discharge (`tryStrengthen` tries non-reducing telescopes first, then symmetric reducing telescopes for `@[expose] def` return types, certified via `env.addDeclCore`), alpha-dedup, and compatibility witnesses.
- `Verifier/EnvCheck.lean` — persisted extension diffing via `ShareCommon.shareCommon` + `ptrEq` plus macro/unexpander audit without candidate initialization.
- `Verifier/Leak.lean` — split-environment (`--split`) Pollack-safe elaboration and alpha-equality leak matching.
- `Verifier/PerDecl.lean` — per-command allocation heartbeats and wall/CPU nanoseconds.
- `Verifier/Protocol.lean` + `Verifier/Serve.lean` — persistent JSON-lines RPC worker holding explicit `load_env` / `unload_env` handles so `inspect` → `defeq` → `entail` → `env-check` reuse a single hot environment in one process.

## Trust Boundaries

- **Trusted host / verifier:** reads candidate `.lean` sources only as text, compiles `lean-eval-verifier` against the toolchain's Lean core, and loads candidate `.olean`s with `loadExts := false`.
- **Untrusted candidate execution:** candidate compilation (`compile_module`), `lake lint`, `lake check`, import-clash probes, concurrent `lake build`, and candidate `per-decl` run inside `inbox --isolated` (network-off, read-only host mounts, writable `.lake/` only) when `--inbox ... --isolated` is supplied.
