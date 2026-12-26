# Library Evaluation (`lean-klone eval`)

`lean_klone.eval` provides deterministic verification and measurement tools for Lean 4 library maintenance tasks: open-ended library improvement, compile-time speedup, version porting, and maintainer API gating ahead of theorem proving.

It is a standalone package with **zero third-party Python dependencies** (Python 3.11+ standard library only) and a single compiled Lean 4 verifier (`lean-eval-verifier`).

## Design Rules

1. **Candidate code is data during verification.** All trusted verification subcommands (`inspect`, `defeq`, `entail`, `env-check`, `leak`, `serve`) import only Lean core and load candidate `.olean` files at runtime with `loadExts := false`, so candidate macros, elaborators, and initializers never run inside the verifier.
2. **One compiled Lean verifier per toolchain with persistent RPC.** [`src/lean_klone/eval/verifier/`](file:///home/agent/Projects/uw-math-ai/lean-klone/src/lean_klone/eval/verifier/) is a single Lake package (`lean-eval-verifier`) sharing `Verifier.Common` (expression DAG codec, search paths, alpha-normalization, explicit recursive axiom walk, and generated-support restoration) plus a persistent JSON-lines server (`Verifier/Serve.lean`) that keeps loaded environments hot across `inspect` → `defeq` → `entail` → `env-check`. It is compiled once per `(lean-toolchain, source-hash)` and cached under `$LEAN_EVAL_VERIFIER_CACHE` (default `~/.cache/lean-eval/verifier`).
3. **Strict two-phase `Validate → Measure` pipeline with Applicative finding collection.**
   - Phase A (`validate.py`) runs every validity gate — source/config policy, hidden-set lexical audit, isolated candidate build, kernel inspection + `DefEq` + optional `Entailment`, persisted `EnvCheck`, optional `lake lint`, optional `lake check`, import-clash probe, and kernel `GateLeak` — accumulating all structured `Finding` values into an immutable `Verdict` (`VALID`, `INVALID`, or `ERROR`).
   - Phase B (`measure.py`) runs **only** when Phase A returns `VALID`. Invalid candidates never burn CPU time on timing passes or concurrent builds.
4. **Fail-closed semantic checks.**
   - Every user-written reference declaration is compared; `spec_required_names` only adds presence requirements and never shrinks the protected set.
   - Unregistered elaborator/tactic-typed definitions (`TermElabM`, `TacticM`, etc.) are never exempted; only caller-authenticated registered implementations unreferenced by protected declarations may vary in `value`, and their `type` is still checked.
   - Every allowed local axiom must match an explicit recorded type binding; name-only axiom entries fail closed, and hand-written `._native.native_decide.` axioms are rejected.
   - `defeq` and `entail` receive a compacted expression DAG plus fixed generated reference support under fresh names, rather than mapping generated helpers by name to candidate constants.
   - `entail` tries non-reducing binder matching first and falls back to symmetric reducing telescope matching (`forallTelescopeReducing` + `forallMetaTelescopeReducing`) so strengthened theorems whose return types are `@[expose] def` aliases are properly certified by `Lean.Kernel.check`.
   - `env-check` filters persisted extension diffs against an explicit allowlist of benign metadata and codegen extensions; any unknown or sensitive extension fails closed.
5. **Comparable, symmetric measurements.**
   - Percentage compile-cost reductions are anchored to a pinned **full-library baseline** (`full_library_reduction_percent` alongside explicit `slice_reduction_percent` and `affected_fraction_of_library`), computed either from `lean-klone eval baseline` (`--baseline-metrics`) or by measuring unaffected original modules on small libraries.
   - Heartbeats are collected with `-DElab.async=false` and Lean's trace profiler so parallel elaboration does not skew counts.
   - Concurrent `lake build` peak PSS and cgroup memory probes seed both `original` and `candidate` scratch copies from the exact same baseline `.lake` (preserving `.trace` files for unaffected modules) before pruning each side's affected slice.
   - Package `leanOptions` are read from `lakefile.toml` or queried via `lake setup-file` for `lakefile.lean` repositories.
6. **No hardcoded library or host paths.** Library roots and module import DAGs are discovered from `lakefile.toml`, `lakefile.lean`, or `--lib`. Execution runs locally via `LocalEvalRunner` or inside Apptainer via `InboxEvalRunner` (`shell/inbox --isolated`).

## Compiled Lean Verifier (`lean-eval-verifier`)

All Lean verification code lives in `src/lean_klone/eval/verifier/`:

| Subcommand | Module | Role |
|---|---|---|
| `inspect` | `Verifier/Inspect.lean` | Exports de Bruijn kernel expressions, declaration provenance and source line ranges (`declRangeExt`), explicit axiom walk, and `Environment.replay` verdict (`export`, `export_no_replay`, `aliases`, `alias_inventory`, `classify`, `spans`, `original_component`). |
| `defeq` | `Verifier/DefEq.lean` | Discharges structural diffs between reference and candidate types/values using `Lean.Kernel.check` and `Lean.Kernel.isDefEq` with generated-support restoration. |
| `entail` | `Verifier/Entailment.lean` | Core-only (`loadExts := false`) discharge for theorem strengthening (`T_new → T_old`, certified by `Lean.Kernel.check`), verified alpha-duplicate removal across candidate + imported libraries, and explicit compatibility proof witnesses. |
| `env-check` | `Verifier/EnvCheck.lean` | Compares persisted environment extension entries (`ShareCommon.shareCommon` + `ptrEq`) and compiled `Macro` / `ParserDescr` / `PrettyPrinter.Unexpander` declarations without candidate initialization. |
| `leak` | `Verifier/Leak.lean` | Elaborates held-out theorems against the trusted baseline (`--split`) so candidate notation/macros cannot hijack statement meaning, then checks for Pollack hijacking and kernel alpha-equality leaks across candidate declarations. |
| `per-decl` | `Verifier/PerDecl.lean` | Runs Lean's frontend one command at a time and records allocation heartbeats, nanoseconds, and environment-added declaration names per command (runs under `--isolated` for candidates). |
| `serve` | `Verifier/Serve.lean` | Persistent JSON-lines RPC daemon holding explicit `load_env` / `unload_env` environment handles across `inspect`, `defeq`, `entail`, and `env_check` calls. |

## CLI Commands

### 0. Full-library baseline (`baseline`) and unified evaluation (`evaluate`)

Measure a benchmark repository's full-library compile baseline once:

```bash
lean-klone eval baseline /path/to/original /path/to/baseline-out --repeats 1
```

Then evaluate any open-ended *"make this library better"* candidate against it:

```bash
lean-klone eval evaluate /path/to/original /path/to/candidate /path/to/out \
  --baseline-metrics /path/to/baseline-out/baseline-metrics.json \
  --repeats 3 \
  --concurrent-jobs 4 \
  --warning-as-error \
  --check-lint \
  --clash-import Mathlib
```

- Runs Phase A validation first (including `env-check` by default; pass `--no-env-check` to skip, and `--independent-check` / `--paranoid` to also run Lean 4.35+'s built-in `lake check`). Allows module splitting/additions, hypothesis weakening (`T_new → T_old`), and verified deduplication; pass `--strict-api` to forbid module-set changes and require exact/`DefEq` types.
- Only if Phase A returns `VALID`, Phase B records paired single-CPU compile cost (`wall_seconds`, `cpu_seconds`, `heartbeats_raw`, `per-decl`) normalized against the full library, symmetric concurrent `lake build` peak process-tree PSS and cgroup working-set RAM, strengthening/dedup counts, and static code-quality deltas into `output/evaluation.json`.

For cross-toolchain / Mathlib version bumps, use `port`:

```bash
lean-klone eval port /path/to/original_vA /path/to/candidate_vB /path/to/out \
  --original-lean-home "$LEAN_HOME_A" \
  --lean-home "$LEAN_HOME_B" \
  --target-reference-build-dir /path/to/target_ref/.lake/build/lib/lean
```

### 1. Export and verify kernel semantics

```bash
lean-klone eval inspect /path/to/original orig-export.json
lean-klone eval inspect /path/to/candidate cand-export.json

lean-klone eval verify orig-export.json cand-export.json \
  --defeq-project /path/to/candidate \
  --output semantic.json

lean-klone eval env-check /path/to/original \
  /path/to/original/.lake/build/lib/lean \
  /path/to/candidate/.lake/build/lib/lean \
  env-check.json
```

Exit codes: `0` when valid, `1` when verification fails, `2` on input or runtime error.

### 2. Measure compile-time speedup (`measure`)

```bash
lean-klone eval measure /path/to/original /path/to/candidate /path/to/out \
  --baseline-metrics /path/to/baseline-out/baseline-metrics.json \
  --repeats 3 \
  --per-declaration affected
```

Exit codes: `0 = VALID`, `1 = INVALID`, `2 = ERROR`. Use `--only-module Mod.Name` to reject edits outside a restricted scope.

### 3. Gate maintainer library edits (`gate` / `leak-check`)

```bash
lean-klone eval gate /path/to/baseline /path/to/candidate /path/to/out \
  --reference-export /path/to/baseline-export.json \
  --hidden /path/to/held-out-theorems.jsonl \
  --seed-lake /path/to/baseline/.lake

lean-klone eval leak-check /path/to/workspace /path/to/hidden.jsonl --output leaks.json
```

Exit codes for `gate`: `0 = ACCEPT`, `1 = REJECT`, `2 = ERROR`.

### 4. Benchmark Runner & Multi-Axis Reporting (`bench`)

For running multi-agent / multi-repo benchmarks over concrete declarative manifests (such as `benchmarks/pilot-2026-12.json`):

```bash
# List tasks in a manifest
lean-klone eval bench list benchmarks/pilot-2026-12.json

# Prepare a clean .git-stripped, .lake-seeded workspace for an agent
lean-klone eval bench prepare benchmarks/pilot-2026-12.json strata-core-refactor \
  /path/to/baseline /path/to/agent-workspace

# Grade an existing candidate workspace (or use `bench run --agent-cmd ...`)
lean-klone eval bench grade benchmarks/pilot-2026-12.json strata-core-refactor \
  /path/to/baseline /path/to/candidate /path/to/results/agent-x/strata-core-refactor \
  --agent-id agent-x --isolated --lean-home "$LEAN_HOME" --inbox /path/to/shell/inbox

# Aggregate all bench-record.json files into a multi-axis table (no composite score)
lean-klone eval bench report /path/to/results --markdown
```

## Running on HPC with Apptainer

Pass `--lean-home`, `--inbox`, and `--isolated` to run untrusted candidate builds and candidate `per-decl` runs inside a network-off Apptainer sandbox (`--containall --cleanenv --net --network none`):

```bash
lean-klone eval evaluate /scr/$USER/orig /scr/$USER/cand /scr/$USER/out \
  --lean-home "$LEAN_HOME" \
  --inbox /path/to/shell/inbox \
  --isolated \
  --lock-file /scr/$USER/eval.lock \
  --repeats 3
```

The compiled `lean-eval-verifier` binary directory is mounted read-only inside `inbox`, while candidate `.olean`, heartbeat profile, and `per-decl` outputs stage inside `candidate/src/.lake/` (`INBOX_RW_LAKE=1`). Use `--lock-file` when multiple jobs share a node so timing passes do not overlap.
