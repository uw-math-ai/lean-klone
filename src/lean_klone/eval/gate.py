"""Maintainer library-edit gate: API preservation, axiom audit, and alpha-leak checks.

Validates a candidate library edit after a maintainer stops:
  - Build configuration files (`lean-toolchain`, `lakefile.*`, `lake-manifest.json`) unchanged.
  - No `.git` metadata, escaping symlinks, or hidden-theorem source overlap.
  - Evaluator-owned offline rebuild passes.
  - Every original declaration keeps its kernel type and computational value
    (theorem proofs are free; new declarations, attributes, modules, and
    metaprogramming are allowed).
  - No `sorryAx`, new axioms, missing constants, shadowed dependencies, or replay errors.
  - Held-out future theorems still elaborate and are not alpha-equal to any declaration
    in the rebuilt library environment (`Leak.lean`).
"""

from __future__ import annotations

import json
from pathlib import Path
import shutil
import subprocess
import time
from typing import Any, Callable, Sequence

from .host_runtime import module_to_local_lean_path, project_source_roots
from .leak_check import (
    _BINARY_SUFFIXES,
    _run_kernel_leak_check,
    _snapshot_project_sources,
    audit_source_leaks,
    read_jsonl,
    render_hidden_target_statement,
)
from .project import (
    CONFIG_FILES,
    bytes_sha256,
    discover_dependency_build_paths,
    discover_modules,
    file_sha256,
    save_json,
    source_hashes,
    utc_now_iso,
)
from .runner import EvalRunner, FileLock
from .semantic import compare, resolve_kernel_equalities, run_inspector


def seed_lake_cache(seed_lake: Path | str, work_dir: Path | str) -> list[str]:
    """Seed `work_dir/.lake` without duplicating multi-GB `.lake/packages`.

    Symlinks `.lake/packages` read-only (resolved and mounted `:ro` by `inbox --isolated`),
    reflink-copies `.lake/build` plus small top-level metadata files, and prunes stale
    `.olean`/`.trace` files for deleted modules.
    """
    src = Path(seed_lake).resolve()
    work = Path(work_dir).resolve()
    dst = work / ".lake"
    if dst.exists():
        shutil.rmtree(dst)
    dst.mkdir(parents=True)

    packages = src / "packages"
    if packages.is_dir():
        (dst / "packages").symlink_to(packages.resolve())

    build_src = src / "build"
    if build_src.is_dir():
        build_dst = dst / "build"
        cp_bin = shutil.which("cp")
        copied = False
        if cp_bin:
            res = subprocess.run([cp_bin, "-a", "--reflink=auto", str(build_src), str(build_dst)], capture_output=True)
            copied = res.returncode == 0
        if not copied:
            shutil.copytree(build_src, build_dst)

    for entry in sorted(src.iterdir()):
        if entry.name in ("packages", "build"):
            continue
        target = dst / entry.name
        if entry.is_file():
            shutil.copyfile(entry, target)
        elif entry.is_dir():
            shutil.copytree(entry, target)

    return prune_stale_cache(dst / "build" / "lib" / "lean", work)


def prune_stale_cache(lib_dir: Path | str, work_dir: Path | str) -> list[str]:
    """Delete cached `.olean`/`.trace` files whose corresponding `.lean` source was removed (respecting `srcDir`)."""
    cache = Path(lib_dir)
    work = Path(work_dir)
    removed: list[str] = []
    if not cache.is_dir():
        return removed
    roots = project_source_roots(work)
    for path in sorted(cache.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(cache).as_posix()
        stem = rel.split(".", 1)[0]
        mod_name = stem.replace("/", ".")
        if module_to_local_lean_path(work, mod_name, source_roots=roots) is None:
            removed.append(rel)
            path.unlink()
    return removed


def gate_maintainer(
    baseline: Path | str,
    candidate: Path | str,
    output: Path | str,
    runner: EvalRunner,
    *,
    reference_export: Path | str | dict[str, Any] | None = None,
    hidden_jsonl: Path | str | None = None,
    seed_lake_dir: Path | str | None = None,
    dep_build_paths: Sequence[Path | str] = (),
    libs: Sequence[str] | None = None,
    allow_defeq: bool = False,
    isolate_candidate_build: bool = False,
    timeout: float = 3600.0,
    lock_path: Path | str | None = None,
    log_fn: Callable[[str], None] | None = None,
) -> dict[str, Any]:
    """Run the Stage A maintainer gate and write `output/verdict.json`.

    Verdict is `'ACCEPT'` (exit 0), `'REJECT'` (exit 1), or `'ERROR'` (exit 2).
    """
    _log = log_fn or (lambda _msg: None)
    base = Path(baseline).resolve()
    cand = Path(candidate).resolve()
    out = Path(output).resolve()
    if out.exists() and any(out.iterdir()):
        raise ValueError(f"output directory must be new or empty: {out}")

    start = time.monotonic()
    deadline = start + timeout

    def remaining() -> float:
        return max(0.01, deadline - time.monotonic())

    out.mkdir(parents=True, exist_ok=True)
    result: dict[str, Any] = {
        "schema": 1,
        "kind": "maintainer_gate",
        "verdict": "ERROR",
        "start": utc_now_iso(),
        "baseline": str(base),
        "candidate": str(cand),
        "hidden_set": str(Path(hidden_jsonl).resolve()) if hidden_jsonl is not None else None,
        "reasons": [],
        "checks": {},
    }
    reasons: list[str] = result["reasons"]
    checks: dict[str, Any] = result["checks"]
    frozen_work = out / "maintained"

    try:
        with FileLock(lock_path):
            hidden_rows = read_jsonl(hidden_jsonl) if hidden_jsonl is not None else []
            if hidden_jsonl is not None:
                result["hidden_sha256"] = file_sha256(hidden_jsonl)

            # Audit raw candidate first (detects .git and escaping symlinks before snapshotting).
            if hidden_rows:
                src_audit = audit_source_leaks(cand, hidden_rows, hidden_path=hidden_jsonl)
                checks["source_leak"] = {
                    "ok": src_audit["ok"],
                    "files_scanned": src_audit["files_scanned"],
                    "leaks": src_audit["leaks"],
                }
                if not src_audit["ok"]:
                    reasons.append("hidden_source_overlap")

            _snapshot_project_sources(cand, frozen_work)
            before = source_hashes(base, lean_only=False)
            after = source_hashes(frozen_work, lean_only=False)
            diff = {
                "added": sorted(set(after) - set(before)),
                "removed": sorted(set(before) - set(after)),
                "modified": sorted(n for n in set(before) & set(after) if before[n] != after[n]),
            }
            result["source_changes"] = diff
            result["maintained_source_sha256"] = bytes_sha256(json.dumps(after, sort_keys=True))

            changed_files = set(diff["added"]) | set(diff["removed"]) | set(diff["modified"])
            cfg_changed = sorted(changed_files & set(CONFIG_FILES))
            checks["configuration"] = cfg_changed
            if cfg_changed:
                reasons.append("build_configuration_changed")

            if "build_configuration_changed" not in reasons:
                # H3 defense: discover all library modules up front and reject stray
                # .lean files added outside library roots.
                cand_modules, cand_paths, _ = discover_modules(frozen_work, libs=libs)
                tracked_lean = {p.relative_to(frozen_work).as_posix() for p in cand_paths.values()}
                base_lean = {k for k in before if k.endswith(".lean")}
                cand_all_lean = {k for k in after if k.endswith(".lean")}
                untracked_lean = sorted((cand_all_lean - base_lean) - tracked_lean - {"lakefile.lean"})
                if untracked_lean:
                    checks["untracked_lean_files"] = untracked_lean
                    reasons.append("untracked_lean_files")

                if seed_lake_dir is not None:
                    checks["stale_cache_files_removed"] = seed_lake_cache(seed_lake_dir, frozen_work)

                # Build every discovered library module explicitly so newly added
                # unimported modules cannot escape compilation or axiom auditing (H3).
                _log(f"gate: building {len(cand_modules)} module(s)...")
                build_res = runner.run_lake(
                    frozen_work,
                    ["build", *cand_modules],
                    stdout=out / "build.stdout",
                    stderr=out / "build.stderr",
                    timeout=remaining(),
                    isolated=isolate_candidate_build,
                    rw_lake=True,
                )
                checks["build"] = build_res.to_dict()
                if build_res.returncode != 0:
                    reasons.append("build_timeout" if build_res.timed_out else "build_failed")
                    err_log = Path(build_res.stderr_path)
                    out_log = Path(build_res.stdout_path)
                    tail = (
                        err_log.read_text(encoding="utf-8", errors="replace")[-3000:]
                        if err_log.is_file()
                        else ""
                    )
                    if not tail and out_log.is_file():
                        tail = out_log.read_text(encoding="utf-8", errors="replace")[-3000:]
                    checks["build_log_tail"] = tail
                else:
                    dep_paths = discover_dependency_build_paths(frozen_work, extra=dep_build_paths)
                    cand_build = frozen_work / ".lake" / "build" / "lib" / "lean"
                    missing_oleans = [
                        m
                        for m in cand_modules
                        if not (cand_build / Path(*m.split(".")).with_suffix(".olean")).is_file()
                    ]
                    if missing_oleans:
                        checks["missing_module_artifacts"] = missing_oleans
                        reasons.append("missing_module_artifact")
                        cand_export = None
                    else:
                        if isinstance(reference_export, dict):
                            orig_export = reference_export
                        elif reference_export is not None:
                            orig_export = json.loads(Path(reference_export).read_text(encoding="utf-8"))
                        else:
                            base_modules = discover_modules(base, libs=libs)[0]
                            base_build = base / ".lake" / "build" / "lib" / "lean"
                            base_deps = discover_dependency_build_paths(base, extra=dep_build_paths)
                            orig_export = run_inspector(
                                runner,
                                base,
                                base_build,
                                base_deps,
                                out / "baseline-export.json",
                                base_modules,
                                mode="export",
                                timeout=remaining(),
                            )

                        cand_export = run_inspector(
                            runner,
                            frozen_work,
                            cand_build,
                            dep_paths,
                            out / "candidate-export.json",
                            cand_modules,
                            mode="export",
                            timeout=remaining(),
                        )

                    if cand_export is not None:
                        if allow_defeq:
                            sem = resolve_kernel_equalities(
                                orig_export,
                                cand_export,
                                runner,
                                frozen_work,
                                cand_build,
                                dep_paths,
                                out / "defeq",
                                preserve_public_names=False,
                                timeout=remaining(),
                            )
                        else:
                            sem = compare(orig_export, cand_export, [])

                        slim = [
                            {k: c[k] for k in ("name", "module", "change", "fields") if k in c}
                            for c in sem["changed_declarations"]
                        ]
                        checks["statements"] = {
                            "matched_declarations": sem["matched_declarations"],
                            "changed_declarations": slim,
                            "added_declarations": len(sem["added_declarations"]),
                            "added_declarations_sample": sem["added_declarations"][:200],
                            "shadowed_dependencies": sem["shadowed_dependencies"],
                        }
                        if "kernel_defeq" in sem:
                            checks["statements"]["kernel_defeq"] = sem["kernel_defeq"]
                        checks["axioms"] = {
                            "used": sem["used_axioms"],
                            "new_axiom_declarations": sem["new_axioms"],
                            "forbidden": sem["forbidden_axioms"],
                            "missing_constants": sem["missing_constants"],
                        }
                        checks["kernel_replay"] = sem["kernel_replay"]

                        if any(c["change"] == "missing_declaration" for c in slim):
                            reasons.append("existing_declaration_removed")
                        if any(c["change"] != "missing_declaration" and "type" in c["fields"] for c in slim):
                            reasons.append("existing_statement_changed")
                        if any(
                            c["change"] != "missing_declaration" and (set(c["fields"]) - {"type"})
                            for c in slim
                        ):
                            reasons.append("existing_definition_changed")
                        if "sorryAx" in sem["forbidden_axioms"]:
                            reasons.append("sorry")
                        if sem["new_axioms"] or sem["axiom_type_mismatches"] or (
                            set(sem["forbidden_axioms"]) - {"sorryAx"}
                        ):
                            reasons.append("new_axiom")
                        if sem["missing_constants"]:
                            reasons.append("missing_constants")
                        if sem["shadowed_dependencies"]:
                            reasons.append("shadowed_dependency")
                        if sem["kernel_replay"].get("ok") is not True:
                            reasons.append("kernel_replay_failed")

                        if hidden_rows:
                            base_build_lib = base / ".lake" / "build" / "lib" / "lean"
                            base_deps_leak = discover_dependency_build_paths(base, extra=dep_build_paths)
                            leak = _run_kernel_leak_check(
                                runner,
                                frozen_work,
                                dep_paths,
                                hidden_rows,
                                out / "kernel-leak",
                                libs=libs,
                                timeout=remaining(),
                                isolated=isolate_candidate_build,
                                baseline_dir=base if base_build_lib.is_dir() else None,
                                baseline_build_dir=base_build_lib if base_build_lib.is_dir() else None,
                                baseline_dep_paths=base_deps_leak,
                            )
                            checks["kernel_leak"] = leak
                            if leak.get("stage") == "compile_hidden_targets":
                                reasons.append("hidden_statements_no_longer_elaborate")
                            elif leak.get("ok") is None:
                                raise RuntimeError(f"verifier leak failed at stage {leak.get('stage')}")
                            else:
                                if leak.get("hijacked_targets"):
                                    reasons.append("hidden_statement_meaning_hijacked")
                                if leak.get("matches"):
                                    reasons.append("kernel_equal_hidden_statement")

            if time.monotonic() > deadline:
                reasons.append("gate_timeout")
            result["verdict"] = "REJECT" if reasons else "ACCEPT"
    except Exception as exc:
        result["verdict"] = "ERROR"
        result["excluded_from_results"] = True
        result["error"] = f"{type(exc).__name__}: {exc}"

    result["end"] = utc_now_iso()
    result["wall_seconds"] = time.monotonic() - start

    if result["verdict"] == "ACCEPT":
        result["maintained_work"] = str(frozen_work)
        save_json(frozen_work / "gate-verdict.json", result)
    else:
        shutil.rmtree(frozen_work / ".lake", ignore_errors=True)
    save_json(out / "verdict.json", result)
    return result


__all__ = [
    "_BINARY_SUFFIXES",
    "_run_kernel_leak_check",
    "_snapshot_project_sources",
    "audit_source_leaks",
    "gate_maintainer",
    "prune_stale_cache",
    "read_jsonl",
    "render_hidden_target_statement",
    "seed_lake_cache",
]
