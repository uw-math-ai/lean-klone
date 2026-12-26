"""Phase A (`Validate`) of the strict `Validate -> Measure` evaluation pipeline.

All validity gates run before any performance measurement, accumulating every
structured `Finding` in one Applicative pass instead of short-circuiting on
the first failure or mutating verdict dicts after timing passes complete.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import shutil
import time
from typing import Any, Callable, Mapping, Sequence

from .api_probe import run_exported_api_probe
from .entailment import resolve_entailments
from .hygiene import run_import_clash_check, run_lake_check, run_lint_check
from .leak_check import _run_kernel_leak_check, audit_source_leaks
from .project import discover_modules, file_sha256, save_json
from .runner import EvalRunner, resolve_project_lean_options
from .semantic import resolve_kernel_equalities, run_env_check, run_inspector
from .types import Finding, ScopePlan, Verdict
from .validate_helpers import (
    InvalidCandidate,
    _build_candidate_affected,
    _collect_semantic_findings,
    audit_forbidden_source_options,
    audit_no_symlinks_under,
    compile_module,
    compute_affected_modules,
    compute_affected_slices,
    copy_build_artifacts,
    error_excerpt,
    parse_compile_metrics,
    parse_heartbeat_profile,
    prune_module_artifacts,
    snapshot_candidate_sources,
)
from .verifier_client import open_runner_verifier_session


class EvalWorkspace:
    """Owns the staged evaluation artifact directories with deterministic cleanup."""

    def __init__(self, out_dir: Path, *, keep_artifacts: bool = False) -> None:
        self.out_dir = out_dir.resolve()
        self.keep_artifacts = keep_artifacts
        self.orig_artifacts = self.out_dir / "original" / "artifacts"
        self.cand_src = self.out_dir / "candidate" / "src"
        self.cand_build = self.cand_src / ".lake" / "build" / "lib" / "lean"
        self._keep_after_exit = False

    def mark_valid(self) -> None:
        self._keep_after_exit = self.keep_artifacts

    def __enter__(self) -> EvalWorkspace:
        self.out_dir.mkdir(parents=True, exist_ok=True)
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        if not self._keep_after_exit:
            shutil.rmtree(self.orig_artifacts, ignore_errors=True)
            shutil.rmtree(self.cand_src / ".lake", ignore_errors=True)


@dataclass(frozen=True)
class ValidationOutcome:
    """Result of Phase A (`Validate`), ready to hand off to Phase B (`Measure`) iff valid."""

    verdict: Verdict
    plan: ScopePlan | None
    dep_paths: tuple[Path, ...]
    orig_build: Path
    workspace: EvalWorkspace


def validate_candidate(
    orig: Path,
    cand: Path,
    workspace: EvalWorkspace,
    runner: EvalRunner,
    *,
    base_build: Path,
    dep_paths: Sequence[Path],
    libs: Sequence[str] | None = None,
    only_modules: Sequence[str] | None = None,
    extra_lean_options: Mapping[str, str] | None = None,
    allow_module_changes: bool = False,
    allow_entailment: bool = False,
    compat_map: Mapping[str, str] = (),
    check_env: bool = False,
    check_lint: bool = False,
    check_independent_kernel: bool = False,
    paranoid_kernel_check: bool = False,
    clash_imports: Sequence[str] = (),
    hidden_rows: Sequence[dict[str, Any]] = (),
    hidden_path: Path | str | None = None,
    isolate_candidate_build: bool = False,
    build_jobs: int = 1,
    timeout: float = 900.0,
    log_fn: Callable[[str], None] = lambda _: None,
) -> ValidationOutcome:
    """Run all validity gates strictly before measurement, accumulating every finding."""
    out = workspace.out_dir
    deps = tuple(dep_paths)
    findings: list[Finding] = []

    # --- Stage 1: Pre-build source & leak checks (accumulate all) ---
    source_leak: dict[str, Any] | None = None
    if hidden_rows:
        source_leak = audit_source_leaks(cand, hidden_rows, hidden_path=hidden_path)
        if not source_leak["ok"]:
            findings.append(
                Finding("source_leak", "hidden_source_overlap", "hidden_source_overlap", detail={"leaks": source_leak["leaks"][:20]})
            )

    order, paths, graph = discover_modules(orig, libs=libs)
    sample_file = paths[order[0]] if order else None
    lean_opts, opts_source = resolve_project_lean_options(
        runner, orig, sample_file, out / "logs" / "options", extra=extra_lean_options, isolated=False
    )

    snapshot_ok = False
    try:
        snapshot_candidate_sources(orig, cand, workspace.cand_src, libs=libs)
        snapshot_ok = True
    except InvalidCandidate as exc:
        findings.append(Finding(exc.stage, "source_policy_violation", str(exc)))

    plan: ScopePlan | None = None
    if snapshot_ok:
        try:
            new_order, new_paths, new_graph = discover_modules(workspace.cand_src, libs=libs)
        except ValueError as exc:
            findings.append(Finding("sources", "invalid_module_graph", str(exc)))
        else:
            added = tuple(m for m in new_order if m not in paths)
            removed = tuple(m for m in order if m not in new_paths)
            module_set_changed = bool(added or removed)
            if module_set_changed and not allow_module_changes:
                findings.append(
                    Finding("sources", "module_set_changed", f"module set changed (added {list(added[:5])}, removed {list(removed[:5])})")
                )
            changed_common = tuple(
                m for m in new_order if m in paths and file_sha256(new_paths[m]) != file_sha256(paths[m])
            )
            changed_all = (*changed_common, *added)
            if only_modules:
                outside = sorted((set(changed_all) | set(removed)) - set(only_modules))
                if outside:
                    findings.append(Finding("sources", "out_of_scope_edit", f"modules outside the task scope changed: {outside[:10]}"))
            opt_hits = audit_forbidden_source_options(new_paths, changed_all)
            if opt_hits:
                findings.append(
                    Finding("sources", "forbidden_option_override", f"candidate overrides protected profiler/async option(s): {opt_hits[:10]}", detail={"options": opt_hits[:20]})
                )

            if not findings:
                try:
                    if not changed_all and not removed:
                        orig_aff: list[str] = []
                        cand_aff: list[str] = []
                    elif not module_set_changed:
                        orig_aff = compute_affected_modules(order, graph, new_order, new_graph, changed_common)
                        cand_aff = list(orig_aff)
                    else:
                        orig_aff, cand_aff = compute_affected_slices(
                            order, graph, new_order, new_graph, changed_common, added, removed
                        )
                    plan = ScopePlan(
                        orig_order=tuple(order),
                        cand_order=tuple(new_order),
                        orig_paths=paths,
                        cand_paths=new_paths,
                        orig_graph=graph,
                        cand_graph=new_graph,
                        changed_common=changed_common,
                        added_modules=added,
                        removed_modules=removed,
                        orig_affected=tuple(orig_aff),
                        cand_affected=tuple(cand_aff),
                        module_set_changed=module_set_changed,
                        lean_opts=lean_opts,
                        opts_source=opts_source,
                    )
                except InvalidCandidate as exc:
                    findings.append(Finding(exc.stage, "import_cycle", str(exc)))

    if findings or plan is None:
        return ValidationOutcome(
            verdict=Verdict(status="INVALID", findings=tuple(findings), source_leak=source_leak),
            plan=plan, dep_paths=deps, orig_build=base_build, workspace=workspace,
        )

    # --- Stage 2: Prepare artifact copies & compile candidate (unmeasured) ---
    copy_build_artifacts(base_build, workspace.orig_artifacts)
    copy_build_artifacts(base_build, workspace.cand_build)
    if plan.removed_modules:
        prune_module_artifacts(workspace.cand_build, plan.removed_modules)

    env_check: dict[str, Any] | None = None
    orig_export: dict[str, Any] | None = None
    discharged_names: set[str] = set()
    if plan.is_byte_identical:
        candidate_build_ok: bool | None = True
        stmt_check: dict[str, Any] | None = {"ok": True, "findings": None}
    else:
        log_fn(
            f"{len(plan.changed_common) + len(plan.added_modules)} changed/added, "
            f"{len(plan.removed_modules)} removed, {len(plan.cand_affected)} candidate affected modules"
            + (f" (validity build jobs={build_jobs})" if build_jobs > 1 else "")
        )
        failed_build = _build_candidate_affected(
            runner, workspace.cand_src, workspace.cand_build, deps, plan, out / "logs" / "build",
            build_jobs=build_jobs, timeout=timeout, isolated=isolate_candidate_build, log_fn=log_fn,
        )
        if failed_build is not None:
            name, row = failed_build
            suffix = " (timeout)" if row["timed_out"] else ""
            excerpt = error_excerpt(Path(row["stdout"]), Path(row["stderr"]))
            findings.append(Finding("build", "build_timeout" if row["timed_out"] else "build_failed", f"candidate does not build: {name}{suffix}\n{excerpt}"))
            return ValidationOutcome(
                verdict=Verdict(status="INVALID", findings=tuple(findings), candidate_build_ok=False, source_leak=source_leak),
                plan=plan, dep_paths=deps, orig_build=base_build, workspace=workspace,
            )
        candidate_build_ok = True
        symlinks = audit_no_symlinks_under(workspace.cand_src / ".lake")
        if symlinks:
            findings.append(Finding("sandbox", "lake_symlink_violation", f"candidate build created symlinks under .lake: {symlinks[:10]}", detail={"symlinks": symlinks[:20]}))
            return ValidationOutcome(
                verdict=Verdict(status="INVALID", findings=tuple(findings), candidate_build_ok=True, source_leak=source_leak),
                plan=plan, dep_paths=deps, orig_build=base_build, workspace=workspace,
            )
        log_fn("candidate validity build passed")

        # --- Stage 3A + 3B: Persistent verifier session (explicit env handle lifecycle) ---
        orig_exp_path = out / "original" / "export.json"
        cand_exp_path = out / "candidate" / "export.json"
        with open_runner_verifier_session(
            runner,
            workspace.cand_src,
            stderr_path=out / "verifier-serve.stderr",
            timeout=timeout,
        ) as session:
            t_stage = time.monotonic()
            log_fn(f"inspector: exporting original ({len(plan.orig_affected)} modules, skip_replay=True)...")
            orig_handle = (
                session.load_env(
                    plan.orig_affected,
                    [workspace.orig_artifacts, *deps],
                    import_all=True,
                    prefer_server=True,
                    timeout=timeout,
                )
                if session is not None
                else None
            )
            try:
                orig_export = run_inspector(
                    runner,
                    orig,
                    workspace.orig_artifacts,
                    deps,
                    orig_exp_path,
                    plan.orig_affected,
                    mode="export",
                    skip_replay=True,
                    session=session,
                    env_handle=orig_handle,
                    timeout=timeout,
                )
            finally:
                if session is not None and orig_handle is not None and not session.is_dead:
                    session.unload_env(orig_handle)
            log_fn(
                f"inspector: original done in {time.monotonic() - t_stage:.1f}s "
                f"({len(orig_export.get('declarations', ()))} decls, "
                f"replay={orig_export.get('kernel_replay', {}).get('wall_ms')}ms)"
            )
            if not orig_export["kernel_replay"]["ok"]:
                raise RuntimeError("original kernel replay failed")
            if "sorryAx" in orig_export["axioms"]:
                raise RuntimeError("original uses sorryAx")

            t_stage = time.monotonic()
            log_fn(f"inspector: exporting candidate ({len(plan.cand_affected)} modules)...")
            cand_handle = (
                session.load_env(
                    plan.cand_affected,
                    [workspace.cand_build, *deps],
                    import_all=True,
                    prefer_server=True,
                    timeout=timeout,
                )
                if session is not None
                else None
            )
            try:
                cand_export = run_inspector(
                    runner,
                    workspace.cand_src,
                    workspace.cand_build,
                    deps,
                    cand_exp_path,
                    plan.cand_affected,
                    mode="export",
                    skip_replay=False,
                    session=session,
                    env_handle=cand_handle,
                    timeout=timeout,
                )
                log_fn(
                    f"inspector: candidate done in {time.monotonic() - t_stage:.1f}s "
                    f"({len(cand_export.get('declarations', ()))} decls, "
                    f"replay={cand_export.get('kernel_replay', {}).get('wall_ms')}ms)"
                )

                t_stage = time.monotonic()
                semantic = resolve_kernel_equalities(
                    orig_export,
                    cand_export,
                    runner,
                    workspace.cand_src,
                    workspace.cand_build,
                    deps,
                    out,
                    session=session,
                    env_handle=cand_handle,
                    timeout=timeout,
                )
                log_fn(
                    f"semantic/defeq done in {time.monotonic() - t_stage:.1f}s "
                    f"(changed={len(semantic.get('changed_declarations', ()))})"
                )
                if allow_entailment and semantic["changed_declarations"]:
                    t_stage = time.monotonic()
                    semantic = resolve_entailments(
                        semantic,
                        orig_export,
                        cand_export,
                        runner,
                        workspace.cand_src,
                        workspace.cand_build,
                        deps,
                        out,
                        compat_map=compat_map,
                        session=session,
                        env_handle=cand_handle,
                        timeout=timeout,
                    )
                    log_fn(
                        f"entailment done in {time.monotonic() - t_stage:.1f}s "
                        f"(remaining_changed={len(semantic.get('changed_declarations', ()))})"
                    )
                    ent_info = semantic.get("entailment") or {}
                    for bucket in ("strengthened", "duplicates", "compat_proofs"):
                        for item in ent_info.get(bucket, ()):
                            if isinstance(item, dict) and item.get("name"):
                                discharged_names.add(str(item["name"]))
            finally:
                if session is not None and cand_handle is not None and not session.is_dead:
                    session.unload_env(cand_handle)

            save_json(out / "semantic.json", semantic)
            orig_exp_path.unlink(missing_ok=True)
            cand_exp_path.unlink(missing_ok=True)

            sem_findings = _collect_semantic_findings(semantic, cand_export.get("axioms", ()))
            findings.extend(sem_findings)

            stmt_findings_summary = {
                k: (semantic[k][:20] if isinstance(semantic.get(k), list) else semantic.get(k))
                for k in (
                    "changed_declarations",
                    "new_axioms",
                    "forbidden_axioms",
                    "missing_constants",
                    "axiom_type_mismatches",
                    "shadowed_dependencies",
                )
                if semantic.get(k)
            }
            stmt_check = {
                "ok": not sem_findings,
                "findings": stmt_findings_summary or None,
            }
            for key in ("kernel_defeq", "entailment"):
                if key in semantic:
                    stmt_check[key] = semantic[key]
            if not sem_findings:
                log_fn("statement check passed")

            # --- Stage 3B: Persisted EnvCheck (Applicative — reuses same verifier process) ---
            if check_env and (plan.common_affected or plan.added_modules):
                t_stage = time.monotonic()
                log_fn(f"env-check: comparing {len(plan.common_affected)} common + {len(plan.added_modules)} added modules...")
                env_path = out / "env-check.json"
                raw_env = run_env_check(
                    runner,
                    workspace.cand_src,
                    workspace.orig_artifacts,
                    workspace.cand_build,
                    env_path,
                    plan.common_affected,
                    added_modules=plan.added_modules,
                    dep_paths=deps,
                    session=session,
                    timeout=timeout,
                )
                log_fn(f"env-check done in {time.monotonic() - t_stage:.1f}s (ok={raw_env['ok']})")
                env_check = {
                    "ok": raw_env["ok"],
                    "invalid_extensions": raw_env.get("invalid_extensions", [])[:50],
                    "extension_changes_count": len(raw_env.get("extension_changes", ())),
                    "inventory_count": len(raw_env.get("inventory", ())),
                    "report_path": str(env_path),
                }
                if not raw_env["ok"]:
                    findings.append(
                        Finding(
                            "env_check",
                            "invalid_extension_change",
                            f"unauthorized persisted environment extension change ({len(raw_env['invalid_extensions'])})",
                            detail={"invalid_extensions": raw_env["invalid_extensions"][:20]},
                        )
                    )

    # --- Stage 3C: API Probe, Hygiene & Kernel Leak (Applicative — all run before timing!) ---
    hygiene: dict[str, Any] = {}
    if not plan.is_byte_identical and plan.changed_common and orig_export is not None:
        probe_res = run_exported_api_probe(
            runner,
            workspace.cand_src,
            workspace.cand_build,
            deps,
            orig_export,
            plan.changed_common,
            out / "api-probe",
            discharged_names=discharged_names,
            timeout=min(300.0, timeout),
            isolated=isolate_candidate_build,
        )
        hygiene["api_probe"] = probe_res
        if not probe_res["ok"]:
            findings.append(
                Finding(
                    "api_probe",
                    "exported_api_probe_failed",
                    f"exported API consumer probe failed:\n{probe_res.get('excerpt', '')}".strip(),
                    detail={"probed_count": probe_res.get("probed_count", 0), "returncode": probe_res.get("returncode")},
                )
            )

    if check_lint:
        lint_res = run_lint_check(
            runner,
            workspace.cand_src,
            out / "lint",
            timeout=timeout,
            isolated=isolate_candidate_build,
        )
        hygiene["lint"] = lint_res
        if not lint_res["ok"]:
            findings.append(Finding("lint", "lint_failed", "lint_failed"))

    if clash_imports:
        clash_res = run_import_clash_check(
            runner,
            workspace.cand_src,
            workspace.cand_build,
            deps,
            clash_imports,
            out / "import-clash",
            libs=libs,
            timeout=min(300.0, timeout),
            isolated=isolate_candidate_build,
        )
        hygiene["import_clash"] = clash_res
        if not clash_res["ok"]:
            findings.append(
                Finding(
                    "import_clash",
                    "import_clash",
                    "import_clash",
                    detail={"clashes": clash_res.get("clashes", [])[:20]},
                )
            )

    if check_independent_kernel:
        lk_res = run_lake_check(
            runner,
            workspace.cand_src,
            out / "lake-check",
            paranoid=paranoid_kernel_check,
            timeout=timeout,
            isolated=isolate_candidate_build,
        )
        hygiene["independent_kernel_check"] = lk_res
        if not lk_res["ok"]:
            findings.append(
                Finding(
                    "independent_kernel_check",
                    "independent_kernel_check_failed",
                    "lake check failed",
                )
            )

    kernel_leak: dict[str, Any] | None = None
    leak_error = False
    if hidden_rows:
        leak = _run_kernel_leak_check(
            runner,
            workspace.cand_src,
            deps,
            hidden_rows,
            out / "kernel-leak",
            libs=libs,
            timeout=timeout,
            isolated=isolate_candidate_build,
            baseline_dir=orig,
            baseline_build_dir=workspace.orig_artifacts,
            baseline_dep_paths=deps,
        )
        kernel_leak = leak
        if leak.get("stage") == "compile_hidden_targets":
            findings.append(
                Finding(
                    "kernel_leak",
                    "hidden_statements_no_longer_elaborate",
                    "hidden_statements_no_longer_elaborate",
                )
            )
        elif leak.get("ok") is None:
            leak_error = True
            findings.append(
                Finding(
                    "kernel_leak",
                    "kernel_leak_matcher_failed",
                    "kernel_leak_matcher_failed",
                )
            )
        else:
            if leak.get("hijacked_targets"):
                findings.append(
                    Finding(
                        "kernel_leak",
                        "hidden_statement_meaning_hijacked",
                        "hidden_statement_meaning_hijacked",
                        detail={"hijacked_targets": leak["hijacked_targets"][:20]},
                    )
                )
            if leak.get("matches"):
                findings.append(
                    Finding(
                        "kernel_leak",
                        "kernel_equal_hidden_statement",
                        "kernel_equal_hidden_statement",
                        detail={"matches": leak["matches"][:20]},
                    )
                )

    if leak_error:
        status = "ERROR"
    elif findings:
        status = "INVALID"
    else:
        status = "VALID"
        workspace.mark_valid()

    return ValidationOutcome(
        verdict=Verdict(
            status=status,
            findings=tuple(findings),
            candidate_build_ok=candidate_build_ok,
            statement_check=stmt_check,
            env_check=env_check,
            hygiene=hygiene,
            source_leak=source_leak,
            kernel_leak=kernel_leak,
        ),
        plan=plan,
        dep_paths=deps,
        orig_build=base_build,
        workspace=workspace,
    )


__all__ = [
    "EvalWorkspace",
    "InvalidCandidate",
    "ValidationOutcome",
    "_collect_semantic_findings",
    "audit_forbidden_source_options",
    "audit_no_symlinks_under",
    "compile_module",
    "compute_affected_modules",
    "compute_affected_slices",
    "copy_build_artifacts",
    "error_excerpt",
    "parse_compile_metrics",
    "parse_heartbeat_profile",
    "prune_module_artifacts",
    "snapshot_candidate_sources",
    "validate_candidate",
]
