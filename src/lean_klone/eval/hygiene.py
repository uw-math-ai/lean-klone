"""Deterministic hygiene checks: `lake lint`, `lake check`, import-clash, and static metrics.

Declaration counts and proof-length metrics query Lean's own `declRangeExt` via
`lean-eval-verifier inspect spans` whenever a runner and built `.olean`s are
available (avoiding regex parsing of Lean declarations). Lexical tactic/token
counts use `strip_comments` so comments AND string literals are excluded.
"""

from __future__ import annotations

import inspect
import json
from pathlib import Path
import re
import shutil
import statistics
from typing import Any, Sequence

from .project import declarations, discover_library_roots, discover_modules, strip_comments
from .runner import EvalRunner
from .validate_helpers import assert_safe_stage_path

_SPAN_DERIVED_METRICS = frozenset({"max_proof_lines", "median_proof_lines", "long_proof_count"})

_ATTR_RE = re.compile(r"@\[(?:[^\[\]]|\[[^\[\]]*\])*\]")
_BARE_SIMP_RE = re.compile(r"\bsimp\b(?!\s+only\b)")
_SIMP_ONLY_RE = re.compile(r"\bsimp\s+only\b")
_SORRY_RE = re.compile(r"\b(?:sorry|admit)\b")
_MAX_HB_RE = re.compile(r"\bset_option\s+maxHeartbeats\b")
_OMIT_RE = re.compile(r"\bomit\b")
_LINT_WARN_RE = re.compile(r"(?m)(?:^warning:|:\d+:\d+:\s*warning:|#lint\b.*found\s+\d+)")
_LINT_ERR_RE = re.compile(r"(?m)(?:^error:|:\d+:\d+:\s*error:|environment already contains)")


def _lean_theorem_line_spans(
    runner: EvalRunner,
    project: Path,
    build_dir: Path,
    dep_paths: Sequence[Path],
    modules: Sequence[str],
    out_dir: Path,
    *,
    timeout: float = 300.0,
) -> list[int] | None:
    """Query `lean-eval-verifier inspect spans` (`loadExts := false`) for exact theorem line counts."""
    if not modules or not build_dir.is_dir():
        return None
    out_dir.mkdir(parents=True, exist_ok=True)
    out_json = out_dir / "decl-spans.json"
    try:
        res = runner.run_verifier(
            project,
            "inspect",
            ["spans", out_json, *modules],
            lean_paths=[build_dir, *(Path(p).resolve() for p in dep_paths)],
            stdout=out_dir / "decl-spans.stdout",
            stderr=out_dir / "decl-spans.stderr",
            timeout=timeout,
            isolated=False,
        )
        if res.returncode != 0 or not out_json.is_file():
            return None
        payload = json.loads(out_json.read_text(encoding="utf-8"))
        lengths: list[int] = []
        for decl in payload.get("declarations", ()):
            if decl.get("kind") != "theorem":
                continue
            origin = decl.get("origin") or {}
            if not origin.get("user_written", False):
                continue
            rng = origin.get("range")
            if isinstance(rng, dict) and isinstance(rng.get("start_line"), int) and isinstance(rng.get("end_line"), int):
                lengths.append(max(1, rng["end_line"] - rng["start_line"] + 1))
        return lengths
    except Exception:
        return None


def scan_static_quality_metrics(
    project: Path | str,
    *,
    libs: Sequence[str] | None = None,
    build_dir: Path | str | None = None,
    runner: EvalRunner | None = None,
    dep_paths: Sequence[Path] = (),
    spans_out_dir: Path | None = None,
) -> dict[str, Any]:
    """Compute deterministic structural and artifact metrics on a Lean library.

    Uses Lean's persisted `declRangeExt` (`lean-eval-verifier inspect spans`) when
    `runner` and built `.olean`s are supplied, and falls back to comment/string-stripped
    lexical scanning only for offline/unbuilt callers.
    """
    proj = Path(project).resolve()
    order, paths, _ = discover_modules(proj, libs=libs)

    total_lines = 0
    bare_simp = 0
    simp_only = 0
    sorry_tokens = 0
    max_hb_overrides = 0
    omit_count = 0

    for mod in order:
        text = paths[mod].read_text(encoding="utf-8", errors="replace")
        total_lines += len(text.splitlines())
        # Mask comments and string/char literals (non-strict so embedded DSL syntax never crashes metrics);
        # strip `@[...]` attribute blocks before counting tactic `simp` so `@[simp]` is not counted.
        clean = strip_comments(text, strict=False)
        no_attrs = _ATTR_RE.sub("", clean)
        bare_simp += len(_BARE_SIMP_RE.findall(no_attrs))
        simp_only += len(_SIMP_ONLY_RE.findall(no_attrs))
        sorry_tokens += len(_SORRY_RE.findall(clean))
        max_hb_overrides += len(_MAX_HB_RE.findall(clean))
        omit_count += len(_OMIT_RE.findall(clean))

    lib_dir = (
        Path(build_dir).resolve()
        if build_dir is not None
        else (proj / ".lake" / "build" / "lib" / "lean").resolve()
    )

    proof_lengths: list[int] | None = None
    span_source = "lexical_fallback"
    if runner is not None and spans_out_dir is not None and lib_dir.is_dir():
        proof_lengths = _lean_theorem_line_spans(runner, proj, lib_dir, dep_paths, order, spans_out_dir)
        if proof_lengths is not None:
            span_source = "lean_decl_range_ext"

    if proof_lengths is None:
        proof_lengths = []
        for mod in order:
            text = paths[mod].read_text(encoding="utf-8", errors="replace")
            for decl in declarations(text):
                proof_lines = max(1, len(decl["proof"].splitlines())) if decl["proof"] else 0
                proof_lengths.append(proof_lines)

    long_proofs = sum(1 for n in proof_lengths if n > 50)
    olean_bytes = 0
    olean_server_bytes = 0
    olean_private_bytes = 0
    if lib_dir.is_dir():
        for mod in order:
            base = lib_dir / Path(*mod.split("."))
            p_pub = base.with_suffix(".olean")
            p_srv = base.with_suffix(".olean.server")
            p_prv = base.with_suffix(".olean.private")
            if p_pub.is_file():
                olean_bytes += p_pub.stat().st_size
            if p_srv.is_file():
                olean_server_bytes += p_srv.stat().st_size
            if p_prv.is_file():
                olean_private_bytes += p_prv.stat().st_size

    return {
        "decl_span_source": span_source,
        "lean_file_count": len(order),
        "total_lines": total_lines,
        "theorem_count": len(proof_lengths),
        "long_proof_count": long_proofs,
        "max_proof_lines": max(proof_lengths) if proof_lengths else 0,
        "median_proof_lines": statistics.median(proof_lengths) if proof_lengths else 0,
        "bare_simp_count": bare_simp,
        "simp_only_count": simp_only,
        "sorry_token_count": sorry_tokens,
        "max_heartbeats_override_count": max_hb_overrides,
        "omit_count": omit_count,
        "olean_total_bytes": olean_bytes,
        "olean_server_bytes": olean_server_bytes,
        "olean_private_bytes": olean_private_bytes,
    }


def diff_static_quality_metrics(
    before: dict[str, Any],
    after: dict[str, Any],
) -> dict[str, Any]:
    """Return `before`, `after`, and numeric `delta` (`after - before`) for every metric."""
    same_span_source = before.get("decl_span_source") == after.get("decl_span_source")
    delta: dict[str, int | float | None] = {}
    for key, val in after.items():
        if key in _SPAN_DERIVED_METRICS and not same_span_source:
            delta[key] = None
            continue
        prev = before.get(key)
        if isinstance(val, (int, float)) and not isinstance(val, bool) and isinstance(prev, (int, float)):
            delta[key] = val - prev
    return {"before": before, "after": after, "delta": delta}


def run_lint_check(
    runner: EvalRunner,
    project: Path | str,
    output_dir: Path | str,
    *,
    modules: Sequence[str] = (),
    timeout: float = 900.0,
    isolated: bool = False,
) -> dict[str, Any]:
    """Run `lake lint` on `project` and summarize exit status and warning/error counts."""
    proj = Path(project).resolve()
    out = Path(output_dir).resolve()
    out.mkdir(parents=True, exist_ok=True)
    stdout = out / "lint.stdout"
    stderr = out / "lint.stderr"
    args: list[str] = ["lint", *modules]
    res = runner.run_lake(
        proj,
        args,
        stdout=stdout,
        stderr=stderr,
        timeout=timeout,
        isolated=isolated,
        rw_lake=True,
    )
    combined = (
        stdout.read_text(encoding="utf-8", errors="replace")
        + "\n"
        + stderr.read_text(encoding="utf-8", errors="replace")
    )
    warnings = len(_LINT_WARN_RE.findall(combined))
    errors = len(_LINT_ERR_RE.findall(combined))
    not_configured = res.returncode != 0 and (
        "no lint driver" in combined.lower() or "invalid lint driver" in combined.lower()
    )
    return {
        "ok": res.returncode == 0 or not_configured,
        "configured": not not_configured,
        "returncode": res.returncode,
        "timed_out": res.timed_out,
        "wall_seconds": res.wall_seconds,
        "warning_count": warnings,
        "error_count": errors,
        "log_tail": combined.strip()[-2000:],
    }


def run_shake_check(
    runner: EvalRunner,
    project: Path | str,
    output_dir: Path | str,
    *,
    modules: Sequence[str] = (),
    timeout: float = 900.0,
    isolated: bool = False,
) -> dict[str, Any]:
    """Run Lean 4's `lake shake` to measure redundant/unused imports without modifying files."""
    proj = Path(project).resolve()
    out = Path(output_dir).resolve()
    out.mkdir(parents=True, exist_ok=True)
    stdout = out / "shake.stdout"
    stderr = out / "shake.stderr"
    args: list[str] = ["shake", *modules]
    res = runner.run_lake(
        proj,
        args,
        stdout=stdout,
        stderr=stderr,
        timeout=timeout,
        isolated=isolated,
        rw_lake=True,
    )
    combined = (
        stdout.read_text(encoding="utf-8", errors="replace")
        + "\n"
        + stderr.read_text(encoding="utf-8", errors="replace")
    )
    remove_lines = [ln.strip() for ln in combined.splitlines() if "remove `import " in ln]
    add_lines = [ln.strip() for ln in combined.splitlines() if "add `import " in ln]
    return {
        "ok": res.returncode == 0,
        "returncode": res.returncode,
        "timed_out": res.timed_out,
        "wall_seconds": res.wall_seconds,
        "removable_import_count": len(remove_lines),
        "suggested_add_count": len(add_lines),
        "log_tail": combined.strip()[-2000:],
    }


def run_lake_check(
    runner: EvalRunner,
    project: Path | str,
    output_dir: Path | str,
    *,
    paranoid: bool = False,
    disable_nested_sandbox: bool = False,
    timeout: float = 900.0,
    isolated: bool = False,
) -> dict[str, Any]:
    """Run Lean 4.35+'s built-in `lake check` (with optional `--paranoid` independent kernels)."""
    proj = Path(project).resolve()
    out = Path(output_dir).resolve()
    out.mkdir(parents=True, exist_ok=True)
    stdout = out / "lake-check.stdout"
    stderr = out / "lake-check.stderr"
    args: list[str] = ["check"]
    if paranoid:
        args.append("--paranoid")
    if disable_nested_sandbox or isolated:
        # When already inside Apptainer `--isolated`, nested bubblewrap is unavailable.
        args.append("--inadvisably-no-sandbox")
    res = runner.run_lake(
        proj,
        args,
        stdout=stdout,
        stderr=stderr,
        timeout=timeout,
        isolated=isolated,
        rw_lake=True,
    )
    combined = (
        stdout.read_text(encoding="utf-8", errors="replace")
        + "\n"
        + stderr.read_text(encoding="utf-8", errors="replace")
    )
    return {
        "ok": res.returncode == 0,
        "returncode": res.returncode,
        "timed_out": res.timed_out,
        "paranoid": paranoid,
        "wall_seconds": res.wall_seconds,
        "log_tail": combined.strip()[-2000:],
    }


def run_import_clash_check(
    runner: EvalRunner,
    project: Path | str,
    build_dir: Path | str,
    dep_paths: Sequence[Path],
    extra_imports: Sequence[str],
    output_dir: Path | str,
    *,
    libs: Sequence[str] | None = None,
    timeout: float = 300.0,
    isolated: bool = False,
) -> dict[str, Any]:
    """Compile a scratch file importing the candidate library alongside `extra_imports`.

    Catches `environment already contains ...` declaration clashes when a library
    is imported together with Mathlib or another upstream library.
    """
    proj = Path(project).resolve()
    out = Path(output_dir).resolve()
    out.mkdir(parents=True, exist_ok=True)
    roots = [name for name, _ in discover_library_roots(proj, libs=libs)]
    all_imports = list(dict.fromkeys([*roots, *extra_imports]))

    stage_dir = out / "clash-work"
    assert_safe_stage_path(stage_dir, within=out)
    stage_dir.mkdir(parents=True, exist_ok=True)
    probe_lean = stage_dir / "EvalImportClash.lean"
    probe_olean = stage_dir / "EvalImportClash.olean"
    assert_safe_stage_path(probe_lean, within=stage_dir)
    assert_safe_stage_path(probe_olean, within=stage_dir)
    probe_lean.write_text("\n".join(f"import {m}" for m in all_imports) + "\n", encoding="utf-8")

    stdout = out / "clash.stdout"
    stderr = out / "clash.stderr"
    run_kwargs: dict[str, Any] = {
        "lean_paths": [Path(build_dir).resolve(), *(Path(p).resolve() for p in dep_paths)],
        "cwd": proj,
        "stdout": stdout,
        "stderr": stderr,
        "timeout": timeout,
        "isolated": isolated,
        "rw_lake": False,
    }
    if isolated:
        try:
            params = inspect.signature(runner.run_lean).parameters
            if "rw_binds" in params or any(p.kind == inspect.Parameter.VAR_KEYWORD for p in params.values()):
                run_kwargs["rw_binds"] = [stage_dir]
        except (TypeError, ValueError):
            pass
    try:
        res = runner.run_lean(
            proj,
            ["-j1", "--root", stage_dir, "-o", probe_olean, probe_lean],
            **run_kwargs,
        )
    finally:
        if isolated:
            if stage_dir.is_symlink():
                stage_dir.unlink(missing_ok=True)
            else:
                shutil.rmtree(stage_dir, ignore_errors=True)

    combined = (
        stdout.read_text(encoding="utf-8", errors="replace")
        + "\n"
        + stderr.read_text(encoding="utf-8", errors="replace")
    )
    clashes = [
        line.strip()
        for line in combined.splitlines()
        if "environment already contains" in line or "already declared" in line
    ]
    return {
        "ok": res.returncode == 0 and not clashes,
        "returncode": res.returncode,
        "imports_checked": all_imports,
        "clashes": clashes[:50],
        "log_tail": combined.strip()[-2000:],
    }
