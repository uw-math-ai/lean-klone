"""Exported API-surface consumer probe for candidate Lean modules.

Compiles a standalone consumer file (`EvalApiProbe.lean`) that publicly imports
only the changed modules (never `import all`) and verifies that every original
non-private, user-written protected declaration remains publicly visible and —
for computable, safe `def` declarations — still computable in the exported
interface.
"""

from __future__ import annotations

import inspect
from pathlib import Path
import shutil
from typing import Any, Collection, Mapping, Sequence

from .runner import EvalRunner
from .semantic_compare import protected_declarations
from .validate_helpers import error_excerpt

_SKIP_KINDS: frozenset[str] = frozenset({"axiom", "quot", "quotient"})
_INTERNAL_MARKERS: tuple[str, ...] = (
    "._private.",
    "._@.",
    "._hyg.",
    "._native.",
    "._unsafe_rec",
    "._proof_",
    "._closed_",
    "._cstage",
    "._match_",
    "._sunfold",
    "._redArg",
    "._auxRec",
    "._lambda_",
)


def _escape_lean_name(name: str) -> str:
    return "_root_." + ".".join(f"«{seg}»" for seg in name.split("."))


def _uses_module_system(cand_build: Path, modules: Sequence[str]) -> bool:
    for mod in modules:
        rel = Path(*mod.split("."))
        if (cand_build / (rel.as_posix() + ".olean.private")).is_file():
            return True
    return False
def _is_internal_name(name: str) -> bool:
    if not name or name.startswith("_private.") or name.startswith("_"):
        return True
    return any(tok in name for tok in _INTERNAL_MARKERS)


def _accepts_kwarg(fn: Any, param_name: str) -> bool:
    try:
        params = inspect.signature(fn).parameters
    except (TypeError, ValueError):
        return False
    return param_name in params or any(
        p.kind == inspect.Parameter.VAR_KEYWORD for p in params.values()
    )


def _collect_probed_declarations(
    orig_export: Mapping[str, Any],
    changed_modules: Sequence[str],
    discharged_names: Collection[str],
) -> list[dict[str, Any]]:
    decls = orig_export.get("declarations") or ()
    if not decls:
        return []
    protected = protected_declarations(dict(orig_export))
    changed_set = set(changed_modules)
    discharged_set = set(discharged_names)

    probed: list[dict[str, Any]] = []
    for decl in decls:
        name = str(decl.get("name", ""))
        if name not in protected or name in discharged_set:
            continue
        if decl.get("module") not in changed_set:
            continue
        origin = decl.get("origin") or {}
        if origin.get("user_written") is not True:
            continue
        if decl.get("kind") in _SKIP_KINDS:
            continue
        if decl.get("exported") is False:
            continue
        if _is_internal_name(name):
            continue
        probed.append(decl)

    probed.sort(key=lambda d: (str(d.get("module", "")), str(d.get("name", ""))))
    return probed


def run_exported_api_probe(
    runner: EvalRunner,
    cand_src: Path,
    cand_build: Path,
    dep_paths: Sequence[Path],
    orig_export: Mapping[str, Any],
    changed_modules: Sequence[str],
    out_dir: Path,
    *,
    discharged_names: Collection[str] = (),
    timeout: float = 300.0,
    isolated: bool = False,
) -> dict[str, Any]:
    """Verify public visibility and computability of changed modules' exported API."""
    probed = _collect_probed_declarations(orig_export, changed_modules, discharged_names)
    if not probed:
        return {"ok": True, "skipped": True, "probed_count": 0}

    out = Path(out_dir).resolve()
    out.mkdir(parents=True, exist_ok=True)
    stage_dir = out / "stage"
    if stage_dir.exists() or stage_dir.is_symlink():
        if stage_dir.is_symlink():
            stage_dir.unlink()
        else:
            shutil.rmtree(stage_dir, ignore_errors=True)
    stage_dir.mkdir(parents=True, exist_ok=True)

    import_mods = list(dict.fromkeys(changed_modules))
    use_module = _uses_module_system(Path(cand_build).resolve(), import_mods)
    lines: list[str] = []
    if use_module:
        lines.extend(["module", ""])
        lines.extend(f"public import {mod}" for mod in import_mods)
    else:
        lines.extend(f"import {mod}" for mod in import_mods)
    lines.append("")

    computable_count = 0
    for idx, decl in enumerate(probed):
        origin = decl.get("origin") or {}
        if use_module and origin.get("meta") is True:
            continue
        ref = _escape_lean_name(str(decl["name"]))
        lines.append(f"#check @{ref}")
        if (
            decl.get("kind") == "def"
            and decl.get("noncomputable") is False
            and decl.get("unsafe") is False
            and origin.get("meta") is not True
        ):
            lines.append(f"private def _eval_api_comp_{idx} := @{ref}")
            computable_count += 1

    probe_lean = stage_dir / "EvalApiProbe.lean"
    probe_olean = stage_dir / "EvalApiProbe.olean"
    probe_lean.write_text("\n".join(lines) + "\n", encoding="utf-8")

    proj = Path(cand_src).resolve()
    stdout = out / "api-probe.stdout"
    stderr = out / "api-probe.stderr"
    run_kwargs: dict[str, Any] = {
        "lean_paths": [Path(cand_build).resolve(), *(Path(p).resolve() for p in dep_paths)],
        "cwd": proj,
        "stdout": stdout,
        "stderr": stderr,
        "timeout": timeout,
        "isolated": isolated,
    }
    if isolated and _accepts_kwarg(runner.run_lean, "rw_binds"):
        run_kwargs["rw_binds"] = [stage_dir]

    res = runner.run_lean(
        proj,
        ["-j1", "--root", stage_dir, "-o", probe_olean, probe_lean],
        **run_kwargs,
    )
    excerpt = error_excerpt(stdout, stderr) if res.returncode != 0 else ""
    return {
        "ok": res.returncode == 0,
        "skipped": False,
        "probed_count": len(probed),
        "computable_probed_count": computable_count,
        "modules_imported": import_mods,
        "returncode": res.returncode,
        "timed_out": res.timed_out,
        "wall_seconds": res.wall_seconds,
        "excerpt": excerpt,
    }


__all__ = ["run_exported_api_probe"]
