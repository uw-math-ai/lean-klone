"""Kernel-export comparison, definitional-equality discharge, and extension checks.

Runs compiled `lean-eval-verifier` subcommands (`inspect`, `defeq`, `env-check`)
and re-exports all structural comparison primitives from `.semantic_compare`.

Security invariants (fail-closed):
  - `DefEq.lean` receives a compacted expression DAG plus fixed generated
    reference support under fresh names, never mapping generated helpers to
    candidate helpers by name.
  - `EnvCheck.lean` filters diffs against an explicit allowlist of benign
    metadata/codegen extensions; any unknown or sensitive extension fails closed.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Collection, Sequence

from .project import save_json
from .runner import EvalRunner
from .semantic_compare import (
    CORE_CODEGEN_EXTENSIONS,
    PERMITTED_EXTENSIONS,
    Export,
    _CHILD_POSITIONS,
    _ELAB_API_TYPES,
    _referenced_constants,
    alias_map,
    compare,
    digest,
    generated,
    is_invalid_extension_change,
    is_sensitive_extension,
    match_declarations,
    private_name,
    protected_declarations,
    validate_export,
    value_exempt_implementations,
)
from .verifier_client import EnvHandle, VerifierSession


def run_inspector(
    runner: EvalRunner,
    project: Path | str,
    build_dir: Path | str,
    dep_paths: Sequence[Path],
    output_path: Path | str,
    modules: Sequence[str],
    *,
    mode: str = "export",
    skip_replay: bool = False,
    session: VerifierSession | None = None,
    env_handle: EnvHandle | None = None,
    timeout: float = 900.0,
) -> dict[str, Any]:
    """Run compiled `lean-eval-verifier inspect` (core-only, `loadExts := false`)."""
    out = Path(output_path).resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    if session is not None and env_handle is not None:
        return session.inspect(
            env_handle,
            mode,
            out,
            modules,
            skip_replay=skip_replay,
            timeout=timeout,
        )
    stdout = out.with_suffix(".stdout")
    stderr = out.with_suffix(".stderr")
    lean_paths = [Path(build_dir).resolve(), *(Path(p).resolve() for p in dep_paths)]
    eff_mode = "export_no_replay" if (skip_replay and mode == "export") else mode
    res = runner.run_verifier(
        Path(project).resolve(),
        "inspect",
        [eff_mode, out, *modules],
        lean_paths=lean_paths,
        stdout=stdout,
        stderr=stderr,
        timeout=timeout,
        isolated=False,
    )
    save_json(out.with_suffix(".process.json"), res.to_dict())
    if res.returncode != 0 or not out.is_file():
        raise RuntimeError(f"verifier inspect ({mode}) failed (rc={res.returncode}); see {stdout} and {stderr}")
    return json.loads(out.read_text(encoding="utf-8"))


def _build_defeq_request(
    original: dict[str, Any],
    current: dict[str, Any],
    changes: Sequence[dict[str, Any]],
    pairs: Sequence[tuple[str, str]] | Sequence[Sequence[str]],
) -> tuple[dict[str, Any], list[str]]:
    """Build a compacted `DefEq.lean` request with fixed generated reference support.

    Generated helpers referenced by checked declarations are exported in `support`
    and restored under fresh evaluator-only names inside `DefEq.lean` instead of
    being renamed to candidate constants by name.
    """
    aliases = alias_map(pairs)
    matching = match_declarations(original, current)
    declarations = {d["name"]: d for d in original["declarations"]}
    current_decls = {d["name"]: d for d in current["declarations"]}

    checks: list[dict[str, Any]] = []
    for change in changes:
        if change["change"] == "missing_declaration":
            continue
        d = declarations[change["name"]]
        fields = [f for f in change["fields"] if f in ("type", "value")]
        if d["kind"] == "recursor" and "extra" in change["fields"] and "type" not in fields:
            fields.append("type")
        if fields:
            checks.append(
                {
                    "levels": d["levels"],
                    "type": d["type"],
                    "value": d["value"],
                    "original_name": d["name"],
                    "name": matching[d["name"]],
                    "fields": fields,
                }
            )
    if not checks:
        return {"nodes": [], "renamings": [], "checks": [], "support": []}, []

    # Collect fixed generated support reachable from checked fields.
    protected = protected_declarations(original)
    support: dict[str, dict[str, Any]] = {}
    pending = [c[k] for c in checks for k in ("type", "value") if c[k] is not None]
    seen: set[int] = set()
    while pending:
        idx = pending.pop()
        if idx in seen:
            continue
        seen.add(idx)
        node = original["nodes"][idx]
        tag = node[0]
        if tag == "const" and node[1] in declarations:
            d = declarations[node[1]]
            if (
                generated(d)
                and d["name"] not in protected
                and d["kind"] in ("def", "opaque", "theorem")
                and d["name"] not in support
            ):
                support[d["name"]] = {
                    k: d[k] for k in ("name", "levels", "type", "value", "kind", "unsafe")
                }
                pending.append(d["type"])
                if d["value"] is not None:
                    pending.append(d["value"])
        for pos in _CHILD_POSITIONS.get(tag, ()):
            pending.append(node[pos])

    # Compact expression DAG to only nodes reachable from checks and support.
    compact_nodes: list[list[Any]] = []
    node_map: dict[int, int] = {}

    def compact(index: int) -> int:
        if index in node_map:
            return node_map[index]
        node = list(original["nodes"][index])
        for pos in _CHILD_POSITIONS.get(node[0], ()):
            node[pos] = compact(node[pos])
        node_map[index] = len(compact_nodes)
        compact_nodes.append(node)
        return node_map[index]

    for sup in support.values():
        sup["type"] = compact(sup["type"])
        if sup["value"] is not None:
            sup["value"] = compact(sup["value"])
    for chk in checks:
        chk["type"] = compact(chk["type"])
        if chk["value"] is not None:
            chk["value"] = compact(chk["value"])

    # Map authenticated deprecations and non-support matched declarations; never map
    # generated support helpers to candidate names.
    renamings: dict[str, str] = dict(aliases)
    for d in original["declarations"]:
        name = d["name"]
        if name in support:
            continue
        target = matching.get(name)
        if target is not None:
            renamings[name] = target

    # Load only the modules supplying checked declarations and referenced candidate constants.
    comp_modules: set[str] = set()
    for chk in checks:
        cand_decl = current_decls.get(chk["name"])
        if cand_decl and cand_decl.get("module"):
            comp_modules.add(cand_decl["module"])
        elif declarations[chk["original_name"]].get("module"):
            comp_modules.add(declarations[chk["original_name"]]["module"])
    for node in compact_nodes:
        if node[0] in ("const", "proj"):
            mapped = renamings.get(node[1], node[1])
            cand_decl = current_decls.get(mapped)
            if cand_decl and cand_decl.get("module"):
                comp_modules.add(cand_decl["module"])
    if not comp_modules:
        comp_modules.update(current.get("modules", ()))

    request = {
        "nodes": compact_nodes,
        "renamings": list(renamings.items()),
        "checks": checks,
        "support": list(support.values()),
    }
    return request, sorted(comp_modules)


def resolve_kernel_equalities(
    original: dict[str, Any],
    current: dict[str, Any],
    runner: EvalRunner,
    project: Path | str,
    build_dir: Path | str,
    dep_paths: Sequence[Path],
    output_dir: Path | str,
    *,
    pairs: Sequence[tuple[str, str]] | Sequence[Sequence[str]] = (),
    preserve_public_names: bool = False,
    registered_implementations: Collection[str] = (),
    session: VerifierSession | None = None,
    env_handle: EnvHandle | None = None,
    timeout: float = 900.0,
) -> dict[str, Any]:
    """Run structural comparison, then discharge remaining type/value diffs via `DefEq.lean`."""
    orig_copy = original
    if preserve_public_names:
        # Optional legacy mode: preserve non-internal public generated names (e.g. eq_1),
        # while never overriding compiler-internal proof helpers.
        orig_copy = dict(original)
        orig_copy["declarations"] = [
            (
                dict(d, explicit_original_name=True)
                if not d["name"].startswith("_private.")
                and "._@." not in d["name"]
                and "._proof_" not in d["name"]
                else d
            )
            for d in original["declarations"]
        ]

    result = compare(
        orig_copy,
        current,
        pairs,
        registered_implementations=registered_implementations,
    )
    changes = result["changed_declarations"]
    if not changes:
        return result

    request, comp_modules = _build_defeq_request(orig_copy, current, changes, pairs)
    checks = request["checks"]
    if not checks:
        return result

    out_dir = Path(output_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    request_path = out_dir / "defeq-request.json"
    answer_path = out_dir / "defeq.json"
    save_json(request_path, request)

    lean_paths = [Path(build_dir).resolve(), *(Path(p).resolve() for p in dep_paths)]
    can_reuse = (
        session is not None
        and env_handle is not None
        and set(comp_modules).issubset(set(env_handle.modules))
    )
    if can_reuse:
        assert session is not None and env_handle is not None
        answers = session.defeq(env_handle, request_path, answer_path, timeout=timeout)
    else:
        res = runner.run_verifier(
            Path(project).resolve(),
            "defeq",
            [request_path, answer_path, *comp_modules],
            lean_paths=lean_paths,
            stdout=answer_path.with_suffix(".stdout"),
            stderr=answer_path.with_suffix(".stderr"),
            timeout=timeout,
            isolated=False,
            ro_binds=[out_dir],
        )
        save_json(answer_path.with_suffix(".process.json"), res.to_dict())
        if res.returncode != 0 or not answer_path.is_file():
            raise RuntimeError(f"verifier defeq failed (rc={res.returncode}); see {answer_path.with_suffix('.stderr')}")
        answers = json.loads(answer_path.read_text(encoding="utf-8"))
    by_name = {r["original_name"]: r for r in answers}
    if set(by_name) != {r["original_name"] for r in checks}:
        raise ValueError("Incomplete kernel equality output from DefEq.lean")

    decls = {d["name"]: d for d in orig_copy["declarations"]}
    remaining: list[dict[str, Any]] = []
    discharged: list[str] = []
    for change in changes:
        row = by_name.get(change["name"])
        fields = list(change.get("fields", []))
        if row:
            equal = {r["field"]: r["equal"] is True for r in row["fields"]}
            fields = [f for f in fields if not equal.get(f, False)]
            if decls[change["name"]]["kind"] == "recursor" and equal.get("type") and "extra" in fields:
                fields.remove("extra")
        if change["change"] == "missing_declaration" or fields:
            errors = (
                {f["field"]: f["error"] for f in row["fields"] if f.get("error")}
                if row
                else {}
            )
            reason = (
                change["change"]
                if change["change"] == "missing_declaration"
                else ("reference_not_representable_in_target" if errors else "not_definitionally_equal")
            )
            remaining.append(
                dict(change, fields=fields, change=reason, kernel_comparison_errors=errors)
            )
        else:
            discharged.append(change["name"])

    result["structural_changed_declarations"] = changes
    result["changed_declarations"] = remaining
    result["kernel_defeq"] = {
        "checks": len(checks),
        "generated_support": len(request["support"]),
        "request_nodes": len(request["nodes"]),
        "comparison_modules": comp_modules,
        "discharged_declarations": discharged,
    }
    result["ok"] = (
        not remaining
        and not result["shadowed_dependencies"]
        and not result["new_axioms"]
        and not result["axiom_type_mismatches"]
        and not result["forbidden_axioms"]
        and not result["missing_constants"]
        and result["kernel_replay"]["ok"]
    )
    return result


def run_env_check(
    runner: EvalRunner,
    project: Path | str,
    ref_build_dir: Path | str,
    cand_build_dir: Path | str,
    output_path: Path | str,
    modules: Sequence[str],
    *,
    added_modules: Sequence[str] = (),
    dep_paths: Sequence[Path] = (),
    session: VerifierSession | None = None,
    timeout: float = 900.0,
) -> dict[str, Any]:
    """Run compiled `lean-eval-verifier env-check` and filter diffs against benign extensions."""
    out = Path(output_path).resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    if session is not None:
        data = session.env_check(
            ref_build_dir,
            cand_build_dir,
            out,
            modules,
            added_modules=added_modules,
            timeout=timeout,
        )
    else:
        cli_args: list[str | Path] = [
            Path(ref_build_dir).resolve(),
            Path(cand_build_dir).resolve(),
            out,
            *modules,
        ]
        if added_modules:
            cli_args.extend(["--added", *added_modules])
        res = runner.run_verifier(
            Path(project).resolve(),
            "env-check",
            cli_args,
            lean_paths=[*(Path(p).resolve() for p in dep_paths)],
            stdout=out.with_suffix(".stdout"),
            stderr=out.with_suffix(".stderr"),
            timeout=timeout,
            isolated=False,
            ro_binds=[Path(ref_build_dir).resolve(), Path(cand_build_dir).resolve()],
        )
        save_json(out.with_suffix(".process.json"), res.to_dict())
        if res.returncode != 0 or not out.is_file():
            raise RuntimeError(f"verifier env-check failed (rc={res.returncode}); see {out.with_suffix('.stderr')}")
        data = json.loads(out.read_text(encoding="utf-8"))
    raw_changes = data.get("changes", [])
    invalid = [row for row in raw_changes if is_invalid_extension_change(row)]
    data["extension_changes"] = raw_changes
    data["invalid_extensions"] = invalid
    data["ok"] = len(invalid) == 0
    save_json(out, data)
    return data


__all__ = [
    "CORE_CODEGEN_EXTENSIONS",
    "Export",
    "PERMITTED_EXTENSIONS",
    "_CHILD_POSITIONS",
    "_ELAB_API_TYPES",
    "_build_defeq_request",
    "_referenced_constants",
    "alias_map",
    "compare",
    "digest",
    "generated",
    "is_invalid_extension_change",
    "is_sensitive_extension",
    "match_declarations",
    "private_name",
    "protected_declarations",
    "resolve_kernel_equalities",
    "run_env_check",
    "run_inspector",
    "validate_export",
    "value_exempt_implementations",
]
