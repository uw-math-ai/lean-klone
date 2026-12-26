"""One-way entailment and verified-deduplication discharge via `Entailment.lean`.

Discharges unresolved theorem changes from `semantic.compare` / `DefEq.lean` when
every original theorem statement `T_old` is still mechanically provable in the
candidate environment without `sorryAx` or forbidden axioms:
  - `duplicate`: an existing lemma in the candidate environment (or imported
    Mathlib/upstream library) has the exact alpha-type of `T_old`.
  - `strengthened`: the matched candidate theorem `T_new` instantiates directly
    to `T_old` (e.g. dropped hypotheses or weakened typeclasses), certified by
    `Lean.Kernel.check`.
  - `compat_proof`: an explicit compatibility witness declaration in a checked
    compatibility module proves `T_old` with clean axioms.

Computational definitions (`def`, `inductive`, `structure`, `opaque`) are never
weakened by entailment and remain subject to `DefEq` equality.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Mapping, Sequence

from .project import save_json
from .runner import EvalRunner
from .semantic import _CHILD_POSITIONS, alias_map, generated, match_declarations
from .verifier_client import EnvHandle, VerifierSession


def _build_entailment_request(
    original: dict[str, Any],
    current: dict[str, Any],
    changes: Sequence[dict[str, Any]],
    pairs: Sequence[tuple[str, str]] | Sequence[Sequence[str]],
    *,
    compat_map: Mapping[str, str] = (),
    extra_modules: Sequence[str] = (),
) -> tuple[dict[str, Any], list[str]]:
    aliases = alias_map(pairs)
    matching = match_declarations(original, current)
    declarations = {d["name"]: d for d in original["declarations"]}
    current_decls = {d["name"]: d for d in current["declarations"]}

    checks: list[dict[str, Any]] = []
    for change in changes:
        name = change["name"]
        d = declarations.get(name)
        if d is None or d["kind"] != "theorem":
            continue
        is_missing = change["change"] == "missing_declaration"
        is_type_only = (not is_missing) and set(change.get("fields", ())) == {"type"}
        if not (is_missing or is_type_only):
            continue
        row: dict[str, Any] = {
            "original_name": name,
            "levels": d["levels"],
            "type": d["type"],
        }
        if name in matching:
            row["candidate_name"] = matching[name]
        if name in compat_map:
            row["compat_name"] = compat_map[name]
        checks.append(row)

    if not checks:
        return {"nodes": [], "renamings": [], "checks": [], "support": [], "allowed_axioms": []}, []

    # Collect fixed generated support reachable from checked theorem types.
    support: dict[str, dict[str, Any]] = {}
    pending = [c["type"] for c in checks]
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
            if generated(d) and d["kind"] in ("def", "opaque", "theorem") and d["name"] not in support:
                support[d["name"]] = {
                    k: d[k] for k in ("name", "levels", "type", "value", "kind", "unsafe")
                }
                pending.append(d["type"])
                if d["value"] is not None:
                    pending.append(d["value"])
        for pos in _CHILD_POSITIONS.get(tag, ()):
            pending.append(node[pos])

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

    renamings: dict[str, str] = dict(aliases)
    for d in original["declarations"]:
        name = d["name"]
        if name in support:
            continue
        target = matching.get(name)
        if target is not None:
            renamings[name] = target

    allowed_axioms = sorted(
        (
            {"propext", "Quot.sound", "Classical.choice"}
            | set(original.get("axioms", ()))
            | set(original.get("original_allowed_axioms", ()))
        )
        - {"sorryAx"}
    )

    # Load all candidate modules + any compat modules so alpha-duplicate search sees the
    # entire candidate library and its imported Mathlib/upstream dependencies.
    load_modules = sorted(set(current.get("modules", ())) | set(extra_modules))
    for node in compact_nodes:
        if node[0] in ("const", "proj"):
            mapped = renamings.get(node[1], node[1])
            cand_decl = current_decls.get(mapped)
            if cand_decl and cand_decl.get("module"):
                load_modules = sorted(set(load_modules) | {cand_decl["module"]})

    request = {
        "nodes": compact_nodes,
        "renamings": list(renamings.items()),
        "checks": checks,
        "support": list(support.values()),
        "allowed_axioms": allowed_axioms,
    }
    return request, load_modules


def resolve_entailments(
    semantic_result: dict[str, Any],
    original: dict[str, Any],
    current: dict[str, Any],
    runner: EvalRunner,
    project: Path | str,
    build_dir: Path | str,
    dep_paths: Sequence[Path],
    output_dir: Path | str,
    *,
    pairs: Sequence[tuple[str, str]] | Sequence[Sequence[str]] = (),
    compat_map: Mapping[str, str] = (),
    extra_modules: Sequence[str] = (),
    session: VerifierSession | None = None,
    env_handle: EnvHandle | None = None,
    timeout: float = 900.0,
) -> dict[str, Any]:
    """Discharge remaining theorem changes via `Entailment.lean` (strengthening / dedup / compat)."""
    result = dict(semantic_result)
    changes = list(result.get("changed_declarations", ()))
    if not changes:
        result["entailment"] = {
            "checks": 0,
            "strengthened": [],
            "duplicates": [],
            "compat_proofs": [],
            "binders_dropped_total": 0,
        }
        return result

    request, load_modules = _build_entailment_request(
        original,
        current,
        changes,
        pairs,
        compat_map=compat_map,
        extra_modules=extra_modules,
    )
    checks = request["checks"]
    if not checks:
        result["entailment"] = {
            "checks": 0,
            "strengthened": [],
            "duplicates": [],
            "compat_proofs": [],
            "binders_dropped_total": 0,
        }
        return result

    out_dir = Path(output_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    request_path = out_dir / "entailment-request.json"
    answer_path = out_dir / "entailment.json"
    save_json(request_path, request)

    lean_paths = [Path(build_dir).resolve(), *(Path(p).resolve() for p in dep_paths)]
    can_reuse = (
        session is not None
        and env_handle is not None
        and set(load_modules).issubset(set(env_handle.modules))
    )
    if can_reuse:
        assert session is not None and env_handle is not None
        answers = session.entail(env_handle, request_path, answer_path, timeout=timeout)
    else:
        res = runner.run_verifier(
            Path(project).resolve(),
            "entail",
            [request_path, answer_path, *load_modules],
            lean_paths=lean_paths,
            stdout=answer_path.with_suffix(".stdout"),
            stderr=answer_path.with_suffix(".stderr"),
            timeout=timeout,
            isolated=False,
            ro_binds=[out_dir],
        )
        save_json(answer_path.with_suffix(".process.json"), res.to_dict())
        if res.returncode != 0 or not answer_path.is_file():
            raise RuntimeError(
                f"verifier entail failed (rc={res.returncode}); see {answer_path.with_suffix('.stderr')}"
            )
        answers = json.loads(answer_path.read_text(encoding="utf-8"))
    by_name = {r["original_name"]: r for r in answers}
    if set(by_name) != {c["original_name"] for c in checks}:
        raise ValueError("Incomplete entailment output from Entailment.lean")

    remaining: list[dict[str, Any]] = []
    strengthened: list[dict[str, Any]] = []
    duplicates: list[dict[str, Any]] = []
    compat_proofs: list[dict[str, Any]] = []
    binders_dropped_total = 0

    for change in changes:
        ans = by_name.get(change["name"])
        if ans and ans.get("discharged") is True:
            method = ans.get("method", "")
            record = {
                "name": change["name"],
                "witness": ans.get("witness", ""),
                "old_binders": ans.get("old_binders"),
                "new_binders": ans.get("new_binders"),
            }
            if method == "strengthened":
                old_b = ans.get("old_binders")
                new_b = ans.get("new_binders")
                dropped = (old_b - new_b) if (isinstance(old_b, int) and isinstance(new_b, int)) else 0
                record["binders_dropped"] = dropped
                if dropped > 0:
                    binders_dropped_total += dropped
                strengthened.append(record)
            elif method == "duplicate":
                duplicates.append(record)
            elif method == "compat_proof":
                compat_proofs.append(record)
            else:
                remaining.append(change)
        else:
            if ans and ans.get("error"):
                remaining.append(dict(change, entailment_error=ans["error"]))
            else:
                remaining.append(change)

    result["changed_declarations"] = remaining
    result["entailment"] = {
        "checks": len(checks),
        "strengthened": strengthened,
        "duplicates": duplicates,
        "compat_proofs": compat_proofs,
        "binders_dropped_total": binders_dropped_total,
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
