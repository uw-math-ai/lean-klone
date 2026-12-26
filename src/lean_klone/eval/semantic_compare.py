"""Pure-Python structural kernel-export comparison and extension allowlist logic.

Binder names, metadata, and private module serial numbers are alpha artifacts.
Types and all computational values are compared structurally; theorem proofs
alone are free. Generated helpers are expanded when referenced, not erased.

Security invariants (fail-closed):
  - All user-written reference declarations are compared; `spec_required_names`
    can only require presence, never shrink the protected set (H2).
  - Unregistered elaborator/tactic-typed definitions are never exempt; only
    caller-authenticated registered implementations unreferenced by protected
    declarations may vary in value, and their type is still checked (H1).
  - Local axioms must match an explicit recorded type binding; name-only axiom
    entries are rejected, and hand-written `._native.native_decide.` axioms are
    forbidden (H4).
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from typing import Any, Collection, Sequence

if sys.getrecursionlimit() < 30000:
    sys.setrecursionlimit(30000)

# Benign declaration metadata and non-semantic proof/tactic attribute extensions
# that change routinely during proof edits. Semantic/elaboration-altering
# extensions (simp, instances, reducibility, protected, class, structure,
# noncomputable) and all unknown extensions fail closed.
PERMITTED_EXTENSIONS: frozenset[str] = frozenset(
    {
        "Lean.declRangeExt",
        "Lean.docStringExt",
        "Lean.Linter.lintLogExt",
        "Lean.auxRecExt",
        "Lean.noConfusionExt",
        "_private.Lean.Namespace.0.Lean.namespacesExt",
        "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt",
        "Lean.Meta.completionBlackListExt",
        "_private.Lean.DocString.Extension.0.Lean.moduleDocExt",
        "_private.Lean.ExtraModUses.0.Lean.extraModUses",
        "Lean.indirectModUseExt",
        "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt",
        "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt",
        "Lean.Meta.congrKindsExt",
        "Lean.Meta.funIndInfoExt",
        "Lean.Meta.Match.Extension.extension",
        "Lean.backwardDefeqAttr",
        "recExt",
        "sineQueNon",
        "symbolFrequency",
        "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",
        "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt",
    }
)

CORE_CODEGEN_EXTENSIONS: frozenset[str] = frozenset(
    {
        "Lean.IR.declMapExt",
        "Lean.Compiler.inlineAttrs",
        "Lean.Compiler.LCNF.baseExt",
        "Lean.Compiler.LCNF.monoExt",
        "Lean.Compiler.LCNF.impureSigExt",
        "Lean.Compiler.LCNF.monoTypeExt",
        "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt",
        "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt",
        "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt",
        "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt",
        "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt",
        "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt",
    }
)

_CHILD_POSITIONS: dict[str, tuple[int, ...]] = {
    "app": (1, 2),
    "lam": (2, 3),
    "forall": (2, 3),
    "let": (1, 2, 3),
    "proj": (3,),
}

_ELAB_API_TYPES: frozenset[str] = frozenset(
    {
        "Lean.ParserDescr",
        "Lean.Macro",
        "Lean.PrettyPrinter.Unexpander",
        "Lean.Elab.Term.TermElab",
        "Lean.Elab.Command.CommandElab",
        "Lean.Elab.Tactic.Tactic",
        "Lean.Elab.Term.TermElabM",
        "Lean.Elab.Command.CommandElabM",
        "Lean.Elab.Tactic.TacticM",
    }
)


def is_sensitive_extension(name: str) -> bool:
    return name not in PERMITTED_EXTENSIONS and name not in CORE_CODEGEN_EXTENSIONS


def is_invalid_extension_change(
    row: dict[str, Any],
    *,
    allow_implemented_by_drop: bool = False,
) -> bool:
    """Return True if an `EnvCheck.lean` diff represents a forbidden environment change."""
    ext = row.get("extension", "")
    if (
        allow_implemented_by_drop
        and ext == "Lean.Compiler.implementedByAttr"
        and row.get("candidate_entries") == 0
    ):
        return False
    return is_sensitive_extension(ext)


def private_name(name: str) -> str:
    return re.sub(r"^_private\.(.*?)\.\d+\.", r"_private.\1.", name)


def generated(declaration: dict[str, Any]) -> bool:
    """Only evaluator-exported Lean metadata classifies generated support."""
    if declaration.get("explicit_original_name"):
        return False
    return (
        declaration.get("origin", {}).get("user_written") is False
        or bool(declaration.get("spec_support_only", False))
    )


def _referenced_constants(data: dict[str, Any], root_names: Collection[str]) -> set[str]:
    """Collect constants transitively referenced by types/values of `root_names`."""
    decls = {d["name"]: d for d in data["declarations"]}
    nodes = data["nodes"]
    pending_nodes: list[int] = []
    for name in root_names:
        d = decls.get(name)
        if d is None:
            continue
        pending_nodes.append(d["type"])
        if d["value"] is not None:
            pending_nodes.append(d["value"])
        if d["kind"] == "recursor" and d["extra"]:
            for rule in d["extra"].get("rules", ()):
                pending_nodes.append(rule["rhs"])

    seen_nodes: set[int] = set()
    referenced: set[str] = set()
    while pending_nodes:
        idx = pending_nodes.pop()
        if idx in seen_nodes:
            continue
        seen_nodes.add(idx)
        node = nodes[idx]
        tag = node[0]
        if tag in ("const", "proj"):
            cname = node[1]
            if cname not in referenced:
                referenced.add(cname)
                if cname in decls:
                    cd = decls[cname]
                    pending_nodes.append(cd["type"])
                    if cd["value"] is not None:
                        pending_nodes.append(cd["value"])
        for pos in _CHILD_POSITIONS.get(tag, ()):
            pending_nodes.append(node[pos])
    return referenced


def value_exempt_implementations(
    data: dict[str, Any],
    registered_implementations: Collection[str],
    protected: Collection[str],
) -> set[str]:
    """Return the subset of caller-authenticated registered elaborators eligible for value exemption.

    H1 defense:
      1. Must be explicitly registered by the caller (e.g. from reference extension entries),
         never inferred solely from having a `TermElabM`/`TacticM` return type.
      2. Must be a `def` whose reference return head is a Lean syntax/elaboration API type.
      3. Must not be referenced by any other protected declaration's type or computational value.
      4. Only its `value` is exempt; its `type` is still checked.
    """
    if not registered_implementations:
        return set()
    reg_set = set(registered_implementations)
    candidates: set[str] = set()
    for d in data["declarations"]:
        if d["name"] not in reg_set or d["kind"] != "def":
            continue
        node = data["nodes"][d["type"]]
        while node[0] == "forall":
            node = data["nodes"][node[3]]
        while node[0] == "app":
            node = data["nodes"][node[1]]
        if node[0] == "const" and node[1] in _ELAB_API_TYPES:
            candidates.add(d["name"])
    if not candidates:
        return set()
    other_protected = set(protected) - candidates
    used_by_protected = _referenced_constants(data, other_protected)
    return candidates - used_by_protected


def alias_map(pairs: Sequence[tuple[str, str]] | Sequence[Sequence[str]]) -> dict[str, str]:
    raw: dict[str, str] = {}
    for old, new in pairs:
        raw[old] = new
    result: dict[str, str] = {}
    for old in raw:
        target = old
        seen: set[str] = set()
        while target in raw:
            if target in seen:
                raise ValueError(f"Cyclic trusted deprecation: {old}")
            seen.add(target)
            target = raw[target]
        result[old] = target
    return result


def digest(value: Any) -> str:
    return hashlib.sha256(
        json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    ).hexdigest()


class Export:
    """Normalized structural view of a kernel export with per-instance memoization."""

    def __init__(
        self,
        data: dict[str, Any],
        aliases: dict[str, str],
        owned_renamings: dict[str, str] | None = None,
        support_names: Sequence[str] | set[str] = (),
        protected_names: Collection[str] = (),
    ) -> None:
        self.data = data
        self.nodes = data["nodes"]
        self.aliases = aliases
        self.owned_renamings = owned_renamings or {}
        self.decls = {d["name"]: d for d in data["declarations"]}
        self.names: dict[str, str] = {}
        for name in self.decls:
            normalized = private_name(name)
            if normalized in self.names:
                raise ValueError(f"Private-name normalization collision: {normalized}")
            self.names[normalized] = name
        self.active: set[str] = set()
        self.support_names = set(support_names)
        self.protected_names = set(protected_names)
        self._expr_cache: dict[tuple[int, tuple[str, ...]], str] = {}
        self._helper_cache: dict[str, dict[str, Any]] = {}

    def constant(self, name: str) -> str:
        mapped = (
            self.owned_renamings.get(name, name)
            if name in self.decls
            else self.aliases.get(name, name)
        )
        return private_name(mapped)

    def level(self, level: list[Any], params: tuple[str, ...]) -> list[Any]:
        tag, *rest = level
        if tag == "param":
            if rest[0] not in params:
                raise ValueError(f"Unbound universe parameter: {rest[0]}")
            return [tag, params.index(rest[0])]
        if tag == "succ":
            return [tag, self.level(rest[0], params)]
        if tag in ("max", "imax"):
            return [tag, self.level(rest[0], params), self.level(rest[1], params)]
        if isinstance(tag, str) and tag.startswith("invalid"):
            raise ValueError(f"Invalid kernel level: {level}")
        return level

    def expr(self, idx: int, params: tuple[str, ...]) -> str:
        key = (idx, params)
        cached = self._expr_cache.get(key)
        if cached is not None:
            return cached
        node = self.nodes[idx]
        tag = node[0]
        if isinstance(tag, str) and tag.startswith("invalid"):
            raise ValueError(f"Invalid kernel expression: {node}")
        if tag == "const":
            name = node[1]
            if (
                name in self.decls
                and name not in self.protected_names
                and (generated(self.decls[name]) or name in self.support_names)
                and self.decls[name]["kind"] in ("def", "opaque")
                and name not in self.active
            ):
                target: Any = self.helper(name)
            else:
                target = self.constant(name)
            normalized: Any = [tag, target, [self.level(x, params) for x in node[2]]]
        elif tag == "sort":
            normalized = [tag, self.level(node[1], params)]
        elif tag == "app":
            normalized = [tag, self.expr(node[1], params), self.expr(node[2], params)]
        elif tag in ("lam", "forall"):
            normalized = [tag, node[1], self.expr(node[2], params), self.expr(node[3], params)]
        elif tag == "let":
            normalized = [tag, *(self.expr(x, params) for x in node[1:4])]
        elif tag == "proj":
            normalized = [tag, self.constant(node[1]), node[2], self.expr(node[3], params)]
        else:
            normalized = node
        out = digest(normalized)
        self._expr_cache[key] = out
        return out

    def helper(self, name: str) -> dict[str, Any]:
        cached = self._helper_cache.get(name)
        if cached is not None:
            return cached
        if name in self.active:
            raise ValueError(f"Cyclic generated-helper graph: {name}")
        self.active.add(name)
        try:
            out = self.declaration(self.decls[name])
        finally:
            self.active.remove(name)
        self._helper_cache[name] = out
        return out

    def declaration(self, d: dict[str, Any]) -> dict[str, Any]:
        params = tuple(d["levels"])
        extra = d["extra"]
        if extra and d["kind"] == "inductive":
            extra = dict(extra, constructors=[self.constant(x) for x in extra["constructors"]])
        if extra and d["kind"] == "recursor":
            extra = {
                "rules": [
                    dict(x, ctor=self.constant(x["ctor"]), rhs=self.expr(x["rhs"], params))
                    for x in extra["rules"]
                ]
            }
        return {
            "kind": d["kind"],
            "universe_parameters": len(params),
            "type": self.expr(d["type"], params),
            "value": self.expr(d["value"], params) if d["value"] is not None else None,
            "unsafe": d["unsafe"],
            "partial": d["partial"],
            "extra": extra,
        }


def validate_export(data: dict[str, Any], allow_empty: bool = False) -> None:
    """Reject malformed or incomplete exporter output before any semantic verdict."""
    if data.get("schema") != 2 or (not allow_empty and not data.get("declarations")):
        raise ValueError("Invalid/empty kernel export schema")
    required = {"name", "kind", "module", "levels", "type", "value", "unsafe", "partial", "extra"}
    names: set[str] = set()
    for d in data["declarations"]:
        if not isinstance(d, dict) or not required <= d.keys():
            raise ValueError("Malformed kernel declaration record")
        if "origin" in d and (
            not isinstance(d["origin"], dict)
            or any(
                type(d["origin"].get(k)) is not bool
                for k in ("user_written", "generated", "has_declaration_ranges")
            )
        ):
            raise ValueError("Malformed Lean declaration provenance")
        if d["name"] in names:
            raise ValueError("Duplicate exported declaration")
        names.add(d["name"])
        if d["kind"] in ("def", "opaque") and d["value"] is None:
            raise ValueError("Computational declaration missing value")
        for idx in (d["type"], d["value"]):
            if idx is not None and (type(idx) is not int or not 0 <= idx < len(data["nodes"])):
                raise ValueError("Invalid declaration expression index")
    if not isinstance(data.get("kernel_replay", {}).get("ok"), bool):
        raise ValueError("Missing kernel replay result")


def protected_declarations(data: dict[str, Any]) -> set[str]:
    """Return all user-written roots plus signature components and `implemented_by` targets.

    H2 defense: `spec_required_names` never narrows `roots`; every non-generated,
    non-`spec_support_only` declaration in the reference stays protected.
    S-C2 defense: any `implemented_by` target (such as `foo._unsafe_rec` for a
    `partial def`) of a protected declaration is also protected even when generated.
    """
    decls = {d["name"]: d for d in data["declarations"]}
    roots = {n for n, d in decls.items() if not generated(d)}
    roots = {n for n in roots if not decls[n].get("spec_support_only")}
    components: set[str] = set()
    for n in roots:
        d = decls[n]
        if d["kind"] == "inductive" and d["extra"]:
            components.update(d["extra"]["constructors"])
        components.update(d.get("origin", {}).get("structure_projections", []))
    protected = roots | (components & decls.keys())
    pending = list(protected)
    while pending:
        impl_by = decls[pending.pop()].get("implemented_by")
        if isinstance(impl_by, str) and impl_by in decls and impl_by not in protected:
            protected.add(impl_by)
            pending.append(impl_by)
    return protected


def match_declarations(original: dict[str, Any], current: dict[str, Any]) -> dict[str, str]:
    """Exact/private-alpha matches first; unique unmatched hygiene matches second."""
    old = {d["name"]: d for d in original["declarations"]}
    new = {private_name(d["name"]): d["name"] for d in current["declarations"]}
    if len(new) != len(current["declarations"]):
        raise ValueError("Ambiguous private-name mapping")
    result = {n: new[private_name(n)] for n in old if private_name(n) in new}
    used = set(result.values())

    def canonical(name: str) -> str:
        return re.sub(r"\._hyg\.\d+", "._hyg.#", private_name(name))

    groups: dict[str, list[str]] = {}
    for n in new.values():
        if n not in used and "._@." in n:
            groups.setdefault(canonical(n), []).append(n)
    pending: dict[str, list[str]] = {}
    for n in old:
        if n not in result and "._@." in n:
            pending.setdefault(canonical(n), []).append(n)
    for group, olds in pending.items():
        news = groups.get(group, [])
        if len(olds) == len(news) == 1:
            result[olds[0]] = news[0]
    return result


def compare(
    original: dict[str, Any],
    current: dict[str, Any],
    pairs: Sequence[tuple[str, str]] | Sequence[Sequence[str]] = (),
    *,
    registered_implementations: Collection[str] = (),
) -> dict[str, Any]:
    """Compare two kernel exports and return a detailed semantic verdict dictionary."""
    validate_export(original, allow_empty=bool(original.get("reference_partial")))
    validate_export(current)
    aliases = alias_map(pairs)
    matching = match_declarations(original, current)
    aliases.update(matching)
    protected = protected_declarations(original)
    support_names = {
        matching[d["name"]]
        for d in original["declarations"]
        if generated(d) and d["name"] not in protected and d["name"] in matching
    }
    support_sources = {
        d.get("spec_source_name", d["name"])
        for d in original["declarations"]
        if generated(d) and d["name"] not in protected
    }
    source_export = {"declarations": [{"name": n} for n in support_sources]}
    support_names.update(match_declarations(source_export, current).values())

    cand_protected = {matching[n] for n in protected if n in matching}
    old = Export(original, aliases, matching, protected_names=protected)
    new = Export(current, aliases, matching, support_names, protected_names=cand_protected)
    dependencies = {n[1] for n in original["nodes"] if n[0] in ("const", "proj")} - set(old.decls)
    shadow_candidates = dependencies & set(new.decls)
    generated_shadows = sorted(
        n
        for n in shadow_candidates
        if new.decls[n]["kind"] == "recursor" and generated(new.decls[n])
    )
    shadowed = sorted(shadow_candidates - set(generated_shadows))

    value_exempt = value_exempt_implementations(original, registered_implementations, protected)
    changes: list[dict[str, Any]] = []
    matched = 0
    generated_support: list[str] = []

    for name, decl in sorted(old.decls.items()):
        if name not in protected:
            generated_support.append(name)
            continue
        target = matching.get(name)
        if target is None:
            changes.append({"name": name, "module": decl["module"], "change": "missing_declaration"})
            continue
        cand_decl = new.decls[target]
        before, after = old.declaration(decl), new.declaration(cand_decl)
        fields = [key for key in before if before[key] != after[key]]
        # H1 defense: registered unreferenced implementations may vary in `value`,
        # never in `type`, `kind`, or universe arity.
        if name in value_exempt and "value" in fields:
            fields = [f for f in fields if f != "value"]
        # S-C4 / S-H1: directional metadata regressions (backwards-compatible when absent).
        if decl.get("noncomputable") is False and cand_decl.get("noncomputable") is True:
            fields.append("noncomputable")
        if decl.get("exported") is True and cand_decl.get("exported") is False:
            fields.append("exported")
        if decl.get("exposed") is True and cand_decl.get("exposed") is False:
            fields.append("exposed")
        if fields:
            before_out = dict(before)
            after_out = dict(after)
            for meta_key in ("noncomputable", "implemented_by", "exported", "exposed"):
                if meta_key in decl or meta_key in cand_decl:
                    before_out[meta_key] = decl.get(meta_key)
                    after_out[meta_key] = cand_decl.get(meta_key)
            changes.append(
                {
                    "name": name,
                    "module": decl["module"],
                    "change": "kernel_meaning_changed",
                    "fields": fields,
                    "before": before_out,
                    "after": after_out,
                }
            )
        else:
            matched += 1

    # H2 defense: `spec_required_names` only adds presence requirements, never removes checks.
    for req_name in sorted(set(original.get("spec_required_names", ())) - set(old.decls)):
        if private_name(req_name) not in new.names:
            changes.append({"name": req_name, "module": "", "change": "missing_declaration"})

    # H4 defense: every allowed local axiom must have a known expected type binding.
    # Bindings come from `original["declarations"]` (for axioms exported directly) and
    # `original_allowed_axiom_types`. A name listed only in `original_local_axioms`
    # without a type binding fails closed as a new/untyped axiom.
    expected_axiom_types: dict[str, dict[str, Any]] = {}
    for d in original["declarations"]:
        if d["kind"] == "axiom":
            norm = private_name(d["name"])
            decl_sig = old.declaration(d)
            expected_axiom_types[norm] = {
                k: decl_sig[k] for k in ("kind", "universe_parameters", "type")
            }
    for n, value in original.get("original_allowed_axiom_types", {}).items():
        if isinstance(value, dict) and {"kind", "universe_parameters", "type"} <= value.keys():
            expected_axiom_types[private_name(n)] = value

    new_axioms: list[str] = []
    axiom_type_mismatches: list[dict[str, Any]] = []
    for declaration in current["declarations"]:
        if declaration["kind"] != "axiom":
            continue
        raw_name = declaration["name"]
        norm_name = private_name(raw_name)
        # Reject hand-written forgeries of Lean's internal `native_decide` axioms.
        if "._native.native_decide." in raw_name and declaration.get("origin", {}).get(
            "has_declaration_ranges"
        ) is True:
            new_axioms.append(raw_name)
            continue
        expected = expected_axiom_types.get(norm_name)
        if expected is None:
            new_axioms.append(raw_name)
            continue
        actual_full = new.declaration(declaration)
        actual = {k: actual_full[k] for k in ("kind", "universe_parameters", "type")}
        if actual != expected:
            axiom_type_mismatches.append(
                {"name": raw_name, "expected": expected, "actual": actual}
            )

    allowed = (
        {"propext", "Quot.sound", "Classical.choice"}
        | set(original["axioms"])
        | set(original.get("original_allowed_axioms", []))
    )
    allowed.discard("sorryAx")
    forbidden = sorted(set(current["axioms"]) - allowed)

    ok = (
        not changes
        and not shadowed
        and not new_axioms
        and not axiom_type_mismatches
        and not forbidden
        and not current["missing_constants"]
        and current["kernel_replay"]["ok"]
    )
    return {
        "ok": ok,
        "changed_declarations": changes,
        "matched_declarations": matched,
        "shadowed_dependencies": shadowed,
        "generated_dependency_shadows": generated_shadows,
        "value_exempt_implementation_declarations": sorted(value_exempt),
        "generated_declarations_compared_through_references": len(generated_support),
        "added_declarations": sorted(set(new.names) - set(old.names)),
        "new_axioms": new_axioms,
        "axiom_type_mismatches": axiom_type_mismatches,
        "forbidden_axioms": forbidden,
        "used_axioms": current["axioms"],
        "missing_constants": current["missing_constants"],
        "kernel_replay": current["kernel_replay"],
        "trusted_deprecated_renamings": len(alias_map(pairs)),
    }
