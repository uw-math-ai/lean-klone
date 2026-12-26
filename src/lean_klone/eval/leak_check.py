"""Source-level and kernel-level hidden-theorem leak auditing."""

from __future__ import annotations

import json
from pathlib import Path
import re
import shutil
from typing import Any, Sequence

from .project import (
    TOKEN,
    alpha_tokens,
    bytes_sha256,
    declarations,
    discover_library_roots,
    discover_modules,
    save_json,
    tokens,
    utc_now_iso,
)
from .runner import EvalRunner

_BINARY_SUFFIXES = (".olean", ".ilean", ".ir", ".c", ".o", ".a", ".so", ".hash", ".trace")


def read_jsonl(path: Path | str) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        text = line.strip()
        if text:
            rows.append(json.loads(text))
    return rows


def audit_source_leaks(
    workspace: Path | str,
    hidden_rows: Sequence[dict[str, Any]],
    *,
    inventories: Sequence[Path | str] = (),
    hidden_path: Path | str | None = None,
) -> dict[str, Any]:
    """Scan a workspace for `.git`, escaping symlinks, and hidden theorem/proof overlap."""
    ws = Path(workspace).resolve()
    leaks: list[dict[str, Any]] = []
    files = 0
    seen: set[tuple[str, str, str | None]] = set()

    def flag(kind: str, path: Path | str, row: dict[str, Any] | None = None, **extra: Any) -> None:
        hid = str(row["id"]) if row and "id" in row else None
        key = (kind, str(path), hid)
        if key not in seen:
            seen.add(key)
            leaks.append({"kind": kind, "path": str(path), "hidden_id": hid, **extra})

    signatures = [
        (
            r,
            tuple(tokens(r.get("source_signature", ""))),
            alpha_tokens(r.get("source_signature", "")),
            tuple(tokens(r.get("closed_type", ""))),
        )
        for r in hidden_rows
    ]
    proofs = [(r, tuple(tokens(r.get("upstream_proof", "")))) for r in hidden_rows]

    for path in sorted(ws.rglob("*")):
        rel = path.relative_to(ws)
        if path.name == ".git":
            flag("git_history_present", rel)
        if path.is_symlink():
            if not path.resolve().is_relative_to(ws):
                flag("escaping_symlink", rel, target=str(path.resolve()))
            continue
        if not path.is_file() or ".git" in rel.parts or ".lake" in rel.parts:
            continue
        if path.suffix in _BINARY_SUFFIXES:
            continue
        try:
            text = path.read_text(encoding="utf-8")
        except (UnicodeError, OSError):
            continue
        files += 1
        try:
            stream = "\x1f" + "\x1f".join(tokens(text)) + "\x1f"
            raw_stream = "\x1f" + "\x1f".join(TOKEN.findall(text)) + "\x1f"
            decls = list(declarations(text)) if path.suffix == ".lean" else []
            if "/-" in text or "--" in text:
                uncommented = text.replace("/-", "  ").replace("-/", "  ")
                uncommented = re.sub(r"(?m)^(\s*)-- ?", r"\1", uncommented)
                decls += list(declarations(uncommented))
        except ValueError:
            flag("unparseable_source_comment", rel)
            continue

        alpha_decls: dict[tuple[str, ...], list[dict[str, Any]]] = {}
        for d in decls:
            alpha_decls.setdefault(alpha_tokens(d["signature"]), []).append(d)

        for row, exact, alpha, closed in signatures:
            stmt_text = row.get("statement_text")
            if stmt_text and stmt_text in text:
                flag("exact_statement", rel, row)
            if exact:
                needle = "\x1f" + "\x1f".join(exact) + "\x1f"
                if needle in stream or needle in raw_stream:
                    flag("exact_signature_tokens", rel, row)
            if closed:
                needle = "\x1f" + "\x1f".join(closed) + "\x1f"
                if needle in stream or needle in raw_stream:
                    flag("closed_statement_tokens", rel, row)
            if alpha:
                for d in alpha_decls.get(alpha, ()):
                    flag(
                        "alpha_renamed_statement",
                        rel,
                        row,
                        line=d["line"],
                        declaration=d["name"],
                    )

        for row, proof in proofs:
            if len(proof) >= 16:
                needle = "\x1f" + "\x1f".join(proof) + "\x1f"
                if needle in stream or needle in raw_stream:
                    flag("upstream_proof_tokens", rel, row)

    canonical = {
        r["canonical_type_sha256"]: r for r in hidden_rows if "canonical_type_sha256" in r
    }
    for inv in inventories:
        for decl in json.loads(Path(inv).read_text(encoding="utf-8")):
            digest_val = bytes_sha256(json.dumps(decl["canonical_type"]))
            if digest_val in canonical:
                flag(
                    "kernel_alpha_statement",
                    str(inv),
                    canonical[digest_val],
                    declaration=decl["name"],
                )

    return {
        "schema": 1,
        "ok": not leaks,
        "workspace": str(ws),
        "hidden_set": str(Path(hidden_path).resolve()) if hidden_path is not None else None,
        "hidden_count": len(hidden_rows),
        "files_scanned": files,
        "leaks": leaks,
        "kernel_alpha_checked": bool(inventories),
        "created": utc_now_iso(),
    }


def render_hidden_target_statement(row: dict[str, Any], target_name: str) -> str:
    """Render a hidden theorem JSONL row as a Lean declaration header for `GateLeak.lean`."""
    if row.get("target_statement"):
        return str(row["target_statement"]).replace("__TARGET__", target_name)
    closed = row.get("closed_type")
    if closed:
        u_params = row.get("level_params") or []
        u_suffix = f".{{{', '.join(u_params)}}}" if u_params else ""
        return f"theorem {target_name}{u_suffix} : {closed}"
    sig = row.get("source_signature")
    if sig:
        return f"theorem {target_name} {sig}"
    raise ValueError(f"Hidden row {row.get('id')!r} lacks target_statement, closed_type, or source_signature")


def _snapshot_project_sources(src: Path, dst: Path) -> None:
    if dst.exists():
        shutil.rmtree(dst)
    dst.mkdir(parents=True)
    for path in sorted(src.rglob("*")):
        rel = path.relative_to(src)
        if ".lake" in rel.parts or ".git" in rel.parts:
            continue
        if path.is_symlink():
            if not path.resolve().is_relative_to(src):
                raise ValueError(f"escaping symlink in candidate: {rel}")
            continue
        target = dst / rel
        if path.is_dir():
            target.mkdir(parents=True, exist_ok=True)
        elif path.is_file():
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)


def _run_kernel_leak_check(
    runner: EvalRunner,
    work_dir: Path,
    dep_paths: Sequence[Path],
    rows: Sequence[dict[str, Any]],
    folder: Path,
    *,
    libs: Sequence[str] | None,
    timeout: float,
    isolated: bool,
    baseline_dir: Path | None = None,
    baseline_build_dir: Path | None = None,
    baseline_dep_paths: Sequence[Path] | None = None,
) -> dict[str, Any]:
    """Check held-out theorems against candidate declarations without candidate notation hijacking.

    When `baseline_dir` and `baseline_build_dir` are supplied, hidden theorem statements
    are elaborated in the TRUSTED baseline environment first to establish `T_intended`.
    They are also elaborated in the candidate environment, and `lean-eval-verifier leak --split`
    verifies both:
      1. `alphaExpr(T_cand_elab) == alphaExpr(T_intended)` (no Pollack notation/macro hijacking).
      2. No candidate declaration matches `alphaExpr(T_intended)` (no leaked theorem).
    """
    folder.mkdir(parents=True, exist_ok=True)
    leak_work = folder / "work"
    base_work = folder / "baseline-work"
    shutil.copytree(work_dir, leak_work, symlinks=True)
    try:
        roots = [name for name, _ in discover_library_roots(leak_work, libs=libs)]
        import_mods: list[str] = list(roots)
        for row in rows:
            for mod in row.get("imports") or ():
                mod_name = str(mod).strip()
                if mod_name and mod_name not in import_mods:
                    import_mods.append(mod_name)
        header_imports = "\n".join(f"import {r}" for r in import_mods)
        lines = [header_imports, "set_option autoImplicit false", ""]
        request: list[dict[str, str]] = []
        for idx, row in enumerate(rows):
            target = f"_eval_hidden_{idx}"
            lines.append(render_hidden_target_statement(row, target) + " := by sorry")
            lines.append("")
            request.append({"target": target, "id": str(row["id"])})

        target_mod = "EvalHiddenTargets"
        target_text = "\n".join(lines)
        target_lean = leak_work / f"{target_mod}.lean"
        target_lean.write_text(target_text, encoding="utf-8")

        build_lib = leak_work / ".lake" / "build" / "lib" / "lean"
        build_lib.mkdir(parents=True, exist_ok=True)
        target_olean = build_lib / f"{target_mod}.olean"
        cand_lean_paths = [build_lib, *(Path(p).resolve() for p in dep_paths)]

        # 1. Verify hidden targets still elaborate against candidate API.
        comp = runner.run_lean(
            leak_work,
            ["-j1", "-o", target_olean, target_lean.name],
            lean_paths=cand_lean_paths,
            cwd=leak_work,
            stdout=folder / "compile.stdout",
            stderr=folder / "compile.stderr",
            timeout=timeout,
            isolated=isolated,
            rw_lake=True,
        )
        if comp.returncode != 0:
            err_tail = (
                (folder / "compile.stderr").read_text(encoding="utf-8", errors="replace")[-3000:]
                or (folder / "compile.stdout").read_text(encoding="utf-8", errors="replace")[-3000:]
            )
            return {
                "ok": False,
                "stage": "compile_hidden_targets",
                "returncode": comp.returncode,
                "log_tail": err_tail,
            }

        req_path = folder / "request.json"
        out_path = folder / "kernel-leaks.json"
        save_json(req_path, request)

        # 2. If a trusted baseline build is available, elaborate hidden targets in the
        #    trusted baseline so candidate notation/macros can never alter target meaning.
        use_split = (
            baseline_dir is not None
            and baseline_build_dir is not None
            and Path(baseline_build_dir).is_dir()
        )
        if use_split:
            assert baseline_dir is not None and baseline_build_dir is not None
            base_work.mkdir(parents=True, exist_ok=True)
            base_target_mod = "EvalBaselineHiddenTargets"
            base_target_lean = base_work / f"{base_target_mod}.lean"
            base_target_lean.write_text(target_text, encoding="utf-8")
            base_target_lib = base_work / "lib"
            base_target_lib.mkdir(parents=True, exist_ok=True)
            base_target_olean = base_target_lib / f"{base_target_mod}.olean"
            b_deps = baseline_dep_paths if baseline_dep_paths is not None else dep_paths
            base_lean_paths = [
                base_target_lib,
                Path(baseline_build_dir).resolve(),
                *(Path(p).resolve() for p in b_deps),
            ]
            base_comp = runner.run_lean(
                Path(baseline_dir).resolve(),
                ["-j1", "-o", base_target_olean, base_target_lean],
                lean_paths=base_lean_paths,
                cwd=base_work,
                stdout=folder / "baseline-compile.stdout",
                stderr=folder / "baseline-compile.stderr",
                timeout=timeout,
                isolated=False,
                ro_binds=[Path(baseline_build_dir).resolve(), base_work],
            )
            if base_comp.returncode != 0:
                err_tail = (
                    (folder / "baseline-compile.stderr").read_text(encoding="utf-8", errors="replace")[-3000:]
                    or (folder / "baseline-compile.stdout").read_text(encoding="utf-8", errors="replace")[-3000:]
                )
                return {
                    "ok": None,
                    "stage": "compile_baseline_hidden_targets",
                    "returncode": base_comp.returncode,
                    "log_tail": err_tail,
                }
            base_path_str = ":".join(str(p) for p in base_lean_paths)
            cand_path_str = ":".join(str(p) for p in cand_lean_paths)
            cand_mods = discover_modules(leak_work, libs=libs)[0]
            match = runner.run_verifier(
                leak_work,
                "leak",
                [
                    "--split",
                    out_path,
                    req_path,
                    base_path_str,
                    base_target_mod,
                    cand_path_str,
                    target_mod,
                    *cand_mods,
                ],
                lean_paths=(),
                stdout=folder / "match.stdout",
                stderr=folder / "match.stderr",
                timeout=timeout,
                isolated=False,
                ro_binds=[folder, *base_lean_paths, *cand_lean_paths],
            )
        else:
            match = runner.run_verifier(
                leak_work,
                "leak",
                [out_path, req_path, target_mod],
                lean_paths=cand_lean_paths,
                stdout=folder / "match.stdout",
                stderr=folder / "match.stderr",
                timeout=timeout,
                isolated=False,
                ro_binds=[folder],
            )

        if match.returncode != 0 or not out_path.is_file():
            err_tail = (folder / "match.stderr").read_text(encoding="utf-8", errors="replace")[-3000:]
            return {
                "ok": None,
                "stage": "match",
                "returncode": match.returncode,
                "log_tail": err_tail,
            }
        result = json.loads(out_path.read_text(encoding="utf-8"))
        if result.get("targets") != len(rows):
            raise ValueError("Incomplete kernel leak result from verifier leak")
        result["requested_ids"] = [str(r["id"]) for r in rows]
        return result
    finally:
        shutil.rmtree(leak_work, ignore_errors=True)
        shutil.rmtree(base_work, ignore_errors=True)


__all__ = [
    "_BINARY_SUFFIXES",
    "_run_kernel_leak_check",
    "_snapshot_project_sources",
    "audit_source_leaks",
    "read_jsonl",
    "render_hidden_target_statement",
]
