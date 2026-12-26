"""Generic Lean 4 project discovery, import-DAG ordering, and lexical scanning."""

from __future__ import annotations

import datetime
import hashlib
import json
import re
import tempfile
import tomllib
from pathlib import Path
from typing import Any, Iterator, Sequence

CONFIG_FILES: tuple[str, ...] = (
    "lean-toolchain",
    "lakefile.toml",
    "lakefile.lean",
    "lake-manifest.json",
)

IDENT = r"[\w][\w'.]*|«[^»]*»"
TOKEN = re.compile(r'"(?:\\[\s\S]|[^"\\])*"|' + IDENT + r"|:=|=>|->|[^\s]", re.UNICODE)
# Fallback lexical matcher (primary declaration spans come from Lean's `declRangeExt`).
# Supports multi-line attributes (e.g. `@[simp]\ntheorem foo`) and indented namespace decls.
DECL = re.compile(
    r"(?m)^[ \t]*(?:@\[(?:[^\[\]]|\[[^\[\]]*\])*\]\s*)*(?:(?:private|protected|public|noncomputable|nonrec|unsafe|partial)\s+)*(theorem|lemma)\s+([^\s:({\[]+)"
)
SPECIAL = re.compile(r'"(?:\\[\s\S]|[^"\\])*"|--[^\n]*|/-')
BLOCK = re.compile(r"/-|-/")
TOPLINE = re.compile(r"(?m)^\S[^\n]*")
_HEADER_IDENT_RE = re.compile(r"(?:«[^»]+»|[\w][\w'!?]*)(?:\.(?:«[^»]+»|[\w][\w'!?]*))*", re.UNICODE)
_HEADER_SEG_RE = re.compile(r"«([^»]+)»|([^.]+)")
_HEADER_MODIFIERS = frozenset({"public", "private", "meta"})
_LAKE_LEAN_LIB_RE = re.compile(
    r"(?m)^\s*lean_lib\s+(?:«([^»]+)»|([A-Za-z_][A-Za-z0-9_']*))(?:\s*(?:where\b([\s\S]*?)(?=\n\S|\Z)|\{([\s\S]*?)\}))?"
)
_LAKE_SRC_DIR_RE = re.compile(r'\bsrcDir\s*:=\s*"([^"]+)"')
_LAKE_ROOTS_RE = re.compile(r"\broots\s*:=\s*#\[([^\]]+)\]")
_LAKE_GLOBS_RE = re.compile(r"\bglobs\s*:=\s*#\[([^\]]+)\]")
_LAKE_NAME_LIT_RE = re.compile(r"`(?:«([^»]+)»|([A-Za-z_][A-Za-z0-9_.']*))")


def utc_now_iso() -> str:
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def save_json(path: Path | str, value: Any) -> None:
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    tmp = target.with_name(target.name + ".tmp")
    tmp.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    tmp.replace(target)


def bytes_sha256(data: bytes | str) -> str:
    raw = data.encode("utf-8") if isinstance(data, str) else data
    return hashlib.sha256(raw).hexdigest()


def file_sha256(path: Path | str) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def _match_char_literal(text: str, i: int) -> int | None:
    """If `text[i]` starts a Lean character literal (`'a'`, `'\"'`, `'\\n'`, `'\\x22'`, `'\\u0022'`), return end index."""
    n = len(text)
    if i >= n or text[i] != "'":
        return None
    # Distinguish char literals from prime suffixes on identifiers (e.g. `x'`, `foo'`).
    if i > 0 and (text[i - 1].isalnum() or text[i - 1] in "_'»"):
        return None
    if i + 2 < n and text[i + 1] == "\\":
        j = i + 2
        if text[j] in ("x", "u") and j + 1 < n:
            j += 1
            while j < n and text[j] in "0123456789abcdefABCDEF":
                j += 1
        else:
            j += 1
        if j < n and text[j] == "'":
            return j + 1
        return None
    if i + 2 < n and text[i + 1] not in ("'", "\n", "\r") and text[i + 2] == "'":
        return i + 3
    return None


def _match_raw_string(text: str, i: int, *, strict: bool = True) -> int | None:
    """If `text[i]` starts a Lean 4 raw string literal (`r#\"...\"#`), return end index."""
    n = len(text)
    if i + 2 >= n or text[i] != "r":
        return None
    if i > 0 and (text[i - 1].isalnum() or text[i - 1] in "_'»"):
        return None
    j = i + 1
    while j < n and text[j] == "#":
        j += 1
    hashes = j - (i + 1)
    if hashes == 0 or j >= n or text[j] != '"':
        return None
    closing = '"' + ("#" * hashes)
    end = text.find(closing, j + 1)
    if end < 0:
        if strict:
            raise ValueError("Unterminated raw string literal while scanning Lean source")
        return n
    return end + len(closing)


def _scan_lean_comments(text: str, *, mask_strings: bool, strict: bool) -> str:
    """Scan nested Lean comments and literals, masking comments (and optionally strings/chars)."""
    out: list[str] = []
    i, depth, n = 0, 0, len(text)
    in_string = False
    in_interp_string = False
    interp_braces: list[int] = []
    while i < n:
        pair = text[i : i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                out.extend("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif in_string:
            if text[i] == "\\":
                if mask_strings:
                    out.extend(" \n" if i + 1 < n and text[i + 1] == "\n" else "  ")
                    i += 2
                elif i + 1 < n:
                    out.append(text[i : i + 2])
                    i += 2
                else:
                    out.append(text[i])
                    i += 1
            elif in_interp_string and text[i] == "{":
                interp_braces.append(0)
                in_string = in_interp_string = False
                out.append("{")
                i += 1
            else:
                if text[i] == '"':
                    in_string = in_interp_string = False
                out.append(("\n" if text[i] == "\n" else " ") if mask_strings else text[i])
                i += 1
        elif pair == "/-":
            depth = 1
            out.extend("  ")
            i += 2
        elif pair == "--":
            end = text.find("\n", i)
            end = n if end < 0 else end
            out.extend(" " * (end - i))
            i = end
        elif text[i] == "«":
            end = text.find("»", i + 1)
            if end < 0:
                out.append(text[i])
                i += 1
            else:
                out.append(text[i : end + 1])
                i = end + 1
        elif (raw_end := _match_raw_string(text, i, strict=strict if mask_strings else True)) is not None:
            if mask_strings:
                out.extend("\n" if ch == "\n" else " " for ch in text[i:raw_end])
            else:
                out.append(text[i:raw_end])
            i = raw_end
        elif (char_end := _match_char_literal(text, i)) is not None:
            out.append((" " * (char_end - i)) if mask_strings else text[i:char_end])
            i = char_end
        elif pair == '!"' and i > 0 and (text[i - 1].isalnum() or text[i - 1] in "_'»"):
            in_string = in_interp_string = True
            out.extend("! " if mask_strings else pair)
            i += 2
        elif text[i] == '"':
            in_string, in_interp_string = True, False
            out.append(" " if mask_strings else text[i])
            i += 1
        elif interp_braces and text[i] == "{":
            interp_braces[-1] += 1
            out.append("{")
            i += 1
        elif interp_braces and text[i] == "}":
            if interp_braces[-1] > 0:
                interp_braces[-1] -= 1
            else:
                interp_braces.pop()
                in_string = in_interp_string = True
            out.append("}")
            i += 1
        else:
            out.append(text[i])
            i += 1
    if mask_strings:
        if strict and (depth or in_string or interp_braces):
            raise ValueError("Unterminated comment or string literal while scanning Lean source")
    elif depth:
        raise ValueError("Unterminated block comment")
    return "".join(out)


def strip_comments(text: str, *, strict: bool = True) -> str:
    """Mask nested Lean comments, string/raw-string/char literals, while keeping newlines and positions."""
    return _scan_lean_comments(text, mask_strings=True, strict=strict)


def mask_comments(text: str) -> str:
    """Mask Lean line and nested block comments while keeping string/char literals and line offsets."""
    return _scan_lean_comments(text, mask_strings=False, strict=True)


def tokens(text: str) -> list[str]:
    return TOKEN.findall(mask_comments(text))


def declarations(text: str) -> Iterator[dict[str, Any]]:
    """Yield `theorem` / `lemma` declarations with source spans (offline lexical fallback).

    Prefer Lean's `declRangeExt` (`lean-eval-verifier inspect spans`) whenever built
    `.olean` artifacts are available.
    """
    clean = mask_comments(text)
    for match in DECL.finditer(clean):
        line_start = clean.rfind("\n", 0, match.start()) + 1
        indent = len(clean[line_start : match.start()]) - len(clean[line_start : match.start()].lstrip(" \t"))
        name = match[2].split(".{", 1)[0]
        depth: list[str] = []
        assign: int | None = None
        colon: int | None = None
        for token in TOKEN.finditer(clean, match.end()):
            t = token[0]
            if not depth and t == ":=":
                assign = token.start()
                break
            if not depth and t == ":" and colon is None:
                colon = token.start()
            if t in ("(", "[", "{", "⦃"):
                depth.append(t)
            elif t in (")", "]", "}", "⦄") and depth:
                depth.pop()
            if token.start() > match.end() and not depth and t in ("theorem", "lemma", "def", "end"):
                break
        if assign is None or colon is None:
            continue
        proof_end = len(text)
        next_decl_re = re.compile(rf"(?m)^[ \t]{{0,{indent}}}\S[^\n]*")
        for line in next_decl_re.finditer(clean, assign + 2):
            if line.start() <= clean.find("\n", assign + 2):
                continue
            proof_end = line.start()
            break
        yield {
            "name": name,
            "kind": match[1],
            "start": match.start(),
            "stop": proof_end,
            "proof_start": assign + 2,
            "line": text.count("\n", 0, match.start()) + 1,
            "statement": text[match.start() : assign].strip(),
            "signature": text[match.end() : assign].strip(),
            "proof": text[assign + 2 : proof_end].strip(),
        }


def alpha_tokens(text: str) -> tuple[str, ...]:
    """Normalize explicit binder names lexically while keeping constant names intact."""
    ts = tokens(text)
    scopes: list[dict[str, str]] = [{}]
    fresh = 0
    result: list[str] = []
    for i, t in enumerate(ts):
        if t in ("(", "{", "[", "⦃"):
            j = i + 1
            names: list[str] = []
            while j < len(ts) and re.fullmatch(IDENT, ts[j]) and ts[j] not in ("fun", "forall"):
                names.append(ts[j])
                j += 1
            if names and j < len(ts) and ts[j] == ":":
                for name in names:
                    scopes[-1][name] = f"$b{fresh}"
                    fresh += 1
        elif t in ("∀", "forall", "fun", "λ", "∃"):
            j = i + 1
            while j < len(ts) and re.fullmatch(IDENT, ts[j]) and ts[j] not in ("Prop", "Type", "Sort"):
                scopes[-1][ts[j]] = f"$b{fresh}"
                fresh += 1
                j += 1
        replacement = next((s[t] for s in reversed(scopes) if t in s), t)
        result.append(replacement)
    return tuple(result)


def flatten_options(options: dict[str, Any], prefix: str = "") -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in options.items():
        full = prefix + key
        if isinstance(value, dict):
            result.update(flatten_options(value, full + "."))
        else:
            result[full] = value
    return result


def read_lean_options(project: Path | str) -> dict[str, str]:
    """Read `leanOptions` from `lakefile.toml` (returns `{}` when absent)."""
    toml_path = Path(project) / "lakefile.toml"
    if not toml_path.is_file():
        return {}
    data = tomllib.loads(toml_path.read_text(encoding="utf-8"))
    raw = flatten_options(data.get("leanOptions", {}) or {})
    return {k: (str(v).lower() if isinstance(v, bool) else str(v)) for k, v in raw.items()}


def discover_library_roots(
    project: Path | str,
    libs: Sequence[str] | None = None,
) -> list[tuple[str, Path]]:
    """Return `(root_name, src_dir)` pairs for a Lean 4 package.

    Resolution order:
      1. Explicit `libs` argument (each entry is a root module name or `src_dir:Root`).
      2. `[[lean_lib]]` entries in `lakefile.toml` (honoring `srcDir` and `roots`).
      3. `lean_lib <Name>` declarations in `lakefile.lean`.
      4. Top-level `<Name>.lean` / `<Name>/` library roots in `project` (excluding `lakefile.lean`).
    """
    proj = Path(project).resolve()
    if libs:
        roots: list[tuple[str, Path]] = []
        for spec in libs:
            if ":" in spec:
                rel_src, name = spec.split(":", 1)
                src_dir = (proj / rel_src).resolve()
            else:
                src_dir = proj
                name = spec
            roots.append((name.strip().strip("«»"), src_dir))
        return roots

    toml_path = proj / "lakefile.toml"
    if toml_path.is_file():
        data = tomllib.loads(toml_path.read_text(encoding="utf-8"))
        pkg_src = proj / str(data.get("srcDir", "."))
        found: list[tuple[str, Path]] = []
        for entry in data.get("lean_lib", ()) or ():
            if not isinstance(entry, dict) or not entry.get("name"):
                continue
            src_dir = (proj / str(entry["srcDir"])) if entry.get("srcDir") else pkg_src
            entry_roots = entry.get("roots")
            if isinstance(entry_roots, list) and entry_roots:
                for r in entry_roots:
                    found.append((str(r).strip().strip("«»"), src_dir.resolve()))
            else:
                found.append((str(entry["name"]).strip().strip("«»"), src_dir.resolve()))
        if found:
            return found

    lake_lean = proj / "lakefile.lean"
    if lake_lean.is_file():
        text = mask_comments(lake_lean.read_text(encoding="utf-8"))
        found_lean: list[tuple[str, Path]] = []
        seen_pairs: set[tuple[str, Path]] = set()
        for m in _LAKE_LEAN_LIB_RE.finditer(text):
            name = m.group(1) or m.group(2)
            if not name:
                continue
            body = m.group(3) or m.group(4) or ""
            sd_match = _LAKE_SRC_DIR_RE.search(body)
            src_dir = (proj / sd_match.group(1)).resolve() if sd_match else proj
            explicit_roots: list[str] = []
            for block_re in (_LAKE_ROOTS_RE, _LAKE_GLOBS_RE):
                bm = block_re.search(body)
                if bm:
                    for nm in _LAKE_NAME_LIT_RE.finditer(bm.group(1)):
                        rname = nm.group(1) or nm.group(2)
                        if rname:
                            explicit_roots.append(rname)
            candidate_roots = explicit_roots or [name]
            for rname in candidate_roots:
                pair = (rname, src_dir)
                if pair not in seen_pairs:
                    seen_pairs.add(pair)
                    found_lean.append(pair)
        if found_lean:
            return found_lean

    # Fallback: infer from top-level `<Name>.lean` or directories containing `.lean` files.
    inferred: list[str] = []
    for entry in sorted(proj.iterdir()):
        if entry.name.startswith(".") or entry.name in ("lakefile.lean", "Main.lean"):
            continue
        if entry.is_file() and entry.suffix == ".lean":
            inferred.append(entry.stem)
        elif entry.is_dir() and any(entry.rglob("*.lean")):
            inferred.append(entry.name)
    unique = list(dict.fromkeys(inferred))
    if not unique:
        raise ValueError(f"Could not discover any Lean library roots under {proj}")
    return [(name, proj) for name in unique]


def _normalize_module_ident(tok: str) -> str:
    return ".".join(m.group(1) or m.group(2) for m in _HEADER_SEG_RE.finditer(tok))


def _iter_header_tokens(text: str) -> Iterator[str]:
    """Yield header tokens across newlines, skipping Lean line and nested block comments."""
    if text.startswith("\ufeff"):
        text = text[1:]
    i, n = 0, len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
        elif text[i : i + 2] == "--":
            end = text.find("\n", i + 2)
            i = n if end < 0 else end + 1
        elif text[i : i + 2] == "/-":
            depth, i = 1, i + 2
            while i < n and depth > 0:
                pair = text[i : i + 2]
                if pair == "/-":
                    depth += 1
                    i += 2
                elif pair == "-/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
        else:
            m = _HEADER_IDENT_RE.match(text, i)
            if m:
                yield m.group(0)
                i = m.end()
            else:
                yield ch
                i += 1


def _scan_header(text: str) -> tuple[list[str], bool]:
    """Return `(imported_module_names, has_non_header_commands)` from a Lean file header."""
    imported: list[str] = []
    toks = _iter_header_tokens(text)
    pending = next(toks, None)
    while pending is not None:
        if pending in ("module", "prelude"):
            pending = next(toks, None)
            continue
        while pending in _HEADER_MODIFIERS:
            pending = next(toks, None)
        if pending != "import":
            return imported, pending is not None
        pending = next(toks, None)
        if pending == "all":
            pending = next(toks, None)
        if pending is None or not _HEADER_IDENT_RE.fullmatch(pending):
            return imported, pending is not None
        imported.append(_normalize_module_ident(pending))
        pending = next(toks, None)
    return imported, False


def has_non_header_commands(text: str) -> bool:
    """Return True if `text` contains any token outside comments and the `module`/`import` header."""
    return _scan_header(text)[1]


def _parse_header_imports(text: str, known_modules: set[str]) -> list[str]:
    """Parse Lean module header imports across newlines without lexing the file body."""
    raw_imports, _ = _scan_header(text)
    return sorted({mod for mod in raw_imports if mod in known_modules})


def discover_module_imports_via_lean(
    runner: Any,
    project: Path | str,
    path: Path | str,
    known_modules: set[str] | Sequence[str],
    *,
    lean_paths: Sequence[Path] = (),
    log_dir: Path | None = None,
    timeout: float = 60.0,
    isolated: bool = False,
) -> list[str]:
    """Query `lean --deps` for a module's direct imports, filtered to `known_modules`."""
    proj = Path(project).resolve()
    src = Path(path).resolve()
    rel = src.relative_to(proj) if src.is_relative_to(proj) else src
    known = set(known_modules)

    def _run_in(out_dir: Path) -> str:
        stdout = out_dir / "deps.stdout"
        stderr = out_dir / "deps.stderr"
        res = runner.run_lean(
            proj,
            ["--deps", rel],
            lean_paths=lean_paths,
            cwd=proj,
            stdout=stdout,
            stderr=stderr,
            timeout=timeout,
            isolated=isolated,
        )
        if res.returncode != 0:
            err = stderr.read_text(encoding="utf-8", errors="replace").strip() if stderr.is_file() else ""
            raise RuntimeError(f"lean --deps failed for {rel} (rc={res.returncode}): {err}")
        return stdout.read_text(encoding="utf-8", errors="replace") if stdout.is_file() else ""

    if log_dir is not None:
        log_dir.mkdir(parents=True, exist_ok=True)
        raw_out = _run_in(log_dir)
    else:
        with tempfile.TemporaryDirectory(prefix="lean-deps-") as tmp:
            raw_out = _run_in(Path(tmp))

    found: set[str] = set()
    for line in raw_out.splitlines():
        entry = line.strip()
        if not entry:
            continue
        if entry.endswith(".olean"):
            parts = Path(entry).with_suffix("").parts
            best: str | None = None
            for k in range(1, len(parts) + 1):
                cand = ".".join(parts[-k:])
                if cand in known:
                    best = cand
            if best is not None:
                found.add(best)
            continue
        toks = [t for t in entry.split() if t not in (*_HEADER_MODIFIERS, "import", "all")]
        if toks:
            mod = _normalize_module_ident(toks[-1])
            if mod in known:
                found.add(mod)
    return sorted(found)


def discover_modules(
    project: Path | str,
    libs: Sequence[str] | None = None,
) -> tuple[list[str], dict[str, Path], dict[str, list[str]]]:
    """Discover all library `.lean` modules and return `(topo_order, paths, import_graph)`."""
    proj = Path(project).resolve()
    roots = discover_library_roots(proj, libs=libs)
    paths: dict[str, Path] = {}
    for root_name, src_dir in roots:
        root_parts = root_name.split(".")
        root_file = src_dir.joinpath(*root_parts).with_suffix(".lean")
        root_dir = src_dir.joinpath(*root_parts)
        matched_any = False
        if root_file.is_file():
            paths[root_name] = root_file
            matched_any = True
        if root_dir.is_dir():
            for lean_file in sorted(root_dir.rglob("*.lean")):
                rel = lean_file.relative_to(src_dir).with_suffix("")
                mod = ".".join(rel.parts)
                paths[mod] = lean_file
                matched_any = True
        if not matched_any:
            raise ValueError(f"Library root {root_name!r} has no .lean files under {src_dir}")

    known = set(paths)
    graph: dict[str, list[str]] = {}
    for name, path in paths.items():
        graph[name] = _parse_header_imports(path.read_text(encoding="utf-8", errors="replace"), known)

    order: list[str] = []
    seen: set[str] = set()
    active: set[str] = set()

    def visit(mod: str) -> None:
        if mod in seen:
            return
        if mod in active:
            raise ValueError(f"Cyclic imports involving {mod}")
        active.add(mod)
        for dep in graph[mod]:
            visit(dep)
        active.remove(mod)
        seen.add(mod)
        order.append(mod)

    for name in sorted(paths):
        visit(name)
    return order, paths, graph


def source_hashes(project: Path | str, *, lean_only: bool = True) -> dict[str, str]:
    """Return `{relative_posix_path: sha256}` excluding `.lake/` and `.git/`."""
    proj = Path(project).resolve()
    out: dict[str, str] = {}
    for path in sorted(proj.rglob("*")):
        rel = path.relative_to(proj)
        if ".lake" in rel.parts or ".git" in rel.parts:
            continue
        if path.is_symlink() or not path.is_file():
            continue
        if lean_only and path.suffix != ".lean":
            continue
        out[rel.as_posix()] = file_sha256(path)
    return out


def discover_dependency_build_paths(
    project: Path | str,
    extra: Sequence[Path | str] = (),
) -> list[Path]:
    """Collect prebuilt `.olean` library directories for a project's dependencies."""
    proj = Path(project).resolve()
    found: list[Path] = []
    seen: set[Path] = set()

    def add(p: Path) -> None:
        resolved = p.resolve()
        if resolved.is_dir() and resolved not in seen:
            seen.add(resolved)
            found.append(resolved)

    for item in extra:
        add(Path(item))

    pkg_root = proj / ".lake" / "packages"
    if pkg_root.is_dir():
        for pkg in sorted(pkg_root.iterdir()):
            if not pkg.is_dir():
                continue
            for rel in (".lake/build/lib/lean", "build/lib/lean"):
                cand = pkg / rel
                if cand.is_dir():
                    add(cand)
    return found
