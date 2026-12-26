"""Architectural boundary tests for the `lean_klone.eval` subpackage."""

from __future__ import annotations

import ast
import io
from pathlib import Path
import re
import sys
import tokenize
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
CORE_DIR = REPO_ROOT / "src" / "lean_klone"
PKG_DIR = CORE_DIR / "eval"

MAX_MODULE_LINES = 650
_EXTERNAL_REPO_RE = re.compile(
    r"\b(?:pantograph|lean_refactor|kimina|axle)\b",
    re.IGNORECASE,
)
_LEAN_COMMENT_RE = re.compile(r"/-.*?-/", re.DOTALL)


def _iter_pkg_py_files() -> list[Path]:
    return sorted(
        p for p in PKG_DIR.rglob("*.py") if "__pycache__" not in p.parts
    )


def _extract_lean_comments(text: str) -> list[str]:
    comments: list[str] = []
    comments.extend(_LEAN_COMMENT_RE.findall(text))
    stripped = _LEAN_COMMENT_RE.sub("", text)
    for line in stripped.splitlines():
        idx = line.find("--")
        if idx != -1:
            comments.append(line[idx:])
    return comments


class EvalBoundaryTests(unittest.TestCase):
    def test_module_line_count_budget(self) -> None:
        violations: list[str] = []
        for path in _iter_pkg_py_files():
            line_count = len(path.read_text(encoding="utf-8").splitlines())
            if line_count > MAX_MODULE_LINES:
                rel = path.relative_to(REPO_ROOT)
                violations.append(f"{rel}: {line_count} lines (limit {MAX_MODULE_LINES})")
        self.assertEqual(violations, [], "\n".join(violations))

    def test_stdlib_only_imports(self) -> None:
        allowed_roots = {"lean_klone", "__future__"} | set(sys.stdlib_module_names)
        violations: list[str] = []
        for path in _iter_pkg_py_files():
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            rel = path.relative_to(REPO_ROOT)
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        root = alias.name.split(".", 1)[0]
                        if root not in allowed_roots:
                            violations.append(f"{rel}:{node.lineno}: import {alias.name}")
                elif isinstance(node, ast.ImportFrom):
                    if node.level > 0:
                        continue
                    root = (node.module or "").split(".", 1)[0]
                    if root not in allowed_roots:
                        violations.append(f"{rel}:{node.lineno}: from {node.module} import ...")
        self.assertEqual(violations, [], "\n".join(violations))

    def test_acyclic_internal_import_graph(self) -> None:
        py_files = _iter_pkg_py_files()
        known_modules = {
            ".".join(p.relative_to(PKG_DIR).with_suffix("").parts) for p in py_files
        }
        graph: dict[str, set[str]] = {mod: set() for mod in known_modules}

        for path in py_files:
            mod_name = ".".join(path.relative_to(PKG_DIR).with_suffix("").parts)
            pkg_parts = mod_name.split(".")[:-1]
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        if alias.name.startswith("lean_klone.eval."):
                            target = alias.name.removeprefix("lean_klone.eval.")
                            top = target.split(".", 1)[0]
                            if target in known_modules:
                                graph[mod_name].add(target)
                            elif top in known_modules:
                                graph[mod_name].add(top)
                elif isinstance(node, ast.ImportFrom):
                    if node.level > 0:
                        up = node.level - 1
                        base_parts = pkg_parts[: len(pkg_parts) - up] if up else list(pkg_parts)
                        if node.module:
                            cand = ".".join([*base_parts, node.module])
                            top = cand.split(".", 1)[0]
                            if cand in known_modules:
                                graph[mod_name].add(cand)
                            elif top in known_modules:
                                graph[mod_name].add(top)
                        else:
                            for alias in node.names:
                                cand = ".".join([*base_parts, alias.name])
                                if cand in known_modules:
                                    graph[mod_name].add(cand)
                    elif node.module and node.module.startswith("lean_klone.eval."):
                        target = node.module.removeprefix("lean_klone.eval.")
                        top = target.split(".", 1)[0]
                        if target in known_modules:
                            graph[mod_name].add(target)
                        elif top in known_modules:
                            graph[mod_name].add(top)

        state: dict[str, int] = {}
        cycles: list[str] = []

        def dfs(node: str, stack: list[str]) -> None:
            state[node] = 1
            stack.append(node)
            for nxt in sorted(graph.get(node, ())):
                st = state.get(nxt, 0)
                if st == 1:
                    idx = stack.index(nxt)
                    cycles.append(" -> ".join([*stack[idx:], nxt]))
                elif st == 0:
                    dfs(nxt, stack)
            stack.pop()
            state[node] = 2

        for mod in sorted(graph):
            if state.get(mod, 0) == 0:
                dfs(mod, [])
        self.assertEqual(cycles, [], f"Cyclic internal imports detected: {cycles}")

    def test_core_modules_never_import_eval_except_cli(self) -> None:
        violations: list[str] = []
        for path in sorted(CORE_DIR.glob("*.py")):
            if path.name == "cli.py":
                continue
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        if alias.name == "lean_klone.eval" or alias.name.startswith("lean_klone.eval."):
                            violations.append(f"{path.name}:{node.lineno}: import {alias.name}")
                elif isinstance(node, ast.ImportFrom):
                    mod = node.module or ""
                    if mod == "eval" or mod.startswith("eval.") or "lean_klone.eval" in mod:
                        violations.append(f"{path.name}:{node.lineno}: from {mod} import ...")
        self.assertEqual(violations, [], "\n".join(violations))

    def test_no_external_repo_name_dropping(self) -> None:
        violations: list[str] = []
        for path in _iter_pkg_py_files():
            text = path.read_text(encoding="utf-8")
            rel = path.relative_to(REPO_ROOT)
            tree = ast.parse(text, filename=str(path))
            for node in ast.walk(tree):
                if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
                    doc = ast.get_docstring(node, clean=False)
                    if doc:
                        match = _EXTERNAL_REPO_RE.search(doc)
                        if match:
                            lineno = getattr(node, "lineno", 1)
                            violations.append(f"{rel}:{lineno}: docstring mentions {match.group(0)!r}")
            for tok in tokenize.generate_tokens(io.StringIO(text).readline):
                if tok.type == tokenize.COMMENT:
                    match = _EXTERNAL_REPO_RE.search(tok.string)
                    if match:
                        violations.append(f"{rel}:{tok.start[0]}: comment mentions {match.group(0)!r}")

        for path in sorted(PKG_DIR.rglob("*.lean")):
            text = path.read_text(encoding="utf-8")
            rel = path.relative_to(REPO_ROOT)
            for comment in _extract_lean_comments(text):
                match = _EXTERNAL_REPO_RE.search(comment)
                if match:
                    violations.append(f"{rel}: Lean comment mentions {match.group(0)!r}")

        self.assertEqual(violations, [], "\n".join(violations))


if __name__ == "__main__":
    unittest.main()
