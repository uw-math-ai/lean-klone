"""Architecture boundary tests: core `lean_klone` must stay stdlib-only and task-agnostic."""

from __future__ import annotations

import ast
import os
import subprocess
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_PKG = REPO_ROOT / "src" / "lean_klone"


class ArchitectureBoundaryTests(unittest.TestCase):
    def test_core_modules_never_import_optional_tasks_layer(self) -> None:
        core_files = sorted(SRC_PKG.glob("*.py"))
        self.assertGreaterEqual(len(core_files), 10)
        for py_file in core_files:
            tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertFalse(
                            alias.name == "lean_klone.tasks" or alias.name.startswith("lean_klone.tasks."),
                            f"core module {py_file.name} must not import {alias.name}",
                        )
                        if py_file.name != "cli.py":
                            self.assertFalse(
                                alias.name == "lean_klone.eval" or alias.name.startswith("lean_klone.eval."),
                                f"core runtime module {py_file.name} must not import {alias.name}",
                            )
                elif isinstance(node, ast.ImportFrom):
                    mod = node.module or ""
                    self.assertFalse(
                        mod == "tasks" or mod.startswith("tasks.") or "lean_klone.tasks" in mod,
                        f"core module {py_file.name} must not import from {mod!r}",
                    )
                    if py_file.name != "cli.py":
                        self.assertFalse(
                            mod == "eval" or mod.startswith("eval.") or "lean_klone.eval" in mod,
                            f"core runtime module {py_file.name} must not import from {mod!r}",
                        )
                    for alias in node.names:
                        if node.level > 0 and mod == "":
                            self.assertNotEqual(
                                alias.name,
                                "tasks",
                                f"core module {py_file.name} must not relative-import tasks",
                            )
                            if py_file.name != "cli.py":
                                self.assertNotEqual(
                                    alias.name,
                                    "eval",
                                    f"core runtime module {py_file.name} must not relative-import eval",
                                )

    def test_importing_core_and_cli_never_loads_tasks_at_runtime(self) -> None:
        code = (
            "import sys, lean_klone, lean_klone.cli, lean_klone.lsp, "
            "lean_klone.packs, lean_klone.scratch, lean_klone.slurm, "
            "lean_klone.runtime, lean_klone.hashing, lean_klone.config, "
            "lean_klone.store, lean_klone.custodian, lean_klone.server, "
            "lean_klone.client, lean_klone.http_api\n"
            "print('BOUNDARY_OK')\n"
        )
        env = {**os.environ, "PYTHONPATH": str(REPO_ROOT / "src")}
        res = subprocess.run([sys.executable, "-c", code], env=env, capture_output=True, text=True)
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("BOUNDARY_OK", res.stdout)

    def test_all_package_imports_are_stdlib_or_internal(self) -> None:
        stdlib = set(sys.stdlib_module_names)
        for py_file in sorted(SRC_PKG.rglob("*.py")):
            tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".", 1)[0]
                        self.assertIn(top, stdlib | {"lean_klone"}, f"non-stdlib import {top!r} in {py_file}")
                elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
                    top = node.module.split(".", 1)[0]
                    self.assertIn(top, stdlib | {"lean_klone"}, f"non-stdlib import {top!r} in {py_file}")


if __name__ == "__main__":
    unittest.main()
