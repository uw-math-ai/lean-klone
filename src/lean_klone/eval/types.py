"""Typed algebraic data structures for library evaluation verdicts and scope plans."""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Literal

VerdictStatus = Literal["VALID", "INVALID", "ERROR"]


@dataclass(frozen=True)
class Finding:
    """One structured validation failure collected during Phase A (`Validate`)."""

    stage: str
    code: str
    message: str
    detail: dict[str, Any] | None = None

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "stage": self.stage,
            "code": self.code,
            "message": self.message,
        }
        if self.detail is not None:
            out["detail"] = self.detail
        return out


@dataclass(frozen=True)
class Verdict:
    """Immutable outcome of Phase A (`Validate`), separate from all measurements."""

    status: VerdictStatus
    findings: tuple[Finding, ...] = ()
    candidate_build_ok: bool | None = None
    statement_check: dict[str, Any] | None = None
    env_check: dict[str, Any] | None = None
    hygiene: dict[str, Any] = field(default_factory=dict)
    source_leak: dict[str, Any] | None = None
    kernel_leak: dict[str, Any] | None = None

    @property
    def is_valid(self) -> bool:
        return self.status == "VALID"

    @property
    def failed_at(self) -> str | None:
        return self.findings[0].stage if self.findings else None

    @property
    def reasons(self) -> list[str]:
        return [f.message for f in self.findings]

    @property
    def codes(self) -> list[str]:
        return [f.code for f in self.findings]

    def to_dict(self) -> dict[str, Any]:
        valid_flag: bool | None = True if self.status == "VALID" else (False if self.status == "INVALID" else None)
        out: dict[str, Any] = {
            "status": self.status,
            "valid": valid_flag,
            "reasons": self.reasons,
            "codes": self.codes,
            "findings": [f.to_dict() for f in self.findings],
            "candidate_build_ok": self.candidate_build_ok,
            "statement_check": self.statement_check,
        }
        if self.failed_at is not None:
            out["failed_at"] = self.failed_at
        if self.env_check is not None:
            out["env_check"] = self.env_check
        if self.hygiene:
            out["hygiene"] = self.hygiene
        if self.source_leak is not None:
            out["source_leak"] = self.source_leak
        if self.kernel_leak is not None:
            out["kernel_leak"] = self.kernel_leak
        return out


@dataclass(frozen=True)
class ScopePlan:
    """Resolved module graphs, affected slices, and Lean options for one evaluation."""

    orig_order: tuple[str, ...]
    cand_order: tuple[str, ...]
    orig_paths: dict[str, Path]
    cand_paths: dict[str, Path]
    orig_graph: dict[str, list[str]]
    cand_graph: dict[str, list[str]]
    changed_common: tuple[str, ...]
    added_modules: tuple[str, ...]
    removed_modules: tuple[str, ...]
    orig_affected: tuple[str, ...]
    cand_affected: tuple[str, ...]
    module_set_changed: bool
    lean_opts: dict[str, str]
    opts_source: str

    @property
    def is_byte_identical(self) -> bool:
        return not self.changed_common and not self.added_modules and not self.removed_modules

    @property
    def common_affected(self) -> tuple[str, ...]:
        cand_set = set(self.cand_affected)
        return tuple(m for m in self.orig_affected if m in cand_set)

    def scope_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "modules_in_library": len(self.orig_order),
            "modules_in_candidate": len(self.cand_order),
            "changed_modules": list(self.changed_common),
            "added_modules": list(self.added_modules),
            "removed_modules": list(self.removed_modules),
            "affected_modules": list(self.cand_affected),
            "original_affected_modules": list(self.orig_affected),
            "candidate_affected_modules": list(self.cand_affected),
        }
        if self.is_byte_identical:
            out["note"] = "candidate is byte-identical to original; nothing was built or measured"
        else:
            out["note"] = (
                "unaffected modules have identical sources and library imports; "
                "trusted baseline artifacts are reused"
            )
        return out
