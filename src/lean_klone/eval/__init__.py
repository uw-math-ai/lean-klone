"""Persistent core-only Lean 4 verifier (`lean-klone-verifier serve`) and typed JSON-lines client."""

from __future__ import annotations

from .verifier_client import (
    EnvHandle,
    VerifierError,
    VerifierProtocolError,
    VerifierSession,
    VerifierTimeoutError,
    open_runner_verifier_session,
)

__all__ = [
    "EnvHandle",
    "VerifierError",
    "VerifierProtocolError",
    "VerifierSession",
    "VerifierTimeoutError",
    "open_runner_verifier_session",
]
