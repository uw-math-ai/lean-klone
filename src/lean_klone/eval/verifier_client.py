"""Typed JSON-lines client for persistent `lean-eval-verifier serve` sessions.

Mirrors `Verifier/Protocol.lean` with explicit server-side `EnvHandle` lifetimes
(`load_env` / `unload_env`), process-group-safe teardown, and a clean exception
hierarchy (`VerifierError` -> `VerifierProtocolError`, `VerifierTimeoutError`).
"""

from __future__ import annotations

import contextlib
from dataclasses import dataclass
import json
import os
from pathlib import Path
import select
import signal
import subprocess
import time
from typing import Any, Mapping, Sequence


class VerifierError(RuntimeError):
    """Base error for persistent `lean-eval-verifier serve` failures."""

    def __init__(self, message: str, *, code: str = "verifier_error") -> None:
        super().__init__(message)
        self.code = code


class VerifierProtocolError(VerifierError):
    """Raised when the verifier emits malformed JSON, EOF, or an RPC error."""


class VerifierTimeoutError(VerifierError):
    """Raised when a verifier RPC call exceeds its deadline."""


@dataclass(frozen=True)
class EnvHandle:
    """Opaque handle to an `Environment` loaded inside a `VerifierSession`."""

    env_id: int
    modules: tuple[str, ...]
    lean_paths: tuple[Path, ...]
    wall_ms: int = 0


class VerifierSession:
    """Context manager owning one persistent `lean-eval-verifier serve` subprocess."""

    def __init__(
        self,
        argv: Sequence[str],
        *,
        cwd: Path,
        env: Mapping[str, str],
        stderr_path: Path,
        default_timeout: float = 900.0,
    ) -> None:
        self._argv = [str(a) for a in argv]
        self._cwd = Path(cwd).resolve()
        self._env = dict(env)
        self._stderr_path = Path(stderr_path).resolve()
        self._default_timeout = float(default_timeout)
        self._proc: subprocess.Popen[bytes] | None = None
        self._stderr_fh: Any = None
        self._next_id = 1
        self._buf = bytearray()
        self._closed = False
        self._dead = False

    @property
    def is_dead(self) -> bool:
        return self._closed or self._dead or (self._proc is not None and self._proc.poll() is not None)

    def start(self) -> VerifierSession:
        if self._proc is not None:
            return self
        self._stderr_path.parent.mkdir(parents=True, exist_ok=True)
        self._stderr_fh = self._stderr_path.open("wb")
        self._proc = subprocess.Popen(
            self._argv,
            cwd=self._cwd,
            env=self._env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=self._stderr_fh,
            start_new_session=True,
        )
        return self

    def __enter__(self) -> VerifierSession:
        return self.start()

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def _kill_group(self) -> None:
        if self._proc is None:
            return
        with contextlib.suppress(ProcessLookupError, OSError):
            os.killpg(self._proc.pid, signal.SIGKILL)
        with contextlib.suppress(OSError, subprocess.TimeoutExpired):
            self._proc.wait(timeout=5.0)

    def _mark_dead_and_kill(self) -> None:
        self._dead = True
        self._kill_group()

    def _read_line(self, timeout: float) -> bytes:
        assert self._proc is not None and self._proc.stdout is not None
        fd = self._proc.stdout.fileno()
        deadline = time.monotonic() + timeout
        while True:
            nl = self._buf.find(b"\n")
            if nl != -1:
                line = bytes(self._buf[:nl])
                del self._buf[: nl + 1]
                return line
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                self._mark_dead_and_kill()
                raise VerifierTimeoutError(
                    f"verifier serve timed out after {timeout:.1f}s (see {self._stderr_path})",
                    code="timeout",
                )
            ready, _, _ = select.select([fd], [], [], min(remaining, 1.0))
            if not ready:
                continue
            chunk = os.read(fd, 65536)
            if not chunk:
                self._dead = True
                rc = self._proc.poll()
                raise VerifierProtocolError(
                    f"verifier serve exited unexpectedly (rc={rc}); see {self._stderr_path}",
                    code="eof",
                )
            self._buf.extend(chunk)

    def request(
        self,
        cmd: str,
        params: Mapping[str, Any] | None = None,
        *,
        timeout: float | None = None,
    ) -> dict[str, Any]:
        if self._closed or self._dead:
            raise VerifierProtocolError("verifier session is closed or dead", code="closed")
        if self._proc is None:
            self.start()
        assert self._proc is not None and self._proc.stdin is not None
        req_id = self._next_id
        self._next_id += 1
        payload = json.dumps(
            {"id": req_id, "cmd": cmd, "params": dict(params or {})},
            ensure_ascii=False,
            separators=(",", ":"),
        ).encode("utf-8") + b"\n"
        try:
            self._proc.stdin.write(payload)
            self._proc.stdin.flush()
        except OSError as exc:
            self._mark_dead_and_kill()
            raise VerifierProtocolError(
                f"failed writing {cmd!r} to verifier serve: {exc}; see {self._stderr_path}",
                code="write_error",
            ) from exc

        eff_timeout = self._default_timeout if timeout is None else float(timeout)
        raw_line = self._read_line(eff_timeout)
        try:
            resp = json.loads(raw_line.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            self._mark_dead_and_kill()
            raise VerifierProtocolError(
                f"malformed JSON from verifier serve on {cmd!r}: {raw_line[:200]!r}",
                code="parse_error",
            ) from exc
        if not isinstance(resp, dict) or resp.get("id") != req_id:
            self._mark_dead_and_kill()
            raise VerifierProtocolError(
                f"mismatched response id from verifier serve on {cmd!r}: {resp!r}",
                code="id_mismatch",
            )
        if not resp.get("ok"):
            err = resp.get("error") or {}
            raise VerifierProtocolError(
                f"verifier {cmd!r} failed ({err.get('code', 'error')}): {err.get('message', '')}",
                code=str(err.get("code", "error")),
            )
        result = resp.get("result")
        return dict(result) if isinstance(result, Mapping) else {}

    def ping(self, *, timeout: float = 30.0) -> dict[str, Any]:
        return self.request("ping", timeout=timeout)

    def load_env(
        self,
        modules: Sequence[str],
        lean_paths: Sequence[Path | str],
        *,
        import_all: bool = True,
        prefer_server: bool = True,
        timeout: float | None = None,
    ) -> EnvHandle:
        resolved_paths = tuple(Path(p).resolve() for p in lean_paths)
        mod_tuple = tuple(str(m) for m in modules)
        res = self.request(
            "env.load",
            {
                "modules": list(mod_tuple),
                "lean_paths": [str(p) for p in resolved_paths],
                "import_all": bool(import_all),
                "prefer_server": bool(prefer_server),
            },
            timeout=timeout,
        )
        return EnvHandle(
            env_id=int(res["env_id"]),
            modules=mod_tuple,
            lean_paths=resolved_paths,
            wall_ms=int(res.get("wall_ms", 0)),
        )

    def unload_env(self, handle: EnvHandle | int, *, timeout: float = 30.0) -> None:
        if self.is_dead:
            return
        env_id = handle.env_id if isinstance(handle, EnvHandle) else int(handle)
        self.request("env.unload", {"env_id": env_id}, timeout=timeout)

    def inspect(
        self,
        handle: EnvHandle,
        mode: str,
        output_path: Path | str,
        modules: Sequence[str] | None = None,
        *,
        skip_replay: bool = False,
        timeout: float | None = None,
    ) -> dict[str, Any]:
        out = Path(output_path).resolve()
        out.parent.mkdir(parents=True, exist_ok=True)
        self.request(
            "inspect",
            {
                "env_id": handle.env_id,
                "mode": mode,
                "output_file": str(out),
                "modules": list(modules) if modules is not None else list(handle.modules),
                "skip_replay": bool(skip_replay),
            },
            timeout=timeout,
        )
        if not out.is_file():
            raise VerifierProtocolError(f"verifier inspect did not write {out}", code="missing_output")
        return json.loads(out.read_text(encoding="utf-8"))

    def defeq(
        self,
        handle: EnvHandle,
        request_path: Path | str,
        output_path: Path | str,
        *,
        timeout: float | None = None,
    ) -> list[dict[str, Any]]:
        out = Path(output_path).resolve()
        out.parent.mkdir(parents=True, exist_ok=True)
        self.request(
            "defeq",
            {
                "env_id": handle.env_id,
                "request_file": str(Path(request_path).resolve()),
                "output_file": str(out),
            },
            timeout=timeout,
        )
        if not out.is_file():
            raise VerifierProtocolError(f"verifier defeq did not write {out}", code="missing_output")
        return json.loads(out.read_text(encoding="utf-8"))

    def entail(
        self,
        handle: EnvHandle,
        request_path: Path | str,
        output_path: Path | str,
        *,
        timeout: float | None = None,
    ) -> list[dict[str, Any]]:
        out = Path(output_path).resolve()
        out.parent.mkdir(parents=True, exist_ok=True)
        self.request(
            "entail",
            {
                "env_id": handle.env_id,
                "request_file": str(Path(request_path).resolve()),
                "output_file": str(out),
            },
            timeout=timeout,
        )
        if not out.is_file():
            raise VerifierProtocolError(f"verifier entail did not write {out}", code="missing_output")
        return json.loads(out.read_text(encoding="utf-8"))

    def env_check(
        self,
        ref_build_dir: Path | str,
        cand_build_dir: Path | str,
        output_path: Path | str,
        modules: Sequence[str],
        *,
        added_modules: Sequence[str] = (),
        timeout: float | None = None,
    ) -> dict[str, Any]:
        out = Path(output_path).resolve()
        out.parent.mkdir(parents=True, exist_ok=True)
        params: dict[str, Any] = {
            "ref_lib": str(Path(ref_build_dir).resolve()),
            "cand_lib": str(Path(cand_build_dir).resolve()),
            "output_file": str(out),
            "modules": list(modules),
        }
        if added_modules:
            params["added_modules"] = list(added_modules)
        self.request(
            "env.check",
            params,
            timeout=timeout,
        )
        if not out.is_file():
            raise VerifierProtocolError(f"verifier env.check did not write {out}", code="missing_output")
        return json.loads(out.read_text(encoding="utf-8"))

    def close(self) -> None:
        if self._closed:
            return
        self._closed = True
        try:
            if self._proc is not None and self._proc.poll() is None:
                with contextlib.suppress(Exception):
                    if self._proc.stdin is not None:
                        self._proc.stdin.write(b'{"id":0,"cmd":"quit","params":{}}\n')
                        self._proc.stdin.flush()
                        self._proc.stdin.close()
                try:
                    self._proc.wait(timeout=3.0)
                except subprocess.TimeoutExpired:
                    self._kill_group()
        finally:
            if self._proc is not None:
                for stream in (self._proc.stdin, self._proc.stdout):
                    if stream is not None:
                        with contextlib.suppress(OSError):
                            stream.close()
            if self._stderr_fh is not None:
                with contextlib.suppress(OSError):
                    self._stderr_fh.close()
                self._stderr_fh = None


def open_runner_verifier_session(
    runner: Any,
    project: Path | str,
    *,
    stderr_path: Path | str,
    timeout: float = 900.0,
) -> contextlib.AbstractContextManager[VerifierSession | None]:
    """Open a persistent `VerifierSession` if `runner` supports it, else yield `None`."""
    opener = getattr(runner, "open_verifier_session", None)
    if callable(opener):
        return opener(Path(project).resolve(), stderr_path=Path(stderr_path).resolve(), timeout=timeout)
    return contextlib.nullcontext(None)


__all__ = [
    "EnvHandle",
    "VerifierError",
    "VerifierProtocolError",
    "VerifierSession",
    "VerifierTimeoutError",
    "open_runner_verifier_session",
]
