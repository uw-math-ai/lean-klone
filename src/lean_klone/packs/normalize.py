"""Relocatable pack normalizer for unpacked trees and atomic archive rewrites."""

from __future__ import annotations

import contextlib
from dataclasses import replace
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import subprocess
import tarfile
import tempfile
from typing import Any, Literal, Mapping, Sequence

from ..hashing import file_sha256
from ..validation import ValidationError
from .compose import extract_archive_portable
from .models import (
    ArchiveReceipt,
    BaseLayerReceipt,
    PackNormalizeResult,
    PackReceipt,
    RepoPin,
    _archive_suffix,
    _ok_path,
    _strip_archive_suffix,
)
from .verify import (
    DEFAULT_FORBIDDEN_TRACE_PREFIXES,
    ArchiveVerifier,
    BaseLayerVerifier,
    RepoPackVerifier,
    _compile_forbidden_trace_re,
    _stream_has_forbidden_prefix,
    find_non_relocatable_traces,
)

TraceNormalizePolicy = Literal["relativize-or-strip", "strip", "relativize-only"]
_VALID_TRACE_POLICIES = frozenset({"relativize-or-strip", "strip", "relativize-only"})


def _normalize_rewrite_roots(roots: Sequence[str | Path]) -> tuple[str, ...]:
    cleaned: set[str] = set()
    for raw in roots:
        text = str(raw).strip().rstrip("/")
        if text:
            cleaned.add(text)
    return tuple(sorted(cleaned, key=len, reverse=True))


def _compile_root_patterns(roots: Sequence[str]) -> tuple[tuple[re.Pattern[str], re.Pattern[str]], ...]:
    patterns: list[tuple[re.Pattern[str], re.Pattern[str]]] = []
    for root in roots:
        esc = re.escape(root)
        sub_re = re.compile(rf"(^|[\s\"'=:,\[{{(]){esc}/")
        exact_re = re.compile(rf"(^|[\s\"'=:,\[{{(]){esc}(?=$|[\s\"'=:,\]}}):])")
        patterns.append((sub_re, exact_re))
    return tuple(patterns)


def _rewrite_roots_in_str(text: str, root_patterns: Sequence[tuple[re.Pattern[str], re.Pattern[str]]]) -> str:
    out = text
    for sub_re, exact_re in root_patterns:
        out = sub_re.sub(r"\1", out)
        out = exact_re.sub(r"\1.", out)
    return out


def _rewrite_roots_in_json(obj: Any, root_patterns: Sequence[tuple[re.Pattern[str], re.Pattern[str]]]) -> Any:
    if isinstance(obj, str):
        return _rewrite_roots_in_str(obj, root_patterns)
    if isinstance(obj, list):
        return [_rewrite_roots_in_json(item, root_patterns) for item in obj]
    if isinstance(obj, dict):
        return {
            (_rewrite_roots_in_str(k, root_patterns) if isinstance(k, str) else k): _rewrite_roots_in_json(v, root_patterns)
            for k, v in obj.items()
        }
    return obj


def _compile_log_redact_re(prefixes: Sequence[str]) -> re.Pattern[str] | None:
    cleaned = [p for p in prefixes if p]
    if not cleaned:
        return None
    escaped = "|".join(re.escape(p) for p in cleaned)
    return re.compile(rf"(^|[\s\"'=:,\[{{(])((?:{escaped})[^\s\"'=:,\]}}):]*)")


def _redact_forbidden_in_str(text: str, redact_re: re.Pattern[str]) -> str:
    def _repl(match: re.Match[str]) -> str:
        lead, raw_path = match.group(1), match.group(2)
        base = PurePosixPath(raw_path).name if not raw_path.endswith("/") else ""
        return f"{lead}<host>/{base}"

    return redact_re.sub(_repl, text)


def _redact_forbidden_in_json(obj: Any, redact_re: re.Pattern[str]) -> Any:
    if isinstance(obj, str):
        return _redact_forbidden_in_str(obj, redact_re)
    if isinstance(obj, list):
        return [_redact_forbidden_in_json(item, redact_re) for item in obj]
    if isinstance(obj, dict):
        return {
            (_redact_forbidden_in_str(k, redact_re) if isinstance(k, str) else k): _redact_forbidden_in_json(v, redact_re)
            for k, v in obj.items()
        }
    return obj


def _try_relativize_json_trace(
    raw_bytes: bytes,
    root_patterns: Sequence[tuple[re.Pattern[str], re.Pattern[str]]],
    forbidden_re: re.Pattern[str] | None,
    log_redact_re: re.Pattern[str] | None,
) -> str | None:
    """Attempt to relativize a JSON `.trace` payload; returns clean JSON text or None if host paths remain."""
    try:
        orig_text = raw_bytes.decode("utf-8")
        data = json.loads(orig_text)
    except (UnicodeDecodeError, json.JSONDecodeError):
        return None

    rewritten = _rewrite_roots_in_json(data, root_patterns) if root_patterns else data
    rendered = json.dumps(rewritten, ensure_ascii=False)
    if forbidden_re is not None and forbidden_re.search(rendered) is not None:
        if isinstance(rewritten, dict) and "log" in rewritten and log_redact_re is not None:
            non_log = {k: v for k, v in rewritten.items() if k != "log"}
            if forbidden_re.search(json.dumps(non_log, ensure_ascii=False)) is None:
                candidate = dict(rewritten)
                candidate["log"] = _redact_forbidden_in_json(rewritten["log"], log_redact_re)
                rendered = json.dumps(candidate, ensure_ascii=False)
        if forbidden_re.search(rendered) is not None:
            return None

    if orig_text.endswith("\n"):
        rendered += "\n"
    return rendered


def _atomic_write_text_preserve_mode(path: Path, text: str) -> None:
    mode = path.stat().st_mode & 0o777
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, prefix=".lk-norm-", delete=False) as tmp:
        tmp.write(text)
        tmp_path = Path(tmp.name)
    try:
        os.chmod(tmp_path, mode)
        tmp_path.replace(path)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise


def normalize_pack_tree(
    root: Path | str,
    *,
    forbidden_prefixes: Sequence[str] = DEFAULT_FORBIDDEN_TRACE_PREFIXES,
    strip_setup_json: bool = True,
    rewrite_roots: Sequence[str | Path] = (),
    trace_policy: TraceNormalizePolicy = "relativize-or-strip",
    dry_run: bool = False,
) -> PackNormalizeResult:
    """Normalize an unpacked pack or base-layer directory so Lake traces are relocatable."""
    if trace_policy not in _VALID_TRACE_POLICIES:
        raise ValidationError(
            f"unsupported trace_policy {trace_policy!r}; expected one of {sorted(_VALID_TRACE_POLICIES)}"
        )
    root_path = Path(root)
    if not root_path.exists():
        raise FileNotFoundError(f"pack directory does not exist: {root_path}")
    if not root_path.is_dir():
        raise ValidationError(f"pack path is not a directory: {root_path}")
    root_resolved = root_path.resolve()

    lake_dir = root_resolved / ".lake"
    forbidden_re = _compile_forbidden_trace_re(forbidden_prefixes)
    log_redact_re = _compile_log_redact_re(forbidden_prefixes)
    explicit_roots = _normalize_rewrite_roots(rewrite_roots)
    explicit_patterns = _compile_root_patterns(explicit_roots)

    implicit_roots: list[str | Path] = [root_resolved]
    if root_path.is_absolute():
        implicit_roots.append(root_path)
    all_roots = _normalize_rewrite_roots((*explicit_roots, *implicit_roots))
    all_root_patterns = _compile_root_patterns(all_roots)

    removed_setup: list[str] = []
    rewritten_traces: list[str] = []
    removed_traces: list[str] = []
    simulated_violations: list[str] = []

    if lake_dir.is_dir():
        for path in sorted(lake_dir.rglob("*")):
            if not path.is_file() or path.is_symlink():
                continue
            rel_lake = path.relative_to(lake_dir).as_posix()
            rel_root = path.relative_to(root_resolved).as_posix()

            if rel_lake.endswith(".setup.json"):
                if strip_setup_json:
                    if not dry_run:
                        path.unlink()
                    removed_setup.append(rel_root)
                elif forbidden_re is not None:
                    with path.open("rb") as fh:
                        hit = _stream_has_forbidden_prefix(fh, forbidden_re)
                    if hit is not None:
                        simulated_violations.append(f"{rel_root} ({hit})")
                continue

            if not rel_lake.endswith(".trace"):
                continue

            with path.open("rb") as fh:
                forbidden_hit = _stream_has_forbidden_prefix(fh, forbidden_re)

            explicit_hit = False
            if forbidden_hit is None and explicit_patterns:
                try:
                    raw_text = path.read_text(encoding="utf-8", errors="replace")
                except OSError:
                    continue
                explicit_hit = any(
                    sub_re.search(raw_text) is not None or exact_re.search(raw_text) is not None
                    for sub_re, exact_re in explicit_patterns
                )

            if forbidden_hit is None and not explicit_hit:
                continue

            if trace_policy == "strip":
                if not dry_run:
                    path.unlink()
                removed_traces.append(rel_root)
                continue

            raw_bytes = path.read_bytes()
            relativized = _try_relativize_json_trace(raw_bytes, all_root_patterns, forbidden_re, log_redact_re)
            if relativized is not None:
                if not dry_run:
                    _atomic_write_text_preserve_mode(path, relativized)
                rewritten_traces.append(rel_root)
            elif trace_policy == "relativize-or-strip":
                if not dry_run:
                    path.unlink()
                removed_traces.append(rel_root)
            else:
                if forbidden_hit is not None:
                    simulated_violations.append(f"{rel_root} ({forbidden_hit})")

    remaining = (
        tuple(simulated_violations)
        if dry_run
        else find_non_relocatable_traces(root_resolved, forbidden_prefixes=forbidden_prefixes)
    )
    return PackNormalizeResult(
        removed_setup_json=tuple(removed_setup),
        rewritten_traces=tuple(rewritten_traces),
        removed_traces=tuple(removed_traces),
        remaining_violations=remaining,
        ok=len(remaining) == 0,
        dry_run=dry_run,
        target=root_resolved,
    )


def _deterministic_tar_filter(info: tarfile.TarInfo) -> tarfile.TarInfo:
    info.uid = 0
    info.gid = 0
    info.uname = ""
    info.gname = ""
    return info


def _add_tree_sorted(
    tf: tarfile.TarFile,
    src_dir: Path,
    arc_prefix: str | None,
    *,
    deterministic: bool = False,
) -> int:
    tar_filter = _deterministic_tar_filter if deterministic else None
    count = 0
    if arc_prefix:
        tf.add(src_dir, arcname=arc_prefix, recursive=False, filter=tar_filter)
        count += 1
    for dirpath, dirnames, filenames in os.walk(src_dir, followlinks=False):
        dirnames.sort()
        filenames.sort()
        cur = Path(dirpath)
        rel_dir = cur.relative_to(src_dir)
        for name in dirnames:
            p = cur / name
            rel = (rel_dir / name).as_posix() if rel_dir != Path(".") else name
            arc = f"{arc_prefix}/{rel}" if arc_prefix else rel
            tf.add(p, arcname=arc, recursive=False, filter=tar_filter)
            count += 1
        for name in filenames:
            p = cur / name
            rel = (rel_dir / name).as_posix() if rel_dir != Path(".") else name
            arc = f"{arc_prefix}/{rel}" if arc_prefix else rel
            tf.add(p, arcname=arc, recursive=False, filter=tar_filter)
            count += 1
    return count


def _create_tar_archive(
    src_dir: Path,
    dst_tar: Path,
    *,
    arc_prefix: str | None,
    deterministic: bool = False,
) -> int:
    lower_name = dst_tar.name.lower()
    if lower_name.endswith((".tar.zst", ".tzst")):
        zstd_bin = shutil.which("zstd")
        if zstd_bin is None:
            raise ValidationError("zstd binary not found on PATH; cannot create .tar.zst archive")
        proc = subprocess.Popen(
            [zstd_bin, "-q", "-f", "-o", str(dst_tar)],
            stdin=subprocess.PIPE,
            stderr=subprocess.PIPE,
            start_new_session=True,
        )
        try:
            assert proc.stdin is not None
            with tarfile.open(fileobj=proc.stdin, mode="w|") as tf:
                count = _add_tree_sorted(tf, src_dir, arc_prefix, deterministic=deterministic)
            proc.stdin.close()
            zstd_err = proc.stderr.read() if proc.stderr is not None else b""
            if proc.stderr is not None:
                proc.stderr.close()
            rc = proc.wait()
        except BaseException:
            if proc.poll() is None:
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(proc.pid, signal.SIGKILL)
                with contextlib.suppress(OSError):
                    proc.wait()
            for stream in (proc.stdin, proc.stderr):
                if stream is not None:
                    with contextlib.suppress(OSError):
                        stream.close()
            raise
        if rc != 0:
            detail = zstd_err.decode("utf-8", errors="replace").strip()
            raise ValidationError(f"zstd compression failed for {dst_tar} (rc={rc}): {detail}")
        return count

    if lower_name.endswith((".tar.gz", ".tgz")):
        mode = "w:gz"
    elif lower_name.endswith((".tar.xz", ".txz")):
        mode = "w:xz"
    elif lower_name.endswith((".tar.bz2", ".tbz2")):
        mode = "w:bz2"
    elif lower_name.endswith(".tar"):
        mode = "w"
    else:
        raise ValidationError(f"unsupported archive format: {dst_tar.name!r}")

    with tarfile.open(dst_tar, mode) as tf:
        return _add_tree_sorted(tf, src_dir, arc_prefix, deterministic=deterministic)


def _load_receipt_with_kind(ok_file: Path) -> tuple[ArchiveReceipt, Literal["pack", "base-layer"]]:
    raw = json.loads(ok_file.read_text(encoding="utf-8"))
    if not isinstance(raw, Mapping):
        raise ValidationError(f"receipt must be a JSON object: {ok_file}")
    if "layer" in raw and "manifest_sha256" in raw:
        return BaseLayerReceipt.from_dict(raw), "base-layer"
    return PackReceipt.from_dict(raw), "pack"


def normalize_pack_archive(
    src_tar: Path | str,
    dst_tar: Path | str | None = None,
    *,
    forbidden_prefixes: Sequence[str] = DEFAULT_FORBIDDEN_TRACE_PREFIXES,
    strip_setup_json: bool = True,
    rewrite_roots: Sequence[str | Path] = (),
    trace_policy: TraceNormalizePolicy = "relativize-or-strip",
    dry_run: bool = False,
    update_receipt: bool | None = None,
    archive_kind: Literal["auto", "pack", "base-layer"] = "auto",
    pin: RepoPin | None = None,
    allow_missing_artifacts: bool = False,
) -> PackNormalizeResult:
    """Safely extract, normalize, re-pack atomically, and verify a pack or base-layer archive."""
    if trace_policy not in _VALID_TRACE_POLICIES:
        raise ValidationError(
            f"unsupported trace_policy {trace_policy!r}; expected one of {sorted(_VALID_TRACE_POLICIES)}"
        )
    if archive_kind not in ("auto", "pack", "base-layer"):
        raise ValidationError(f"unsupported archive_kind {archive_kind!r}")

    src = Path(src_tar).resolve()
    if not src.is_file():
        raise FileNotFoundError(f"archive does not exist: {src}")
    dst = Path(dst_tar).resolve() if dst_tar is not None else src
    in_place = dst == src
    dst_suffix = _archive_suffix(dst.name)

    src_ok = _ok_path(src)
    orig_receipt: ArchiveReceipt | None = None
    detected_kind: Literal["pack", "base-layer"] = "pack"
    if src_ok.is_file():
        orig_receipt, detected_kind = _load_receipt_with_kind(src_ok)
        if archive_kind != "auto" and archive_kind != detected_kind:
            raise ValidationError(f"receipt at {src_ok} is {detected_kind!r}, not {archive_kind!r}")
    elif archive_kind != "auto":
        detected_kind = archive_kind

    should_update_receipt = (
        orig_receipt is not None and (in_place if update_receipt is None else bool(update_receipt))
    )

    extract_dir = Path(tempfile.mkdtemp(prefix=f".{src.name}.norm-", dir=src.parent))
    try:
        extract_archive_portable(src, extract_dir, strip_components=0)
        top_entries = sorted(extract_dir.iterdir())
        if not top_entries:
            raise ValidationError(f"archive is empty: {src}")
        if len(top_entries) == 1 and top_entries[0].is_dir() and not top_entries[0].is_symlink():
            pack_root = top_entries[0]
            arc_prefix: str | None = pack_root.name
            root_name = pack_root.name
        else:
            pack_root = extract_dir
            arc_prefix = None
            root_name = orig_receipt.archive_name if orig_receipt is not None else _strip_archive_suffix(src.name)

        tree_res = normalize_pack_tree(
            pack_root,
            forbidden_prefixes=forbidden_prefixes,
            strip_setup_json=strip_setup_json,
            rewrite_roots=rewrite_roots,
            trace_policy=trace_policy,
            dry_run=dry_run,
        )

        if dry_run or not tree_res.ok:
            return replace(tree_res, target=src, output=None, receipt_updated=False)

        def _make_verifier(*, require_rcpt: bool, check_sha: bool) -> ArchiveVerifier:
            if detected_kind == "base-layer":
                return BaseLayerVerifier(
                    require_receipt=require_rcpt,
                    check_sha256=check_sha,
                    allow_missing_artifacts=allow_missing_artifacts,
                    allow_non_relocatable_traces=False,
                    forbidden_trace_prefixes=forbidden_prefixes,
                    root_name=root_name,
                )
            return RepoPackVerifier(
                pin=pin,
                require_receipt=require_rcpt,
                check_sha256=check_sha,
                allow_missing_artifacts=allow_missing_artifacts,
                allow_non_relocatable_traces=False,
                forbidden_trace_prefixes=forbidden_prefixes,
                root_name=root_name,
            )

        changed = bool(tree_res.removed_setup_json or tree_res.rewritten_traces or tree_res.removed_traces)
        if in_place and not changed:
            report = _make_verifier(require_rcpt=orig_receipt is not None, check_sha=False).verify(src)
            return replace(
                tree_res,
                ok=report.ok,
                target=src,
                output=src if report.ok else None,
                receipt_updated=False,
                verification_errors=report.errors,
            )

        dst.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(
            dir=dst.parent,
            prefix=f".{dst.name}.staging-",
            suffix=dst_suffix,
            delete=False,
        ) as tmp:
            stage_tar = Path(tmp.name)
        stage_ok = _ok_path(stage_tar)
        try:
            entry_count = _create_tar_archive(pack_root, stage_tar, arc_prefix=arc_prefix)
            if orig_receipt is not None:
                refreshed = replace(
                    orig_receipt,
                    bytes=stage_tar.stat().st_size,
                    sha256=file_sha256(stage_tar),
                    entry_count=entry_count,
                    verified=True,
                )
                refreshed.write(stage_ok)
                report = _make_verifier(require_rcpt=True, check_sha=True).verify(stage_tar)
            else:
                report = _make_verifier(require_rcpt=False, check_sha=False).verify(stage_tar)

            if not report.ok:
                return replace(
                    tree_res,
                    ok=False,
                    target=src,
                    output=None,
                    receipt_updated=False,
                    verification_errors=report.errors,
                )

            stage_tar.replace(dst)
            if should_update_receipt and stage_ok.is_file():
                stage_ok.replace(_ok_path(dst))
                receipt_updated = True
            else:
                receipt_updated = False
            return replace(
                tree_res,
                ok=True,
                target=src,
                output=dst,
                receipt_updated=receipt_updated,
                verification_errors=(),
            )
        finally:
            stage_tar.unlink(missing_ok=True)
            stage_ok.unlink(missing_ok=True)
    finally:
        shutil.rmtree(extract_dir, ignore_errors=True)
