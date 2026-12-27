"""Slurm job templates (`compile-server`, `pack-toolchain`, `pack-repo`) and capacity advisor."""

from __future__ import annotations

import os
import shutil
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Mapping, Sequence

from .config import KloneConfig, ResourceProfile
from .packs import manifest_pins_are_subset
from .rust_backend import DEFAULT_BACKEND, VALID_BACKENDS
from .validation import ValidationError, validate_identifier, validate_slurm_time, validate_version_tag

JOB_KINDS = (
    "compile-server",
    "pack-toolchain",
    "pack-repo",
)


def parse_slurm_time_seconds(time_str: str) -> int:
    """Parse a validated Slurm `--time` limit (`MM:SS`, `HH:MM:SS`, `D-HH:MM`, `D-HH:MM:SS`) to seconds."""
    validate_slurm_time(time_str)
    days = 0
    rest = time_str
    has_days = "-" in rest
    if has_days:
        day_str, rest = rest.split("-", 1)
        days = int(day_str)
    parts = [int(p) for p in rest.split(":")]
    if len(parts) == 3:
        hours, minutes, seconds = parts
    elif has_days:
        hours, minutes = parts
        seconds = 0
    else:
        hours = 0
        minutes, seconds = parts
    total = days * 86400 + hours * 3600 + minutes * 60 + seconds
    if total <= 0:
        raise ValidationError(f"Slurm time limit must be positive, got {time_str!r}")
    return total


def _sbatch_header(
    *,
    job_name: str,
    config: KloneConfig,
    profile: ResourceProfile,
    comment: str | None = None,
    use_ckpt: bool = False,
    allow_requeue: bool = True,
    signal_spec: str | None = None,
) -> list[str]:
    account = config.slurm.ckpt_account if use_ckpt else (profile.account or config.slurm.account)
    partition = config.slurm.ckpt_partition if use_ckpt else (profile.partition or config.slurm.partition)
    lines = [
        "#!/usr/bin/env bash",
        f"#SBATCH --job-name={job_name}",
        f"#SBATCH --account={account}",
        f"#SBATCH --partition={partition}",
        f"#SBATCH --cpus-per-task={profile.cpus}",
        f"#SBATCH --mem={profile.mem_gb}G",
        f"#SBATCH --time={profile.time}",
        f"#SBATCH --output={config.log_dir}/%x-%j.out",
    ]
    if signal_spec:
        lines.append(f"#SBATCH --signal={signal_spec}")
    if allow_requeue and (use_ckpt or profile.requeue):
        lines.append("#SBATCH --requeue")
    if comment:
        lines.append(f"#SBATCH --comment={comment}")
    return lines


def _env_preamble(config: KloneConfig, shell_dir: Path | str | None = None) -> list[str]:
    if shell_dir:
        sh_path = Path(shell_dir)
        env_sh = sh_path / "env.sh"
        src_dir = str(sh_path.parent / "src")
    else:
        env_sh = Path("${LEAN_KLONE_DIR:?set LEAN_KLONE_DIR}/shell/env.sh")
        src_dir = "${LEAN_KLONE_DIR:?set LEAN_KLONE_DIR}/src"

    def asset_file(path: Path, relative: str) -> str:
        if path == config.lab.asset_root / relative:
            return "$LEAN_KLONE_ASSET_ROOT/" + relative
        return str(path)

    image = asset_file(config.lab.container_image, "containers/noble-scm.sif")
    elan = asset_file(config.lab.elan_pack, "packs/elan-minimal.tar")
    binds = ",".join(config.lab.trusted_binds)
    builtin_dirs = {
        config.lab.asset_root / "packs" / "layers",
        config.lab.asset_root / "packs" / "repos",
        config.project.root / "packs" / "layers",
        config.project.root / "packs",
    }
    extra_layer_dirs = ":".join(str(d) for d in config.layer_search_dirs if d not in builtin_dirs)
    out_dir = config.layer_output_dir
    if out_dir == config.project.root / "packs":
        out_expr = "$LEAN_KLONE_PROJECT_ROOT/packs"
    elif out_dir == config.lab.asset_root / "packs" / "layers":
        out_expr = "$LEAN_KLONE_ASSET_ROOT/packs/layers"
    else:
        out_expr = str(out_dir)
    return [
        "set -euo pipefail",
        f'export PYTHONPATH="${{LEAN_KLONE_SRC:-{src_dir}}}${{PYTHONPATH:+:$PYTHONPATH}}"',
        f'export LEAN_KLONE_ASSET_ROOT="${{LEAN_KLONE_ASSET_ROOT:-{config.lab.asset_root}}}"',
        f'export LEAN_KLONE_PROJECT_ROOT="${{LEAN_KLONE_PROJECT_ROOT:-{config.project.root}}}"',
        f'export LEAN_KLONE_SIF="${{LEAN_KLONE_SIF:-{image}}}"',
        f'export LEAN_KLONE_ELAN_PACK="${{LEAN_KLONE_ELAN_PACK:-{elan}}}"',
        f'export LEAN_KLONE_SCRATCH="${{LEAN_KLONE_SCRATCH:-{config.scratch.node_root}}}"',
        f'export LEAN_KLONE_TMPDIR="${{LEAN_KLONE_TMPDIR:-{config.scratch.tmpdir}}}"',
        f'export LEAN_KLONE_PY="${{LEAN_KLONE_PY:-{config.slurm.python}}}"',
        f'export LEAN_KLONE_TRUSTED_BINDS="${{LEAN_KLONE_TRUSTED_BINDS:-{binds}}}"',
        f'export LEAN_KLONE_LAYER_DIRS="${{LEAN_KLONE_LAYER_DIRS-{extra_layer_dirs}}}"',
        f'export LEAN_KLONE_LAYER_OUTPUT_DIR="${{LEAN_KLONE_LAYER_OUTPUT_DIR:-{out_expr}}}"',
        f'export LEAN_KLONE_SLURM_LOG_DIR="${{LEAN_KLONE_SLURM_LOG_DIR:-{config.log_dir}}}"',
        f'source "{env_sh}"',
        'echo "node $(hostname) job=${SLURM_JOB_ID:-local} start=$(date -u +%FT%TZ)"',
    ]


def render_job_script(
    kind: str,
    config: KloneConfig,
    *,
    profile_name: str | None = None,
    repo: str | None = None,
    toolchain: str | None = None,
    pack_name: str | None = None,
    base_layer: str | None = None,
    shell_dir: Path | str | None = None,
    use_ckpt: bool = False,
    pointer_file: Path | str | None = None,
    backend: str = DEFAULT_BACKEND,
    rust_bin: Path | str | None = None,
) -> str:
    """Render a complete, production-ready Klone Slurm job script for `kind`."""
    if kind not in JOB_KINDS:
        raise ValidationError(f"unknown job kind {kind!r} (expected one of {', '.join(JOB_KINDS)})")

    backend_norm = backend.strip().lower() if isinstance(backend, str) else ""
    if backend_norm not in VALID_BACKENDS:
        raise ValidationError(
            f"unknown compile-server backend {backend!r} (expected one of {', '.join(VALID_BACKENDS)})"
        )
    rust_bin_str: str | None = None
    if rust_bin is not None:
        rust_bin_str = str(rust_bin).strip()
        if not rust_bin_str:
            raise ValidationError("rust_bin must not be empty")
    if kind != "compile-server" and (backend_norm != DEFAULT_BACKEND or rust_bin_str is not None):
        raise ValidationError("backend and rust_bin are only supported for 'compile-server' jobs")

    default_profile_map = {
        "pack-toolchain": "toolchain",
        "pack-repo": "pack",
        "compile-server": "small",
    }
    prof = config.profile(profile_name or default_profile_map[kind])

    if kind == "pack-toolchain":
        tag = validate_version_tag(toolchain) if toolchain else "${TOOLCHAIN:?set TOOLCHAIN e.g. v4.37.0-rc1}"
        jname = f"lk-tc-{tag}" if toolchain else "lk-pack-toolchain"
        lines = _sbatch_header(job_name=jname, config=config, profile=prof, comment="lean-klone;kind=pack-toolchain")
        lines += _env_preamble(config, shell_dir)
        lines += [
            f'V="{tag}"',
            'check_version_tag "$V"',
            'PACK_DIR="$LEAN_KLONE_ASSET_ROOT/packs/toolchains"',
            'STAGE_DIR="$LEAN_KLONE_ASSET_ROOT/packs/.staging"',
            'mkdir -p "$PACK_DIR" "$STAGE_DIR"',
            'exec 8>"$PACK_DIR/.toolchain-$V.lock"',
            "flock 8",
            'OUT="$PACK_DIR/toolchain-$V.tar"',
            'if [[ -s "$OUT" && -s "$OUT.ok" && "${FORCE:-0}" != "1" ]]; then',
            '  echo "toolchain already packed: $OUT"; exit 0',
            "fi",
            'work=$(mktemp -d "$TMPDIR/toolchain.XXXXXXXX")',
            'stage=$(mktemp -d "$STAGE_DIR/toolchain.XXXXXXXX")',
            'trap \'rm -rf -- "$work" "$stage"\' EXIT',
            "sif_setup",
            "elan_setup",
            'export LEAN_HOME="$LEAN_KLONE_SCRATCH/elan"',
            'if [[ "$V" == nightly-* ]]; then tc_spec="leanprover/lean4-nightly:$V"; else tc_spec="leanprover/lean4:$V"; fi',
            'inbox "$work" env "ELAN_HOME=$work/elan" elan toolchain install "$tc_spec"',
            'tc_dir="${tc_spec//\\//--}"; tc_dir="${tc_dir/:/---}"',
            'mv "$work/elan/toolchains/$tc_dir" "$work/$V"',
            'version=$(LEAN_HOME="$work/$V" inbox "$work" "$work/$V/bin/lean" --version)',
            'if [[ "$V" == nightly-* ]]; then',
            '  [[ "$version" == *"${V#nightly-}"* ]] || die "installed toolchain is not $V: $version"',
            'else',
            '  [[ "$version" == "Lean (version ${V#v},"* ]] || die "installed toolchain is not $V: $version"',
            'fi',
            'tar -C "$work" -cf "$stage/toolchain.tar" "$V"',
            'digest=$(sha256sum "$stage/toolchain.tar" | awk \'{print $1}\')',
            '"$LEAN_KLONE_PY" -c \'import json, sys; print(json.dumps({"sha256": sys.argv[1], "version": sys.argv[2], "tag": sys.argv[3]}))\' \\',
            '  "$digest" "$version" "$V" > "$stage/toolchain.ok"',
            'mv -T "$stage/toolchain.tar" "$OUT"',
            'mv -T "$stage/toolchain.ok" "$OUT.ok"',
            'echo "PACKED $OUT sha256=$digest"',
        ]
        return "\n".join(lines) + "\n"

    if kind == "pack-repo":
        repo_expr = validate_identifier(repo, "repo") if repo else "${REPO_ID:?set REPO_ID}"
        jname = f"lk-pack-{repo_expr}" if repo else "lk-pack-repo"
        comment = f"lean-klone;kind=pack-repo;writer={repo_expr}" if repo else "lean-klone;kind=pack-repo"
        lines = _sbatch_header(job_name=jname, config=config, profile=prof, comment=comment)
        lines += _env_preamble(config, shell_dir)
        lines += [
            "sif_setup",
            "elan_setup",
            f'REPO_ID="{repo_expr}"',
            f'REPOS_JSON="${{REPOS_JSON:-{config.repos_path}}}"',
            'FORCE="${FORCE:-0}"',
            'W=$(mktemp -d "$TMPDIR/pack-repo.XXXXXXXX")',
            'STAGE=""',
            'trap \'if [[ -n "$STAGE" ]]; then rm -rf -- "$STAGE"; fi; rm -rf -- "$W"\' EXIT',
            "# Packs must contain their .olean files even when the Lake artifact cache is enabled.",
            "export LAKE_RESTORE_ARTIFACTS=true",
            'readarray -t PIN < <("$LEAN_KLONE_PY" - "$REPOS_JSON" "$REPO_ID" <<\'PY\'',
            "import json, sys",
            "pins = {p['id']: p for p in json.load(open(sys.argv[1]))['repos']}",
            "p = pins[sys.argv[2]]",
            "for k in ('pack', 'url', 'commit', 'lean_toolchain', 'mathlib_rev'):",
            "    print(p.get(k) or '')",
            "PY",
            ")",
            'PACK="${PIN[0]}" URL="${PIN[1]}" COMMIT="${PIN[2]}" LEAN_TOOLCHAIN="${PIN[3]}" MATHLIB_REV="${PIN[4]}"',
            'PACK_DIR="$LEAN_KLONE_ASSET_ROOT/packs/repos"',
            '[[ "$PACK" =~ ^[a-zA-Z0-9._-]+$ && "$PACK" != . && "$PACK" != .. ]] || die "invalid pack name"',
            'export LEAN_KLONE_PACK_ELAN_HOME="$W/.elan"',
            'mkdir -p "$LEAN_KLONE_ASSET_ROOT/packs/.staging"',
            'STAGE=$(mktemp -d "$LEAN_KLONE_ASSET_ROOT/packs/.staging/pack.XXXXXXXX")',
            'OUT="$PACK_DIR/$PACK.tar"',
            'mkdir -p "$PACK_DIR" "$STAGE" "$LEAN_KLONE_PROJECT_ROOT/logs"',
            'exec 8>"$PACK_DIR/.$PACK.lock"',
            "flock 8",
            'if [[ -s "$OUT" && -s "$OUT.ok" && "$FORCE" != "1" ]]; then',
            '  echo "pack already built: $OUT"; exit 0',
            "fi",
            'GIT_LFS_SKIP_SMUDGE=1 git clone --quiet "$URL" "$W/$PACK"',
            'GIT_LFS_SKIP_SMUDGE=1 git -C "$W/$PACK" checkout --quiet "$COMMIT"',
            'P="$W/$PACK"',
            'got_tc=$(tr -d "\\r\\n" < "$P/lean-toolchain")',
            '[[ "$got_tc" == "$LEAN_TOOLCHAIN" ]] || die "toolchain mismatch: $got_tc != $LEAN_TOOLCHAIN"',
            'if [[ -n "$MATHLIB_REV" && -f "$P/lake-manifest.json" ]]; then',
            '  "$LEAN_KLONE_PY" -c \'import sys; from lean_klone.packs import parse_lake_manifest; _, p = parse_lake_manifest(sys.argv[1]); ml = p.get("mathlib"); (sys.exit(f"mathlib rev mismatch: manifest={ml.rev} != pin={sys.argv[2]}") if (ml and ml.rev != sys.argv[2]) else None)\' "$P/lake-manifest.json" "$MATHLIB_REV" || die "lake-manifest.json mathlib rev does not match repos.json"',
            "fi",
            'pack_inbox "$P" elan toolchain install "$LEAN_TOOLCHAIN" 2>&1 | tail -2',
            'lk_timer_start "fetch"',
            'if [[ -n "$MATHLIB_REV" ]]; then',
            '  if pack_inbox "$P" lake exe cache get > "$W/mathlib-cache.log" 2>&1; then',
            '    grep -v "^WARNING" "$W/mathlib-cache.log" | tail -3 || true',
            "  else",
            '    grep -v "^WARNING" "$W/mathlib-cache.log" | tail -5 || true',
            '    echo "WARN: lake exe cache get failed; falling back to build" >&2',
            "  fi",
            "fi",
            'lk_timer_end "fetch"',
            'lk_timer_start "build"',
            'log="$W/build-$PACK.log"',
            'if ! pack_inbox "$P" lake build --no-ansi > "$log" 2>&1; then',
            '  cp "$log" "$LEAN_KLONE_PROJECT_ROOT/logs/build-$PACK-${SLURM_JOB_ID:-local}.log" || true',
            '  tail -30 "$log" >&2; die "lake build failed"',
            "fi",
            'cp "$log" "$LEAN_KLONE_PROJECT_ROOT/logs/build-$PACK.log"',
            'lk_timer_end "build"',
            "# Let Lake itself confirm all built targets are materialized on disk before packing.",
            'pack_inbox "$P" lake --old build --no-build --no-ansi || die "lake --no-build verification failed before packing"',
            "# Exclude ONLY <pack>/.git and ephemeral *.setup.json; NEVER --exclude=.git (keeps .lake/packages/*/.git and *.trace).",
            'rm -f "$STAGE/$PACK.tar"',
            'tar --exclude="$PACK/.git" --exclude="*.setup.json" -C "$W" -cf "$STAGE/$PACK.tar" "$PACK"',
            '"$LEAN_KLONE_PY" -m lean_klone pack verify "$STAGE/$PACK.tar" --repos-file "$REPOS_JSON" --repo "$REPO_ID" --no-receipt',
            'entries=$(tar -tf "$STAGE/$PACK.tar" | wc -l)',
            'digest=$(sha256sum "$STAGE/$PACK.tar" | awk \'{print $1}\')',
            'bytes=$(stat -c %s "$STAGE/$PACK.tar")',
            '"$LEAN_KLONE_PY" - "$STAGE/$PACK.tar.ok" "$PACK" "$REPO_ID" "$COMMIT" "$LEAN_TOOLCHAIN" "$MATHLIB_REV" "$bytes" "$digest" "$entries" <<\'PY\'',
            "import json, socket, sys, time",
            "from pathlib import Path",
            "out, pack, repo, commit, tc, ml, size, sha, entries = sys.argv[1:10]",
            "receipt = {",
            "    'schema': 1, 'pack': pack, 'repo_id': repo, 'commit': commit,",
            "    'lean_toolchain': tc, 'bytes': int(size),",
            "    'sha256': sha, 'entry_count': int(entries),",
            "    'built': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),",
            "    'node': socket.gethostname(), 'verified': True,",
            "}",
            "if ml:",
            "    receipt['mathlib_rev'] = ml",
            "Path(out).write_text(json.dumps(receipt) + '\\n', encoding='utf-8')",
            "PY",
            'rm -f -- "$OUT.ok"',
            'mv -f "$STAGE/$PACK.tar" "$OUT"',
            'mv -f "$STAGE/$PACK.tar.ok" "$OUT.ok"',
            'echo "PACK OK $OUT bytes=$bytes entries=$entries sha256=$digest"',
        ]
        return "\n".join(lines) + "\n"

    # kind == "compile-server"
    tag = validate_version_tag(toolchain) if toolchain else "${TOOLCHAIN:?set TOOLCHAIN e.g. v4.36.0}"
    layer_arg = base_layer or pack_name
    layer_expr = validate_identifier(layer_arg, "base_layer") if layer_arg else "${BASE_LAYER:?set BASE_LAYER}"
    pointer_str: str | None = None
    if pointer_file is not None:
        pointer_str = str(pointer_file).strip()
        if not pointer_str:
            raise ValidationError("pointer_file must not be empty")
    # Only allow --requeue on compile-server when --ckpt is paired with a shared --pointer-file;
    # without a pointer file + rollover proxy, a requeued job reuses SLURM_JOB_ID on a new node
    # while a stale .ready.json could still point to the old host.
    allow_requeue = bool(use_ckpt and pointer_str is not None)
    lines = _sbatch_header(
        job_name="lk-server",
        config=config,
        profile=prof,
        comment="lean-klone;kind=compile-server",
        use_ckpt=use_ckpt,
        allow_requeue=allow_requeue,
        signal_spec="B:TERM@60",
    )
    lines += _env_preamble(config, shell_dir)
    default_max_lsp = 6 if prof.mem_gb >= 96 else (4 if prof.mem_gb >= 48 else 2)
    walltime_s = parse_slurm_time_seconds(prof.time)
    default_idle_timeout = 0 if pointer_str is not None else 3600
    inbox_default = str(Path(shell_dir) / "inbox") if shell_dir else "${LEAN_KLONE_DIR:?set LEAN_KLONE_DIR}/shell/inbox"
    lines += [
        f'V="{tag}"',
        f'LAYER_NAME="{layer_expr}"',
        'JOB_ID="${SLURM_JOB_ID:-local}${SLURM_RESTART_COUNT:+-r$SLURM_RESTART_COUNT}"',
        'READY_FILE="$LEAN_KLONE_PROJECT_ROOT/runs/server/${JOB_ID}.ready.json"',
        'rm -f -- "$READY_FILE"',
        'ulimit -s unlimited 2>/dev/null || ulimit -s 65536 2>/dev/null || true',
        'ulimit -n 65536 2>/dev/null || true',
        'SERVER_ROOT="$LEAN_KLONE_SCRATCH/server/${JOB_ID}"',
        'SOCKET_PATH="$SERVER_ROOT/api.sock"',
        'mkdir -p -m 0700 "$SERVER_ROOT" "$LEAN_KLONE_PROJECT_ROOT/runs/server"',
        'trap \'rm -f -- "$READY_FILE" "$SOCKET_PATH"; rm -rf -- "$SERVER_ROOT"\' EXIT',
        "sif_setup",
        'lk_timer_start "toolchain_setup"',
        'toolchain_setup "$V"',
        'lk_timer_end "toolchain_setup" "toolchain=$V"',
        'lk_timer_start "base_layer_setup"',
        'base_layer_setup "$LAYER_NAME"',
        'lk_timer_end "base_layer_setup" "layer=$LAYER_NAME"',
        'SERVER_ARGS=(--toolchain "${V}=${LEAN_HOME}" --layer "${LAYER_NAME}:${V}=${LEAN_KLONE_BASE_LAYER}")',
        'for extra_spec in ${EXTRA_LAYERS:-}; do',
        '  extra_layer="${extra_spec%%:*}"',
        '  extra_tc="${extra_spec#*:}"',
        '  toolchain_setup "$extra_tc"',
        '  base_layer_setup "$extra_layer"',
        '  SERVER_ARGS+=(--toolchain "${extra_tc}=${LEAN_HOME}" --layer "${extra_layer}:${extra_tc}=${LEAN_KLONE_BASE_LAYER}")',
        'done',
    ]
    if backend_norm == "rust":
        rust_bin_default = rust_bin_str or ""
        lines += [
            f'INBOX_SRC="${{LEAN_KLONE_INBOX:-{inbox_default}}}"',
            'mkdir -p "$SERVER_ROOT/shell"',
            'cp -L "$INBOX_SRC" "$SERVER_ROOT/shell/inbox"',
            'cp -L "$(dirname "$INBOX_SRC")/env.sh" "$SERVER_ROOT/shell/env.sh"',
            'chmod 0755 "$SERVER_ROOT/shell/inbox"',
            'export LEAN_KLONE_ENV_SH="$SERVER_ROOT/shell/env.sh"',
            'INBOX_BIN="$SERVER_ROOT/shell/inbox"',
            'SERVER_BACKEND="${LEAN_KLONE_BACKEND:-rust}"',
            f'RUST_BIN="${{LEAN_KLONE_RUST_BIN:-{rust_bin_default}}}"',
            'BACKEND_ARGS=(--backend "$SERVER_BACKEND")',
            'if [[ -n "$RUST_BIN" ]]; then BACKEND_ARGS+=(--rust-bin "$RUST_BIN"); fi',
            'if [[ -n "${METRICS_JSONL:-}" ]]; then SERVER_ARGS+=(--metrics-jsonl "$METRICS_JSONL"); fi',
        ]
        if pointer_str is not None:
            lines += [
                f'POINTER_FILE="${{POINTER_FILE:-{pointer_str}}}"',
                'if [[ -n "$POINTER_FILE" ]]; then SERVER_ARGS+=(--pointer-file "$POINTER_FILE"); fi',
            ]
        lines += [
            'if [[ "$SERVER_BACKEND" == "python" ]]; then',
            '  SERVER_ARGS+=(--max-open-files "${MAX_OPEN_FILES:-12}" \\',
            '    --min-scratch-free-gb "${MIN_SCRATCH_FREE_GB:-1}" \\',
            '    --min-ensure-scratch-free-gb "${MIN_ENSURE_SCRATCH_FREE_GB:-25}" \\',
            '    --max-ensure-mem-pct "${MAX_ENSURE_MEM_PCT:-75}" \\',
            f'    --idle-timeout "${{IDLE_TIMEOUT_S:-{default_idle_timeout}}}")',
            '  if [[ "${AUTO_MATERIALIZE_IMPORTS:-1}" == "1" ]]; then SERVER_ARGS+=(--auto-materialize-imports); fi',
            '  if [[ -n "${LAKE_CONFIG:-}" ]]; then SERVER_ARGS+=(--lake-config-file "$LAKE_CONFIG"); fi',
            '  if [[ -n "${TRACE_JSONL:-}" ]]; then SERVER_ARGS+=(--trace-jsonl "$TRACE_JSONL"); fi',
            '  if [[ -n "${TRACE_BLOB_DIR:-}" ]]; then SERVER_ARGS+=(--trace-blob-dir "$TRACE_BLOB_DIR"); fi',
            '  TC_PACKS_DIR="${TOOLCHAIN_PACKS_DIR:-$LEAN_KLONE_ASSET_ROOT/packs/toolchains}"',
            '  if [[ -d "$TC_PACKS_DIR" ]]; then SERVER_ARGS+=(--toolchain-packs-dir "$TC_PACKS_DIR"); fi',
            'fi',
            'echo "STARTING compile-server backend=$SERVER_BACKEND host=$(hostname) job=$JOB_ID layer=$LAYER_NAME toolchain=$V socket=$SOCKET_PATH $(date -u +%FT%TZ)"',
            'SRV_PID=""',
            'SRV_RC=0',
            'trap \'[[ -n "${SRV_PID:-}" ]] && kill -TERM "$SRV_PID" 2>/dev/null || true\' TERM INT',
            '"$LEAN_KLONE_PY" -m lean_klone serve \\',
            '  "${BACKEND_ARGS[@]}" \\',
            '  --work-root "$SERVER_ROOT" \\',
            '  --socket "$SOCKET_PATH" \\',
            '  --ready-file "$READY_FILE" \\',
            '  --job-id "$JOB_ID" \\',
            f'  --walltime-s "{walltime_s}" \\',
            f'  --mem-gb "{prof.mem_gb}" \\',
            '  --inbox "$INBOX_BIN" \\',
            '  --isolated \\',
            '  "${SERVER_ARGS[@]}" \\',
            '  --build-slots "${BUILD_SLOTS:-1}" \\',
            f'  --max-lsp-sessions "${{MAX_LSP_SESSIONS:-{default_max_lsp}}}" \\',
            '  --max-lsp-session-mem-pct "${MAX_LSP_SESSION_MEM_PCT:-20}" 6>&- &',
            'SRV_PID=$!',
            'set +e',
            'wait "$SRV_PID"',
            'SRV_RC=$?',
            'while kill -0 "$SRV_PID" 2>/dev/null; do',
            '  wait "$SRV_PID"',
            '  SRV_RC=$?',
            'done',
            'set -e',
            'exit "$SRV_RC"',
        ]
        return "\n".join(lines) + "\n"

    lines += [
        f'INBOX_BIN="${{LEAN_KLONE_INBOX:-{inbox_default}}}"',
        'if [[ "${AUTO_MATERIALIZE_IMPORTS:-1}" == "1" ]]; then SERVER_ARGS+=(--auto-materialize-imports); fi',
        'if [[ -n "${LAKE_CONFIG:-}" ]]; then SERVER_ARGS+=(--lake-config-file "$LAKE_CONFIG"); fi',
        'if [[ -n "${TRACE_JSONL:-}" ]]; then SERVER_ARGS+=(--trace-jsonl "$TRACE_JSONL"); fi',
        'if [[ -n "${TRACE_BLOB_DIR:-}" ]]; then SERVER_ARGS+=(--trace-blob-dir "$TRACE_BLOB_DIR"); fi',
        'if [[ -n "${METRICS_JSONL:-}" ]]; then SERVER_ARGS+=(--metrics-jsonl "$METRICS_JSONL"); fi',
    ]
    if pointer_str is not None:
        lines += [
            f'POINTER_FILE="${{POINTER_FILE:-{pointer_str}}}"',
            'if [[ -n "$POINTER_FILE" ]]; then SERVER_ARGS+=(--pointer-file "$POINTER_FILE"); fi',
        ]
    lines += [
        'TC_PACKS_DIR="${TOOLCHAIN_PACKS_DIR:-$LEAN_KLONE_ASSET_ROOT/packs/toolchains}"',
        'if [[ -d "$TC_PACKS_DIR" ]]; then SERVER_ARGS+=(--toolchain-packs-dir "$TC_PACKS_DIR"); fi',
        'echo "STARTING compile-server host=$(hostname) job=$JOB_ID layer=$LAYER_NAME toolchain=$V socket=$SOCKET_PATH $(date -u +%FT%TZ)"',
        'SRV_PID=""',
        'SRV_RC=0',
        'trap \'[[ -n "${SRV_PID:-}" ]] && kill -TERM "$SRV_PID" 2>/dev/null || true\' TERM INT',
        '"$LEAN_KLONE_PY" -m lean_klone server run \\',
        '  --work-root "$SERVER_ROOT" \\',
        '  --socket "$SOCKET_PATH" \\',
        '  --ready-file "$READY_FILE" \\',
        '  --job-id "$JOB_ID" \\',
        f'  --walltime-s "{walltime_s}" \\',
        f'  --mem-gb "{prof.mem_gb}" \\',
        '  --inbox "$INBOX_BIN" \\',
        '  --isolated \\',
        '  "${SERVER_ARGS[@]}" \\',
        '  --build-slots "${BUILD_SLOTS:-1}" \\',
        f'  --max-lsp-sessions "${{MAX_LSP_SESSIONS:-{default_max_lsp}}}" \\',
        '  --max-open-files "${MAX_OPEN_FILES:-12}" \\',
        '  --max-lsp-session-mem-pct "${MAX_LSP_SESSION_MEM_PCT:-20}" \\',
        '  --min-scratch-free-gb "${MIN_SCRATCH_FREE_GB:-1}" \\',
        '  --min-ensure-scratch-free-gb "${MIN_ENSURE_SCRATCH_FREE_GB:-25}" \\',
        '  --max-ensure-mem-pct "${MAX_ENSURE_MEM_PCT:-75}" \\',
        f'  --idle-timeout "${{IDLE_TIMEOUT_S:-{default_idle_timeout}}}" 6>&- &',
        'SRV_PID=$!',
        'set +e',
        'wait "$SRV_PID"',
        'SRV_RC=$?',
        'while kill -0 "$SRV_PID" 2>/dev/null; do',
        '  wait "$SRV_PID"',
        '  SRV_RC=$?',
        'done',
        'set -e',
        'exit "$SRV_RC"',
    ]
    return "\n".join(lines) + "\n"


@dataclass(frozen=True)
class CapacityAdvice:
    """Transparent node + Slurm capacity snapshot for HPC-friendly scaling decisions."""

    recommendation: str
    reason: str
    server_health: Mapping[str, Any] | None
    server_layers: tuple[Mapping[str, Any], ...]
    slurm_available: bool
    partitions: tuple[Mapping[str, Any], ...]
    account_jobs: Mapping[str, Any]
    suggested_commands: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": True,
            "recommendation": self.recommendation,
            "reason": self.reason,
            "server_health": dict(self.server_health) if self.server_health is not None else None,
            "server_layers": [dict(r) for r in self.server_layers],
            "slurm_available": self.slurm_available,
            "partitions": [dict(p) for p in self.partitions],
            "account_jobs": dict(self.account_jobs),
            "suggested_commands": list(self.suggested_commands),
        }


def _parse_sinfo_partitions(raw: str) -> list[dict[str, Any]]:
    """Parse `sinfo -h -o '%P|%a|%D|%C'` output into per-partition CPU/node summaries."""
    out: list[dict[str, Any]] = []
    for line in raw.splitlines():
        parts = [p.strip() for p in line.split("|")]
        if len(parts) < 4:
            continue
        pname = parts[0].rstrip("*")
        avail = parts[1]
        try:
            nodes = int(parts[2])
        except ValueError:
            nodes = 0
        cpu_fields = parts[3].split("/")
        alloc_c = idle_c = other_c = total_c = 0
        if len(cpu_fields) == 4:
            try:
                alloc_c, idle_c, other_c, total_c = (int(x) for x in cpu_fields)
            except ValueError:
                pass
        out.append(
            {
                "partition": pname,
                "avail": avail,
                "nodes": nodes,
                "cpus_allocated": alloc_c,
                "cpus_idle": idle_c,
                "cpus_other": other_c,
                "cpus_total": total_c,
            }
        )
    return out


def _parse_squeue_account(raw: str, *, current_user: str) -> dict[str, Any]:
    """Parse `squeue -h -A <acct> -o '%i|%P|%u|%T|%C|%m'` into labmate vs own-user contention stats."""
    running = 0
    pending = 0
    labmate_running_cpus = 0
    labmate_pending_jobs = 0
    own_jobs = 0
    for line in raw.splitlines():
        parts = [p.strip() for p in line.split("|")]
        if len(parts) < 5:
            continue
        user = parts[2]
        state = parts[3].upper()
        try:
            cpus = int(parts[4])
        except ValueError:
            cpus = 0
        if user == current_user:
            own_jobs += 1
        if state == "RUNNING":
            running += 1
            if user != current_user:
                labmate_running_cpus += cpus
        elif state == "PENDING":
            pending += 1
            if user != current_user:
                labmate_pending_jobs += 1
    return {
        "running_jobs": running,
        "pending_jobs": pending,
        "labmate_running_cpus": labmate_running_cpus,
        "labmate_pending_jobs": labmate_pending_jobs,
        "own_jobs": own_jobs,
    }


def advise_cluster_capacity(
    *,
    server_health: Mapping[str, Any] | None = None,
    server_layers: Sequence[Mapping[str, Any]] = (),
    requested_toolchain: str | None = None,
    requested_packages: Mapping[str, str] | None = None,
    account: str = "amath",
    partitions: Sequence[str] = ("ckpt-all", "cpu-g2"),
    min_scratch_gb: float = 25.0,
    max_mem_pct: float = 75.0,
    sinfo_output: str | None = None,
    squeue_output: str | None = None,
    current_user: str | None = None,
) -> CapacityAdvice:
    """Inspect current compile-server headroom + live Slurm state to guide HPC-friendly scaling."""
    user = current_user or os.environ.get("USER", "")
    slurm_available = False
    part_rows: list[dict[str, Any]] = []
    acct_stats: dict[str, Any] = {}

    if sinfo_output is not None:
        slurm_available = True
        part_rows = _parse_sinfo_partitions(sinfo_output)
    elif shutil.which("sinfo"):
        res = subprocess.run(
            ["sinfo", "-h", "-p", ",".join(partitions), "-o", "%P|%a|%D|%C"],
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode == 0:
            slurm_available = True
            part_rows = _parse_sinfo_partitions(res.stdout)

    if squeue_output is not None:
        slurm_available = True
        acct_stats = _parse_squeue_account(squeue_output, current_user=user)
    elif shutil.which("squeue"):
        res = subprocess.run(
            ["squeue", "-h", "-A", account, "-o", "%i|%P|%u|%T|%C|%m"],
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode == 0:
            slurm_available = True
            acct_stats = _parse_squeue_account(res.stdout, current_user=user)

    if requested_toolchain and server_layers:
        req_pins = dict(requested_packages or {})
        for layer in server_layers:
            if str(layer.get("toolchain", "")) == requested_toolchain and manifest_pins_are_subset(
                req_pins, layer.get("packages") or {}
            ):
                return CapacityAdvice(
                    recommendation="reuse_current_node",
                    reason=f"existing layer {layer.get('name')!r} already satisfies toolchain {requested_toolchain} and manifest pins",
                    server_health=server_health,
                    server_layers=tuple(server_layers),
                    slurm_available=slurm_available,
                    partitions=tuple(part_rows),
                    account_jobs=acct_stats,
                    suggested_commands=(f"lean-klone work check --layer {layer.get('name')} <file.lean>",),
                )

    tight_reasons: list[str] = []
    if server_health is not None:
        free_gb = float(server_health.get("scratch_free_bytes", 0)) / (1024**3)
        if free_gb < min_scratch_gb:
            tight_reasons.append(f"scratch free {free_gb:.1f} GiB < {min_scratch_gb:.1f} GiB")
        soft_lim = server_health.get("memory_soft_limit_bytes")
        used = float(server_health.get("memory_used_bytes", 0))
        if soft_lim and float(soft_lim) > 0:
            est_total = float(soft_lim) / 0.80
            pct = (used / est_total) * 100.0
            if pct >= max_mem_pct:
                tight_reasons.append(f"working-set memory ~{pct:.1f}% >= {max_mem_pct:.1f}%")
        warm_lsp = int(server_health.get("warm_lsp_sessions", 0))
        busy_lsp = int(server_health.get("busy_lsp_sessions", 0))
        max_lsp = int(server_health.get("max_lsp_sessions", 1))
        active_builds = int(server_health.get("active_builds", 0))
        effective_lsp = max(warm_lsp, busy_lsp)
        if busy_lsp >= max_lsp:
            tight_reasons.append(f"LSP pool saturated ({busy_lsp}/{max_lsp} busy, {warm_lsp}/{max_lsp} warm)")
        elif effective_lsp >= max_lsp and active_builds > 0:
            tight_reasons.append(f"LSP pool full ({effective_lsp}/{max_lsp}) with active builds")

    ckpt_idle = next((p["cpus_idle"] for p in part_rows if p["partition"] == "ckpt-all"), 0)
    labmate_busy = int(acct_stats.get("labmate_pending_jobs", 0)) > 0 or int(acct_stats.get("labmate_running_cpus", 0)) >= 64

    if not tight_reasons and server_health is not None:
        return CapacityAdvice(
            recommendation="ensure_on_current_node",
            reason="current node has sufficient RAM and /scr headroom; avoid allocating an extra Klone node",
            server_health=server_health,
            server_layers=tuple(server_layers),
            slurm_available=slurm_available,
            partitions=tuple(part_rows),
            account_jobs=acct_stats,
            suggested_commands=(
                "lean-klone work ensure-env --toolchain <tag> --manifest lake-manifest.json",
            ),
        )

    if ckpt_idle >= 32 or labmate_busy:
        part_note = (
            f"ckpt-all has {ckpt_idle} idle CPUs; {account} cpu-g2 has labmate contention"
            if labmate_busy
            else f"ckpt-all has {ckpt_idle} idle CPUs"
        )
        return CapacityAdvice(
            recommendation="launch_overflow_node_on_ckpt_all",
            reason=("; ".join(tight_reasons) if tight_reasons else "no active compile server queried") + f" ({part_note})",
            server_health=server_health,
            server_layers=tuple(server_layers),
            slurm_available=slurm_available,
            partitions=tuple(part_rows),
            account_jobs=acct_stats,
            suggested_commands=(
                "lean-klone job render compile-server --ckpt --profile medium --out overflow-server.job",
                "sbatch overflow-server.job",
            ),
        )

    return CapacityAdvice(
        recommendation="clean_idle_then_ensure",
        reason=("; ".join(tight_reasons) if tight_reasons else "cluster headroom tight; reclaim existing node space first"),
        server_health=server_health,
        server_layers=tuple(server_layers),
        slurm_available=slurm_available,
        partitions=tuple(part_rows),
        account_jobs=acct_stats,
        suggested_commands=(
            "lean-klone work workspaces",
            "lean-klone work clean --workspace <idle-ws>",
        ),
    )
