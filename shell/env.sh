#!/usr/bin/env bash
# Shared Klone Lean 4 runtime environment. Source this file; do not execute it.
#
#   source "/path/to/lean-klone/shell/env.sh"
#
# Provides:
#   - Node-local TMPDIR enforcement (never GPFS)
#   - Login-node safety guard (`require_compute_node`)
#   - flock-guarded local NVMe container staging (`sif_setup`)
#   - flock-guarded atomic `toolchain_setup <V>` (elan-free runtime)
#   - flock-guarded `elan_setup` (pack builders only)
#   - Trusted `inbox DIR CMD...` and hardened `inbox --isolated DIR CMD...`
#   - `pack_inbox DIR CMD...` for pack-repo / pack-toolchain jobs
#   - Cross-host deterministic `content_sha` via Python (`lean_klone.hashing`)
#   - Phase timing helpers (`lk_timer_*`) and receipt-verified `base_layer_setup`

_LK_USER="${USER:-$(id -un)}"
LEAN_KLONE_ASSET_ROOT="${LEAN_KLONE_ASSET_ROOT:-/gscratch/amath/$_LK_USER/lean-klone}"
LEAN_KLONE_PROJECT_ROOT="${LEAN_KLONE_PROJECT_ROOT:-${ROOT:-$PWD}}"
LEAN_KLONE_SIF="${LEAN_KLONE_SIF:-${SIF:-$LEAN_KLONE_ASSET_ROOT/containers/noble-scm.sif}}"
LEAN_KLONE_ELAN_PACK="${LEAN_KLONE_ELAN_PACK:-$LEAN_KLONE_ASSET_ROOT/packs/elan-minimal.tar}"
LEAN_KLONE_SCRATCH="${LEAN_KLONE_SCRATCH:-${L:-/scr/$_LK_USER/lean-klone}}"
LEAN_KLONE_PY="${LEAN_KLONE_PY:-${PY:-/usr/bin/python3.12}}"
LEAN_KLONE_TRUSTED_BINDS="${LEAN_KLONE_TRUSTED_BINDS:-/mmfs1,/gscratch,/scr}"
LEAN_KLONE_APPTAINER="${LEAN_KLONE_APPTAINER:-${APPTAINER_BIN:-apptainer}}"

# Force TMPDIR onto node-local scratch. Slurm pre-sets TMPDIR to a GPFS path,
# and bash heredocs / intermediate build writes then cross GPFS or hit home quota.
export TMPDIR="${LEAN_KLONE_TMPDIR:-/scr/$_LK_USER/tmp}"
mkdir -p "$TMPDIR" "$LEAN_KLONE_SCRATCH"

# Backwards-compatible aliases for scripts migrating from lean-to/klone/lib/env.sh
ROOT="$LEAN_KLONE_PROJECT_ROOT"
SIF="$LEAN_KLONE_SIF"
PY="$LEAN_KLONE_PY"
L="$LEAN_KLONE_SCRATCH"

die() {
  echo "FATAL: $*" >&2
  exit 1
}

is_login_node() {
  local host
  host="${LEAN_KLONE_HOSTNAME:-$(hostname -s 2>/dev/null || hostname)}"
  [[ "$host" == klone-login* || "$host" == *login* ]]
}

require_compute_node() {
  if [[ "${LEAN_KLONE_ALLOW_LOGIN:-0}" == "1" ]]; then
    return 0
  fi
  if is_login_node; then
    die "refusing heavy Lean/pack operation on login node (${LEAN_KLONE_HOSTNAME:-$(hostname)}); submit a Slurm job (or set LEAN_KLONE_ALLOW_LOGIN=1 for testing)"
  fi
}

# A toolchain tag V is the part after the colon, e.g. v4.37.0-rc1, v4.37.0-beta1, nightly-2026-12-19, pr-release-1234.
check_version_tag() {
  [[ "${1:-}" =~ ^(v[0-9]+\.[0-9]+\.[0-9]+(-(rc|beta)[0-9]+)?|nightly-[0-9]{4}-[0-9]{2}-[0-9]{2}|pr-release-[0-9]+)$ ]] \
    || die "invalid Lean toolchain tag: '${1:-}'"
}

# Locate toolchain-<V>.tar in your asset root first, then project-local packs/.
find_toolchain_tar() {
  local V="${1:-}"
  check_version_tag "$V"
  local candidates=(
    "$LEAN_KLONE_ASSET_ROOT/packs/toolchains/toolchain-$V.tar"
    "$LEAN_KLONE_ASSET_ROOT/packs/toolchain-$V.tar"
    "$LEAN_KLONE_PROJECT_ROOT/packs/toolchains/toolchain-$V.tar"
    "$LEAN_KLONE_PROJECT_ROOT/packs/toolchain-$V.tar"
  )
  local c
  for c in "${candidates[@]}"; do
    if [[ -s "$c" ]]; then
      echo "$c"
      return 0
    fi
  done
  return 1
}

# Extract elan bootstrap tar once per node (pack builders only).
elan_setup() {
  require_compute_node
  [[ -f "$LEAN_KLONE_SCRATCH/elan/.ok" ]] && return 0
  [[ -s "$LEAN_KLONE_ELAN_PACK" ]] || die "missing elan pack: $LEAN_KLONE_ELAN_PACK"
  mkdir -p "$LEAN_KLONE_SCRATCH"
  (
    flock 9
    if [[ ! -f "$LEAN_KLONE_SCRATCH/elan/.ok" ]]; then
      local stage
      stage=$(mktemp -d "$LEAN_KLONE_SCRATCH/.elan-extract.XXXXXXXX")
      trap 'rm -rf -- "$stage"' EXIT
      tar -C "$stage" -xf "$LEAN_KLONE_ELAN_PACK"
      [[ -d "$stage/elan" ]] || die "elan pack did not contain top-level elan/ directory"
      touch "$stage/elan/.ok"
      [[ ! -e "$LEAN_KLONE_SCRATCH/elan" ]] || die "incomplete elan directory: $LEAN_KLONE_SCRATCH/elan"
      mv -T "$stage/elan" "$LEAN_KLONE_SCRATCH/elan"
    fi
  ) 9>"$LEAN_KLONE_SCRATCH/.elan.lock"
  [[ -f "$LEAN_KLONE_SCRATCH/elan/.ok" ]] || die "elan extraction failed"
}

# toolchain_setup V: extract toolchain-V.tar once per node under flock, check that
# `lean --version` matches V exactly, and export LEAN_HOME and LEAN_VERSION.
toolchain_setup() {
  require_compute_node
  local V="${1:-}"
  check_version_tag "$V"
  local tar_path
  tar_path=$(find_toolchain_tar "$V") || die "no toolchain tar found for $V (checked asset root $LEAN_KLONE_ASSET_ROOT and project $LEAN_KLONE_PROJECT_ROOT)"

  export LEAN_HOME="$LEAN_KLONE_SCRATCH/toolchains/$V"
  export LEAN_VERSION="$V"
  mkdir -p "$LEAN_KLONE_SCRATCH/toolchains"
  (
    flock 9
    if [[ ! -f "$LEAN_HOME/.ok" ]]; then
      local stage version
      stage=$(mktemp -d "$LEAN_KLONE_SCRATCH/toolchains/.extract.XXXXXXXX")
      trap 'rm -rf -- "$stage"' EXIT
      tar -xf "$tar_path" -C "$stage"
      [[ -x "$stage/$V/bin/lean" ]] || die "toolchain tar missing $V/bin/lean: $tar_path"
      version=$(LEAN_HOME="$stage/$V" inbox "$stage" "$stage/$V/bin/lean" --version)
      # Exact prefix match: a substring test would accept 4.36.0-rc1 for 4.36.0.
      if [[ "$V" == nightly-* || "$V" == pr-release-* ]]; then
        [[ "$version" == "Lean (version "*"$V,"* ]] || die "toolchain tar is not $V: $version"
      else
        [[ "$version" == "Lean (version ${V#v},"* ]] || die "toolchain tar is not $V: $version"
      fi
      touch "$stage/$V/.ok"
      [[ ! -e "$LEAN_HOME" ]] || die "incomplete toolchain directory: $LEAN_HOME"
      mv -T "$stage/$V" "$LEAN_HOME"
    fi
  ) 9>"$LEAN_KLONE_SCRATCH/toolchains/.$V.lock"
}

# Run a command inside the Apptainer container.
#   inbox DIR CMD...               (trusted lab tools & repos)
#   inbox --isolated DIR CMD...    (hardened sandbox for untrusted candidate code)
inbox() (
  exec 6>&- 7>&- 8>&-
  local dir var path pkg_real apptainer_bin
  apptainer_bin="${LEAN_KLONE_APPTAINER:-apptainer}"
  local -a flags=()
  if [[ "${1:-}" == "--isolated" ]]; then
    shift
    dir="${1:?inbox --isolated requires DIR}"
    shift
    (( $# > 0 )) || die "inbox --isolated requires CMD..."
    [[ -d "$dir" ]] || die "inbox --isolated directory does not exist: $dir"
    dir="$(cd "$dir" && pwd -P)"
    # Scrub all container pass-through environment variables so nothing leaks into sandbox.
    for var in ${!APPTAINER_@} ${!APPTAINERENV_@} ${!SINGULARITY_@} ${!SINGULARITYENV_@}; do
      unset "$var"
    done
    local _dir_mode="ro"
    if [[ "${INBOX_RW_DIR:-0}" == "1" ]]; then _dir_mode="rw"; fi
    flags=(
      --containall
      --cleanenv
      --no-mount bind-paths,hostfs,home,cwd
      --net
      --network none
      --bind "${LEAN_HOME:?LEAN_HOME must be set}:${LEAN_HOME}:ro"
      --bind "$dir:$dir:${_dir_mode}"
      --env "PATH=${LEAN_HOME}/bin:/usr/bin:/bin"
      --env "LAKE_NO_CACHE=1"
      --env "LAKE_ARTIFACT_CACHE=false"
    )
    local eff_threads="${LEAN_NUM_THREADS:-${SLURM_CPUS_PER_TASK:-}}"
    if [[ -n "$eff_threads" ]]; then
      [[ "$eff_threads" =~ ^[1-9][0-9]*$ ]] || die "LEAN_NUM_THREADS must be a positive integer: $eff_threads"
      flags+=(--env "LEAN_NUM_THREADS=$eff_threads")
    fi
    if [[ -n "${TZ:-}" && "$TZ" =~ ^[A-Za-z0-9_/+:-]{1,64}$ ]]; then
      flags+=(--env "TZ=$TZ")
    fi
    if [[ "${INBOX_RW_LAKE:-0}" == "1" ]]; then
      mkdir -p "$dir/.lake"
      flags+=(--bind "$dir/.lake:$dir/.lake:rw")
    fi
    if [[ -d "$dir/.lake/packages" ]]; then
      pkg_real="$(cd "$dir/.lake/packages" && pwd -P)"
      flags+=(--bind "$pkg_real:$pkg_real:ro")
    fi
    if [[ -n "${INBOX_RW_BINDS:-}" || -n "${INBOX_OUT_DIR:-}" ]]; then
      local _rw_list="${INBOX_RW_BINDS:-$INBOX_OUT_DIR}"
      local _rw_real
      while IFS= read -r path; do
        [[ -z "$path" ]] && continue
        [[ "$path" == *:* || "$path" == *,* ]] && die "invalid character in INBOX_RW_BINDS: $path"
        [[ ! -L "$path" && -d "$path" ]] || die "INBOX_RW_BINDS must be a non-symlink directory: $path"
        _rw_real="$(cd "$path" && pwd -P)"
        [[ "$_rw_real" == "$LEAN_HOME" || "$_rw_real" == "$LEAN_HOME"/* || "$LEAN_HOME" == "$_rw_real"/* ]] && die "INBOX_RW_BINDS overlaps LEAN_HOME: $_rw_real"
        if [[ "${INBOX_RW_DIR:-0}" != "1" ]]; then
          [[ "$_rw_real" == "$dir" || "$_rw_real" == "$dir"/* || "$dir" == "$_rw_real"/* ]] && die "INBOX_RW_BINDS overlaps read-only project dir: $_rw_real"
        fi
        flags+=(--bind "$_rw_real:$_rw_real:rw")
      done <<< "$_rw_list"
    fi
    if [[ -n "${INBOX_RO:-}" ]]; then
      while IFS= read -r path; do
        [[ -z "$path" ]] || flags+=(--bind "$path:$path:ro")
      done <<< "$INBOX_RO"
    fi
    exec "$apptainer_bin" exec "${flags[@]}" --pwd "$dir" "$LEAN_KLONE_SIF" "$@"
  fi

  dir="${1:?inbox requires DIR}"
  shift
  (( $# > 0 )) || die "inbox requires CMD..."
  if [[ -d "$dir" ]]; then
    dir="$(cd "$dir" && pwd -P)"
  fi
  flags=(--bind "$LEAN_KLONE_TRUSTED_BINDS")
  if [[ -n "${INBOX_BIND:-}" ]]; then
    flags+=(--bind "$INBOX_BIND")
  fi
  local eff_threads="${LEAN_NUM_THREADS:-${SLURM_CPUS_PER_TASK:-}}"
  local -a env_args=("PATH=${LEAN_HOME:?LEAN_HOME must be set}/bin:$PATH" GIT_LFS_SKIP_SMUDGE=1)
  if [[ -n "$eff_threads" ]]; then
    [[ "$eff_threads" =~ ^[1-9][0-9]*$ ]] || die "LEAN_NUM_THREADS must be a positive integer: $eff_threads"
    env_args+=("LEAN_NUM_THREADS=$eff_threads")
  fi
  exec "$apptainer_bin" exec "${flags[@]}" --pwd "$dir" "$LEAN_KLONE_SIF" \
    env "${env_args[@]}" "$@"
)

# Container entry point for pack builders (uses node-local elan).
pack_inbox() {
  local dir="${1:?pack_inbox requires DIR}"
  shift
  (( $# > 0 )) || die "pack_inbox requires CMD..."
  "${LEAN_KLONE_APPTAINER:-apptainer}" exec --bind "$LEAN_KLONE_TRUSTED_BINDS" --pwd "$dir" "$LEAN_KLONE_SIF" \
    env "ELAN_HOME=${LEAN_KLONE_PACK_ELAN_HOME:-$LEAN_KLONE_SCRATCH/elan}" \
        "PATH=$LEAN_KLONE_SCRATCH/elan/bin:$PATH" \
        GIT_LFS_SKIP_SMUDGE=1 "$@" 6>&- 7>&- 8>&-
}

# Cross-host deterministic 12-char content hash (avoids GNU tar 1.30 vs 1.35 drift).
content_sha() {
  local py_bin="$LEAN_KLONE_PY"
  if ! command -v "$py_bin" >/dev/null 2>&1; then
    py_bin="python3"
  fi
  "$py_bin" -m lean_klone hash "$@"
}

# ---------------------------------------------------------------------------
# Phase timing instrumentation & flock-guarded base layer / pack extraction
# ---------------------------------------------------------------------------

declare -gA _LK_TIMERS=()

lk_timer_start() {
  local phase="${1:?lk_timer_start requires PHASE}"
  local now_ms
  now_ms=$(date +%s%3N 2>/dev/null || echo "$(( $(date +%s) * 1000 ))")
  _LK_TIMERS["$phase"]="$now_ms"
}

lk_timer_end() {
  local phase="${1:?lk_timer_end requires PHASE}"
  shift
  local now_ms start_ms diff_ms sec ms extra
  now_ms=$(date +%s%3N 2>/dev/null || echo "$(( $(date +%s) * 1000 ))")
  start_ms="${_LK_TIMERS[$phase]:-$now_ms}"
  diff_ms=$(( now_ms - start_ms ))
  if (( diff_ms < 0 )); then diff_ms=0; fi
  sec=$(( diff_ms / 1000 ))
  ms=$(( diff_ms % 1000 ))
  extra=""
  if (( $# > 0 )); then
    extra=" $*"
  fi
  printf 'TIMING phase=%s elapsed_s=%d.%03d%s\n' "$phase" "$sec" "$ms" "$extra"
}

# find_layer_or_pack_tar NAME: print the first `<NAME>.tar` found on the layer search path:
#   $OUTPUT_PACK_DIR (if set), $LEAN_KLONE_LAYER_DIRS (':'-separated; rendered from [lab].layer_dirs
#   and scratch.scrubbed_root), $LEAN_KLONE_LAYER_OUTPUT_DIR, then the legacy asset/project locations.
find_layer_or_pack_tar() {
  local name="${1:?find_layer_or_pack_tar requires NAME}"
  [[ "$name" != . && "$name" != .. && "$name" =~ ^[a-zA-Z0-9._-]+$ ]] || die "invalid pack/layer name: '$name'"
  local dirs=() extra=()
  if [[ -n "${OUTPUT_PACK_DIR:-}" ]]; then dirs+=("$OUTPUT_PACK_DIR"); fi
  if [[ -n "${LEAN_KLONE_LAYER_DIRS:-}" ]]; then
    IFS=: read -r -a extra <<< "$LEAN_KLONE_LAYER_DIRS"
    dirs+=(${extra[@]+"${extra[@]}"})
  fi
  if [[ -n "${LEAN_KLONE_LAYER_OUTPUT_DIR:-}" ]]; then dirs+=("$LEAN_KLONE_LAYER_OUTPUT_DIR"); fi
  dirs+=(
    "$LEAN_KLONE_ASSET_ROOT/packs/layers"
    "$LEAN_KLONE_ASSET_ROOT/packs/repos"
    "$LEAN_KLONE_PROJECT_ROOT/packs/layers"
    "$LEAN_KLONE_PROJECT_ROOT/packs"
  )
  local d
  for d in "${dirs[@]}"; do
    [[ -n "$d" ]] || continue
    if [[ -s "$d/$name.tar" ]]; then
      echo "$d/$name.tar"
      return 0
    fi
  done
  echo "searched: ${dirs[*]}" >&2
  return 1
}

# base_layer_setup NAME [TAR_PATH]: extract a shared immutable base dependency layer or repo pack
# once per compute node onto $LEAN_KLONE_SCRATCH/layers/<NAME>-<sha12> under flock.
#
# The extraction directory is keyed by the receipt's sha256, so republishing a layer under the
# same name (FORCE=1) never reuses a stale extraction. A `<tar>.ok` receipt is required (a missing
# receipt usually means the layer is mid-publish); LEAN_KLONE_ALLOW_UNRECEIPTED_LAYER=1 overrides
# and keys by file identity instead. The tar is opened before the receipt is read and its sha256 is
# verified while extracting (LEAN_KLONE_LAYER_VERIFY_SHA256=0 skips the digest check).
base_layer_setup() {
  require_compute_node
  local name="${1:?base_layer_setup requires LAYER_NAME}"
  local tar_path="${2:-}"
  [[ "$name" != . && "$name" != .. && "$name" =~ ^[a-zA-Z0-9._-]+$ ]] || die "invalid layer name: '$name'"
  if [[ -z "$tar_path" ]]; then
    tar_path=$(find_layer_or_pack_tar "$name") || die "no layer/pack tar found for '$name'"
  fi
  [[ -s "$tar_path" ]] || die "missing layer/pack tar: $tar_path"

  local py_bin="$LEAN_KLONE_PY"
  if ! command -v "$py_bin" >/dev/null 2>&1; then py_bin="python3"; fi

  # Pin the tar's inode first so a concurrent republish cannot pair an old tar with a new receipt.
  local tar_fd
  exec {tar_fd}<"$tar_path"
  local expect_sha="" key=""
  if [[ -f "$tar_path.ok" ]]; then
    expect_sha=$("$py_bin" -c 'import json, os, re, sys; from pathlib import Path
r = json.loads(Path(sys.argv[2]).read_text(encoding="utf-8"))
if r.get("verified") is not True: raise SystemExit("receipt is not verified")
exp = r.get("bytes")
actual = os.fstat(int(sys.argv[1])).st_size
if not isinstance(exp, int) or isinstance(exp, bool): raise SystemExit("receipt has no integer bytes field")
if exp != actual: raise SystemExit(f"size mismatch: receipt={exp} actual={actual}")
sha = r.get("sha256")
if not isinstance(sha, str) or not re.fullmatch(r"[0-9a-f]{64}", sha): raise SystemExit("receipt has no valid sha256")
print(sha)' "$tar_fd" "$tar_path.ok") || { exec {tar_fd}<&-; die "invalid layer/pack receipt: $tar_path.ok"; }
    key="${expect_sha:0:12}"
  elif [[ "${LEAN_KLONE_ALLOW_UNRECEIPTED_LAYER:-0}" == "1" ]]; then
    echo "WARN: no receipt for $tar_path; keying extraction by file identity (LEAN_KLONE_ALLOW_UNRECEIPTED_LAYER=1)" >&2
    key="nr$(stat -Lc '%d:%i:%s:%Y' -- "/proc/self/fd/$tar_fd" | sha256sum | cut -c1-10)"
  else
    exec {tar_fd}<&-
    die "missing receipt $tar_path.ok (layer may be mid-publish; set LEAN_KLONE_ALLOW_UNRECEIPTED_LAYER=1 to override)"
  fi

  local dest_root="$LEAN_KLONE_SCRATCH/layers"
  local dest="$dest_root/$name-$key"
  mkdir -p "$dest_root"
  lk_timer_start "base_layer_setup"
  local hit=1
  if [[ ! -f "$dest/.ok" ]]; then
    (
      flock 9
      if [[ ! -f "$dest/.ok" ]]; then
        local stage
        stage=$(mktemp -d "$dest_root/.extract.XXXXXXXX")
        trap 'rm -rf -- "$stage"' EXIT
        if [[ -n "$expect_sha" && "${LEAN_KLONE_LAYER_VERIFY_SHA256:-1}" != "0" ]]; then
          mkfifo "$stage/.stream"
          tar -C "$stage" -xf "$stage/.stream" &
          local tar_pid=$! got_sha
          got_sha=$(tee -p "$stage/.stream" <&"$tar_fd" | sha256sum | cut -d' ' -f1) || true
          wait "$tar_pid" || die "failed to extract layer tar: $tar_path"
          rm -f "$stage/.stream"
          [[ "$got_sha" == "$expect_sha" ]] || die "layer tar sha256 $got_sha != receipt $expect_sha: $tar_path"
        else
          tar -C "$stage" -xf - <&"$tar_fd" || die "failed to extract layer tar: $tar_path"
        fi
        [[ -f "$stage/$name/lean-toolchain" ]] || die "layer tar missing $name/lean-toolchain: $tar_path"
        if [[ "${LEAN_KLONE_SKIP_LAYER_TRACE_CHECK:-0}" != "1" ]]; then
          local first_trace=""
          if [[ -d "$stage/$name/.lake" ]]; then
            first_trace=$(find "$stage/$name/.lake" -name '*.trace' -print -quit 2>/dev/null || true)
          fi
          [[ -n "$first_trace" ]] || die "layer tar missing Lake *.trace files: $tar_path"
        fi
        if [[ -d "$stage/$name/.lake/packages" ]] && command -v git >/dev/null 2>&1; then
          local pkg _git_pid
          local -a _git_pids=()
          for pkg in "$stage/$name/.lake/packages"/*; do
            [[ -d "$pkg/.git" ]] || continue
            ( git -C "$pkg" config core.trustctime false >/dev/null 2>&1 || true; git -C "$pkg" update-index --refresh -q >/dev/null 2>&1 || true ) 9>&- &
            _git_pids+=("$!")
            if (( ${#_git_pids[@]} >= 8 )); then
              wait "${_git_pids[0]}" || true
              _git_pids=("${_git_pids[@]:1}")
            fi
          done
          for _git_pid in ${_git_pids[@]+"${_git_pids[@]}"}; do
            wait "$_git_pid" || true
          done
        fi
        printf '%s\n' "${expect_sha:-$key}" > "$stage/$name/.ok"
        [[ ! -e "$dest" ]] || die "incomplete layer directory: $dest"
        mv -T "$stage/$name" "$dest"
      fi
    ) 9>"$dest_root/.$name-$key.lock" || { exec {tar_fd}<&-; die "base layer extraction failed: $tar_path"; }
    hit=0
  fi
  exec {tar_fd}<&-
  [[ -f "$dest/.ok" ]] || die "base layer extraction failed: $dest"
  export LEAN_KLONE_BASE_LAYER="$dest"
  lk_timer_end "base_layer_setup" "layer=$name" "key=$key" "cache_hit=$hit"
}

# sif_setup: stage the Apptainer .sif image (~81 MB) once per compute node onto
# local NVMe ($LEAN_KLONE_SCRATCH/containers/) under flock so repeated container
# mounts never contend on GPFS. Opt out with LEAN_KLONE_STAGE_SIF=0.
sif_setup() {
  require_compute_node
  if [[ "${LEAN_KLONE_STAGE_SIF:-1}" == "0" ]]; then
    return 0
  fi
  local src="$LEAN_KLONE_SIF"
  [[ -f "$src" ]] || die "missing container image: $src"
  local scratch_prefix="${LEAN_KLONE_SCRATCH%/}/"
  if [[ "$src" == "$scratch_prefix"* ]]; then
    return 0
  fi

  local base dest_dir dest ok_file signature key
  base=$(basename "$src")
  signature=$(stat -Lc '%n:%d:%i:%s:%y:%z' -- "$src") || die "cannot stat $src"
  key=$(printf '%s' "$signature" | sha256sum | cut -d' ' -f1)
  dest_dir="${LEAN_KLONE_SCRATCH%/}/containers/$key"
  dest="$dest_dir/$base"
  ok_file="$dest_dir/.$base.ok"
  mkdir -p "$dest_dir"

  lk_timer_start "sif_setup"
  local hit=1
  if [[ ! -f "$ok_file" || ! -s "$dest" ]]; then
    (
      flock 9
      if [[ ! -f "$ok_file" || ! -s "$dest" ]]; then
        local stage
        stage=$(mktemp -d "$dest_dir/.stage.XXXXXXXX")
        trap 'rm -rf -- "$stage"' EXIT
        cp -L "$src" "$stage/$base"
        [[ $(stat -Lc '%n:%d:%i:%s:%y:%z' -- "$src") == "$signature" ]] || die "container changed while staging"
        mv -f "$stage/$base" "$dest"
        touch "$ok_file"
      fi
    ) 9>"$dest_dir/.$base.lock"
    hit=0
  fi
  [[ -s "$dest" ]] || die "container staging failed: $dest"
  export LEAN_KLONE_SIF="$dest"
  export SIF="$dest"
  lk_timer_end "sif_setup" "image=$base" "cache_hit=$hit"
}

export LEAN_KLONE_ASSET_ROOT LEAN_KLONE_PROJECT_ROOT LEAN_KLONE_SIF \
       LEAN_KLONE_ELAN_PACK LEAN_KLONE_SCRATCH LEAN_KLONE_PY \
       LEAN_KLONE_TRUSTED_BINDS LEAN_KLONE_APPTAINER ROOT SIF PY L
