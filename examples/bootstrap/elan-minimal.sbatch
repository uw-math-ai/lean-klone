#!/usr/bin/env bash
#SBATCH --job-name=lk-elan-minimal
#SBATCH --account=amath
#SBATCH --partition=cpu-g2
#SBATCH --cpus-per-task=2
#SBATCH --mem=8G
#SBATCH --time=00:15:00

# Submit from the GitHub checkout or export LEAN_KLONE_DIR before sbatch.
set -euo pipefail
umask 077
source "${LEAN_KLONE_DIR:-${SLURM_SUBMIT_DIR:?submit from the checkout}}/shell/env.sh"
require_compute_node
sif_setup

out="$LEAN_KLONE_ELAN_PACK"
mkdir -p "$(dirname "$out")"
exec 9>"$out.lock"
flock 9
[[ ! -e "$out" && ! -L "$out" ]] || die "refusing to replace $out"
work=$(mktemp -d "$TMPDIR/elan-bootstrap.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
stage=$(mktemp -d "$(dirname "$out")/.elan-stage.XXXXXXXX")
trap 'rm -rf -- "$work" "$stage"' EXIT

# Use a fresh home. No previous elan installation or Lean toolchain is required.
pack_inbox "$work" env HOME="$work" ELAN_HOME="$work/elan" bash -euc '
  curl --proto "=https" --tlsv1.2 -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o elan-init.sh
  sh elan-init.sh -y --no-modify-path --default-toolchain none
  "$ELAN_HOME/bin/elan" --version
'
[[ -x "$work/elan/bin/elan" ]] || die "missing elan executable"
tar -C "$work" -cf "$stage/elan.tar" elan
tar -tf "$stage/elan.tar" elan/bin/elan >/dev/null
ln -T "$stage/elan.tar" "$out"
echo "Created $out"
