# First run on UW Hyak Klone

GitHub distributes the source and examples. The checkout contains no container
images, toolchain binaries, packs, base layers or caches. Each user prepares
runtime assets once and adds a toolchain pack for each Lean release they use.
These commands assume the `amath` account and `cpu-g2` partition. Adjust both
for your allocation. Check available space before creating multi-GB files.

## 1. Choose a checkout and an asset root

Clone the project's GitHub repository to a location visible from compute nodes,
such as `~/src/lean-klone`. Run the following from that checkout on Klone.
Keep the source and asset directories separate.

```bash
export LEAN_KLONE_DIR="$PWD"
export PYTHONPATH="$LEAN_KLONE_DIR/src${PYTHONPATH:+:$PYTHONPATH}"
export LEAN_KLONE_ASSET_ROOT="${LEAN_KLONE_ASSET_ROOT:-/gscratch/amath/${USER}/lean-klone}"
assets="$LEAN_KLONE_ASSET_ROOT"
squeue -u "$USER"
hyakstorage --gscratch
mkdir -p "$assets"/{containers,packs/toolchains,jobs,logs}
/usr/bin/python3.12 -m lean_klone --help
```

For a different location, export `LEAN_KLONE_ASSET_ROOT` **before** this block
and keep it set when rendering and submitting jobs. Use an absolute path
visible in the container. A project can also set `asset_root` under `[lab]`
in `lean-klone.toml`. The environment takes precedence. Standalone shell jobs
use the environment directly. Leave `container_image` and `elan_pack` unset
to derive both from the root. Project files and logs have their own project
root. Jobs use node-local `/scr/$USER` for temporary work.

## 2. Obtain the container

The validated SIF was built from the public Docker image
`docker.io/library/buildpack-deps:noble-scm`. Use an interactive **compute**
allocation with outbound access for the conversion. The tag can change.
Record the checksum of the SIF you use.

```bash
squeue -u "$USER"
hyakstorage --gscratch
srun --account=amath --partition=cpu-g2 --cpus-per-task=2 --mem=8G --time=00:30:00 --pty bash
```

On the allocated compute node, run the following. If you already have a
trusted SIF at this path, skip the pull.

```bash
export APPTAINER_TMPDIR="/scr/$USER/apptainer-tmp"
export APPTAINER_CACHEDIR="/scr/$USER/apptainer-cache"
mkdir -p "$APPTAINER_TMPDIR" "$APPTAINER_CACHEDIR"
cd "$LEAN_KLONE_ASSET_ROOT/containers"
apptainer pull noble-scm.sif docker://docker.io/library/buildpack-deps:noble-scm
sha256sum noble-scm.sif
exit
```

## 3. Create the minimal elan pack

Back in the checkout, submit [elan-minimal.sbatch](../examples/bootstrap/elan-minimal.sbatch).
It sources `shell/env.sh`, stages the image, downloads the official
`elan-init.sh` inside the container and installs with `--default-toolchain none`
in a fresh scratch home. It checks the executable and publishes a tar with
top-level `elan/` under `packs/elan-minimal.tar`. It refuses to overwrite an
existing pack. Elan is needed only by pack builders.

```bash
squeue -u "$USER"
hyakstorage --gscratch
sbatch --output="$assets/logs/%x-%j.out" examples/bootstrap/elan-minimal.sbatch
```

Wait for `sacct -j JOB_ID --format=JobID,State,ExitCode` to show `COMPLETED`
and `0:0`. Check the log for the elan version and the published path.
If submission times out, check `squeue -u "$USER" -o "%.18i %.30j %k"`
before retrying.

## 4. Pack Lean v4.37.0

Render from the checkout so compute nodes can source the same revision.
The log override below applies only to this bootstrap job.

```bash
LEAN_KLONE_LOG_DIR="$assets/logs" /usr/bin/python3.12 -m lean_klone job render pack-toolchain \
    --shell-dir "$LEAN_KLONE_DIR/shell" --profile toolchain --toolchain v4.37.0 \
    --out "$assets/jobs/pack-toolchain-v4.37.0.job"
squeue -u "$USER" -o "%.18i %.30j %k"
hyakstorage --gscratch
sbatch "$assets/jobs/pack-toolchain-v4.37.0.job"
```

After successful completion, check for both files with
`ls -lh "$assets"/packs/toolchains/toolchain-v4.37.0.tar{,.ok}`.
The builder checks the installed Lean version before publishing the tar
and its receipt. Repeat this step for a different exact version.

Continue with [Klone Storage Plan](STORAGE.md) for tier placement, quotas, and cleanup guidance,
building a Lean project with `build-repo` (see the [README](../README.md)), or
[migrating an existing project](MIGRATION.md). Keep generated SIFs, packs,
receipts, layers, caches, rendered jobs and logs on Klone. Nothing in this
workflow uploads them to GitHub.
