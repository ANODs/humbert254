#!/usr/bin/env bash
# Build the standalone example offline, then read the public transcript in a new process.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${1:?Supply a path to the humbert254 Git repository}" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/h7-replay.XXXXXXXX")
printf 'Working directory: %s\n' "$out"
cd "$out"
bash "$here/extract.sh" "$repo"
python3 "$here/integrate.py"
python3 "$here/prune.py"
python3 "$here/basis.py"
crate=pqc_v6/track_z10_humbert7sign_rust_e2e
python3 "$here/factors.py"
cp "$here/bench_z11.rs" "$crate/examples/"
export RUST_MIN_STACK=16777216 RUSTFLAGS="-C target-cpu=native" CARGO_TARGET_DIR="$out/target"
(cd "$crate"; cargo build --offline --release --example bench_z11 --features fast-basis)
mkdir replay-only
cd replay-only
"$out/target/release/examples/bench_z11" "$here/logs/public.kat"
