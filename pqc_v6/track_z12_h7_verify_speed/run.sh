#!/usr/bin/env bash
# Run only on a fresh git archive. Never build inside the source checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${1:?Supply a path to the humbert254 Git repository}" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/h7-verify.XXXXXXXX")
printf 'Working directory: %s\n' "$out"
cd "$out"
bash "$here/extract.sh" "$repo"
mkdir logs
export RUST_MIN_STACK=16777216
export RUSTFLAGS="-C target-cpu=native"
export CARGO_TARGET_DIR="$out/target"
crate=pqc_v6/track_z10_humbert7sign_rust_e2e
run_example() {
    local name="$1" example="$2"
    shift 2
    (cd "$crate"; cargo run --release --offline --example "$example" "$@") | tee "logs/$name.log"
}
check_variant() {
    local name="$1" features="$2"
    (cd "$crate"; cargo test --release --offline --lib --tests --features "$features" -- --test-threads=1 --nocapture) | tee "logs/$name.log"
}
python3 "$here/integrate.py"
run_example bench bench_z10_e2e
python3 "$here/prune.py"
run_example fast bench_z10_e2e --features prune-ladders
check_variant test ladder-check
python3 "$here/basis.py"
run_example basis bench_z10_e2e --features fast-basis
check_variant basis-test basis-check
python3 "$here/factors.py"
cp "$here/bench_z11.rs" "$crate/examples/"
run_example compact bench_z11 --features fast-basis
grep '^KAT ' logs/compact.log > logs/public.kat
"$out/target/release/examples/bench_z11" "$out/logs/public.kat" | tee logs/replay.log
python3 "$here/check_fields.py" logs/public.kat "$crate/output/z10_sha256_vectors.json" | tee logs/crosscheck.log
python3 "$here/summary.py" logs | tee logs/summary.csv
python3 "$here/sizes.py" | tee logs/sizes.csv
printf 'Done. Source copy and logs: %s\n' "$out"
