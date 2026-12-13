#!/usr/bin/env bash
set -euo pipefail
repo="${1:?Supply a path to the humbert254 Git repository}"
commit=ce2915b7812f41c715eef5a25602b76ab4960f32
[[ ! -e pqc_v6 && ! -e pqc_v5 ]] || { echo "Use an empty scratch directory." >&2; exit 1; }
git -C "$repo" archive "$commit" \
    pqc_v6/track_z10_humbert7sign_rust_e2e \
    pqc_v6/track_z8_mixed_radix_wire \
    pqc_v6/track_z9_fast_h7_decompression/rust_z9_decompressor/src \
    pqc_v6/track_z9_fast_h7_decompression/output/z9_133x197_table.bin \
    pqc_v5/track_u_genus3_6dkani_and_higher_g/output/kani6d_vectors_p130_p192.json | tar -xf -
