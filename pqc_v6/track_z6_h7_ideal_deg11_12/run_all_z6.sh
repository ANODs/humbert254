#!/bin/sh
set -eu
cd "$(dirname "$0")"
CXX="${CXX:-c++}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

echo "=== 1. Exact mod-P Hilbert-function upper bounds (d = 9, 10, 11, 12; P = 65537 & 65521) ==="
for prime in 65537 65521; do
  "$CXX" -std=c++17 -O3 -DMODULUS="$prime" -DTARGET_DEG=9  -DCUTOFF_N=144 -DNUM_RUNS=19 h7_rank_d11_12.cpp -o "$tmp/r9"
  "$tmp/r9" | grep -E "^SUMMARY"
  "$CXX" -std=c++17 -O3 -DMODULUS="$prime" -DTARGET_DEG=10 -DCUTOFF_N=144 -DNUM_RUNS=19 h7_rank_d11_12.cpp -o "$tmp/r10"
  "$tmp/r10" | grep -E "^SUMMARY"
  "$CXX" -std=c++17 -O3 -DMODULUS="$prime" -DTARGET_DEG=11 -DCUTOFF_N=196 -DNUM_RUNS=24 h7_rank_d11_12.cpp -o "$tmp/r11"
  "$tmp/r11" | grep -E "^SUMMARY"
  "$CXX" -std=c++17 -O3 -DMODULUS="$prime" -DTARGET_DEG=12 -DCUTOFF_N=216 -DNUM_RUNS=32 h7_rank_d11_12.cpp -o "$tmp/r12"
  "$tmp/r12" | grep -E "^SUMMARY"
done

echo "=== 2. Exact Z/Q Borisov-Gunnells proof for d = 10 (72), d = 11 (792), d = 12 (V_12^Heis 48 + V_12^diag 63) ==="
python3 verify_h7_ideal_d9_d12.py

echo "=== 3. Exact mod-65521 Klein CM point & spurious root check across all 64 blocks of I_12 ==="
"$CXX" -std=c++17 -O3 test_klein_cm_65521.cpp -o "$tmp/tklein"
"$tmp/tklein"
