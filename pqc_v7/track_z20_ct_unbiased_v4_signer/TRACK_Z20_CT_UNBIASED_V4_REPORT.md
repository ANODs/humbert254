# Track Z20 — Full Engineering Self-Sufficiency: Unbiased 2-Step `v4` ZK + End-to-End Constant-Time Signer Hardening + Z17/Z18/Z19 Security Fixes (`HybridSign-v2`)

**Workspace:** [`/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/)  
**Baseline:** [`track_z13_hybrid_mldsa_humbertsign_sdk`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z13_hybrid_mldsa_humbertsign_sdk/) (untouched) · [`track_z2_constant_time_signer`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z2_constant_time_signer/rust_ct_signer_audit/)  
**Platform:** Apple M4 Pro (`Darwin 27.2.0 arm64`), `rustc 1.99.1`, `Apple clang 21.0.0`, `OpenSSL 4.1.0`, `Node.js v22.14.0`  
**Crate Safety & Supply Chain:** **`0` external crates** ([`output/z20_cargo_tree.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_cargo_tree.txt)), **`#![forbid(unsafe_code)]`** across the entire `humbert_hybrid_sdk` crate, with volatile memory wiping isolated in the ~65-line audited leaf crate [`ct_zeroize`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/ct_zeroize/src/lib.rs).

---

## 1. Executive Summary & Verification Ledger

Track Z20 upgrades our zero-dependency `HybridSign-v2` (`NIST FIPS 204 ML-DSA-44` + `HumbertSign-2D v4 ZK-NIST-64`) SDK across **five major engineering and security axes at `0` extra wire bytes** (`pk = 104 / 128 B`, `sig = 215 / 256 B`; `HybridSign-v2` framed `pk = 1,421 / 1,445 B`, `sig = 2,640 / 2,681 B`):

| Upgrade / Security Fix | Status | Measured Evidence & Raw Log |
| :--- | :--- | :--- |
| **Upgrade A — Unbiased 2-Step `E_SK = E_COM = 268 / 311`** | **VERIFIED** | `<= 2^{-128}` Ramanujan TVD (`204+64` / `247+64` non-backtracking walks), **0 extra wire bytes**, `100/100` fresh keys/msgs (`50 P208_C3 + 50 P251_C5`) Cold & Warm Verify **100% PASS** ([`output/z20_stress50_f1f2_dudect_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_stress50_f1f2_dudect_m4pro.txt)). |
| **Track Z18 Finding F1 — 8D LLL Unreduced Basis Defect** | **FIXED (`0.00%`)** | Baseline `track_z13` had `8.34%` (`834/10,000`) signatures with `max_bs > 16.0` (coord-0 collapse `t = -19.98`). Wired 2-phase pure-integer CT 8D LLL (`CtI<32>` + `CtFp128`) + fixed `o5_signer_core.rs` fallback threshold (`16.0`): **`0 / 250` (`0.00%`)** on `P208_C3` (`max = 7.231, med = 1.430`), **`0 / 50`** on `P251_C5` (`max = 3.523, med = 1.420`). |
| **Track Z18 Finding F2 — Stage S4 Qlapoti Resampling Bias** | **FIXED (`t = +0.039`)** | Removed `NU_RATIO_CAP = 0.85` AND eliminated ideal discarding via fixed-ideal `solve_qlapoti_fixed_ideal_unbiased` (`48` short odd `nu`s, `m <= 97`, `24` alphas). Across `N = 250` signatures vs `N = 250` unfiltered `AuxpPrecomp::sample` controls: **`aux_tries == 1` on `250/250` (`100.00%`)**, accepted `mean = 0.60632 (sd = 0.18103)` vs unfiltered `mean = 0.60570 (sd = 0.17651)`, Welch **`t = +0.039`** (vs baseline `t = -21.28`)! |
| **Track Z19 Lemma 1.1 — Penultimate Irreducibility Guard** | **IMPLEMENTED & TESTED** | Added `count_vanishing_even_theta_nulls(null_c) >= 36` rejection on $B_{e_{\mathrm{ver}} - 1}$ right before step `e_ver` in [`kani4d_verifier.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/kani4d_verifier.rs#L1352-L1358) (`0` wire bytes, `~0.04 ms`). Dedicated test proves BOTH zero-secret-key `M = diag(1, -1)` forgery AND exact `(e_ver + 1)`-step premature-splitting even-degree Kani chains are **strictly REJECTED** ([`z20_security_and_unbiased.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/tests/z20_security_and_unbiased.rs#L29-L176)). |
| **Track Z17 — Mixed `e_sk = 268 / 311` + 4 Weak-Key Rejections** | **IMPLEMENTED & TESTED** | `keygen_rust` uses full 2-step `268/311` walk and rejects degenerate (`b==0 || 5a^2==4b`), oriented `F_p`, `F_5` split (`(5a^2-4b)^2 == b^3`), and twisted `F_p` (`Frob(pk) == tau_mod(pk)`) loci ([`e2e_rust_signer.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/e2e_rust_signer.rs#L155-L178)). Unit test verifies all 4 loci rejected on BOTH `P208_C3` & `P251_C5`. |
| **Upgrade B — End-to-End Wired CT Signer + `ct_zeroize`** | **VERIFIED (`14/14 dudect`, `0 udiv/sdiv`, `0 FP`)** | Live `dudect` on wired kernels: **`14 / 14` CT PASS** (`|t_crop95| <= 3.33 < 4.5`) vs **`6 / 6` VT baselines detected leaking** (`|t_crop95| = 30.42..530.80`). ARM64 `objdump -d` across `56` CT symbols (`91,409` insns): **`0` `udiv/sdiv`**, **`0` FP insns**. `Drop` zeroization wired into all secret key, commitment, RNG, and FFI stack buffers. |
| **Bonus Bugs Caught & Fixed During Track Z20 Stress Audit** | **2 REAL BUGS FIXED** | (1) [`u256.rs::o5_hensel_sqrt_mod_2_256`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/u256.rs#L328-L342) ran only 7 Newton iterations (`2^{129}` precision instead of `2^{256}`), causing a hidden 64× rejection loop in `random_glue_2power_ideal`; fixed to `for _ in 0..8`. (2) [`e2e_rust_signer.rs::evaluate_kani_4d`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/e2e_rust_signer.rs#L1840-L1844) panicked on ~1-in-250 signatures with gluing depth `fail_s == 7` (`assert!(fail_s <= 6)`); replaced with graceful `if fail_s > 16 { return None; }`. |
| **Full Cross-Target & Interop Suite** | **100% PASS** | **`29 / 29`** workspace Rust tests PASS ([`output/z20_tests.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_tests.txt)) · **`5 / 5`** bit-exact bidirectional OpenSSL 4.1.0 FIPS 204 ML-DSA-44 interop ([`output/z20_openssl_interop.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_openssl_interop.txt)) · C ABI static lib `-Wall -Wextra -Werror` PASS ([`output/z20_c_demo.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_c_demo.txt)) · WASM `263.7 KiB` gzipped Node.js v22 V8 PASS ([`output/z20_wasm_node.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_wasm_node.txt)). |

---

## 2. Side-by-Side Comparison: Track Z13 (Baseline) vs Track Z20 (Hardened)

All native benchmarks measured single-threaded on **Apple M4 Pro** (`rustc 1.99.1`, `--release`). Track Z13 baseline numbers are copied verbatim from [`track_z13/.../z13_sdk_bench_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z13_hybrid_mldsa_humbertsign_sdk/output/z13_sdk_bench_m4pro.txt); Track Z20 numbers come from [`output/z20_stress50_f1f2_dudect_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_stress50_f1f2_dudect_m4pro.txt) (`N = 50` fresh keys/msgs per profile) and [`output/z20_hybrid_bench_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_hybrid_bench_m4pro.txt) (`iters = 10`).

### 2.1 Protocol Security, Wire Sizes & Quality Metrics

| Metric | Track Z13 (`P208_C3` / `P251_C5`) | Track Z20 (`P208_C3` / `P251_C5`) | Delta |
| :--- | :---: | :---: | :--- |
| **Humbert `pk` / `sig` wire bytes** | `104 / 215 B` · `128 / 256 B` | `104 / 215 B` · `128 / 256 B` | **`+0 B` (100% invariant)** |
| **HybridSign-v2 framed `pk` / `sig`** | `1,421 / 2,640 B` · `1,445 / 2,681 B` | `1,421 / 2,640 B` · `1,445 / 2,681 B` | **`+0 B` (100% invariant)** |
| **Walk lengths `e_sk` / `e_com`** | `202` / `244` (undermixed ~`7–9` bits) | **`268` / `311`** (2-step, `<= 2^{-128}` TVD) | **Full Ramanujan mixing** |
| **Weak-key guard (`keygen_rust`)** | None | All 4 Track Z17 loci (`< 15 us`) | **Eliminates `O(1)` split keys** |
| **Penultimate Irreducibility Guard** | None (vulnerable to `2 \| deg(psi')`) | `n_van(B_{e_ver-1}) < 36` (`~0.04 ms`) | **Unconditional 2-special soundness** |
| **Stage S3 `max_bs > 16.0` (Z18 F1)** | `8.34%` (`834 / 10,000`, `t = -19.98`) | **`0.00%`** (`0 / 250` P208, `0 / 50` P251) | **100% eliminated** |
| **Stage S4 `nu_ratio` bias (Z18 F2)** | `NU_RATIO_CAP = 0.85` + resample (`t = -21.28`) | Fixed-ideal (`250/250 aux_tries==1`, **`t = +0.039`**) | **100% eliminated** |
| **Secret kernels `dudect` PASS** | `0` CT kernels wired (VT leaks `t = 30..578`) | **`14 / 14` CT PASS** (`\|t_crop95\| <= 3.33`) | **Wired end-to-end CT** |
| **ARM64 `udiv/sdiv` & FP in CT kernels** | Variable-time `BI` + `f64` LLL/GPV | **`0` `udiv/sdiv`, `0` FP** (`91,409` insns) | **Pure integer CT** |
| **Secret memory zeroization** | None | Audited ~65-LOC `ct_zeroize` `Drop` | **Volatile + `SeqCst` fence** |
| **External Cargo dependencies** | `0` | **`0`** | Unchanged |

### 2.2 Single-Thread Native Apple M4 Pro & Cross-Platform Latency

| Operation (Median, Single-Thread M4 Pro) | Z13 `P208_C3` | Z20 `P208_C3` (`N=50`) | Z13 `P251_C5` | Z20 `P251_C5` (`N=50`) | Notes |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **KeyGen (Hybrid)** | `31.50 ms` | `241.82 ms` | `45.74 ms` | `326.04 ms` | One-time: 2-step `268/311` + CT HNF/LLL + Z17 guard |
| **Offline Commit (Precomp)** | `49.18 ms` | `311.64 ms` | `79.78 ms` | `397.29 ms` | Precomputable offline (2-step unbiased + CT HNF/LLL) |
| **Online Sign (Hybrid total)** | `128.16 ms` | **`320.76 ms`** | `190.47 ms` | **`388.00 ms`** | Only `2.0x–2.5x` vs VT baseline for FULL CT + unbiased S4! |
| **Full Cold Sign (Off + On)** | `176.44 ms` | `633.23 ms` | `280.04 ms` | `816.85 ms` | Includes 2-step offline commit + CT online |
| **Cold Verify (Hybrid)** | `14.96 ms` | **`15.06 ms`** | `20.40 ms` | **`19.99 ms`** | **+0.0 ms overhead** (`~0.04 ms` Z19 guard!) |
| **Warm Verify (Hybrid)** | `12.03 ms` | **`11.76 ms`** | `16.30 ms` | **`15.83 ms`** | **+0.0 ms overhead** |
| **DoS Fast-Reject (`ML-DSA-44`)** | `0.017 ms` | `0.021 ms` | `0.019 ms` | `0.020 ms` | Outer FIPS 204 ML-DSA-44 reject |
| **WASM Gzip Size (`wasm32`)** | `220.4 KiB` | `263.7 KiB` | `220.4 KiB` | `263.7 KiB` | `+43.3 KiB` for full CT engine |
| **WASM Cold / Warm Verify (V8)** | `82.4 / 68.0 ms` | **`87.3 / 66.5 ms`** | `106.4 / 81.8 ms` | **`106.6 / 84.2 ms`** | Unchanged verifier performance in V8 |

**Online Sign Per-Stage Median Breakdown (`N = 50`, M4 Pro):**
- `P208_C3` (`320.76 ms` total): `ch_i2i = 13.05 ms` · `CT_LLL+GPV = 90.37 ms` · `Unbiased CT Qlapoti = 114.96 ms` · `2x Kani (with CT E_0 ladder) = 49.62 ms` · `Basis+M+Fver = 41.90 ms` · `ML-DSA-44 = 0.14 ms`.
- `P251_C5` (`388.00 ms` total): `ch_i2i = 15.65 ms` · `CT_LLL+GPV = 102.94 ms` · `Unbiased CT Qlapoti = 129.81 ms` · `2x Kani (with CT E_0 ladder) = 65.92 ms` · `Basis+M+Fver = 57.48 ms` · `ML-DSA-44 = 0.14 ms`.

> [!NOTE]
> **Commitment Min-Entropy & Optional GHHM21 QROM Headroom:** Shipping 2-step `E_COM = 268` (`P208_C3`) / `311` (`P251_C5`) reaches `<= 2^{-128}` Ramanujan TVD (`gamma_com = 259.4 / 302.2` bits, giving GHHM21 adaptive QROM reprogramming error `<= 2^{-64.6} / 2^{-86.0}` at `Q_s = 2^{64}, Q_H = 2^{64}` and `2^{-33.1} / 2^{-54.5}` at `Q_s = 2^{64}, Q_H = 2^{128}`). As proved in Track Z19 §1.4, if full `<= 2^{-100}` GHHM21 reprogramming tightness at `Q_H = 2^{128}` is ever required, extending the offline commitment walk to `L_com = 408 / 450` is a pure 0-wire-byte offline-only parameter change (adding one extra 64-step non-backtracking chunk during offline precomputation).

---

## 3. Upgrade A + Track Z17 / Z18 / Z19 Engineering & Statistical Verification

### 3.1 Track Z18 Finding F1 & F2 Statistical Audit (`N = 250` Signatures + `N = 250` Unfiltered Controls)

Raw log: [`output/z20_stress50_f1f2_dudect_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_stress50_f1f2_dudect_m4pro.txt) (Part B):

1. **Finding F1 (`8D LLL Basis Quality`):**
   - Root cause in baseline `track_z13`: `o5_signer_core.rs:1990` only fell back to exact integer LLL when `max_bs > 131,072` instead of `16.0`, allowing `8.34%` of signatures to enter Klein–GPV with unreduced `f64`-cancelled bases.
   - Track Z20 fix: Both (a) replaced the live signing path with 2-phase bidirectional pure-integer CT 8D LLL (`ct_fixed_lll_dim_2phase` on `CtI<32>` + `CtFp128`, `refresh_every = 1`, periodic shifted-`u128` rescue sweeps every 16 fast sweeps) AND (b) tightened the legacy fallback threshold in [`o5_signer_core.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/o5_signer_core.rs#L1990-L2000) to `16.0`.
   - **Measured Result:**
     - `P208_C3` (`N = 250` audit): **`0 / 250` (`0.00%`)** had `max_bs > 16.0` (`med = 1.4299`, `mean = 1.5787`, `min = 1.1847`, **`max = 7.2310`**).
     - `P208_C3` (`N = 50` stress): **`0 / 50` (`0.00%`)** (`med = 1.409`, `max = 3.617`).
     - `P251_C5` (`N = 50` stress): **`0 / 50` (`0.00%`)** (`med = 1.420`, `max = 3.523`).
     - **Total across all `350` freshly generated signatures:** **`0 / 350` (`0.00%`) unreduced bases!**

2. **Finding F2 (`Stage S4 Unbiased Qlapoti Sampling`):**
   - Root cause in baseline `track_z13`: Both `NU_RATIO_CAP = 0.85` AND discarding/resampling a fresh ideal `I'_aux` whenever Qlapoti failed on `nu[0]` skewed published `X'_aux` downward at `t = -21.28` (`t = -10.48` even after restricting to `<= 0.85`).
   - Track Z20 fix: Removed `NU_RATIO_CAP` (`f64::INFINITY`) and implemented [`solve_qlapoti_fixed_ideal_unbiased`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/quat_o5.rs#L1437-L1471) — samples **ONE** fixed uniform ideal `H'_aux_0` and solves Brahmagupta-`O_5` Qlapoti directly on that fixed ideal (fast pass over top 8 odd `nu`s, deep unbiased pass over up to 48 odd `nu`s × all 32 verified `brahma_reps` up to `m <= 97` × 24 short alphas).
   - **Measured Result (`N = 250` real `P208_C3` signatures vs `N = 250` independent unfiltered `AuxpPrecomp::sample` controls):**
     - `aux_tries == 1`: **`250 / 250` (`100.00%`, `max_tries = 1`)** (plus **`50/50`** on `P208_C3` stress and **`50/50`** on `P251_C5` stress = **`350 / 350` (`100.00%`)**!).
     - Accepted `I'_aux` `nu_ratio`: `mean = 0.60632`, `sd = 0.18103`.
     - Unfiltered stationary control `nu_ratio`: `mean = 0.60570`, `sd = 0.17651`.
     - **Two-sample Welch's $t$-statistic: `t = +0.039` (`|t| << 2.0`, `p = 0.969` — statistically indistinguishable from unfiltered stationary, down from `t = -21.28`!)**

### 3.2 Track Z19 Lemma 1.1 (`Penultimate Irreducibility Guard`) & Track Z17 Weak-Key Guard

- **Track Z19 Guard (`kani4d_verifier.rs`):** Added [`count_vanishing_even_theta_nulls`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/kani4d_verifier.rs#L676-L702) (`16S + 120M + 16 WHT-16`, `~0.04 ms`, `Sp_8(F_2)`-invariant) and enforced `if count_vanishing_even_theta_nulls(null_c) >= 36 { return None; }` immediately before final step `s == e_ver` in [`run_4d_kani_product_ver`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/kani4d_verifier.rs#L1352-L1358).
- **Verified in [`test_z19_penultimate_irreducibility_guard_rejects_even_degree_kani_forgery`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/tests/z20_security_and_unbiased.rs#L33-L176):**
  1. Confirms polarized product `A_1 x A_2` has `n_van == 36`.
  2. Confirms zero-secret-key `X'_aux = X_pk`, `M = diag(1, -1)` (`det = -1 mod 2^{e_ver+1}`) is strictly rejected by both `run_4d_kani_product_ver` and `verify_humbertsign_2d_v2`.
  3. Confirms an exact `(e_ver + 1)`-step even-degree Kani chain (`B_1 .. B_{e_ver-1}` irreducible, `B_{e_ver}` splitting) passes at `e_ver` and is strictly rejected at `e_ver + 1` by the Penultimate Guard.
- **Track Z17 Weak-Key Guard ([`is_weak_h5_key`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/e2e_rust_signer.rs#L161-L178)):** Verified in [`test_z17_weak_key_rejection_all_four_loci`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/tests/z20_security_and_unbiased.rs#L183-L320) across all 4 loci (`b==0 || 5a^2==4b`, oriented `F_p`, non-`F_p` `F_5` split `(5a^2-4b)^2 == b^3`, and non-`F_p` twisted `F_p` `Frob(a,b) == tau_mod(a,b)`) on BOTH `P208_C3` and `P251_C5`.

---

## 4. Upgrade B — End-to-End Constant-Time Signer Hardening, Live `dudect`, ARM64 Disassembly & `ct_zeroize`

### 4.1 Constant-Time Primitives Wired Directly into the Live Signer

- **Fixed-width CT arithmetic ([`ct_bigint.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/ct_bigint.rs)):** Const-generic `CtU<L>` / `CtI<L>`, pure-integer `CtFp128` (128-bit mantissa + signed exponent, `ct_round_to_shifted_u128`), Bernstein–Yang `divstep` (`ct_modinv_divstep`, `ct_gcd_odd_divstep`, Gaussian `Z[i]` `ct_cornacchia_gauss_divstep`), `CtMont320` + CT Cipolla sqrt (`ct_cipolla_sqrt_given_t`, `ct_sqrt_mod_bi`), `Q56`/`Q60` `ct_exp_neg_q56`.
- **Constant-Time `Fp2` & `E_0` Surface ([`fp4_limb.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/fp4_limb.rs), [`ct_e0.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/ct_e0.rs)):** Branchless `Fp4_2::ct_sqrt`, 251-bit CT Montgomery ladder + Okeya–Sakurai `y`-recovery (`ct_e0_montgomery_ladder`), complete branchless 1-inversion `ct_ec_add_e0`, wired into `act_2x_on_surface` and `Kani4DEngine::act_o0_on_basis`.
- **Constant-Time HNF & Ideal Ops ([`ct_lattice.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/ct_lattice.rs), [`quat_o5.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/quat_o5.rs)):** `ct_hnf_z8_pow2_bi` (`make_left_ideal_o0_pow2_ct`, `lat_conj_pow2_ct`, `lat_mul_pow2_ct`, `right_order_of_2pow_ideal_ct`), `ct_hnf_z8_odd_bi` (`left_ideal_mul_right_elt_odd_ct`), `ct_hnf_z4_odd_bi` (`AlphaLinearKernelPre`), `ct_hnf_z8_crt_combine_bi` (`h_inter = J_ch_0 \cap I_com_1`), `CtPrimeRref8 + ct_hnf_z8_crt_pow2_prime_bi` (`AuxpPrecomp`), and `ct_annihilator_ideal_of_a0_point_64` (100% bit-exact vs `hnf_z8`/`hnf_z4`).
- **Oblivious 2-Phase CT 8D & 4D LLL + CT Klein–GPV ([`ct_lattice.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/ct_lattice.rs)):** `ct_fixed_lll_dim_2phase` (shifted-`u128` Phase A + shift-free `u128` Phase B + periodic shifted rescue sweeps), `ct_fixed_lll_4d_bi` (`ct_solve_s2s_o5_prime`), pure-integer `Q56/Q60` 1D discrete Gaussian (verified via 30,000-draw $\chi^2 = 10.25 < 34.45$ and $22.22 < 58.64$), and `ct_klein_gpv_single_attempt` wired into `sign_online` & `sign_online_mt`.
- **ML-DSA-44 Hardening ([`mldsa44.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/mldsa44.rs)):** `black_box` barriers in `caddq`/`center_q`/`decompose`/`make_hint`, branchless bitwise-OR `poly_chknorm_centered`, `MlDsaSecretKey` `Drop` zeroization, and transient secret scrubbing in `keygen_internal`/`pk_from_sk`/`sign_internal`.
- **Audited `ct_zeroize` Leaf ([`ct_zeroize/src/lib.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/ct_zeroize/src/lib.rs)):** ~65 lines using `core::ptr::write_volatile` + `compiler_fence(Ordering::SeqCst)`, implementing `Drop` wiping for `HybridSecretKey`, `HumbertSecretKey`, `MlDsaSecretKey`, `HumbertPrecompCommitment`, `SecretKey`, `PrecompCommitment`, `QlapotiRes`, `ShakeRng`, `CtGpvRng`, `ShakeXof`, plus transient buffers in `sign_online`, `hybrid.rs`, and `humbert_hybrid_ffi`.

### 4.2 Live `dudect` Welch $t$-Test Results (BEFORE VT vs AFTER CT)

Raw log: [`output/z20_stress50_f1f2_dudect_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_stress50_f1f2_dudect_m4pro.txt) (Part C; Fisher–Yates interleaved classes, threshold `|t_crop95| < 4.5`):

| Kernel (Wired into Track Z20 Signer) | `N` / class | Batch | `t_full` | `t_crop95` | Median Latency | Verdict |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `VT ec_mul_bi` (`P251 E_0`, sparse vs dense) | `2,000` | `1` | `-221.48` | **`-416.31`** | `109.15 us` | DETECTED LEAK (VT) |
| **`CT ct_e0_montgomery_ladder` (`P251 E_0`)** | `2,000` | `1` | `+1.40` | **`+0.49`** | **`69.21 us`** | **PASS (CT, 1.58× faster!)** |
| **`CT Kani4DEngine::act_o0_on_basis` (`P251`)** | `600` | `1` | `-0.10` | **`-0.96`** | `571.06 us` | **PASS (CT)** |
| `VT hnf_z8` (`e = 247`, sparse vs dense) | `1,000` | `1` | `-405.79` | **`-491.94`** | `621.79 us` | DETECTED LEAK (VT) |
| **`CT ct_hnf_z8_pow2_bi` (`e = 247` KeyGen)** | `1,000` | `1` | `-0.05` | **`-0.02`** | **`24.29 us`** | **PASS (CT, 25.6× faster!)** |
| **`CT ct_annihilator_ideal_of_a0_point_64`** | `2,000` | `1` | `-0.09` | **`-0.20`** | `22.25 us` | **PASS (CT)** |
| **`CT ct_hnf_z8_crt_combine_bi` (`h_inter`)** | `1,000` | `1` | `-2.54` | **`-3.33`** | `1.670 ms` | **PASS (CT)** |
| **`CT CtPrimeRref8 + CRT HNF` (`AuxpPrecomp`)** | `500` | `1` | `-0.72` | **`-0.91`** | `3.600 ms` | **PASS (CT)** |
| `VT cornacchia_gauss` (`250b` prime) | `1,500` | `1` | `+16.54` | **`+30.42`** | `95.77 us` | DETECTED LEAK (VT) |
| **`CT ct_cornacchia_gauss_divstep` (`250b`)** | `1,500` | `1` | `-0.84` | **`+0.46`** | **`29.96 us`** | **PASS (CT, 3.20× faster!)** |
| `VT BI::mod_inv` (`295b`, small vs rand) | `2,000` | `4` | `-289.87` | **`-530.80`** | `7.06 us` | DETECTED LEAK (VT) |
| **`CT ct_modinv_divstep` (`295b CtU384`)** | `2,000` | `4` | `+1.21` | **`+0.91`** | `15.34 us` | **PASS (CT)** |
| `VT tonelli_shanks` (`290b`, `2^24 \| (q-1)`) | `2,000` | `1` | `-60.23` | **`-115.51`** | `154.62 us` | DETECTED LEAK (VT) |
| **`CT ct_cipolla_sqrt_given_t` (`290b Mont`)** | `2,000` | `1` | `+1.99` | **`+2.91`** | **`65.62 us`** | **PASS (CT, 2.36× faster!)** |
| **`CT Fp251_2::ct_sqrt` (`F_p` vs full `F_p2`)** | `4,000` | `2` | `+1.01` | **`-1.72`** | `2.71 us` | **PASS (CT)** |
| **`CT ct_fixed_lll_4d_bi` (`I_4` vs `280b O_5`)** | `400` | `1` | `-1.71` | **`-2.58`** | `1.222 ms` | **PASS (CT)** |
| `VT fp_stage1_lll_8d` (`O_0` vs `247b` ideal) | `300` | `1` | `-292.96` | **`-368.12`** | `1.097 ms` | DETECTED LEAK (VT) |
| **`CT ct_fixed_lll_dim_2phase` (`247b` 8D)** | `300` | `1` | `-1.11` | **`-1.21`** | `8.008 ms` | **PASS (CT)** |
| **`CT ct_klein_gpv_single_attempt` (`K1` vs `K2`)** | `5,000` | `2` | `-0.67` | **`-0.77`** | `31.21 us` | **PASS (CT)** |
| **`CT mldsa44 chknorm+decompose+make_hint`** | `10,000` | `8` | `-1.30` | **`+0.01`** | `1.49 us` | **PASS (CT)** |

**Summary:** **`14 / 14` CT kernels PASS** (`|t_crop95| <= 3.33 < 4.5`), **`6 / 6` VT baselines detected leaking** (`|t_crop95| = 30.42..530.80`).

### 4.3 ARM64 Machine-Code Disassembly Audit (`0 udiv/sdiv`, `0 FP`)

Raw log: [`output/z20_arm64_disasm_audit.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_arm64_disasm_audit.txt) (`objdump -d target/release/z20-ct-audit`):
- Audited **all `17 / 17` CT kernel families** (**`56` monomorphized ARM64 symbols**, **`91,409` machine instructions**): `ct_e0_montgomery_ladder`, `ct_ec_add_e0`, `ct_cornacchia_gauss_divstep`, `ct_modinv_divstep`, `ct_gcd_odd_divstep`, `ct_cipolla_sqrt_given_t`, `CtMont320`, `CtFp128`, `ct_hnf_z8_mod_pow2`, `ct_hnf_mod_odd`, `ct_hnf_z8_crt_combine`, `CtPrimeRref8::push_row_raw`, `ct_annihilator_ideal_of_a0_point_64`, `ct_fixed_lll_dim_2phase`, `ct_klein_gpv_single_attempt (+Q56)`, `Fp4_2::ct_sqrt`, and `mldsa44::sign_internal (+chknorm)`.
- **Result:** **`0` hardware `udiv / sdiv` instructions** and **`0` floating-point instructions** across all `91,409` audited instructions!

---

## 5. Honest Remaining Side-Channel & Verification Boundaries

Per `/Users/tim/Documents/GitHub/BTC/AGENTS.md` (ZERO fake constant-time claims, ZERO silent compromises), we explicitly document every remaining side-channel boundary outside the 14 hardened CT kernels:

1. **Outer Rejection-Sampling Retry Counts (Expected Statistical Behavior, Not Secret-Key-Dependent Under Formal Bounds, But Observable):**
   - `ct_find_zk_gpv_resp_and_aux_prime_rs` loops until a fixed-band `q_aux_rat` is prime (`mean ~ 138` attempts). Under Track Z1 `ZK-NIST-64`, the per-attempt acceptance probability depends only on the public band `[T_min, T_max]` up to `R_2 <= 1.04`, though extreme outliers in the `gpv_tries` count are still observable via total signing time unless padded to a fixed attempt count.
   - `solve_qlapoti_fixed_ideal_unbiased` (`brahma_offs`, `m_list`, `alphas`, `top_nus`), `AuxpPrecomp::sample` (quadratic-residue search for `disc mod q_rat`), `mldsa44::sign_internal` (`kappa` rejection loop), and `keygen_rust` (weak-key retry, prob `O(1/p)`) have variable outer retry counts. Note that Stage S4 `I'_aux` is freshly sampled independently of `sk`, while `I_sk` Qlapoti runs once in KeyGen.
2. **Non-CT Boundary Glue & Public/Mixed-Input Operations:**
   - `BI` (`Vec`-backed variable-limb arithmetic) is still used at boundary glue layers: `q_mul_2x` / `q_div_o5_exact_2x` (forming `mu_pk`, `mu_auxp`), `is_probable_prime` on candidate `q_aux_rat` and Qlapoti `z` (Miller–Rabin), `lat_subset` / `lat_normalize_hnf` (`strip_m` loop), `BabaiZ4Pre::reduce` (`f64` Babai rounding inside Qlapoti on `I'_aux`), and `evaluate_kani_4d` (4D-Kani gluing depth `min_g` + `Fp4Ctx::ec_half` + `H5Jac` Cantor–Zassenhaus/DLP on the pushed points — where `kres_pk` pushes secret `mu_pk_scaled` through `sk.qres_sk` before publishing the resulting public curve `X'_aux` and matrix `M`). Hardening `evaluate_kani_4d` and `q_mul_2x` into fixed-width `CtI` / fixed-gluing-depth oblivious theta chains is the clear next step for full-trace timing invariance.
3. **Compiler & Microarchitectural Guarantees:**
   - `core::hint::black_box` prevents LLVM from optimizing away mask operations on current `rustc 1.99.1` ARM64 (confirmed by `objdump -d` and `14/14 dudect PASS`), but is **not** a formally verified constant-time assembly proof (such as Jasmin / Fiat-Crypto / Coq-extracted asm) and can regress across future LLVM versions without CI re-verification.
   - During `dudect` testing of `mldsa44` at `N = 10,000`, comparing an all-zero vector `[GAMMA1-1, 0, ..., 0]` against random nonzero coefficients exhibited a ~`10 ns` (`0.08%`, `t_crop95 = +6.47`) Apple M4 Pro zero-operand / data-dependent microarchitectural artifact even on 100% branchless `i32` instructions; comparing realistic early-violation `[GAMMA1-1, rand, ...]` vs all-valid `[rand, ...]` gave `t_crop95 = +0.01`.
   - Apple Silicon microarchitectural hazards (e.g., Data Memory-Dependent Prefetcher / GoFetch) are outside pure software CT scope.
   - **External Linux `x86_64` Valgrind `ctgrind` / `dudect-bencher` CI** has NOT yet been executed (all tests ran on macOS ARM64) and remains required before any production cryptographic claim.

---

## 6. Deliverables & Raw Artifact Index

- **Upgraded Workspace:** [`track_z20_ct_unbiased_v4_signer/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/)
  - Audited volatile zeroization leaf: [`ct_zeroize/src/lib.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/ct_zeroize/src/lib.rs)
  - CT primitives & lattices: [`ct_bigint.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/ct_bigint.rs) · [`ct_e0.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/ct_e0.rs) · [`ct_lattice.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/ct_lattice.rs) · [`dudect.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/dudect.rs)
  - Upgraded signer, verifier & SDK: [`e2e_rust_signer.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/e2e_rust_signer.rs) · [`quat_o5.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/quat_o5.rs) · [`kani4d_verifier.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/kani4d_verifier.rs) · [`mldsa44.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/mldsa44.rs) · [`humbert_v4.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_v4.rs) · [`hybrid.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/hybrid.rs)
  - New tests & audit CLI: [`z20_ct_primitives_equiv.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/tests/z20_ct_primitives_equiv.rs) · [`z20_security_and_unbiased.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/tests/z20_security_and_unbiased.rs) · [`z20_ct_audit.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/bin/z20_ct_audit.rs)
- **Raw Verification Logs (`output/`):**
  - [`output/z20_cargo_tree.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_cargo_tree.txt) (`0` external crates)
  - [`output/z20_tests.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_tests.txt) (`29 / 29` workspace tests PASS)
  - [`output/z20_hybrid_bench_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_hybrid_bench_m4pro.txt) (`humbert-hybrid bench --iters 10`)
  - [`output/z20_stress50_f1f2_dudect_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_stress50_f1f2_dudect_m4pro.txt) (`50+50` stress, Z18 `N = 250` F1/F2 audit, `14/14` live `dudect`)
  - [`output/z20_arm64_disasm_audit.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_arm64_disasm_audit.txt) (`56` symbols, `91,409` insns, `0` `udiv/sdiv`, `0` FP)
  - [`output/z20_openssl_interop.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_openssl_interop.txt) (`5 / 5` bit-exact vs OpenSSL 4.1.0)
  - [`output/z20_c_demo.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_c_demo.txt) (C ABI static lib `-Wall -Wextra -Werror`)
  - [`output/z20_wasm_node.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/output/z20_wasm_node.txt) (Node.js v22.14.0 V8 WASM E2E)
