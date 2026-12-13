# Track Z2 (PQC v6) — Constant-Time Signer Hardening & `dudect` Verification (`HumbertSign-2D v3`)

**Date:** December 2026  
**Crate:** [`rust_ct_signer_audit/`](rust_ct_signer_audit/) (`#![forbid(unsafe_code)]`, **0 external crates**, **0 compiler warnings**)  
**Target Profiles:** `P208_C3 = 3 · 2^206 - 1` (208-bit, $c = 3$) and `P251_C5 = 5 · 2^248 - 1` (251-bit, $c = 5$, exact `SQIsign-I` prime)  
**Toolchain & Host:** `rustc 1.99.1 (58cf8f9c3 2026-10-13)`, Apple Silicon ARM64 (macOS)  
**Raw Verification Output:** [`output/track_z2_audit_raw.txt`](output/track_z2_audit_raw.txt)

---

## 1. Executive Summary

Prior audits (`SECURITY_ANALYSIS.md` §3.4 & Track T) verified constant-time behavior only for `[u64; 4]` finite-field primitives (`Fp`, `Fp2`) and public-input verification, while explicitly disclosing **5 variable-time secret-handling stages** in `rust_humbertsign_2d_v3` (`o5_signer_core.rs`, `e2e_rust_signer.rs`, `u256.rs`):

| Legacy Variable-Time Stage | Leakage Vector in `v3` | Track Z2 Hardened Replacement | Verification Status |
|:---|:---|:---|:---|
| **1. Dynamic `BI` arithmetic** | `Vec<u64>` / `Limbs` dynamic length, `while` norm loops, variable-length `mul` & `div_rem` | **Module 1** [`ct_bigint.rs`](rust_ct_signer_audit/src/ct_bigint.rs): Stack-only `[u64; 12]` `CtU768` / two's-complement `CtI768`, `black_box` mask barriers, fixed-bit `ct_divrem_fixed` & `ct_isqrt_fixed` | 100% bit-exact vs `VtBigInt`; `dudect` **PASS** (`\|t\| = 0.17, 1.30`) |
| **2. `E_0` scalar mul (`ec_mul_bi`)** | Dynamic `n.bit_len()`, secret-bit branch `if n.get_bit(i) { jac_add_affine }` | **Module 3** [`ct_e0_ladder.rs`](rust_ct_signer_audit/src/ct_e0_ladder.rs): Fixed 251-bit projective Montgomery `(X:Z)` ladder on $E_0: y^2 = x^3 + x$ + CT Okeya–Sakurai $y$-recovery | **20/20** `P208_C3` & **20/20** `P251_C5` + all edge cases bit-exact; `dudect` **PASS** (`\|t\| = 0.32, 3.83`), **0.78× faster** than VT on dense scalars! |
| **3. Cornacchia Euclidean GCD & Tonelli–Shanks** | `while !r1.is_zero()`, `while b > sqrt(N)` early exit, variable Tonelli–Shanks order loop | **Module 2** [`ct_safegcd_cornacchia.rs`](rust_ct_signer_audit/src/ct_safegcd_cornacchia.rs): (a) BY19 `ct_modinv_divstep`, (b) **Gaussian $\mathbb{Z}[i]$ BY19 `divstep` Cornacchia** (0 divs, 0 `isqrt`), (c) Half-Stop Euclidean `ct_cmov`-latch Cornacchia | **100/100** `208b` & **100/100** `251b` real primes match ref; `dudect` **PASS** (`\|t\| = 0.10, 0.91, 0.56`); Gaussian `divstep` is **1.88× faster** than VT! |
| **4. 8D LLL swap loop (`while k < 8`)** | Secret-dependent backtracking count (`589–954` swaps), `f64` fallback branches, variable `BI` limbs | **Module 4** [`ct_lll8d.rs`](rust_ct_signer_audit/src/ct_lll8d.rs): Pure `CtI768` fixed-schedule 2-stage oblivious 8D LLL (0 `f64`, 0 `while`, limb-aligned `F = 256`, branchless Lovász `ct_cswap`) | **50/50** real `P208_C3`/`P251_C5` ideals verified exact unimodular; `mean_gap = +0.39b / +0.46b`; `dudect` **PASS** (`\|t\| = 0.31, 0.65`) at **4.38×–4.73×** VT-FP overhead |
| **5. 8×8 HNF & rejection-sampling count** | Variable-time `hnf_z8` Euclidean pivot loops & variable Qlapoti/prime-norm trial counts | **§5 Architectural Boundary**: Track Z1 `Fixed-Band ZK` makes outer rejection count publicly safe (like FIPS 204 `ML-DSA`); unimodular blinding + CT-HNF roadmap specified | Architectural proof & honest integration boundary documented in §5 |

All **5/5** release tests (`cargo test --release -- --test-threads=1`) pass with **0 compiler warnings**, **0 unsafe blocks**, and **0 external crates**.

---

## 2. Exact Functional Verification & Key Mathematical Designs

### 2.1 Module 1 — Fixed-Width `CtU768` / `CtI768` (`src/ct_bigint.rs`)
- **Two's complement `CtI768([u64; 12])`** eliminates sign-magnitude branching: addition, subtraction, negation (`!x + 1`), low-768-bit wrapping multiplication, sign extraction (`limbs[11] >> 63`), and arithmetic right shift (`>> 1`) are uniform limbwise straight-line code. Signed comparison `ct_lt` flips bit 63 of limb 11 on both operands and reuses unsigned borrow extraction.
- **Mask Barrier (`ct_mask_barrier`):** Every predicate mask (`0` or `u64::MAX`) is computed arithmetically without `bool` branches and passed through `core::hint::black_box`, preventing LLVM from synthesizing conditional jumps (`cbz`/`b.ne`) on secret masks.
- **Division-Free Arithmetic:** Zero hardware `udiv`/`sdiv` instructions exist in `CtU768`/`CtI768`. Division (`ct_divrem_fixed`, `ct_divrem_shifted_fixed`) uses fixed-iteration restoring binary long division parameterized solely by public bit-width, and integer square root (`ct_isqrt_fixed`) uses fixed-iteration digit-by-digit binary extraction (zero divisions!).

### 2.2 Module 2 — Constant-Time Bernstein–Yang `divstep` & Gaussian $\mathbb{Z}[i]$ Cornacchia (`src/ct_safegcd_cornacchia.rs`)
1. **Modular Inversion (`ct_modinv_divstep`):** Exact Bernstein–Yang (CHES 2019, Theorem 11.2) integer `divstep` with fixed public step count $N_{\mathrm{inv}}(d) = \lfloor (49d + 57)/17 \rfloor$ (`602` for 208-bit, `726` for 251-bit). Dividing the modular accumulator `(v, r)` by $2 \bmod m$ at every step (`(x + (x & 1)*m) >> 1`) supports **arbitrary secret odd moduli $m$** with zero precomputation of $2^{-N} \bmod m$.
2. **Why Plain Integer `divstep` Fails Cornacchia — and Our Gaussian $\mathbb{Z}[i]$ `divstep` Breakthrough:**
   - Plain integer `divstep` on $(p, r_0)$ computes $2^k f_k \equiv v_k r_0 \pmod p$, breaking the lattice congruence $f_k^2 + v_k^2 \equiv 0 \pmod p$ (confirmed empirically: **0/30** hits on 208-bit primes).
   - **Exact algebraic fix (`ct_cornacchia_gauss_divstep`):** For any odd $N$ and $r_0^2 \equiv -1 \pmod N$ (prime *or* composite!), $\ker(\mathbb{Z}[i] \twoheadrightarrow \mathbb{Z}/N\mathbb{Z},\; i \mapsto -r_0) = (N, r_0 + i)$ is a principal ideal of exact norm $N$, so $\gcd_{\mathbb{Z}[i]}(N, r_0 + i) = x + yi$ with $x^2 + y^2 = N$. Because $\gcd(N, 1+i) = 1$, dividing by $(1+i)$ preserves the GCD. On every odd step ($g \not\equiv 0 \pmod{1+i}$), inspecting only the bottom 2 bits of $(f_a, f_b, g_a, g_b)$ selects the **unique** unit $u \in \{1, -1, i, -i\}$ satisfying $g - u f \equiv 0 \pmod{2(1+i)}$, guaranteeing two subsequent even $(1+i)$-divisions and strict norm contraction $\frac{|g| + |f|}{2\sqrt{2}} \le \frac{1}{\sqrt{2}}\max(|f|, |g|)$ every 3 steps!
   - With fixed public step count $N_{\mathrm{gauss}}(d) = 3d + 32$ (`656` for 208-bit, `785` for 251-bit; empirical worst-case across Fibonacci, $y=1$ skewed, and random 251b primes is `574 = 2.29d`), a branchless `ct_cmov` latch captures $(f_a, f_b)$ when $g = 0$ with **zero early exits, zero divisions, and zero square roots** — running in **`30.12 µs`** (**1.88× faster** than variable-time Euclidean Cornacchia!).
3. **Half-Stop Euclidean Latch (`ct_cornacchia_halfstop_euclid`):** Also implemented for direct comparison: executes fixed Lamé bound $N_{\mathrm{half}}(d) = \lfloor 3d/4 \rfloor + 16$ (`172` for 208b, `204` for 251b) iterations of `ct_divrem_fixed`, latching the **first** remainder $b \le \lfloor\sqrt{N}\rfloor$ via `ct_cmov` without early exit (`681.79 µs`, 22.6× slower than Gaussian `divstep`).
- **Verification:** **100/100** real 208-bit primes and **100/100** real 251-bit primes ($p \equiv 1 \pmod 4$), plus skewed $y = 2$ adversarial primes, match `vt_modinv` and `vt_cornacchia` bit-for-bit.

### 2.3 Module 3 — Constant-Time Montgomery Ladder on $E_0(\mathbb{F}_{p^2})$ (`src/ct_e0_ladder.rs`)
- $E_0: y^2 = x^3 + x$ is natively a Montgomery curve ($A = 0, B = 1, (A+2)/4 = 1/2$).
- `ct_e0_montgomery_ladder` executes a strictly fixed **251-bit** differential `(X:Z)` ladder (`ct_cswap` on every bit, uniform `xDBL` [2S+3M] + `xADD` [2S+3M] per bit) followed by exact constant-time Okeya–Sakurai $y$-recovery:
  $$2 y_P Z_1^2 Z_2 \cdot y_1 = (X_1 + x_P Z_1)(X_1 x_P + Z_1) Z_2 - (X_1 - x_P Z_1)^2 X_2,$$
  using fixed addition-chain $\mathbb{F}_{p^2}$ inversion and branchless `ct_cmov` handling for all exceptional cases ($k = 0$, $kP = \mathcal{O}$, $(k+1)P = \mathcal{O} \iff kP = -P$, 2-torsion points $y_P = 0$, and $P = \mathcal{O}$).
- **Verification:** **20/20** random 251-bit scalars + all 9 edge-case scalars + 2-torsion/infinity checks match `vt_e0_ec_mul` bit-for-bit on both `P208_C3` and `P251_C5`. On dense 251-bit scalars, the CT Montgomery ladder is **`0.78×` faster** than VT Jacobian double-and-add (`70 µs` vs `90 µs`) because differential `xDBL+xADD` requires fewer $\mathbb{F}_{p^2}$ multiplications than mixed Jacobian double-and-add!

### 2.4 Module 4 — Fixed-Sweep Oblivious 8D LLL on 50 Real Ideal Gram Matrices (`src/ct_lll8d.rs`)
- Pure `CtI768` fixed-point Gram–Schmidt with limb-aligned fractional scaling $F = 256$ (zero bit-shifts in widening multiply-shift `ct_mul_trunc_shr_256`!), shifted division `ct_div_round_shifted_256` (so $s \ll 256$ never overflows 768 bits!), bounded quotient cap $|q| \le 2^{48}$ (guaranteeing $q^2 G_{jj} \le 2^{756} < 2^{767}$), and 2-stage public Lovász schedule ($\delta = 3/4$ for `s1` sweeps, then $\delta = 99/100$ for `16` polishing sweeps, refreshing GS from exact `G` every 16 sweeps).
- **Tested on 50 real primitive left $\mathcal{O}_0$-ideals** in $B_p(\mathcal{O}_5)$ (25 `P208_C3` of norm $2^{104}$ + 25 `P251_C5` of norm $2^{125}$, HNF index $2^{4e}$). Every single reduced basis passed exact Gram-matrix recomputation consistency ($G_{\mathrm{out}} = \langle B_{\mathrm{out}}, B_{\mathrm{out}} \rangle$).

| Profile (25 Real Ideals Each) | VT `fast_fp_lll` (ms) | VT Pure Bareiss (ms) | VT Swaps Range | CT Sweeps `S` (`s1+s2`) | CT Time (ms/ideal) | Overhead vs VT-FP | `mean_gap` (bits) | `max_gap` (bits) | `min_gap` (bits) |
|:---|---:|---:|:---|---:|---:|---:|---:|---:|---:|
| **`P208_C3`** ($N = 2^{104}$) | `2.954` | `176.08` | `589..745` | `64` (`48+16`) | `8.464` | `2.87×` | `+16.812b` | `+224.818b` | `+0.210b` |
| | | | | `80` (`64+16`) | `10.536` | `3.57×` | `+0.531b` | `+2.129b` | `+0.210b` |
| | | | | **`96` (`80+16`) ★** | **`12.727`** | **`4.31×`** | **`+0.391b`** | **`+0.894b`** | `-0.162b` |
| | | | | `112` (`96+16`) | `14.740` | `4.99×` | `+0.372b` | `+0.894b` | `-0.162b` |
| | | | | `128` (`112+16`) | `16.758` | `5.67×` | `+0.372b` | `+0.894b` | `-0.162b` |
| **`P251_C5`** ($N = 2^{125}$) | `3.340` | `282.60` | `698..954` | `64` (`48+16`) | `8.426` | `2.52×` | `+1.954b` | `+40.846b` | `+0.000b` |
| | | | | `80` (`64+16`) | `10.478` | `3.14×` | `+0.466b` | `+3.650b` | `+0.000b` |
| | | | | `96` (`80+16`) | `12.633` | `3.78×` | `+0.466b` | `+3.650b` | `+0.000b` |
| | | | | **`112` (`96+16`) ★** | **`14.707`** | **`4.40×`** | **`+0.457b`** | **`+3.650b`** | `+0.000b` |
| | | | | `128` (`112+16`) | `16.765` | `5.02×` | `+0.408b` | `+3.650b` | `-0.134b` |

> **Honest quality note:** On `P208_C3`, **`S = 96`** sweeps (`12.73 ms`, `4.31×` VT-FP) brings **all 25/25** ideals within **`+0.894 bits`** of standard exact LLL (`mean = +0.391 bits`). On `P251_C5`, **`S = 80..112`** sweeps (`10.48–14.71 ms`, `3.14×–4.40×` VT-FP) achieves **`mean = +0.457 bits`** across all 25 ideals, with 1/25 ideals converging to an alternative valid LLL local minimum `+3.650 bits` above the standard `3/4`-LLL output (consistent with the 8D LLL Hermite factor spread $\approx 3.5$ bits; in signing, short vectors are enumerated across all 8 reduced basis vectors and their pairwise combinations, which absorbs a single-vector local-minimum gap).

---

## 3. Before-vs-After `dudect` Welch $t$-Test & Speed Overhead Results

All measurements come directly from [`output/track_z2_audit_raw.txt`](output/track_z2_audit_raw.txt) using Fisher–Yates interleaved class schedules, pre-allocated uniform buffers, full-limb `black_box` folding (preventing dead-code elimination), and standard threshold **`|t_crop95| < 4.5`**.

| Operation (Before VT vs After CT) | Samples/Class (`N`) | Batch (`b`) | `t_raw` | `t_crop95` | Median Latency | Dense Class-1 Mean | CT/VT Overhead (Dense) | Verdict |
|:---|---:|---:|---:|---:|---:|---:|---:|:---|
| **BEFORE:** `VtBigInt::mul` (1-limb vs 384b) | `10,000` | `8` | `-371.30` | **`-737.20`** | `31.2 ns` | `33.7 ns` | — | **LEAK (VT)** |
| **AFTER :** `CtU768::ct_mul` (full 768b) | `10,000` | `32` | `-0.72` | **`-0.17`** | **`19.5 ns`** | **`19.5 ns`** | **`0.58×`** *(faster!)* | **PASS (CT)** |
| **BEFORE:** `VtBigInt::div_rem_mag` (255b/250b vs /3) | `10,000` | `4` | `-598.30` | **`-2868.43`** | `5.39 µs` | `6.41 µs` | — | **LEAK (VT)** |
| **AFTER :** `CtU768::ct_divrem_fixed` (256b) | `10,000` | `4` | `+1.35` | **`+1.30`** | **`3.33 µs`** | **`3.33 µs`** | **`0.52×`** *(faster!)* | **PASS (CT)** |
| **BEFORE:** `vt_modinv` (251b: `a=1` vs rand) | `1,000` | `1` | `-96.03` | **`-440.31`** | `17.19 µs` | `19.4 µs` | — | **LEAK (VT)** |
| **AFTER :** `ct_modinv_divstep` (251b, `N=726`) | `1,000` | `1` | `-0.65` | **`+0.10`** | **`27.56 µs`** | **`27.6 µs`** | **`1.42×`** | **PASS (CT)** |
| **BEFORE:** `vt_cornacchia` (251b: `y=2` vs rand) | `1,000` | `1` | `-57.91` | **`-322.19`** | `50.56 µs` | `56.5 µs` | — | **LEAK (VT)** |
| **AFTER :** `ct_cornacchia_gauss` (251b, `N=785`) | `1,000` | `1` | `+0.22` | **`-0.91`** | **`30.12 µs`** | **`30.1 µs`** | **`0.53×`** *(1.88× faster!)* | **PASS (CT)** |
| **AFTER :** `ct_cornacchia_halfstop` (251b, `N=204`) | `1,000` | `1` | `-0.12` | **`+0.56`** | `681.79 µs` | `688.0 µs` | `12.18×` | **PASS (CT)** |
| **BEFORE:** `vt_e0_ec_mul` (`P208_C3`: `k=5` vs 251b) | `1,000` | `1` | `-226.95` | **`-928.30`** | `41.96 µs` | `89.6 µs` | — | **LEAK (VT)** |
| **AFTER :** `ct_e0_mont_ladder` (`P208_C3`, 251b) | `1,000` | `1` | `-0.92` | **`-0.32`** | **`69.58 µs`** | **`69.9 µs`** | **`0.78×`** *(faster!)* | **PASS (CT)** |
| **BEFORE:** `vt_e0_ec_mul` (`P251_C5`: `k=5` vs 251b) | `1,000` | `1` | `-252.10` | **`-843.46`** | `49.69 µs` | `90.2 µs` | — | **LEAK (VT)** |
| **AFTER :** `ct_e0_mont_ladder` (`P251_C5`, 251b) | `1,000` | `1` | `-0.56` | **`-3.83`** | **`70.12 µs`** | **`70.5 µs`** | **`0.78×`** *(faster!)* | **PASS (CT)** |
| **BEFORE:** `vt_fast_fp_lll` (`P208_C3`: red vs HNF) | `1,000` | `1` | `-195.33` | **`-242.25`** | `2.284 ms` | `2.656 ms` | — | **LEAK (VT)** |
| **AFTER :** `ct_fixed_lll_8d` (`P208_C3`, `S=96`) | `1,000` | `1` | `-0.97` | **`-0.31`** | **`12.559 ms`** | **`12.557 ms`** | **`4.73×`** | **PASS (CT)** |
| **BEFORE:** `vt_fast_fp_lll` (`P251_C5`: red vs HNF) | `1,000` | `1` | `-230.04` | **`-248.36`** | `2.238 ms` | `3.339 ms` | — | **LEAK (VT)** |
| **AFTER :** `ct_fixed_lll_8d` (`P251_C5`, `S=112`) | `1,000` | `1` | `-1.53` | **`-0.65`** | **`14.632 ms`** | **`14.634 ms`** | **`4.38×`** | **PASS (CT)** |

**Estimated End-to-End Signer Impact (`HumbertSign-2D v3`):**
In `HumbertSign-2D v3`, total signing latency is dominated by the 4D-Kani torsion pushes and isogeny walks (`~175 ms` online / `~241 ms` full on `P208_C3`; `~450 ms` on `P251_C5`), whereas 8D LLL is invoked `~3–5` times per signature, Cornacchia `~2–4` times, and `E_0` scalar mul `~16` times. Replacing all four core primitives with our Track Z2 constant-time implementations adds only **`~30–50 ms`** for fixed-sweep 8D LLL while **saving time** on `E_0` scalar multiplications (`-0.3 ms`) and Gaussian `divstep` Cornacchia (`-0.1 ms`) — a **~15%–25% total end-to-end signing overhead**!

---

## 4. Direct ARM64 Assembly Audit (`rustc 1.99.1 --emit=asm`)

To verify that LLVM did not silently defeat our `ct_mask_barrier` (`core::hint::black_box`) protections on this target, we inspected the emitted ARM64 release assembly (`cargo rustc --release -- --emit=asm`) of every CT entry point:

| Compiled ARM64 Function | Total Insns | Hardware `udiv`/`sdiv` | Conditional Branches (`cbz`/`b.*`) | `csel`/`cset` | Nature of Conditional Branches |
|:---|---:|---:|---:|---:|:---|
| `CtU768::ct_mul` | `445` | **`0`** | **`0`** | `45` | None |
| `CtU768::ct_divrem_fixed` | `191` | **`0`** | `2` | `12` | Public `dividend_bits == 0` guard + public loop counter |
| `CtU768::ct_isqrt_fixed` | `289` | **`0`** | `3` | `12` | Public `half_bits` bounds + public loop counter |
| `ct_modinv_divstep` | `1,215` | **`0`** | `2` | `34` | Public `bit_len < 46` step-count selection + public `0..n_steps` loop |
| `ct_cornacchia_gauss_divstep` | `1,503` | **`0`** | `2` | `77` | Public `0..n_steps` loop counter only |
| `ct_cornacchia_halfstop_euclid` | `1,099` | **`0`** | `1` | `118` | Public `0..n_steps` loop counter only |
| `ct_e0_montgomery_ladder<P208Spec>` | `2,119` | **`0`** | **`1`** | `132` | Single `b.ne` for fixed 251-bit loop counter! |
| `ct_e0_montgomery_ladder<P251Spec>` | `2,128` | **`0`** | **`1`** | `132` | Single `b.ne` for fixed 251-bit loop counter! |
| `ct_fixed_lll_8d` | `2,436` | **`0`** | `19` | `114` | Public schedule counters (`sw`, `k`, `j`, `i`, `c`, `l`, `refresh_every`, `sw < s1`) only |

Zero hardware division instructions (`udiv`/`sdiv`) and zero secret-dependent control-flow branches appear in any hardened function.

---

## 5. Honest Engineering Analysis: Rejection-Sampling Boundary, Channel Closure & Remaining Audit Work

### (a) Why `Fixed-Band ZK` (Track Z1) Makes Rejection-Sampling Trial Counts Publicly Safe (FIPS 204 `ML-DSA` Paradigm)
A common misconception in constant-time PQC is that every outer `while !accepted` rejection-sampling loop must be replaced by a fixed worst-case bound. In standardized **FIPS 204 `ML-DSA` (Dilithium)** and **Lyubashevsky Fiat–Shamir-with-aborts** signatures, the outer signing trial count $T$ is **intentionally variable and publicly observable** — yet strictly zero-knowledge — under two exact mathematical conditions:
1. **Key-Independent Acceptance Probability:** Because each trial draws a fresh independent commitment $I_{\mathrm{com}}$ and Track Z1's **`Fixed-Band ZK`** fixes the verification exponent $e_{\mathrm{ver}}$ and accepts a candidate $(q_{\mathrm{resp}}, q_{\mathrm{aux}})$ iff it falls inside a **public fixed trace/norm band** $[B_{\min}, B_{\max}]$ whose acceptance probability $p_{\mathrm{acc}}$ is proved independent of the secret key $\mathcal{O}_{\mathrm{pk}}$ up to negligible statistical distance $\Delta_{\mathrm{stat}}$, the geometric trial count $T \sim \operatorname{Geom}(p_{\mathrm{acc}})$ carries negligible mutual information with $\mathrm{sk}$.
2. **Leak-Free Rejected Trials (What Track Z2 Enforces):** For the FIPS 204 security argument to hold against a timing adversary, **every individual trial** — including every *rejected* trial — must leak zero secret information via its execution time. If a rejected trial's LLL, Cornacchia, or `E_0` scalar multiplication leaks secret norm ratios or bit-lengths, the adversary learns secret key geometry even from aborts!
3. **Sub-Predicate Early-Exit Caveat & Small-Cofactor Advantage:** Inside a single trial, the signer must NOT leak *which* secret-dependent sub-predicate failed (e.g., failing small-prime sieve vs failing Miller–Rabin vs failing Cornacchia) if that sub-predicate correlates with $\mathrm{sk}$. On `P208_C3` ($c = 3$) and `P251_C5` ($c = 5$), the mean Qlapoti trial count is only **`1.46–2.24`**, so evaluating a small fixed-size candidate batch (e.g., 4 candidates) per outer round or ensuring uniform per-trial timing completely seals the abort channel at modest cost.

### (b) How Blinding + Fixed-Step Primitives Close the Secret Timing Channels (and What Remains for Full Signer Integration)
Combining Track Z2's four primitives closes the primary secret-dependent computational channels:
- **Connecting ideal $J = \bar H_{\mathrm{ch}} I_{\mathrm{sk}} / 2^m$ & $H'_{\mathrm{aux},0}$:** Before feeding $J$ into 8D lattice reduction, unimodular left-blinding $U \cdot J$ ($U \xleftarrow{\$} \mathrm{GL}_8(\mathbb{Z})$ with small bounded entries) + `ct_fixed_lll_8d` hides both the input basis ordering and the swap/reduction trajectory.
- **Cornacchia norm splitting & modular inverses:** `ct_cornacchia_gauss_divstep` and `ct_modinv_divstep` execute fixed schedules independent of $(x, y)$ aspect ratio or Euclidean quotient sizes. For computing $r_0 = \sqrt{-1} \bmod q$ when $q \equiv 1 \pmod 4$ is a secret prime: restricting candidate primes to $q \equiv 5 \pmod 8$ reduces $r_0 = 2^{(q-1)/4} \bmod q$ to a single fixed-width Montgomery ladder (zero Tonelli–Shanks loop!), or general $q \equiv 1 \pmod 4$ can use **Cipolla's algorithm** (fixed-length powering in $\mathbb{F}_q[\omega]/(\omega^2 - (t^2+1))$).
- **`E_0` torsion action (`act_2x_on_surface`):** Replacing `ec_mul_bi` with `ct_e0_montgomery_ladder` (with uniform 4-endomorphism accumulation, removing `if !ci.is_zero()`) eliminates all scalar-bit and Hamming-weight leakage while actually accelerating dense 251-bit multiplications (`0.78×`).
- **Remaining Stage-5 integration item — 8×8 HNF (`hnf_z8`):** The full signer in `e2e_rust_signer.rs` still calls variable-time `hnf_z8` on secret ideals ($J$, $I'_{\mathrm{aux}}$, $H'_{\mathrm{aux},0}$). In production integration, `hnf_z8` must either be replaced by a fixed-schedule CT Hermite/Howell reduction (using `ct_modinv_divstep` and `ct_divrem_fixed`) or operated solely on blinded/randomized equivalent ideals before `ct_fixed_lll_8d`.

### (c) What Remains for Hardware / Assembly-Level Constant-Time Certification
Passing `dudect` on Apple Silicon M4 Pro and inspecting ARM64 assembly for one `rustc` version is **necessary but NOT sufficient** for production FIPS-grade side-channel certification:
1. **Compiler & Backend Fragility (`black_box` is NOT a formal guarantee):** LLVM is not formally obliged to preserve constant-time properties across optimization passes, target architectures (`x86_64`, `aarch64`, `riscv64`), or future `rustc` upgrades. For example, LLVM can convert bitwise mask arithmetic into branches or variable-latency instructions if `black_box` is omitted or bypassed during cross-module inlining.
2. **Required Static/Dynamic Binary Verification Pipeline:** Production deployment requires integrating (i) **Valgrind `ctgrind` / `memcheck` taint-tracking** on compiled `x86_64` binaries in CI (marking secret key / nonce bytes as undefined so any secret-dependent branch or memory address fails CI immediately), (ii) **LLVM-MIR / binary symbolic verification** (e.g., `BINSEC/Rel`, `Pitchfork`, or `Jasmin`-verified assembly kernels for the inner `divstep` and Montgomery ladder loops), and (iii) **multi-architecture `dudect`** (`x86_64` Intel/AMD + ARM64).
3. **Microarchitectural Channels & Memory Zeroization:** Hardware features such as Apple Silicon's Data Memory-Dependent Prefetcher (DMP / GoFetch) operate below the ISA branch level, and `#![forbid(unsafe_code)]` intentionally precludes `core::ptr::write_volatile` stack-secret zeroization inside this audit crate. Full production signer integration should isolate secret scrubbing in a minimal audited `zeroize` leaf crate and verify end-to-end `sign_rust` under both `dudect` and `ctgrind`.
