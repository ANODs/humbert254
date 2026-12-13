# Real-Multiplication Isogenies on $\mathcal{H}_5$ & $\mathcal{H}_7$, Constant-Time Genus-2 RM Arithmetic, and Standalone Lean 4.36 Verification

**Author:** Timofei Timoshkin (`timoshkin.timofey@gmail.com`)  
**Repository:** https://github.com/ANODs/humbert254  
**Post-Quantum Comparison & QR Demo (`pqc2027/`):** https://anods.github.io/humbert254/pqc2027/  
**Live Post-Quantum Rust-WASM Wallet v3 (`wallet/`):** https://anods.github.io/humbert254/wallet/  
**Interactive Laboratory (`site/`):** https://anods.github.io/humbert254/

---

## For Referees & Reviewers (Start Here)

This repository contains exploratory cryptography and computational algebraic geometry research developed with AI-assisted formalization and engineering tools. Readers should evaluate the work strictly on its **machine-checked algebraic identities, reproducible Rust/Python executables, and explicit cryptanalytic caveats** rather than prose volume. Three focused entry points are provided:

1. **Strongest Verifiable Mathematical Contribution — Genus-3 Cubic RM ($\phi_7$) & $\mathcal{H}_7 \subset \mathbb{P}^7$:**  
   Read [`genus3_highlight/GENUS3_HIGHLIGHT.md`](./genus3_highlight/GENUS3_HIGHLIGHT.md) and run the zero-dependency `< 0.4 s` verifier:
   ```bash
   python3 genus3_highlight/verify_genus3_math.py
   ```
   Independently verifies the explicit cubic RM endomorphism $\phi_7$ ($x^3+x^2-2x-1=0$) on smooth plane quartics $Q_{E,T}$, the $\mathbb{F}_8$-symplectic $135 \to 9$ $(2,2,2)$-isogeny collapse, the explicit 49-term degree-10 defining polynomial $P_0(u)$ of $\mathcal{H}_7 \subset \mathbb{P}^7$ (`9/9` valid vs `0/56` invalid mod an 88-bit prime), and the orthogonal Cholesky $\mathcal{O}_7^+$-`IdealToIsogeny` collision on $E_0^3$.

2. **Post-Wesolowski (`ePrint 2026/1486`) Frobenius-Lattice Theory, Effective $P_g \ge p^{-o(1)}$ Proof & Post-Quantum Prototypes (`pqc_v5/`, `pqc_v6/`):**  
   Read [`paper/Post_Wesolowski_HigherDim_RM_Paper.pdf`](./paper/Post_Wesolowski_HigherDim_RM_Paper.pdf) (33 pages), [`SECURITY_ANALYSIS.md`](./SECURITY_ANALYSIS.md), [`pqc_v5/track_r_wesolowski_higher_dim/TRACK_R_REPORT.md`](./pqc_v5/track_r_wesolowski_higher_dim/TRACK_R_REPORT.md), and [`pqc_v5/track_y_frobenius_lattice_distribution/TRACK_Y_REPORT.md`](./pqc_v5/track_y_frobenius_lattice_distribution/TRACK_Y_REPORT.md).  
   Tracks R + Y prove — and verify across **72 prime-regime scaling instances** (52 distinct primes up to $p = 50{,}023$), exhaustive $\mathrm{Cl}(\mathcal{O})$ distribution audits (`13` split-$\mathcal{H}_5$ primes, `1,160` classes, `13/13` exact Kuroda ratio `1.0000`), `236/236` exact 9D Fincke–Pohst `56D` Voronoi certifications on split $\mathcal{H}_7$, `175/175` 12D partial-Frobenius checks, and **31 Tier-A Lean 4.36 theorems** (`WesolowskiHigherDimBounds.lean` [15] + `FrobeniusDistributionBounds.lean` [16]) — that generalizing Wesolowski's $p^{1/3+o(1)}$ Frobenius-isogeny algorithm to higher-dimensional RM graphs gives:
   - **Unconditional effective hit probability $P_g \ge \exp(-O_g(\sqrt{\log p \log\log p})) = p^{-o(1)}$** on split $\mathcal{H}_5$ ($g=2$) and $\mathcal{H}_7$ ($g=3$) via a basis-free $F$-rank-2 concentration lemma, effective polylog tail $K \ll_F (\log p)^g(\log\log p)^{2g}$, and Stark's multiplicity-$g$ zero-free bound ($2g - 3 \ge 1$ for $g \ge 2$, eliminating Siegel-zero ineffectivity completely), transferred via Nicole's bijection (Thm 5.6/Cor 5.7, Rapoport condition) and Blasius's Ramanujan mixing.
   - **Conditional $\mathsf{OneEnd}_{\mathcal{O}_F}$ runtime:** $p^{g/3+o(1)} = |V_g|^{1/3+o(1)}$ classically (in the oriented cyclic $\mathcal{O}_F$-isogeny & canonical-invariant evaluation model) and $p^{2g/9+o(1)}$ quantumly (assuming QRAM), plus $\mathsf{OneEnd}_{\mathcal{O}_F} \to \mathsf{EndRing}_{\mathcal{O}_F}$ proved via the explicit $p$-quotient order $\widetilde{\mathcal{R}}$ and deterministic saturation at all ramified $\mathfrak{p}_i \mid p$ + $B$-smooth $\mathfrak{q}\nmid p$, leaving a single clean open lemma for large unramified primes $\mathfrak{q}\nmid p$ ($N\mathfrak{q} > B$, higher-dimensional Page–Wesolowski `2023/1399`).
   - **Parameter consequence:** `P136_C115` (`207 B`) drops to $2^{90.7+o(1)} < 2^{128}$ classically and is **retired as a historical benchmark**.
   - **Working Post-Wesolowski Pure Safe Rust (`HumbertSign-2D v3`, `#![forbid(unsafe_code)]`, `0` crates, Apple M4 Pro, Track T + Track X optimizations):** *(All attack exponents below are best-known upper bounds, not proven hardness lower bounds; real NIST `SQIsign` R2 is `213 B` at 251b, while `SQIsign-384 ~320 B` is an extrapolation—Wesolowski's abstract notes concrete parameter impact remains open given the $p^{o(1)}$ factor and large memory.)*
     - **`P208_C3 = 3·2^{206} - 1` (`c = 3`):** **`pk + sig = 306 B`** (`104 + 202 B`, vs. real `SQIsign` R2 `213 B` and extrapolated `SQIsign-384 ~320 B`), best-known Cl-Wes `~2^{138.4+o(1)}`, Zero-QRAM Grover `2^{102.1}`, asymptotic QRAM Q-Tani–Wes `~2^{92.3}` (or `2^{120.7}` ops / `2^{145.6}` gates with Dickman smoothness in Track Z4); Verify Cold **`13.49 ms`** (public cached-`pk` Warm `10.73 ms`), KeyGen `31.65 ms`, Sign Online `127.6 ms` (1T) / `101.7 ms` (4T), Sign Full `171.1 ms` (1T) / `137.9 ms` (4T), watch-only `Humbert-HD` `derive_pk` `1.49 ms`.
     - **`P251_C5 = 5·2^{248} - 1` (`c = 5`, exact `SQIsign-NIST-R2` Level-1 prime):** **`pk + sig = 371 B`** (`128 + 243 B`, `10.1×` smaller than `ML-DSA-44`), best-known Cl-Wes `~2^{166.9+o(1)}`, Zero-QRAM Grover `2^{123.5}`, asymptotic QRAM Q-Tani–Wes `~2^{111.3}` (`2^{136.0}` Free-QRAM ops / `2^{160.1}` gates with Dickman in Track Z4); Verify Cold **`17.46 ms`** (Warm `13.78 ms`), KeyGen `47.65 ms`, Sign Online `196.1 ms` (1T) / `134.3 ms` (4T), Sign Full `274.0 ms` (1T) / `184.3 ms` (4T), `Humbert-HD` `derive_pk` `1.73 ms`.
     - **Browser Rust-WASM Wallet (`wallet/humbertsign_2d_v3.wasm`, `757.2 KB` raw / `214.4 KB` gzip, `0` unsafe, `0` crates, `0` imports):** Both profiles live in one module (`P208_C3` Verify Cold `81.2 ms` / Warm `60.6 ms`, Sign Online `688.7 ms`, watch-only HD `9.37 ms`; `P251_C5` Verify Cold `94.9 ms` / Warm `75.8 ms`, Sign Online `1020.3 ms`, HD `10.82 ms`).
   - **PQC v6 Hardening, Compression, Concrete Quantum Cost & Field Optimality (`pqc_v6/`):**
     - **Track Z1 (Formal Zero-Knowledge `HumbertSign-2D v4`, `pqc_v6/track_z1_zk_formal_v4/`):** 8D Klein–GPV discrete Gaussian + fixed-band rejection eliminates plain LLL's `-11σ` `Tr(q_resp)` leak (`t = -10.88/-11.32 -> -0.52/-0.22`, `KS p = 0.888` on 4,000 real ideals) and yields provable $Q_s = 2^{64}$ Rényi HVZK (`ZK-NIST-64`) for only **`+13 B`** (`P208_C3`: **`319 B`**, `P251_C5`: **`384 B`**), certified with 9 Tier-A Lean theorems (`HumbertSignZKv4.lean`).
     - **Track Z2 (Constant-Time Signer Hardening, `pqc_v6/track_z2_constant_time_signer/`):** `#![forbid(unsafe_code)]` Rust crate `rust_ct_signer_audit` (`CtU768`/`CtI768`, Gaussian $\mathbb{Z}[i]$ Bernstein–Yang `divstep` Cornacchia at `30.1 µs` — `1.88×` faster than VT Euclid, 251-bit CT Montgomery ladder + Okeya–Sakurai on $E_0$ at `69.6 µs`, oblivious fixed-sweep 8D LLL at `12.56 / 14.63 ms`); **`9/9` `dudect` PASS (`|t_crop95| < 4.5`)** and ARM64 assembly verified (`0` `udiv`/`sdiv`).
     - **Track Z3 ($\mathcal{H}_7$ Pure-$\mathbb{P}^7$ Compression, `pqc_v6/track_z3_h7_compression_298b/`):** Compresses 6D-Kani `Humbert7Sign-2D` from `799 B -> 366 B` (`P130_C11`, `2.18×`) and `1,167 B -> 530 B` (`P194_C19`, `2.20×`) with bit-exact verification (plus honest proof of the remaining `68 B` obstruction to `298 B`).
     - **Track Z4 (Concrete NIST Quantum Resource Audit, `pqc_v6/track_z4_quantum_concrete_cost/`):** Exact Dickman $\rho(u)$ smoothness (`+17.5..+31.2` bits Q) + Circuit-QRAM (JSS/`QROAM`) restoring $\Omega(p^{g/3+o(1)})$; `P208_C3` exceeds `SQIsign-384` by `+5.5..+16.0` bits across all 3 models, and `P251_C5` passes all 4 NIST L1 models.
     - **Track Z5 (Exhaustive RM Field Census, `pqc_v6/track_z5_new_rm_varieties/`):** Screening all 60 quadratic ($\Delta \le 200$) and 27 cubic ($\Delta \le 1000$) fields proves $\mathcal{H}_5$ and $\mathcal{H}_7$ are strict global optima (zero split-2 quadratic fields have $h(\mathcal{O}_F[i])=1$; $\mathcal{H}_9$ requires degree $d = 17$ in $\mathbb{P}^7$, `35×` heavier than $\mathcal{H}_7$'s $d = 10$).
   - **Deployment status:** No novel isogeny signature here is recommended for standalone production without independent external cryptanalysis and full integration of Z1 (`v4` ZK) and Z2 (full-pipeline CT hardening + `ctgrind`/zeroization) into the main signer. Strong-Nesting hybrid `ML-DSA-44 + HumbertSign` reduces unforgeability to FIPS 204 `ML-DSA-44`.

3. **Stratified Lean 4.36 Audit (What Lean Proves — and Does Not Prove):**  
   Read [`LEAN_VERIFICATION_GUIDE.md`](./LEAN_VERIFICATION_GUIDE.md).  
   Canonical audited total across **22 standalone Lean 4.36 files** (`16,306` lines, zero Mathlib, `0 sorry`, `0 native_decide`, `0 warnings`): **270 public `theorem` declarations** (`270` `#print axioms` checks, `629` `private theorem` helpers), stratified honestly into:
   - **Tier A (15 files, 11,774 lines, 178 theorems):** Non-trivial algebraic/geometric identities (including `WesolowskiHigherDimBounds.lean` [15], `H7SchemeIdeal.lean` [7], `FrobeniusDistributionBounds.lean` [16], `HumbertSignZKv4.lean` [9], `Phi7QuarticRM.lean` [10], `H7Level2ThetaLocus.lean` [13], `Genus3CubicRMIsogeny.lean` [17], `H5KummerPushforward.lean` [16], `H5Kani4DMultiBlock.lean` [7], `Genus3O7BridgeAndPQWallet.lean` [10], etc.).
   - **Tier B (6 files, 3,308 lines, 79 theorems):** Protocol parameter, Brahmagupta-$\mathcal{O}_5$/$\mathcal{O}_7^+$ norm, and encoding consistency lemmas.
   - **Tier C (1 file, 1,224 lines, 13 theorems):** `lean/DLPBarriers.lean` — finite algebraic degree/symmetry checks on specific polynomial identities (**not** asymptotic hardness or lower-bound proofs for general ECDLP).

---

## Summary of Technical Components

### 1. Genus-3 Cubic RM on $\mathcal{H}_7 \subset \mathbb{P}^7$ (`higher_genus_rm/`, `pqc_v2/track_b_*`, `pqc_v3/track_f_*`, `track_g_*`, `track_j_*`, `pqc_v4/track_o_*`)
- **Explicit Cubic RM $\phi_7$ (`higher_genus_rm/Phi7QuarticRM.lean`, `genus3_highlight/`):** Explicit endomorphism with minimal polynomial $x^3 + x^2 - 2x - 1 = 0$ on smooth plane quartics $Q_{E,T}$, with superspecial seed verification ($\#Q(\mathbb{F}_{29^2}) = 1016$, Hasse–Weil maximal).
- **Symplectic $135 \to 9$ Collapse & Degree-10 Defining Ideal (`pqc_v2/track_b_*`, `pqc_v3/track_f_*`):** $\mathbb{F}_8$-symplectic stability collapses 135 general $(2,2,2)$-kernels to $9 = |\mathbb{P}^1(\mathbb{F}_8)|$ (`3` bits/step) with bijection $\Theta_{\mathrm{even}} \leftrightarrow \binom{\mathbb{P}^1(\mathbb{F}_8)}{2}$. Minimal defining degree $d = 10$ ideal $I_{10}(\mathcal{H}_7) \subset \mathbb{P}^7$ (below Coble's $d=16$ for $\mathcal{A}_3$) generated over $\mathbb{Z}$ by a single 49-term $C_7$-invariant polynomial $P_0(u)$ (coefficients $\{+1, \pm 2, +6\}$, residual `3.19e-59`, Jacobian rank `4`, `9/9` valid vs `0/56` invalid mod an 88-bit prime).
- **Cubic $\mathcal{O}_7^+$-KLPT & Orthogonal $\mathcal{O}_7^+$-`IdealToIsogeny` Bridge (`pqc_v3/track_g_*`, `pqc_v4/track_o_*`):** Proved $h(\mathcal{O}_7^+[i]) = 1$, Zero-Unit-Obstruction $(\mathcal{O}_7^+)^* = (\mathcal{O}_7^*)^2$, Voronoi deep hole $R_3^2 = 53/28$, `70/70` Cubic-KLPT solves; orthogonal Cholesky conjugation $\Phi_7^{\mathrm{orth}} = U_{\mathrm{chol}} A_\alpha U_{\mathrm{chol}}^{-1}$ yields `7/7` split+inert genus-3 collisions on $E_0^3$. Zero-dependency `[u64; 2]` Rust crate `rust_o7_bridge` (Apple M4 Pro): `22.4 µs/step` WHT-16 (`1.92 ms` 86-step hash, `2.28 ms` 68-step `IdealToIsogeny`).
- **6D-Kani in $\mathbb{P}^{63}$ & Higher-Genus ($g \ge 4$) Barriers (`pqc_v5/track_u_genus3_6dkani_and_higher_g/`, `pqc_v6/track_z3_h7_compression_298b/`):** First working 6D-Kani ($\mathbb{P}^{63}$, WHT-64) `Humbert7Sign-2D` + zero-dep Rust verifier `rust_kani6d` bit-exact verified on `P130_C11` (`59.2 ms` core / `2.39 s` Verify) and `P194_C19` (`143.8 ms` core / `6.71 s` Verify, Q-Tani–Wes `2^{129.3}`), compressed via pure-$\mathbb{P}^7$ 4-walk $\Phi_7$ + Macaulay $D=11$ elimination from `799 B -> 366 B` (`P130_C11`) and `1,167 B -> 530 B` (`P194_C19`). Track U also documents four severe engineering/geometric barriers at $g \ge 4$ (Schottky gap, $4^g$ Kani dimension explosion, codimension-1 floor, cyclotomic ramification/unit obstruction), identifying $g \in \{2, 3\}$ as the practical optimum for known $2g$-Kani theta constructions.

### 2. Genus-2 RM Isogeny Signatures on $\mathcal{H}_5$ (`pqc_v2/`, `pqc_v3/`, `pqc_v4/track_n_humbertsign2d_v2/`)
- **`HumbertSign-2D v2` (`pqc_v4/track_n_humbertsign2d_v2/`):** Zero-`SigningKLPT`, zero-`fs_xor_pad` Dual-Challenge prototype using Generalized Brahmagupta-$\mathcal{O}_5$ Qlapoti and 3-entry $\det_{\mathcal{O}_5}$ matrix compression.
  - Pure safe Rust (`0 unsafe`, zero external crates, zero Python) E2E `keygen_rust` / `sign_rust` / `verify_sig_v2` at `P136_C115` (`pk = 68 B`, `sig = 139 B`, `total = 207 B`):
    - **10/10** standalone Rust E2E PASS + **50/50** 1-bit forgeries REJECT (+ **5/5** Python cross-language PASS / **25/25** REJECT).
    - **Apple M4 Pro timings (clean P-core, single-threaded):** Warm cached-`pk` Verify **`4.36–4.58 ms`**, Cold Verify **`5.63–5.75 ms`**, `keygen_rust` **`152.3 ms`** median, full single-call `sign_rust` **`623.6 ms`** median (`221.0 ms` min; pure geometry `~82 ms` + prime-norm trial search `~492 ms`).
    - **`dudect`-style Welch $t$-test (`cargo test --release`):** All 6 core field ops (`Fp136::mul/add/sub`, `Fp136_2::mul/sqr/inv`) pass (`|t_crop95| <= 2.65 < 4.5`); remaining secret-dependent variable-time steps in `sign_rust` are documented in `TRACK_N_REPORT.md` §8.3 and `SECURITY_ANALYSIS.md` §6.
  - **Conservative parameter regimes (see `SECURITY_ANALYSIS.md`):** `P251_C5` (`372 B`, exact `SQIsign-I` prime parity) and `P388_C33` (`559 B`, $p^{1/3} \ge 2^{128}$).
- **Auxiliary $\mathcal{H}_5$ Prototypes:** Closed-form Kummer $(2,2)$ pushforward $\Phi_t$ (`3S + 39M + 0I`, `630–661 ns/pt`), Strong-Nesting hybrid `HybridSign-v1` (`ML-DSA-44 + HumbertSign`, `9/9` attack rejections), 151-bit 6-block zero-pad `HumbertSign` (`273 B`, `28.2 ms`), and 151-bit `Humbert-HD` non-hardened watch-only derivation (`xpub = 108 B`) / `Humbert-VRF` (`214 B`) / 2-of-3 `Humbert-Threshold` (`pq_web3_h5.py`).

### 3. Classical Constant-Time Genus-2 RM-5 Arithmetic (`rust/`, `curve_gen/`)
- Twist-secure 251-bit prime-order curve `Humbert254` over $p = 2^{127} - 14{,}420{,}319$ with $\operatorname{Aut}(X) = \{\pm 1\}$ (125.0-bit curve and twist security, zero Pollard-$\rho$ automorphism loss) and explicit cubic RM endomorphism $\phi_{\mathrm{cf}}$ (`99 ns`). *(Note: `Humbert254` is classical ECC, not post-quantum.)*
- **Literature context & measured control:** Genus-2 Kummer surfaces have outperformed Curve25519 since Bernstein–Chuengsatiansup–Lange–Schwabe (*"Kummer strikes back"*, ASIACRYPT 2014), and Costello–Longa's *FourQ* (ASIACRYPT 2015) is faster still using 4D GLV + SIMD. Our zero-dependency Rust constant-time 2D GLV scalar multiplication (`ct_cswap`, branchless) runs in **`14.3–14.5 µs`** (Fixed CT) / **`15.8–16.0 µs`** (Var CT) on Apple M4 Pro, compared strictly against **OpenSSL's ARM64 `X25519`** (`18.0 µs`) on the same machine—not against FourQ or hand-tuned NEON Kummer assemblies.
- **PQC v1 Ferrari $(2,2)$ hash (`pqc_isogenies/rust_ferrari_h5/`):** `11.8–14.8 µs` per 2-bit step on Apple M4 Pro (`275×–352×` faster than our own prior Cantor–Zassenhaus baseline in the same crate, depending on prime `P2477` vs `P128`).

---

## Preprint Manuscripts (`paper/`)

0. **Executive Technical Brief (2 pages):** [`paper/PQC_v4_Executive_Technical_Brief.pdf`](./paper/PQC_v4_Executive_Technical_Brief.pdf)
1. **Flagship Paper 1 — Standalone Genus-3 Paper (22 pages, ANTS / Math. Comp. style, Track S):** [`paper/Genus3_H7_ANTS_Standalone.pdf`](./paper/Genus3_H7_ANTS_Standalone.pdf) — *Explicit Cubic Real Multiplication on Genus-3 Smooth Plane Quartics, Degree-10 Level-2 Theta Equations of $\mathcal{H}_7$, and $\mathcal{O}_7^+$-Isogeny Walks* (cyclic 7-cover derivation, exhaustive zero-filter $p \le 97$ search yielding 7 non-isomorphic superspecial quartics, deterministic characteristic-0 $\widehat{G}_{\mathcal{H}_7}$ representation proof $I_{10}^{\mathrm{gen}} \cong S^2(\mathbb{Q}(i)^8) \otimes_{\mathbb{Q}} V_2$ via $10 \equiv 2 \pmod 8$, 7 Galois 3-planes on $E^3$, universal 64/64 Lean $L_{\mathrm{diag}}$ certificate).
2. **Flagship Paper 2 — Post-Wesolowski Higher-Dimensional RM Scaling & `HumbertSign-2D v3` (33 pages, Tracks R + T + U + X + Y):** [`paper/Post_Wesolowski_HigherDim_RM_Paper.pdf`](./paper/Post_Wesolowski_HigherDim_RM_Paper.pdf) — *Higher-Dimensional Frobenius-Lattice Scaling, Effective Lower Bounds, and Post-Wesolowski Real-Multiplication Signatures on $\mathcal{H}_5$ and $\mathcal{H}_7$* (unconditional effective $P_g \ge p^{-o(1)}$ via Stark multiplicity-$g$ zero-free bound, exact `56D` Voronoi bound on $\mathcal{O}_7^+$, Nicole geometric transfer, $p$-quotient order $\widetilde{\mathcal{R}}$ & Bruhat–Tits prime-power saturation, 31 Tier-A Lean theorems, and `HumbertSign-2D v3` Rust benchmarks).
3. **Historical Preprint 1 (`Humbert254` classical ECC + RM tower):** [`paper/main.pdf`](./paper/main.pdf)
4. **Historical Preprint 2 (`HumbertSign` on $\mathcal{H}_5$):** [`paper/HumbertSign_Standalone_Paper.pdf`](./paper/HumbertSign_Standalone_Paper.pdf)
5. **Historical Preprint 3 (Genus-3 Cubic RM on $\mathcal{H}_7$):** [`paper/Genus3_H7_CubicRM_Isogenies_Paper.pdf`](./paper/Genus3_H7_CubicRM_Isogenies_Paper.pdf)
6. **Historical Preprint 4 ($\mathcal{H}_7$ Degree-10 Equations, Cubic-KLPT & Hybrid PQC):** [`paper/H7_Degree10_Equations_CubicKLPT_Paper.pdf`](./paper/H7_Degree10_Equations_CubicKLPT_Paper.pdf)
7. **Historical Preprint 5 (151-Bit Zero-Pad `HumbertSign` & `Humbert7Sign`):** [`paper/HumbertSign151_and_Humbert7Sign_Paper5.pdf`](./paper/HumbertSign151_and_Humbert7Sign_Paper5.pdf)

---

## Reproducible Verification

```bash
# 0.3-second standalone check of our strongest verifiable math (Genus-3 phi_7 & H_7 deg-10):
python3 genus3_highlight/verify_genus3_math.py

# Cryptanalytic parameter verification (Wesolowski ePrint 2026/1486, P136 / P251_C5 / P388_C33):
python3 pqc_v4/security_params_check.py

# Fast full suite (all zero-dep Rust crates including Track U 6D-Kani & Track Z2 CT audit + Genus-3 + security params + Hybrid + 20 fast Lean files):
./verify_all.sh --fast

# Complete suite (compiles ALL 22 standalone Lean 4.36 files = 270 audited public theorems):
./verify_all.sh
```
