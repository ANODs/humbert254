# Real-Multiplication Isogenies on $\mathcal{H}_5$ & $\mathcal{H}_7$, Constant-Time Genus-2 RM Arithmetic, and Standalone Lean 4.36 Verification

**Author:** Timofei Timoshkin (`timoshkin.timofey@gmail.com`)  
**Repository:** https://github.com/ANODs/humbert254  
**Post-Quantum Comparison & QR Demo (`pqc2027/`):** https://anods.github.io/humbert254/pqc2027/  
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

2. **Cryptanalytic Security Analysis & Proven Post-Wesolowski (`ePrint 2026/1486`) Scaling (`pqc_v5/track_r_wesolowski_higher_dim/`):**  
   Read [`SECURITY_ANALYSIS.md`](./SECURITY_ANALYSIS.md) and [`pqc_v5/track_r_wesolowski_higher_dim/TRACK_R_REPORT.md`](./pqc_v5/track_r_wesolowski_higher_dim/TRACK_R_REPORT.md).  
   Track R proves (and empirically verifies across **62 split & inert primes** plus 15 Tier-A Lean 4.36 theorems in `WesolowskiHigherDimBounds.lean`) that generalizing **Wesolowski's July 2026 $p^{1/3+o(1)}$ Frobenius-isogeny algorithm (IACR ePrint 2026/1486)** to higher-dimensional RM graphs yields **$p^{g/3+o(1)} = |V_g|^{1/3+o(1)}$ classically** and **$p^{2g/9+o(1)}$ quantumly (Tani–Wesolowski + QRAM)** across both split and inert primes (partial Frobenius strictly loses at $\alpha(g,k) = (2g-k)/3$; inert $\mathcal{H}_5$ restores $p^{2/3+o(1)}$ via $w_p = \tau_{\mathrm{mod}} \circ \mathrm{Frob}_p$).
   - **Consequence:** `P136_C115` (`207 B`) is classically broken to $2^{90.7+o(1)} < 2^{128}$ and **retired as a historical benchmark**.
   - **Working Post-Wesolowski Pure Safe Rust Prototypes (`HumbertSign-2D v3`, `#![forbid(unsafe_code)]`, `pqc_v5/track_t_humbertsign2d_v3_p200_p251/`):**
     - **`P208_C3 = 3·2^{206} - 1` (`c = 3`):** **`pk + sig = 306 B`** (`104 + 202 B` — smaller than `SQIsign-384`'s `~320 B`), Cl-Wes **`2^{138.4+o(1)}`**, Grover-CS **`2^{102.1}`**, Q-Tani–Wes `2^{92.3}`, `Verify = 12.01 ms` Warm / `15.10 ms` Cold, `Sign Full = 241.5 ms` (`175.4 ms` online), native watch-only `Humbert-HD` `derive_pk = 3.4 ms`.
     - **`P251_C5 = 5·2^{248} - 1` (`c = 5`, exact `SQIsign-NIST-R2` Level-1 prime):** **`pk + sig = 371 B`** (`128 + 243 B`, `10.1×` smaller than `ML-DSA-44`), Cl-Wes **`2^{166.9+o(1)}`**, Grover-CS **`2^{123.5}`**, Q-Tani–Wes **`2^{111.3}`**, `Verify = 15.25 ms` Warm / `18.84 ms` Cold, `Sign Full = 387–403 ms` (`319.7 ms` online), `Humbert-HD` `derive_pk = 4.0 ms`.
   - **Deployment status:** No novel isogeny signature here is recommended for standalone production without independent external cryptanalysis, a formal ZK proof (fixing the internal `Tr(q_resp)` variance noted in Track T), and full constant-time signer hardening. Strong-Nesting hybrid `ML-DSA-44 + HumbertSign` reduces unforgeability to FIPS 204 `ML-DSA-44`.

3. **Stratified Lean 4.36 Audit (What Lean Proves — and Does Not Prove):**  
   Read [`LEAN_VERIFICATION_GUIDE.md`](./LEAN_VERIFICATION_GUIDE.md).  
   Canonical audited total across **20 standalone Lean 4.36 files** (`14,659` lines, zero Mathlib, `0 sorry`, `0 native_decide`, `0 warnings`): **244 public `theorem` declarations** (`244` `#print axioms` checks), stratified honestly into:
   - **Tier A (13 files, 10,127 lines, 152 theorems):** Non-trivial algebraic/geometric identities (including Track R's `WesolowskiHigherDimBounds.lean` [15] and Track S's `H7SchemeIdeal.lean` [6], plus `Phi7QuarticRM.lean`, `H7Level2ThetaLocus.lean`, `Genus3CubicRMIsogeny.lean`, `H5KummerPushforward.lean`, `H5Kani4DMultiBlock.lean`, `Genus3O7BridgeAndPQWallet.lean`, etc.).
   - **Tier B (6 files, 3,308 lines, 79 theorems):** Protocol parameter, Brahmagupta-$\mathcal{O}_5$/$\mathcal{O}_7^+$ norm, and encoding consistency lemmas.
   - **Tier C (1 file, 1,224 lines, 13 theorems):** `lean/DLPBarriers.lean` — finite algebraic degree/symmetry checks on specific polynomial identities (**not** asymptotic hardness or lower-bound proofs for general ECDLP).

---

## Summary of Technical Components

### 1. Genus-3 Cubic RM on $\mathcal{H}_7 \subset \mathbb{P}^7$ (`higher_genus_rm/`, `pqc_v2/track_b_*`, `pqc_v3/track_f_*`, `track_g_*`, `track_j_*`, `pqc_v4/track_o_*`)
- **Explicit Cubic RM $\phi_7$ (`higher_genus_rm/Phi7QuarticRM.lean`, `genus3_highlight/`):** Explicit endomorphism with minimal polynomial $x^3 + x^2 - 2x - 1 = 0$ on smooth plane quartics $Q_{E,T}$, with superspecial seed verification ($\#Q(\mathbb{F}_{29^2}) = 1016$, Hasse–Weil maximal).
- **Symplectic $135 \to 9$ Collapse & Degree-10 Defining Ideal (`pqc_v2/track_b_*`, `pqc_v3/track_f_*`):** $\mathbb{F}_8$-symplectic stability collapses 135 general $(2,2,2)$-kernels to $9 = |\mathbb{P}^1(\mathbb{F}_8)|$ (`3` bits/step) with bijection $\Theta_{\mathrm{even}} \leftrightarrow \binom{\mathbb{P}^1(\mathbb{F}_8)}{2}$. Minimal defining degree $d = 10$ ideal $I_{10}(\mathcal{H}_7) \subset \mathbb{P}^7$ (below Coble's $d=16$ for $\mathcal{A}_3$) generated over $\mathbb{Z}$ by a single 49-term $C_7$-invariant polynomial $P_0(u)$ (coefficients $\{+1, \pm 2, +6\}$, residual `3.19e-59`, Jacobian rank `4`, `9/9` valid vs `0/56` invalid mod an 88-bit prime).
- **Cubic $\mathcal{O}_7^+$-KLPT & Orthogonal $\mathcal{O}_7^+$-`IdealToIsogeny` Bridge (`pqc_v3/track_g_*`, `pqc_v4/track_o_*`):** Proved $h(\mathcal{O}_7^+[i]) = 1$, Zero-Unit-Obstruction $(\mathcal{O}_7^+)^* = (\mathcal{O}_7^*)^2$, Voronoi deep hole $R_3^2 = 53/28$, `70/70` Cubic-KLPT solves; orthogonal Cholesky conjugation $\Phi_7^{\mathrm{orth}} = U_{\mathrm{chol}} A_\alpha U_{\mathrm{chol}}^{-1}$ yields `7/7` split+inert genus-3 collisions on $E_0^3$. Zero-dependency `[u64; 2]` Rust crate `rust_o7_bridge` (Apple M4 Pro): `22.4 µs/step` WHT-16 (`1.92 ms` 86-step hash, `2.28 ms` 68-step `IdealToIsogeny`).
- **Open problems:** Cryptanalysis of codimension-1 loci and Wesolowski 2026/1486 on $\mathcal{H}_7$ (see `SECURITY_ANALYSIS.md`), plus 6D-Kani in $\mathbb{P}^{63}$ for cryptographic-scale general-norm `Humbert7Sign`.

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
1. **Standalone Genus-3 Paper (18 pages, ANTS / Math. Comp. style, Track S):** [`paper/Genus3_H7_ANTS_Standalone.pdf`](./paper/Genus3_H7_ANTS_Standalone.pdf) — *Explicit Cubic Real Multiplication on Genus-3 Smooth Plane Quartics, Degree-10 Level-2 Theta Equations of $\mathcal{H}_7$, and $\mathcal{O}_7^+$-Isogeny Walks* (includes exact representation theory $I_{10}(\mathcal{H}_7) \cong S^2(\mathbb{C}^8) \otimes V_2$, LCI rank-4 proof, 7 Galois 3-planes on $E^3$, and zero extraneous 3D components in $V(I_{10})$).
2. **Paper 1 (`Humbert254` classical ECC + RM tower):** [`paper/main.pdf`](./paper/main.pdf)
3. **Paper 2 (`HumbertSign` on $\mathcal{H}_5$):** [`paper/HumbertSign_Standalone_Paper.pdf`](./paper/HumbertSign_Standalone_Paper.pdf)
4. **Paper 3 (Genus-3 Cubic RM on $\mathcal{H}_7$):** [`paper/Genus3_H7_CubicRM_Isogenies_Paper.pdf`](./paper/Genus3_H7_CubicRM_Isogenies_Paper.pdf)
5. **Paper 4 ($\mathcal{H}_7$ Degree-10 Equations, Cubic-KLPT & Hybrid PQC):** [`paper/H7_Degree10_Equations_CubicKLPT_Paper.pdf`](./paper/H7_Degree10_Equations_CubicKLPT_Paper.pdf)
6. **Paper 5 (151-Bit Zero-Pad `HumbertSign` & `Humbert7Sign`):** [`paper/HumbertSign151_and_Humbert7Sign_Paper5.pdf`](./paper/HumbertSign151_and_Humbert7Sign_Paper5.pdf)

---

## Reproducible Verification

```bash
# 0.3-second standalone check of our strongest verifiable math (Genus-3 phi_7 & H_7 deg-10):
python3 genus3_highlight/verify_genus3_math.py

# Cryptanalytic parameter verification (Wesolowski ePrint 2026/1486, P136 / P251_C5 / P388_C33):
python3 pqc_v4/security_params_check.py

# Fast full suite (all 13 zero-dep Rust crates + Genus-3 + security params + Hybrid + 18 fast Lean files):
./verify_all.sh --fast

# Complete suite (compiles ALL 20 standalone Lean 4.36 files = 244 audited public theorems):
./verify_all.sh
```
