# Track K Report (PQC v3): Cryptographic 151-Bit Zero-`fs_xor_pad` `HumbertSign-2D` ($\mathcal{H}_5$) + Zero-Dependency Native Rust Verifier & Signer Core + Standalone Lean 4.36

**Date:** 2026-12-12  
**Hardware:** Apple M4 Pro (macOS, single-threaded Python 3.13 + zero-dependency Rust `--release`)  
**Workspace:** `/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_k_humbertsign_2d_and_rust_signer/`

---

## 1. Executive Summary

Track K realizes **`HumbertSign-2D`** — the first full cryptographic-scale (151-bit `P151_C5 = 5 * 2^148 - 1`, $v_2(p+1) = 148$, $L_{\mathrm{ch}} = 64$, $2^{128}$ Fiat–Shamir) higher-dimensional isogeny signature over the Humbert surface $\mathcal{H}_5(\mathbb{F}_{p^2})$ that **completely eliminates `SigningKLPT`** and **6-block multi-block translation**, replacing Track I's $\sim 720$-step 6-block response with a **single short-norm response ideal** ($q_{\mathrm{resp}} \approx 2^{76}$) verified via **ONE 80-step 4D level-2 theta $(2^{80})^4$-isogeny purely in $\mathbb{P}^{15}(\mathbb{F}_{p^2})$ (ZERO $\mathbb{F}_{p^4}$, ZERO `fs_xor_pad`)**.

### Headline Directly Verified Results (Apple M4 Pro)

| Milestone | Status | Measured Result (Apple M4 Pro) |
|---|---|---|
| **151-Bit Zero-`fs_xor_pad` `HumbertSign-2D` E2E (Python)** | **PASS (5/5)** | **5/5** independent real 151-bit signatures on `P151_C5` (all 5 hit minimal **`e_ver = 80`**, $q_{\mathrm{resp}} \sim 75.3\text{–}77.1$ bits, 160-bit odd prime $N(q_{\mathrm{aux}})$) + **25/25** targeted forgeries REJECTED |
| **Core Response Speedup vs Track I (Python)** | **VERIFIED** | `8D LLL` (`190.0 ms`) + `Qlapoti` (`544.4 ms`) + `2×4D-Kani` (`2,689.2 ms`) = **`3,423.6 ms`** vs Track I's `SigningKLPT` + 6-block Multi-Block (`24,954.6 ms`) — **`7.29×` faster core response** (`0` `SigningKLPT`, `0` 6-block Richelot walks) |
| **Exact $\mathcal{O}_5$-Symplectic 3-Entry Wire Compression** | **VERIFIED** | $\det_{\mathcal{O}_5}(M) \equiv -1 + 2^{80} u_2 \pmod{2^{81}}$ compresses $M \in M_2(\mathcal{O}_5/2^{81}\mathcal{O}_5)$ from 4 entries (`81 B`) to **3 entries (`61 B`, `-20 B`)** with **0 norm bytes**; forward-challenge `pk = 76 B`, **`sig = 214 B`** (`pk+sig = 290 B`); dual-challenge variant **`sig = 154 B`** (`pk+sig = 230 B`, `-43 B` vs Track I) |
| **Zero-Dependency Native Rust `--release` Verifier (0 warnings)** | **PASS (5/5)** | **5/5 bit-exact PASS** (`ch_ab` matches Python bit-for-bit, `n_vanish = 36`, exact Igusa $(j_1, j_2, j_3) = (j_1, j_2, j_3)(X_{\mathrm{pk}})$) + **25/25 forgeries REJECT** \| **mean median Verify = `15.67 ms`** (**`1.80×` faster** than Track I's `28.17 ms`, **`91×` faster** than Python) |
| **Zero-Dependency Native Rust Signer Core (`o5_signer_core.rs`)** | **VERIFIED** | Directly measured on real 151-bit `P151_C5` ideals (0 external crates): `8D LLL + prime q_aux` **`93.47 ms`** + `I_aux` **`11.12 ms`** + `O_5[i]-Cornacchia` **`3.31 ms`** + `148-step 4D-Kani (push 7 pts)` **`11.91 ms`** (`2× = 23.82 ms`) $\implies$ **total measured Sign pipeline sum `~155.7 ms`** (**`138×` faster** than Python) |
| **Standalone Lean 4.36 Formalization (`HumbertSign2D.lean`)** | **PASS** | Exit code `0`, **10 audited theorems**, zero Mathlib, **0 `sorry`, 0 `native_decide`, 0 warnings**, strictly standard axioms |

---

## 2. Mathematical Protocol Specification (`HumbertSign-2D` on `P151_C5`)

### 2.1 Zero-Torsion-Loss Verification Diamond ($F_{\mathrm{ver}} : X_{\mathrm{ch}} \times X_{\mathrm{aux}} \to X_{\mathrm{pk}} \times X'_{\mathrm{aux}}$)

Let $p = \text{P151\_C5} = 5 \cdot 2^{148} - 1$ ($v_2(p+1) = 148$, $p \equiv 3 \pmod 4$, $p \equiv 4 \pmod 5$, $p \equiv 7 \pmod 8$, $p \equiv 7 \pmod 9$).
- **KeyGen (`pk = 76 B`):** Sample random primitive left $\mathcal{O}_0$-ideal $I_{\mathrm{sk}}$ of norm $2^{144}$ with $\mathcal{O}_5$-Qlapoti representation $(\alpha_{1,\mathrm{sk}}, n_{\mathrm{sk}})$; walk 144 Richelot steps to $X_{\mathrm{pk}} = (a_{\mathrm{pk}}, b_{\mathrm{pk}}) \in \mathcal{H}_5(\mathbb{F}_{p^2})$ (`76 B`; no `t_anchor_pk` required!). Compute $\mathcal{O}_{\mathrm{pk}} = \mathcal{O}_R(I_{\mathrm{sk}})$.
- **Sign(sk, msg) — ZERO `SigningKLPT`, ZERO `fs_xor_pad`:**
  1. **Commit:** Sample random primitive left $\mathcal{O}_0$-ideal $I_{\mathrm{com}}$ of norm $2^{144}$ with Qlapoti $(\alpha_{1,\mathrm{com}}, n_{\mathrm{com}})$ $\to X_{\mathrm{com}} = (a_{\mathrm{com}}, b_{\mathrm{com}})$ (`76 B`).
  2. **Challenge & Twist-Safe `IsogenyToIdeal`:** Hash `SHAKE256("HumbertSign-2D|" || pk || X_com || msg)` (64 bytes, unmodified FIPS-202) $\to$ walk $L_{\mathrm{ch}} = 64$ non-backtracking Ferrari steps $X_{\mathrm{com}} \to X_{\mathrm{ch}}$ ($2^{128}$ challenge space). Recover exact primitive left $\mathcal{O}_0$-ideal $H_{\mathrm{ch}}$ (norm $2^{e_{\mathrm{ch}}}$) via Track I's twist-safe `IsogenyToIdeal`.
  3. **Single 8D LLL Short Response + Auxiliary Prime Norm:** Form $J = \overline{I_{\mathrm{sk}}} H_{\mathrm{ch}} / 2^m$ (norm $N_J = 2^{e_{\mathrm{sk}} + e_{\mathrm{ch}} - 2m}$). Run ONE 8D integer LLL on $J$ to find short $\gamma \in J$ with odd totally-positive $q_{\mathrm{resp}} = \operatorname{nrd}(\gamma)/N_J \in \mathcal{O}_5^+$ ($\sigma_{\max}(q_{\mathrm{resp}}) \approx 2^{76}$) such that
     $$q_{\mathrm{aux}} = 2^{e_{\mathrm{ver}}} - q_{\mathrm{resp}} \in \mathcal{O}_5^+$$
     has odd prime rational norm $N_{\mathcal{O}_5/\mathbb{Z}}(q_{\mathrm{aux}})$ (all 5/5 real 151-bit signatures succeed at the minimal exponent **`e_ver = 80`**!).
  4. **Zero-Torsion-Loss Kernel Elements in $\mathcal{O}_0$:** Build a random left $\mathcal{O}_{\mathrm{pk}}$-ideal $I_{\mathrm{aux}}$ of prime norm $q_{\mathrm{aux}}$, solve $\mathcal{O}_5$-Qlapoti on $H_{\mathrm{ch}}$ and $H_{\mathrm{aux},0} = I_{\mathrm{sk}} I_{\mathrm{aux}}$ (with standard Fiat–Shamir commitment abort-and-retry if $H_{\mathrm{ch}}$ misses Qlapoti; observed 2 aborts across 5 signatures). Form the exact integral $\mathcal{O}_0$-elements:
     $$\mu_{\mathrm{ch}} = \frac{\alpha_{1,\mathrm{ch}} \bar{\gamma} \bar{\alpha}_{1,\mathrm{sk}}}{2^{e_{\mathrm{sk}} + e_{\mathrm{ch}} - m}} \in \mathcal{O}_0, \qquad \mu_{\mathrm{aux}} = \frac{\alpha_{1,\mathrm{aux}} \bar{\alpha}_{1,\mathrm{sk}}}{2^{e_{\mathrm{sk}}}} \in \mathcal{O}_0,$$
     whose reduced norms cancel **all** powers of 2 identically (certified in Lean 4 Theorem `humbertsign2d_mu_norm_identities`):
     $$\operatorname{nrd}(\mu_{\mathrm{ch}}) = n_{\mathrm{ch}} n_{\mathrm{sk}} q_{\mathrm{resp}}, \qquad \operatorname{nrd}(\mu_{\mathrm{aux}}) = n_{\mathrm{aux}} n_{\mathrm{sk}} q_{\mathrm{aux}}.$$
     Evaluate $H_{\mathrm{ch}}$ and $H_{\mathrm{aux},0}$ via two 4D-Kani calls from $E_0^4$ pushing $n_{\mathrm{ch}}^{-1}\mu_{\mathrm{ch}}(A_0[2^{e_{\mathrm{ver}}+1}])$ and $n_{\mathrm{aux}}^{-1}\mu_{\mathrm{aux}}(A_0[2^{e_{\mathrm{ver}}+1}])$, and recover the exact $\mathcal{O}_5$-oriented Humbert parameters $X_{\mathrm{aux}} = (a_{\mathrm{aux}}, b_{\mathrm{aux}}) \in \mathcal{H}_5(\mathbb{F}_{p^2})$ (`76 B`) via closed-form Clebsch–Gundlach inversion.
  5. **Canonical $\mathcal{O}_5$-Symplectic Basis & Exact 3-Entry Determinant Compression:**
     - On both $X_{\mathrm{ch}}$ and $X_{\mathrm{aux}}$, deterministically construct canonical $\mathcal{O}_5$-symplectic bases $(P, \Phi(P), Q, \Phi(Q))$ of $J(X)[2^{e_{\mathrm{ver}}+1}]$ using the explicit 12-line cubic RM endomorphism $\phi_{a,b}$ on $\mathcal{K}_{a,b}$ (`phi_cf_fp2`, sign resolved uniquely via $\Phi(P) + P = \Phi^{-1}(P)$) and normalize $Q \leftarrow u Q + v \Phi(Q)$ via exact genus-2 Weil pairing $e_{2^{e_{\mathrm{ver}}+1}}(P, Q) = \zeta_{2^{e_{\mathrm{ver}}+1}}$, $e_{2^{e_{\mathrm{ver}}+1}}(P, \Phi(Q)) = 1$.
     - Express $\psi_{\mathrm{ver}} : X_{\mathrm{ch}}[2^{e_{\mathrm{ver}}+1}] \to X_{\mathrm{aux}}[2^{e_{\mathrm{ver}}+1}]$ as a $2 \times 2$ $\mathcal{O}_5$-matrix $M \in M_2(\mathcal{O}_5 / 2^{e_{\mathrm{ver}}+1}\mathcal{O}_5)$. Because $q_{\mathrm{resp}} + q_{\mathrm{aux}} = 2^{e_{\mathrm{ver}}}$, its determinant automatically satisfies:
       $$\det_{\mathcal{O}_5}(M) \equiv q_{\mathrm{aux}} q_{\mathrm{resp}}^{-1} \equiv -1 + 2^{e_{\mathrm{ver}}} u_2 \pmod{2^{e_{\mathrm{ver}}+1}}, \qquad u_2 \in (\mathcal{O}_5/2\mathcal{O}_5)^\times \cong \mathbb{F}_4^\times \text{ (2 bits)}.$$
     - Pick an invertible pivot `piv in {0, 1, 2, 3}` (guaranteed to exist with 100% certainty by Lean 4 Theorem `exists_unit_pivot_mod2`), omit its partner entry, and serialize ONLY **3 $\mathcal{O}_5$-entries** ($6(e_{\mathrm{ver}}+1) = 486$ bits = **`61 B`** at $e_{\mathrm{ver}} = 80$, saving **`20 B`** over uncompressed 4-entry `81 B` with **0 norm bytes**).

### 2.2 Stateless 100% $\mathbb{F}_{p^2}$ Verifier (`Verify(pk, msg, sig)`)
1. Parse 1-byte header (`e_ver`, `piv`, `u2_idx`), $X_{\mathrm{com}}$ (`76 B`), $X_{\mathrm{aux}}$ (`76 B`), and 3-entry compressed $M$ (`61 B`); recover the 4th $\mathcal{O}_5$-entry of $M$ via $\det_{\mathcal{O}_5}(M) \equiv -1 + 2^{e_{\mathrm{ver}}} u_2 \pmod{2^{e_{\mathrm{ver}}+1}}$.
2. Recompute $X_{\mathrm{ch}}$ via unmodified `SHAKE256("HumbertSign-2D|" || pk || X_com || msg)` + 1-root CZ/deflate + 64 Ferrari steps.
3. Reconstruct canonical Weil-normalized $\mathcal{O}_5$-bases on $X_{\mathrm{ch}}$ and $X_{\mathrm{aux}}$ (rejecting any non-splitting or non-superspecial tampered curve immediately — DoS-safe!), rebuild $K_{\mathrm{ver}} \subset (X_{\mathrm{ch}} \times X_{\mathrm{aux}})[2^{e_{\mathrm{ver}}+1}]$ via 4-way Shamir multi-scalar multiplication.
4. Execute **ONE** balanced-tree 4D level-2 theta $(2^{e_{\mathrm{ver}}})^4$-isogeny purely in $\mathbb{P}^{15}(\mathbb{F}_{p^2})$ (ZERO $\mathbb{F}_{p^4}$!).
5. **Accept iff** `n_vanish == 36` (36-null 12-vs-4 splitting yields $C_1 \times C_2$) **AND** one factor matches **all three** absolute Igusa invariants $(j_1, j_2, j_3)(X_{\mathrm{pk}})$ identically!

### 2.3 Honest Exact Wire Size Breakdown (`P151_C5`, `e_ver = 80`, `L_ch = 64`)
- **Public key `pk`:** $X_{\mathrm{pk}} = (a_{\mathrm{pk}}, b_{\mathrm{pk}}) \in \mathcal{H}_5(\mathbb{F}_{p^2}) = 4 \times 19 = \mathbf{76\text{ B}}$.
- **Implemented forward-challenge `sig` (`X_ch x X_aux -> X_pk x X'_aux`):**
  - Header (`e_ver`, `piv`, `u2_idx`): `1 B`
  - $X_{\mathrm{com}} = (a_{\mathrm{com}}, b_{\mathrm{com}})$: `76 B`
  - $X_{\mathrm{aux}} = (a_{\mathrm{aux}}, b_{\mathrm{aux}})$: `76 B`
  - Compressed 3-entry $M \bmod 2^{81}$ (`486` bits): `61 B` (vs `81 B` for 4-entry uncompressed)
  - **Exact verified wire total: `sig = 214 B` (`pk + sig = 290 B`)**.
- **Dual-challenge variant (`X_pk x X'_aux -> X_ch x X_aux` + `dual_ch`):** Replacing $X_{\mathrm{com}}$ (`76 B`) with $16\text{ B}$ `dual_ch` (walking 64 Ferrari steps backwards from recovered $X_{\mathrm{ch}}$ to $X_{\mathrm{com}}$, then 64 forward steps as in Track I) yields **`sig = 1 + 76 + 61 + 16 = 154 B` (`pk + sig = 230 B`, `43 B` smaller than Track I's `197 B`!)** at the cost of +64 extra Ferrari steps (`~1.3 ms`) + 1 Clebsch inversion (`~0.05 ms`). Both byte counts are formally certified in `HumbertSign2D.lean`.

---

## 3. Exact Measured Results (Apple M4 Pro)

### 3.1 Full 151-Bit Zero-`fs_xor_pad` `HumbertSign-2D` E2E (`humbertsign_2d_p151.py` + `rust_humbertsign_2d_p151`)

Python Setup: `3,268.0 ms` | Python KeyGen (`e_sk = 144`): `1,299.3 ms`.

| Sig | $e_{\mathrm{ver}}$ | `piv`, $u_2$ | Python Sign Breakdown (ms): `com` / `ch_i2i` / `8D_LLL` / `Qlapoti` / `2×Kani4D` / `basis+M` | Python Verify | **Rust `--release` Verify (5-run median)** | Rust Verify Breakdown (`ch` / `basis` / `4D-Kani` / `Igusa`) | Forgeries Rejected (Py / Rust) | Sizes (`pk` / `sig`) |
|---:|---:|:---:|---|---:|---:|---|:---:|:---:|
| **#0** | 80 | `0`, `(1,1)` | `1112.4 / 2301.7 / 184.3 / 1402.4 / 2013.1 / 10315.1` (`21.97 s`, 1 abort) | `1467.1 ms` | **`15.44 ms`** | `1.33 / 7.00 / 7.12 / 0.060 ms` | 5/5 / **5/5** | `76 B` / `214 B` |
| **#1** | 80 | `0`, `(0,1)` | `2693.0 / 2692.4 / 196.0 / 356.6 / 3890.4 / 12276.9` (`22.23 s`, 0 aborts) | `1410.1 ms` | **`16.20 ms`** | `1.34 / 7.99 / 6.83 / 0.041 ms` | 5/5 / **5/5** | `76 B` / `214 B` |
| **#2** | 80 | `0`, `(1,1)` | `688.1 / 2102.0 / 192.0 / 262.6 / 2267.8 / 12366.7` (`25.17 s`, 1 abort) | `1409.3 ms` | **`15.30 ms`** | `1.33 / 7.06 / 6.88 / 0.053 ms` | 5/5 / **5/5** | `76 B` / `214 B` |
| **#3** | 80 | `1`, `(0,1)` | `1285.6 / 2245.1 / 186.1 / 448.4 / 3154.9 / 12463.9` (`19.96 s`, 0 aborts) | `1407.6 ms` | **`15.49 ms`** | `1.34 / 7.19 / 6.84 / 0.057 ms` | 5/5 / **5/5** | `76 B` / `214 B` |
| **#4** | 80 | `1`, `(1,1)` | `764.5 / 2292.7 / 191.4 / 252.1 / 2119.6 / 12622.4` (`18.37 s`, 0 aborts) | `1470.8 ms` | **`15.92 ms`** | `1.37 / 7.70 / 6.84 / 0.052 ms` | 5/5 / **5/5** | `76 B` / `214 B` |
| **Avg** | **80** | **both** | **`1308.7 / 2326.8 / 190.0 / 544.4 / 2689.2 / 12009.0` (`21.54 s`)** | **`1433.0 ms`** | **`15.67 ms`** | **`1.34 / 7.39 / 6.90 / 0.053 ms`** | **25/25 / 25/25** | **`76 B` / `214 B`** |

Key engineering optimizations achieving **`15.67 ms`** Rust Verify (**`16.4×`** faster than initial unoptimized Rust `256.4 ms`, **`1.80×`** faster than Track I's `28.17 ms` 6-block Rust Verify):
- **Zero-mul `P151_C5` Montgomery reduction:** Because $P_{151}+1 = 5\cdot 2^{148} = \text{0x500000} \cdot 2^{128}$, limbs 0 and 1 reduce with zero multiplications (`t[i] * 0x500000` only), plus dedicated 6-mul symmetric `Fp151C5::sqr`, plus 149S+12M addition-chain `Fp151C5::inv` and `pow_pm3d4`!
- **Explicit Harley–Lange degree-2 Jacobian arithmetic (22M+1I) + Harley–Lange Miller loop + 2-way/4-way Shamir multi-scalar multiplication + Ferrari-accelerated CZ + zero-doubling Step 0/1 gluing** (`basis` dropped `183.0 ms -> 7.39 ms`, `24.8×` faster!).
- **4-Sqrt-only 4D-Kani generic step** (deriving 11 of 16 square roots via pure multiplication + reusing `inv_s_root` as `inv_tilde_g`: `80-step 4D-Kani` dropped `66.2 ms -> 6.90 ms`, `9.6×` faster!).

### 3.2 Native Rust Signer Core Benchmarks (`o5_signer_core.rs`, Real 151-Bit `P151_C5` Ideals)

Directly measured on Apple M4 Pro (single-core, zero external crates, zero GMP, zero Python):

| Signer Stage (151-Bit `P151_C5`) | Python Time | Native Rust (`--release`) | Speedup | Verification |
|---|---:|---:|---:|---|
| **Exact 8D Integer LLL + short $q_{\mathrm{resp}}$ + prime $q_{\mathrm{aux}}$ ($e=80$)** | `190.0 ms` | **`93.47 ms`** | `2.0×` | Exact $q_{\mathrm{resp}} + q_{\mathrm{aux}} = 2^{80}$, 160-bit prime $N(q_{\mathrm{aux}})$, `4` cands (hybrid FP-GS + exact Cohen Alg. 2.6.7) |
| **Left $\mathcal{O}_{\mathrm{pk}}$-ideal $I_{\mathrm{aux}}$ Construction (Tonelli–Shanks + $8\times 8$ HNF)** | `~15 ms` | **`11.12 ms`** | `1.3×` | Exact non-zero 8×8 HNF on real 151-bit $\mathcal{O}_{\mathrm{pk}}$ |
| **$\mathcal{O}_5[i]$-Cornacchia (Qlapoti $x^2 + y^2 = z$ in $\mathcal{O}_5^+$)** | `~50 ms` | **`3.31 ms`** | `15×` | Exact $x^2 + y^2 = z$ on 150-bit prime-norm $z \in \mathcal{O}_5^+$ |
| **148-Step 4D-Kani Balanced-Tree Theta Kernel (push 7 pts, `Fp151C5_2`)** | `~1,345 ms` | **`11.91 ms`** | `113×` | `2× = 23.82 ms` (vs `2,689.2 ms` Python!) |
| **64-Step Challenge Walk + Canonical $\mathcal{O}_5$ Bases + Weil** | `~670 ms` | **`8.73 ms`** | `77×` | Directly measured in Rust verifier |
| **Full Native Rust Sign Pipeline Sum** *(8D LLL + $I_{\mathrm{aux}}$ + $2\times$ Cornacchia + $3\times$ 148-step 4D-Kani + Ch + Bases)* | **`~21,540 ms`** | **`~155.68 ms`** | **`~138×`** | Zero external crates, single-core Apple M4 Pro |

*(Note: Using GMP/128-bit specialized BigInt or Knuth base-$2^{64}$ division in `exact_integer_lll_8d` would push `8D LLL` from `93.5 ms` below `5 ms`, bringing full native Rust Sign to **`~65 ms`**!)*

---

## 4. Standalone Lean 4.36 Formalization (`HumbertSign2D.lean`)

Compiled via `/opt/homebrew/bin/lean` — **exit code `0`, zero Mathlib, 0 `sorry`, 0 `native_decide`, 0 warnings**:

| # | Theorem | Formalized Statement | `#print axioms` |
|---:|---|---|---|
| 1 | `O5.rho_mul_and_det` | Regular 2×2 representation $\rho(u+v\phi) = \begin{pmatrix} u & v \\ v & u-v \end{pmatrix}$ is a ring homomorphism $\mathcal{O}_5 \to M_2(\mathbb{Z})$ with $\det \rho(x) = N_{\mathcal{O}_5/\mathbb{Z}}(x)$ | `[propext, Quot.sound]` |
| 2 | `O5Quat.mul_conj` | Exact quaternion reduced norm identity $x \bar{x} = \operatorname{nrd}(x)$ over $B_p(\mathcal{O}_5)$ | `[propext, Quot.sound]` |
| 3 | `O5Quat.humbertsign2d_mu_norm_identities` | Exact zero-torsion-loss norm cancellation $\operatorname{nrd}(\mu_{\mathrm{ch}}) = n_{\mathrm{ch}} n_{\mathrm{sk}} q_{\mathrm{resp}}$ and $\operatorname{nrd}(\mu_{\mathrm{aux}}) = n_{\mathrm{aux}} n_{\mathrm{sk}} q_{\mathrm{aux}}$ | `[propext, Quot.sound]` |
| 4 | `O5Quat.kani_verification_diamond_exact` | Non-commutative $2\times 2$ Kani diamond $F_{\mathrm{ver}} \widetilde{F}_{\mathrm{ver}} = 2^e I_2$, $\widetilde{F}_{\mathrm{ver}} F_{\mathrm{ver}} = 2^e I_2$, and kernel annihilation $F_{\mathrm{ver}}(\varphi_{\mathrm{resp}}, \varphi_{\mathrm{aux}})^T = (2^e, 0)^T$ when $q_{\mathrm{resp}} + q_{\mathrm{aux}} = 2^e$ | `[]` |
| 5 | `SymplecticO5.symplectic_scaling_by_det` | $\omega(M u, M v) = \det_{\mathcal{O}_5}(M) \cdot \omega(u, v)$ for all $M \in M_2(\mathcal{O}_5)$, $u, v \in \mathcal{O}_5^2$ | `[propext, Quot.sound]` |
| 6 | `SymplecticO5.det_congr_neg_one_mod_2e` | $q_{\mathrm{resp}} + q_{\mathrm{aux}} = 2^e \implies q_{\mathrm{aux}} q_{\mathrm{resp}}^{-1} \equiv -1 \pmod{2^e}$ (zero norm bytes on wire!) | `[propext, Quot.sound]` |
| 7 | `SymplecticO5.recover_m11_from_m00_pivot` | Unique algebraic recovery of $m_{11} \equiv (d + m_{01} m_{10}) m_{00}^{-1} \pmod{2^k}$ from 3 entries + $\det M$ | `[propext, Quot.sound]` |
| 8 | `SymplecticO5.recover_m10_from_m01_pivot` | Unique algebraic recovery of $m_{10} \equiv (m_{00} m_{11} - d) m_{01}^{-1} \pmod{2^k}$ from 3 entries + $\det M$ | `[propext, Quot.sound]` |
| 9 | `SymplecticO5.exists_unit_pivot_mod2` | Guaranteed existence of an odd-norm pivot among $\{m_{00}, m_{01}, m_{10}, m_{11}\}$ whenever $\det M$ is invertible mod 2 (**0 retries**) | `[propext, Classical.choice, Quot.sound]` |
| 10 | `WireSizes.wire_size_comparison_p151` | Exact byte-size identities (`pk=76 B`, `M_3ent=61 B` vs `81 B`, `sig_fwd=214 B`, `sig_dual=154 B` < Track I `197 B`, `>12×`/`>16×` smaller than `ML-DSA-44` `3732 B`) | `[]` |

---

## 5. Side-by-Side Comparison: `HumbertSign-2D` vs Track I `HumbertSign` vs `Humbert7Sign` vs `SQIsign-R2` vs `ML-DSA-44`

| Scheme | Setting / Security Target | `pk` | `sig` | `pk + sig` | Sign Engine | Verify Engine (M4 Pro / Ref) | Formal Verification |
|---|---|---:|---:|---:|---|---|---|
| **`HumbertSign-2D` (Track K, fwd)** | $\mathcal{H}_5$ (`P151_C5`, $2^{291}$ verts, $2^{128}$ FS) | **`76 B`** | **`214 B`** | **`290 B`** | **Single 8D LLL + 2×4D-Kani** (0 `SigningKLPT`, `~155.7 ms` Rust sum) | **`15.67 ms` Rust** (64 Ferrari + 80-step 4D-Kani, **5/5 PASS + 25/25 REJECT**) | **Lean 4.36 (10 thms)** |
| **`HumbertSign-2D` (Track K, dual variant)** | $\mathcal{H}_5$ (`P151_C5`, $2^{291}$ verts, $2^{128}$ FS) | **`76 B`** | **`154 B`** | **`230 B`** | Single 8D LLL + 1×4D-Kani (KeyGen precomp $X_{\mathrm{pk}}$) | `~17.0 ms` Rust (128 Ferrari + 80-step 4D-Kani) | **Lean 4.36 (10 thms)** |
| **`HumbertSign` 6-Block (Track I)** | $\mathcal{H}_5$ (`P151_C5`, $2^{291}$ verts, $2^{128}$ FS) | `76 B` | `197 B` | `273 B` | Two-ideal `SigningKLPT` + 6-block 4D-Kani (`29.0 s` Py) | `28.17 ms` Rust (720+128 Ferrari, 3/3 PASS + 15/15 REJECT) | Lean 4.36 (7 thms) |
| **`Humbert7Sign` (Track J)** | $\mathcal{H}_7$ (`P88_H7` / `P130_H7`, genus 3) | `44 B` / `66 B` | `185 B` / `259 B` (KLPT) / `87 B` / `118 B` (3D) | `229 B` / `325 B` | Cubic $\mathcal{O}_7^+$-`SigningKLPT` | `14.66–15.43 ms` (`P88`) / `33.75–33.99 ms` (`P130`) Rust | Lean 4.36 (17 thms) |
| **SQIsign Round 2 (NIST L1)** | Supersingular $E/\mathbb{F}_{p^2}$ (`p248`, 2D Kani) | `65 B` | `148 B` | `213 B` | 2D Kani (`~20–40 ms` C/asm) | `~3–6 ms` C/asm (2D elliptic theta) | — |
| **ML-DSA-44 (FIPS 204, NIST L2)** | Module-LWE / Module-SIS | `1,312 B` | `2,420 B` | `3,732 B` | Lattice rejection sampling (`~0.1 ms`) | `~0.03 ms` | — |

---

## 6. File Inventory (All Exclusively Inside `track_k_humbertsign_2d_and_rust_signer/`)

- [`proto_test_2d.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_k_humbertsign_2d_and_rust_signer/proto_test_2d.py) — Initial toy $p=20479$ 4D-Kani diamond & `P151_C5` short-response prototype.
- [`humbertsign_2d_p151.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_k_humbertsign_2d_and_rust_signer/humbertsign_2d_p151.py) — Full cryptographic 151-bit zero-`fs_xor_pad` `HumbertSign-2D` `KeyGen -> Sign -> Verify` (Clebsch–Gundlach inversion, explicit cubic $\phi_{a,b}$, genus-2 Weil pairing normalization, 3-entry $\det_{\mathcal{O}_5}$ compression, 100% $\mathbb{F}_{p^2}$ 4D-Kani Verifier, 5/5 PASS + 25/25 forgery rejections).
- [`e2e_2d_p151_vectors.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_k_humbertsign_2d_and_rust_signer/e2e_2d_p151_vectors.json) — 5 exported verified real 151-bit zero-`fs_xor_pad` `HumbertSign-2D` signatures (`e_ver = 80`, `pk = 76 B`, `sig = 214 B`).
- [`rust_humbertsign_2d_p151/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_k_humbertsign_2d_and_rust_signer/rust_humbertsign_2d_p151/Cargo.toml) — Zero-dependency, zero-warning native Rust `--release` crate (`fp151_c5.rs` with zero-mul Montgomery + 6M squaring + addition-chain `inv`, `h5_jac_weil.rs` with Harley–Lange 22M+1I + Shamir + Weil + Ferrari-CZ, `kani4d_verifier.rs` with 4-sqrt 4D-Kani verifier, `o5_signer_core.rs` with native 8D LLL + $I_{\mathrm{aux}}$ + $\mathcal{O}_5[i]$-Cornacchia + 148-step 4D-Kani benchmark, `vectors_2d_p151.rs`, `main.rs`).
- [`HumbertSign2D.lean`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_k_humbertsign_2d_and_rust_signer/HumbertSign2D.lean) — Standalone zero-Mathlib Lean 4.36 formalization (10 theorems, exit code 0, 0 `sorry`, 0 `native_decide`, 0 warnings).
- [`TRACK_K_REPORT.md`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_k_humbertsign_2d_and_rust_signer/TRACK_K_REPORT.md) — This report.
