# Humbert254 PQC Isogeny Engineering Upgrade & Lean 4.36 Formalization Report

All deliverables are cleanly isolated inside `/Users/tim/Documents/GitHub/BTC/research/humbert254/pqc_isogenies/`:
- `rust_pqc_h5/` — Zero-dependency Rust crate with Ferrari's closed-form quartic solver, closed-form dual backtracking root $t_{\text{back}}(a, b, t)$, Frobenius-factored $\mathbb{F}_{p^2}$ `sqrt`/`cbrt`, and the 407–412 ns $(5,5)$-isogeny $\psi_5 = \sqrt{5}$.
- `H5RichelotPQC.lean` — Standalone, zero-Mathlib Lean 4.36 formalization (790 lines, 0 `sorry`, 0 `native_decide`, 0 warnings, standard axioms only).

---

## 1. Objective 1: Ferrari's Quartic Solver Upgrade for `rust_pqc_h5` (**266× Speedup**)

### Key Mathematical & Algorithmic Innovations
1. **Closed-form dual backtracking root $t_{\text{back}}(a, b, t)$ (zero extra inversions):**
   For a $\phi$-stable Richelot $(2,2)$-isogeny $(a, b) \xrightarrow{t} (a', b')$, the dual $(2,2)$-isogeny from $X_{a', b'}$ back to $X_{a, b}$ corresponds to an exact rational function of $(a, b, t)$:
   $$t_{\text{back}}(a, b, t) = \frac{256 \, h_6(a, b, t) \cdot n_{\text{back}}(a, b, t)}{h_5(a, b, t)^2},$$
   where $n_{\text{back}}(a, b, t)$ is a 19-term integer polynomial of degree 4 in $t$ reusing all $(a, b)$-monomials already computed in `t2_step_ssp`, plus `r = h6 / h5` and `inv_h5`:
   $$\begin{aligned}
   n_{\text{back}}(a, b, t) &= (-4a - b) t^4 + (8a + 2b) t^3 + (80a^2 + 104ab - 4b) t^2 \\
   &\quad + (1140a^3 + 432a^2 b - 132a^2 - 888ab - 128b^2 + 16b) t \\
   &\quad + (960a^3 + 1920a^2 b + 320a^2 - 1024ab - 1600b^2 - 256b).
   \end{aligned}$$
   Thus `t2_step_with_backtrack_ssp(a, b, t) -> Option<(a', b', t_back)>` delivers the exact backtracking root for the next step at **0 extra inversions** (only 4 Horner muls + 2 muls overhead).

2. **Inversion-free $\mathbb{F}_{p^2}$ `sqrt` and Frobenius-factored `cbrt` for $p = 2^{128} - 237$:**
   - Since $p \equiv 3 \pmod 4$, $\mathbb{F}_{p^2} = \mathbb{F}_p[i]/(i^2 + 1)$. Using the single addition chain `pow_pm3_div4` for $(p-3)/4 = ((2^{120}-1)\cdot 16 + 1)\cdot 4$ (125S + 9M in $\mathbb{F}_p$), `Fp2S::sqrt` computes $\sqrt{c_0 + c_1 i}$ in **exactly 2 $\mathbb{F}_p$ exponentiations and 0 inversions** (**1.76–1.81 µs**).
   - Since $p \equiv 10 \pmod{27}$, we have $v_3(p - 1) = 2$ and $v_3(p + 1) = 0$, so $v_3(p^2 - 1) = 2$ and $\mu_9 \subset \mathbb{F}_p^\times$. Using the exact Frobenius factorization:
     $$\frac{p^2 + 8}{27} = d_1(p + 1) + d_2, \qquad d_1 = \frac{p - 10}{27}, \qquad d_2 = \frac{p + 2}{3},$$
     we compute $z^{(p^2+8)/27} = N(z)^{d_1} \cdot z^{d_2}$ via a 36-bit repeating-block chain for $d_1$ in $\mathbb{F}_p$ and a 126S + 10M chain for $d_2 = \text{0x5555...5507}$ in $\mathbb{F}_{p^2}$, followed by a constant-size 3-way lookup in $\{1, \eta, \eta^{-1}\} \subset \mu_9 \subset \mathbb{F}_p^\times$ — **0 inversions, 0 Tonelli–Shanks loops** (**2.43–2.60 µs**).
   - Because $\omega \in \mathbb{F}_p \subset \mathbb{F}_{p^2}$ and all 4 non-backtracking roots of $Q_4(t) = R_5(t)/(t - t_{\text{back}})$ lie in $\mathbb{F}_{p^2}$, Cardano's resolvent cubic has **zero casus irreducibilis** in $\mathbb{F}_{p^2}$ (both $\Delta_3$ and $-q_c/2 + \sqrt{\Delta_3}$ are guaranteed to be a square and a cube in $\mathbb{F}_{p^2}$ respectively). Biquadratic ($Q = 0$), $p_c = 0$, and $\Delta_3 = 0$ edge cases are all handled explicitly and verified.

### Verification Results (100% PASS)
- **$(5,5)$-isogeny $\psi_5 = \sqrt{5}$ ($p = 2^{128} - 1305$):** $\psi_5(\psi_5(P)) = [5]P$ verified on **200 distinct points** + $\psi_5([m]P) = [m]\psi_5(P)$ verified on **20 random 252-bit scalars**.
- **Field & edge-case tests ($p = 2^{128} - 237$):** 200 random/boundary $\mathbb{F}_{p^2}$ `inv`/`sqrt`/`cbrt` tests + biquadratic ($Q = 0$) + double-root ($\Delta_3 = 0$) + triple-root ($p_c = 0$) + 20 random quartics all passed.
- **200-step superspecial PQC walk (400-bit hash input over $\mathbb{F}_{p^2}$, $p = 2^{128} - 237$):** Starting from universal superspecial seed $(a_0, b_0) = (1, 3/2) \cong (Y^2 = X^5 - 1)$, **200/200 consecutive non-backtracking steps** matched Cantor–Zassenhaus **100% bit-for-bit** (800/800 roots verified $R_5(t_i) = 0$, **200/200 closed-form dual backtracking roots** verified $R_5(t_{\text{back}}) = 0$ and mapping back to the previous $\mathcal{H}_5$ vertex).

### Apple M4 Pro Wall-Clock Benchmarks (`RUSTFLAGS="-C target-cpu=native" cargo run --release`)

| Operation (Control / Configuration) | Run 1 | Run 2 | Notes |
|---|---:|---:|---|
| `Fp` (128-bit, $p = 2^{128} - 1305$) mul | 8.19 ns | 7.86 ns | Base field baseline |
| `Fp2` (256-bit, $p = 2^{128} - 1305$) mul | 15.70 ns | 16.07 ns | Extension baseline |
| **$(5,5)$-isogeny $\psi_5$ (pre-norm $P$, 0I)** | **411.9 ns** | **407.2 ns** | **50.3–51.8 $M_p$** |
| $(5,5)$-isogeny $\psi_5$ (standalone, 1I) | 1,393.7 ns | 1,384.1 ns | 1.38–1.39 µs |
| $T_2$ $(2,2)$-codomain step over $\mathbb{F}_p$ | 1,300.4 ns | 1,303.0 ns | 1.30 µs |
| $T_2$ $(2,2)$-codomain step over $\mathbb{F}_{p^2}$ | 1,852.2 ns | 1,821.3 ns | 1.82–1.85 µs |
| `FpS` (128-bit, $p = 2^{128} - 237$) mul | 8.73 ns | 7.74 ns | Superspecial base field |
| `Fp2S` (256-bit, $p = 2^{128} - 237$) mul | 15.68 ns | 16.05 ns | Superspecial extension |
| `Fp2S::inv` (127S+10M addition chain) | 0.91 µs | 0.89 µs | 890–913 ns |
| `Fp2S::sqrt` (2 $\mathbb{F}_p$ exps, 0I) | 1.81 µs | 1.76 µs | Inversion-free |
| `Fp2S::cbrt` (Frobenius `d1 + d2`, 0I) | 2.60 µs | 2.43 µs | Zero loops, 0I |
| $T_2$ step + closed-form `t_back` (1I) | 2.07 µs | 2.39 µs | Simultaneous $(a', b', t_{\text{back}})$ |
| Ferrari quartic root-finder alone | 12.82 µs | 12.37 µs | Synthetic div + Cardano + Ferrari |
| **OLD Cantor–Zassenhaus full 2-bit step** | **4,174.02 µs** | **3,930.69 µs** | **3.93–4.17 ms** (baseline control) |
| **NEW Ferrari FULL 2-bit PQC hash step** | **15.73 µs** | **14.78 µs** | **7.39–7.86 µs / bit** (2,000-step chained walk = 4,000 bits!) |
| **Speedup (OLD CZ vs NEW Ferrari 2-bit step)** | **265.4×** | **266.0×** | Measured on Apple M4 Pro, same $p = 2^{128} - 237$ |

---

## 2. Objective 2: Standalone Lean 4.36 Formalization (`H5RichelotPQC.lean`)

Compiled cleanly with `/opt/homebrew/bin/lean H5RichelotPQC.lean` (Lean 4.36.0, arm64-apple-darwin):
- **Exit code:** `0` (12.7s wall-clock)
- **Dependencies:** Standalone, zero Mathlib
- **Integrity audit:** **0 `sorry`**, **0 `native_decide`**, **0 warnings**, **0 custom axioms**
- **Axioms reported by `#print axioms`:** strictly `[propext, Classical.choice, Quot.sound]` on all 9 exported theorems.

### Verified Theorems (9 Public Theorems Across All 5 Families)

| # | Theorem | Domain | Statement Verified |
|---|---|---|---|
| 1a | `psi5_is_55_endomorphism` | Any `CommRing R` | $\phi^2 + \phi - 1 = 0 \implies \psi_5 := 2\phi+1$ satisfies $\psi_5^2 = 5$, $\phi(\phi+1) = 1$, $\psi_5 = \phi + (\phi+1)$, $(\phi+1) - \phi = 1$ |
| 1b | `psi5_galois_neg` | Any `CommRing R` | $2(-1 - \phi) + 1 = -(2\phi + 1)$ ($\mathbb{Q}(a,b)$-rationality on $\mathcal{K} = J/\{\pm 1\}$) |
| 2 | `h5_richelot_discriminant` | Any `CommRing R` | $\operatorname{disc}_t(R_5) = 2^{32}\cdot 5^5 \cdot (5a-4b-1)^2 \cdot (27a^5 - 25a^4 - 45a^3 b + 40a^2 b + 20ab^2 - b^3 - 16b^2)^2$ |
| 3a | `h5_richelot_H2_vanishes` (+ `h5_richelot_H2_eq_zero`) | Any `CommRing R` | Exact 42-term quotient identity $H_2(a, b, t) = Q_2(a, b, t) \cdot R_5(t; a, b)$ for the unreduced Richelot $Z^2$-coefficient |
| 3b | `h5_richelot_H4_vanishes` (+ `h5_richelot_H4_eq_zero`) | Any `CommRing R` | Exact 13-term quotient identity $H_4(a, b, t) = Q_4(a, b, t) \cdot R_5(t; a, b)$ for the unreduced Richelot $Z^4$-coefficient |
| 4a | `h5_richelot_closure_identity` | Any `CommRing R` | Exact 33-term quotient identity $H_3^2 - 5 H_1 H_5 - 20 H_0 H_6 = Q_{\text{cl}}(a, b, t) \cdot R_5(t; a, b)$ |
| 4b | `h5_richelot_codomain_constant_term` | Any `CommRing R` | Cleared-denominator verification that $5(a')^2 - 4b' = 4096 H_0 H_6^5 / H_5^6$ whenever $R_5(t; a, b) = 0$ |
| 5a | `h5_split_product_rigidity` | $\mathbb{Z}$ | $1 - a - a^2 \ge 0 \implies (a = -1 \vee a = 0) \wedge 1 - a - a^2 = 1$ |
| 5b | `h5_split_matrix_rigidity` | $\mathbb{Z}$ | $a + d = -1 \wedge ad - \deg\beta = -1 \wedge \deg\beta \ge 0 \implies \deg\beta = 1$ (every split surface in $\mathcal{H}_5$ is strictly diagonal $E \times E$) |

Note on `H_2` and `H_4`: Using our symbolic derivation of the universal symmetric Richelot codomain $[Z^j](\delta H_1 H_2 H_3)$ and the exact relation $w(t) = s(t) + t^2/4$ on the 5 $\phi$-stable pairings, `H2_richelot` (degree 12 in $t$, 133 expanded terms) and `H4_richelot` (degree 9 in $t$, 59 expanded terms) are defined directly by cleared-denominator substitution of $s_{\text{num}16} / D_{16}$ into the universal Richelot $Z^2$ and $Z^4$ polynomials, making `h5_richelot_H2_vanishes` and `h5_richelot_H4_vanishes` genuine nontrivial polynomial divisibility theorems checked by kernel `rfl` via the verified `Z3Poly` sparse reflection engine.
