# Humbert254 — Lean 4 Formal Verification Report

**Toolchain:** Lean `4.36.0` (`arm64-apple-darwin24.6.0`, `/opt/homebrew/bin/lean`)  
**Dependencies:** **None** (100% standalone core Lean 4 + built-in `Lean.Grind`; zero Mathlib, zero external packages)  
**Integrity Audit:** **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 warnings**, **0 custom axioms** — every theorem uses at most the three standard Lean kernel axioms `[propext, Classical.choice, Quot.sound]` (several use none or a strict subset).

---

## 1. Package Summary

| File | Lines | Public Theorems | Wall Compile Time | Exit Code | Warnings | Axioms |
|---|---:|---:|---:|---:|---:|---|
| `EllipticDicksonModuli.lean` | 630 | 14 | 193.24 s (3m 13s) | `0` | `0` | `[propext, Classical.choice, Quot.sound]` |
| `KummerRM5Endomorphism.lean` | 2,588 | 11 | 59.08 s | `0` | `0` | `[propext, Classical.choice, Quot.sound]` (or none) |
| `DLPBarriers.lean` | 1,216 | 15 | 1.70 s | `0` | `0` | `[propext, Classical.choice, Quot.sound]` (or none) |
| **Total** | **4,434** | **40** | **254.02 s** | **`0`** | **`0`** | **Standard kernel axioms only** |

Verification command (reproducible standalone):
```bash
/opt/homebrew/bin/lean /Users/tim/Documents/GitHub/BTC/research/humbert254/lean/EllipticDicksonModuli.lean
/opt/homebrew/bin/lean /Users/tim/Documents/GitHub/BTC/research/humbert254/lean/KummerRM5Endomorphism.lean
/opt/homebrew/bin/lean /Users/tim/Documents/GitHub/BTC/research/humbert254/lean/DLPBarriers.lean
```

---

## 2. File-by-File Theorem & Axiom Audit

### 2.1 `EllipticDicksonModuli.lean` (630 lines, 14 theorems)

Copied and verified directly inside `research/humbert254/lean/` for a unified self-contained package. Covers the universal algebraic theorems for $n = 5$ (genus-2 hyperelliptic curve $F_6(X; r, s)$ on $\mathcal{H}_5$) and $n = 7$ (genus-3 canonical plane quartic $Q_{E,T}$ and cyclic 7-cover decomposition).

| Theorem | Statement Summary | Axioms |
|---|---|---|
| `n5_birational_discriminant` | $B^2 - 4AC = 4(X^2 - 3X + 1)^2 F_6(X; r, s)$ over any `CommRing R` | `[propext, Classical.choice, Quot.sound]` |
| `n5_birational_pullback_C1` | Pullback relation $C_1(u, V) = X \cdot S_2(u)$ on $Y^2 = F_6(X)$ | `[propext, Classical.choice, Quot.sound]` |
| `n5_birational_pullback_quad` | Pullback quadratic relation $A u^2 + B u + C = 0$ on $Y^2 = F_6(X)$ | `[propext, Classical.choice, Quot.sound]` |
| `n5_F6_discriminant` | $\operatorname{disc}(F_6) = 2^{12} 5^5 s^2 (r-s)^4 \Delta_E(r, s)^2$ | `[propext, Classical.choice, Quot.sound]` |
| `n5_moduli_involution` | Exact moduli involution $\tau_{\mathrm{mod}}^2 = \mathrm{id}$ on $(r, s)$ over any `Field K` | `[propext, Classical.choice, Quot.sound]` |
| `n5_moduli_twist_isomorphism` | Exact twist-isomorphism $F_6(\alpha/X; r', s') = (\mu^2 \delta \alpha^6 / s^2) X^{-6} F_6(X; r, s)$ | `[propext, Classical.choice, Quot.sound]` |
| `n5_ttv_boundary_ring` | Tautz–Top–Verberkmoes boundary reduction $F_6 = -5 r^2 D_5(X, a) + s^2$ (`CommRing`) | `[propext, Classical.choice, Quot.sound]` |
| `n5_ttv_boundary_field` | TTV boundary reduction at $s = r - r^2/4$ (`Field`) | `[propext, Classical.choice, Quot.sound]` |
| `n5_rm_quadratic_factorization` | RM quadratic factorization of $D_5(T, m) - D_5(v, m)$ over $\mathbb{Z}[\phi]/(\phi^2+\phi-1)$ | `[propext, Classical.choice, Quot.sound]` |
| `n7_weierstrass_p2_p3_equation` | Exact Weierstrass equation in $(p_2, \tilde{p}_3)$ coordinates | `[propext, Classical.choice, Quot.sound]` |
| `n7_quartic_w_basis_decomposition` | Direct 7-basis decomposition of $m^{14} Q_{E,T}(Z_1, Z_2, Z_3)$ on the cyclic 7-cover | `[propext, Classical.choice, Quot.sound]` |
| `n7_canonical_quartic_on_C_concrete` | End-to-end proof of $Q_{E,T}(Z_1, Z_2, Z_3) = 0$ on $E: y^2 = x^3 - x^2 + 1, T=(0,1)$ | `[propext, Classical.choice, Quot.sound]` |
| `n7_tate_7torsion_conic_factorization` | Conic factorization $Q_{E_d, T} = p_2^2 C_1 C_2$ along the Tate 7-torsion family | `[propext, Classical.choice, Quot.sound]` |
| `n7_rm_cubic_factorization` | RM cubic factorization of $D_7(T, m) - D_7(v, m)$ over $\mathbb{Z}[\alpha]/(\alpha^3+\alpha^2-2\alpha-1)$ | `[propext, Classical.choice, Quot.sound]` |

---

### 2.2 `KummerRM5Endomorphism.lean` (2,588 lines, 11 theorems)

Formally verifies the **explicit minimal degree-3 Kummer surface real-multiplication ($\mathcal{O}_5$) endomorphism matrix $M(a, b, \phi, k_1, k_2, k_3, k_4)$** on the two-parameter Humbert $\mathcal{H}_5$ sextic family
$$F_Z(Z) = Z^6 - 4Z^5 + 10aZ^3 - 4bZ + (5a^2 - 4b)$$
and its Cassels–Flynn Kummer quartic $K(a, b, k_1, k_2, k_3, k_4) = K_2 k_4^2 + K_1 k_4 + K_0 = 0$, over an **arbitrary commutative ring** `CommRing R` (zero characteristic assumptions, zero denominators).

**Verification Architecture:** To formally verify both the 256 $2\times 2$ minors and the degree-12 quartic preservation identity $K(M_0(k)) = Q_{\mathrm{KM0}}(k) \cdot K(k)$ cleanly in 59 s with zero `native_decide`, the file contains an internal, self-proved sparse $\mathbb{Z}[\phi]$-coefficient 6-variable polynomial reflection engine (`Mono6`, `ZPPoly`, `zpAdd`, `zpSub`, `zpMul`, `zpEval`, plus soundness theorems `zpEval_add`, `zpEval_sub`, `zpEval_mul`, `zpEval_eq_of_sub_nil`) verified over any `[CommRing R]`, combined with pure kernel `rfl` checks on exact cofactor certificates (21 independent minor quotients of 1–15 terms each + the 155-term $\mathbb{Z}[\phi]$-quotient `pQ_KM0`).

| Theorem | Statement Summary | Axioms |
|---|---|---|
| `kummer_M_galois_transpose` | $\forall i, j \in \mathrm{Fin}\,4,\; M_{ji}(a,b,\phi,k) = M_{ij}(a,b,-1-\phi,k)$ (exact Galois transpose $M^T = \sigma(M)$) | `[propext, Classical.choice, Quot.sound]` |
| `kummer_M_origin_nonvanishing` | At $O=(0,0,0,1)$: $K(O)=0$ and Row 3 gives $(M_{30},M_{31},M_{32},M_{33})(O)=(0,0,0,1)$ | `[propext, Classical.choice, Quot.sound]` |
| `kummer_M_rank1_on_quartic` | $\forall i,r,j,s \in \mathrm{Fin}\,4$: $M_{ij} M_{rs} - M_{is} M_{rj} = 0$ modulo $(K(a,b,k), \phi^2+\phi-1)$ | `[propext, Classical.choice, Quot.sound]` |
| `kummer_M_preserves_quartic_cofactor` | Unconditional cofactor identity $K(a,b,M_{00},M_{01},M_{02},M_{03}) = Q_{\mathrm{KM0}}(a,b,\phi,k)\cdot K(a,b,k)$ mod $(\phi^2+\phi-1)$ | `[propext, Classical.choice, Quot.sound]` |
| `kummer_M_preserves_quartic` | $K(a,b,M_{00},M_{01},M_{02},M_{03}) = 0$ modulo $(K(a,b,k), \phi^2+\phi-1)$ | `[propext, Classical.choice, Quot.sound]` |
| `ZPhi.phi_quad` | Exact verification $\phi^2 + \phi - 1 = 0$ in the concrete ring $\mathbb{Z}[\phi]$ | *(none)* |
| `ZPhi.phi_pow_fib` | $\forall n \ge 1,\; \phi^n = (-1)^n F_{n-1} + (-1)^{n-1} F_n \phi$ in $\mathbb{Z}[\phi]$ | `[propext, Classical.choice, Quot.sound]` |
| `ZPhi.norm_phi_pow` | $\forall n,\; N(\phi^n) = (-1)^n$ (multiplicative unit norm / Cassini identity) | `[propext, Classical.choice, Quot.sound]` |
| `kummer_phi_infinite_order` | $\forall n \ge 1,\; \phi^n \neq 1 \land \phi^n \neq -1$ in $\mathbb{Z}[\phi]$ (zero finite-automorphism Pollard-$\rho$ speedup beyond $\pm 1$) | `[propext, Classical.choice, Quot.sound]` |
| `kummer_phi_pow_ring` | Fibonacci power expansion $\phi^n = (-1)^n F_{n-1} + (-1)^{n-1} F_n \phi$ over any `CommRing R` | `[propext, Classical.choice, Quot.sound]` |
| `kummer_phi_infinite_order_ring` | Abstract `CommRing R` infinite-order theorem: if $\phi^2+\phi-1=0$ and $\phi \notin \mathbb{Z}$, then $\forall n \ge 1,\; \phi^n \neq \pm 1$ | `[propext, Classical.choice, Quot.sound]` |

---

### 2.3 `DLPBarriers.lean` (1,216 lines, 15 theorems)

Formally certifies the five core cryptanalytic obstruction theorems from the sub-$\sqrt{W}$ ECDLP barrier analysis (`output/subsqrt-four-tracks-2026-12-11/MATH.md`):

| Theorem | Statement Summary | Axioms |
|---|---|---|
| `semaev_1d_slice_symmetrized_derivation` | From 1D-slice bound $\frac{m(m+1)}{2}\beta < 2^{-(m-1)}$, derives $\gamma = m\beta < \frac{2}{(m+1)2^{m-1}}$ | `[propext, Classical.choice, Quot.sound]` |
| `semaev_coppersmith_1d_slice_ceiling` | $\forall m \ge 2,\; 2 < 6 \le (m+1)2^{m-1}$ (so $\gamma_{\mathrm{sym}}^{\max}(m) \le 1/3 < 1$) plus exact deficits $m=3\,(1/8), 4\,(1/20), 7\,(1/256), 8\,(1/576)$ | `[propext, Quot.sound]` |
| `semaev_oriented_system_empty_base` | For $m \ge 2$, $3\beta_x + 2\beta_y < 1 + \frac{12}{m^2(m+3)} \implies \beta_x + \beta_y < \frac{4}{5} < 1$ (empty oriented factor base) | `[propext, Classical.choice, Quot.sound]` |
| `semaev_oriented_system_m3_sharper` | Sharper oriented bound for $m \ge 3$: $\beta_x + \beta_y < \frac{11}{18} < \frac{4}{5} < 1$ | `[propext, Classical.choice, Quot.sound]` |
| `padic_hom_vanishing` | Universal $p$-adic vanishing: any additive homomorphism $G \to M$ from an $n$-torsion group to an $n$-torsion-free group is identically $0$ | *(none)* |
| `padic_coboundary_masking` | Exact induction: $F(P+Q)=F(P)+F(Q)+\delta(P,Q) \implies F(kG_0) = kF(G_0) + \sum_{j=1}^{k-1} \delta(jG_0, G_0)$ | `[propext]` |
| `rational_gluing_cross_poly` | Over any `Field K`, $P_1/Q_1 = P_2/Q_2 \implies P_1 Q_2 - P_2 Q_1 = 0$ | `[propext, Classical.choice, Quot.sound]` |
| `prime_shift_orbit_constant` | For prime $n$ and $M \not\equiv 0 \pmod n$, both $+$-shift invariance and even $-$-reflection invariance force $g : \mathrm{Fin}\,n \to \alpha$ constant (via standalone Bezout `egcd`) | `[propext, Classical.choice, Quot.sound]` |
| `affine_folding_root_bound` | Track 3 Theorem 1 core: prime $n$, $2D < n$, $M \not\equiv 0 \pmod n$, fiber bound $\le 2D$, and cross-polynomial root bound $\le 4D$ force $\le 4D$ glued indices | `[propext, Classical.choice, Quot.sound]` |
| `holder_l2_l3_nat` | Exact discrete $\ell_2$-$\ell_3$ Hölder inequality over $\mathbb{N}$: $(\sum n_i^3)^2 \le (\sum n_i^2)^3$ | `[propext, Classical.choice, Quot.sound]` |
| `fmm_io_lower_bound` | Track 2 Gate: $\sum n_i^3 \ge Bp \implies (\sum n_i^2)^3 \ge (Bp)^2$ and $(\sum n_i^2)^6 \ge B^4 p^4 > p^3 = (\sqrt{p})^6$ whenever $B^4 p > 1$ | `[propext, Classical.choice, Quot.sound]` |
| `cauchy_avoid_hyperplanes` | Constructive hyperplane avoidance over $\mathbb{Z}^n$ via the moment curve $(1, t, \dots, t^{n-1})$ and Cauchy's bound | `[propext, Classical.choice, Quot.sound]` |
| `hyperplane_witness` | Constructive witness $x \in \mathbb{Z}^n$ with $\langle L, x\rangle = 0$ and $\langle q, x\rangle \neq 0$ for every query $q$ non-proportional to $L$ | `[propext, Classical.choice, Quot.sound]` |
| `klm_equality_tree_lower_bound` | Abstract KLM adversary lower bound: any equality decision tree deciding $\exists L \in \mathcal{L}, \langle L, x\rangle = 0$ for nonzero pairwise non-proportional forms $\mathcal{L}$ has depth $\ge |\mathcal{L}|$ | `[propext, Classical.choice, Quot.sound]` |
| `klm_ksum_equality_tree_lower_bound` | Instantiation on all $\binom{B}{k}$ distinct $k$-subset zero-sum forms ($1 \le k \le B$): any equality decision tree requires depth $\ge \binom{B}{k}$ | `[propext, Classical.choice, Quot.sound]` |
