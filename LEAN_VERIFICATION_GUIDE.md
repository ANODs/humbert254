# Lean 4.36 Verification Guide (Referee Audit & Canonical Inventory)

This document provides a concise, scope-explicit guide to the standalone Lean 4.36 formalization suite in this repository for mathematical and cryptographic referees.

## 1. Canonical Verification Summary

Every `.lean` file in this repository is **100% standalone** (zero Mathlib, zero external imports, zero custom axioms, zero `sorry`, zero `native_decide` / `ofReduceBool`, zero compiler warnings). All proofs compile directly with stock Lean 4.36 (`lean <file>`).

| Metric | Canonical Value |
| :--- | :--- |
| Standalone Lean 4.36 files | **23** |
| Total source lines | **16,982** |
| Public `theorem` declarations (1-to-1 with `#print axioms`) | **286** |
| Internal `private theorem` helper lemmas | **629+** |
| Custom axioms / `sorryAx` / `ofReduceBool` / warnings | **0 / 0 / 0 / 0** |
| Kernel axioms used | Strictly standard (`[propext, Classical.choice, Quot.sound]` or empty) |

### Resolution of Earlier Theorem Counts (`71` / `135` / `223` / `244` / `270` / `286`)
Earlier revisions of repository documentation cited different cumulative totals depending on project stage and counting method:
- **`71`**: audited theorems across the 6 original core `Humbert254` files.
- **`135`**: cumulative audited theorems across the 10 files through `PQC v2` (`71 + 64`).
- **`223`**: post-audit canonical count across the 18 files through `PQC v4` (`131` Tier A, `79` Tier B, `13` Tier C), after demoting all internal boilerplate helpers and 13 trivial 1-line arithmetic or struct-definition checks (including `semaev_1d_slice_symmetrized_derivation` and `rational_gluing_cross_poly` in `lean/DLPBarriers.lean`) to `private theorem`.
- **`244`**: cumulative count after adding `PQC v5` Track R (`WesolowskiHigherDimBounds.lean`, 15) and Track S (`H7SchemeIdeal.lean`, 6).
- **`270`**: cumulative count across 22 files after adding Track Y (`FrobeniusDistributionBounds.lean`, 16 Tier-A), Track S's universal 64/64 $L_{\mathrm{diag}}$ certificate (`H7SchemeIdeal.lean`, 7 Tier-A), and `PQC v6` Track Z1 (`HumbertSignZKv4.lean`, 9 Tier-A).
- **`286` (current canonical count)**: cumulative count across all **23** standalone Lean 4.36 files after adding `PQC v7` Track Z19 (`QROMAndInertBounds.lean`, 16 Tier-A theorems covering 2-special / $(g+1)$-special soundness, Penultimate Irreducibility Guard dichotomy, QROM loss bounds, inert-prime $\mathcal{H}_7/\mathcal{H}_5$ bounds, and level-$\mathfrak{q}$ `OneEnd → EndRing` mixing/telescoping bounds). Every public `theorem` has an exact 1-to-1 `#print axioms` check (`286 == 286`).

---

## 2. What Lean Proves — and What Lean Does NOT Prove

A referee should distinguish sharply between machine-checked algebraic statements and cryptographic or implementation claims that lie outside the Lean formalization.

### What Lean actually proves
1. **Exact symbolic polynomial, ring, and matrix identities** over arbitrary commutative rings `R` (or fields `K`) via Lean's kernel and `grind` / reflected sparse-polynomial evaluators: e.g., preservation of the genus-3 smooth plane quartic $Q_{E,T}$ under the cubic RM correspondence $\Phi_7$, rank-1 and quartic-preservation syzygies of the degree-3 Kummer RM matrix $M(k)$ on $\mathcal{H}_5$, Richelot $(2,2)$-isogeny Kummer pushforward quotient identities, and $F_{21}$-symmetry / Humbert-diagonal vanishing of the degree-10 defining polynomials $P_0, P_1, P_2$ on $\mathcal{H}_7 \subset \mathbb{P}^7$.
2. **Exact finite symplectic and combinatorial classifications** by kernel evaluation (`decide`, without `native_decide`): e.g., the $\mathbb{F}_8$-symplectic collapse of $135 \to 9$ $\phi_7$-stable maximal isotropic subgroups in $\mathrm{Sp}_6(\mathbb{F}_2)$, the bijection between the 36 even theta characteristics and $\binom{9}{2}$ pairs of $\phi_7$-lines, and the 4D level-2 theta product-splitting dichotomy ($12$ vs $4$ translated vanishing odd-odd pairs).
3. **Exact algebraic norm, quaternion, and Kani-diamond closure laws** over $\mathcal{O}_5 = \mathbb{Z}[\phi]$, $\mathcal{O}_7^+ = \mathbb{Z}[2\cos(2\pi/7)]$, and definite quaternion algebras $B_p = (-1,-p/\mathcal{O})$, including zero-unit-obstruction squaring identities and non-commutative $2\times 2$ Kani verification-matrix identities.
4. **Exact parameter arithmetic and LLR/BLS witness evaluation**: modular congruences, bit-length and wire-size inequalities, Frobenius cube-root exponent identities, and exact kernel evaluation of the Lucas-Lehmer-Riesel (LLR / BLS $N+1$) squaring ladder $V_{(p+1)/4}(P,1) \equiv 0 \pmod p$ with $F_2^2 > p$.
5. **Model-restricted combinatorial bounds** in `lean/DLPBarriers.lean`, notably the constructive $\binom{B}{k}$ depth lower bound for linear equality decision trees deciding $k$-SUM over $\mathbb{Z}^B$, and the discrete $\ell^2$–$\ell^3$ Hölder inequality.

### What Lean does NOT prove
1. **No cryptographic hardness proofs or DLP lower bounds**: Lean does **not** prove hardness of the isogeny path-finding problem, does **not** prove EUF-CMA security of `HumbertSign` / `Humbert7Sign`, and does **not** prove asymptotic lower bounds or impossibility results for the general Elliptic Curve Discrete Logarithm Problem (ECDLP). In particular, `lean/DLPBarriers.lean` checks finite algebraic/combinatorial statements inside restricted models only.
2. **No formalization of primality theorems from scratch**: in `Genus3O7BridgeAndPQWallet.lean`, Lean evaluates the exact LLR/BLS $N+1$ witness equations (`llr79 ... = 0` and `(2^81)^2 > p`) in the kernel; the classical Brillhart–Lehmer–Selfridge / Riesel $N+1$ theorem (together with the quadratic-character condition on $P \pm 2$) linking that witness to primality is external to Lean.
3. **No verification of Rust or Python code**: Lean does **not** verify functional equivalence between the algebraic formulas and the Rust/Python implementations, nor does it prove constant-time execution, memory safety, or side-channel resistance.
4. **No analytic or scheme-theoretic moduli theory**: Lean verifies exact algebraic identities (vanishing on coordinate rings, Jacobian-related syzygies, finite symplectic actions); analytic theta-null computations and scheme-theoretic irreducibility/dimension arguments live in the papers and independent numerical scripts.

---

## 3. Top-5 Recommended Starting Points for a Referee

A skeptical referee looking to inspect the highest-substance formal mathematics first should start with these five files:

1. **Explicit cubic RM correspondence $\Phi_7$ on the genus-3 smooth plane quartic**  
   File: `higher_genus_rm/Phi7QuarticRM.lean` (438 lines, 10 public theorems)  
   Key theorems:
   - `phi7_preserves_quartic_syzygy` (L315) & `phi7_correspondence_maps_Q_to_Q` (L333): exact ring-level syzygy proving that the explicit geometric correspondence $\Phi_7$ maps the universal genus-3 plane quartic $Q_{E,T}(Z_1,Z_2,Z_3)=0$ to itself over any commutative ring `R`.
   - `phi7_hecke_eigenaction_on_C` (L228) & `phi7_eigenmatrix_charpoly_and_unit` (L211): verification of the cubic characteristic polynomial $x^3 + x^2 - 2x - 1$ and Hecke eigenaction.
   - `n9_cubic_rm_factorization_and_unit` (L385) & `n11_quintic_rm_charpoly_and_unit` (L411): higher-degree Dickson RM factorizations.

2. **Degree-10 defining ideal $I_{10}(\mathcal{H}_7) \subset \mathbb{P}^7$ and $O(1)$ WHT-16 sign solver**  
   File: `pqc_v3/track_f_genus3_theta_eqs/H7Level2ThetaLocus.lean` (609 lines, 13 public theorems)  
   Key theorems:
   - `p012_symmetries` (L306) & `p012_weight_zero_and_disjoint` (L350): proves over any commutative ring `R` that the explicit 49-term degree-10 polynomial $P_0(u)$ and its Galois conjugates $P_1, P_2$ have disjoint weight-0 monomials and exact $F_{21} = C_7 \rtimes C_3$ permutation symmetry.
   - `humbert_diagonal_curve_lies_on_H7` (L406) & `p012_non_trivial_witness` (L441): proves $P_0, P_1, P_2$ vanish identically along the rational Humbert diagonal curve $\gamma(t) \subset \mathbb{P}^7$ while remaining non-trivial off $\mathcal{H}_7$.
   - `wht16_delta_exact` (L559): exact WHT-16 sign-recovery orthogonality identity over any commutative ring `R`.

3. **Explicit degree-3 Kummer RM endomorphism and closed-form $(2,2)$ Kummer pushforward $\Phi_t$ on $\mathcal{H}_5$**  
   Files: `lean/KummerRM5Endomorphism.lean` (2,587 lines, 10 public theorems) & `pqc_v2/track_a_kummer_push/H5KummerPushforward.lean` (1,324 lines, 16 public theorems)  
   Key theorems:
   - `kummer_M_rank1_on_quartic` (L1237) & `kummer_M_preserves_quartic_cofactor` (L2310) in `KummerRM5Endomorphism.lean`: reflected sparse-polynomial proofs over arbitrary commutative rings `R` that all $2\times 2$ minors of the $4\times 4$ matrix $M(k)$ vanish modulo $(K, \phi^2+\phi-1)$ and that $K(M_0(k)) = Q(k)\cdot K(k)$.
   - `richelot_kernel_T1` / `T2` / `T3` (L156–L174), `h5_phi_t_C02_quotient`..`h5_phi_t_C06_quotient` (L715–L935), and `h5_phi_0_quartic_preservation` (L1284) in `H5KummerPushforward.lean`: proves that the 20-polynomial closed-form pushforward $\Phi_t$ annihilates all four 2-torsion kernel points and preserves the Cassels–Flynn Kummer quartic.

4. **Genus-3 $\mathbb{F}_8$-symplectic collapse ($135 \to 9$), theta-characteristic bijection, and 4D-Kani product splitting**  
   Files: `pqc_v2/track_b_genus3_pqc/Genus3CubicRMIsogeny.lean` (750 lines, 17 public theorems) & `pqc_v3/track_i_h5_multiblock_sign/H5Kani4DMultiBlock.lean` (536 lines, 7 public theorems)  
   Key theorems:
   - `universal_f8_symplectic_lemma` (L203), `even_theta_vanishes_on_exact_2_lines` (L432), and `unique_even_theta_per_line_pair` (L438) in `Genus3CubicRMIsogeny.lean`: proves that every $\mathbb{F}_8$-line is automatically isotropic under any $\mathbb{F}_8$-self-adjoint alternating pairing and establishes the exact $36 = \binom{9}{2}$ bijection between even theta characteristics and pairs of $\phi_7$-lines.
   - `kani_matrix_product_and_kernel` (L271) & `theta4d_product_splitting_dichotomy` (L488) in `H5Kani4DMultiBlock.lean`: proves the non-commutative $2\times 2$ Kani endomorphism matrix identity $\tilde F F = 2^e I_2$ over $B_p(\mathcal{O}_5)$ and the exact $12$-vs-$4$ vanishing-characteristic splitting criterion in $\mathbb{F}_2^8$.

5. **Orthogonal Cholesky bridge $\Phi_7^{\mathrm{orth}}$, non-commutative diagonal commutation, and kernel-checked LLR/BLS witnesses**  
   File: `pqc_v4/track_o_genus3_e2e_and_pq_web3/Genus3O7BridgeAndPQWallet.lean` (385 lines, 10 public theorems)  
   Key theorems:
   - `phi7_orth_symmetric_and_cubic` (L104) & `phi7_commutes_with_diag_noncomm` (L155): proves that the unimodular Cholesky conjugate $\Phi_7^{\mathrm{orth}} = U_{\mathrm{chol}} A_\alpha U_{\mathrm{chol}}^{-1}$ is symmetric, unimodular, satisfies $x^3+x^2-2x-1=0$, and commutes with $\mathrm{diag}(a,a,a)$ over *any* (possibly non-commutative) associative ring.
   - `e0_3_f8_symplectic_isotropy_and_partition` (L214): certifies that the 9 $\Phi_7^{\mathrm{orth}}$-invariant subspaces partition all 63 nonzero points of $E_0^3[2] \cong \mathbb{F}_2^6$.
   - `p88_smooth_split_certified` (L285) & `p88_smooth_inert_certified` (L302): kernel-evaluated LLR/BLS $N+1$ witness checks (`llr79 ... = 0`, $(2^{81})^2 > p$) for `P88_SMOOTH_SPLIT` and `P88_SMOOTH_INERT`.

---

## 4. Complete Canonical 23-File Inventory (Stratified by Substance)

Files are stratified into three tiers so referees can immediately see where non-trivial algebraic/geometric proofs live versus protocol arithmetic checks and restricted-model sanity checks.

### Tier A — Non-Trivial Algebraic, Geometric, Symplectic, QROM & Number-Theoretic Formalizations (16 files · 194 public theorems · 12,450 lines)

| File | Lines | Public Thms | `#print axioms` | Mathematical Scope |
| :--- | ---: | ---: | ---: | :--- |
| `higher_genus_rm/Phi7QuarticRM.lean` | 438 | 10 | 10 | Explicit cubic RM correspondence $\Phi_7$ on the genus-3 smooth plane quartic $Q_{E,T}$; $n=9$ cubic and $n=11$ quintic RM factorizations. |
| `lean/EllipticDicksonModuli.lean` | 630 | 14 | 14 | $n=5$ Dickson-to-hyperelliptic sextic birational maps, discriminant, moduli involution, TTV boundary; $n=7$ quartic $W$-basis decomposition and Tate 7-torsion conic factorization. |
| `lean/KummerRM5Endomorphism.lean` | 2,587 | 10 | 10 | Reflected sparse-polynomial verification of degree-3 Kummer RM matrix $M(k)$: Galois transpose, rank-1 minors mod $(K,\phi^2+\phi-1)$, quartic preservation cofactor, infinite order of $\phi$. |
| `pqc_isogenies/H5RichelotPQC.lean` | 789 | 8 | 8 | Reflected sparse-polynomial proofs of $\mathcal{H}_5$ Richelot discriminant, $H_2/H_4$ vanishing, codomain closure identity, and split-product rigidity over $\mathbb{Z}$. |
| `pqc_isogenies/Humbert5Isogenies.lean` | 689 | 12 | 12 | Hilbert Hecke $T_2$ Richelot closure over rings/fields, split-locus eliminant identity, moduli involution $\tau_{\mathrm{mod}}$, and cyclotomic superspecial seed verification. |
| `pqc_v2/track_a_kummer_push/H5KummerPushforward.lean` | 1,324 | 16 | 16 | Universal Cassels–Flynn Richelot $(2,2)$ pushforward (kernel annihilation, Klein-4 invariance, $S_3$ symmetry) and 20-polynomial $\mathcal{H}_5$ Kummer pushforward $\Phi_t$ quartic preservation. |
| `pqc_v2/track_b_genus3_pqc/Genus3CubicRMIsogeny.lean` | 750 | 17 | 17 | Universal $\mathbb{F}_8$-symplectic lemma, 9-line $\phi_7$-stable classification in $\mathrm{Sp}_6(\mathbb{F}_2)$, $36 = \binom{9}{2}$ even-theta bijection, $\mathcal{O}_7^+$ norm multiplicativity and units. |
| `pqc_v2/track_c_humbertsign_splitl/H5TotallyPositiveIsogenies.lean` | 514 | 14 | 14 | Totally-positive cone $\mathcal{O}_5^+$ closure, AM-GM principality bound, $\pi_5/\pi_{11}$ split-prime towers, Clebsch–Gundlach $g_2$ identity, and $\tau_{\mathrm{mod}}$ invariants. |
| `pqc_v3/track_f_genus3_theta_eqs/H7Level2ThetaLocus.lean` | 609 | 13 | 13 | Unimodular Galois/Cholesky matrices, $F_{21}$ permutation action, degree-10 defining polynomials $P_0, P_1, P_2$ of $\mathcal{H}_7 \subset \mathbb{P}^7$, Humbert diagonal vanishing, and WHT-16 sign-solver orthogonality. |
| `pqc_v3/track_i_h5_multiblock_sign/H5Kani4DMultiBlock.lean` | 536 | 7 | 7 | $\mathcal{O}_5$-Qlapoti completing-the-square, non-commutative $2\times 2$ Kani matrix identity $\tilde F F = 2^e I_2$, multi-block pullback norm invariance, and 4D level-2 theta product-splitting dichotomy ($12$ vs $4$). |
| `pqc_v4/track_o_genus3_e2e_and_pq_web3/Genus3O7BridgeAndPQWallet.lean` | 385 | 10 | 10 | Unimodular Cholesky bridge $\Phi_7^{\mathrm{orth}}$, non-commutative diagonal commutation, $E_0^3[2]$ $9\times 7=63$ symplectic partition, kernel-evaluated LLR/BLS $N+1$ witness checks, and 2-of-3 Shamir / HD-norm identities. |
| `pqc_v5/track_r_wesolowski_higher_dim/WesolowskiHigherDimBounds.lean` | 474 | 15 | 15 | Ramification parity, $2$-adic inert norm non-degeneracy of $\mathcal{O}_5$ and $\mathcal{O}_7^+$, trace-vanishing over $\mathbb{Z}, \mathcal{O}_5, \mathcal{O}_7^+$, quadratic/cubic AM-GM bounds, non-central partial-Frobenius dominance, classical/quantum Wesolowski balancing optimality, and inert involution quotient descent. |
| `pqc_v5/track_s_genus3_ants_paper/H7SchemeIdeal.lean` | 708 | 7 | 7 | 36 distinct quadratic $\mathbb{F}_8$-weights, $S$-conjugation relations, 7 Galois 3-planes $\Pi_{\mathrm{gal}}^{(k)} \subset V(F_1,\dots,F_4)$ eliminated by $V(I_{10}^{\mathrm{gen}})$, and universal ring-level proof $L_{\mathrm{diag}} \subset V(I_{10}^{\mathrm{gen}})$ across all 64/64 $ST_b$ translates (`Ldiag_in_V_I10_all64`). |
| `pqc_v5/track_y_frobenius_lattice_distribution/FrobeniusDistributionBounds.lean` | 794 | 16 | 16 | Exact partial-Frobenius identities ($\delta_{\mathrm{all}}=\min(p^k,\delta_{\mathrm{nc}})$, $\delta_{\mathrm{nc}}\le\delta_0\le 4^g\delta_{\mathrm{nc}}$), normalized covolume $\Delta_F^{3/2}/2^g$, $\gamma_9=2 \implies 98/27$, $\mathcal{O}_7^+$ root isolation + $216D$ box + exact $56D/49D$ Voronoi proof, basis-free $F$-rank-2 threshold, dyadic $1/8$ & $4/27$ concentration bounds, uniform-vs-mass $M$-equivalence, Stark multiplicity-$m$ zero-free core, and $p$-quotient order $\widetilde{\mathcal{R}}$ closure, associativity & block-diagonal Gram determinant $p^2(4\nu_1\nu_2 - \tilde{t}^2)^2$. |
| `pqc_v6/track_z1_zk_formal_v4/HumbertSignZKv4.lean` | 547 | 9 | 9 | Exact $M$-packing & v4 `ZK-NIST-64` wire-size bounds (`319 B` / `384 B`), fixed-band total-positivity guarantee, kernel-certified odd-norm density $|\mathrm{GL}_2(\mathbb{F}_4)|/|M_2(\mathbb{F}_4)| = 45/64$, isometry covolume invariance, Rényi-2 smoothing & probability preservation, abort-sampler ratio preservation, and 8D box-to-ball volume curse ($< 1/63$). |
| `pqc_v7/track_z19_formal_proofs_qrom_inert_endring/QROMAndInertBounds.lean` | 676 | 16 | 16 | Exact challenge-space entropy ($5\cdot 4^{63}>2^{128}, 9\cdot 8^{42}>2^{129}$), $\mathcal{O}_5/\mathcal{O}_7^+$ inert $2$-adic non-scalar 2-special-soundness criteria, Penultimate Irreducibility Guard dichotomy, unoriented $C_g$ pigeonhole bound, QROM M&R / Unruh loss bounds, inert $\mathcal{H}_7$ ramification/mass & inert $\mathcal{H}_5$ Eichler $\mathcal{O}_0(p)$ local conjugation/covolume/Stark bounds, and level-$\mathfrak{q}$ Borel/Cartan Blasius mixing ($L_3 = \lceil 38\log_2 p\rceil$) & telescoping union bounds. |

**Exact tier totals (script-verified):**
- **Tier A (16 files):** `12,450` lines, `194` public theorems (`194` `#print axioms`).
- **Tier B (6 files):** `3,308` lines, `79` public theorems (`79` `#print axioms`).
- **Tier C (1 file):** `1,224` lines, `13` public theorems (`13` `#print axioms`).
- **Grand Total (23 files):** `16,982` lines, `286` public theorems (`286` `#print axioms`).

### Tier B — Quaternion / KLPT Algebra, Symplectic Compression & Protocol Parameter Checks (6 files · 79 public theorems · 3,308 lines)

| File | Lines | Public Thms | `#print axioms` | Scope |
| :--- | ---: | ---: | ---: | :--- |
| `pqc_v2/track_d_humbertsign_signer/O5GaussianCornacchia.lean` | 433 | 14 | 14 | $\mathcal{O}_5[i]$ relative/absolute norm multiplicativity, zero-unit-obstruction Cornacchia rescaling, $B_p(\mathcal{O}_5)$ reduced-norm laws, KLPT witness norm recovery, and `P136_257`/`P256_617` congruence & cube-root checks. |
| `pqc_v3/track_e_humbertsign_e2e/HumbertSignE2E.lean` | 513 | 11 | 11 | Two-ideal `SigningKLPT` CRT divisibility & conjugation norm laws over $\mathcal{O}_5$, $\Phi$ centralizer characterization, $\mathbb{F}_4$-symplectic 5-kernel collapse on $E_0[2]^2$, rational $R_5$ anchor root, and `P136_SMOOTH`/`P140_SMOOTH` checks. |
| `pqc_v3/track_g_cubic_klpt_and_hybrid/O7CubicKLPT.lean` | 689 | 18 | 18 | Cubic ring $\mathcal{O}_7^+$ integral-domain descent (`norm = 0 <-> x = 0`), totally-positive unit squaring $(\mathcal{O}_7^+)^* = (\mathcal{O}_7^*)^2$, Voronoi deep-hole check $R_3^2 = 53/28$, $B_p(\mathcal{O}_7^+)$ KLPT norm laws, and 88/130-bit prime congruences. |
| `pqc_v3/track_j_humbert7sign_prototype/Humbert7Sign.lean` | 582 | 16 | 16 | Two-ideal Cubic `SigningKLPT` CRT & conjugation norm recovery over $\mathcal{O}_7^+$, $H_8/S$ involutions, Bruhat soundness parameter inequalities, and 83/88/130-bit wire-size & prime checks. |
| `pqc_v3/track_k_humbertsign_2d_and_rust_signer/HumbertSign2D.lean` | 619 | 10 | 10 | Regular representation $\rho: \mathcal{O}_5 \to M_2(\mathbb{Z})$, 2D Kani verification diamond identities, $\det_{\mathcal{O}_5}$ symplectic scaling, unique 3-entry kernel-matrix recovery mod $2^e$, unit-pivot existence mod 2, and P151 wire-size inequalities. |
| `pqc_v4/track_n_humbertsign2d_v2/HumbertSign2Dv2.lean` | 472 | 10 | 10 | Brahmagupta–Fibonacci identity and linear recovery in $\mathcal{O}_5$, 9 verified Brahmagupta multipliers, dual-challenge Kani verification diamond, unit-pivot existence mod 2, and `P136_C115` parameter / `207 B` wire-size checks. |

### Tier C — Model-Restricted Algebraic Inequalities & Linear Decision-Tree Sanity Checks (1 file · 13 public theorems · 1,224 lines)

| File | Lines | Public Thms | `#print axioms` | Scope |
| :--- | ---: | ---: | ---: | :--- |
| `lean/DLPBarriers.lean` | 1,224 | 13 | 13 | Self-contained finite algebraic/combinatorial checks: (1) Semaev 1D-slice / oriented-system rational-exponent inequalities (assuming degree bounds); (2) abstract group $n$-torsion homomorphism vanishing & cocycle sums; (3) prime-modulus orbit transitivity (via Bézout `egcd`) & conditional root counting; (4) discrete $\ell^2$–$\ell^3$ Hölder inequality; (5) constructive $\ge \binom{B}{k}$ depth lower bound for linear equality decision trees deciding $k$-SUM over $\mathbb{Z}^B$. **Not an asymptotic ECDLP lower bound.** |

---

## 5. Independent Reproduction Commands

Verify any single file directly with stock Lean 4.36 (no `lake`, no Mathlib download required):

```bash
lean higher_genus_rm/Phi7QuarticRM.lean
lean pqc_v3/track_f_genus3_theta_eqs/H7Level2ThetaLocus.lean
lean pqc_v4/track_o_genus3_e2e_and_pq_web3/Genus3O7BridgeAndPQWallet.lean
```

Reproduce the exact canonical counts (`22` files, `16,306` lines, `270` public theorems, `270` `#print axioms`, `629` private helpers, `0 sorry`, `0 native_decide`) across the entire repository:

```bash
python3 - <<'PY'
import glob, os, re
files = sorted(glob.glob("**/*.lean", recursive=True))
lines = pub = priv = pax = 0
for f in files:
    raw = open(f).read()
    lines += len(raw.splitlines())
    txt = re.sub(r'/-.*?-/', '', raw, flags=re.S)
    txt = re.sub(r'--.*', '', txt)
    assert not re.search(r'\b(sorry|native_decide)\b', txt), f"Forbidden token in {f}"
    p = len(re.findall(r'^\s*(?:@\[[^\]]+\]\s+)?theorem\s+[A-Za-z0-9_.]+', txt, flags=re.M))
    r = len(re.findall(r'^\s*(?:@\[[^\]]+\]\s+)?private\s+theorem\s+[A-Za-z0-9_.]+', txt, flags=re.M))
    a = len(re.findall(r'^#print axioms\s+[A-Za-z0-9_.]+', txt, flags=re.M))
    assert p == a, f"Mismatch in {f}: pub={p} vs #print axioms={a}"
    pub += p; priv += r; pax += a
print(f"VERIFIED: {len(files)} files, {lines} lines, {pub} public theorems, {priv} private helpers, {pax} #print axioms.")
PY
```
