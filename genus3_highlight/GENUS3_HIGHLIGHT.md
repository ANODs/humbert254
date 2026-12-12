# Explicit Cubic Real Multiplication on Genus-3 Plane Quartics, Degree-10 Equations of $\mathcal{H}_7 \subset \mathbb{P}^7$, and the $\mathcal{O}_7^+$-`IdealToIsogeny` Bridge

Let $F_7 = \mathbb{Q}(\alpha)$ be the totally real cyclic cubic field of discriminant $49 = 7^2$, where $\alpha = 2\cos(2\pi/7)$ satisfies $\alpha^3 + \alpha^2 - 2\alpha - 1 = 0$, with ring of integers $\mathcal{O}_7^+ = \mathbb{Z}[\alpha]$ (narrow class number $h^+ = 1$, totally positive different generator $\delta_7 = 4 + 3\alpha + \alpha^2$, $N(\delta_7) = 49$). This note summarizes four independently verifiable algebraic-geometric and algorithmic results on the Hilbert modular threefold $\mathcal{H}_7$ of principally polarized abelian threefolds with real multiplication by $\mathcal{O}_7^+$.

**Reproducibility (`< 1 s`, pure Python 3 stdlib):**
```bash
python3 genus3_highlight/verify_genus3_math.py
```
All accompanying Lean 4.36 files compile standalone (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).

---

## 1. Explicit Cubic RM Correspondence $\phi_7$ on Smooth Plane Quartics

Let $Q_{E,T}(Z_1, Z_2, Z_3) = 0 \subset \mathbb{P}^2$ be the 12-term canonical smooth plane quartic associated to $(E, T)$ with division-polynomial invariants $u = p_2^2$, $p_3$, $p_{4h} = \psi_4(T)/\psi_2(T)$, and $p_5 = u^2 p_{4h} - p_3^3$.

**Theorem 1 (Direct Bidegree-$(2,1)$ Correspondence).** Define the 9-term polynomial $\Phi_7(Z; W) \in \mathbb{Z}[\alpha, u, p_3, p_{4h}][Z, W]$:
$$\begin{aligned}
\Phi_7(Z; W) =\;& u p_3\bigl(\alpha Z_1^2 W_3 + (\alpha^2+\alpha-1) Z_1 Z_3 W_1\bigr)
  + p_3^2\bigl(\alpha^2 Z_1 Z_2 W_2 + (\alpha^2-1) Z_2^2 W_1\bigr) \\
  &+ u p_{4h}\bigl(-\alpha Z_2 Z_3 W_1 + (\alpha^2-1) Z_1 Z_3 W_2 - Z_1 Z_2 W_3\bigr)
  + p_5\bigl(-Z_3^2 W_2 + (\alpha-1) Z_2 Z_3 W_3\bigr).
\end{aligned}$$
Over every commutative ring $R$ with $\alpha^3 + \alpha^2 - 2\alpha - 1 = 0$:
1. *Eigenaction and collinearity:* On $H^0(Q_{E,T}, \Omega^1)$, $\phi_7^*$ is diagonalized by $(Z_1, Z_2, Z_3)$ as $M_{\phi_7} = \operatorname{diag}(\alpha, \alpha^2-2, -\alpha^2-\alpha+1)$, and $\Phi_7(Z; M_{\phi_7} Z) \equiv 0$.
2. *Universal quartic preservation:* There exist an $\alpha$-independent quartic $A_1(Z)$ and an explicit bidegree-$(2,3)$ cofactor $B_1(Z; W)$ satisfying the antisymmetric syzygy
   $$A_1(Z)\,p_3 Q_{E,T}(W) - A_1(W)\,p_3 Q_{E,T}(Z) = B_1(Z; W)\,\Phi_7(Z; W) - B_1(W; Z)\,\Phi_7(W; Z).$$
   Thus for generic $P \in Q_{E,T}$, the line-conic intersection $L_P \cap C_P = \{\Phi_7(P; W) = \Phi_7(W; P) = 0\}$ cuts out the two image points $\phi_7(P) = P' + P''$ directly on $Q_{E,T}$, with basepoint $\phi_7([1:0:0]) = 2[1:0:0]$.

- **Superspecial witness:** At $p = 29 \equiv 1 \pmod 7$ with $(u, p_3, p_{4h}) = (1, 27, 24)$, $Q_{E,T}$ is smooth ($\Delta(E), \psi_7(T) \not\equiv 0 \pmod{29}$) with $\#Q_{E,T}(\mathbb{F}_{29}) = 30$ and $\#Q_{E,T}(\mathbb{F}_{29^2}) = 1016 = 29^2 + 1 + 6\cdot 29$ (Hasse–Weil maximal, $\chi_\pi(T) = (T^2+29)^3$), and $L_P \cap C_P \subset Q_{E,T}$ holds on all $30/30$ points for all three roots $\alpha \in \{3, 7, 18\} \subset \mathbb{F}_{29}$.
- **Lean 4:** [`higher_genus_rm/Phi7QuarticRM.lean`](../higher_genus_rm/Phi7QuarticRM.lean) (`phi7_eigenmatrix_charpoly_and_unit`, `phi7_collinear_with_eigenmap`, `phi7_preserves_quartic_syzygy`, `phi7_correspondence_maps_Q_to_Q`, `phi7_basepoint_O0`).

---

## 2. $\mathbb{F}_8$-Symplectic $135 \to 9$ Collapse and Theta-Characteristic Bijection

Because $x^3 + x^2 + 1$ is irreducible over $\mathbb{F}_2$, the prime $2$ is inert in $\mathcal{O}_7^+$ and $\mathcal{O}_7^+/(2) \cong \mathbb{F}_8$. For $(A, \lambda, \iota) \in \mathcal{H}_7$, the 2-torsion $A[2] \cong \mathbb{F}_8^2$ carries the $\mathbb{F}_8$-self-adjoint Weil pairing $\omega(u, v) = \operatorname{Tr}_{\mathbb{F}_8/\mathbb{F}_2}(u_1 v_2 + u_2 v_1)$.

**Theorem 2 (Symplectic Collapse and Line-Pair Bijection).**
1. Because squaring is surjective on $\mathbb{F}_8$, every 1-dimensional $\mathbb{F}_8$-subspace of $A[2]$ is $\omega$-isotropic. Among the $135$ maximal isotropic $(2,2,2)$-subgroups of $(\mathbb{F}_2^6, \omega)$, **exactly $9 = |\mathbb{P}^1(\mathbb{F}_8)|$** are $\phi_7$-stable, partitioning the $63$ nonzero 2-torsion points disjointly ($9 \times 7 = 63$). The superspecial $\mathcal{O}_7^+$-$(2,2,2)$ isogeny graph is therefore $9$-regular ($3$ bits/step non-backtracking), with Dedekind zeta value $\zeta_{F_7}(-1) = -1/21$ and Eichler mass constant $1/84$.
2. Among the $64 = 36 + 28$ quadratic forms $q_w(v) = \operatorname{Tr}_{\mathbb{F}_8/\mathbb{F}_2}(v_1 v_2) + \omega(w, v)$ polarizing $\omega$, every even theta characteristic vanishes identically on **exactly $2$** of the $9$ $\mathbb{F}_8$-lines and every odd theta characteristic vanishes on $0$, inducing a canonical bijection $\Theta_{\mathrm{even}} \leftrightarrow \binom{\mathbb{P}^1(\mathbb{F}_8)}{2}$ ($36 = \binom{9}{2}$).

- **Lean 4:** [`pqc_v2/track_b_genus3_pqc/Genus3CubicRMIsogeny.lean`](../pqc_v2/track_b_genus3_pqc/Genus3CubicRMIsogeny.lean) (`universal_f8_symplectic_lemma`, `nine_lines_properties`, `nonzero_v2_unique_line`, `even_theta_vanishes_on_exact_2_lines`, `unique_even_theta_per_line_pair`, `zeta_F7_minus_one_identity`).

---

## 3. Minimal Degree-10 Defining Equations of $\mathcal{H}_7 \subset \mathbb{P}^7$ and WHT-16 Step

Using the unimodular polarization Gram matrix $G = \bigl(\begin{smallmatrix} 1 & -1 & 2 \\ -1 & 2 & -3 \\ 2 & -3 & 6 \end{smallmatrix}\bigr)$ ($\det G = 1$, $G_{ij} = \operatorname{Tr}(\delta_7^{-1}\alpha^{i+j})$) and level-(2,4) theta-nulls $u_a(\tau) = \theta\bigl[\begin{smallmatrix} a/2 \\ 0 \end{smallmatrix}\bigr](0, 2\tau)$ ($a \in \mathbb{F}_2^3$), the projective symmetry group $G_{\mathcal{H}_7} \subset \operatorname{PGL}_8(\mathbb{C})$ is generated by the Frobenius permutation group $F_{21} = C_7 \rtimes C_3$ (`perm_alpha = [0,2,4,6,5,7,1,3]`, `perm_gal = [0,3,4,7,6,5,2,1]`), the diagonal $(\mathbb{Z}/4\mathbb{Z})^3$ translation phases $u_a \mapsto i^{a^T B_b a} u_a$, and the inversion $S = P_G H_8$ (`perm_G = [0,3,5,6,2,1,7,4]`, $S^2 = 8 I_8$).

**Proposition 3 (Degree-10 Defining Equations).** Exhaustive weight-space elimination shows $I_d(\mathcal{H}_7) = 0$ for $1 \le d \le 9$, while $\dim I_{10}(\mathcal{H}_7) = 72$ (vs. $0$ on generic $\mathcal{A}_3$, whose Coble hypersurface has degree $16$). In weight $(0,0,0)$, let $P_0(u) \in \mathbb{Z}[u_0,\dots,u_7]$ be the 49-term $C_7$-invariant polynomial with coefficients in $\{+1, \pm 2, +6\}$:
$$\begin{aligned}
P_0(u) =\;& \operatorname{Sym}_{C_7}(u_0^2 u_1^4 u_5^4)
  + 2\operatorname{Sym}_{C_7}(u_0^3 u_1^3 u_4 u_5 u_6^2)
  + 2\operatorname{Sym}_{C_7}(u_0^2 u_1^3 u_3 u_4^2 u_5 u_7)
  - 2\operatorname{Sym}_{C_7}(u_0 u_1^5 u_4 u_5 u_7^2) \\
  &- 2\operatorname{Sym}_{C_7}(u_0 u_1^4 u_2 u_4 u_5^2 u_6)
  + 2\operatorname{Sym}_{C_7}(u_0 u_1^3 u_2^2 u_4^3 u_5)
  + 6\operatorname{Sym}_{C_7}(u_1^3 u_3 u_4 u_5^2 u_6 u_7^2),
\end{aligned}$$
with $C_3$-conjugates $P_1(u) = P_0(u \circ \mathrm{perm}_{\mathrm{gal}})$ and $P_2(u) = P_1(u \circ \mathrm{perm}_{\mathrm{gal}})$ (147 pairwise disjoint monomials). The four integer equations
$$F_1 = P_0(u) - P_1(u), \quad F_2 = P_1(u) - P_2(u), \quad F_3 = P_0(Su) - P_1(Su), \quad F_4 = P_1(Su) - P_2(Su)$$
have Jacobian rank $4$ at generic points of $\mathcal{H}_7 \subset \mathbb{P}^7$ (cutting out codimension $4$, dimension $3$), vanish to $< 3.2\times 10^{-59}$ at 60-digit precision over $\mathbb{C}$, and over $\mathbb{F}_{p^2}$ at $p = 91\cdot 2^{81} - 1$ vanish identically on all $9/9$ valid $\mathcal{O}_7^+$-isogenous codomains while rejecting all $56/56$ non-$\mathcal{O}_7^+$ complementary $(2,2,2)$-steps (`0/56` vanish for any of the $16$ sign assignments). Bucketing the $147$ monomials by the 4-bit parity of $(u_3, u_5, u_6, u_7)$ recovers the unique codomain sign via one 16-point Walsh–Hadamard transform $H_{16}$.

- **Lean 4:** [`pqc_v3/track_f_genus3_theta_eqs/H7Level2ThetaLocus.lean`](../pqc_v3/track_f_genus3_theta_eqs/H7Level2ThetaLocus.lean) (`p012_symmetries`, `p012_weight_zero_and_disjoint`, `humbert_diagonal_curve_lies_on_H7`, `evalMon_applySignMask`, `wht16_delta_exact`, `wht8_convolution_ring`).
- **Cubic $\mathcal{O}_7^+$-KLPT foundations:** [`pqc_v3/track_g_cubic_klpt_and_hybrid/O7CubicKLPT.lean`](../pqc_v3/track_g_cubic_klpt_and_hybrid/O7CubicKLPT.lean) (`fundamental_units_and_sign_surjectivity` establishing $(\mathcal{O}_7^+)^* = (\mathcal{O}_7^*)^2$, `voronoi_deep_hole_exact_53_over_28` certifying $R_3^2 = 53/28$, `cornacchia_zero_unit_obstruction`, `klpt_witness_norm_exact`).

---

## 4. Unimodular Cholesky RM Bridge and $\mathcal{O}_7^+$-`IdealToIsogeny`

From the unimodular Cholesky factorization $G = U_{\mathrm{chol}}^T U_{\mathrm{chol}}$ with $U_{\mathrm{chol}} = \bigl(\begin{smallmatrix} 1 & -1 & 2 \\ 0 & 1 & -1 \\ 0 & 0 & 1 \end{smallmatrix}\bigr) \in \operatorname{SL}_3(\mathbb{Z})$, conjugating the companion matrix $A_\alpha$ yields the symmetric tridiagonal integer matrix
$$\Phi_7^{\mathrm{orth}} := U_{\mathrm{chol}} A_\alpha U_{\mathrm{chol}}^{-1} = \begin{pmatrix} -1 & 1 & 0 \\ 1 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix} \in \operatorname{Sym}_3(\mathbb{Z}), \qquad (\Phi_7^{\mathrm{orth}})^3 + (\Phi_7^{\mathrm{orth}})^2 - 2\Phi_7^{\mathrm{orth}} - I_3 = 0.$$
Because $\Phi_7^{\mathrm{orth}}$ is symmetric and commutes with $\operatorname{diag}(a, a, a)$ for every $a \in \operatorname{End}(E_0)$ ($E_0: y^2 = x^3 + x$), it equips $A_0 = E_0^3$ with a Rosati-invariant $\mathcal{O}_7^+$-action satisfying $\operatorname{End}_{\mathcal{O}_7^+}(E_0^3) = \operatorname{End}(E_0) \otimes_{\mathbb{Z}} \mathcal{O}_7^+$. At $p = 91\cdot 2^{81} - 1$ ($88$-bit, $v_2(p+1) = 81$, $p \equiv 27 \pmod{28}$), translating two equivalent left $\mathcal{O}_0$-ideals $I_1 \sim I_2$ of norm $2^{70}$ that diverge at step $0$ ($b_0 = 4$ vs. $7$) via balanced-tree Lubicz–Robert doubling and WHT-16 steps lands on two distinct projective points $u_1 \neq u_2 \in \mathcal{H}_7(\mathbb{F}_{p^2})$ (`0/36` vanishing even theta-nulls) with identical $\operatorname{Sp}_6(\mathbb{Z})$-invariant $\theta_e^8$ vertex digest $\mathcal{I}(u_1) = \mathcal{I}(u_2)$ (`2.241 ms` in Rust on Apple M4 Pro; bit-exact Python replay in `verify_genus3_math.py`).

- **Lean 4 & Code:** [`pqc_v4/track_o_genus3_e2e_and_pq_web3/Genus3O7BridgeAndPQWallet.lean`](../pqc_v4/track_o_genus3_e2e_and_pq_web3/Genus3O7BridgeAndPQWallet.lean) (`cholesky_unimodular_factorization`, `phi7_orth_symmetric_and_cubic`, `phi7_commutes_with_diag_noncomm`, `e0_3_f8_symplectic_isotropy_and_partition`, `p88_smooth_split_certified`), [`o7_ideal_to_isogeny.py`](../pqc_v4/track_o_genus3_e2e_and_pq_web3/o7_ideal_to_isogeny.py), [`o7_bridge_vectors.json`](../pqc_v4/track_o_genus3_e2e_and_pq_web3/o7_bridge_vectors.json).

---

## 5. Open Problems

1. **Genus-3 Split-Locus Cryptanalysis (cf. Wesolowski, IACR ePrint 2026/1486):** Recent structural reductions on superspecial abelian varieties exploit proximity to or explicit endomorphisms on split loci (such as $E_0^g$). Determining whether split-locus / endomorphism-ring attacks extend to the $\mathcal{O}_7^+$-restricted 9-regular graph on $\mathcal{H}_7$ — and quantifying the security impact of split vs. inert primes $p$ in $F_7$ — remains an open cryptanalytic problem.
2. **6D-Kani Isogenies in $\mathbb{P}^{63}$ for General-Norm Signatures:** While $2^e$-norm $\mathcal{O}_7^+$-isogenies run in $\mathbb{P}^7(\mathbb{F}_{p^2})$ via `step_h7`, verifying general-norm $\mathcal{O}_7^+$-isogenies for compact genus-3 signatures (analogous to 4D-Kani in $\mathbb{P}^{15}$ for genus 2) requires 6-dimensional Kani embeddings in $\mathbb{P}^{63}$ ($64$ level-2 theta coordinates), whose explicit gluing, constant-time arithmetic, and concrete parameter trade-offs remain open.
3. **Global Scheme-Theoretic Generation of $I(\mathcal{H}_7)$:** Establishing by an exact commutative-algebraic proof (beyond Jacobian rank $4$ and the 72-dimensional $G_{\mathcal{H}_7}$-orbit at degree $10$) whether the $G_{\mathcal{H}_7}$-orbit of $F_1 = P_0 - P_1$ generates the full saturated homogeneous ideal of $\mathcal{H}_7 \subset \mathbb{P}^7$, or whether higher-degree generators are needed to cut out $\mathcal{H}_7$ globally without excess components.
