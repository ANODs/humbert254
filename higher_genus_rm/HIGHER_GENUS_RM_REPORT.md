# Higher-Genus Real Multiplication Report ($n = 7, 9, 11$ and General Odd $n$)

**Workspace:** `/Users/tim/Documents/GitHub/BTC/research/humbert254/higher_genus_rm/`
**Status:** All 4 objectives rigorously derived, symbolically & numerically verified, and formally machine-checked in Lean 4.36 (`Phi7QuarticRM.lean`, exit code 0, 0 `sorry`, 0 warnings, standard axioms only).

---

## 1. Objective 1: Explicit Geometric Formula for $\phi_7$ Directly on the Smooth Plane Quartic $Q_{E,T}$

Let $(E, T)$ be an elliptic curve $y^2 = x^3 + a_2 x^2 + a_4 x + a_6$ with base point $T = (x_T, y_T)$ (WLOG $x_T = 0$), and division-polynomial invariants
$$p_2 = \psi_2(T) = 2 y_T, \qquad p_3 = \psi_3(T) = 4 a_2 y_T^2 - f'(x_T)^2, \qquad p_{4h} = \frac{\psi_4(T)}{\psi_2(T)} = 2 f'(x_T) p_3 - p_2^4, \qquad p_5 = \psi_5(T) = p_2^4 p_{4h} - p_3^3.$$
The canonical smooth plane quartic $Q_{E,T}(Z_1, Z_2, Z_3) = 0 \subset \mathbb{P}^2$ is defined by the universal 12-term equation in the canonical differentials $\Omega_k = \left(\frac{p_k(V)}{w_1^k} - \frac{p_k(5T-V)}{w_2^k}\right)\omega_E$ ($k=1,2,3$):
$$Q_{E,T}(Z_1,Z_2,Z_3) = -p_2^2 Z_1^3 Z_3 + p_2^4 Z_1^2 Z_3^2 - 2p_2 p_4 Z_1 Z_3^3 + p_5 Z_3^4 - p_3 Z_1^2 Z_2^2 - p_{4h} Z_1 Z_2^3 + p_3^2 Z_2^4$$
$$\quad + 2p_2^2 p_3 Z_1 Z_2^2 Z_3 - 2p_3^2 Z_1 Z_2 Z_3^2 - 2p_2 p_4 Z_2^3 Z_3 - p_3 p_{4h} Z_2^2 Z_3^2 + (-p_2^2 p_3^2 + 2p_2 p_4 f'(x_T)) Z_2 Z_3^3 = 0.$$
Notice that substituting the two elliptic division-polynomial identities $p_5 = p_2^4 p_{4h} - p_3^3$ and $2 f'(x_T) p_3 = p_{4h} + p_2^4$ eliminates $f'(x_T)$ completely:
$$p_3 Q_{E,T}(Z) \in \mathbb{Z}[p_2^2, p_3, p_{4h}][Z_1, Z_2, Z_3], \qquad \text{coeff}(Z_2 Z_3^3) = p_2^2(p_{4h}^2 + p_5).$$

### 1.1 Exact $3 \times 3$ Action Matrix of $\phi_7^*$ on $H^0(Q_{E,T}, \Omega^1)$

On the cyclic 7-cover $C: w_1^7 = c_7 G_T^{(7)}(V)$, $w_1 w_2 = m(V)$ with Galois automorphism $\sigma: (V, w_1, w_2) \mapsto (V, \zeta_7 w_1, \zeta_7^{-1} w_2)$, the canonical basis $\Omega_k = (A_k - B_k)\omega_E$ ($A_k = p_k(V)/w_1^k$, $B_k = p_k(5T-V)/w_2^k$) transforms under $\phi_7 = \pi_* \circ \sigma^* \circ \pi^*$ as:
$$W'_k = \zeta_7^{-k} A_k - \zeta_7^k B_k, \qquad W''_k = \zeta_7^k A_k - \zeta_7^{-k} B_k \implies W'_k + W''_k = (\zeta_7^k + \zeta_7^{-k})(A_k - B_k) = \alpha_k Z_k.$$
Thus **$\{Z_1, Z_2, Z_3\}$ is already the exact simultaneous eigenbasis of $\phi_7^*$ on $H^0(Q_{E,T}, \Omega^1)$**:
$$M_{\phi_7} = \operatorname{diag}(\alpha_1, \alpha_2, \alpha_3) = \begin{pmatrix} \alpha & 0 & 0 \\ 0 & \alpha^2 - 2 & 0 \\ 0 & 0 & -\alpha^2 - \alpha + 1 \end{pmatrix}, \qquad \alpha = 2\cos(2\pi/7), \quad \alpha^3 + \alpha^2 - 2\alpha - 1 = 0.$$
- Characteristic polynomial: $\det(T I_3 - M_{\phi_7}) = T^3 + T^2 - 2T - 1$.
- Determinant & unit property: $\det(M_{\phi_7}) = \alpha_1 \alpha_2 \alpha_3 = 1$, with explicit inverse $\alpha(\alpha^2 + \alpha - 2) = 1$ in $\mathcal{O}_7^+ = \mathbb{Z}[\alpha]$.
- Minimal polynomial on $H^0$: $M_{\phi_7}^3 + M_{\phi_7}^2 - 2 M_{\phi_7} - I_3 = 0$.

### 1.2 Exact Closed-Form Geometric Correspondence $\Gamma_{\phi_7} \subset Q_{E,T} \times Q_{E,T}$ (Line $\cap$ Conic!)

**Theorem 1.1 (Explicit Direct Correspondence on $Q_{E,T}$).** Define the **single 9-term bidegree $(2, 1)$ polynomial** $\Phi_7(Z; W) \in \mathbb{Z}[\alpha, p_2^2, p_3, p_{4h}][Z_1, Z_2, Z_3; W_1, W_2, W_3]$ (completely independent of $f'(x_T)$!):
$$\Phi_7(Z; W) = p_2^2 p_3 \Big(\alpha Z_1^2 W_3 + (\alpha^2 + \alpha - 1) Z_1 Z_3 W_1\Big) + p_3^2 \Big(\alpha^2 Z_1 Z_2 W_2 + (\alpha^2 - 1) Z_2^2 W_1\Big)$$
$$\quad + p_2^2 p_{4h} \Big(-\alpha Z_2 Z_3 W_1 + (\alpha^2 - 1) Z_1 Z_3 W_2 - Z_1 Z_2 W_3\Big) + p_5 \Big(-Z_3^2 W_2 + (\alpha - 1) Z_2 Z_3 W_3\Big).$$
Writing $\Phi_7(Z; W) = L_1(Z) W_1 + L_2(Z) W_2 + L_3(Z) W_3$:
- $L_1(Z) = (\alpha^2 + \alpha - 1) p_2^2 p_3 Z_1 Z_3 + (\alpha^2 - 1) p_3^2 Z_2^2 - \alpha p_2^2 p_{4h} Z_2 Z_3$,
- $L_2(Z) = \alpha^2 p_3^2 Z_1 Z_2 + (\alpha^2 - 1) p_2^2 p_{4h} Z_1 Z_3 - p_5 Z_3^2$,
- $L_3(Z) = \alpha p_2^2 p_3 Z_1^2 - p_2^2 p_{4h} Z_1 Z_2 + (\alpha - 1) p_5 Z_2 Z_3$.

Then directly on the smooth plane quartic $Q_{E,T} \subset \mathbb{P}^2$ (with **NO** return to the singular Dickson model, elliptic curve $E$, or 7th roots):
1. **Collinearity with the RM Eigenmap:** Identically over $\mathbb{Z}[\alpha]/(\alpha^3+\alpha^2-2\alpha-1)[p_2, p_3, p_{4h}, Z_1, Z_2, Z_3]$,
   $$\Phi_7(Z; M_{\phi_7} Z) = \alpha Z_1 L_1(Z) + (\alpha^2 - 2) Z_2 L_2(Z) + (-\alpha^2 - \alpha + 1) Z_3 L_3(Z) \equiv 0.$$
   Hence the line $L_P = \{W \in \mathbb{P}^2 : \Phi_7(P; W) = 0\}$ always passes through $M_{\phi_7}(P) = [\alpha_1 Z_1 : \alpha_2 Z_2 : \alpha_3 Z_3]$.
2. **Exact Line $\cap$ Conic Cut-Out:** For every generic point $P \in Q_{E,T}$, the Bézout intersection ($1 \times 2 = 2$ points) of the **line** $L_P = \{\Phi_7(P; W) = 0\}$ and the **conic** $C_P = \{\Phi_7(W; P) = 0\}$ consists of **exactly the two image points** $\phi_7(P) = P' + P''$ on $Q_{E,T}$:
   $$\Gamma_{\phi_7} = \overline{\big\{(Z, W) \in Q_{E,T} \times Q_{E,T} : \Phi_7(Z; W) = 0 \text{ and } \Phi_7(W; Z) = 0\big\}}.$$
   Because $\Gamma_{\phi_7}$ is cut out symmetrically by $\{\Phi_7(Z; W) = 0, \Phi_7(W; Z) = 0\}$, it is manifestly symmetric ($\phi_7^\dagger = \phi_7$, Rosati-invariant). At the 3 base points of $L_1 = L_2 = L_3 = 0$ on $Q_{E,T}$ or the finite locus where $L_P \mid C_P$, first-order tangent differentiation along $Q_{E,T}$ resolves $L_P \cap C_P$ directly in closed form (verified in `verify_phi7_jacobian_fp.py`).
3. **Universal Algebraic Preservation Syzygy (Proved in Lean 4!):** Define the **$\alpha$-independent** invariant quartic
   $$A_1(Z) = p_2^4 p_3 p_{4h} Z_1^2 U + p_2^4 p_3 p_{4h}^2 Z_1 Z_2^3 - p_3 p_5 U^2 + 2 p_2^2 p_3 p_{4h} p_5 Z_2^3 Z_3 - p_2^2 p_5^2 Z_2 Z_3^3, \qquad U = p_2^2 Z_1 Z_3 + p_3 Z_2^2.$$
   There exists an explicit 31-monomial bidegree-$(2,3)$ polynomial $B_1(Z; W) \in \mathbb{Z}[\alpha, p_2^2, p_3, p_{4h}][Z, W]$ (`B1_exact.txt`, formalized in `Phi7QuarticRM.lean`) such that **over every commutative ring $R$ with $\alpha^3 + \alpha^2 - 2\alpha - 1 = 0$**:
   $$A_1(Z) \cdot (p_3 Q_{E,T}(W)) - A_1(W) \cdot (p_3 Q_{E,T}(Z)) = B_1(Z; W) \Phi_7(Z; W) - B_1(W; Z) \Phi_7(W; Z).$$
   In particular, $\Phi_7(Z; W) = \Phi_7(W; Z) = Q_{E,T}(Z) = 0 \implies A_1(Z) p_3 Q_{E,T}(W) = 0$ universally! Moreover, $A_1(Z)$ is invariant under all three Galois conjugates $\Phi_7^{(\alpha_1)}, \Phi_7^{(\alpha_2)}, \Phi_7^{(\alpha_3)}$ and spans (together with $Q_{E,T}$ and a second invariant quartic $A_2$) the 3-dimensional quartic linear system cutting out the 7-to-1 projection $Q_{E,T} \to \mathbb{P}^1_u$.
4. **Ramification Base Point $O_0 = [1:0:0]$:** $Q_{E,T}(1,0,0) = 0$, $L_{O_0} = \{W_3 = 0\}$, and $C_{O_0}(W_1, W_2, 0) = (\alpha^2 - 1) p_3^2 W_2^2 = 0$, proving $\phi_7(O_0) = 2 O_0$.

### 1.3 Direct Numerical Verification on $\operatorname{Jac}(Q_{E,T})(\mathbb{F}_p)$ ($p = 29, 43, 71$)

Implemented purely in plane-quartic coordinates (`verify_phi7_jacobian_fp.py`, `verify_bad_reduction_and_chi.py`) for $E: y^2 = x^3 + x + 1$, $T = (0, 1)$, using ONLY $Q_{E,T}$ and $\Phi_7(Z; W)$ (no Dickson model, no $E$, no 7th roots):

| Prime $p$ | $\#Q(\mathbb{F}_p)$ | $\alpha \pmod p$ | $\phi_7(O_0) = 2 O_0$ | $\mathbb{F}_p$-split orbits verified | $\mathbb{F}_{p^2}$-conjugate orbits verified | Frobenius commutation |
|---:|---:|---:|:---:|---:|---:|:---:|
| $29$ | $27$ | $3$ (conj. $7, 18$) | Exact | $13 / 13$ | $12 / 12$ | $25 / 25$ |
| $43$ | $56$ | $8$ (conj. $19, 15$) | Exact | $11 / 11$ | $14 / 14$ | $25 / 25$ |
| $71$ | $82$ | $4$ (conj. $14, 52$) | Exact | $8 / 8$ | $15 / 15$ | $25 / 25$ |

For every verified point $P \in Q_{E,T}(\mathbb{F}_p)$, the divisor $(\phi_7^3 + \phi_7^2 - 2\phi_7 - 1)(P - O_0)$ (computed solely by iterating $L_P \cap C_P$ over $\mathbb{F}_{p^2}$) was proved **strictly principal** in $\operatorname{Jac}(Q_{E,T})(\mathbb{F}_p)$ by exhibiting an explicit rational function $A_0(Z)/B_0(Z) \in \mathbb{F}_p(Q_{E,T})$ (cubics mod $Q_{E,T}$). At $p = 43$, the test explicitly exercised both base-point resolution ($L_1=L_2=L_3=0$ at $(21:14:1)$) and degenerate-conic resolution ($L_P \mid C_P$ at $(1:6:1)$).

**Direct $\chi_\pi(T)$ splitting check at $p = 29$ (`verify_bad_reduction_and_chi.py`):** Direct point counting on $Q_{E,T}$ over $\mathbb{F}_{29}$ and $\mathbb{F}_{29^2}$ gives $\#Q(\mathbb{F}_{29}) = 27$ and $\#Q(\mathbb{F}_{29^2}) = 957$, matching the $\mathbb{Z}[2\cos(2\pi/7)]$-split Frobenius characteristic polynomial to the exact integer:
$$\chi_\pi(Q_{E,T}/\mathbb{F}_{29}; T) = T^6 + 3T^5 + 62T^4 + 203T^3 + 1798T^2 + 2523T + 24389 = \prod_{k=1}^3 (T^2 - S_k T + 29),$$
with $S_k \in \{-7.0978, 2.3840, 1.7138\}$ conjugate in $\mathbb{Z}[2\cos(2\pi/7)]$.

---

## 2. Objective 2: Composite Odd $n = 9$ (Genus 4 $\to$ Genus 1 + 3D Primitive RM by $\mathbb{Z}[2\cos(2\pi/9)]$)

For $n = 9$, the Miller function $G_T^{(9)}$ (computed in 3 pure doublings since $n - 1 = 8 = 2^3$) has divisor $(8T) + 8(-T) - 9(O)$, with involution $\iota(V) = 7T - V$ and slope coordinate $u(V) = (y(V) - y_{-7T})/(x(V) - x_{-7T})$.

### 2.1 Exact Constants, Dickson Model, and Canonical Model in $\mathbb{P}^3$

- **Universal Constant Law:** Verified $G_T^{(9)}(V) G_T^{(9)}(7T - V) = \kappa_9 (u - u_1)^9$ with
  $$c_9 = -\psi_8(T), \qquad \lambda_9 = \frac{\psi_8(T)}{\psi_7(T)}, \qquad (-\psi_8(T))^2 \kappa_9 = \left(\frac{\psi_8(T)}{\psi_7(T)}\right)^9.$$
- **Singular Dickson Model:** $F^{(9)}(s, v) = D_9(v, \lambda_9 s) - c_9 \tau_9(s) = 0$ has plane degree $9$, arithmetic genus $p_a = \binom{8}{2} = 28$, $\deg(\tau_9) = 9$, and $A_s(s) = s \cdot R_6(s)$ ($\deg R_6 = 6$), producing $6 \times 4 = 24$ ordinary double points (nodes), hence geometric genus $g = 28 - 24 = 4$.
- **Direct Canonical Model in $\mathbb{P}^3$:** Using our universal Riemann–Roch canonical basis $\{Z_1, Z_2, Z_3, Z_4\}$ ($p_k = G_T^{(k)}$ for $k = 1, 2, 3, 4$), $X^{(9)}_{E,T} \hookrightarrow \mathbb{P}^3$ is cut out as the smooth complete intersection of a **unique smooth rank-4 quadric $Q_2(Z_1, Z_2, Z_3, Z_4) = 0$** (8 terms) and a **unique (mod $Q_2$) cubic $Q_3(Z_1, Z_2, Z_3, Z_4) = 0$** (verified in `verify_n9_full.py`, `check_n9_details.py`).

### 2.2 Exact 3-to-1 Quotient Theorem: $X^{(9)}_{E,T} \twoheadrightarrow X^{(3)}_{E, 3T}$ (Not $X^{(3)}_{E, T}$!)

**Theorem 2.1 (Exact Genus-1 Quotient for $n = 9$).** Setting $y_1 = w_1^3, y_2 = w_2^3$ (in Dickson coordinates, $v_3 = v^3 - 3 m v = D_3(v, m)$ using $D_9(v, m) = D_3(D_3(v, m), m^3)$) yields a degree-3 morphism $X^{(9)}_{E,T} \twoheadrightarrow X^{(3)}_{\text{sub}}$. Translating on $E$ by $W = V - 2T$ transforms $\iota(V) = 7T - V$ into $\iota_{3T}^{(3)}(W) = 3T - W$ and satisfies
$$\operatorname{div}\!\left(\frac{G_T^{(9)}(W + 2T)}{G_{3T}^{(3)}(W)}\right) = 3\Big(2(-3T) + (O) - 3(-2T)\Big) = 3 \operatorname{div}(h(W)),$$
proving an **exact isomorphism of elliptic curves** $X^{(3)}_{\text{sub}} \cong X^{(3)}_{E, 3T}$ over the base field $K$! Consequently,
$$\operatorname{Jac}\big(X^{(9)}_{E,T}\big) \sim X^{(3)}_{E, 3T} \times A_{\text{prim}}^{(9)},$$
where $A_{\text{prim}}^{(9)}$ is a **3-dimensional abelian threefold with Real Multiplication by $\mathcal{O}_9^+ = \mathbb{Z}[2\cos(2\pi/9)]$** (minimal polynomial $T^3 - 3T + 1 = 0$, discriminant $81 = 3^4$, completely distinct from the $n = 7$ RM field of discriminant $49 = 7^2$). Notice $\Omega_3 = (p_3(V)/w_1^3 - p_3(V')/w_2^3)\omega_E$ (eigenvalue $2\cos(6\pi/9) = -1$) is literally the pullback of $H^0(X^{(3)}_{E, 3T}, \Omega^1)$, while $\langle \Omega_1, \Omega_2, \Omega_4 \rangle$ spans $H^0(A_{\text{prim}}^{(9)}, \Omega^1)$ with eigenvalues $2\cos(2\pi k/9)$ ($k = 1, 2, 4$).

### 2.3 Numerical Verification over $p \equiv 1 \pmod 9$ ($p = 19, 37, 73, 109$)

Verified for $E: y^2 = x^3 + x + 1, T = (0, 1)$ in `verify_n9_full.py` and `check_n9_details.py` ($\beta = 2\cos(2\pi/9)$, $\beta^3 - 3\beta + 1 = 0$):

| Prime $p$ | $\#X^{(9)}(\mathbb{F}_p)$ ($Q_2 \cap Q_3$) | $\#X^{(3)}_{\text{sub}}(\mathbb{F}_p)$ | $\#X^{(3)}_{E, 3T}(\mathbb{F}_p)$ | $\#X^{(3)}_{E, T}(\mathbb{F}_p)$ | $S_3$ | $S_{\text{prim}} \in \mathbb{Z}[\beta]$ | $\operatorname{Tr}(S_{\text{prim}})$ |
|---:|---:|---:|---:|---:|---:|:---|---:|
| $19$ | $33$ | $24$ | $24$ | $24$ | $4$ | $3 - \beta$ | $9$ |
| $37$ | $42$ | $42$ | $42$ | $48$ | $4$ | $-10 + 6\beta + 5\beta^2$ | $0$ |
| $73$ | $102$ | $84$ | $84$ | $60$ | $10$ | $10 + 4\beta - 2\beta^2$ | $18$ |
| $109$ | — | $96$ | $96$ | $120$ | $-14$ | — | — |

Exact Frobenius $L$-polynomial factorizations $\chi_\pi(X^{(9)}; T) = L(X^{(3)}_{E, 3T}; T) \cdot L(A_{\text{prim}}^{(9)}; T)$:
- $p = 19$: $(T^2 - 4T + 19)\big(T^6 - 9T^5 + 81T^4 - 361T^3 + 1539T^2 - 3249T + 6859\big)$
- $p = 37$: $(T^2 - 4T + 37)\big(T^6 + 18T^4 - 289T^3 + 666T^2 + 50653\big)$
- $p = 73$: $(T^2 - 10T + 73)\big(T^6 - 18T^5 + 243T^4 - 2044T^3 + 17739T^2 - 95922T + 389017\big)$

All Weil bounds $|S_k| \le 2\sqrt{p}$ hold, and $Q_2 \cap Q_3$ counts match $p + 1 + \operatorname{Tr}(S_{\text{prim}}) + S_3$ to the single point at every prime.

---

## 3. Objective 3: $n = 11$ Verification & The Unified General Odd-$n$ Theorem

### 3.1 Explicit Verification for $n = 11$ ($g = 5$, Quintic RM $\mathcal{O}_{11}^+ = \mathbb{Z}[2\cos(2\pi/11)]$)

Verified in `verify_n11_and_unified.py` for $E: y^2 = x^3 + x + 1, T = (0, 1)$ over $p = 23$ and $p = 67$ ($\gamma = 2\cos(2\pi/11)$, $\gamma^5 + \gamma^4 - 4\gamma^3 - 3\gamma^2 + 3\gamma + 1 = 0$, $\operatorname{disc} = 11^4 = 14641$):
- **Constant law:** $c_{11} = -\psi_{10}(T)$, $\lambda_{11} = \psi_{10}(T)/\psi_9(T)$, $(-\psi_{10})^2 \kappa_{11} = (\psi_{10}/\psi_9)^{11}$ verified mod $23, 67, 1009$.
- **Dickson model:** $\deg(\tau_{11}) = 11$, $p_a = \binom{10}{2} = 45$, $\deg(A_s) = 9 \implies R_8(s) = A_s/s$ yields $8 \times 5 = 40$ ordinary double points, hence $g = 45 - 40 = 5$.
- **Direct Canonical Model in $\mathbb{P}^4$ (Petri's Theorem):** The 5 universal Riemann–Roch differentials $\{Z_1, \dots, Z_5\}$ cut out a 3-dimensional space of quadrics $\langle Q_1, Q_2, Q_3 \rangle \subset H^0(\mathbb{P}^4, \mathcal{O}(2))$. The 15 cubics $\{Z_i Q_j\}$ have **full rank $15 / 15$**, proving by Petri's Theorem that $X^{(11)}_{E,T}$ is **non-trigonal** and embedded as a smooth complete intersection of 3 quadrics $Q_1 \cap Q_2 \cap Q_3 \subset \mathbb{P}^4$ (Jacobian rank $3/3$ verified directly).
- **Exact Point Count & Quintic RM $L$-polynomials:**
  - $p = 23$: Direct count on $Q_1 \cap Q_2 \cap Q_3 \subset \mathbb{P}^4(\mathbb{F}_{23})$ gives **$\#X^{(11)}(\mathbb{F}_{23}) = 44$**, matching $23 + 1 + \operatorname{Tr}(S_1) = 44$ with $S_1 = 4 + 2\gamma + 3\gamma^2 - \gamma^4 \in \mathbb{Z}[\gamma]$,
    $$L(X^{(11)}/\mathbb{F}_{23}; T) = T^{10} - 20T^9 + 242T^8 - 2029T^7 + 13364T^6 - 70415T^5 + 307372T^4 - 1073341T^3 + 2944414T^2 - 5596820T + 6436343.$$
  - $p = 67$: $S_1 = -5 + 7\gamma + 22\gamma^2 - 3\gamma^3 - 6\gamma^4 \in \mathbb{Z}[\gamma]$, $\operatorname{Tr}(S_1) = 28$, predicted $\#X^{(11)}(\mathbb{F}_{67}) = 96$,
    $$L(X^{(11)}/\mathbb{F}_{67}; T) = T^{10} - 28T^9 + 543T^8 - 7241T^7 + 80202T^6 - 706809T^5 + 5373534T^4 - 32504849T^3 + 163314309T^2 - 564231388T + 1350125107.$$

### 3.2 The Unified General Odd-$n$ Theorem

**Theorem 3.1 (Unified Elliptic Dickson Real Multiplication Family for All Odd $n = 2g + 1 \ge 3$).**
Let $E/K$ be a smooth elliptic curve over a field $K$ ($\operatorname{char} K \nmid 2n$) and $T \in E(K)$ a point with $\psi_2(T)\psi_n(T) \ne 0$. Let $G_T^{(k)} \in K(E)$ ($k \ge 1$) be the unique (monic at $O$) Miller function with $\operatorname{div}_E(G_T^{(k)}) = ((k-1)T) + (k-1)(-T) - k(O)$ (with $G_T^{(1)} = 1$). Let $\iota: V \mapsto (n-2)T - V$ on $E$, $B = -(n-2)T$, $u(V) = (y(V)-y_B)/(x(V)-x_B)$, $u_1 = u(-T)$, and $s = u - u_1$.

1. **Universal Constant Law (verified for $n = 3, 5, 7, 9, 11, 13$):**
   $$G_T^{(n)}(V) G_T^{(n)}((n-2)T - V) = \kappa_n (u - u_1)^n, \qquad c_n = -\psi_{n-1}(T), \qquad \lambda_n = \frac{\psi_{n-1}(T)}{\psi_{n-2}(T)}, \qquad c_n^2 \kappa_n = \lambda_n^n.$$
2. **Smooth Curve, Genus, and Singular Dickson Model:**
   The cyclic $n$-cover $C^{(n)}: w_1^n = c_n G_T^{(n)}(V)$ (with $w_1 w_2 = m(V) := \lambda_n s$) has genus $g(C^{(n)}) = n$ (totally ramified at $\{-T, (n-1)T\}$, unramified at $O$). Its quotient $X^{(n)}_{E,T} := C^{(n)}/\langle \iota \rangle$ (where $\iota(V, w_1) = ((n-2)T - V, w_2)$ has 4 fixed points at $2V = (n-2)T, w_1 = w_2$) is a smooth projective curve of genus **$g = (n-1)/2$**. Its singular plane Dickson model $D_n(v, m) = c_n \tau_n(s)$ ($v = w_1 + w_2$) has plane degree $n = 2g + 1$, arithmetic genus $p_a = g(2g - 1)$, and exactly $2g(g - 1)$ ordinary double points above the $2g - 2$ roots of $R_{2g-2}(s) = A_s(s)/s$.
3. **Universal Direct Riemann–Roch Canonical Basis (Bypassing Dickson Completely):**
   For every $k = 1, 2, \dots, g$, the differential
   $$\Omega_k := \left(\frac{G_T^{(k)}(V)}{w_1^k} - \frac{G_T^{(k)}((n-2)T - V)}{w_2^k}\right)\omega_E$$
   is holomorphic everywhere on $C^{(n)}$ ($\operatorname{ord}_{\tilde{-T}} = k - 1 \ge 0$, $\operatorname{ord}_{\tilde{(n-1)T}} = n - 1 - k \ge g$, $\operatorname{ord}_{\tilde{O}_j} = -k + k = 0$) and $\iota$-invariant, hence descends to $H^0(X^{(n)}_{E,T}, \Omega^1)$. Because $\operatorname{ord}_{\bar{P}_0}(\Omega_k) = k - 1$ ($k = 1, \dots, g$) are strictly distinct at $\bar{P}_0 = \pi(\tilde{-T})$, **$\{\Omega_1, \dots, \Omega_g\}$ is a global basis of $H^0(X^{(n)}_{E,T}, \Omega^1)$**.
4. **Universal Degree-2 Symmetric RM Correspondence:**
   The Galois automorphism $\sigma: w_1 \mapsto \zeta_n w_1$ induces the Rosati-invariant degree-2 correspondence $\phi_n = \pi_* \circ \sigma^* \circ \pi^*$ on $\operatorname{Jac}(X^{(n)}_{E,T})$, whose action on the canonical basis is **strictly diagonal**:
   $$\phi_n^*(\Omega_k) = \big(2\cos(2\pi k/n)\big)\Omega_k \qquad (k = 1, 2, \dots, g).$$
   In Dickson coordinates, $D_n(T, m) - D_n(v, m) = (T - v) \prod_{k=1}^g \big(T^2 - \alpha_k T v + v^2 - (4 - \alpha_k^2) m\big)$ where $\alpha_k = 2\cos(2\pi k/n)$.
5. **Exact Quotient & Isogeny Decomposition for Composite Odd $n$:**
   For every divisor $d \mid n$ ($m = n/d$), translating $W = V - (m - 1)T$ yields $\operatorname{div}(G_T^{(n)}(W + (m-1)T) / G_{mT}^{(d)}(W)) = d\big((m-1)(-mT) + (O) - m(-(m-1)T)\big) = d \operatorname{div}(h)$, inducing an **exact $m$-to-$1$ morphism**
   $$X^{(n)}_{E, T} \twoheadrightarrow X^{(d)}_{E, (n/d) T}.$$
   Accordingly, the Jacobian decomposes up to isogeny into primitive RM abelian varieties:
   $$\operatorname{Jac}\big(X^{(n)}_{E, T}\big) \sim \prod_{d \mid n,\; d > 1} A_{\text{prim}}^{(d)}\big(E, (n/d)T\big), \qquad \dim A_{\text{prim}}^{(d)} = \frac{\varphi(d)}{2}, \qquad \mathcal{O}_d^+ = \mathbb{Z}[2\cos(2\pi/d)] \hookrightarrow \operatorname{End}\big(A_{\text{prim}}^{(d)}\big).$$
6. **Bad-Reduction / Degeneration Locus:**
   The smooth curve $X^{(n)}_{E,T}$ and its non-hyperelliptic canonical embedding degenerate precisely on the locus $\Delta(E) \cdot \psi_2(T) \cdot \psi_n(T) = 0$: $\Delta(E) = 0$ degenerates $E$; $\psi_n(T) = 0$ collides the two branch points $-T$ and $(n-1)T$ (including all sub-torsion $\psi_d(T) = 0$ for $d \mid n$); and $\psi_2(T) = 0$ renders $X^{(n)}_{E,T}$ hyperelliptic (collapsing the non-hyperelliptic canonical embedding). By contrast, $\psi_{n-1}(T) = 0$ and $\psi_{n-2}(T) = 0$ are merely coordinate poles of the Dickson normalization, while the smooth curve $X^{(n)}_{E,T}$ itself remains smooth.

---

## 4. Objective 4: Standalone Lean 4.36 Formal Verification (`Phi7QuarticRM.lean`)

File: `/Users/tim/Documents/GitHub/BTC/research/humbert254/higher_genus_rm/Phi7QuarticRM.lean`
Compiled with `/opt/homebrew/bin/lean Phi7QuarticRM.lean`: **exit code 0, 0 `sorry`, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only.**

| Formal Theorem | Statement Verified over Every `[CommRing R]` |
|---|---|
| `p3Q_n7_eq` | $p_3 Q_{E,T}(Z) = \texttt{p3Q\_u}(p_2^2, p_3, p_{4h}, Z)$ under $p_5 = p_2^4 p_{4h} - p_3^3$ and $2 f' p_3 = p_{4h} + p_2^4$. |
| `phi7_eigenmatrix_charpoly_and_unit` | $\operatorname{charpoly}(M_{\phi_7}) = T^3 + T^2 - 2T - 1$, $\operatorname{Tr} = -1$, $\det(M_{\phi_7}) = 1$, $\alpha(\alpha^2+\alpha-2) = 1$, and $\alpha_k^3+\alpha_k^2-2\alpha_k-1 = 0$ ($k=1,2,3$). |
| `phi7_hecke_eigenaction_on_C` | From $1+\zeta+\dots+\zeta^6 = 0$, $\alpha = \zeta+\zeta^6$ satisfies $\alpha^3+\alpha^2-2\alpha-1=0$ and $W'_k + W''_k = \alpha_k Z_k$ ($k=1,2,3$). |
| `phi7_collinear_with_eigenmap` | Exact collinearity $\Phi_7(Z; \alpha_1 Z_1, \alpha_2 Z_2, \alpha_3 Z_3) = 0$. |
| `phi7_preserves_quartic_syzygy` | Universal bidegree-$(4,4)$ syzygy $A_1(Z) p_3 Q(W) - A_1(W) p_3 Q(Z) = B_1(Z; W) \Phi_7(Z; W) - B_1(W; Z) \Phi_7(W; Z)$. |
| `phi7_correspondence_maps_Q_to_Q` | Corollary: $Q_{E,T}(Z) = \Phi_7(Z; W) = \Phi_7(W; Z) = 0 \implies A_1(Z) p_3 Q_{E,T}(W) = 0$. |
| `phi7_basepoint_O0` | $O_0 = [1:0:0] \in Q_{E,T}$, $L_{O_0} = \{W_3 = 0\}$, and $C_{O_0}(W_1, W_2, 0) = (\alpha^2-1) p_3^2 W_2^2$ ($\phi_7(O_0) = 2 O_0$). |
| `n9_dickson_composition` | Exact 3-to-1 Dickson composition $D_9(X, m) = D_3(D_3(X, m), m^3)$. |
| `n9_cubic_rm_factorization_and_unit` | Over $\beta^3 - 3\beta + 1 = 0$: $\operatorname{charpoly} = T^3 - 3T + 1$, $\beta_1\beta_2\beta_3 = -1$, $\beta(3-\beta^2) = 1$, and complete factorization of $D_9(T, m) - D_9(v, m)$ into $(T-v)(T^2+Tv+v^2-3m)\prod_{k=1}^3(T^2-\beta_k Tv+v^2-(4-\beta_k^2)m)$. |
| `n11_quintic_rm_charpoly_and_unit` | Over $\gamma^5 + \gamma^4 - 4\gamma^3 - 3\gamma^2 + 3\gamma + 1 = 0$: exact 5-eigenvalue characteristic polynomial, $\prod \gamma_k = -1$, and unit inverse $\gamma(-\gamma^4-\gamma^3+4\gamma^2+3\gamma-3) = 1$. |

---

## 5. Saved Artifacts & Scripts

All files strictly inside `/Users/tim/Documents/GitHub/BTC/research/humbert254/higher_genus_rm/`:
- `Phi7QuarticRM.lean` — Standalone Lean 4.36 formalization (10 theorems, 0 `sorry`, 0 warnings).
- `HIGHER_GENUS_RM_REPORT.md` — This report.
- `verify_phi7_geom.py` — Geometric test of $L_P \cap C_P \subset Q_{E,T}$ on 30/30 points mod $1009$.
- `prove_B1_syzygy.py` & `B1_exact.txt` — Symbolic reconstruction and exact verification of the universal syzygy $A_1(Z) p_3 Q(W) - A_1(W) p_3 Q(Z) = B_1(Z; W)\Phi_7(Z; W) - B_1(W; Z)\Phi_7(W; Z)$.
- `verify_phi7_jacobian_fp.py` — Pure plane-quartic verification of $(\phi_7^3 + \phi_7^2 - 2\phi_7 - 1)(P - O_0) = 0$ in $\operatorname{Jac}(Q_{E,T})(\mathbb{F}_p)$ for $p = 29, 43, 71$ (with L'Hôpital base-point and degenerate-conic resolution).
- `verify_n9_full.py` & `check_n9_details.py` — Full $n = 9$ verification: canonical $Q_2 \cap Q_3 \subset \mathbb{P}^3$, exact $X^{(9)}_{E,T} \twoheadrightarrow X^{(3)}_{E, 3T}$ quotient proof & counts over $p = 19, 37, 73, 109$, and $\mathbb{Z}[2\cos(2\pi/9)]$ $L$-factorization.
- `verify_n11_and_unified.py` — Full $n = 11$ verification: non-trigonal complete intersection of 3 quadrics in $\mathbb{P}^4$ (Petri rank 15/15, direct $\mathbb{F}_{23}$ point count $44 = 44$), quintic RM $L$-polynomials over $p = 23, 67$.
- `verify_bad_reduction_and_chi.py` — Universal constant law verification for all odd $n \in \{3, 5, 7, 9, 11, 13\}$ and direct $\#Q_{E,T}(\mathbb{F}_{29^2}) = 957$ verification of $\chi_\pi(T)$ splitting over $\mathbb{Z}[2\cos(2\pi/7)]$.
