# Cryptanalytic Security Analysis & Multi-Regime Parameter Sizing for `HumbertSign-2D v2` ($\mathcal{H}_5$) and `Humbert7Sign` ($\mathcal{H}_7$)

**Document Status:** Technical Security Analysis & Honest Threat-Model Disclosure (December 2026)  
**Scope:** `HumbertSign-2D v2` (`P136_C115`, `207 B`), `HumbertSign` (`P136_257`, `P151_C5`, `P256_617`), and Genus-3 `Humbert7Sign` (`P88_H7`, `P88_SMOOTH`, `P130_H7`)  
**Reproducible Verification Script:** [`pqc_v4/security_params_check.py`](pqc_v4/security_params_check.py) (`python3 pqc_v4/security_params_check.py`, zero external dependencies)

---

## 1. Executive Summary & Deployment Stance

This document directly confronts the primary cryptanalytic critiques of higher-dimensional real-multiplication (RM) superspecial isogeny signatures—specifically **Benjamin Wesolowski's July 2026 $p^{1/3+o(1)}$ supersingular isogeny algorithm (IACR ePrint 2026/1486)**, split-locus reductions on the Humbert surface $\mathcal{H}_5$ and Hilbert modular threefold $\mathcal{H}_7$, generic $|V|^{1/3}$ claw-finding algorithms, side-channel leakage in signing, and the open zero-knowledge statistical distance proof.

We state our conclusions without qualification or hype:

1. **`P136_C115` (`pk = 68 B, sig = 139 B, total = 207 B`) is a CS/Grover-matched research benchmark, NOT a Wesolowski-$p^{1/3}$-safe or $|V|^{1/3}$-safe parameter set.**
   - Against currently known two-stage split-locus attacks on $\mathcal{H}_5$ (Costello–Smith walk to $E \times E$ followed by genus-1 endomorphism recovery), `P136_C115` offers $2^{132.5}$ classical work and $2^{66.3}$ zero-QRAM Grover iterations (exceeding NIST `SQIsign-I`'s $2^{61.7\text{–}63}$ Grover–Delfs–Galbraith bound).
   - **However**, under a hypothetical generic $|V|^{1/3}$ attack it drops to $2^{88.3} < 2^{128}$, and if Wesolowski (2026/1486) generalizes directly from $B_{p,\infty}/\mathbb{Q}$ to $B_p(\mathcal{O}_5)$ at exponent $p^{1/3+o(1)}$—or if a sub-$p$ reduction from generic $X \in \mathcal{H}_5$ to $E \times E$ is discovered—then `P136_C115` collapses to **$p^{1/3} = 2^{45.3}$** (completely broken on commodity hardware).
2. **Genus-3 `P88_H7` (`88`-bit) and `P130_H7` (`130`-bit) are experimental prototypes with severe small-$p$ exposure under direct $p^{1/3}$ attacks.**
   - Although we prove in §2.2 that the *product-polarized* split locus $E \times A_2$ inside $\mathcal{H}_7$ collapses identically to the 1D diagonal locus $E^3$ (hit probability $\sim 21/p^2$, giving $2^{169.6}$ classical / $2^{84.8}$ Grover on `P88_H7`), codimension-1 divisors of size $\sim p^2$ (e.g., the hyperelliptic locus $\theta_e = 0$) exist with hit probability $\sim 1/p$. Any reduction via a 2D divisor drops `P88_H7` to $2^{87}$ classical / $2^{43.5}$ quantum. Moreover, generic $|V|^{1/3}$ is only $2^{84.3}$ on `P88_H7` ($2^{126.3}$ on `P130_H7`), and direct $p^{1/3}$ collapses `P88_H7` to $2^{29.0}$ and `P130_H7` to $2^{43.0}$.
3. **Conservative `HumbertSign-2D v2` parameterizations remain compact even under worst-case Wesolowski $p^{1/3}$ resistance:**
   - **`P251_C5 = 5\cdot 2^{248} - 1`** (literally the **exact same prime** `p_1973` used by NIST `SQIsign-NIST-R2` Level 1, with tiny cofactor $c = 5$): **`pk = 128 B, sig = 244 B, total = 372 B`** (**`10.0×` smaller than `ML-DSA-44`**, `12.6%` of one QR v40-L code), matching `SQIsign-I`'s Wesolowski exponent ($p^{1/3} = 2^{83.4}$) while delivering $2^{247.0}$ Classical CS, $2^{123.5}$ Grover-CS, and $2^{164.6}$ against $|V|^{1/3}$.
   - **`P384_C177` (`550 B`) / `P388_C33` (`559 B`)** achieves **full asymptotic $p^{1/3} \ge 2^{128}$ Wesolowski resistance** ($2^{127.8}$ / $2^{129.0}$ even before counting $p^{o(1)}$ smoothness overhead) while remaining **`6.7×–6.8×` smaller than `ML-DSA-44`** (`18.6%–18.9%` of one QR code).
4. **Production Deployment Policy:** We do **not** recommend deploying *any* novel higher-dimensional isogeny signature standalone prior to multi-year independent cryptanalysis, a formal zero-knowledge statistical distance proof, and constant-time signing hardening. For real-world post-quantum deployment today, use **Strong-Nesting `HybridSign-v1` (`ML-DSA-44 + HumbertSign`)** (`pqc_v3/track_g_cubic_klpt_and_hybrid/hybrid_mldsa_humbertsign.py`), whose EUF-CMA unforgeability reduces unconditionally to standardized FIPS 204 `ML-DSA-44`.

---

## 2. Exact Moduli Masses & Algebraic Structure of the Split Loci

All complexity estimates in this document use exact Eichler mass formulas and explicit Rosati-involution algebra rather than heuristic dimension-counting alone.

### 2.1 Genus-2 Humbert Surface $\mathcal{H}_5$ ($F_5 = \mathbb{Q}(\sqrt{5})$, $\mathcal{O}_5 = \mathbb{Z}[\phi]$)

For a prime $p \equiv 3 \pmod 4$ that splits in $\mathcal{O}_5$ ($p \equiv 1, 4 \pmod 5$, $(p) = \mathfrak{p}_1 \mathfrak{p}_2$), the totally definite quaternion algebra $B_p(\mathcal{O}_5) = (-1, -p / F_5)$ is ramified at the four places $\{\infty_1, \infty_2, \mathfrak{p}_1, \mathfrak{p}_2\}$. With $\zeta_{F_5}(-1) = 1/30$, the exact Eichler mass of oriented superspecial $\mathcal{O}_5$-abelian surfaces (maximal $\mathcal{O}_5$-order / left ideal classes $\operatorname{Cls}(\mathcal{O}_0)$, verified against exact Brandt matrices in Track C) is:
$$\operatorname{Mass}_{\mathrm{orient}}(\mathcal{H}_5, p) = 2^{1-2}\,|\zeta_{F_5}(-1)| \prod_{\mathfrak{p}\mid p}(N(\mathfrak{p})-1) = \frac{(p-1)^2}{60}.$$
Quotienting by the modular involution $\tau_{\mathrm{mod}}$ (swapping the two real embeddings $\phi \leftrightarrow \bar\phi = 1-\phi$, i.e., unoriented $\mathcal{H}_5$ isomorphism classes) gives:
$$\operatorname{Mass}_{\mathcal{H}_5}(p) = \frac{(p-1)^2}{120}.$$
*(Erratum note: Track I §5 informally wrote $p^2/1440$ with an extraneous factor of $12$; the exact Brandt-verified formulas from Track C are $(p-1)^2/60$ oriented and $(p-1)^2/120$ unoriented, and we use the exact conservative values throughout.)*

#### Proposition 1 (Exact Split Locus of $\mathcal{H}_5$ Under Product Principal Polarization)
*Let $A = (E_1 \times E_2, \lambda_{\mathrm{prod}})$ be a principally polarized product of two elliptic curves carrying a Rosati-symmetric embedding $\mathcal{O}_5 \hookrightarrow \operatorname{End}^{\mathrm{sym}}(A)$. Then $E_1 \cong E_2$ (the diagonal locus $E \times E$), and every such point is fixed by $\tau_{\mathrm{mod}}$.*

*Proof.* Write the image of $\phi = \frac{1+\sqrt{5}}{2}$ as a Rosati-symmetric endomorphism
$$\Phi = \begin{pmatrix} a & \hat\gamma \\ \gamma & d \end{pmatrix}, \qquad a, d \in \mathbb{Z},\quad \gamma \in \operatorname{Hom}(E_1, E_2).$$
Expanding $\Phi^2 - \Phi - I_2 = 0$ gives off-diagonal condition $(a + d - 1)\gamma = 0$ and top-left condition $a^2 + \deg(\gamma) - a - 1 = 0$. Since $a^2 - a - 1 = 0$ has no integer root, $\gamma \neq 0$, forcing $a + d = 1$ and $\deg(\gamma) = 1 + a - a^2 \ge 1$. Over $\mathbb{Z}$, $1 + a - a^2 \ge 1 \iff a \in \{0, 1\}$, and in both cases $\deg(\gamma) = 1$, so $\gamma : E_1 \xrightarrow{\sim} E_2$ is an isomorphism. On $E \times E$ with $\Phi = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$, the polarized automorphism $U = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \in O_2(\mathbb{Z})$ satisfies $U \Phi U^{-1} = \begin{pmatrix} 1 & -1 \\ -1 & 0 \end{pmatrix} = I_2 - \Phi = \bar{\Phi}$, so every diagonal split vertex $(E \times E, \Phi)$ is fixed by $\tau_{\mathrm{mod}}$. $\square$

**Consequence for hit probabilities:** There is one diagonal split vertex per supersingular elliptic curve $E/\mathbb{F}_{p^2}$, giving $|V_{\mathrm{split}}(\mathcal{H}_5)| \approx (p-1)/12$. Because generic vertices collapse 2-to-1 under $\tau_{\mathrm{mod}}$ while split vertices collapse 1-to-1:
$$\Pr_{\mathrm{orient}}[\text{split}] = \frac{(p-1)/12}{(p-1)^2/60} = \frac{5}{p-1}, \qquad \Pr_{\mathrm{unorient}}[\text{split}] = \frac{(p-1)/12}{(p-1)^2/120} = \frac{10}{p-1}.$$
To be maximally conservative (attacker-favorable), all Classical-CS and Grover-CS security numbers for $\mathcal{H}_5$ in this document use the unoriented ratio $10/p$ (which is $1$ classical bit / $0.5$ Grover bits stricter than $5/p$).

### 2.2 Genus-3 Hilbert Modular Threefold $\mathcal{H}_7$ ($F_7 = \mathbb{Q}(\cos\tfrac{2\pi}{7})$, $\mathcal{O}_7^+ = \mathbb{Z}[\alpha]$)

For $F_7 = \mathbb{Q}(\alpha)$ with $\alpha^3 + \alpha^2 - 2\alpha - 1 = 0$ and $\zeta_{F_7}(-1) = -1/21$ (certified in Track B and Track J), the Eichler mass constant is $2^{1-3}|\zeta_{F_7}(-1)| = 1/84$. Because $g = 3$ is odd, both split primes ($p \equiv 1, 6 \pmod 7$) and inert primes ($p \equiv 2, 3, 4, 5 \pmod 7$) yield 0-dimensional superspecial loci of mass:
$$\operatorname{Mass}_{\mathrm{orient}}(\mathcal{H}_7, p) \approx \frac{p^3}{84}, \qquad \operatorname{Mass}_{\mathcal{H}_7}(p) = \frac{\operatorname{Mass}_{\mathrm{orient}}}{|\operatorname{Gal}(F_7/\mathbb{Q})|} \approx \frac{p^3}{252}.$$

#### Proposition 2 (Exact Product-Polarized Split Locus Inside $\mathcal{H}_7$)
*Let $A = (E \times A_2, \lambda_E \times \lambda_{A_2})$ be a principally polarized product of an elliptic curve $E$ and a principally polarized abelian surface $A_2$ carrying a Rosati-symmetric embedding $\mathcal{O}_7^+ \hookrightarrow \operatorname{End}^{\mathrm{sym}}(A)$. Then $A_2 \cong E \times E$ and $A \cong E^3$ (the 1D diagonal locus of size $\approx (p-1)/12$).*

*Proof.* Write the image of $\alpha$ as $\Phi = \begin{pmatrix} a & \hat\beta \\ \beta & D \end{pmatrix}$ with $a \in \mathbb{Z}$, $\beta \in \operatorname{Hom}(E, A_2)$ of polarization degree $d = \hat\beta\beta \in \mathbb{Z}_{\ge 1}$ ($\beta \neq 0$ by irreducibility of $x^3+x^2-2x-1$), and $D \in \operatorname{End}^{\mathrm{sym}}(A_2)$. Using $\operatorname{Tr}(\alpha) = -1$ and $\operatorname{Tr}(\alpha^2) = 5$:
$$\operatorname{Tr}(D) = -1 - a, \qquad \operatorname{Tr}(D^2) = 5 - a^2 - 2d \ge 0,$$
with $D$'s real Rosati eigenvalues satisfying discriminant $\Delta_D = 2\operatorname{Tr}(D^2) - \operatorname{Tr}(D)^2 \ge 0$ and $c := \hat\beta D\beta = -a^3 - a^2 + 2a + 1 - d(2a+1)$ bounded by $c/d \in [\lambda_{\min}(D), \lambda_{\max}(D)]$. Exhaustive enumeration over all $(a, d) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}$ leaves **exactly three solutions**:
1. $(a, d) = (-1, 1)$: $\deg(\beta) = 1$, so $E$ splits off $A_2$ as a principally polarized direct summand ($A_2 \cong E \times E'$).
2. $(a, d) = (0, 1)$: $\deg(\beta) = 1$, again forcing $A_2 \cong E \times E'$.
3. $(a, d) = (0, 2)$: $\operatorname{Tr}(D) = -1$ and $\operatorname{Tr}(D^2) = 1$, so $D^2 + D = 0$. Setting $e = -D \in \operatorname{End}^{\mathrm{sym}}(A_2)$ gives an integral Rosati-symmetric idempotent ($e^2 = e$), which decomposes $A_2 \cong e(A_2) \times (1-e)(A_2) = E_1 \times E_2$ as a direct product.

In all three cases $A \cong E_1 \times E_2 \times E_3$ with product polarization, where $\Phi = \begin{pmatrix} a & \hat\beta_1 & \hat\beta_2 \\ \beta_1 & b & \hat\beta_3 \\ \beta_2 & \beta_3 & c \end{pmatrix}$ satisfies $a+b+c = -1$ and $a^2+b^2+c^2 + 2(\deg\beta_1 + \deg\beta_2 + \deg\beta_3) = 5$. Connectedness of the off-diagonal graph (irreducibility of $F_7$) requires at least two nonzero $\beta_i$, forcing $a^2+b^2+c^2 = 1$ ($\{a,b,c\} = \{-1,0,0\}$) and $\deg\beta_1 + \deg\beta_2 + \deg\beta_3 = 2$, hence two degree-$1$ isomorphisms and $E_1 \cong E_2 \cong E_3$. $\square$

**Critical Referee Caveat on $\mathcal{H}_7$ Codimension-1 Divisors:** Proposition 2 proves that $\mathcal{H}_7$ contains **no** 2-dimensional family of *product-polarized* split threefolds $E \times A_2$; hitting the product split locus $E^3$ via random walk takes $\sim p^2/21$ classical steps ($\sim p/\sqrt{21}$ Grover iterations). **However**, $\mathcal{H}_7$ *does* contain codimension-1 divisors of size $\sim O(p^2)$—most notably the **hyperelliptic divisor** (where one of the 36 even theta nulls vanishes, $\theta_e = 0$) and potentially $(d,d)$-glued non-product subloci for small $d \ge 2$. While no algorithm currently breaks the $\mathcal{H}_7$ isogeny problem given a hyperelliptic curve, a conservative cryptanalyst **must** track the $\tilde{O}(p)$ classical / $\tilde{O}(p^{1/2})$ quantum cost of hitting an arbitrary 2D divisor. On `P88_H7` ($\log_2 p = 87.0$), that hypothetical 2D-divisor attack would cost only $2^{87}$ classical / $2^{43.5}$ quantum—completely unsafe if such a reduction were ever discovered.

---

## 3. Rigorous Analysis of the Four Threat Models

### 3.1 Threat Model 1: Classical Costello–Smith / Split-Locus Walk & Quantum Grover-CS ($\mathcal{H}_5$)

Starting from a generic public key $X_{\mathrm{pk}} \in \mathcal{H}_5^{\mathrm{ssp}}(\mathbb{F}_{p^2})$, the Costello–Smith (2020) split-locus attack walks randomly on the 5-regular $(2,2)$-isogeny graph (or any $\mathcal{O}_5$-isogeny graph) until landing on the diagonal split locus $E \times E \subset \mathcal{H}_5$ (detectable in $O(1)$ field operations via vanishing Humbert discriminant $\Delta_E(a,b) = 0$ or the 6-null product condition), then solves the resulting genus-1 supersingular isogeny problem on $E$ and lifts $\operatorname{End}(E) \otimes_{\mathbb{Z}} \mathcal{O}_5 = \operatorname{End}_{\mathcal{O}_5}(E \times E)$ back to $X_{\mathrm{pk}}$.

- **Classical cost (zero memory):** Expected $\frac{p-1}{10}$ steps on the unoriented graph ($\frac{p-1}{5}$ oriented), i.e., $\tilde{O}(p/10)$ $\mathcal{H}_5$-isogeny evaluations.
- **Quantum Grover-CS cost (zero QRAM):** Applying Grover's search to the predicate "$L$-step walk from $X_{\mathrm{pk}}$ lands on $E \times E$" requires $\approx \frac{\pi}{4}\sqrt{p/10}$ quantum walk oracle iterations ($\tilde{O}(p^{1/2})$) with **zero quantum RAM** (unlike Tani's algorithm).
- **Comparison with Genus-1 (`SQIsign-I`, $p_{1973} = 5\cdot 2^{248}-1$):** In genus 1, the analogous Delfs–Galbraith subfield-walk attack hits $\mathbb{F}_p$-rational curves (fraction $\sim p^{-1/2}$) in $\tilde{O}(p^{1/2}) \approx 2^{123.4}$ classical steps or $\tilde{O}(p^{1/4}) \approx 2^{61.7}$ Grover iterations. Under Threat Model 1 alone, `P136_C115` ($\tilde{O}(p/10) = 2^{132.5}$ classical, $\sqrt{p/10} = 2^{66.3}$ Grover) strictly exceeds `SQIsign-I`.

### 3.2 Threat Model 2: Wesolowski (July 2026, IACR ePrint 2026/1486) — $p^{1/3+o(1)}$

**The Breakthrough:** In July 2026, Benjamin Wesolowski (*"The supersingular isogeny problem in time and memory $p^{1/3+o(1)}$"*, IACR ePrint 2026/1486) proved, under a plausible smoothness heuristic, that the genus-1 supersingular isogeny problem (and endomorphism ring computation) over $\mathbb{F}_{p^2}$ can be solved classically in time and memory
$$T = M = p^{1/3 + o(1)},$$
improving the decades-old $p^{1/2+o(1)}$ exponent down to $1/3$. Two concrete features of ePrint 2026/1486 matter for parameter sizing:
1. The asymptotic exponent in $p$ drops from $1/2$ to $1/3$ (so for genus-1 `SQIsign-I`'s `p_1973 = 5 * 2^{248} - 1`, $p^{1/3} = 2^{83.4}$, well below $2^{128}$ asymptotically, requiring $p \ge 384$ bits for $p^{1/3} \ge 2^{128}$).
2. The algorithm carries a superpolynomial $p^{o(1)}$ smoothness overhead and matching $p^{1/3+o(1)}$ memory footprint, meaning concrete attack costs exceed the bare $p^{1/3}$ value—yet in conservative post-quantum cryptography we **never** rely on unquantified $p^{o(1)}$ factors to claim 128-bit security.

We must analyze **two distinct pathways** by which Wesolowski (2026/1486) affects `HumbertSign-2D v2` and `Humbert7Sign`:

#### Pathway 2A — Two-Stage Split-Locus Walk + Genus-1 Wesolowski (Current Best Known Attack)
- **Stage 1:** Reduce a generic $X_{\mathrm{pk}} \in \mathcal{H}_5^{\mathrm{ssp}}$ to a split product $E \times E$ via random walk: $\tilde{O}(p/10)$ classical / $\tilde{O}(\sqrt{p/10})$ Grover.
- **Stage 2:** Solve the genus-1 endomorphism ring problem on $E$ via Wesolowski (2026/1486) in $p^{1/3+o(1)}$ classical time and memory, then lift $\operatorname{End}(E) \otimes \mathcal{O}_5$ back to $X_{\mathrm{pk}}$.
- **Total cost:** $\tilde{O}(p/10) + p^{1/3+o(1)} = \tilde{O}(p/10)$ classically and $\tilde{O}(\sqrt{p/10}) + p^{1/3+o(1)} = \tilde{O}(\sqrt{p/10})$ quantumly.
- **Honest verdict on Pathway 2A:** As long as Stage 1 genuinely requires $\tilde{O}(p)$ classical / $\tilde{O}(p^{1/2})$ quantum work, Stage 1 strictly dominates Stage 2 ($p \gg p^{1/3}$ and $p^{1/2} \gg p^{1/3}$). Thus ePrint 2026/1486 **as literally stated for genus 1** does not improve the asymptotic complexity of attacking $\mathcal{H}_5$ via the split locus.

#### Pathway 2B — Direct Generalization to $B_p(\mathcal{O}_5)$ / $B_p(\mathcal{O}_7^+)$ OR Sub-$p$ Reduction to $E \times E$ (THE #1 CRYPTANALYTIC RISK)
Relying solely on Pathway 2A would be intellectually dishonest. There are **two plausible avenues** by which future cryptanalysis could break the Stage-1 barrier:
1. **Direct generalization of Wesolowski's Frobenius-to-non-scalar-endomorphism / smooth-norm reduction to definite quaternion algebras over totally real fields** ($B_p(\mathcal{O}_5)$ over $\mathbb{Q}(\sqrt{5})$ or $B_p(\mathcal{O}_7^+)$ over $\mathbb{Q}(\cos\frac{2\pi}{7})$). Because our own work proved that $\mathcal{O}_5$ and $\mathcal{O}_7^+$ share narrow class number $1$, Euclidean/Voronoi norm reduction, zero-unit-obstruction Cornacchia, KLPT, and Qlapoti with $\mathbb{Z}$, a cryptographer **must assume** that algebraic techniques over $B_{p,\infty}/\mathbb{Q}$ may eventually lift to $B_p(\mathcal{O}_5)$ and $B_p(\mathcal{O}_7^+)$.
2. **A sub-$p$ (e.g., $p^{1/2}$ or polynomial-time) reduction from generic $X_{\mathrm{pk}} \in \mathcal{H}_5$ to the split locus $E \times E$** (or to the $\mathbb{F}_p$-rational $\mathcal{H}_5$-sublocus, whose size scales as $O(p)$—notice that the $\mathbb{F}_p$-rational locus in $\mathcal{H}_5$ has the same codimension $1$ as $E \times E$, so a Delfs–Galbraith-style subfield walk still costs $\tilde{O}(p)$, *unless* an algebraic Frobenius trick bypasses random walking).

We distinguish **two possible scaling laws** for a direct generalization to $\mathcal{H}_5$:
- **Worst-Case Direct $p^{1/3+o(1)}$ Scaling** (complexity governed by the prime $p$, e.g., via sub-$p^{1/3}$ reduction to $E \times E$ or Frobenius-trace equations modulo $p$):
  - `P136_C115` (`136`-bit): **$p^{1/3} = 2^{45.3}$ — COMPLETELY BROKEN (solvable on a laptop).**
  - `P151_C5` (`151`-bit): **$p^{1/3} = 2^{50.1}$ — COMPLETELY BROKEN.**
  - `P192_C135` (`192`-bit): **$p^{1/3} = 2^{63.7}$ — BROKEN.**
  - `P251_C5` (`251`-bit, `p_1973`): **$p^{1/3} = 2^{83.4}$ — exact parity with NIST `SQIsign-I`**, still below $2^{128}$ asymptotically.
  - **`P384_C177` (`384`-bit) / `P388_C33` (`388`-bit):** **$p^{1/3} = 2^{127.8}$ / $2^{129.0}$ — FULL ASYMPTOTIC $2^{128}$ RESISTANCE** (even ignoring $p^{o(1)}$ overhead!).
- **Graph-Size-Scaled $|V|^{1/3+o(1)} \sim p^{2/3+o(1)}$ Scaling** (if a direct $B_p(\mathcal{O}_5)$ smoothness/meeting algorithm scales with the class set size $|V(\mathcal{H}_5)| \sim p^2/60$ rather than $p$):
  - `P136_C115`: $|V|^{1/3} \approx 2^{88.3}$ (**broken** against $2^{128}$).
  - `P192_C135`: $|V|^{1/3} \approx 2^{125.1}$ (just shy of $2^{128}$ due to the Eichler mass constant $120^{-1/3} \approx 2^{-2.30}$).
  - **`P199_C45` (`199`-bit) and above (`P251_C5`, `P384_C177`):** $|V|^{1/3} = 2^{130.0}, 2^{164.6}, 2^{253.3} \ge 2^{128}$ (**resistant**).

### 3.3 Threat Model 3: Generic Graph Claw-Finding / Tani ($|V|^{1/3}$) & Genus-3 `Humbert7Sign` Exposure

In the quantum random-access memory (QRAM) model, Tani's claw-finding algorithm solves path-finding / collision-finding on an expander graph of size $|V|$ in $O(|V|^{1/3})$ quantum queries and $O(|V|^{1/3})$ QRAM (compared to $O(|V|^{1/2})$ classical meet-in-the-middle). While realistic quantum cost models (e.g., Jaques–Schrottenloher) penalize exponential QRAM heavily—rendering Tani practically no cheaper than memoryless Grover search in gate-depth×width metrics—conservative parameter sizing reports $|V|^{1/3}$ explicitly alongside classical MITM and zero-QRAM Grover:

- **On $\mathcal{H}_5$ ($|V_{\mathrm{unorient}}| \approx p^2/120$):**
  - `P136_C115`: $|V|^{1/3} = 2^{88.3}$ (oriented $2^{88.6}$) — **below $2^{128}$**.
  - `P151_C5`: $|V|^{1/3} = 2^{97.9}$ — **below $2^{128}$**.
  - Strict $|V_{\mathrm{unorient}}|^{1/3} \ge 2^{128}$ requires $\frac{2}{3}\log_2 p - \frac{1}{3}\log_2(120) \ge 128 \iff \log_2 p \ge 195.46$ (`P196`–`P199`).
- **On Genus-3 $\mathcal{H}_7$ ($|V_{\mathrm{unorient}}| \approx p^3/252$, $|V_{\mathrm{orient}}| \approx p^3/84$):**

| Genus-3 $\mathcal{H}_7$ Prime | $\log_2 p$ | $\log_2|V_{\mathrm{unor}}|$ | Cl-MITM ($\sqrt{\|V\|}$) | Cl-Split ($E^3$, $p^2/21$) | Grover-$E^3$ ($\sqrt{p^2/21}$) | Hyp. 2D-Div Cl ($\tilde{O}(p)$) | Hyp. 2D-Div Gr ($\tilde{O}(p^{1/2})$) | Generic $\|V\|^{1/3}$ | Direct Wesol. $p^{1/3}$ |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`P88_H7`** ($2^{87}+243$, Track J) | `87.0` | `253.0` | `126.5` | `169.6` | `84.8` | **`87.0`** | **`43.5`** | **`84.3`** | **`29.0`** |
| **`P88_SMOOTH`** ($91\cdot 2^{81}-1$, Track O) | `87.5` | `254.5` | `127.3` | `170.6` | `85.3` | **`87.5`** | **`43.8`** | **`84.8`** | **`29.2`** |
| **`P130_H7`** ($2^{129}+75$, Track J) | `129.0` | `379.0` | `189.5` | `253.6` | `126.8` | `129.0` | `64.5` | `126.3` | **`43.0`** |
| **`P132_H7`** (strict $\|V\|^{1/3}\ge 2^{128}$) | `132.0` | `388.0` | `194.0` | `259.6` | `129.8` | `132.0` | `66.0` | `129.3` | **`44.0`** |
| **`P256_H7`** (Wesolowski parity) | `256.0` | `760.0` | `380.0` | `507.6` | `253.8` | `256.0` | `128.0` | `253.3` | `85.3` |
| **`P384_H7`** (Full $p^{1/3}\ge 2^{128}$) | `384.0` | `1144.0` | `572.0` | `763.6` | `381.8` | `384.0` | `192.0` | `381.3` | **`128.0`** |

**Honest Verdict on Genus-3 `Humbert7Sign`:** `P88_H7` and `P88_SMOOTH` are **only** 128-bit against memoryless classical MITM ($\sqrt{|V|} \approx 2^{127}$) and split-locus walks to $E^3$ ($2^{170}$ classical / $2^{85}$ Grover). They fail generic $|V|^{1/3}$ ($2^{84.3}$), fail any hypothetical 2D-divisor reduction ($2^{87}$ classical / $2^{43.5}$ quantum), and are instantly broken by any direct $p^{1/3}$ generalization ($2^{29.0}$). Even `P130_H7` sits $1.7$ bits shy of strict unoriented $|V|^{1/3} = 2^{128}$ (needing $\ge 132$ bits) and collapses to $2^{43.0}$ under direct $p^{1/3}$. Consequently, **the "smaller prime $p \sim 2^{256/g}$" advantage of higher genus $g \ge 2$ survives ONLY if direct $p^{1/3+o(1)}$ attacks do not lift from $\mathbb{Q}$ to degree-$g$ totally real fields**—if $p^{1/3}$ lifts uniformly in $p$, *all* genera $g = 1, 2, 3$ require $p \ge 384$ bits!

### 3.4 Threat Model 4: Side-Channel Timing Audit, Zero-Knowledge Distribution & Protocol Soundness

#### A. What IS Audited vs. What Is NOT Constant-Time (`rust_humbertsign_2d_v2`)
In Track N (`pqc_v4/track_n_humbertsign2d_v2/rust_humbertsign_2d_v2/src/main.rs`), we ran a uniform-buffer `dudect`-style Fisher–Yates interleaved Welch's $t$-test (`N = 25,000` fixed-vs-random samples per class; standard threshold $|t| < 4.5$):

| Audited Target | Samples/Class | Batch | $t_{\mathrm{raw}}$ | $t_{\mathrm{crop95}}$ | Status |
|:---|---:|---:|---:|---:|:---|
| `Fp136::mul` | `25,000` | 64 | `+1.47` | **`+1.29`** | **PASS** (branchless fixed-limb Montgomery) |
| `Fp136::add` | `25,000` | 64 | `+0.99` | **`+0.08`** | **PASS** (bitmask `sub_p`) |
| `Fp136::sub` | `25,000` | 64 | `-0.55` | **`-2.65`** | **PASS** (bitmask borrow-add) |
| `Fp136_2::mul` | `25,000` | 64 | `-0.31` | **`-0.81`** | **PASS** (branchless lazy Karatsuba) |
| `Fp136_2::sqr` | `25,000` | 64 | `-0.86` | **`+1.06`** | **PASS** (branchless unreduced) |
| `Fp136_2::inv` | `25,000` | 8 | `-0.60` | **`-1.64`** | **PASS** (fixed addition chain) |
| `verify_sig_v2` (Warm) | `100` | 1 | `-0.33` | **`-0.70`** | **PUBLIC INPUTS ONLY** (no secret data) |

**Explicitly UNHARDENED (variable-time on secret inputs in `sign_rust` and `keygen_rust`):**
1. **8D LLL swap & size-reduction loops** (`exact_integer_lll_8d`, `fast_fp_lll_8d`) acting on the secret connecting ideal $J = \bar{H}_{\mathrm{ch}} I_{\mathrm{sk}} / 2^m$ and on $H'_{\mathrm{aux},0}$: loop counts, Gram–Schmidt swaps, and `BI` limb counts depend directly on secret ideal coordinates.
2. **Prime-norm & Brahmagupta-$\mathcal{O}_5$ Qlapoti rejection loops** (`find_short_resp_and_aux_prime_rs`, `sample_2power_ideal_with_brahma_qlapoti`, S4 $I'_{\mathrm{aux}}$ loop): candidate count (`12–250` in S1, `2–423` in S4 on `c=115`), Miller–Rabin early exits, and small-prime trial divisions vary with candidate norms.
3. **$\mathcal{O}_5[i]$-Cornacchia & Tonelli–Shanks** (`solve_s2s_o5_enhanced`, `tonelli_shanks`): factor stripping and 4D LLL iterations depend on secret norms $z$ and $q_{\mathrm{aux}}$.
4. **8×8 Hermite Normal Form & Knuth-D division** (`hnf_z8`, `BI::div_rem_mag`): variable-width Euclidean reduction on secret bases.
5. **Secret-dependent EC / Jacobian scalar multiplications** (`E0Surface::ec_mul_bi`, `Kani4DEngine::act_o0_on_basis`) and gluing retry count (`min_g`).

*Hardening roadmap before production:* (i) unimodular $\mathrm{GL}_8(\mathbb{Z})$ + equivalent-ideal blinding of $J$ prior to LLL/HNF; (ii) fixed-width constant-iteration Montgomery ladders for secret `act_o0_on_basis` scalar multiplications; (iii) choosing a small-cofactor prime (e.g., `c = 5` at `P251_C5`) with fixed-budget batched candidate evaluation so timing leaks nothing beyond the public wire distribution.

#### B. Open Zero-Knowledge Statistical Distance Problem ($2^{20}+$ Signatures)
In `HumbertSign-2D v2`, a signature publishes `(hdr, X'_aux, M_3ent, dual_ch)` where:
- $q_{\mathrm{resp}} = \operatorname{nrd}(\gamma)/N(J) \in \mathcal{O}_5^+$ is selected by 8D LLL on $J = \bar{H}_{\mathrm{ch}} I_{\mathrm{sk}} / 2^m$ so that $q_{\mathrm{aux}} = 2^{e_{\mathrm{ver}}} - q_{\mathrm{resp}}$ has rational prime norm,
- $X'_{\mathrm{aux}}$ is reached via a random left $\mathcal{O}_{\mathrm{ch}}$-ideal $I'_{\mathrm{aux}}$ of norm $q_{\mathrm{aux}}$ (screened by Brahmagupta-$\mathcal{O}_5$ Qlapoti feasibility on $H'_{\mathrm{aux},0} = H_{\mathrm{ch}} I'_{\mathrm{aux}}$).

**What is NOT yet proved:** While $I_{\mathrm{com}}$ is freshly random and $q_{\mathrm{resp}}$ is hidden behind the 4D-Kani kernel $M \bmod 2^{e_{\mathrm{ver}}+1}$ (and $I'_{\mathrm{aux}}$ is freshly sampled from $H_{\mathrm{ch}}$ rather than $I_{\mathrm{sk}}$), we have **not yet proved** a formal bound on the statistical distance $\Delta(\mathcal{D}_{\mathrm{real}}, \mathcal{D}_{\mathrm{sim}})$ over $Q_s = 2^{20}\text{–}2^{64}$ signatures. Specifically, two subtle leakage channels require formal analysis (analogous to SQIsign2D-West's rigorous ZK proof):
1. **Distribution of $(q_{\mathrm{resp}}, q_{\mathrm{aux}})$:** Does the shortest-vector geometry of $J = \bar{H}_{\mathrm{ch}} I_{\mathrm{sk}} / 2^m$ leak any bias correlated with $\mathcal{O}_{\mathrm{pk}} = \mathcal{O}_R(I_{\mathrm{sk}})$ (e.g., unusually short endomorphisms in $\mathcal{O}_{\mathrm{pk}}$ skewing the distribution of `e_ver` or the induced distribution of $X'_{\mathrm{aux}}$)? Fixing `e_ver` to a single constant value (`e_ver` padding with a small margin above the LLL minimum, rather than taking the smallest achievable `e_ver`) is a standard mitigation that should be adopted in any formal ZK proof.
2. **Brahmagupta-Qlapoti rejection bias on $H'_{\mathrm{aux},0}$:** Because $H'_{\mathrm{aux},0}$ depends on $H_{\mathrm{ch}}$ and $q_{\mathrm{aux}}$ (not directly on $I_{\mathrm{sk}}$, except through the norm $q_{\mathrm{aux}} = 2^{e_{\mathrm{ver}}} - q_{\mathrm{resp}}$), screening $I'_{\mathrm{aux}}$ for a short $\nu$ restricts $X'_{\mathrm{aux}}$ to vertices whose connecting ideal to $\mathcal{O}_0$ admits a short Qlapoti representation—an *independent* public-graph property of $X'_{\mathrm{aux}}$ that still needs formal equidistribution analysis (and disappears almost completely when $c = 5$, where Qlapoti succeeds on $> 90\%$ of random ideals!).

#### C. Protocol Soundness & Web3 Primitives Scope
- **Fiat–Shamir soundness (`HumbertSign-2D v2`):** $L_{\mathrm{ch}} = 64$ non-backtracking 2-bit steps give exact $2^{128}$ challenge entropy (`SHAKE256("HumbertSign-2D-v2|" || pk || X_com || msg)`). Strict canonical header & padding validation (`dual_step0_is4 == 1 => (dual_ch[0] & 3) == 0`, `hdr < 192`) eliminates trivial signature malleability (25/25 Python + 50/50 Rust 1-bit forgeries rejected).
- **Web3 primitives (`pqc_v4/track_o`):** As disclosed in Track O, `Humbert-VRF` is an honest-prover deterministic VRF (`dVRF`), not malicious-prover unique (a malicious signer can grind $X_{\mathrm{com}}$), and `Humbert-Threshold` is 2-of-3 Shamir key-reconstruction rather than interactive MPC without reconstruction.

---

## 4. Exact Multi-Regime Parameter Sets for `HumbertSign-2D v2` ($\mathcal{H}_5$)

All primes below are certified via 64-round Miller–Rabin in [`pqc_v4/security_params_check.py`](pqc_v4/security_params_check.py), satisfy $p \equiv 3 \pmod 4$, $p \equiv 1 \text{ or } 4 \pmod 5$ (split in $\mathcal{O}_5$), and $v_2(p+1) = f \ge 128$ (giving zero-mul Montgomery quotient $-p^{-1} \equiv 1 \pmod{2^{64}}$).

### 4.1 Exact Wire-Size Formula (Verified in `HumbertSign2Dv2.lean`)

For a $b$-bit prime $p$ with $n_{\mathbb{F}_p} = \lceil b/8 \rceil$ bytes per $\mathbb{F}_p$ element, verification 4D-Kani exponent $e_{\mathrm{ver}} \approx \lceil \tfrac{1}{2}\log_2 p \rceil + 4\text{..}6$ (matching the exact measured values `e_ver = 71` at `P136_C115` and `e_ver = 80` at `P151_C5`), and $L_{\mathrm{ch}} = 64$ ($2^{128}$ Fiat–Shamir):
$$\mathrm{pk} = 4\,n_{\mathbb{F}_p}, \qquad \mathrm{sig} = \underbrace{1}_{\text{hdr}} + \underbrace{4\,n_{\mathbb{F}_p}}_{X'_{\mathrm{aux}}} + \underbrace{\left\lceil \frac{6(e_{\mathrm{ver}} + 1)}{8} \right\rceil}_{3\text{-entry } M} + \underbrace{16}_{\text{dual\_ch}}, \qquad \mathrm{total} = \mathrm{pk} + \mathrm{sig}.$$

### 4.2 Complete Four-Regime Comparison Table (`HumbertSign-2D v2` vs. Baselines)

*All security exponents are $\log_2$ operations/queries using the exact conservative unoriented $\mathcal{H}_5$ formulas ($\text{Cl-CS} = p/10$, $\text{Grover-CS} = \sqrt{p/10}$, $|V|^{1/3} = (p^2/120)^{1/3}$, Direct Wesolowski $= p^{1/3}$ omitting $p^{o(1)}$). QR percentage is relative to 1 QR Code v40-L (`2,953 B`); ratio vs. `ML-DSA-44` is relative to `3,732 B` (`pk = 1,312 B, sig = 2,420 B`).*

| Regime & Parameter Set | Exact Certified Prime $p = c\cdot 2^f - 1$ | Limbs (`u64`) | $e_{\mathrm{ver}}$ | `pk` | `sig` (`hdr+X'+M+ch`) | **`pk+sig`** | vs `ML-DSA-44` | 1 QR v40-L | Cl-CS ($p/10$) | Grover-CS ($\sqrt{p/10}$) | Generic $\|V\|^{1/3}$ | Direct $p^{1/3}$ | M4 Pro Verify (Warm / Cold) |
|:---|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---|
| **R1. CS/Grover Benchmark** **`P136_C115`** *(measured)* | $115\cdot 2^{129}-1$ (`136b`, $c=115$) | 3 | `71` | `68 B` | `139 B` (`1+68+54+16`) | **`207 B`** | **`18.0×`** | `7.0%` | `132.5` | `66.3` | **`88.3`** ❌ | **`45.3`** ❌ | **`4.4 / 5.8 ms`** *(measured)* |
| *Ref:* `P151_C5` *(Track K dual)* | $5\cdot 2^{148}-1$ (`151b`, $c=5$) | 3 | `80` | `76 B` | `154 B` (`1+76+61+16`) | **`230 B`** | `16.2×` | `7.8%` | `147.0` | `73.5` | **`97.9`** ❌ | **`50.1`** ❌ | `~11–13 ms` *(est. from 15.7ms fwd)* |
| **R2a. 3-Limb `P192_C135`** *(near-$\|V\|^{1/3}$)* | $135\cdot 2^{184}-1$ (`192b`, $c=135$) | 3 | `100` | `96 B` | `189 B` (`1+96+76+16`) | **`285 B`** | **`13.1×`** | `9.7%` | `187.8` | `93.9` | `125.1` ⚠️ | **`63.7`** ❌ | `~8–9 / 10–12 ms` *(est.)* |
| **R2b. Strict $\|V\|^{1/3}\ge 128$** **`P199_C45`** | $45\cdot 2^{193}-1$ (`199b`, $c=45$) | 4 | `103` | `100 B` | `195 B` (`1+100+78+16`) | **`295 B`** | **`12.7×`** | `10.0%` | `195.2` | `97.6` | **`130.0`** ✅ | **`66.2`** ❌ | `~13–17 / 17–22 ms` *(est.)* |
| **R3. Wesolowski-Parity w/ `SQIsign-I`** **`P251_C5`** ★ | **$5\cdot 2^{248}-1$** (`251b`, **$c=5$!**) | 4 | `131` | **`128 B`** | **`244 B`** (`1+128+99+16`) | **`372 B`** | **`10.0×`** | **`12.6%`** | **`247.0`** ✅ | **`123.5`** ✅ | **`164.6`** ✅ | `83.4` ⚠️ | `~20–26 / 25–33 ms` *(est.)* |
| *Alt R3:* `P254_C79` *(32B/limb)* | $79\cdot 2^{247}-1$ (`254b`, $c=79$) | 4 | `133` | `128 B` | `246 B` (`1+128+101+16`) | **`374 B`** | `10.0×` | `12.7%` | `250.0` ✅ | `125.0` ✅ | `166.6` ✅ | `84.4` ⚠️ | `~20–26 / 25–33 ms` *(est.)* |
| **R4a. Full Wesolowski `P384_C177`** *(48B/limb)* | $177\cdot 2^{376}-1$ (`384b`, $c=177$) | 6 | `197` | **`192 B`** | **`358 B`** (`1+192+149+16`) | **`550 B`** | **`6.8×`** | **`18.6%`** | **`380.1`** ✅ | **`190.1`** ✅ | **`253.3`** ✅ | **`127.8+o(1)`** ✅ | `~75–97 / 92–119 ms` *(est.)* |
| **R4b. Strict $p^{1/3}\ge 128$** **`P388_C33`** | $33\cdot 2^{382}-1$ (`388b`, $c=33$) | 7 | `199` | **`196 B`** | **`363 B`** (`1+196+150+16`) | **`559 B`** | **`6.7×`** | **`18.9%`** | **`383.7`** ✅ | **`191.9`** ✅ | **`255.7`** ✅ | **`129.0`** ✅ | `~85–110 / 105–135 ms` *(est.)* |
| *Ref:* **`SQIsign-NIST-R2` (L1)** | $5\cdot 2^{248}-1$ (`251b`, $g=1$) | 4 | — | `65 B` | `148 B` | **`213 B`** | `17.5×` | `7.2%` | `123.4`* | `61.7`* | **`82.2`** ❌ | `83.4` ⚠️ | `~3–6 ms` *(C/asm)* |
| *Ref:* **`ML-DSA-44` (FIPS 204, L2)** | Module-LWE / Module-SIS | — | — | `1,312 B` | `2,420 B` | **`3,732 B`** | `1.0×` | `126.4%` | `128+` ✅ | `128+` ✅ | `128+` ✅ | N/A ✅ | `~0.03–0.05 ms` |

*\* For genus-1 `SQIsign-NIST-R2`, the "Cl-CS" and "Grover-CS" columns list its corresponding Delfs–Galbraith subfield-walk complexities ($\sqrt{p/12} \approx 2^{123.4}$ classical and $(p/12)^{1/4} \approx 2^{61.7}$ Grover iterations on $p_{1973} = 5\cdot 2^{248}-1$). Latency estimates for `P192`, `P251/P254`, and `P384/P388` are honest analytical projections from our directly measured Apple M4 Pro Rust timings (`P136_C115` 3-limb Warm `4.44 ms` / Cold `5.75 ms`, and Track D's measured 4-limb `P256_617` vs. 3-limb `P136_257` Ferrari ratio of `2.47×`); they are NOT yet benchmarked code.*

### 4.3 Two Key Structural Insights from Multi-Regime Sizing

1. **`P251_C5 = 5 \cdot 2^{248} - 1` Is Literally `SQIsign-I`'s Exact Prime—and Eliminates `P136_C115`'s Cofactor Signer Bottleneck:**
   - Because $5 \cdot 2^{248} - 1 \equiv 4 \pmod 5$ and $\equiv 3 \pmod 4$, NIST `SQIsign-NIST-R2`'s own Level-1 prime `p_1973` is natively valid for $\mathcal{H}_5$!
   - Even better: `P251_C5` has tiny cofactor **`c = 5`** (compared to `P136_C115`'s `c = 115`), meaning standard $M = 2$ $\mathcal{O}_5$-Qlapoti succeeds in **1–2 trials** rather than `12–423` rejection-sampling trials! Consequently, although each individual 4-limb field operation is $\sim 2.0\text{–}2.5\times$ slower than 3-limb `P136_C115`, the **full end-to-end native Rust `sign_rust` median latency on `P251_C5` is projected to be *faster* than `P136_C115`'s `~624 ms` (`c=115`) median** (around `~100–200 ms` total!), while achieving **`pk + sig = 372 B`** (`10.0×` smaller than `ML-DSA-44`), exact Wesolowski-parity with `SQIsign-I` ($2^{83.4}$), $2^{247.0}$ Classical CS, $2^{123.5}$ Grover-CS, and $2^{164.6}$ against $|V|^{1/3}$.
   - Furthermore, `P251_C5` has $v_3(p-1) = 4$ and $3 \nmid (p+1)$, so Track N's exact **0-loop 27-entry norm-reduced `fast_cbrt`** applies unchanged!

2. **Full Wesolowski-Resistant `P384_C177` (`550 B`) / `P388_C33` (`559 B`) Preserves the Compact-Signature Value Proposition:**
   - Even in the **most pessimistic cryptanalytic future**—where Wesolowski (2026/1486) lifts directly to $B_p(\mathcal{O}_5)$ at bare exponent $p^{1/3}$ with negligible $p^{o(1)}$ overhead—scaling `HumbertSign-2D v2` to `P384_C177` (`550 B`) or `P388_C33` (`559 B`) restores full $\ge 2^{128}$ security across **every** known classical and quantum threat model while staying **`6.7×–6.8×` smaller than `ML-DSA-44` (`3,732 B`)** and fitting comfortably inside **`18.6%–18.9%` of a single QR v40-L code** (at an estimated `~75–110 ms` single-core M4 Pro verification latency).
   - *(Cross-reference with earlier tracks in this repository: Track D's `Dual-2b` KLPT encoding—which omits `X'_aux` from `sig` at the cost of `SigningKLPT`—measured `pk + sig = 198 B` at `P136_257` and `347 B` at `P256_617`; Track I's real 6-block `P151_C5` measured `273 B` in `28.17 ms` Rust Verify. All wire counts across Tracks D, I, J, K, and N are mutually consistent.)*

---

## 5. Open Cryptanalytic Research Agenda

Before any standalone deployment of `HumbertSign-2D v2` (even at `P251_C5` or `P384_C177`) or `Humbert7Sign`, five concrete open problems require independent external scrutiny:

1. **Higher-Dimensional Generalization of Wesolowski (2026/1486):** Determine whether the $p^{1/3+o(1)}$ Frobenius/smoothness algorithm lifts to definite quaternion algebras $B_p(\mathcal{O}_5)$ and $B_p(\mathcal{O}_7^+)$, and if so, whether its exponent scales as $p^{1/3+o(1)}$ (requiring `P384+`) or $|V|^{1/3+o(1)} = p^{g/3+o(1)}$ (where `P199+` already suffices on $\mathcal{H}_5$).
2. **Sub-$p$ Split-Locus Reductions on $\mathcal{H}_5$ and 2D-Divisor Reductions on $\mathcal{H}_7$:** Determine whether there exists any algebraic reduction from generic superspecial $X \in \mathcal{H}_5$ to the diagonal locus $E \times E$ faster than the $\tilde{O}(p)$ classical / $\tilde{O}(p^{1/2})$ Grover walk, or any reduction on $\mathcal{H}_7$ exploiting codimension-1 divisors (such as the hyperelliptic locus $\theta_e = 0$).
3. **Formal Zero-Knowledge Statistical Distance Proof:** Prove negligible statistical distance between real `HumbertSign-2D v2` transcripts $(X'_{\mathrm{aux}}, M, \mathrm{dual\_ch})$ and an efficient simulator over $2^{64}$ queries (likely adopting fixed `e_ver` padding and small-cofactor `c = 5` primes such as `P251_C5`).
4. **Constant-Time Signer Hardening:** Eliminate secret-dependent control flow and variable-limb arithmetic in 8D LLL, HNF, $\mathcal{O}_5[i]$-Cornacchia, and `act_o0_on_basis` in `e2e_rust_signer.rs`, and validate full `sign_rust` under `dudect` / microarchitectural timing tests.
5. **Implementation & Benchmarking of Conservative Regimes (`P251_C5` and `P384_C177`):** Instantiate `rust_humbertsign_2d_v2` at 4 limbs (`P251_C5`, `372 B`) and 6 limbs (`P384_C177`, `550 B`) to replace the analytical latency projections in §4.2 with directly measured end-to-end timings.

---

*Reproducibility:* Run `python3 pqc_v4/security_params_check.py` to independently re-verify every prime certification, wire-size byte breakdown, QR percentage, ML-DSA ratio, and threat-model exponent reported in Sections 1–8.

---

## 9. Post-Wesolowski Resolution, Effective $P_g \ge p^{-o(1)}$ Proof & PQC v5–v6 Hardening (Tracks R, T, U, X, Y, Z1–Z5)

Following the initial cryptanalytic audit in Sections 1–8, Tracks R, T, U, X, Y (`pqc_v5/`) and Z1–Z5 (`pqc_v6/`) closed the main open security and parameter questions (documented in full in [`paper/Post_Wesolowski_HigherDim_RM_Paper.pdf`](./paper/Post_Wesolowski_HigherDim_RM_Paper.pdf)):

1. **Higher-Dimensional Wesolowski Scaling & Effective Lower Bound (`pqc_v5/track_r_*`, `track_y_*`):**
   - Proved unconditionally and effectively that on split $\mathcal{H}_5$ ($g=2$) and $\mathcal{H}_7$ ($g=3$), the smooth Frobenius-isogeny hit probability satisfies $P_g \ge \exp(-O_g(\sqrt{\log p \log\log p})) = p^{-o(1)}$ (basis-free $F$-rank-2 concentration + Louboutin effective $K \ll_F (\log p)^g(\log\log p)^{2g}$ + Stark multiplicity-$g$ zero-free bound eliminating Siegel-zero ineffectivity for $g \ge 2$).
   - Within the oriented cyclic $\mathcal{O}_F$-isogeny evaluation model, generalized Wesolowski solves $\mathsf{OneEnd}_{\mathcal{O}_F}$ in $p^{g/3+o(1)} = |V_g|^{1/3+o(1)}$ classical time/memory ($p^{2g/9+o(1)}$ quantumly under QRAM), while first-moment balancing unconditionally rules out faster exponents for this strategy.
   - For $\mathsf{OneEnd}_{\mathcal{O}_F} \to \mathsf{EndRing}_{\mathcal{O}_F}$, adjoining the explicit $p$-quotient generator $\beta = \frac{1}{p}\alpha_1\alpha_2 = -\widehat{\varphi_1}\circ\varphi_2 \in \mathcal{O}_A$ removes the forced $p^g$ index factor (certified in `FrobeniusDistributionBounds.lean`), and uniqueness of the division-algebra maximal order saturates all ramified $\mathfrak{p}_i \mid p$ deterministically in $\operatorname{poly}(\log p)$; only large unramified primes $\mathfrak{q}\nmid p$ ($N\mathfrak{q} > B$) remain as a clean open lemma (higher-dimensional Page–Wesolowski `2023/1399`).
   - Consequently, `P136_C115` (`207 B`) drops to $2^{90.7+o(1)}$ classically and is **retired as a historical benchmark**.
2. **Post-Wesolowski Parameter Profiles & Concrete NIST Quantum Cost (`pqc_v5/track_t_*`, `pqc_v6/track_z4_*`):**
   - **`P208_C3` (`306 B` v3 / `319 B` v4 ZK):** Cl-Wes `2^{138.4+o(1)}` (`2^{161.5}` w/ Dickman), Zero-QRAM Grover `2^{102.1}`, Free-QRAM Q-Tani–Wes `2^{92.3}` (`2^{120.7}` ops / `2^{145.6}` gates w/ Dickman; `2^{153.2}` Circuit-QRAM) — exceeding `SQIsign-384` (`~320 B`) by `+5.5` to `+16.0` bits across all 3 quantum models.
   - **`P251_C5` (`371 B` v3 / `384 B` v4 ZK):** Cl-Wes `2^{166.9+o(1)}` (`2^{190.4}` w/ Dickman), Zero-QRAM Grover `2^{123.5}`, Free-QRAM Q-Tani–Wes `2^{111.3}` (**`2^{136.0}`** ops / **`2^{160.1}`** gates w/ Dickman; `2^{179.9}` Circuit-QRAM) — passing all 4 NIST Level-1 criteria simultaneously.
   - **`Humbert7Sign-P194_C19` (6D-Kani `530 B` compressed in Track Z3):** Cl-Wes `2^{194.0+o(1)}`, Zero-QRAM Grover-DG `2^{145.5}`, Free-QRAM Q-Tani–Wes `2^{129.3}` (`2^{155.5}` w/ Dickman) — passing all 4 NIST L1 criteria even without Dickman smoothness.
3. **Formal Statistical Zero-Knowledge (`HumbertSign-2D v4`, `pqc_v6/track_z1_zk_formal_v4/`):**
   - Plain 8D LLL shortest-vector search exhibits an `-11σ` inter-key leak on `Tr(q_resp)` (`t = -10.88` / `-11.32` across 4,000 real ideals). Replacing it with **8D Klein–GPV discrete Gaussian sampling + fixed-band rejection (`ZK-NIST-64`)** eliminates the leak (`t = -0.52 / -0.22`, `KS p = 0.888`) and gives provable $Q_s = 2^{64}$ Rényi HVZK at a cost of only **`+13 B`** (`319 B` / `384 B`), with 9 Tier-A Lean theorems (`HumbertSignZKv4.lean`).
4. **Constant-Time Signer Hardening (`pqc_v6/track_z2_constant_time_signer/`):**
   - Pure safe Rust crate `rust_ct_signer_audit` (`#![forbid(unsafe_code)]`, `0` crates) eliminates timing leaks across 9 signer primitives (`dudect` Welch `|t_crop95|` reduced from `242..2868` down to `<= 3.83 < 4.5` on `9/9` primitives, `0` ARM64 `udiv`/`sdiv` instructions), including Gaussian `divstep` Cornacchia (`30.1 µs`, `1.88×` faster than VT), CT Montgomery ladder on $E_0$ (`69.6 µs`), and oblivious fixed-sweep 8D LLL (`12.56 / 14.63 ms`). Full-pipeline integration (8×8 HNF, Tonelli–Shanks, buffer zeroization, and `ctgrind` / LLVM-MIR audit) remains required before production use.
5. **Exhaustive RM Field Optimality (`pqc_v6/track_z5_new_rm_varieties/`):**
   - Screening all 60 quadratic ($\Delta \le 200$) and 27 cubic ($\Delta \le 1000$) fields confirms $\mathcal{H}_5$ and $\mathcal{H}_7$ are strict global optima for RM-isogeny signatures (no split-2 quadratic field satisfies $h(\mathcal{O}_F[i]) = 1$; $\mathcal{H}_9$ requires degree $d = 17$ in $\mathbb{P}^7$, `35×` heavier than $\mathcal{H}_7$'s $d = 10$).

*Additional reproducibility commands:* `python3 pqc_v6/track_z4_quantum_concrete_cost/quantum_cost_model.py`, `python3 pqc_v6/track_z1_zk_formal_v4/exp_zk_gpv_rejection.py`, and `cargo test --release --manifest-path pqc_v6/track_z2_constant_time_signer/rust_ct_signer_audit/Cargo.toml -- --test-threads=1`.
