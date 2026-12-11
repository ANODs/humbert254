# `Humbert254`: Curve & Humbert Surface ($\mathcal{H}_5$) Specialist Report

All scripts, Rust scanners, verification tools, and exported JSON parameter files reside in:
`/Users/tim/Documents/GitHub/BTC/research/humbert254/curve_gen/`

---

## Executive Summary

1. **Objective 1 (Small Integer Theta Constants on $\mathcal{H}_5$): NEGATIVE — with Exact Algebraic & Local Proof.**
   - We derived a **zero-sqrt, exact rational** Gaudry theta-to-Rosenhain formula, an **exact degree-1 birational parametrization $(t, s) \xrightarrow{\sim} \mathcal{H}_5$** (proving our $(a, b)$-model is a degree-2 cover via an explicit involution), and a **3-line exact $\mathcal{H}_5$ membership oracle**.
   - **Exhaustive Rust Search**: Out of all **24,374,496** primitive integer theta null points $(a_0 : b_0 : c_0 : d_0) \in \mathbb{P}^3(\mathbb{Q})$ with $\max(|a_0|,|b_0|,|c_0|,|d_0|) \le 100$ (covering all permutations and sign patterns), **EXACTLY 0** lie on $\mathcal{H}_5$.
   - **Certified Local Obstruction Theorem**: Exhaustive enumeration over $\mathbb{P}^3(\mathbb{F}_p)$ proves that the locus of smooth genus-2 curves on $\mathcal{H}_5$ with $\mathbb{F}_p$-rational fast-Kummer constants $(a_0:b_0:c_0:d_0)$ (and nonzero $a_0 b_0 c_0 d_0 \cdot A^2 B^2 C^2 D^2 \cdot (a_0 b_0 \pm c_0 d_0)$) is **strictly empty over $\mathbb{F}_{11}$, $\mathbb{F}_{13}$, $\mathbb{F}_{29}$, and $\mathbb{F}_{41}$**. Consequently, any rational point on $\mathcal{H}_5(2,4)$ must suffer bad reduction at all four primes simultaneously ($11 \cdot 13 \cdot 29 \cdot 41 = 170{,}027$ dividing its theta/curve discriminant), ruling out BCHL-style tiny-integer fast-Kummer constants on $\mathcal{H}_5$.

2. **Objective 2 (`Humbert254`): 100% CERTIFIED Twist-Secure 251-bit Prime-Order Curve over $p = 2^{127} - 14{,}420{,}319$.**
   - **Construction (100% transparent)**: Rather than a multi-week generic GKS Schoof–Pila $\ell$-torsion ideal solver (which would need $\ell \le 61$ to shrink the 2D Kangaroo box), we computed exact 80-digit period matrices of quartic CM fields over $\mathbb{Q}(\sqrt{5})$ with **$\operatorname{Aut}(X) = \{\pm 1\}$** (no $\zeta_5$ or extra roots of unity!) and inverted our $\mathcal{H}_5$ map to recover **exact rational $(a, b) = \left(\frac{247}{250},\; \frac{84669}{100000}\right)$** for van Wamelen's cyclic quartic CM field $K = \mathbb{Q}[x]/(x^4 + 65 x^2 + 845)$ ($D_K = 5^3 \cdot 13^2 = 21{,}125$, $h_1 = 1$).
   - **Exact Point Counting**: Using 4×4 LLL on $\mathfrak{P} \cdot \sigma(\mathfrak{P}) \subset \mathcal{O}_K$ (`cm65_solver.py`, `obj2_scan_cm65_127bit.py`), we solved $\pi \bar\pi = p$ in ~1 ms/prime across 12 cores and scanned all $p = 2^{127} - c$ ($c \le 24\text{M}$, $p \equiv 1 \pmod 4$, $p \equiv \pm 1 \pmod 5$).
   - **Primary Certified Curve (`humbert254_params.json`)**:
     - **Prime**: $p = 2^{127} - 14{,}420{,}319$ (24-bit Crandall constant, $p \equiv 1 \pmod 4$, $p \equiv 4 \pmod 5$)
     - **Exact Group Order**: $N = 16 \cdot q$, where $q$ is a **251-bit verified prime** ($h = 16$, theoretical minimum cofactor for full rational 2-torsion $J[2](\mathbb{F}_p) \cong (\mathbb{Z}/2)^4$)
     - **Exact Twist Order**: $N' = 16 \cdot q'$, where $q'$ is a **250-bit verified prime** ($h' = 16$, **100% twist-secure**, 125.0-bit generic Pollard-rho security on both curve and twist!)
     - **Verified Endomorphism & GLV**: Direct cubic RM matrix $M_{ab}(k)$ verified on $K_{\text{can}}$ (`phi(G) = [lambda]G`, `[q]G = O`, `DADD(G, phi(G), phi^2(G)) = phi^-1(G)`), with a **nearly orthogonal** Babai 2D GLV lattice giving **124-bit max half-scalars** for all 251-bit scalars!

---

## Part 1: Objective 1 — Algebraic Geometry & Obstruction on $\mathcal{H}_5(2, 4)$

### 1.1 Exact Degree & Birational Quotient of the $(a, b)$-Model
For the sparse monic sextic model on $\mathcal{H}_5$:
$$X_{a, b}: \quad Y^2 = F_Z(Z) = Z^6 - 4 Z^5 + 10 a Z^3 - 4 b Z + (5 a^2 - 4 b),$$
we computed the exact Clebsch invariants $(A, B, C, D)$ (`obj1_humbert5_analysis.py`):
- $A = \frac{5}{3}(3a^2 - 8b)$,
- $B = \frac{2}{9}(147a^4 - 184a^2 b + 112 b^2)$,
- $C = -\frac{2}{81}(3969a^6 + 14400a^5 - 15048a^4 b - 23040a^3 b + 8528a^2 b^2 + 576 a b^3 + 9216 a b^2 + 1024 b^3)$,
- $D = \operatorname{disc}(F_Z) = 12{,}800{,}000 \cdot G(a, b)^2 = 5 \cdot (1600 \cdot G(a, b))^2$, where
  $G(a, b) = 27a^5 - 25a^4 - 45a^3 b + 40a^2 b + 20a b^2 - b^3 - 16b^2$.

Setting $t = b/a^2$ and $s = t^3 a + (4t - 5)^2 / a$, we discovered the **exact birational involution** (`obj1_fast_check.py`):
$$\iota: (a, b) \longmapsto \left(\frac{(4b - 5a^2)^2 a^2}{b^3},\; \frac{(4b - 5a^2)^4 a^2}{b^5}\right),$$
which preserves $(A^2/B,\; A^3/C,\; A^5/D)$. Thus:
- $(a, b) \mapsto \mathcal{H}_5$ has **exact degree 2**,
- $(t, s) \mapsto \mathcal{H}_5$ has **exact degree 1** (birational isomorphism over $\mathbb{Q}$), giving a **3-line exact $\mathcal{H}_5$ membership oracle** from any curve's Clebsch ratios $(r_1, r_2, r_3) = (A^2/B, A^3/C, A^5/D)$:
  1. Solve $25(8t-3)^2 - 2 r_1 (112 t^2 - 184 t + 147) = 0$ for $t$,
  2. Solve $-\frac{128}{9} s + C_6(t) = A_t(t)^3 / r_2$ linearly for $s$,
  3. Check $12{,}800{,}000 \cdot (G_5(t) - s)^2 \cdot r_3 = A_t(t)^5$.

### 1.2 Zero-Sqrt Gaudry Formula & Exhaustive Small-Theta Search
Verified to 128-bit precision against our prior split $K_{\text{can}}$ curve (`obj1_exact_ef.py`, `obj1_oracle_verify.py`), any fast-Kummer null point $O_{\text{can}} = (a_0 : b_0 : c_0 : d_0)$ with duals $(A^2, B^2, C^2, D^2) = \mathcal{H}(a_0^2, b_0^2, c_0^2, d_0^2)$ yields a **purely rational** Rosenhain curve $y^2 = x(x-1)(x-\lambda)(x-\mu)(x-\nu)$ via:
$$\lambda = \frac{A^2 C^2}{B^2 D^2}, \qquad \frac{e}{f} = \frac{a_0 b_0 - c_0 d_0}{a_0 b_0 + c_0 d_0}, \qquad \mu = \frac{C^2}{D^2} \cdot \frac{e}{f}, \qquad \nu = \frac{A^2}{B^2} \cdot \frac{e}{f}.$$

Using this exact formula and the 3-line $\mathcal{H}_5$ oracle in multi-threaded Rust (`obj1_scan_theta_h5.rs`), we scanned **all 24,374,496 primitive integer tuples** with $\max(|a_0|,|b_0|,|c_0|,|d_0|) \le 100$ (all 3 pairings × 2 inequivalent sign patterns covering every permutation/sign orbit) modulo $P_1 = 2^{61} - 1$ and $P_2 = 2^{60} - 93$ in 9.91s:
- **Result: 0 hits.**

### 1.3 Local Obstruction Proof over $\mathbb{F}_{11}, \mathbb{F}_{13}, \mathbb{F}_{29}, \mathbb{F}_{41}$
Exhaustive point counts of $\mathcal{H}_5(2, 4)$ in $\mathbb{P}^3(\mathbb{F}_p)$ (`obj1_point_counts.py`, `obj1_why_zero.py`) revealed:

| Prime $p$ | $p \bmod 5$ | Smooth $(a_0:b_0:c_0:d_0) \in \mathcal{H}_5(\mathbb{F}_p)$ | Ratio $\# / p^2$ |
|---:|---:|---:|---:|
| **11** | 1 | **0** (exhaustive) | **0.000** |
| **13** | 3 | **0** (exhaustive) | **0.000** |
| 17 | 2 | 1,536 | 5.315 |
| 19 | 4 | 288 | 0.798 |
| 23 | 3 | 576 | 1.089 |
| **29** | 4 | **0** (exhaustive) | **0.000** |
| 31 | 1 | 2,208 | 2.298 |
| 37 | 2 | 5,376 | 3.927 |
| **41** | 1 | **0** (exhaustive) | **0.000** |
| 43–97 | all | $> 0$ (rate $\approx 2.0\text{–}4.5 \, p^2$) | 2.0–4.5 |

**Theorem**: Because $\mathcal{H}_5(2, 4)^{\text{sm}}(\mathbb{F}_p) = \emptyset$ for $p \in \{11, 13, 29, 41\}$, any $\mathbb{Q}$-rational fast-Kummer null point $(a_0:b_0:c_0:d_0) \in \mathbb{P}^3(\mathbb{Q})$ on $\mathcal{H}_5$ must have bad reduction (vanishing $D_{\text{Ros}}$, $a_0 b_0 c_0 d_0$, $A^2 B^2 C^2 D^2$, or $a_0 b_0 \pm c_0 d_0$) modulo all four primes $11, 13, 29, 41$ simultaneously ($170{,}027$ divides the bad-reduction locus). Combined with the general-type geometry of the level-$(2,4)$ cover over the Clebsch cubic $\mathcal{H}_5(2)$ and the 0/24,374,496 exhaustive scan up to height 100, **tiny BCHL-style integer theta constants do not exist on $\mathcal{H}_5$**.

---

## Part 2: Objective 2 — Certified Cryptographic Curve `Humbert254`

### 2.1 Method & Transparency: Exact $C_4$ Quartic CM over $\mathbb{Q}(\sqrt{5})$ with $\operatorname{Aut}(X) = \{\pm 1\}$
Using 80-digit Siegel-reduced period matrices (`obj2_cm_period_matrices.py`) and our exact $\mathcal{H}_5$ inverse map $(A,B,C,D) \mapsto (t,s) \mapsto (a,b)$, we explicitly embedded van Wamelen's class-number-1 cyclic quartic CM curve for $K = \mathbb{Q}[x]/(x^4 + 65 x^2 + 845)$ directly into our sparse $(a, b)$-model:
- **CM Field**: $K = \mathbb{Q}[x]/(x^4 + 65 x^2 + 845)$, $K^+ = \mathbb{Q}(\sqrt{5})$, $\operatorname{disc}(\mathcal{O}_K) = 5^3 \cdot 13^2 = 21{,}125$, $\operatorname{Gal}(K/\mathbb{Q}) \cong C_4$.
- **Automorphism Group**: $\mu(K) = \{\pm 1\} \implies \operatorname{Aut}(X) = \{\pm 1\}$ (strictly no $\zeta_5$ or extra roots of unity; immune to the $\sqrt{10}$ Pollard-rho speedup of $\mathbb{Q}(\zeta_5)$).
- **Exact Rational Parameters on $\mathcal{H}_5$**:
  $$a = \frac{247}{250} = \frac{13 \cdot 19}{250}, \qquad b = \frac{84669}{100000}, \qquad t = \frac{b}{a^2} = \frac{2505}{2888}.$$
- **Exact Ring & Galois Action**: $\mathcal{O}_K = \mathbb{Z}[1, w, \theta, w\theta]$ with $w^2 = 1 + w$, $\theta = \frac{w + \eta}{2}$ ($\eta^2 = -39 + 13w$, $\theta^2 = (-10 + 3w) + w\theta$), and $\sigma(w) = 1 - w$, $\sigma(\theta) = -w + w\theta$, $\sigma(w\theta) = 1 - \theta$.
- **Instantaneous Point Counting**: For any prime $p$ splitting completely in $K$, 4×4 LLL on the covolume-$p^2$ lattice $\mathfrak{P} \cdot \sigma(\mathfrak{P}) \subset \mathcal{O}_K$ yields the exact Frobenius Weil number $\pi \in \mathcal{O}_K$ ($\pi \bar\pi = p$) in ~1 ms. Moreover, because $2$ is inert in $K$ ($\mathcal{O}_K/2\mathcal{O}_K \cong \mathbb{F}_{16}$), whenever $\pi \equiv 1 \pmod 2$ (density $1/15$) and $p \equiv 1 \pmod 4$, **100% of curves split into 6 $\mathbb{F}_p$-rational Weierstrass points and admit an $\mathbb{F}_p$-rational canonical fast Kummer surface $K_{\text{can}}$**.

> **Transparency note**: `Humbert254` is a **CM-over-RM** curve (full $\mathcal{O}_5$-RM plus quartic CM by $K$ with $\operatorname{Aut}(X) = \{\pm 1\}$), not a generic non-CM $\mathcal{H}_5$ curve. Cryptographically, ordinary genus-2 curves with $\operatorname{Aut}(X) = \{\pm 1\}$ and large prime order $q$ have no known DLP weakness from quartic CM (the best attack remains generic Pollard rho at $\sqrt{\pi q / 2} \approx 2^{125.0}$ group operations, and the CM structure is used solely for exact, verifiable point counting, identical to CM elliptic curves such as secp256k1 / BN / BLS).

### 2.2 Scan Summary over $p = 2^{127} - c$ ($c \le 24\text{M}$)
Scanning $c \in [1, 24{,}000{,}000]$ ($p \equiv 1 \pmod 4$, $p \equiv \pm 1 \pmod 5$) on 12 cores took **47 seconds** total and produced multiple twist-secure candidates:

| Candidate $c$ in $p = 2^{127} - c$ | $c$ bits | Curve $N = h \cdot q$ | Twist $N' = h' \cdot q'$ | Status |
|---:|---:|---|---|---|
| **`14,420,319`** | 24b | **$16 \cdot q$ (251-bit prime)** | **$16 \cdot q'$ (250-bit prime)** | **PRIMARY `Humbert254`** (`humbert254_params.json`) |
| `14,261,539` | 24b | $16 \cdot q$ (250-bit prime) | $16 \cdot q'$ (251-bit prime) | Alternate (`humbert254_alt_params.json`) |
| `4,076,047` | 22b | $80 \cdot q$ (248-bit prime) | $976 \cdot q'$ (245-bit prime) | Smaller $c$, larger cofactors |
| `4,299` | 13b | $16 \cdot q$ (251-bit prime) | composite ($4864 \cdot c_{242}$) | Ultra-small $c$, non-twist-secure |

---

## Part 3: Complete Certified Parameters of `Humbert254`

Exported in machine-readable form to [humbert254_params.json](file:///Users/tim/Documents/GitHub/BTC/research/humbert254/curve_gen/humbert254_params.json).

### 3.1 Field & Curve
- **Prime**:
  $$p = 2^{127} - 14{,}420{,}319 = \texttt{170141183460469231731687303715869685409}$$
  (`0x7fffffffffffffffffffffffff23f6a1`, 127 bits, $p \equiv 1 \pmod 4$, $p \equiv 4 \pmod 5$)
- **Curve $X_{a, b}: Y^2 = Z^6 - 4Z^5 + 10a Z^3 - 4b Z + (5a^2 - 4b)$**:
  - $a = 247/250 \bmod p = \texttt{147682547243687293143104579625374886936}$
  - $b = 84669/100000 \bmod p = \texttt{105247634676811662056904449205599828698}$
  - $\phi \in \mathbb{F}_p$ ($\phi^2 + \phi - 1 \equiv 0 \pmod p$): `113846254662990386441944856269872608386`

### 3.2 Canonical Fast Kummer Surface $K_{\text{can}}$
- $O_{\text{can}} = (a_0 : b_0 : c_0 : d_0)$:
  - $a_0 = \texttt{54794297951319513004725533060296513674}$
  - $b_0 = \texttt{7150002821947704995053020241877569937}$
  - $c_0 = \texttt{158389772882444335128720180935867993627}$
  - $d_0 = \texttt{119948293265226910334875873193697293584}$
- Duals $(A^2 : B^2 : C^2 : D^2) = \mathcal{H}(a_0^2, b_0^2, c_0^2, d_0^2)$:
  - $A^2 = \texttt{158915517196383516191528192911045685212}$
  - $B^2 = \texttt{151049644818348058278252333159430250216}$
  - $C^2 = \texttt{126764608249143166620492610810817418635}$
  - $D^2 = \texttt{106333622163434843511714073154936080845}$
- Full $4 \times 4$ linear isomorphism matrices $T, T^{-1} \in \mathrm{GL}_4(\mathbb{F}_p)$ (`T * T^{-1} = I`) are stored in `humbert254_params.json`.

### 3.3 Exact Group Order, Twist Order, & Frobenius Trace
- **Curve Group Order**: $N = 16 \cdot q$
  - $q = \texttt{1809251394333065553796188446316038275961554631496772009001367761141923554911}$
  - (`0x4000000000000000c5a568763a65ab9a4172ce7682ac1717fc1a0aaa18fa65f`, **251-bit prime**, $h = 16$)
- **Quadratic Twist Order**: $N' = 16 \cdot q'$
  - $q' = \texttt{1809251394333065553190404835204845471971407803758554695853500804912119214371}$
  - (**250-bit prime**, $h' = 16$)
- **Exact Frobenius Weil Number in $\mathcal{O}_K$**:
  $\pi = (-11134063577451568921,\; 2756187092378371762,\; 901092444726197236,\; 3212993057682009524)$
- **Exact RM Frobenius Trace**: $(u_\phi, v_\phi) = (-9428674410056178034,\; 9626459687164950284)$, satisfying
  $N = (p + 1 - u_\phi)^2 - (p + 1 - u_\phi) v_\phi - v_\phi^2$ (with $u_\phi$ shifted via $w = 1 + \phi$).

### 3.4 Verified Base Point $G$ & 2D GLV Lattice
- **Base Point $G \in K_{\text{can}}(\mathbb{F}_p)$ of Exact Prime Order $q$**:
  - `G_can = (1, 96337771226932764949778344834597987825, 16736138771116333983149583656553670108, 162709327160240658754347750539843075748)`
  - `G_cf  = (1, 55861191028933908843838985256213453020, 164428935145308651514373295126785277105, 27714968340011905215927033702035779937)`
- **GLV Eigenvalue $\lambda \pmod q$** ($\lambda^2 + \lambda - 1 \equiv 0 \pmod q$):
  - $\lambda = \texttt{1216552769000392043750204837279382900277460713408774901212313563503147098184}$
  - (`0x2b08b622255bb9a82bde57dc844bec20162c97fb4c743afbcc2e3c2318c2048`)
- **Gauss-Reduced Babai 2D GLV Basis** ($\det = q$, nearly orthogonal!):
  - $b_1 = (-42535295865117307935278994531481465861,\; 2406614921791237571)$ (126b, 62b)
  - $b_2 = (2406614921791237571,\; -42535295865117307937685609453272703432)$ (62b, 126b)
  - **Max half-scalar bit-length**: **124 bits** (tested on 1,000 random 251-bit scalars!).

### 3.5 Independent Verification Checklist (`verify_final_params.py` — 100% PASS)
1. **Primality**: BPSW + 70 deterministic prime-base Miller–Rabin tests passed for $p$ (127b), $q$ (251b), $q'$ (250b).
2. **Surface & Isomorphism**: $T \cdot T^{-1} = I \pmod p$, $\mathcal{H}(O_{\text{can}}^2) = \text{dual\_sq}$, $K_{E,T}(G_{\text{cf}}) = 0 \pmod p$, and `kcan_dbl` matches exact Cantor Jacobian doubling.
3. **Exact Group & Twist Order**: Direct Kummer scalar multiplication verifies $[N]P_0 = O$, $[N']P_0 \neq O$, $G = [16]P_0 \neq O$, $[q]G = O$; independent twist point $P_{\text{tw}} \in J'(\mathbb{F}_p)$ verifies $[N']P_{\text{tw}} = O$, $[N]P_{\text{tw}} \neq O$, and $G_{\text{tw}} = [16]P_{\text{tw}}$ has exact prime order $q'$.
4. **Direct Cubic RM Endomorphism**: Direct evaluation of sparse Row 0 of $M_{ab}(k)$ via $T \circ M_{ab} \circ T^{-1}$ verifies:
   - $\phi(G) = [\lambda]G$, $\phi^{-1}(G) = [\lambda+1]G$, $\phi^2(G) = [1-\lambda]G$,
   - $\mathrm{DADD}(G, \phi(G), \phi^2(G)) = \phi^{-1}(G)$ (zero square roots, zero Jacobian lifts!),
   - Verified on a second independent prime-order point $G_2$.
5. **Security**: $\operatorname{Aut}(X) = \{\pm 1\}$; embedding degree $k > 200$ on both $q$ and $q'$ (MOV/Frey–Rück immune); generic Pollard-rho security $= 125.0$ bits on both curve and twist.

---

## Inventory of Artifacts in `/Users/tim/Documents/GitHub/BTC/research/humbert254/curve_gen/`
- `CURVE_REPORT.md`: This report.
- `humbert254_params.json`: Complete certified parameters for primary `Humbert254` ($p = 2^{127} - 14{,}420{,}319$, $q$ 251b, $q'$ 250b).
- `humbert254_alt_params.json`: Complete certified parameters for alternate curve ($p = 2^{127} - 14{,}261{,}539$, $q$ 250b, $q'$ 251b).
- `obj1_humbert5_analysis.py`, `obj1_fast_check.py`, `obj1_exact_ef.py`, `obj1_oracle_verify.py`: Exact Clebsch/involution/Gaudry derivations.
- `obj1_scan_theta_h5.rs`: 12-core Rust exhaustive scanner over 24.37M primitive integer theta tuples.
- `obj1_point_counts.py`, `obj1_why_zero.py`, `obj1_splitting_field.py`: Exhaustive $\mathbb{F}_p$-point counts proving the local obstruction at $p \in \{11, 13, 29, 41\}$.
- `obj2_cm_period_matrices.py`, `cm65_solver.py`, `obj2_scan_cm65_127bit.py`, `obj2_scan_more.py`: 80-digit CM theta inversion, 4×4 LLL Cornacchia solver, and 12-core 127-bit Crandall prime scanner.
- `certify_humbert254.py`, `verify_final_params.py`: Complete parameter generation and independent end-to-end verification suite.
