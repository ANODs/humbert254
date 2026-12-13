# Hostile External Auditor's Dossier & Cryptanalysis Challenge Package
## `HumbertSign-2D` ($\mathcal{H}_5$, Genus 2 $\mathcal{O}_5$-RM) & `Humbert7Sign-2D` ($\mathcal{H}_7$, Genus 3 $\mathcal{O}_7^+$-RM)

**Document Version:** Track Z16 External Audit Preparation v1.0 (December 2026)  
**Intended Audience:** Independent IACR cryptanalysts, NIST PQC reviewers, NCC Group / Trail of Bits security auditors, and external grant/conference referees  
**Workspace:** [`track_z16_external_audit_prep/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z16_external_audit_prep/)  
**Executable Artifacts (100% Python 3 stdlib, zero external dependencies):**
- Shared arithmetic & isogeny core: [`rm_isogeny_core.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z16_external_audit_prep/rm_isogeny_core.py)
- Darmstadt-style challenge generator: [`generate_cryptanalysis_challenges.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z16_external_audit_prep/generate_cryptanalysis_challenges.py) $\to$ [`output/challenges_h5_h7.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z16_external_audit_prep/output/challenges_h5_h7.json)
- Hint-free toy attack & Frobenius/split-locus verifier: [`run_toy_cryptanalysis.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z16_external_audit_prep/run_toy_cryptanalysis.py) $\to$ [`output/toy_attack_results.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z16_external_audit_prep/output/toy_attack_results.json)

---

> ### EXECUTIVE RED-FLAG DISCLOSURE (READ FIRST)
>
> 1. **NOT Standalone Production-Ready:** Neither `HumbertSign-2D` ($\mathcal{H}_5$) nor `Humbert7Sign-2D` ($\mathcal{H}_7$) has undergone multi-year independent external cryptanalysis. **Neither scheme is NIST-approved, NIST-submitted, or FIPS-validated.** Neither should be deployed standalone for real-world security today.
> 2. **Known Unresolved Engineering & Proof Gaps Disclosed Up Front:**
>    - **`HumbertSign-2D v3` (`306 B` / `371 B`) leaks `-11σ` on internal response trace `Tr(q_resp)`** via plain 8D LLL (`Track Z1`). Formal $Q_s = 2^{64}$ Rényi HVZK (`HumbertSign-2D v4`, `+13 B` $\to$ `319 B` / `384 B`) is proved in Lean 4, verified in Python, and **now compiled & measured in Track Z13 `HybridSign-v2` (Rust + CLI + C ABI + WASM, `14.91 / 20.35 ms` Cold Verify), though NOT yet migrated into the standalone `wallet/` `v3` browser demo**, and full end-to-end simulation still requires 2-step commitment mixing (`E_COM = 268 / 311`) and removing `NU_RATIO_CAP = 0.85` Qlapoti screening bias.
>    - **Shipped Rust/WASM `v3` Signer is STILL Variable-Time:** Track Z2 hardened 9 core primitives in a standalone crate (`rust_ct_signer_audit`, `dudect` `|t_crop95| <= 3.83`), **but 8×8 HNF, secret-prime Tonelli–Shanks, Qlapoti screening, stack zeroization, full-pipeline integration, and `x86_64` `ctgrind`/Valgrind CI remain open.**
>    - **`Humbert7Sign-2D` (`Track Z10/Z11/Z12`)** has a standalone zero-oracle safe-Rust verifier, **but** its 12D-LLL / $E_0^3$-Qlapoti witness generation still runs in unhardened Python, lacks a formal 12D Klein–GPV ZK proof, and its inert primes lack a formal extension of our split-prime $P_g \ge p^{-o(1)}$ theorem.
>    - **Retired / Broken Prototypes:** `P136_C115` (`207 B`) is **RETIRED** (drops to `2^{102.8}` classical Wesolowski ops / `2^{119.6}` bit-gates $< 2^{143}$). `P88_H7` / `P88_SMOOTH` are **experimental small-$p$ prototypes only** (fail $|V|^{1/3}$ at `2^{84.3}` and any hypothetical 2D-divisor attack at `2^{87}` cl / `2^{43.5}` quantum).
> 3. **Safe Deployment Path Today:** Use **Strong-Nesting `HybridSign-v2` (`ML-DSA-44 + HumbertSign-2D v4`)**, where standardized **FIPS 204 `ML-DSA-44`** unconditionally guarantees the NIST-approved EUF-CMA/SUF-CMA floor even under a total 0-day break of the RM-isogeny component.

---

## Section 1: Exact Hardness Assumptions, Known Reductions & Explicit Gaps

### 1.1 Strictly Search Hardness Assumptions (Zero DDH / Gap / Group-Action Assumptions)

Let $F \in \{F_5, F_7\}$ be one of our two totally real cyclic Galois fields of narrow class number $h^+(F) = 1$:
- **Genus 2 ($\mathcal{H}_5$):** $F_5 = \mathbb{Q}(\sqrt{5})$, $\mathcal{O}_5 = \mathbb{Z}[\phi]$ ($\phi^2 + \phi - 1 = 0$), $\Delta_{F_5} = 5$, $\operatorname{Gal}(F_5/\mathbb{Q}) \cong C_2$, inert $(2)$ with $\mathcal{O}_5/(2) \cong \mathbb{F}_4$.
- **Genus 3 ($\mathcal{H}_7$):** $F_7 = \mathbb{Q}(2\cos\tfrac{2\pi}{7})$, $\mathcal{O}_7^+ = \mathbb{Z}[\alpha]$ ($\alpha^3 + \alpha^2 - 2\alpha - 1 = 0$), $\Delta_{F_7} = 49$, $\operatorname{Gal}(F_7/\mathbb{Q}) \cong C_3$, inert $(2)$ with $\mathcal{O}_7^+/(2) \cong \mathbb{F}_8$.

Let $p$ be an odd prime (split in $\mathcal{O}_5$ with $p \equiv 3 \pmod 4$, $p \equiv \pm 1 \pmod 5$ for $\mathcal{H}_5$; split or inert in $\mathcal{O}_7^+$ with $p \equiv 7 \pmod 8$ for $\mathcal{H}_7$), and let $B_p(\mathcal{O}_F) = \left(\frac{-1, -p}{F}\right)$ be the totally definite quaternion algebra of reduced discriminant $(p)\mathcal{O}_F$. Let $(A_0, \lambda_0, \iota_0) = (E_0^g, \lambda_{\mathrm{prod}}, \iota_{\mathrm{std}})$ be the canonical superspecial $\mathcal{O}_F$-PPAV with $\operatorname{End}_{\mathcal{O}_F}(A_0) \cong \mathcal{O}_0 = \mathcal{O}_0^{\mathbb{Q}} \otimes_{\mathbb{Z}} \mathcal{O}_F$.

**Crucial distinction:** Unlike SIDH/CSIDH/DH-based schemes, **neither `HumbertSign-2D` nor `Humbert7Sign-2D` relies on any Decisional Diffie–Hellman (`DDH`), Gap-DH, or commutative group-action hardness assumption.** All long-term key-recovery assumptions are **strictly search problems** on non-commutative maximal $\mathcal{O}_F$-orders:

1. **$\mathsf{RM\text{-}Path}_{\mathcal{O}_F}$ (Oriented / Unoriented RM-Isogeny Path Search):**
   *Input:* Public prime $p$, canonical base $(A_0, \lambda_0, \iota_0)$, and a random superspecial principally polarized $\mathcal{O}_F$-abelian variety $(A_{\mathrm{pk}}, \lambda_{\mathrm{pk}})$ (with or without explicit RM orientation $\iota_{\mathrm{pk}}$) sampled from the Eichler stationary distribution via a Ramanujan-mixed $(2,\dots,2)$-walk.  
   *Goal:* Output an efficiently evaluable $\mathcal{O}_F$-linear isogeny $\varphi : A_0 \to A_{\mathrm{pk}}$ (e.g., a valid $(2,\dots,2)$-walk path or smooth-degree $\mathcal{O}_F$-isogeny representation).
2. **$\mathsf{OneEnd}_{\mathcal{O}_F}$ (Single Non-Scalar RM Endomorphism Search):**
   *Input:* A random superspecial $\mathcal{O}_F$-PPAV $(A, \lambda, \iota)$ over $\mathbb{F}_{p^2}$.  
   *Goal:* Output any efficiently evaluable non-scalar $\mathcal{O}_F$-linear endomorphism $\alpha \in \operatorname{End}_{\mathcal{O}_F}(A) \setminus \mathcal{O}_F$.
3. **$\mathsf{EndRing}_{\mathcal{O}_F}$ (Full RM Endomorphism Ring Search):**
   *Input:* A random superspecial $\mathcal{O}_F$-PPAV $(A, \lambda, \iota)$ over $\mathbb{F}_{p^2}$.  
   *Goal:* Output a basis of a maximal $\mathcal{O}_F$-order $\mathcal{O}_A \subset B_p(\mathcal{O}_F)$ isomorphic to $\operatorname{End}_{\mathcal{O}_F}(A)$, together with evaluation representations of its generators.
4. **Protocol-Level Simulation Assumption ($\mathsf{FIDIO}_{\mathcal{O}_F}$, ZK only):**
   For **polynomial-time** zero-knowledge simulation in the Random Oracle Model (`Track Z1` §6, mirroring `SQIsign2D-West` `ePrint 2024/760`), the simulator queries an idealized Fixed-Degree Isogeny Oracle $\mathrm{FIDIO}(X, q)$ returning a uniformly random primitive $\mathcal{O}_F$-isogeny of degree $q \in \mathcal{O}_F^+$. Statistical HVZK holds unconditionally against unbounded distinguishers without $\mathrm{FIDIO}$, whereas PPT simulation relies on $\mathrm{FIDIO}$ because no PPT algorithm is known to sample an arbitrary odd-prime-degree isogeny from $X_{\mathrm{pk}}$ without knowing $\operatorname{End}_{\mathcal{O}_F}(X_{\mathrm{pk}})$.

### 1.2 Known Reductions & Explicit Mathematical Gaps Ledger

Every reduction and every unclosed mathematical gap from Paper 2 ([`paper_post_wesolowski/main.tex`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_w_wesolowski_paper/paper_post_wesolowski/main.tex)) and Track Y ([`TRACK_Y_REPORT.md`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_y_frobenius_lattice_distribution/TRACK_Y_REPORT.md)) is itemized below:

| Reduction / Theorem | Status | Exact Reference & Scope / Unclosed Gap |
| :--- | :--- | :--- |
| $\mathsf{RM\text{-}Path}_{\mathcal{O}_F} \equiv \mathsf{EndRing}_{\mathcal{O}_F}$ | **PROVED** (heuristic $\mathcal{O}_F$-KLPT) | Nicole bijection ($h^+(F)=1$) + $\mathcal{O}_5$-KLPT / Cubic $\mathcal{O}_7^+$-KLPT + $\mathcal{O}_F$-`IdealToIsogeny` (Tracks D, E, G, O). |
| $\mathsf{OneEnd}_{\mathcal{O}_F} \to \mathsf{EndRing}_{\mathcal{O}_F}$: $p$-quotient order $\widetilde{\mathcal{R}}_{ij}$, ramified $\mathfrak{p}_i \mid p$ saturation & $B$-smooth $\mathfrak{q}\nmid p$ Bruhat–Tits saturation | **PROVED** | Paper 2 **Prop. 2.9(1–3)** (`prop:oneend_to_endring`): adjoining $\beta_{ij} = \frac{1}{p}\alpha_i\alpha_j = -\widehat{\varphi_i}\circ\varphi_j \in \mathcal{O}_A$ strips the forced $p^g \mid [\mathcal{O}_A : \mathcal{O}_F[\alpha_1,\dots,\alpha_k]]$ factor (certified in `FrobeniusDistributionBounds.lean`), unique local maximal order $\mathcal{O}_{B_{F,\mathfrak{p}_i}}$ saturates all $\mathfrak{p}_i \mid p$ in $\operatorname{poly}(\log p)$, and $L_p(1/2)$ factoring + Bruhat–Tits pushforward saturates all $N\mathfrak{q} \le B$. |
| **GAP 1:** $\mathsf{OneEnd}_{\mathcal{O}_F} \to \mathsf{EndRing}_{\mathcal{O}_F}$ for **large unramified primes** $\mathfrak{q} \nmid p$ ($N\mathfrak{q} > B$) | **OPEN LEMMA** | Paper 2 **Prop. 2.9(4)**: Heuristic probability $1 - O(B^{-1})$ for $k \ge 3$ independent calls (Borel $O(N\mathfrak{q}^{-(k-1)})$ + non-split Cartan $O(N\mathfrak{q}^{-2(k-1)})$); an unconditional proof requires generalizing **Page–Wesolowski (`ePrint 2023/1399`, EUROCRYPT 2024)** level-$\mathfrak{q}$ walk-pullback equidistribution to $\mathcal{O}_F$-orders. |
| **GAP 2:** Effective hit lower bound $P_g \ge p^{-o(1)}$ for **inert primes $p$** | **OPEN GAP** | Paper 2 **Thm. 2.7** proves $P_g \ge \exp(-O_g(\sqrt{\log p \log\log p}))$ unconditionally and effectively **ONLY for split primes** ($p \equiv \pm 1 \pmod 5$ on $\mathcal{H}_5$; $p \equiv \pm 1 \pmod 7$ on $\mathcal{H}_7$). **All primary $\mathcal{H}_7$ profiles (`P88`, `P130_C11`, `P194_C19`) use INERT primes** (and inert $\mathcal{H}_5$ uses Eichler orders $\mathcal{O}_0(p)$ with orientation-swapping $w_p = \tau_{\mathrm{mod}} \circ \operatorname{Frob}_p$). Lattice covolume $\det(2Q_A) = 2^g \Delta_F^3 p^g$ and empirical $\delta_A \sim p^{g/3}$ are verified for inert $p$ (Track R & Z16), but the formal $P_g \ge p^{-o(1)}$ proof is **NOT yet proved for inert $p$**. |
| **GAP 3:** Finite-$p$ $p^{o(1)}$ non-fixed constant with **$m = 1$ at $p \le 2^{251}$** | **EXPLICIT CAVEAT** | Paper 2 **Remark 2.11** (`rem:finite_p_asymptotic`): under Thm. 2.7's asymptotic parametrization $B = \exp(\sqrt{\ln p \ln\ln p})$, $m = \lfloor \frac{g\ln p}{6\ln B} \rfloor$, **$m = 1$ throughout** for all $\mathcal{H}_5$ primes $p \le 2^{251}$ (`P136`: $\log_2 B^{2m}=59.69$ vs $\log_2 p^{2/3}=90.56$; `P208`: $77.15$ vs $138.39$; `P251`: $86.30$ vs $166.88$). The asymptotic $p^{o(1)}$ factor has **no proven finite-$p$ constant**; bare $p^{g/3}$ numbers are leading-term model values only, not proven concrete attack costs (concrete Dickman/HT modeling is done separately in Track Z4). |
| **GAP 4:** Oriented cyclic degree-$q$ $\mathcal{O}_F$-isogeny evaluation for **superspecial** varieties | **ALGORITHMIC MODEL** | Paper 2 **Thm. 2.10(2)**: Generalized Wesolowski's $p^{g/3+o(1)}$ upper bound assumes a $\operatorname{poly}(q, \log p)$ oracle for oriented cyclic $\mathfrak{q}$-isogenies ($q \le B = p^{o(1)}$). Published cyclic RM algorithms (Dudeanu–Jetchev–Robert–Vuille) assume *ordinary simple* varieties, while Lubicz–Robert theta isogenies evaluate *scalar* $(q,\dots,q)$-isogenies and need higher-dim Kani/Zarhin embeddings for non-scalar $\mathfrak{q}$. *(Conservative security sizing grants this oracle to the attacker.)* |
| **GAP 5:** Soundness extraction $\mathsf{EUF\text{-}CMA} \to \mathsf{EndRing}_{\mathcal{O}_F}$ (QROM / Forking) | **PARTIAL / STANDARD** | Standard Fiat–Shamir with $2^{128}$ challenge entropy (`L_ch = 64` on $\mathcal{H}_5$, `L_ch = 43` on $\mathcal{H}_7$) gives classical rewinding soundness to finding two distinct connecting isogenies (yielding a non-scalar endomorphism via Kani splitting). Tight QROM extraction (without Forking Lemma loss) has **not** been formalized for `HumbertSign-2D` or `Humbert7Sign-2D`. |

---

## Section 2: Complete 7-Angle Cryptanalytic Attack Surface Matrix

### Master Attack Surface Matrix

| # | Attack Surface / Vector | Best Known Complexity ($\mathcal{H}_5$, $g=2$) | Best Known Complexity ($\mathcal{H}_7$, $g=3$) | Active-Profile Verdict (`P208_C3`, `P251_C5`, `P130_C11`, `P194_C19`) | Audit Status / Red Flags |
| :-: | :--- | :--- | :--- | :--- | :--- |
| **1** | Generic Graph MITM / vOW / Quantum Claw-Finding | Cl MITM: $p/11$; vOW: $p^{3/2}/\sqrt{M}$; Q-Tani: $p^{2/3}$ | Cl MITM: $p^{3/2}/16$; Q-Tani: $p$ | All 4 active profiles $\ge 2^{136}$ Cl MITM & $\ge 2^{126}$ $|V|^{1/3}$ (`P130` is `126.3b` unoriented $\|V\|^{1/3}$ ⚠️) | Verified live by Z16 MITM breaks (`H5-16b..24b`, `H7-16b..24b`, `SHA-256 = True`). |
| **2** | Split-Locus / Costello–Smith / Castryck–Decru / Robert Higher-Dim | Cl CS to $E\times E$: $O(p/2.5)$ ($T_2$) / $O(p/10)$ (vtx); Grover-CS: $O(\sqrt{p/10})$ | Cl to $E^3$: $O(p^2/21)$; **Hyp. 2D divisor (`hyp`):** $O(p)$ Cl / $O(\sqrt{p})$ Gr | **SIDH torsion attacks do NOT apply to `pk`** (no torsion published). `P88` fails 2D-divisor floor; `P130` `MD=2^{64}` 2D-div `2^{118.3} > 2^{106}`. | Z16 confirms **0/2,010** $E \times A_2$ on $\mathcal{H}_7$ & live $E \times E$ hits on `H5-16b`. Open question: sub-$p$ reduction to $E \times E$ or 2D-div exploit on $\mathcal{H}_7$. |
| **3** | Generalized Wesolowski (`2026/1486`) + Concrete NIST L1 (Z4) | Cl: $p^{2/3+o(1)}$ (`+17..20b` Dickman); Q-TW Free-QRAM: $p^{4/9+o(1)}$ (`+22..25b`); Circuit-QRAM: $\Omega(p^{2/3+o(1)})$ | Cl: $p^{1+o(1)}$ (`+16..22b` Dickman); Q-TW Free-QRAM: $p^{2/3+o(1)}$ (`+21..27b`); Circuit-QRAM: $\Omega(p^{1+o(1)})$ | **`P136` FAILS** (`102.8b`, retired). **`P208_C3`** passes M1/M2/M3-gates (`155.8b` Cl, `198.6b` M1, `138.1b` M3-G). **`P251_C5`** & **`P194_C19`** pass **ALL** criteria incl. strict Free-QRAM ops (`136.0b` / `155.5b`). | Z16 confirms exact `det = 500p^2` (`80/80`, $\hat{\alpha}_2=0.697$) & `det = 941192p^3` (`48/48`, $\hat{\alpha}_3=0.993$) up to 24b primes. |
| **4** | RM-Specific Algebraic Attacks (Hilbert polys, $\mathbb{F}_p$-Kuperberg, East 1-sig break) | $\mathbb{F}_p$-pk $\to$ Kuperberg $L_p[1/2]$ (**FATAL**); Zero-Variety East $\to$ **1-sig key recovery** | $\mathbb{F}_p$-pk $\to$ Kuperberg $L_{p^{3/2}}[1/2]$ (**FATAL**); Zero-Variety East $\to$ **1-sig key recovery** | Both traps **explicitly avoided** by $\mathbb{F}_{p^2}$ keys & West-style fresh auxiliary curve $A'_{\mathrm{aux}}$. | Track Z11 executed the 1-sig East break live at `130b`. No algebraic shortcut found from $\mathcal{O}_F$-endomorphisms alone, but **requires independent scrutiny**. |
| **5** | Signature Transcript / Zero-Knowledge Leakage | **`v2/v3` LLL: BROKEN** (`-10.88σ / -11.32σ` `Tr(q_resp)` leak ❌); **`v4` Klein–GPV:** Proved $Q_s=2^{64}$ Rényi HVZK (`+13 B`) | **UNPROVED:** Track U/Z10 uses plain 12D LLL (`e_ver=66..67 / 98..99`), analogous leak risk ❌ | **`v3` MUST be upgraded to `v4` (`319 B / 384 B`)** before any production use. `Humbert7Sign` needs a formal 12D Klein–GPV ZK track. | **RED FLAG:** `v4` is compiled in Track Z13 `HybridSign-v2` (Rust/C/WASM), not yet migrated to standalone `wallet/` `v3` demo; full-transcript sim also needs `E_COM = 268/311` + unbiased $I'_{\mathrm{aux}}$ (no `NU_RATIO_CAP=0.85`). |
| **6** | Side-Channel & Implementation Surface | Field `Fp/Fp2` CT; Track Z2 standalone `9/9` CT primitives (`\|t\| \le 3.83`, `0` ARM64 divs); **shipped `v3` Rust signer VT ❌** | Verifier pure safe-Rust; **Z12 `VerifyScope` public-only guard**; **Python witness signer completely VT ❌** | **NOT production-hardened** until Z2 primitives + CT-HNF + CT-Tonelli + zeroize + `ctgrind`/`x86_64` CI are wired end-to-end. | **RED FLAG:** `dudect` on ARM64 M4 Pro $\ne$ formal CT; LLVM `black_box` fragility & Apple DMP untested; Z12 `VerifyScope` must NEVER wrap signer paths. |
| **7** | Hybrid Combiner & NIST PQC Compliance | **Standalone:** NOT NIST-approved ❌; **`HybridSign-v2` (`ML-DSA-44 + v4`):** FIPS 204 floor (`+8.5%..+10.3%` wire) ✅ | **Standalone:** NOT NIST-approved ❌; Hybrid possible (`+11..+14%`) | **ONLY recommended deployment today:** Strong-Nesting `HybridSign-v2` anchored in FIPS 204 `ML-DSA-44`. | Unforgeability reduces unconditionally to standardized `ML-DSA-44`; FIPS 140-3 boundary requires validated `ML-DSA-44` primitive. |

---

### Angle 1: Generic Graph MITM / van Oorschot–Wiener / Quantum Claw-Finding (Tani / Grover)

- **Exact Superspecial Graph Sizes (Eichler–Shimizu Mass Formulas):**
  - $\mathcal{H}_5$ (split $p \equiv 3 \pmod 4$, $p \equiv \pm 1 \pmod 5$, $\zeta_{F_5}(-1) = 1/30$):
    $$\operatorname{Mass}_{\mathrm{orient}}(\mathcal{H}_5, p) = \frac{(p-1)^2}{60}, \qquad \operatorname{Mass}_{\mathrm{unorient}}(\mathcal{H}_5, p) = \frac{(p-1)^2}{120}.$$
  - $\mathcal{H}_7$ ($\zeta_{F_7}(-1) = -1/21$, $\operatorname{Gal}(F_7/\mathbb{Q}) = C_3$):
    $$\operatorname{Mass}_{\mathrm{orient}}(\mathcal{H}_7, p) = \begin{cases} \frac{p^3 - 1}{84} & (p \text{ inert in } F_7), \\ \frac{(p-1)^3}{84} & (p \text{ split in } F_7), \end{cases} \qquad \operatorname{Mass}_{\mathrm{unorient}}(\mathcal{H}_7, p) = \frac{\operatorname{Mass}_{\mathrm{orient}}}{3} \approx \frac{p^3}{252}.$$
- **Empirical Verification from Track Z16 ([`output/toy_attack_results.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z16_external_audit_prep/output/toy_attack_results.json)):**
  - **Exhaustive Full-Graph BFS (`[A1]`):**
    - On $\mathcal{H}_5$ ($p \in \{19, 31, 59, 71, 79, 131, 139\}$), $|V_{\mathrm{smooth,orient}}| / \operatorname{Mass}_{\mathrm{orient}}$ converges monotonically `0.56 -> 0.80 -> 0.89 -> 0.91 -> 0.92 -> 0.95 -> 0.96` (the missing $O(p)$ deficit is the $(p-1)/12$ split $E \times E$ vertices excluded from smooth $(a,b)$ charts).
    - On $\mathcal{H}_7$ ($p \in \{23, 31, 47, 71\}$, covering **both** inert and split primes), $|V_{\mathrm{unorient}}| / \operatorname{Mass}_{\mathrm{unorient}}$ converges monotonically **`1.181 -> 1.083 -> 1.053 -> 1.022`** (`57, 128, 434, 1,391` vertices).
  - **Live Hint-Free Meet-in-the-Middle Breaks (`[A2]`, zero secret data, Cantor–Zassenhaus + Ferrari / WHT-16):**

| Challenge ID | Scope (Honest Disclosure) | Exact Prime $p$ | Walk Length | MITM Split | Visited Nodes (Fwd + Bwd) | Wall Time (1-core Py) | Endpoint & `SHA-256` Verified |
| :--- | :--- | ---: | :---: | :---: | ---: | ---: | :---: |
| **`H5-16b`** | **OFFICIAL FULL MIXING** ($4^{12} > \|V\|$) | `35,111` | `1 + 12` | `6 + 6` | `7,248` (`5,459 + 1,789`) | **`0.150 s`** | **EXACT MATCH (`True`)** |
| **`H5-20b`** | **OFFICIAL FULL MIXING** ($4^{16} > \|V\|$) | `557,759` | `1 + 16` | `8 + 8` | `173,049` (`87,381 + 85,668`) | **`4.960 s`** | **EXACT MATCH (`True`)** |
| **`H5-24b`** | Bounded Toy Subchallenge (`L_full = 20`) | `8,912,999` | `1 + 14` | `7 + 7` | `34,783` (`21,845 + 12,938`) | **`1.015 s`** | **EXACT MATCH (`True`)** |
| **`H7-16b`** | Bounded Toy Subchallenge (`L_full = 14`) | `34,871` | `1 + 8` | `4 + 4` | `9,451` (`4,682 + 4,769`) | **`2.210 s`** | **EXACT MATCH (`True`)** |
| **`H7-24b`** | Bounded Toy Subchallenge (`L_full = 22`) | `8,912,927` | `1 + 8` | `4 + 4` | `9,458` (`4,682 + 4,776`) | **`2.601 s`** | **EXACT MATCH (`True`)** |

- **Asymptotic & Concrete Generic Bounds:** Classical MITM scales as $|V|^{1/2} = O(p^{g/2})$; memory-constrained van Oorschot–Wiener (vOW) scales as $O(|V|^{3/4}/\sqrt{M_{\mathrm{RAM}}})$; QRAM Tani claw-finding scales as $|V|^{1/3} = O(p^{g/3})$ (same leading exponent as classical Wesolowski!). Note that **`Humbert7Sign-P130_C11`** has unoriented $|V|^{1/3} = 2^{126.3} < 2^{128}$ (1.7 bits shy of bare $2^{128}$ before circuit/smoothness costs), whereas `P208_C3` (`136.1b`), `P251_C5` (`164.6b`), and `P194_C19` (`190.6b`) all clear $2^{128}$.

---

### Angle 2: Split-Locus / Costello–Smith / Castryck–Decru / Robert Higher-Dim Attacks

1. **Why Starting KeyGen at $E_0^g$ Does NOT Leak `pk` (Castryck–Decru / Maino–Martindale / Robert Immunity):**
   - Castryck–Decru (EUROCRYPT 2023), Maino–Martindale–Panny–Pope–Wesolowski, and Robert's higher-dimensional SIDH breaks critically require **published auxiliary torsion images** $(\varphi_{\mathrm{sk}}(P), \varphi_{\mathrm{sk}}(Q))$ of known-degree secret isogenies $\varphi_{\mathrm{sk}} : E_0^g \to A_{\mathrm{pk}}$.
   - In `HumbertSign-2D` and `Humbert7Sign-2D`, the public key `pk` publishes **ONLY** the curve/theta invariants of $A_{\mathrm{pk}}$ reached by a Ramanujan-mixed walk of length $L > \log_d |V| + \text{margin}$ (guaranteed exponentially close to the Eichler stationary distribution by Blasius 2006, $|\lambda| \le 2\sqrt{N\mathfrak{l}}$). Zero torsion images of $E_0^g$ are published in `pk`.
   - **Boundary where Kani/Castryck–Decru DOES break the scheme:** In a signature, $M$ reveals torsion images between $A_{\mathrm{pk}}$ and $A'_{\mathrm{aux}}$. Because $A'_{\mathrm{aux}}$ is fresh and secret-degree $q_{\mathrm{aux}}$ is random, this does not connect to $E_0^g$ — **however**, if any protocol designer puts $E_0^g$ directly on the verifier's $2g$-Kani domain (naive "Zero-Variety East"), Kani splitting immediately breaks the scheme in **1 signature** (proved & executed live in Track Z11; see Angle 4).
2. **Exact Split-Locus Complexity on $\mathcal{H}_5$ ($\tilde{O}(p)$ vs. $p^{2/3}$ Wesolowski):**
   - By Proposition 1 ([`SECURITY_ANALYSIS.md`](file:///Users/tim/Documents/GitHub/humbert254/SECURITY_ANALYSIS.md) §2.1), every product-polarized abelian surface $(E_1 \times E_2, \lambda_{\mathrm{prod}})$ carrying Rosati-symmetric $\mathcal{O}_5$-RM satisfies $E_1 \cong E_2$ (the 1D diagonal locus $E \times E$ of size $\approx (p-1)/12$, fixed pointwise by $\tau_{\mathrm{mod}}$).
   - **Vertex fraction:** $\frac{(p-1)/12}{(p-1)^2/120} = \frac{10}{p-1}$ unoriented ($\frac{5}{p-1}$ oriented).
   - **Exact $T_2$ $(2,2)$-walk edge fraction (newly refined & verified in Z16):** Because $(2)$ is inert in $\mathcal{O}_5$ ($\mathcal{O}_5/(2) \cong \mathbb{F}_4$), at every split vertex $E \times E$, **3 of the 5** $\mathcal{O}_5$-linear $(2,2)$-subgroups lie in $\mathbb{P}^1(\mathbb{F}_2) \subset \mathbb{P}^1(\mathbb{F}_4)$ and remain on the split locus $E' \times E'$, while only **2** exit to smooth curves. Thus only $2 \cdot \frac{p-1}{12} = \frac{p-1}{6}$ directed edges enter split vertices out of $5 \cdot \frac{(p-1)^2}{60} = \frac{(p-1)^2}{12}$ oriented smooth edges — giving exact smooth-to-split edge rate **$\frac{2}{p-1}$** ($\frac{2.5}{p-1}$ non-backtracking)!
   - **Live Z16 Attack Verification on `H5-16b` (`p = 35,111`):** Running 5 live Costello–Smith non-backtracking walks directly from the public `H5-16b` challenge key hit $E \times E$ in **5/5 trials** with step counts `[11287, 6948, 10313, 34906, 29640]`, empirical mean **`18,618.8`** vs exact theory $(p-1)/2.5 = \mathbf{14,044.0}$ (`ratio = 1.326×`, within $1\sigma$; `3.38 s` total). Zero unexpected splitting shortcuts exist!
   - **Strategic Comparison:** Classical Costello–Smith on $\mathcal{H}_5$ costs $\tilde{O}(p)$ (`2^{204.3}` on `P208_C3`, `2^{247.0}` on `P251_C5`) — **strictly slower than Generalized Wesolowski $\tilde{O}(p^{2/3})$** (`2^{138.4+o(1)}` / `2^{166.9+o(1)}`). **However**, zero-QRAM **Grover-CS** costs $\tilde{O}(p^{1/2})$ (`2^{102.1}` / `2^{123.5}` iterations), which is the **strictly strongest realistic quantum attack** once circuit-level QRAM costs are accounted for (Angle 3)!
3. **Exact Split-Locus Complexity on $\mathcal{H}_7$ ($\tilde{O}(p^2)$ for $E^3$, ZERO $E \times A_2$, Caveat on 2D Hyperelliptic Divisor):**
   - By Proposition 2 ([`SECURITY_ANALYSIS.md`](file:///Users/tim/Documents/GitHub/humbert254/SECURITY_ANALYSIS.md) §2.2), **every** product-polarized split threefold $E \times A_2 \subset \mathcal{H}_7$ collapses identically to $E^3$ (size $\approx (p-1)/12$, fraction $\approx 21/p^2$).
   - **Exhaustive Z16 Verification across 2,010 superspecial $\mathcal{H}_7$ vertices (`p = 23, 31, 47, 71`):**
     - `6`-zero-theta vertices ($E \times A_2$): **`0 / 2,010`** (`0, 0, 0, 0`) — 100% empirical confirmation of Proposition 2!
     - `9`-zero-theta vertices ($E^3$): **`3, 3, 5, 7`** — exact 4/4 match to $\#\{\text{supersingular } j(E)/\mathbb{F}_{p^2}\}$, shrinking cleanly as $O(1/p^2)$ (`5.26% -> 2.34% -> 1.15% -> 0.50%`)!
     - `1`-zero-theta vertices (hyperelliptic genus-3 curves): **`1, 2, 8, 11`** (`1.75%, 1.56%, 1.84%, 0.79%`) — exact **codimension-1 divisor of fraction $O(1/p)$**!
   - **Live Z16 Probe on `H7-16b` (`p = 34,871`, 2,500 WHT-16 steps):** `0` hits to $E^3$ (expected $2500 \cdot 14/p^2 = 0.000029$), `0` hits to $E \times A_2$, `0` hits to hyperelliptic divisor (`0.48 s`).
   - **Hostile Auditor's Red Flag on $\mathcal{H}_7$ Codimension-1 Divisors:** Hitting $E^3$ costs $O(p^2/21)$ classically (`2^{254.6}` on `P130_C11`, vastly slower than $p^1$ Wesolowski `2^{129.5}`). **However**, hitting the 2D hyperelliptic locus (`1` vanishing even theta-null, verified empirically above at $O(1/p)$) or a hypothetical $(d,d)$-glued 2D locus costs only $\tilde{O}(p)$ classically / $\tilde{O}(p^{1/2})$ Grover. No algorithm is currently known that breaks $\mathcal{H}_7$ from a hyperelliptic curve, yet conservative sizing tracks this floor explicitly: `P88` fails (`2^{87}` Cl / `2^{43.5}` Gr), `P130_C11` sits at `2^{129.5}` Cl / `G = 2^{118.3}` at `MD=2^{64}` (`> 2^{106}`), and `P194_C19` sits safely at `2^{193.2}` Cl / `G = 2^{184.6}` at `MD=2^{64}`.

---

### Angle 3: Generalized Wesolowski ($p^{g/3+o(1)}$ Classical & $p^{2g/9+o(1)}$ QRAM) + Concrete NIST L1 Evaluation

1. **Direct Track Z16 Frobenius-Lattice Verification on Actual Challenge Primes (`[B1]`):**
   - **$\mathcal{H}_5$ ($g=2$, 8 primes `p = 31 .. 8,912,999 [24b]`, 80 real maximal $\mathcal{O}_5$-orders):** `80/80` verified bit-exact $\det(2Q_A) = 500 p^2$ and 100% compliance with Minkowski's bound $\delta_A / p^{2/3} \le 1.376$ (`max = 0.5790` on `H5-24b`); empirical OLS slope **$\hat{\alpha}_2 = 0.6970$** (theory: $2/3 = 0.6667$).
   - **$\mathcal{H}_7$ ($g=3$, 6 primes `p = 23 .. 8,912,927 [24b]`, 48 real maximal $\mathcal{O}_7^+$-orders):** `48/48` verified bit-exact $\det(2Q_A) = 941{,}192 \, p^3$ and 100% compliance with the Hermite–Minkowski bound $\delta_A / p \le \frac{98}{27} \approx 3.6296$ ($\gamma_9 = 2$, `max = 0.8723`); empirical OLS slope **$\hat{\alpha}_3 = 0.9932$** (theory: $3/3 = 1.0000$).
   - Both confirm unconditionally that Generalized Wesolowski scales with $|V_g|^{1/3+o(1)} = p^{g/3+o(1)}$ (NOT bare $p^{1/3}$ independently of $g$, and NOT bypassed by partial Frobeniuses $\mathfrak{P}_S$ whose exponent $(2g-k)/3$ is strictly worse).
2. **Concrete NIST Category 1 Evaluation (`AES-128`, Track Z4 [`TRACK_Z4_REPORT.md`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z4_quantum_concrete_cost/TRACK_Z4_REPORT.md)):**
   - **Exact Dickman $\rho(u)$ / Hildebrand–Tenenbaum Smoothness Overhead:** Adds `+12.6` to `+27.1` bits classically and `+17.5` to `+31.2` bits quantumly (cross-checked to `0.22–0.30` bits).
   - **Circuit-Level QRAM Erasure (Model 2, Jaques–Schanck / QROAM):** Fault-tolerant writable QRAM ($4rw$ T-gates) and classical-table `QROAM` both collapse back to $\Omega(p^{g/3+o(1)})$ by AM–GM — **`+18.4` to `+91.0` bits MORE expensive than Zero-QRAM Grover (Model 1)**!

| Profile (`pk + sig`) | Cl $p^{g/3}$ (Asymp) | **Cl Wes Ops** (Dickman) | Cl Bit-Gates (vs `143`) | **M1 Zero-QRAM** `MD=2^{64}` $G$ (vs `93`/`106`) | **M2 Circuit QRAM** Uncon / `MD64` $G$ | **M3 Free-QRAM** Uncon $G$ (vs `85`) | **M3 Strict Ops** ($\beta=1$, vs `128`) | NIST L1 Verdict |
| :--- | ---: | ---: | ---: | ---: | :---: | ---: | ---: | :--- |
| `SQIsign-251` (`213 B`) | `83.4` | **`96.0`** ❌ | `114.6` ❌ | `113.6` | `114.7 / 140.5` | `97.2` | `73.1` ❌ | **FAIL (Cl)** |
| `HumbertSign-P136` (`207 B`) | `90.6` | **`102.8`** ❌ | `119.6` ❌ | `124.2` | `120.5 / 153.4` | `100.1` | `77.8` ❌ | **RETIRED (FAIL Cl)** |
| `SQIsign-384` (`~320 B`) | `127.7` | `145.3` ✅ | `165.0` ✅ | `182.7` ✅ | `164.2 / 236.0` ✅ | `132.5` ✅ | `107.3` ❌ | **PASS M1/M2/M3-G** |
| **`HumbertSign-P208_C3`** (`306/319 B`) | `138.4` | **`155.8`** ✅ | **`173.8`** ✅ | **`198.6`** ✅ | **`173.8 / 256.3`** ✅ | **`138.1`** ✅ | `114.6` ❌ | **PASS M1/M2/M3-G** (`+5.5..+16b` > SQI-384) |
| **`HumbertSign-P251_C5`** (`371/384 B`) | `166.9` | **`187.0`** ✅ | **`205.5`** ✅ | **`242.6`** ✅ | **`205.0 / 317.0`** ✅ | **`160.1`** ✅ | **`136.0`** ✅ | **PASS ALL 4 CRITERIA** |
| **`Humbert7Sign-P130_C11`** (`288–366 B`) | `129.5` | `145.6` ✅ | `162.2` ✅ | `182.9` ✅ | `163.0 / 236.4` ✅ | `129.7` ✅ | `107.5` ❌ | **PASS M1/M2/M3-G** *(2D-div caveat)* |
| **`Humbert7Sign-P194_C19`** (`417–530 B`) | `193.2` | **`215.3`** ✅ | **`233.1`** ✅ | **`281.2`** ✅ | **`232.7 / 372.1`** ✅ | **`178.8`** ✅ | **`155.5`** ✅ | **PASS ALL + ASYMP** ($p^{2/3}=128.8$) |

---

### Angle 4: RM-Specific Algebraic Attacks (Hilbert Class Polynomials, Extra $\mathcal{O}_F$ Endomorphisms, $\mathbb{F}_p$-Kuperberg & Zero-Variety East)

1. **Extra $\mathcal{O}_F$ Endomorphisms & Hilbert Modular Polynomials:**
   - The real multiplication subring $\mathcal{O}_F \hookrightarrow \operatorname{End}^{\mathrm{sym}}(A)$ is **public** and fixes the ambient definite quaternion algebra $B_p(\mathcal{O}_F)$ (rank 4 over $\mathcal{O}_F$). Knowing $\mathcal{O}_F$ supplies only scalar elements of $\operatorname{End}_{\mathcal{O}_F}(A)$ and does not yield a non-scalar quaternion endomorphism.
   - Hilbert modular equations for degree-$\ell$ $\mathcal{O}_F$-isogenies have degree $\psi_F(\ell) \sim \ell^g$, and the superspecial locus inside $\mathcal{H}_F(\mathbb{F}_{p^2})$ is a 0-dimensional scheme of degree $\Theta(p^g)$ (the higher-dimensional analogue of the supersingular Hasse polynomial of degree $p/12$).
   - Exhaustive screening in Track Z5 ([`TRACK_Z5_REPORT.md`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z5_new_rm_varieties/TRACK_Z5_REPORT.md)) across all 60 quadratic ($\Delta \le 200$) and 27 cubic ($\Delta \le 1000$) fields confirms $\mathcal{H}_5$ and $\mathcal{H}_7$ are global optima (`H_9` requires degree $d=17$ in $\mathbb{P}^7$, `35×` heavier).
2. **DISQUALIFIED Trap 1 — $\mathbb{F}_p$-Subfield Compression & Kuperberg Break (`Track Z11` §3.2):**
   - Because $|\mathcal{H}_F^{\mathrm{ssp}}| \approx p^g / c_g$ has entropy $g \log_2 p$ bits while birational $\mathbb{F}_{p^2}$ coordinates take $2g \log_2 p$ bits, there is a tempting $2\times$ compression trap: restrict `pk` to $\mathcal{H}_F^{\mathrm{ssp}}(\mathbb{F}_p)$.
   - **Fatal Break:** Restricting to $\mathbb{F}_p$ forces Frobenius $\pi_p \in \operatorname{End}_{\mathcal{O}_F}(A)$ with $\pi_p^2 = -p$, embedding the CM order $\mathcal{O}_F[\sqrt{-p}]$! That shrinks the keyspace to $h^-(F(\sqrt{-p})) \sim p^{g/2}$ (`2^{97.5}` classical MITM on `P130_C11`) AND induces a free transitive **abelian** class-group action broken in **subexponential quantum time $L_{p^{g/2}}[1/2]$ by Kuperberg's Hidden-Shift Algorithm**! Hence `pk` MUST remain generic over $\mathbb{F}_{p^2}$.
3. **DISQUALIFIED Trap 2 — Zero-Variety `Humbert7Sign-2D-East` 1-Signature Key Recovery (`Track Z11` Thms. 1 & 2):**
   - Attempting to drop $A'_{\mathrm{aux}}$ (`0 B`) by running 6D-Kani on $E_0^3 \times A_{\mathrm{ch}} \to A_{\mathrm{com}} \times A'$ is **catastrophically broken in ONE signature**: conjugating $i \in \operatorname{End}(E_0^3)$ by the public signature matrix $M_{\mathrm{east}}$ directly recovers a non-scalar pure-imaginary endomorphism $\Theta_{\mathrm{ch}} \in \operatorname{End}(A_{\mathrm{ch}}) \setminus \mathcal{O}_7^+$ with $\Theta_{\mathrm{ch}}^2 = -I_6 \pmod{2^{e_{\mathrm{ver}}}}$ and $\operatorname{Tr}(\Theta_{\mathrm{ch}}) = 0$! This exact attack was **executed live at 130-bit cryptographic scale** in [`verify_h7_east_compression.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z11_algebraic_sig_compression/verify_h7_east_compression.py).
   - Even replacing $E_0^3$ with $A_{\mathrm{pk}}$ (`A_pk × A_ch`) creates a closed loop $\theta \in \operatorname{End}(A_{\mathrm{pk}})$ of odd 2-adic valuation $L_{\mathrm{ch}} = 43$, hence provably non-scalar. **Every sound, ZK $2g$-Kani signature MUST transmit at least one fresh variety outside $\mathcal{C}(E_0^g) \cup \mathcal{C}(A_{\mathrm{pk}})$.**

---

### Angle 5: Signature Transcript & Zero-Knowledge Attack Surface (`v3` `-11σ` Leak vs. `v4` Klein–GPV HVZK)

1. **Confirmed Vulnerability in `HumbertSign-2D v2/v3` (Plain 8D LLL):**
   - By Kani injectivity, a valid signature `(hdr, X'_aux, M, dual_ch)` information-theoretically determines the exact response isogeny $\sigma : X_{\mathrm{ch}} \to X_{\mathrm{pk}}$ and its exact $\mathcal{O}_5$-degree $q_{\mathrm{resp}}$.
   - In Track Z1 ([`ZK_PROOF_V4.md`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z1_zk_formal_v4/ZK_PROOF_V4.md)), testing $N = 1{,}000$ vs $1{,}000$ real connecting ideals between a generic random key (`Key1`, $w_{\mathrm{sk}}=1$) and the extremal cusp (`Key2 = O_0`, $w_{\mathrm{sk}}=2$) exposed a massive **`-10.88σ` (`P208_C3`, $p = 7.96\times 10^{-27}$)** and **`-11.32σ` (`P251_C5`, $p = 9.09\times 10^{-29}$)** inter-key leak on `Tr(q_resp)` (plus a mod-2 singular-subspace failure on `Key2` sample `180` under `v3`'s `top4` box).
   - **Audit Verdict:** `HumbertSign-2D v3` is **NOT** zero-knowledge against multi-signature transcript analysis!
2. **What IS Proved in `HumbertSign-2D v4` (`Track Z1` + [`HumbertSignZKv4.lean`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z1_zk_formal_v4/HumbertSignZKv4.lean)):**
   - Replacing plain LLL shortest-vector search with **8D Klein–GPV discrete Gaussian `SampleD` + fixed-band rejection (`ZK-NIST-64`, `e_ver = 125 / 147`, `+13 B` $\to$ `319 B / 384 B`)** eliminates the leak completely (`P208_C3`: `t = -0.521, KS p = 0.888`; `P251_C5`: `t = -0.220, KS p = 0.888`; `100%` pass rate, `0` singular-subspace failures).
   - Formalized via **9 Tier-A Lean 4.36 theorems** (`0 sorry`, `0 native_decide`): secret-independent covolume $\frac{25}{16}p^2$, exact odd-norm density $\frac{45}{64}$, quadratic Rényi-2 smoothing $R_2 \le 1 + \varepsilon_{\mathrm{tot}}^2$, Rényi probability preservation, and $Q_s = 2^{64}$ Rényi-2 HVZK (`< 0.06` bits total security loss, `N_eff = 2^{68.8} > 2^{64}`, zero commitment restarts).
3. **Brutally Honest Remaining Full-Transcript ZK Gaps (MUST Close Before Production):**
   - **Gap 5A (Not Yet Shipped in Rust/WASM):** `v4` Klein–GPV is implemented & verified in Python (`exp_zk_gpv_rejection.py`) + Lean 4 (`HumbertSignZKv4.lean`), **not yet ported into `rust_humbertsign_2d_v3` or `rust_wallet_wasm_v3`**.
   - **Gap 5B (Commitment Mixing Length `E_COM`):** Track T's single-step `E_COM = 202 / 244` is below full $2^{-128}$-mixing on $|V| \approx 2^{408} / 2^{493}$. Full-transcript ZK requires a 2-step offline commitment walk $e_{\mathrm{com}}^{\mathrm{ZK}} \ge \log_4 |V| + 64$ (`268` on `P208_C3`, `311` on `P251_C5`; 0 wire bytes).
   - **Gap 5C (`Qlapoti` Screening Bias on $I'_{\mathrm{aux}}$):** Track T's Stage S4 (`NU_RATIO_CAP = 0.85`) discards ~10% of random auxiliary ideals whose shortest odd norm exceeds $0.85\sqrt{p}$. Full-transcript simulation requires raising `NU_RATIO_CAP` above the $2^{-64}$ tail (e.g., `1.5`) or using unbiased multi-multiplier Brahmagupta Qlapoti so $X'_{\mathrm{aux}}$ has zero rejection bias.
   - **Gap 5D (Idealized `FIDIO` Oracle for PPT Simulation):** Just like `SQIsign2D-West` (`ePrint 2024/760`), PPT simulation assumes $\mathrm{FIDIO}$.
   - **Gap 5E (`Humbert7Sign-2D` Has NO Formal ZK Proof Yet):** Track U/Z10 still uses plain 12D LLL (`e_ver = 66..67 / 98..99`); a 12D Klein–GPV fixed-band sampler + formal Rényi proof is completely open for $\mathcal{H}_7$.

---

### Angle 6: Side-Channel & Implementation Attack Surface (`dudect`, `ctgrind`, Remaining VT Loops & Z12 `VerifyScope`)

1. **What IS Verified Constant-Time:**
   - **Field Arithmetic (`Fp`, `Fp2` in `v2/v3`):** Branchless fixed-limb Montgomery arithmetic + fixed addition-chain inversion pass `dudect` (`N = 25,000`/class, `|t_crop95| <= 2.65 < 4.5`).
   - **Track Z2 Hardened Primitives ([`rust_ct_signer_audit/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z2_constant_time_signer/rust_ct_signer_audit/), `#![forbid(unsafe_code)]`, `0` crates):** `9/9` hardened signer primitives pass `dudect` on Apple M4 Pro ARM64 (`|t_crop95|` drops from `242..2868` in VT down to **`<= 3.83 < 4.5`** in CT) with **`0` ARM64 `udiv`/`sdiv`** instructions and zero secret branches verified via `--emit=asm`:
     - `CtU768`/`CtI768` (`|t| = 0.17, 1.30`), BY19 `ct_modinv_divstep` (`|t| = 0.10`), Gaussian $\mathbb{Z}[i]$ `divstep` Cornacchia (`|t| = 0.91`, `30.1 µs`, `1.88×` faster than VT!), 251b projective Montgomery ladder on $E_0$ (`|t| = 0.32, 3.83`, `0.78×` faster than VT!), and fixed-sweep oblivious 8D LLL (`|t| = 0.31, 0.65`, `12.6 / 14.6 ms`).
2. **Explicit Side-Channel & Implementation Red Flags (NOT Yet Production-Safe):**
   - **Red Flag 6A — Shipped `v3` Rust/WASM Signer Still Runs VT Code:** `rust_humbertsign_2d_v3` and `rust_wallet_wasm_v3` still invoke variable-time `BI`, `ec_mul_bi`, `fast_fp_lll_8d`, and Euclidean Cornacchia (`Track Z2` has not yet been integrated into `e2e_rust_signer.rs`).
   - **Red Flag 6B — Remaining Unhardened Signer Stages (Stage 5):** Even after integrating Z2, **8×8 HNF (`hnf_z8`)**, **secret-prime Tonelli–Shanks** ($\sqrt{-1} \bmod q_{\mathrm{aux}}$; fix via $q \equiv 5 \pmod 8$ fixed ladder or Cipolla), **within-trial Qlapoti sub-predicate early exits**, and **stack-secret memory zeroization** (`write_volatile` / audited `zeroize` leaf crate) remain to be hardened and tested end-to-end. *(Note: outer rejection loop count IS safe once Track Z1 Fixed-Band ZK is integrated — matching FIPS 204 `ML-DSA` — provided every individual rejected trial is leak-free!)*
   - **Red Flag 6C — `dudect` on ARM64 $\neq$ Cross-Platform Formal CT Certification:** `core::hint::black_box` is NOT a formal LLVM constant-time guarantee across `x86_64`, `aarch64`, `riscv64`, or future `rustc` releases. Production certification requires **Valgrind `ctgrind` taint-tracking on `x86_64` in CI**, **`BINSEC/Rel` / `Jasmin` binary verification** of inner `divstep`/ladder loops, **multi-architecture `dudect`**, and evaluation against Apple Silicon's **Data Memory-Dependent Prefetcher (DMP / GoFetch)**.
   - **Red Flag 6D — `Humbert7Sign-2D` Signer (`Track Z10`):** Full 12D-LLL / $E_0^3$-Qlapoti witness generation still runs in unhardened Python (`gen_z10_sha256_vectors.py`); only the **verifier** is standalone pure safe-Rust (`22/22` tests passing).
   - **Red Flag 6E — Track Z12 `VerifyScope` Public-Only Guard ([`prune.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z12_h7_verify_speed/prune.py) / [`verify-speed.patch`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z12_h7_verify_speed/verify-speed.patch)):** Track Z12 achieves a `1.93×–1.98×` verifier speedup via `prune-ladders` ($\le d+1$ live-mask differential chain pruning) and `fast-basis` (projective batch inversions/sqrts) whose control flow **explicitly depends on input scalar bitmasks**. A thread-local RAII guard `VerifyScope::enter()` restricts `ladder_plan::enabled()` strictly to public-input `verify_full` / `prepare_public_key` entry points. **Auditors MUST verify that `VerifyScope` is NEVER entered on any secret signer code path and that `prune-ladders`/`fast-basis` are strictly gated to public verification only.** Also note Z12's `bench_z11.rs` uses `assert`/`unwrap` and requires `RUST_MIN_STACK=16777216` on `P194`, so it is a research harness — NOT hardened for untrusted network parsing.

---

### Angle 7: Hybrid Combiner & NIST PQC Compliance Position

- **Explicit NIST PQC FAQ & FIPS 204 Compliance Statement:**
  - Per NIST's official Post-Quantum Cryptography FAQ and FIPS 204 (*Module-Lattice-Based Digital Signature Standard*), **FIPS 204 (`ML-DSA-44 / 65 / 87`)** is the standardized, NIST-approved post-quantum digital signature algorithm.
  - **`HumbertSign-2D` ($\mathcal{H}_5$) and `Humbert7Sign-2D` ($\mathcal{H}_7$) are NOT NIST-approved, NOT submitted to the NIST PQC Additional Signatures process, and NOT FIPS-validated.** They MUST NOT be represented as NIST-compliant standalone signatures.
- **Recommended Deployment Architecture — Strong-Nesting `HybridSign-v2` (`ML-DSA-44 + HumbertSign-2D v4`):**
  - Extending Track G's Strong-Nesting `HybridSign-v1` combiner ([`hybrid_mldsa_humbertsign.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_g_cubic_klpt_and_hybrid/hybrid_mldsa_humbertsign.py), `9/9` stripping/swapping/cross-profile attacks rejected) to post-Wesolowski formal-ZK **`HumbertSign-2D v4`**:
    1. `H_pk = SHAKE256("HybridSign-v2|PK|" || oid || pk_mldsa || pk_humbert, 32)`
    2. `M'   = SHAKE256("HybridSign-v2|C1-MLDSA|" || oid || H_pk || msg, 64)` $\longrightarrow$ `sig_1 = ML-DSA-44.Sign(sk_1, M')`
    3. `M''  = SHAKE256("HybridSign-v2|C2-HUMBERT|" || oid || H_pk || SHAKE256(sig_1, 32) || msg, 64)` $\longrightarrow$ `sig_2 = HumbertSign-v4.Sign(sk_2, M'')`
  - **Security Floor Guarantee:** Under Strong Nesting, EUF-CMA and SUF-CMA unforgeability reduce **unconditionally to standardized FIPS 204 `ML-DSA-44`** (even if a 0-day mathematical or side-channel attack completely breaks `HumbertSign-2D`), while simultaneously hedging against a hypothetical structural break of Module-LWE/SIS at only **`+8.5%` wire overhead (`+319 B` @ `P208_C3` v4)** or **`+10.3%` (`+384 B` @ `P251_C5` v4)** above standalone `ML-DSA-44` (`3,732 B`) — vs. `+211.5%` for `SLH-DSA-128s`.
  - **FIPS 140-3 Module Boundary Caveat:** Regulated FIPS 140-3 deployments must invoke a FIPS-validated `ML-DSA-44` cryptographic module cleanly for Step 2 without altering its approved randomness or domain-separation guarantees.

---

## Section 3: Step-by-Step Verification & Cryptanalysis Challenge / Bug-Bounty Rules

Every single mathematical proof, Rust test suite, concrete cost model, and Darmstadt-style challenge can be reproduced from scratch with the exact commands below.

### 3.1 Reproduce Track Z16 Cryptanalysis Challenge Suite & Toy Attacks (Zero Dependencies, ~30 s)

```bash
cd /Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z16_external_audit_prep

# 1. Self-test pure-stdlib H_5 Ferrari & H_7 WHT-16 core engine (31..251b H_5, 23..194b H_7)
python3 rm_isogeny_core.py

# 2. Deterministically regenerate all 18 ladder challenges + 11 calibration instances (~1.5 s)
python3 generate_cryptanalysis_challenges.py

# 3. Run hint-free MITM breaks, exhaustive Eichler-mass BFS, Frobenius-lattice probes,
#    and live Costello-Smith split-locus walk attacks reading ONLY output/challenges_h5_h7.json (~28 s)
python3 run_toy_cryptanalysis.py
```

### 3.2 Reproduce All 22 Standalone Zero-Mathlib Lean 4.36 Formal Proofs (270 Public Theorems)

All 22 Lean files contain `0 sorry`, `0 native_decide`, and exact 1-to-1 `#print axioms` verification (checking only standard `[propext, Classical.choice, Quot.sound]`):

```bash
# Audit key security-critical Lean 4.36 proof files directly:
lean /Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_r_wesolowski_higher_dim/WesolowskiHigherDimBounds.lean
lean /Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_y_frobenius_lattice_distribution/FrobeniusDistributionBounds.lean
lean /Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_s_genus3_ants_paper/H7SchemeIdeal.lean
lean /Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z1_zk_formal_v4/HumbertSignZKv4.lean

# Full 22-file Lean + Rust + Python verification suite (public mirror):
bash /Users/tim/Documents/GitHub/humbert254/verify_all.sh
```

### 3.3 Reproduce All Security-Critical Rust & Python Verification Suites

```bash
# 1. HumbertSign-2D v3 (P208_C3 & P251_C5) safe-Rust unit/E2E/tamper tests & benchmarks
(cd /Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/rust_humbertsign_2d_v3 && \
  RUSTFLAGS="-C target-cpu=native" cargo test --release -- --test-threads=1)

# 2. Track Z2 Constant-Time Signer & dudect Welch t-test audit (9/9 CT primitives, 0 ARM64 udiv/sdiv)
(cd /Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z2_constant_time_signer/rust_ct_signer_audit && \
  RUSTFLAGS="-C target-cpu=native" cargo test --release -- --test-threads=1)

# 3. Track Z10 Humbert7Sign-2D safe-Rust standalone verifier (22/22 positive + adversarial tests)
(cd /Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e && \
  RUSTFLAGS="-C target-cpu=native" cargo test --release)

# 4. Track Z12 public-only VerifyScope KAT replay (4 public representations, isolated temp copy)
(cd /Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z12_h7_verify_speed && \
  bash replay.sh /Users/tim/Documents/GitHub/humbert254)

# 5. Track Z1 Formal ZK (v4 Klein-GPV vs v3 -11sigma leak), Z4 Concrete Quantum Cost, Z11 East 1-sig Break
python3 /Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z4_quantum_concrete_cost/quantum_cost_model.py
python3 /Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z1_zk_formal_v4/exp_zk_gpv_rejection.py
python3 /Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z11_algebraic_sig_compression/verify_h7_east_compression.py
```

### 3.4 Darmstadt-Style Public Challenge Ladder & Bug-Bounty / Verification Rules

The public challenge file [`output/challenges_h5_h7.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z16_external_audit_prep/output/challenges_h5_h7.json) contains **18 full-mixing challenges** spanning toy-to-cryptographic sizes (`10` $\mathcal{H}_5$ instances `16b..251b` and `8` $\mathcal{H}_7$ instances `16b..194b`), plus `11` exhaustive small-prime calibration instances.

| Challenge Ladder | Exact Certified Primes (`p`) & Official Full-Mixing Walk Lengths (`L`) | Status (Z16 Baseline) |
| :--- | :--- | :--- |
| **$\mathcal{H}_5$ (`10` sizes)** | `16b` (`35111`, L=12), `20b` (`557759`, L=16), `24b` (`8912999`, L=20), `32b` (`2281702259`, L=48), `48b` (L=64), `64b` (L=80), `96b` (L=112), `136b` (`P136_C115`, L=152), `208b` (`P208_C3`, L=224), `251b` (`P251_C5`, L=267) | `16b` & `20b` **BROKEN** (full mixing); `24b` bounded toy broken, **official `24b..251b` OPEN** |
| **$\mathcal{H}_7$ (`8` sizes)** | `16b` (`34871`, L=14), `24b` (`8912927`, L=22), `32b` (`2281701439`, L=40), `48b` (L=56), `64b` (L=72), `88b` (`P88_SMOOTH_INERT`, L=96), `130b` (`P130_C11`, L=138), `194b` (`P194_C19`, L=202) | `16b` & `24b` bounded toys broken; **ALL official full-mixing `16b..194b` OPEN** |

#### Exact Acceptance Rules for External Challenge Submissions & Bug Reports

1. **Category A — Isogeny Path Recovery ($\mathsf{RM\text{-}Path}_{\mathcal{O}_F}$):**
   - Submit **ANY** valid $\mathcal{O}_F$-linear $(2,\dots,2)$-walk (or smooth-degree $\mathcal{O}_F$-isogeny chain) starting from $E_0^g$ and terminating at `A_pk` (exact `(a_pk, b_pk)` or `tau_mod(a_pk, b_pk)` for $\mathcal{H}_5$; exact `sp6_vertex_digest_sha256` for $\mathcal{H}_7$).
   - **Important:** Your recovered path does **NOT** need to match `secret_path_sha256`! Because the Ramanujan graph has exponentially many cycles, **any** short/evaluable $\mathcal{O}_F$-isogeny $E_0^g \to A_{\mathrm{pk}}$ is a complete cryptanalytic break (`secret_path_sha256` is published strictly so solvers can verify exact path recovery when unique shortest paths exist).
2. **Category B — Non-Scalar Endomorphism Recovery ($\mathsf{OneEnd}_{\mathcal{O}_F}$):**
   - Submit an efficiently evaluable representation of any non-scalar $\mathcal{O}_F$-linear endomorphism $\alpha \in \operatorname{End}_{\mathcal{O}_F}(A_{\mathrm{pk}}) \setminus \mathcal{O}_F$ (e.g., an explicit smooth-degree $\mathcal{O}_F$-isogeny $\varphi : A_{\mathrm{pk}} \to A_{\mathrm{pk}}^{(p)}$ of norm $\nu \in \mathcal{O}_F^+$ with $N(\nu) < (p/4)^g$, or a non-scalar smooth cycle $A_{\mathrm{pk}} \to A_{\mathrm{pk}}$) verified by evaluating $\alpha$ on public $2^k$-torsion / canonical invariants.
3. **Category C — Sub-$p^{g/3}$ Algorithmic Breakthrough / Split-Locus or 2D-Divisor Reduction:**
   - Any concrete algorithm (classical or quantum) breaking an official full-mixing challenge at `>= 32b` faster than $|V|^{1/3}$, OR reducing generic $\mathcal{H}_5 \to E \times E$ faster than $\tilde{O}(p)$ classically / $\tilde{O}(p^{1/2})$ quantumly, OR breaking $\mathcal{H}_7$ via the codimension-1 hyperelliptic divisor (`1` vanishing even theta-null), qualifies as a **Critical Cryptanalytic Break**.
4. **Category D — Signature Forgery, Zero-Knowledge Distinguisher, or Constant-Time Side-Channel Break:**
   - **Forgery:** Any valid signature forgery on an unqueried message against `HumbertSign-2D v3/v4` or `Humbert7Sign-2D` (Z10/Z11/Z12 verifier).
   - **ZK Distinguisher:** Any statistical distinguisher achieving advantage $> 2^{-10}$ against `HumbertSign-2D v4` (`ZK-NIST-64` Klein–GPV fixed-band sampler, `Track Z1`) — note that `v3`'s `-11σ` plain-LLL leak is already known and disclosed in Angle 5.
   - **Side-Channel Break:** Any secret-dependent timing, branch, cache, or `ctgrind` taint failure inside the hardened `rust_ct_signer_audit` crate (`Track Z2`) or any code path allowing `VerifyScope` (`Track Z12`) to execute on secret signer inputs. *(Known VT stages in unintegrated `v3` `e2e_rust_signer.rs` and Python Z10 witness generation are already disclosed in Angle 6.)*
5. **Independent Verification & Responsible Disclosure:**
   - Every valid break or gap closure will be independently verified against our deterministic verifier scripts, acknowledged publicly in `SECURITY_ANALYSIS.md` and the Hall of Fame with full credit to the discoverer, and—for any Critical break on active profiles (`P208_C3`, `P251_C5`, `P130_C11`, `P194_C19`)—will trigger immediate public deprecation/re-parameterization (just as we retired `P136_C115` after Wesolowski 2026/1486).
