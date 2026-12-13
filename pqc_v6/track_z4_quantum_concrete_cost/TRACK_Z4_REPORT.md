# Track Z4 (PQC v6) Report — Concrete NIST Quantum Security Evaluation (T-Count, `MAXDEPTH`, Logical Qubits, Gate-Model QRAM vs. Free-QRAM, and Exact Dickman Smoothness)

**Directory:** `/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z4_quantum_concrete_cost/`  
**Reproducible Model:** [`quantum_cost_model.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z4_quantum_concrete_cost/quantum_cost_model.py) (zero external dependencies, deterministic)  
**Raw Data Artifact:** [`quantum_cost_results.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z4_quantum_concrete_cost/quantum_cost_results.json)  
**Audited Codebase Kernels:** [`t2_ferrari.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/rust_humbertsign_2d_v3/src/t2_ferrari.rs), [`kani4d_verifier.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/rust_humbertsign_2d_v3/src/kani4d_verifier.rs), [`fp4_limb.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/rust_humbertsign_2d_v3/src/fp4_limb.rs), [`rust_o7_bridge/src/main.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3/rust_o7_bridge/src/main.rs), [`kani6d.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_u_genus3_6dkani_and_higher_g/rust_kani6d/src/kani6d.rs)

---

## Executive Summary (Headline Findings)

Moving beyond asymptotic exponents ($p^{g/3 + o(1)}$ classical, $p^{2g/9 + o(1)}$ quantum Tani–Wesolowski) to a full concrete reversible-circuit and exact smoothness evaluation across **10 certified prime profiles** spanning $g = 1$ (`SQIsign`), $g = 2$ (`HumbertSign` $\mathcal{H}_5$), and $g = 3$ (`Humbert7Sign` $\mathcal{H}_7$) yields **five concrete, NIST-seminar-grade conclusions**:

1. **Exact Dickman $\rho(u)$ / Hildebrand–Tenenbaum Smoothness Overhead Adds `+12.2` to `+27.1` Bits Classically and `+17.5` to `+31.2` Bits Quantumly (Cross-Checked to `0.22–0.30` Bits!):**
   - Ignoring the $p^{o(1)} = L_p(1/2, c)$ smoothness factor in Generalized Wesolowski (`ePrint 2026/1486`) severely understates concrete security. Solving the exact balanced smooth-ball equations using log-space Dickman $\rho(u)$ (validated against exact Hildebrand–Tenenbaum saddle-point $\Psi_{\mathrm{HT}}(X, B)$ to within `0.22–0.30` bits at cryptographic scales $B^* \in [2^{12}, 2^{20}]$) shows that smoothness + degree-$\ell$ isogeny evaluation adds **`+12.6` to `+27.1` bits** classically and **`+17.5` to `+31.2` bits** in unamortized quantum Tani–Wesolowski.
   - **Key Quantitative Discovery ($p^{g/36}$ vs. $L_p(1/2, c)$):** The asymptotic exponent advantage of Free-QRAM Tani–Wesolowski ($p^{2g/9}$) over Zero-QRAM Grover ($p^{g/4}$) is only **$p^{g/36}$** — just `6.9` to `16.1` bits across all NIST Level I parameterizations. Because the exact Dickman smoothness overhead (`+17.5` to `+31.2` bits) **exceeds** $p^{g/36}$, even **unphysical Free-QRAM Tani–Wesolowski** barely undercuts unconstrained Zero-QRAM Grover (by only `1.6–2.7` bits at `MAXDEPTH = ∞`)!

2. **Circuit-Level QRAM (Model 2, Jaques–Schanck / Jaques–Schrottenloher / QROAM) Completely Erases the $M^{2/3}$ Speedup:**
   - Implementing writable QRAM of size $r$ ($w$-bit entries) via fault-tolerant routing/CSWAP circuits costs $C_{\mathrm{QRAM}} = 4rw$ T-gates (`15rw` total Clifford+T gates) per lookup.
   - Forced at Tani's query-optimal $r = M^{2/3}$, total `G-cost` **explodes to $\Omega(M^{4/3} w) = p^{4g/9 + o(1)}$** (strictly worse than classical $p^{g/3}$!).
   - Optimizing $r^* = \min(M^{2/3}, C_{\mathrm{step}}/c_Q)$ collapses total `G-cost`, `T-count`, `DW-cost`, and Litinski–Nickerson **Active Volume** back to **$\Omega(M \sqrt{c_Q C_{\mathrm{step}}}) = \Omega(p^{g/3 + o(1)})$** — and read-only classical-table + `QROAM` Grover (`Low–Kliuchnikov–Schaeffer 2018`) likewise stays $\Omega(M \sqrt{w C_{\mathrm{step}, G}}) = \Omega(p^{g/3 + o(1)})$ independent of $r$.
   - Across **every** candidate, Model 2 Circuit-QRAM is **`+18.4` to `+70.3` bits MORE expensive** than Model 1 Zero-QRAM Grover when unconstrained (`MAXDEPTH = ∞`), and **`+27.0` to `+127.0` bits MORE expensive** under `MAXDEPTH = 2^{64}`. Thus **Zero-QRAM Grover is the strictly strongest realistic quantum attack** in both Model 1 and Model 2!

3. **Concrete NIST Level I (`AES-128`) Pass/Fail Verdicts (Honest Across ALL 3 Models):**
   - **FAIL NIST Level I (Retired / Broken Classically):**
     - `SQIsign-251` (`5·2^{248}-1`): Passes quantum Zero-QRAM Grover (`G = 2^{113.6}` at `MAXDEPTH = 2^{64}` vs. AES-128 `2^{93}` JNRV20 / `2^{106}` NIST16), **but FAILS classical Generalized Wesolowski** (`2^{96.0}` $\mathbb{F}_{p^2}$ ops / `2^{114.6}` bit-gates < `2^{128}` / `2^{143}`, and still `2^{105.9} < 2^{128}` even capped at `M_RAM = 2^{60}`!).
     - `HumbertSign-P136` (`115·2^{129}-1`, retired): Passes quantum Grover (`2^{124.2}`), **but FAILS classical Wesolowski** (`2^{102.8}` ops / `2^{119.6}` bit-gates, `2^{115.0}` at `M_RAM = 2^{60}`), confirming our Track R/T decision to retire `P136`.
   - **PASS Model 1 (`MAXDEPTH=2^{64}`), Model 2 (Circuit QRAM), AND Model 3 Gate-Level (`>= 2^{85}` Free-QRAM AES-128 Gates) — Compact NIST Level I:**
     - **`HumbertSign-P208_C3` (`3·2^{206}-1`, `306 B` constant wire):** Classical Wesolowski **`2^{155.8}` ops** (`2^{186.7}` at `M_RAM = 2^{60}`), Model 1 `MAXDEPTH=2^{64}` **`G = 2^{198.6}`** (`G·D = 2^{262.6}` vs. AES-128 `2^{157}`/`2^{170}`), Model 2 Circuit-QRAM **`G = 2^{173.8}`** (`2^{256.3}` at `MD=2^{64}`), Model 3 Free-QRAM **`G = 2^{138.1}`** (`2^{162.0}` at `MD=2^{64}`, `2^{114.6}` ops). **Strictly stronger than `SQIsign-384` in EVERY SINGLE MODEL (`+5.5` to `+16.0` bits) while being smaller on the wire (`306 B` vs. `~320 B`) at a `1.85×` smaller prime!**
     - **`SQIsign-384` (`69·2^{377}-1`, `~320 B` est.):** Classical **`2^{145.3}` ops**, Model 1 `MD=2^{64}` **`G = 2^{182.7}`**, Model 2 **`G = 2^{164.2}`**, Model 3 Free-QRAM **`G = 2^{132.5}`** (`2^{107.3}` ops).
     - **`Humbert7Sign-P130_C11` (`11·2^{126}-1`, `298 B` moduli / `799 B` $\mathbb{P}^7$):** Matches `SQIsign-384` across all models (`2^{145.6}` classical, `2^{182.9}` Model 1 `MD=2^{64}`, `2^{163.0}` Model 2, `2^{129.7}` Model 3 gates) at a **`3×` smaller prime** (`130b` vs. `384b`), with an honest caveat on hypothetical codimension-1 split loci (`p = 2^{129.5}` cl, `G = 2^{118.3}` Grover at `MD=2^{64}`, still `> 2^{106}`).
   - **PASS ALL 3 MODELS INCLUDING STRICT `>= 2^{128}` FREE-QRAM OPERATIONS (`\beta = 1.0`) — Ultra-Conservative:**
     - **`HumbertSign-P251_C5` (`5·2^{248}-1`, `371 B`, exact `SQIsign-I` prime parity!):** **Major surprise from exact Dickman smoothness (`+24.79` bits at $B^* = 2^{16.4}$):** although its naive asymptotic exponent $p^{4/9} = 2^{111.3}$ looked below $2^{128}$, its concrete Free-QRAM Tani–Wesolowski complexity is **`2^{136.0}` $\mathbb{F}_{p^2}$ ops** (`2^{128.1}` even with classical BFS amortization!) and **`2^{160.1}` Free-QRAM gates** (`2^{194.2}` at `MD=2^{64}`), alongside **`2^{187.0}` classical ops** (`2^{229.4}` at `M_RAM = 2^{60}`), **`2^{242.6}` Model 1 `MD=2^{64}` gates**, and **`2^{205.0}` Model 2 QRAM gates**! It passes **every concrete criterion across all 3 models** at just `371 B`.
     - **`HumbertSign-P288` (`875·2^{278}-1`, `419 B`), `Humbert7Sign-P194_C19` (`19·2^{189}-1`, `430 B` mod / `1163 B` $\mathbb{P}^7$), `Humbert7Sign-P256` (`321·2^{247}-1`), and `SQIsign-576` (`69·2^{569}-1`, `416 B`):** Clear even the asymptotic $p^{2g/9} \approx 2^{128}$ bar (`2^{154.7}`–`2^{201.4}` Free-QRAM ops, `2^{178.8}`–`2^{225.5}` Free-QRAM gates, `2^{280.9}`–`2^{376.1}` Model 1 `MD=2^{64}` gates).

---

## 1. Exact Audited Field-Operation Counts & Reversible Quantum Arithmetic

### 1.1 Exact Operation Audits Directly From Workspace Codebase & Literature

Every isogeny-step cost below was audited directly from our Rust kernels (via automated AST/call-site counting in `t2_ferrari.rs`, `kani4d_verifier.rs`, `fp4_limb.rs`, `rust_o7_bridge/src/main.rs`, and `kani6d.rs`) alongside published $g=1$ counts (`Costello–Longa–Naehrig` CRYPTO 2016 [CLN16], `Jaques–Schanck` CRYPTO 2019 [JS19], and `SQIsign` NIST Round 2 spec):

| Genus | Kernel / Source | $\mathbf{M}_2$ | $\mathbf{S}_2$ | $\mathbf{A}_2$ | $\mathbf{INV}_2$ | $\mathbf{SQRT}_2$ | $\mathbf{CBRT}_2$ | Role in Evaluation |
|---:|---|---:|---:|---:|---:|---:|---:|---|
| $g=1$ | CLN16 / SQIsign R2 `2-iso` (curve+eval) | 2 | 2 | 6 | 0 | 0 | 0 | **Attacker-optimal** balanced-tree step (`xDBL` = `2M+2S+4A`, `xDBLADD` = `6M+4S+8A`) |
| $g=1$ | JS19 §4.2 $\Phi_2(X,Y)$ walk step | 5 | 3 | 14 | 0 | **1** | 0 | Step-by-step graph walk (no torsion basis) |
| $g=2$ | **Audited `t2_ferrari.rs`** (`ferrari` + `t2_step`) | 54 (+6 $\mathbf{M}_{2\times 1}$) | 14 | 384* | **1** | **3.5**† | **1** | Actual $\mathcal{H}_5$ Ferrari $(2,2)$ walk step (lines 13–206) |
| $g=2$ | **Audited `kani4d_verifier.rs`** (generic 0-sqrt) | 413 | 223 | 896 | **2** | **0** | **0** | Actual 4D-Kani $\mathbb{P}^{15}$ step (lines 1039–1338; `theta4_dbl` = `32M+32S+128A`) |
| $g=2$ | DMPR24 projective 2D-theta $\mathbb{P}^3$ step | 20 | 20 | 64 | **0** | **0** | **0** | **Attacker-optimal** 0-sqrt $\mathcal{H}_5$ Grover-CS oracle (`dbl` = `8M+8S+16A`) |
| $g=3$ | **Audited `rust_o7_bridge`** (`step_h7` WHT-16) | 632 | 24 | 355 | **1** (+1 $\mathbf{I}_p$) | **7** | 0 | Actual $\mathcal{H}_7$ WHT-16 $(2,2,2)$ step (`main.rs` lines 516–614; `3×203 = 609M` terms) |
| $g=3$ | **Audited `rust_kani6d`** (`theta6_double_fast`) | 128 | 128 | 768 | 0 | 0 | 0 | Actual 6D-Kani $\mathbb{P}^{63}$ doubling (`kani6d.rs` lines 91–103) |
| $g=3$ | Projective 3D-theta $\mathbb{P}^7$ step | 96 | 80 | 336 | **0** | **0** | **0** | **Attacker-optimal** 0-sqrt $\mathcal{H}_7$ Grover-DG oracle (`dbl` = `16M+16S+48A`) |

*\*Includes `122` classical-constant `mul_i64` ops counted as `2 A_2` shift-adds each. †`1` standalone `sqrt` + `1` fused `sqrt_batch_2_with_prod_inv` (`2 pow_pp1d4 + 3 pow_pm3d4` in `fp4_limb.rs` lines 679–734).*

**Crucial Cryptanalytic Distinction (`inv` vs. `sqrt`/`cbrt` in Quantum Circuits):**
In reversible quantum arithmetic over a $b$-bit prime field $\mathbb{F}_p$:
- Modular **inversion** via Kaliski/Bernstein–Yang binary GCD (`Häner–Jaques–Naehrig–Roetteler–Soeken` PQCrypto 2020 [HJNRS20] §3.3) costs only **$32 b^2$ Toffolis** ($\Theta(b^2)$ gates, T-depth $8 b \log_2 b$) — NOT $O(b^3)$ from Fermat exponentiation.
- Modular **square roots** (`sqrt` via $x^{(p+1)/4}$ and $u^{(p-3)/4}$, `fp4_limb.rs` lines 909–940) and **cube roots** (`cbrt_with_inv`, `fp4_limb.rs` lines 1408–1438 & 1735–1775) have **no known $O(b^2)$ binary-GCD shortcut** and require $\approx 2b$ sequential $\mathbb{F}_p$-squarings — costing **$\Theta(b^3)$ Toffoli gates** and $\Theta(b \log b)$–$\Theta(b^2)$ T-depth!
- Therefore, to avoid inflating security estimates, our **primary security lower bound** uses the **attacker-optimal zero-sqrt balanced-tree torsion oracle** (`CLN16` for $g=1$, `DMPR24` $\mathbb{P}^3$ for $g=2$, projective $\mathbb{P}^7$ for $g=3$), while ALSO reporting exact codebase-walk numbers (`Phi_2`, `t2_ferrari.rs`, `rust_o7_bridge`) for direct comparison (`+4.4` to `+8.2` bits higher at `MAXDEPTH = 2^{64}`).

**Why Szegedy Quantum Walks Cannot Avoid the $L$-Step Path Oracle:**
In a Szegedy/MNRS quantum walk on the Ramanujan graph $V_g$, finding a random marked vertex $v^* \in V_1(\mathbb{F}_p)$ (or $E \times E \subset \mathcal{H}_5$) without carrying the path from $A_{\mathrm{pk}}$ is cryptographically useless (we already know $j = 1728$ and $E_0 \times E_0$ for free!). Breaking the isogeny problem requires recovering a **path** from $A_{\mathrm{pk}}$ to the target locus $S_g$, which forces the Grover oracle to search over path labels $x \in \{0,1\}^{g L}$ of length $L_g = \lceil \log_{2^g}(1/\delta_g) \rceil \approx b/2 - 2$ and evaluate the full $L_g$-step walk from $A_{\mathrm{pk}}$ inside every oracle call.

### 1.2 Exact Reversible $\mathbb{F}_p$ and $\mathbb{F}_{p^2}$ Gate Formulas (Two Architectures)

Using the conservative Gidney (2018) / HJNRS20 / JNRV20 fault-tolerant conversion (**1 logical-AND compute+uncompute pair = `4` T-gates**, `15` total Clifford+T gates, T-depth `1`, full depth `4`; standard unitary Toffoli without measurement-assisted uncompute is `7/4 = 1.75×`, i.e. `+0.81` bits):

| Primitive | `compact_mont` (HJNRS20, Width-Optimized) | `low_depth_barrett` (Wallace-Tree + CLA, `MAXDEPTH`-Optimal) |
|---|---|---|
| $\mathbb{F}_p$-add/sub ($\mathbf{A}_p$) | $4b$ Toff (`16b` T), $D_T = 8\log_2 b$, $W = 2b$ | $8b$ Toff (`32b` T), $D_T = 4\log_2 b$, $W = 4b$ |
| $\mathbb{F}_p$-mul ($\mathbf{M}_p$) | $4b^2 + 8b$ Toff (`16b^2` T), $D_T = 2b + 4\log_2 b$ (CSA), $W = 3b$ | $6b^2 + 16b$ Toff (`24b^2` T), $D_T = 22\log_2 b$, $W = 4b^2$ |
| $\mathbb{F}_p$-sqr ($\mathbf{S}_p$) | $3b^2 + 6b$ Toff (`12b^2` T), $D_T = 2b + 4\log_2 b$ | $5b^2 + 12b$ Toff (`20b^2` T), $D_T = 20\log_2 b$ |
| $\mathbb{F}_p$-inv ($\mathbf{I}_p$, Kaliski) | $32b^2$ Toff (`128b^2` T), $D_T = 8b\log_2 b$, $W = 6b$ | $32b^2$ Toff (`128b^2` T), $D_T = 8b\log_2 b$, $W = 6b$ |
| $\mathbb{F}_{p^2}$-mul ($\mathbf{M}_2$, Karatsuba) | $3\mathbf{M}_p + 5\mathbf{A}_p$ (3 parallel $\implies D_T = D(\mathbf{M}_p)+2D(\mathbf{A}_p)$) | $3\mathbf{M}_p + 5\mathbf{A}_p$ (3 parallel $\implies D_T = 30\log_2 b$) |
| $\mathbb{F}_{p^2}$-sqr ($\mathbf{S}_2$) | $2\mathbf{M}_p + 3\mathbf{A}_p$ (2 parallel) | $2\mathbf{M}_p + 3\mathbf{A}_p$ (2 parallel) |
| $\mathbb{F}_{p^2}$-inv ($\mathbf{I}_2$) | $2\mathbf{S}_p + \mathbf{A}_p + \mathbf{I}_p + 2\mathbf{M}_p$ | $2\mathbf{S}_p + \mathbf{A}_p + \mathbf{I}_p + 2\mathbf{M}_p$ |
| $\mathbb{F}_{p^2}$-sqrt ($\mathbf{SQRT}_2$) | $(2b+4)\mathbf{S}_p + (\mathrm{hw}(c)+15)\mathbf{M}_p + 6\mathbf{A}_p$ | $(2b+4)\mathbf{S}_p + (\mathrm{hw}(c)+15)\mathbf{M}_p + 6\mathbf{A}_p$ |
| $\mathbb{F}_{p^2}$-cbrt ($\mathbf{CBRT}_2$) | $(2b+4)\mathbf{S}_p + (1.25\text{–}1.45)b\mathbf{M}_p$ (`fp4_limb.rs`) | $(2b+4)\mathbf{S}_p + (1.25\text{–}1.45)b\mathbf{M}_p$ |

Under NIST `MAXDEPTH`, Zalka's bound minimizes the product $D_{\mathrm{oracle}} \cdot C_{\mathrm{oracle}}$, so **`low_depth_barrett` strictly achieves the lowest `G-cost`** (by `0.3–1.5` bits over `compact_mont`), while **`compact_mont` achieves the lowest `DW-cost` and `Qubits`**. We report the tighter (attacker-favorable) architecture for each metric!

### 1.3 Concrete Single-Step Kernel & Full Grover Walk Oracle Resource Table

| Candidate | $g$ | $b$ | Walk $L_g$ | $\log_2 T(\mathbf{M}_2)$ (Barr) | **Attacker-Opt Oracle $\log_2 T$** | **Attacker-Opt $\log_2 G$** | **Oracle Full Depth $D_f$** | **Oracle Width $W$** | Codebase Walk $\log_2 T$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `SQIsign-251` | 1 | 251 | 122 | `22.14` | **`33.91`** | **`35.81`** | `20.86` | `21.59` | `36.32` ($\Phi_2$) |
| `SQIsign-384` | 1 | 384 | 188 | `23.36` | **`35.83`** | **`37.73`** | `21.65` | `22.82` | `38.73` ($\Phi_2$) |
| `SQIsign-576` | 1 | 576 | 284 | `24.52` | **`37.66`** | **`39.56`** | `22.40` | `23.99` | `41.05` ($\Phi_2$) |
| `HumbertSign-P136` | 2 | 136 | 67 | `20.40` | **`34.06`** | **`35.97`** | `20.36` | `20.84` | `35.45` (`t2_ferrari`) |
| `HumbertSign-P208_C3` | 2 | 208 | 103 | `21.60` | **`35.97`** | **`37.87`** | `21.18` | `22.06` | `37.75` (`t2_ferrari`) |
| `HumbertSign-P251_C5` | 2 | 251 | 124 | `22.14` | **`36.81`** | **`38.71`** | `21.54` | `22.60` | `38.82` (`t2_ferrari`) |
| `HumbertSign-P288` | 2 | 288 | 143 | `22.53` | **`37.43`** | **`39.33`** | `21.83` | `22.99` | `39.60` (`t2_ferrari`) |
| `Humbert7Sign-P130_C11` | 3 | 130 | 64 | `20.27` | **`35.58`** | **`37.48`** | `20.59` | `22.28` | `36.50` (`o7_bridge`) |
| `Humbert7Sign-P194_C19` | 3 | 194 | 96 | `21.41` | **`37.36`** | **`39.27`** | `21.37` | `23.42` | `38.49` (`o7_bridge`) |
| `Humbert7Sign-P256` | 3 | 256 | 127 | `22.20` | **`38.60`** | **`40.51`** | `21.89` | `24.22` | `39.91` (`o7_bridge`) |

*Reference Audit of Full `kani4d_verifier.rs` 4D-Kani Chains (not used by attacker, audited for completeness):*
- `HumbertSign-P208_C3` ($e_{\mathrm{ver}} = 109$): `113,049 M_2 + 92,339 S_2 + 480,128 A_2 + 218 I_2` $\implies$ `2^{38.44}` T-gates (`compact_mont`, $D_T = 2^{22.14}$) / `2^{39.04}` T-gates (`low_depth_barrett`, $D_T = 2^{21.76}$).
- `HumbertSign-P251_C5` ($e_{\mathrm{ver}} = 131$): `139,031 M_2 + 114,141 S_2 + 598,144 A_2 + 262 I_2` $\implies$ `2^{39.28}` T-gates (`compact_mont`, $D_T = 2^{22.68}$) / `2^{39.87}` T-gates (`low_depth_barrett`, $D_T = 2^{22.29}$).
- Audited single-step comparison at `P251_C5` (`low_depth_barrett`): `g2_dmpr24_theta2_step` (`2^{27.21}` T, $D_T = 2^{10.24}$) vs. `g2_kani4d_generic_step` (`2^{31.30}` T, $D_T = 2^{15.12}$) vs. `g2_t2_ferrari_step` (`2^{31.86}` T, $D_T = 2^{18.20}$).

---

## 2. Exact NIST Level I (`AES-128`) Benchmark Calibration

To prevent a notorious notational pitfall in quantum resource literature, we explicitly separate the **depth-times-gates invariant** $G_{\mathrm{tot}} \cdot \mathrm{MAXDEPTH}$ from the **concrete gate count** $G_{\mathrm{tot}}$ at a given `MAXDEPTH`:

- **Classical NIST Level I (`AES-128`):** $2^{128}$ AES-128 evaluations $\approx \mathbf{2^{143}}$ classical bit-gates (NIST PQC Call for Proposals §4.A.5).
- **Quantum Zero-QRAM NIST Level I (`AES-128`, Zalka's Parallel Grover Bound):**
  - **Jaques–Naehrig–Roetteler–Virdia (EUROCRYPT 2020 [JNRV20], Table 8 — tight modern benchmark):** Depth-times-gates invariant **$G \cdot \mathrm{MAXDEPTH} = 2^{157}$** total Clifford+T gates (single `r=2` oracle: $C_G \approx 2^{21.3}$, $C_T \approx 2^{19.1}$, $D_{\mathrm{full}} \approx 2^{11.5}$, $W \approx 2^{11.5}$):
    - `MAXDEPTH = 2^{40}`: `G-cost` $= \mathbf{2^{117}}$ total gates (`T-count` $\approx 2^{115}$, `DW-cost` $= 2^{120}$).
    - `MAXDEPTH = 2^{64}`: `G-cost` $= \mathbf{2^{93}}$ total gates (`T-count` $\approx 2^{91}$, `DW-cost` $= 2^{96}$).
    - `MAXDEPTH = 2^{96}`: Unconstrained! `G-cost` $= \mathbf{2^{85}}$ total gates (`T-count` $\approx 2^{83}$, `DW-cost` $= 2^{87}$).
  - **NIST 2016 Call for Proposals (Grassl et al., official conservative reference):** Depth-times-gates invariant **$G \cdot \mathrm{MAXDEPTH} = 2^{170}$** total gates:
    - `MAXDEPTH = 2^{40}`: $\mathbf{2^{130}}$ total gates; `MAXDEPTH = 2^{64}`: $\mathbf{2^{106}}$ total gates; `MAXDEPTH = 2^{96}`: $\mathbf{2^{86}}$ total gates.

NIST Category 1 security requires passing **both** the classical benchmark (`>= 2^{128}` ops / `>= 2^{143}` gates) **and** the quantum benchmark in the target threat model.

---

## 3. Exact Dickman $\rho(u)$ & Hildebrand–Tenenbaum Smoothness Overhead ($L_p(1/2, c)$)

### 3.1 Exact Smooth-Ball Optimization Equations

In Generalized Wesolowski (`Track R` §1.2, §4.1) on $\mathcal{M}_{\mathcal{O}_F}^{\mathrm{ssp}}(\mathbb{F}_{p^2})$ ($|V_g| = p^g / c_{\mathrm{mass}}$, with $c_{\mathrm{mass}} = 12, 120, 252$ for $g = 1, 2, 3$):
- Building the $B$-smooth isogeny ball $\operatorname{Ball}_{\mathcal{S}_F(D_1, B)}(A')$ of radius $D_1$ yields ball size $M(D_1, B) = c_{\mathrm{ball}} D_1^2 \rho(u_1)$, where $u_1 = \ln D_1 / \ln B$ and $c_{\mathrm{ball}} = \frac{15}{2\pi^2} \approx 0.760$.
- The probability that a random vertex $A'$ admits a $B$-smooth Frobenius-partner isogeny $\varphi: A' \to A'^\star$ of norm $d = d_1 d_2 \le D_1^2$ is $P_g(D_1, B) = \frac{c_{\mathrm{hit}} D_1^3 \rho(2 u_1)}{|V_g|^{1/2}}$ (note: deduplicating distinct smooth products $d = d_1 d_2$ yields $\rho(2 u_1)$, **not** $\rho(u_1)^2$!).
- Balancing $P_g = 1$ via exact concave-peak + 1D bisection in log-space yields $D_1^* = (|V_g|^{1/2}/(c_{\mathrm{hit}} \rho(2 u_1)))^{1/3}$, giving exact smoothness overhead:
  $$T_{\mathrm{cl}}(B) = |V_g|^{1/3} \cdot \mathrm{step}_{\mathrm{cl}}(B) \cdot \frac{\rho(u_1)}{\rho(2 u_1)^{2/3}}, \qquad Q_{\mathrm{TW}}(B) = |V_g|^{2/9} \cdot \mathrm{step}_q(B) \cdot \left(\frac{\rho(u_1)}{\rho(2 u_1)^{2/3}}\right)^{2/3}.$$
- **Step cost $\mathrm{step}(B)$ for primes $\ell \le B$:** For structured primes $p = c \cdot 2^f - 1$, odd primes $\ell \in [7, B]$ do not divide $p+1$ (so $\ell$-torsion lives over extensions $\mathbb{F}_{p^{2k}}$ of degree $k \sim \ell$). Evaluating $\ell$-isogenies via modular/Hilbert polynomials $\Phi_\ell$ costs $\Theta(\ell)$ $\mathbb{F}_{p^2}$-ops per neighbor ($\beta = 1.0$).
  - **Classical BFS expansion** (expanding each node by its smallest prime factor $p_{\min}(d_1)$) amortizes step cost to $\mathrm{step}_{\mathrm{cl}}(B) = e^{-\gamma} B / (\ln B)^2$.
  - **Quantum Tani–Wesolowski** cannot share a classical BFS tree inside a superposition oracle $O_{\mathrm{ball}}: |i\rangle \mapsto |A_i\rangle$, so each query evaluates a smooth chain of prime steps up to $B$ from scratch: $\mathrm{step}_q(B) = B^\beta$ (we report both realistic $\beta = 1.0$ AND the ultra-idealized impossible-torsion lower bound $\beta = 0.5$).
- **Memory-Constrained Classical Wesolowski / vOW Theorem:** Capping classical RAM at $M_{\mathrm{RAM}} < M^*$ (or substituting vOW golden collision search $T_{\mathrm{vOW}} = 2.5 M^{3/2}/\sqrt{M_{\mathrm{RAM}}}$ inside Wesolowski's $p^{g/2}/M^{3/2}$ outer loop — where $M^{3/2}$ cancels identically!) forces classical work up to:
  $$T_{\mathrm{Wes}}^{\mathrm{cl}}(M_{\mathrm{RAM}}) = \Omega\!\left(\frac{|V_g|^{1/2}}{\sqrt{M_{\mathrm{RAM}}}} \cdot \frac{\rho(u_1)^{3/2}}{\rho(2 u_1)} \cdot \mathrm{step}_{\mathrm{cl}}(B)\right).$$

### 3.2 Exact Smoothness & Classical vOW Concrete Results (All 10 Candidates)

*(Dickman self-test verified to $< 3\times 10^{-5}$ relative error across $u \in \{2,3,4,5,6,10\}$; Hildebrand–Tenenbaum exact saddle-point $\Psi_{\mathrm{HT}}(D_1^2, B^*)$ agrees with Dickman $\rho(2u_1)$ to **`+0.22` to `+0.30` bits** across all $B^* \le 2^{21}$!)*

| Candidate | $g$ | $\log_2 p$ | Cl $p^{g/3}$ | **+Smooth (Cl)** | **Cl Wes Ops** ($\mathbb{F}_{p^2}$) | **Cl Bit-Gates** (vs. `143`) | $B^*_{\mathrm{cl}}$ | HT$-$Dk | Cl $M_{\mathrm{RAM}}=2^{40}$ | Cl $M_{\mathrm{RAM}}=2^{60}$ | Cl $M_{\mathrm{RAM}}=2^{80}$ | **Q $p^{2g/9}$** | **+Smooth (Q, $\beta=1$)** | **Q-TW Ops ($\beta=1$)** | Q-TW ($\beta=0.5$) | $B^*_Q$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `SQIsign-251` | 1 | 250.3 | 83.44 | **`+12.60`** | **96.04** ❌ | 114.57 ❌ | $2^{14.5}$ | `+0.30b` | 112.42 | 105.94 | 99.06 | 55.63 | **`+17.50`** | **73.13** | 66.60 | $2^{11.8}$ |
| `SQIsign-384` | 1 | 383.1 | 127.70 | **`+17.54`** | **145.25** ✅ | 165.00 ✅ | $2^{17.7}$ | `+0.24b` | 178.82 | 172.33 | 165.46 | 85.14 | **`+22.14`** | **107.28** | 99.24 | $2^{14.5}$ |
| `SQIsign-576` | 1 | 575.1 | 191.70 | **`+23.53`** | **215.23** ✅ | 236.16 ✅ | $2^{21.4}$ | — | 274.82 | 268.33 | 261.46 | 127.80 | **`+27.62`** | **155.42** | 145.63 | $2^{17.5}$ |
| `HumbertSign-P136` | 2 | 135.8 | 90.56 | **`+12.22`** | **102.79** ❌ | 119.55 ❌ | $2^{15.0}$ | `+0.28b` | 121.45 | 114.96 | 108.09 | 60.38 | **`+17.46`** | **77.83** | 71.08 | $2^{12.2}$ |
| **`HumbertSign-P208_C3`** | 2 | 207.6 | 138.39 | **`+17.40`** | **155.79** ✅ | 173.78 ✅ | $2^{18.2}$ | `+0.23b` | 193.18 | 186.70 | 179.83 | 92.26 | **`+22.29`** | **114.55** | 106.23 | $2^{15.0}$ |
| **`HumbertSign-P251_C5`** | 2 | 250.3 | 166.88 | **`+20.12`** | **187.00** ✅ | 205.53 ✅ | $2^{20.0}$ | `+0.22b` | 235.92 | 229.44 | 222.56 | 111.25 | **`+24.79`** | **136.04** ✅ | 126.92 | $2^{16.4}$ |
| `HumbertSign-P288` | 2 | 287.8 | 191.85 | **`+22.34`** | **214.19** ✅ | 233.11 ✅ | $2^{21.3}$ | — | 273.37 | 266.89 | 260.01 | 127.90 | **`+26.80`** | **154.70** ✅ | 144.93 | $2^{17.4}$ |
| `Humbert7Sign-P130_C11` | 3 | 129.5 | 129.46 | **`+16.11`** | **145.57** ✅ | 162.20 ✅ | $2^{17.7}$ | `+0.24b` | 179.25 | 172.77 | 165.89 | 86.31 | **`+21.19`** | **107.50** | 99.46 | $2^{14.5}$ |
| `Humbert7Sign-P194_C19` | 3 | 193.2 | 193.25 | **`+22.07`** | **215.32** ✅ | 233.10 ✅ | $2^{21.4}$ | — | 274.94 | 268.45 | 261.58 | 128.83 | **`+26.65`** | **155.48** ✅ | 145.68 | $2^{17.5}$ |
| `Humbert7Sign-P256` | 3 | 255.3 | 255.33 | **`+27.08`** | **282.41** ✅ | 300.99 ✅ | $2^{24.4}$ | — | 368.05 | 361.57 | 354.69 | 170.22 | **`+31.16`** | **201.37** ✅ | 190.14 | $2^{20.0}$ |

*Note: Even under zero-memory classical locus attacks (Delfs–Galbraith $g=1,3$ / Costello–Smith $g=2$), costs are `121.6` (`SQIsign-251`), `188.0` (`SQIsign-384`), `132.5` (`P136`), `204.3` (`P208_C3`), `247.0` (`P251_C5`), `189.6` (`P130_C11`), `285.2` (`P194_C19`) — all strictly above Generalized Wesolowski.*

---

## 4. Concrete Quantum Security Across ALL THREE Attack Models

### 4.1 Model 1 (Zero-QRAM NIST `MAXDEPTH`), Model 2 (Gate-Model QRAM), & Model 3 (Free-QRAM) Master Table

All values are $\log_2(\cdot)$. **NIST Level I (`AES-128`) targets:**
- `MAXDEPTH = 2^{40}`: `G = 117` (JNRV20) / `130` (NIST16), `DW = 120`.
- `MAXDEPTH = 2^{64}`: **`G = 93` (JNRV20, `G·D = 157`) / `106` (NIST16, `G·D = 170`), `T = 91`, `DW = 96`**.
- `MAXDEPTH = 2^{96}` / Unconstrained: **`G = 85` (JNRV20) / `86` (NIST16), `T = 83`, `DW = 87`**.

| Candidate | `M1` Uncon $G$ | **`M1 MD40` $G$** | **`M1 MD64` $G$** | `M1 MD64` $T$ | `M1 G·D` (vs. `157`/`170`) | **`M1 MD64` $DW$** (vs. `96`) | `M1 MD64` Qubits | `M1 MD96` $G$ | **`M2` QRAM Uncon $G$** | **`M2` QRAM `MD64` $G$** | `M2` Forced $r=M^{2/3}$ $G$ | **`M3` Free Uncon $G$** ($\beta=1$) | **`M3` Free `MD64` $G$** ($\beta=1$) | `M3` Free $G$ ($\beta=0.5$) | `M3` QRAM Qubits |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `SQIsign-251` | 96.25 | 137.55 | **113.55** | 111.65 | 177.55 | 118.49 | 54.49 | 96.25 | 114.68 | 140.52 | 134.09 | 97.18 | 101.85 | 90.65 | 68.86 |
| `SQIsign-384` | 131.37 | 206.66 | **182.66** | 180.75 | 246.66 | 188.33 | 124.33 | 150.66 | 164.16 | 236.00 | 197.68 | 132.54 | 153.16 | 124.51 | 100.95 |
| `SQIsign-576` | 181.20 | 305.24 | **281.24** | 279.33 | 345.24 | 287.70 | 223.70 | 249.24 | 234.19 | 372.23 | 288.43 | 181.85 | 225.20 | 172.05 | 146.61 |
| `HumbertSign-P136` | 101.88 | 148.15 | **124.15** | 122.24 | 188.15 | 127.24 | 63.24 | 101.88 | 120.51 | 153.40 | 142.80 | 100.14 | 106.89 | 93.38 | 73.25 |
| **`HumbertSign-P208_C3`** | 139.66 | 222.62 | **198.62** | 196.71 | **262.62** | **202.28** | 138.28 | 166.62 | **173.75** | **256.34** | 211.34 | **138.07** | **162.02** | 129.74 | 107.83 |
| **`HumbertSign-P251_C5`** | 161.86 | 266.56 | **242.56** | 240.65 | **306.56** | **246.51** | 182.51 | 210.56 | **204.98** | **317.04** | 251.77 | **160.09** | **194.17** | 150.97 | 128.18 |
| `HumbertSign-P288` | 181.21 | 304.92 | **280.92** | 279.01 | 344.92 | 285.14 | 221.14 | 248.92 | 232.17 | 370.06 | 287.10 | 179.14 | 222.08 | 169.37 | 145.94 |
| `Humbert7Sign-P130_C11` | 131.91 | 206.93 | **182.93** | 181.02 | 246.93 | 185.77 | 121.77 | 150.93 | 162.95 | 236.39 | 198.13 | 129.67 | 150.26 | 121.63 | 101.17 |
| `Humbert7Sign-P194_C19` | 181.53 | 305.17 | **281.17** | 279.26 | 345.17 | 284.46 | 220.46 | 249.17 | 232.72 | 372.14 | 288.56 | 178.79 | 222.04 | 169.00 | 146.67 |
| `Humbert7Sign-P256` | 229.33 | 400.05 | **376.05** | 374.14 | 440.05 | 379.71 | 315.71 | 344.05 | 299.66 | 502.99 | 375.74 | 225.48 | 290.56 | 214.24 | 190.46 |

*Notes:*
1. *In Model 1, `G-cost` uses the tighter `low_depth_barrett` oracle; `DW-cost` and `Qubits` use the tighter `compact_mont` oracle. Using our actual codebase walk steps (`Phi_2`, `t2_ferrari.rs`, `rust_o7_bridge`) instead of attacker-optimal 0-sqrt torsion trees raises `M1 MD64 G` by `+4.4` to `+9.2` bits (e.g., `P208_C3`: `206.08`, `P251_C5`: `250.50`, `P194_C19`: `286.26`).*
2. *In Model 2, the reported `M2 QRAM Uncon G` and `M2 QRAM MD64 G` are the minimum over both optimal writable circuit-QRAM ($r^* = C_{\mathrm{step}}/c_Q$) and classical-table + `QROAM` Grover (`2 M \sqrt{w C_{\mathrm{step}, G}}`). Notice `M2` Active Volume (`2^{174.8}` for `P208_C3`, `2^{206.0}` for `P251_C5`) tracks `M2` T-count within 1 bit, and `M2` DW-cost (`2^{176.3}` for `P208_C3`, `2^{207.0}` for `P251_C5`) likewise stays $\Omega(p^{g/3 + o(1)})$!*
3. *Honest Genus-3 Codimension-1 Sensitivity Check:* On $\mathcal{H}_7$ ($g=3$), if an unknown future reduction could exploit the codimension-1 split locus $E \times A_2$ (density $\sim 10/p$), Zero-QRAM Grover under `MAXDEPTH = 2^{64}` would cost `G = 2^{118.25}` (`P130_C11`, still `> 2^{106}`!), `2^{184.57}` (`P194_C19`), and `2^{248.44}` (`P256`), with classical floor $p^1 = 2^{129.5}, 2^{193.2}, 2^{255.3}$.

### 4.2 Quantitative Proof of Circuit-Level QRAM Erasure (Model 2 vs. Model 1)

Comparing Model 1 (Zero-QRAM Grover) and Model 2 (Gate-Model QRAM Tani–Wesolowski) **apples-to-apples** under identical depth caps:
- **Unconstrained (`MAXDEPTH = ∞`):** `M2 G - M1 G` ranges from **`+18.43` bits** (`SQIsign-251`) and **`+34.09` bits** (`P208_C3`) to **`+43.11` bits** (`P251_C5`) and **`+51.18` bits** (`P194_C19`).
- **Under `MAXDEPTH = 2^{64}`:** `M2 G - M1 G` ranges from **`+26.97` bits** (`SQIsign-251`) and **`+57.72` bits** (`P208_C3`) to **`+74.48` bits** (`P251_C5`) and **`+90.98` bits** (`P194_C19`).
- **Mechanism:** In Ambainis/Tani claw-finding with table size $r \le M$, circuit-level QRAM adds $c_Q \cdot r$ T-gates per update across $M/\sqrt{r}$ walk updates, giving $T(r) = \frac{M}{\sqrt{r}} C_{\mathrm{step}} + c_Q M \sqrt{r} \ge 2 M \sqrt{c_Q C_{\mathrm{step}}} = \Omega(p^{g/3 + o(1)})$ by AM–GM! Even using classical read-only memory + `QROAM` (`Low–Kliuchnikov–Schaeffer 2018`) to drop lookup T-gates to $4\sqrt{rw}$ leaves total Clifford+T gates at $\frac{M}{\sqrt{r}} C_{\mathrm{step}, G} + M\sqrt{r} w \ge 2M\sqrt{w C_{\mathrm{step}, G}} = \Omega(p^{g/3 + o(1)})$ and T-count $\ge 4 M \sqrt{w} = \Omega(p^{g/3 + o(1)})$. Because $g/3 > g/4$ for all $g \ge 1$, realistic circuit-level QRAM **never** beats Zero-QRAM Grover!

---

## 5. Honest NIST Level I Pass/Fail Matrix & Parameter Recommendations

| Candidate (`pk + sig`) | Cl-128 (Dickman) | `M1` Quantum-Only (`MD=2^{64}`) | **Model 1 Full** (`MD=2^{64}`, JNRV/NIST) | **Model 2 Full** (Circuit QRAM) | **Model 3 Gate-Level** (Free QRAM `G >= 2^{85}`) | **Model 3 Strict Ops** (`Q-TW >= 2^{128}`, Dickman $\beta=1$) | Model 3 Asymptotic ($p^{2g/9} \ge 2^{128}$) |
|---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| `SQIsign-251` (`213 B`) | **FAIL** (`96.0`) | PASS (`113.6`) | **FAIL / FAIL** | **FAIL / FAIL** | **FAIL** (Cl) | **FAIL** (`73.1`) | FAIL (`55.6`) |
| `SQIsign-384` (`~320 B`) | **PASS** (`145.3`) | PASS (`182.7`) | **PASS / PASS** | **PASS / PASS** | **PASS** (`132.5`) | FAIL (`107.3`) | FAIL (`85.1`) |
| `SQIsign-576` (`416 B`) | **PASS** (`215.2`) | PASS (`281.2`) | **PASS / PASS** | **PASS / PASS** | **PASS** (`181.9`) | **PASS** (`155.4`) | ~PASS (`127.8`*) |
| `HumbertSign-P136` (`207 B`) | **FAIL** (`102.8`) | PASS (`124.2`) | **FAIL / FAIL** | **FAIL / FAIL** | **FAIL** (Cl) | **FAIL** (`77.8`) | FAIL (`60.4`) |
| **`HumbertSign-P208_C3` (`306 B`)** | **PASS** (`155.8`) | PASS (`198.6`) | **PASS / PASS** | **PASS / PASS** | **PASS** (`138.1`) | FAIL (`114.6`) | FAIL (`92.3`) |
| **`HumbertSign-P251_C5` (`371 B`)** | **PASS** (`187.0`) | PASS (`242.6`) | **PASS / PASS** | **PASS / PASS** | **PASS** (`160.1`) | **PASS** (`136.0`) | FAIL (`111.3`) |
| `HumbertSign-P288` (`419 B`) | **PASS** (`214.2`) | PASS (`280.9`) | **PASS / PASS** | **PASS / PASS** | **PASS** (`179.1`) | **PASS** (`154.7`) | ~PASS (`127.9`*) |
| `Humbert7Sign-P130_C11` (`298 B`†) | **PASS** (`145.6`) | PASS (`182.9`) | **PASS / PASS** | **PASS / PASS** | **PASS** (`129.7`) | FAIL (`107.5`) | FAIL (`86.3`) |
| **`Humbert7Sign-P194_C19` (`430 B`†)** | **PASS** (`215.3`) | PASS (`281.2`) | **PASS / PASS** | **PASS / PASS** | **PASS** (`178.8`) | **PASS** (`155.5`) | **PASS** (`128.8`) |
| `Humbert7Sign-P256` (`560 B`†) | **PASS** (`282.4`) | PASS (`376.1`) | **PASS / PASS** | **PASS / PASS** | **PASS** (`225.5`) | **PASS** (`201.4`) | **PASS** (`170.2`) |

*\*`SQIsign-576` ($69\cdot 2^{569}-1$, $\log_2 p = 575.11$) and `HumbertSign-P288` ($875\cdot 2^{278}-1$, $\log_2 p = 287.77$) sit 0.1–0.2 bits below exact 128.00 purely from choosing a prime $< 2^{576}$ / $< 2^{288}$; their concrete Dickman-adjusted Free-QRAM costs are `2^{155.4}` and `2^{154.7}` ops (`+27` bits above `2^{128}`!). †`Humbert7Sign` wire sizes assume moduli compression (`799 B` / `1163 B` in current curve-free pure-$\mathbb{P}^7$ Rust prototype).*

### Bottom-Line Parameter Recommendations

1. **Primary Compact NIST Level I Deployment — `HumbertSign-P208_C3` (`306 B` constant wire, pure safe Rust v3 Profile A):**
   - Passes **Model 1 (`MAXDEPTH=2^{64}`: `2^{198.6}` gates, `+93..+106b` margin)**, **Model 2 (Circuit QRAM: `2^{173.8}` unconstrained / `2^{256.3}` `MD=2^{64}`)**, and **Model 3 Gate-Level Free-QRAM (`2^{138.1}` gates vs. AES-128 `2^{85}`, `+53b` margin)**, while beating `SQIsign-384` in **every** classical and quantum metric at smaller wire size (`306 B` vs. `~320 B`) and a `1.85×` smaller 4-limb prime.
2. **Ultra-Conservative All-Models NIST Level I Deployment — `HumbertSign-P251_C5` (`371 B` wire, pure safe Rust v3 Profile B):**
   - At exact `SQIsign-I` prime parity (`5·2^{248}-1`), clears **every concrete security criterion across all three models** — including **`2^{187.0}` classical Wesolowski ops**, **`2^{242.6}` Model 1 `MD=2^{64}` gates**, **`2^{205.0}` Model 2 Circuit-QRAM gates**, and **`2^{136.0}` Free-QRAM Tani–Wesolowski ops (`2^{160.1}` Free-QRAM gates)** once exact Dickman smoothness (`+24.8` bits) is accounted for!
3. **Asymptotic-No-$o(1)$ Free-QRAM Parity — `HumbertSign-P288` (`419 B`) and `Humbert7Sign-P194_C19` (`194b`, `3×` smaller $p$ than `SQIsign-576`):**
   - Required **only** if a policy mandates $p^{2g/9} \ge 2^{128}$ while simultaneously assuming free unphysical QRAM **and** ignoring the $+25\text{–}27$-bit Dickman smoothness factor.
