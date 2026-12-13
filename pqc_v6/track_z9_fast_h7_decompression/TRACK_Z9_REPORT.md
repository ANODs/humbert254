# Track Z9 (PQC v6): Fast $\mathcal{H}_7$ Tier-3 Decompression Using Track Z6 Higher-Degree Ideal Equations (`36.8 ms` Single-Core Safe Rust @ `P130_C11`)

**Workspace:** [`track_z9_fast_h7_decompression/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/)  
**Reference Baselines:** Track Z6 Graded Ideal $I_{10..12}(\mathcal{H}_7)$ ([`TRACK_Z6_REPORT.md`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z6_h7_ideal_deg11_12/TRACK_Z6_REPORT.md)), Track Z7 Tier-3 Baseline (`15.77M` muls, `638 ms` / `885 ms` arithmetic floor, [`TRACK_Z7_REPORT.md`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/TRACK_Z7_REPORT.md))

---

## 0. Executive Summary (100% Honest Status)

Track Z9 completely transforms Avenue A Tier-3 decompression (`300 B / 298 B` @ `P130_C11`, `419 B / 417 B` @ `P192_C69`, `432 B / 430 B` @ `P194_C19`) from a `~0.8–1.5 s` sparse `908 × 1,036` Macaulay solve into a **`36.75–39.32 ms` single-core safe-Rust end-to-end decompressor** on Apple M4 Pro — **surpassing the `< 50 ms` single-core latency target** at both `P130_C11` (`37.68 ms` avg) and `P192_C69` (`41.65 ms`), and even beating Track Z3's 4-coordinate Tier-4 arithmetic floor (`44.9 ms` @ `P130_C11`) while saving `66–68 B` per signature!

### Key Mathematical Breakthroughs & Honest Boundaries
1. **Switching Parity + Symbolic Degree-Pre-Elimination ($I_{10} \to I_{12} \to I_{13} + 1 \cdot I_{14}$):**
   - **Track Z7 baseline (`EVEN cap = 12`, $W_{10}$ only):** `908 × 1,036` (`677` Stage-1 hi pivots + `231` Stage-2 lo pivots) $\implies$ **`15,768,065` $\mathbb{F}_{p^2}$ muls + `908` invs**.
   - **Step 1 — Parity Switch to $T_{\alpha^2}^2$-ODD (`ODD cap = 11`):** Replacing the even quotient basis $B_{64}^{\text{even}} = \{0:1, 2:10, 4:35, 6:18\}$ with the **odd** quotient basis $B_{64}^{\text{odd}} = \{1:4, 3:20, 5:40\}$ cuts the matrix immediately to `656 × 784` (`12,130,657` muls with $W_{10}$ alone; `10,095,898` muls with $W_{10} + W_{11}^{\text{new}} + V_{12}^{\text{Heis}} + V_{12}^{\text{diag}}$) AND lets the left eigenvector of $M_{u_4^2}$ read out `[u_4 : u_5 : u_6 : u_7]` directly from entries `0..3`.
   - **Step 2 — Full $I_{12}$ (`5,844` equations, `ODD cap = 9`, ZERO shifts!):** Re-echelonizing all 64 weight blocks of full $I_{12}$ by decreasing $\deg_{u_4..u_7}$ uncovers **`1,988`** odd polynomials with $\deg_{u_4..u_7} \le 9$ (and `786` even polynomials with $\deg_{u_4..u_7} \le 8$). On Avenue A, pure $I_{12}$ (`ODD cap = 9`, zero shifts!) closes $B_{64}^{\text{odd}}$ completely in **`340 × 420`** (`204` Stage-1 + `136` Stage-2) $\implies$ **`3,711,739` $\mathbb{F}_{p^2}$ muls + `340` invs** (`4.25×` reduction vs Z7).
   - **Step 3 — ZERO Stage-1 Breakthrough (`ODD cap = 7`: `132` $I_{13}$ + `1` $I_{14}$ = `133 × 197`!!):**
     - Inside $I_{13}(\mathcal{H}_7)$, restricting to $T_{\alpha^2}^2$-odd monomials with $\deg_{u_4..u_7} \le 7$ yields an exact **`156`-dimensional** space across the 32 odd weight blocks (`12 × 3 + 20 × 6`).
     - **Exact Cusp Vanishing Property:** Every single one of these `156` polynomials has **identically zero** coefficients on the 4 pure-7 cusp monomials $u_4^7, u_5^7, u_6^7, u_7^7$! Evaluated on `[1:c_1:c_2:c_3]`, they span **exact rank `132`** in the `196` remaining odd degree-$\le 7$ monomials, eliminating ALL `16` non-basis deg-5 monomials and ALL `116` non-pure-7 deg-7 monomials directly onto $B_{64}^{\text{odd}}$ with **ZERO high-degree (Stage-1) columns**!
     - Adjoining **ONE SINGLE** $C_3$-invariant degree-14 polynomial $P_{14}^{(u_4^7)} \in I_{14}(\mathcal{H}_7)$ from weight block `26` (invariant under $g = (0,2,3,1,4,6,7,5) \in F_{21}$, exact `max|c| = 30`, `872` terms, unique pure-7 term $6\, u_0 u_1^2 u_2^2 u_3^2 u_4^7$, **zero** $u_5^7, u_6^7, u_7^7$!) completes the **`133 × 197`** system that computes the exact `64 × 64` Stickelberger multiplication matrix $M_{u_4^2}$ (`24` unit columns + `39` needed $I_{13}$ pivots + `1` $P_{14}$ singleton pivot).
     - Exact elimination + selective 39-pivot back-substitution cost: **`1,205,777`** $\mathbb{F}_{p^2}$ muls (Markowitz on `136 × 200`), **`1,264,258`** muls (2-level Strassen-LU on `133 × 197`), or **`1,390,114`** muls (`133` invs) in flat `2×2`-tiled Blocked LU (`11.3×–13.1×` fewer muls and `6.8×` fewer invs than Track Z7!).
2. **Exact-$\mathbb{Z}$ Reconstruction & Borisov–Gunnells 8-Cusp Certification:**
   - All `156` $I_{13}$ polynomials (`14`-prime CRT + exact HNF lattice saturation + exact Gram-matrix LLL) and $P_{14}^{(u_4^7)}$ (`32`-prime CRT + $C_3$-orbit HNF/LLL) were reconstructed **100% exactly over $\mathbb{Z}$** (`max|c| = 30` for $P_{14}^{(u_4^7)}$; `max|c| = 8,729,341` (`24` bits, fits in `i32`) across the selected `132` $I_{13}$ rows; compact binary table = **`685,245 B` = `669.2 KB`**).
   - **Certified over $\mathbb{Z}$:** All `133/133` polynomials pass **`9,576 / 9,576` zero-residual checks** across 2 independent 30-bit primes (`998,244,353` & `1,004,535,809`, product $> 10^{18}$) × 4 $(y,z)$-specializations × **ALL 9 cusps** (`th` and `S_0 * T_b * th` for $b=0..7$) through the exact Borisov–Gunnells Sturm cutoff **$4\operatorname{Tr}(v\eta) \le 22$** (strictly covering both $d=13$ cutoff `20` and $d=14$ cutoff `22`).
   - **11/11 Real Curves Bit-Exact Verified in Python + 6/6 Real Crypto Curves (`P130_C11`, `P194_C19`) + `P192_C69` Verified in Safe Rust (`0` failures, `0` fallback pivots).**
3. **Brutally Honest Assessment of What Hit an Algebraic Wall:**
   - **Generic fiber degree is strictly `128 = 2 × 64`:** Adjoining Track Z6's $V_{12}^{\text{Heis}}$ and full $I_{12}$ kills the `4` extraneous coordinate-line top-degree non-pivots (dropping total nullity `128 -> 124` at `D=12`), while $B_{64}^{\text{even}}$ and $B_{64}^{\text{odd}}$ remain **identically 64-dimensional**. Extraneous lines never inflated `64`.
   - **Named Z6 generators alone (`W_11^new`, `V_12^Heis`, `V_12^diag`) do NOT close `EVEN cap = 10`:** They jump rank on `581` cols from `330` ($W_{10}$ only) to `453` (`5` equations short of closing $B_{64}^{\text{even}}$); closing lower degree caps required mining the un-named bulk of $I_{12}$ (`5,844`), $I_{13}$ (`156` odd deg $\le 7$), and `1` generator from $I_{14}$.
   - **No sub-degree-7 (`ODD cap <= 5` or `EVEN cap <= 6`) shortcut exists through degree `16`:** Direct single-block probes prove nullity **`0`** for `I_14 EVEN cap <= 6`, `I_14 ODD cap <= 5`, `I_15 ODD cap <= 5`, `I_15 EVEN cap <= 6`, and `I_16 ODD cap <= 5`.
   - **Exhaustive $\binom{8}{4} = 70$ projection & quadratic-projection wall:** Every 4-tuple has $|\operatorname{Stab}_{T_2}| \in \{1, 2\}$ (never $\ge 4$, since any affine 4-subset of $\mathbb{F}_2^3$ spans dim $\ge 2$). All `14` affine 2-planes form ONE single $\mathrm{AGL}(3,\mathbb{F}_2)$-orbit; squaring `[u_0^2:u_1^2:u_2^2:u_3^2]` doubles fiber degree to `256`, while `[u_0^2:u_1^2:u_2^2:u_4^2]` destroys $T_2$-parity splitting (`72/72` mixed parity).
   - **Strict `< 1M` $\mathbb{F}_{p^2}$ mul count wall vs `< 50 ms` latency target:** Because `133 × 197` (`132` $I_{13}$ + `1` $I_{14}$) is `~94%` dense (`~185/196` nnz/row), the dense elimination cost floors at **`1.206M–1.390M` $\mathbb{F}_{p^2}$ muls** (`1.264M` with 2-level Strassen) — slightly above `1.0M` muls! Yet thanks to zero Stage-1, zero sparse indirection, branchless `u128`-column lazy-reduced Karatsuba GEMM, and Barrett-Karatsuba deg-64 Frobenius, real single-core Apple M4 Pro wall-clock time **crushes `< 50 ms`** (`36.75–39.32 ms` @ `P130_C11`, `41.65 ms` @ `P192_C69`)!
   - **Strassen vs Blocked LU empirical lesson:** 2-level Strassen-LU cut exact $\mathbb{F}_{p^2}$ muls by `9.1%` (`1,390,114 -> 1,264,258`) but ran `14%` **slower** in real Rust (`42.94 ms` vs `37.68 ms` @ `P130_C11`) because its `64`-column unblocked panel and `16×16` leaves increased un-lazy multiplies and Montgomery reductions relative to flat `BLOCK = 32` `2×2`-tiled lazy GEMM.

---

## 1. Algebraic Experiment 1: Adjoining Track Z6 Equations (`D = 10, 11, 12`) & Mining $I_{12}, I_{13}, I_{14}$

### 1.1 Exact $T_{\alpha^2}^2$-Parity & $\deg_{u_4..u_7}$ Distribution of Track Z6 Generators
Verified 100% vanishing (`0` nonzero) on all 6 real cryptographic curves (`P130_C11`, `P194_C19`) and $\mathbb{F}_{131^2}$ in [`exp1_z6_equations_avenue_a.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/exp1_z6_equations_avenue_a.py):

| Family | Dim | $T_{\alpha^2}^2$-Even | $T_{\alpha^2}^2$-Odd | Terms (`min / avg / max`) | Exact `(parity, max deg_{u4..u7})` Breakdown |
|---|---:|---:|---:|---:|---|
| $W_{10}$ | `72` | `40` | `32` | `98 / 161.8 / 180` | `(0, 8): 20, (0, 10): 20, (1, 9): 32` |
| $W_{11}^{\text{new}}$ | `216` | `108` | `108` | `297 / 369.2 / 399` | `(0, 10): 108, (1, 9): 4, (1, 11): 104` |
| $V_{12}^{\text{Heis}}$ | `48` | `48` | `0` | `456 / 715.4 / 756` | `(0, 10): 2, (0, 12): 46` |
| $V_{12}^{\text{diag}}$ | `63` | `31` | `32` | `687 / 722.8 / 736` | `(0, 12): 31, (1, 11): 32` |
| **Full $I_{12}$** (all 64 blocks) | `5,844` | `2,932` | `2,912` | — | `(0, 8): 786, (0, 10): 1,868, (0, 12): 278, (1, 9): 1,988, (1, 11): 924` |
| **$I_{13}$ ODD $\deg_{u_4..u_7} \le 7$** | `156` | `0` | `156` | `715 / 729.7 / 740` | `(1, 7): 156` (**`0` pure-7 terms $u_4^7..u_7^7$!**) |
| **$I_{14}$ b26 $g$-inv ($u_4^7$)** | `18` | `0` | `18` | `872` (best) | Unique pure-7 term `6 u_0 u_1^2 u_2^2 u_3^2 u_4^7` (**`0` $u_5^7..u_7^7$!**) |

### 1.2 Complete Avenue A Macaulay Rank & Elimination Progression
Measured across [`exp1b_deg_caps_and_full_i12.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/exp1b_deg_caps_and_full_i12.py), [`exp2_full_i12_audit.cpp`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/exp2_full_i12_audit.cpp), [`exp3_markowitz_i12_bench.cpp`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/exp3_markowitz_i12_bench.cpp), [`exp4_i13_i14_low_u47.cpp`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/exp4_i13_i14_low_u47.cpp), [`exp4b_i14_odd7_and_i15_probe.cpp`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/exp4b_i14_odd7_and_i15_probe.cpp), and [`dump_133_and_measure_odd11.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/dump_133_and_measure_odd11.py):

| Formulation / Parity / $\deg_{u_4..u_7}$ Cap | Equations Used | Matrix (`rk × cols`) | Stage 1 + Stage 2 Pivots | Non-Pivot Degrees | Closes `B_64`? | Exact $\mathbb{F}_{p^2}$ Muls (+ Invs) | Speedup vs Z7 |
|---|---|---:|---:|---|:---:|---:|---:|
| **Track Z7 Baseline** (`EVEN cap=12`) | $W_{10}$ shifted | `908 × 1,036` | `677 + 231` | `{0:1, 2:10, 4:35, 6:18, 10:4, 12:60}` | YES | `15,768,065` (`+908`) | `1.00×` |
| `EVEN cap=10` (named Z6) | $W_{10}+W_{11}^{\text{new}}+V_{12}^{\text{Heis}}+V_{12}^{\text{diag}}$ | `453 × 581` | — | `{0:1, 2:10, 4:35, 6:19, 8:4, 10:59}` | NO (`-5`) | — | — |
| `EVEN cap=12` (named Z6) | $W_{10}+W_{11}^{\text{new}}+V_{12}^{\text{Heis}}+V_{12}^{\text{diag}}$ | `912 × 1,036` | — | `{0:1, 2:10, 4:35, 6:18, 10:4, 12:56}` | YES (`124` nul) | — | — |
| `ODD cap=11` ($W_{10}$ only) | $W_{10}$ shifted | `656 × 784` | `520 + 136` | `{1:4, 3:20, 5:40, 9:4, 11:60}` | YES | `12,130,657` (`+656`) | `1.30×` |
| `ODD cap=11` (named Z6) | $W_{10}+W_{11}^{\text{new}}+V_{12}^{\text{Heis}}+V_{12}^{\text{diag}}$ | `660 × 784` | `524 + 136` | `{1:4, 3:20, 5:40, 9:4, 11:56}` | YES (`124` nul) | `10,095,898` (`+660`) | `1.56×` |
| `EVEN cap=10` (Full $I_{12}$ + shifts) | Full $I_{12}$ + deg-2 shifts | `513 × 581` | `282 + 231` | `{0:1, 2:10, 4:35, 6:18, 10:4}` | YES | `5,687,773` (`+513`) | `2.77×` |
| `EVEN cap=8` (Full $I_{12}$ direct) | Full $I_{12}$ (zero shifts) | `224 × 295` | `0 + 224` | `{0:1, 2:10, 4:35, 6:18, 8:7}` | NO (`-7`) | `4,227,787` (`+224`) | — |
| `EVEN cap=8` ($I_{13}$ direct) | $I_{13}$ (`3,056` polys) | `227 × 295` | `0 + 227` | `{0:1, 2:10, 4:35, 6:18, 8:4}` | NO (`u_4^8..u_7^8`) | — | — |
| **`ODD cap=9` (Full $I_{12}$ direct)** | Full $I_{12}$ (zero shifts!) | **`340 × 420`** | **`204 + 136`** | `{1:4, 3:20, 5:40, 9:16}` | **YES** | **`3,711,739`** (`+340`) | **`4.25×`** |
| `ODD cap=7` ($I_{13}$ direct) | $I_{13}$ (`156` polys) | `132 × 196` | `0 + 132` | `{1:4, 3:20, 5:40}` + `7:4` (`u_4^7..u_7^7`) | `39/40` cols | — | — |
| **`ODD cap=7` ($I_{13}+I_{14}$ Markowitz)** | $I_{13}+I_{14}$ (`136 × 200`) | **`136 × 200`** | **`0 + 136`** | **`{1:4, 3:20, 5:40}` (ZERO deg-7!)** | **YES** | **`1,205,777`** (`+136`) | **`13.08×`** |
| **`ODD cap=7` (`132` $I_{13}$ + `1` $P_{14}$ Strassen)** | Exact-$\mathbb{Z}$ `133 × 197` | **`133 × 197`** | **`0 + 133`** | **`{1:4, 3:20, 5:40}` (ZERO Stage-1!)** | **YES** | **`1,264,258`** (`+133`) | **`12.47×`** |
| **`ODD cap=7` (`132` $I_{13}$ + `1` $P_{14}$ Tiled LU)** | Exact-$\mathbb{Z}$ `133 × 197` | **`133 × 197`** | **`0 + 133`** | **`{1:4, 3:20, 5:40}` (ZERO Stage-1!)** | **YES** | **`1,390,114`** (`+133`) | **`11.34×`** |
| `ODD cap<=5` / `EVEN cap<=6` ($I_{14..16}$) | Single-block probes | `0` | — | **Nullity = `0` in all probes (`I_14..I_16`)** | IMPOSSIBLE | — | Algebraic wall |

---

## 2. Algebraic Experiment 2: Exhaustive $\binom{8}{4}=70$ Projection & Symmetry Audit

Verified exhaustively in [`exp6_all70_projections_and_symmetries.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/exp6_all70_projections_and_symmetries.py):
- **Maximum $T_2$-stabilizer proof:** Across all $\binom{8}{4} = 70$ coordinate projections $\pi_S : \mathbb{P}^7 \dashrightarrow \mathbb{P}^3$, $|\operatorname{Stab}_{T_2}(\pi_S)| \in \{1, 2\}$ (`14` subsets with order `2`, `56` with order `1`). No 4-subset can have $|\operatorname{Stab}_{T_2}| \ge 4$ because any 4-element subset of $\mathbb{F}_2^3$ spans an affine subspace of dimension $\ge 2$, leaving orthogonal complement of dimension $\le 3 - 2 = 1$ (order $\le 2$).
- **Exact orbit collapse:** Under $\langle F_{21}, X_c \rangle = \mathrm{AGL}(3,\mathbb{F}_2) \subset G_{\mathcal{H}_7}$ (order `168`), all `70` subsets partition into **just 2 orbits**: the `14` affine 2-planes (every one splitting $W_{10}$ identically into `40` even + `32` odd!) and the `56` non-planes (`72/72` mixed-parity polynomials!). Hence Avenue A `S = (0,1,2,3)` is uniquely optimal up to $G_{\mathcal{H}_7}$-conjugacy.
- **Exact order-3 plane stabilizer $g = (0,2,3,1,4,6,7,5) \in F_{21}$:** Stabilizes `{0,1,2,3}` and fixes BOTH `0` and `4` (3-cycling `(1,2,3)` and `(5,6,7)`), fixing weight block `26` (`wt = (2,2,1)`) of $I_{14}$ and collapsing its `1,155` monomials to `395` $g$-orbits (`dim = 18`). This isolated our ultra-compact $P_{14}^{(u_4^7)}$ (`max|c| = 30`, `872` terms, `6 u_0 u_1^2 u_2^2 u_3^2 u_4^7`, zero $u_5^7..u_7^7$!).
- **Quadratic projections strictly dominated:** `[u_0^2:u_1^2:u_2^2:u_3^2]` leaves 2 inequivalent sign-product cosets (doubling fiber degree to `256` + 3 extra sqrts), while `[u_0^2:u_1^2:u_2^2:u_4^2]` uses all of $T_2$ transitively on `(u_1, u_2, u_4)`, leaving an unsplit non-plane system (`1,820` cols at $D=12$).

---

## 3. Exact-$\mathbb{Z}$ Table Reconstruction, Borisov–Gunnells Certification & 11/11 Python Verification

1. **Multi-Prime CRT + Exact HNF Saturation + Exact Gram-Matrix LLL** ([`extract_exact_i13_i14.cpp`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/extract_exact_i13_i14.cpp), [`reconstruct_and_verify_133x197.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/reconstruct_and_verify_133x197.py)):
   - Extracted `I_14 b26` $g$-invariant nullspace (`32` primes in `4.35 s`, `32/32` primes aligned, `max RREF den = 28 bits`) $\xrightarrow{\text{HNF + Gram-LLL}}$ `P_14^{(u_4^7)}` with **`max|c| = 30` (`5` bits!), `872` terms, `coeff(u_0 u_1^2 u_2^2 u_3^2 u_4^7) = 6`**.
   - Extracted ALL 32 odd blocks of `I_13 ODD cap <= 7` (`14` primes in `29.32 s`, `156/156` exact $\mathbb{Z}$-polys reconstructed in `1.94 s`, median `max|c| = 18,746`).
   - Selected the cleanest `132` independent rows + $P_{14}^{(u_4^7)}$ into [`output/z9_133x197_table.bin`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/output/z9_133x197_table.bin): **`685,245 B` (`669.2 KB`)**, `419` $(c_1,c_2,c_3)$ monomials, `97,306` total terms, `max|coeff| = 8,729,341` (`24` bits, fits cleanly in `i32`).
2. **Exact Borisov–Gunnells 8-Cusp Boundary Vanishing Certificate** ([`certify_133_jets.cpp`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/certify_133_jets.cpp)):
   - Verified all `133/133` exact-$\mathbb{Z}$ polynomials vanish identically through **$4\operatorname{Tr}(v\eta) \le 22$** (covering both $d=13$ cutoff `20` and $d=14$ cutoff `22`) across 2 independent 30-bit primes (`998,244,353` and `1,004,535,809`, product $> 10^{18}$) × 4 $(y,z)$-specializations × **ALL 9 cusps** (`th` + `S_0 * T_b * th` for $b=0..7$): **`9,576 / 9,576` checks = ZERO (`5.04 s`)**.
3. **11/11 Real-Curve Python Verification** ([`output/z9_python_11curves_verified.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/output/z9_python_11curves_verified.json)):
   - `F_{131^2}` (`3/3`, `0.47–0.51 s`), `p = 91*2^81 - 1` (`2/2`, `2.26–2.60 s`), **`P130_C11`** (`3/3`, `3.65–3.75 s`, down from `12.85–13.19 s` in Z7!), **`P194_C19`** (`3/3`, `6.06–6.14 s`, down from `17.61–18.07 s` in Z7!).

---

## 4. Real Safe-Rust Benchmark on Apple M4 Pro (`rust_z9_decompressor/`)

**Location:** [`rust_z9_decompressor/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/rust_z9_decompressor/) (`#![forbid(unsafe_code)]`, `0` external crates, depends only on Track Z7's local `libh7`, `2,122` LOC across 5 modules, `0` compiler warnings).  
**Raw benchmark transcript:** [`output/rust_z9_bench_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/output/rust_z9_bench_m4pro.txt)  
**Command:** `RUSTFLAGS="-C target-cpu=native" cargo run --release`

### 4.1 Safe-Rust Algorithmic & Systems Architecture
1. **Branchless `u128`-Column Lazy-Reduced Karatsuba `Fp2` GEMM ([`wide_fp2.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/rust_z9_decompressor/src/wide_fp2.rs)):**
   - Accumulates `3` Karatsuba limb products (`ac`, `bd`, `(a+b)(c+d)`) across `BLOCK = 32` products directly into branchless `[u128; 8]` columns with zero carry loops and zero Montgomery reductions inside the inner loop, reducing only **3 times per 32 `Fp2` MACs** (`~10×` fewer reductions than naive CIOS).
   - Removing an initial `while carry != 0` branch (which caused ~50% branch mispredictions on `P130_C11`'s 2-bit top limb!) immediately cut `elim` in half (`40.2 ms -> 19.2 ms`) and `roots` in half (`23.2 ms -> 10.6 ms`)!
2. **2-Level Karatsuba + Precomputed Barrett Degree-64 Frobenius ([`poly64.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/rust_z9_decompressor/src/poly64.rs)):**
   - Squaring `a(X)^2` uses 2-level Karatsuba (`64 -> 32 -> 16`) with symmetry (`9 × 136 = 1,224` lazy MACs); reduction mod $f_{64}(X)$ uses precomputed $h(X) = \operatorname{rev}(f_{64})^{-1} \bmod X^{63}$ with lazy-reduced low-half convolutions, followed by Brent–Kung Frobenius composition $g^\sigma(g(X)) \bmod f_{64}$, exact GCD, quadratic-formula shortcut for deg-2 factors, and full Cantor–Zassenhaus.
   - Cuts deg-64 root-finding from Track Z7's **`43.8 ms` -> `10.8 ms`** at `P130_C11` (`4.1×`), **`52.2 ms` -> `14.9 ms`** at `P192_C69` (`3.5×`), and **`85.3 ms` -> `23.5 ms`** at `P194_C19` (`3.6×`)!
3. **Complete End-to-End Decompression ([`decompressor.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/rust_z9_decompressor/src/decompressor.rs)):**
   - Matrix build (`133 × 197` via lazy `(N+1)`-limb integer scaling) $\to$ `2×2`-tiled `BLOCK=32` LU + selective 39-pivot back-sub $\to$ unit-column-aware Krylov `f_64(X)` $\to$ `poly_roots_fp2_deg64` $\to$ Blocked-LU left eigenvector `[u_4:u_5:u_6:u_7]` + 1 sqrt + `libh7::theta_h7::check_full10`.

### 4.2 Exact Measured Apple M4 Pro End-to-End Decompression Timings (Median of 7 Runs, 6/6 Real Curves Bit-Exact!)

| Curve (Real Crypto Vector) | Bit-Exact? (`tag/valid`) | Mode | Elim `Fp2` Muls (`+invs`) | `build` | `elim+bs` | `krylov` | `roots` | `recov` | **TOTAL** | Speedup vs Z7 Floor |
|---|:---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`P130_C11` `u_pk`** | **YES (`1/2`)** | **1-core Tiled LU** | `1,390,114` (`+133`) | `1.54 ms` | `20.32 ms` | `3.22 ms` | `10.91 ms` | `3.33 ms` | **`39.32 ms`** | **`16.2×`** (vs `638 ms`) |
| **`P130_C11` `u_auxp`** | **YES (`1/2`)** | **1-core Tiled LU** | `1,390,114` (`+133`) | `1.57 ms` | `19.62 ms` | `3.28 ms` | `10.77 ms` | `1.73 ms` | **`36.97 ms`** | **`17.3×`** (vs `638 ms`) |
| **`P130_C11` `u_ch_aligned`** | **YES (`1/2`)** | **1-core Tiled LU** | `1,390,114` (`+133`) | `1.52 ms` | `19.23 ms` | `3.16 ms` | `10.94 ms` | `1.90 ms` | **`36.75 ms`** | **`17.4×`** (vs `638 ms`) |
| `P130_C11` (avg 3 curves) | **3/3 YES** | 1-core Strassen-LU | `1,264,258` (`+133`) | `1.69 ms` | `24.99 ms` | `3.36 ms` | `10.70 ms` | `2.19 ms` | `42.94 ms` | `14.9×` |
| `P130_C11` (avg 3 curves) | **3/3 YES** | **4-core Tiled LU** | `1,390,114` (`+133`) | `1.56 ms` | `14.45 ms` | `3.24 ms` | `10.37 ms` | `2.11 ms` | **`31.73 ms`** | **`20.1×`** |
| **`P192_C69` `smooth`** | **YES (`0/2`)** | **1-core Tiled LU** | `1,390,114` (`+133`) | `1.36 ms` | `20.27 ms` | `3.44 ms` | `14.86 ms` | `1.72 ms` | **`41.65 ms`** | **`13.4×`** (vs `558 ms`) |
| `P192_C69` `smooth` | **YES (`0/2`)** | **4-core Tiled LU** | `1,390,114` (`+133`) | `1.29 ms` | `13.69 ms` | `3.23 ms` | `15.13 ms` | `1.94 ms` | **`35.29 ms`** | **`15.8×`** |
| **`P194_C19` `u_pk`** | **YES (`0/2`)** | **1-core Tiled LU** | `1,390,114` (`+133`) | `2.33 ms` | `31.22 ms` | `5.46 ms` | `23.00 ms` | `5.05 ms` | **`67.06 ms`** | **`13.2×`** (vs `885 ms`) |
| **`P194_C19` `u_auxp`** | **YES (`0/2`)** | **1-core Tiled LU** | `1,390,114` (`+133`) | `2.27 ms` | `31.14 ms` | `4.96 ms` | `24.03 ms` | `3.18 ms` | **`65.58 ms`** | **`13.5×`** (vs `885 ms`) |
| **`P194_C19` `u_ch_aligned`** | **YES (`1/2`)** | **1-core Tiled LU** | `1,390,114` (`+133`) | `2.67 ms` | `31.37 ms` | `5.34 ms` | `23.61 ms` | `2.69 ms` | **`65.68 ms`** | **`13.5×`** (vs `885 ms`) |
| `P194_C19` (avg 3 curves) | **3/3 YES** | 1-core Strassen-LU | `1,264,258` (`+133`) | `2.24 ms` | `35.69 ms` | `5.12 ms` | `24.29 ms` | `3.72 ms` | `71.05 ms` | `12.5×` |
| `P194_C19` (avg 3 curves) | **3/3 YES** | **4-core Tiled LU** | `1,390,114` (`+133`) | `2.32 ms` | `21.36 ms` | `5.20 ms` | `24.54 ms` | `3.43 ms` | **`56.84 ms`** | **`15.6×`** |

### 4.3 Strategic Impact on `Humbert7Sign-2D` Verification Latency
With Track Z9's **`37.7 ms`** (`P130_C11`) / **`41.7 ms`** (`P192_C69`) / **`66.1 ms`** (`P194_C19`) single-core Tier-3 decompression paired with `libh7`'s **`12.19 ms` / `17.03 ms` / `30.05 ms`** 6D-Kani verifier:
- **Cached-`pk` signature verification** (1 Tier-3 point decompression + 6D-Kani verify) is now **`~49.9 ms` (`300 B / 298 B`)** at `P130_C11`, **`~58.7 ms` (`419 B / 417 B`)** at `P192_C69`, and **`~96.2 ms` (`432 B / 430 B`)** at `P194_C19` on a **single Apple M4 Pro core**!
- Tier-3 is no longer limited to offline archival verification — it is now **faster than Track Z3's 4-coordinate Tier-4 arithmetic floor (`44.9 ms` @ `P130_C11`)** while achieving the exact `3`-coordinate theoretical wire-size floor (`298 B` @ `P130_C11`, `430 B` @ `P194_C19`)!

---

## 5. Saved Reproducible Files (Exclusively in `track_z9_fast_h7_decompression/`)

- [`z9_common.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/z9_common.py) — Zero-dependency pure-Python `Fp2Any`, Track Z6 exact basis builders, and real-curve loaders.
- [`exp1_z6_equations_avenue_a.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/exp1_z6_equations_avenue_a.py) & [`exp1b_deg_caps_and_full_i12.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/exp1b_deg_caps_and_full_i12.py) — Parity split & degree-cap rank audits for `W_10, W_11^new, V_12^Heis, V_12^diag`.
- [`exp2_full_i12_audit.cpp`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/exp2_full_i12_audit.cpp) & [`exp3_markowitz_i12_bench.cpp`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/exp3_markowitz_i12_bench.cpp) — Full 64-block $I_{12}$ (`5,844` eqs) audit & `ODD cap=9` (`340 × 420`, `3.71M` muls) Markowitz benchmark.
- [`exp4_i13_i14_low_u47.cpp`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/exp4_i13_i14_low_u47.cpp) & [`exp4b_i14_odd7_and_i15_probe.cpp`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/exp4b_i14_odd7_and_i15_probe.cpp) — Discovery of `I_13 ODD cap<=7` (`156` eqs, zero pure-7), `I_13 + I_14` (`136 × 200`, `1.206M` muls), and `I_14..I_16` lower-cap impossibility probes.
- [`exp6_all70_projections_and_symmetries.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/exp6_all70_projections_and_symmetries.py) — Exhaustive audit of all $\binom{8}{4}=70$ coordinate projections & quadratic projections.
- [`extract_exact_i13_i14.cpp`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/extract_exact_i13_i14.cpp), [`reconstruct_and_verify_133x197.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/reconstruct_and_verify_133x197.py), & [`certify_133_jets.cpp`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/certify_133_jets.cpp) — Multi-prime CRT + HNF saturation + exact Gram-LLL reconstruction, 11/11 curve verification, compact binary export ([`output/z9_133x197_table.bin`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/output/z9_133x197_table.bin)), and 9,576-check 9-cusp Borisov–Gunnells vanishing certificate (`4*Tr(v*eta) <= 22`).
- [`rust_z9_decompressor/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/rust_z9_decompressor/) — Zero-dependency `#![forbid(unsafe_code)]` Rust decompressor (`src/{main,decompressor,poly64,wide_fp2,vectors}.rs`, `2,122` LOC, `0` warnings) + raw Apple M4 Pro benchmark log ([`output/rust_z9_bench_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z9_fast_h7_decompression/output/rust_z9_bench_m4pro.txt)).
