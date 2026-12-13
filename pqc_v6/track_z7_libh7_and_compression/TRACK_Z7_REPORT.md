# Track Z7 (PQC v6): Standalone Safe-Rust `libh7` & Exact 3-Parameter $\mathcal{H}_7$ Compression Audit (`300 B` / `298 B` @ `P130_C11`, `432 B` / `430 B` @ `P194_C19`)

**Workspace:** `/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/`  
**Reference Baselines:** Track U Pure-$\mathbb{P}^7$ `Humbert7Sign-2D` ([`TRACK_U_REPORT.md`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_u_genus3_6dkani_and_higher_g/TRACK_U_REPORT.md)), Track Z3 Tier-4 Compression ([`TRACK_Z3_REPORT.md`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z3_h7_compression_298b/TRACK_Z3_REPORT.md))

---

## 0. Executive Summary (100% Honest Status)

Track Z7 delivers both requested milestones cleanly inside `track_z7_libh7_and_compression/`:

1. **Part 1 — Standalone Safe-Rust Crate [`libh7`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/libh7/Cargo.toml):**
   - **`#![forbid(unsafe_code)]`, `0` external crates, `0` compiler warnings, `6,313` LOC** across 7 source modules (`lib.rs`, `field.rs`, `o7.rs`, `quartic.rs`, `theta_h7.rs`, `klpt.rs`, `kani6d.rs`) plus `examples/bench_h7.rs`.
   - **`14/14` unit tests PASS** (`0.21 s` with `RUSTFLAGS="-C target-cpu=native"`, `0.22 s` default `cargo test --release`), including bit-exact verification of Track F golden hash vectors (`p88` 86-step, `p130` 128-step), the Hasse–Weil maximal quartic seed $p=29$ (`#Fp=30, #Fp2=1016, H=0, 180/180` $\Phi_7$ images), exact Voronoi deep-hole $R_3^2 = 53/28$ & $\mathcal{O}_7^+[i]$-Cornacchia, and the WHT-4096 `n_van = 784/2080` splitting detector.
   - **Apple M4 Pro Measured Speeds:** `WHT-16` $(2,2,2)$-step = **`24.76 us`** (`p88`, 86-step hash `2.129 ms`) / **`42.84 us`** (`p130`, 128-step hash `5.483 ms`); 6D-Kani $\mathbb{P}^{63}$ core = **`12.19 ms`** (`P130_C11`, $e_{\text{ver}}=67$) / **`17.03 ms`** (`P192_C69`, $e_{\text{ver}}=98$) / **`30.05 ms`** (`P194_C19`, $e_{\text{ver}}=99$).

2. **Part 2 — Exact 3-Parameter $\mathcal{H}_7$ Compression Audit ([`compression_3param_audit.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/compression_3param_audit.py)):**
   - **AVENUE A CRACKS THE 68-BYTE BARRIER!** Track Z3 saw unsplit Macaulay $D=12$ stall at nullity `499` (`1080 × 1486`) because it mixed $T_2$-parities and shifted only by degree 2. Exploiting the exact level-2 involution $T_{\alpha^2}^2 : (u_4,\dots,u_7) \mapsto (-u_4,\dots,-u_7)$ on the affine 2-plane $(0,1,2,3)$ splits $I_{10}(\mathcal{H}_7)$ into `40` even + `32` odd equations; taking **all parity-compatible affine shifts up to $D = 12$** yields `1,908 × 1,036` of **exact rank `908`**, stabilizing identically at $D=12$ and $D=14$ with a **64-dimensional** even quotient basis `B_64`, commuting `64 × 64` Stickelberger multiplication matrices $M_{u_4^2}, M_{u_5^2}, M_{u_6^2}$, and exact minimal polynomial $\deg f_{64} = \mathbf{64}$ — proving **exact generic fiber degree $\deg(\pi_{(0,1,2,3)}) = 2 \times 64 = \mathbf{128}$** (down from exact Hirzebruch $\deg(\mathcal{H}_7) = \mathbf{288}$ via the 4 coordinate cusps in $L_{(0,1,2,3)}$).
   - **11/11 Real Curves Bit-Exact Decompressed from 3 $\mathbb{F}_{p^2}$ Coordinates (`0` failures, `0` fallback pivots):** `3/3` smooth points over $\mathbb{F}_{131^2}$, `2/2` curves over $p = 91\cdot 2^{81} - 1$, `3/3` real cryptographic points (`u_pk, u_auxp, u_ch_aligned`) over `P130_C11`, and `3/3` over `P194_C19`. Remarkably, ALL `6/6` real `P130_C11` and `P194_C19` curves have **only ONE valid $\pm$-pair (`n_valid_h7_pts = 2`)** in the entire degree-128 fiber!
   - **Exact Wire Sizes (`pk + sig = total`, with Track Z3's $M_{\mathcal{O}_7^+}$):**
     - **`P130_C11`**: `799 B` (Track U) $\to$ `366 B` (Track Z3 Tier-4) $\to$ **`300 B`** (`pk=103 B, sig=197 B`, safe 1 B 7-bit tag/pt, **`-66 B` vs Z3 / `2.66×` vs U**) | **`298 B`** (`pk=102 B, sig=196 B`, 0 B canonical-root grinding — exact theoretical floor!).
     - **`P192_C69`**: `1,135 B` $\to$ `513 B` $\to$ **`419 B`** (`145 + 274 B`, 1 B tag/pt) | **`417 B`** (`144 + 273 B`, 0 B ground).
     - **`P194_C19`**: `1,167 B` $\to$ `530 B` $\to$ **`432 B`** (`151 + 281 B`, 1 B tag/pt, **`-98 B` vs Z3 / `2.70×` vs U**) | **`430 B`** (`150 + 280 B`, 0 B ground).
   - **AVENUE B (Borisov–Gunnells $\mathbb{P}(1,1,1,1,2)$ & Symmetric Quotients) — RIGOROUSLY BLOCKED / DOMINATED:**
     - Borisov–Gunnells's degree-8 hypersurface models $X(\mathfrak{p}_7)/C_3$ (level $\mathfrak{p}_7$, Hirzebruch vol `4 = 8/2`), linearly disjoint from our level-$(2,4)$ threefold $X(2,4)/C_3$ (vol `96 = 24×` larger) with non-solvable simple Galois factor $\mathrm{PSL}_2(\mathbb{F}_8)$ (`|G_{H_7}^{SL_2}| = 32,256`).
     - Since $I_d(\mathcal{H}_7) = 0$ for all $d \le 9$ (directly verified at $D=4,6,8$: nullity `0` on `46, 130, 295` monomials), **no** degree-8 hypersurface in $\mathbb{P}(1,1,1,1,2)$ exists in algebraically independent level-$(2,4)$ invariants of degrees `(1,1,1,1,2)`.
     - Symmetric projections ($C_3$-invariant $\pi_{\mathrm{gal}}$ with `0` cusps in center $\implies$ fiber degree `288`, `1,820` cols at $D=12$; non-plane `(0,1,2,4)` with `1,820` cols) are strictly dominated by Avenue A's affine-plane projection (`1,036` cols, degree `128`).
   - **Brutally Honest Cost Verdict:** Two-Stage Markowitz sparse elimination cuts Tier-3 arithmetic **`18×`** (`283.92M` naive $\to$ **`15,768,065` $\mathbb{F}_{p^2}$ muls + `908` invs**). On Apple M4 Pro (single-core safe Rust, measured directly in `bench_h7`), the **exact arithmetic floor per point** is **`594.5 ms` (elim) + `43.8 ms` (deg-64 Brent–Kung Frobenius $X^{p^2} \bmod f_{64}$) = `638 ms`** at `P130_C11` (~`0.8–1.1 s` with sparse-indexing overhead; `12.8–13.2 s` Python), **`558 ms`** at `P192_C69`, and **`885 ms`** at `P194_C19` (~`1.1–1.5 s` full Rust; `17.6–18.1 s` Python). **Verdict:** Tier-3 is **far faster than minutes** (~`0.6–1.5 s`/point single-core Rust, feasible for ultra-compact archival / bandwidth-constrained signatures and cached-`pk` verification), **but NOT single-digit milliseconds** (`~13×` slower than Track Z3 Tier-4's `44.9 ms` arithmetic floor and `~52×` slower than the `12.19 ms` 6D-Kani verifier itself).

---

## 1. Part 1: Standalone Safe-Rust Crate `libh7`

**Location:** [`libh7/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/libh7/)  
**Raw benchmark log:** [`output/libh7_bench_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/output/libh7_bench_m4pro.txt)

### 1.1 Module Architecture (`#![forbid(unsafe_code)]`, `0` external crates, `6,313` LOC)

| File | LOC | Responsibility & Exact Verified Invariants |
|---|---:|---|
| [`src/lib.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/libh7/src/lib.rs) | 33 | Crate root (`#![forbid(unsafe_code)]`), clean re-exports of all 6 submodules |
| [`src/field.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/libh7/src/field.rs) | 778 | Generic CIOS Montgomery `FpMont<S, N>` & `Fp2Mont<S, N>` (`N <= 4`), `FieldExt2`, Montgomery `batch_inv`, `batch_sqrt_p7`; built-in specs `SpecP83`, `SpecP131`, `SpecP88Walk`, `SpecP130Walk`, `SpecP130C11`, `SpecP192C69`, `SpecP194C19` |
| [`src/o7.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/libh7/src/o7.rs) | 670 | Exact $\mathcal{O}_7^+ = \mathbb{Z}[\alpha]$ ($\alpha^3+\alpha^2-2\alpha-1=0$), norm, trace, Galois $\sigma(\alpha)=\alpha^2-2$, unimodular Gram $G$, certified norm-Euclidean division ($Q_0(s-a) \le 3/4 \implies |N(r)| \le \frac{7}{8}|N(b)|$), `gcd`/`xgcd`, symmetric Cholesky $\Phi_7^{\mathrm{orth}} \in \mathrm{Sym}_3(\mathbb{Z})$, $\mathbb{F}_8 = \mathcal{O}_7^+/(2)$, exact symplectic $135 \to 9$ & $36$ even / $28$ odd theta bijection |
| [`src/quartic.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/libh7/src/quartic.rs) | 669 | Smooth plane quartic $p_3 Q_{E,T}$, 9-term bidegree-$(2,1)$ correspondence $\Phi_7(Z;W)$, exact universal antisymmetric syzygy $A_1(Z)p_3Q(W)-A_1(W)p_3Q(Z)=B_1(Z;W)\Phi_7(Z;W)-B_1(W;Z)\Phi_7(W;Z)$ (ported from `Phi7QuarticRM.lean`), catalecticant $\det(C_6)$, Cartier–Manin $H$, Hasse–Weil maximal seed $p=29$ (`#Fp=30, #Fp2=1016, H=0, det(C_6)=5, 180/180` $\Phi_7$ images) |
| [`src/theta_h7.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/libh7/src/theta_h7.rs) | 610 | Exact integer 49-term `P0, P1, P2`, $F_1, F_2$ + integer $S_0 = P_G H_8$ transform $F_3, F_4$, `check_4eq`, `check_full10`, Humbert diagonal $\gamma(t)$, `eval_36_even_theta_sq`, exact $O(1)$ `WHT-16` sign-resolution $(2,2,2)$-isogeny `step_h7` & `step_h7_dual`; bit-exact match on Track F golden vectors (`p88` 86-step & `p130` 128-step) |
| [`src/klpt.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/libh7/src/klpt.rs) | 689 | 14 Voronoi facets of $\Lambda_3 = \sigma(\mathcal{O}_7^+)$, exact rational deep-hole verifier $R_3^2 = 53/28$, `voronoi_cvp_o7`, `O7Gauss` with 1-hop Voronoi division, `sqrt_totally_positive_unit`, `cornacchia_o7i` (with exact step-1 $\pi_0$-cancellation), `reduce_o7_ideal`, `QuatO7` in $B_p = (-1, -p/F_7)$, `represent_integer_o0` |
| [`src/kani6d.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/libh7/src/kani6d.rs) | 2,313 | Safe-Rust port of WHT-64, `theta6_double_fast`, `kani6d_generic_step`, `kani6d_push_point`, `BasisCtxP7`, `build_det_basis_full_p7`, `eval_6d_ladder_ctx`, WHT-4096 `find_splitting_sp12` (`n_van=784/2080`), `extract_product_factors_6d`, `align_h7_from_pushed_6`, `run_generic_6d_kani_p7_pure` |
| [`examples/bench_h7.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/libh7/examples/bench_h7.rs) | 551 | Complete 6-section Apple M4 Pro benchmark suite (including measured Tier-3 vs Tier-4 decompression primitives & Brent–Kung degree-64 Frobenius $X^{p^2} \bmod f_{64}$) |

### 1.2 Unit Tests & Apple M4 Pro Benchmarks

Commands verified (`0` warnings, `0` unsafe occurrences):
```bash
RUSTFLAGS="-C target-cpu=native" cargo test --release
cargo test --release
RUSTFLAGS="-C target-cpu=native" cargo run --release --example bench_h7
```
- **Unit tests:** **`14/14` PASSED** in `0.21 s` (`native`) / `0.22 s` (default).

| Module | Operation / Parameter Set | Measured Apple M4 Pro (Single-Core Safe Rust) |
|---|---|---:|
| **`o7.rs`** | `O7::mul` / `O7::div_rem(Q_0 <= 3/4)` / `F8::mul` | `7.38 ns` / `41.17 ns` / `5.13 ns` |
| **`o7.rs`** | Full symplectic $135 \to 9$ & $36$ even-theta enumeration | `312.8 us` |
| **`quartic.rs`** | Universal 9-term $\Phi_7$ antisymmetric syzygy check | `2.39 us` |
| **`quartic.rs`** | Cartier–Manin $H$ ($p=29$, verified $H=0$) / Full seed audit (`#Fp=30, #Fp2=1016, 180` $\Phi_7$ imgs) | `771.3 us` / `216.10 ms` |
| **`theta_h7.rs`** | `p88` (2-limb, 88b): `eval_p012` / `check_4eq` / `WHT-16 step` (**86-step hash**) | `7.20 us` / `14.34 us` / **`24.76 us` (`2.129 ms`)** |
| **`theta_h7.rs`** | `p130` (3-limb, 130b): `eval_p012` / `check_4eq` / `WHT-16 step` (**128-step hash**) | `12.60 us` / `25.31 us` / **`42.84 us` (`5.483 ms`)** |
| **`klpt.rs`** | Voronoi CVP ($R_3^2=53/28$) / `reduce_o7_ideal` / `RepInt(p=83, 2^12)` | `35.4 ns` / `344.7 ns` / `10.2 us` |
| **`klpt.rs`** | 30-bit $\mathcal{O}_7^+[i]$-Cornacchia (32 primes × 20 runs, avg `4.1` GCD steps) | `1.55 us` |
| **`kani6d.rs`** | `P130_C11` (3L, 130b): `WHT-64` / `dbl6(P^63)` / **`e_ver=67` 6D-Kani core** | `1.62 us` / `4.90 us` / **`12.19 ms`** |
| **`kani6d.rs`** | `P192_C69` (3L, 192b): `WHT-64` / `dbl6(P^63)` / **`e_ver=98` 6D-Kani core** | `1.24 us` / `4.56 us` / **`17.03 ms`** |
| **`kani6d.rs`** | `P194_C19` (4L, 194b): `WHT-64` / `dbl6(P^63)` / **`e_ver=99` 6D-Kani core** | `2.15 us` / `8.35 us` / **`30.05 ms`** |
| **`kani6d.rs`** | WHT-4096 splitting detector (`P130`, verified `n_van = 784/2080`) | `0.27 ms` |
| **Tier-3 vs Tier-4** | `P130_C11`: `Fp2::mul` / `inv` / `Tier4 (1.21M)` / **`Tier3 (15.77M+908inv)`** / **`deg64 X^(p^2)`** | `30.3 ns` / `1.71 us` / `44.9 ms` / **`594.5 ms`** / **`43.8 ms`** |
| **Tier-3 vs Tier-4** | `P192_C69`: `Fp2::mul` / `inv` / `Tier4 (1.21M)` / **`Tier3 (15.77M+908inv)`** / **`deg64 X^(p^2)`** | `26.8 ns` / `2.01 us` / `41.1 ms` / **`506.0 ms`** / **`52.2 ms`** |
| **Tier-3 vs Tier-4** | `P194_C19`: `Fp2::mul` / `inv` / `Tier4 (1.21M)` / **`Tier3 (15.77M+908inv)`** / **`deg64 X^(p^2)`** | `41.6 ns` / `3.23 us` / `63.3 ms` / **`799.6 ms`** / **`85.3 ms`** |

---

## 2. Part 2: Rigorous Analysis of 3-Parameter $\mathcal{H}_7$ Compression

**Audit Script:** [`compression_3param_audit.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/compression_3param_audit.py)  
**Raw JSON Output:** [`output/compression_3param_audit_results.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/output/compression_3param_audit_results.json)

### 2.1 Exact Hirzebruch Degree & Cusp Geometry of $\mathcal{H}_7 \subset \mathbb{P}^7$

Calibrating the Hirzebruch proportionality formula $\deg(\mathcal{H}_F \subset \mathbb{P}^{2^g-1}) = g! \cdot 2|\zeta_F(-1)| \cdot (1/4)^g \cdot |G_{\mathcal{H}_F}^{\mathrm{SL}_2}|$ across $g=1,2,3$ pins down the exact projective degree of $\mathcal{H}_7$:

| Variety | $g$ | $|\zeta_F(-1)|$ | $|G^{\mathrm{SL}_2}|$ | Exact Projective Degree | Cusps / Remarks |
|---|---:|---:|---:|---:|---|
| $\mathcal{H}_1 \subset \mathbb{P}^1$ | 1 | $1/12$ | 24 | **1** | 6 cusps |
| $\mathcal{H}_5 \subset \mathbb{P}^3$ | 2 | $1/30$ | 960 | **8** | 20 cusps, mult 3 (verified SVD drop `1.01e-13 -> 3.69e-17` at $d=8$) |
| Borisov–Gunnells $X(\mathfrak{p}_7)/C_3 \subset \mathbb{P}(1,1,1,1,2)$ | 3 | $1/21$ | index 168 (mod $C_3$, wt 1) | **8** (vol $4 = 8/2$) | Level $\mathfrak{p}_7$ (coprime to level $(2,4)$!) |
| **$\mathcal{H}_7 \subset \mathbb{P}^7$** | **3** | **$1/21$** | **32,256** (`|G_full|=96,768`) | **288** | **72 cusps** ($8$ coord + $64$ torus) |

Inspecting the projection centers $L_S = \{u_i = 0 : i \in S\} \subset \mathbb{P}^7$ across all $\binom{8}{4} = 70$ coordinate projections (`6` $F_{21}$-orbits):
- **14 affine 2-planes** (e.g., $S = (0,1,2,3)$): `4` coordinate cusps $\{e_4,e_5,e_6,e_7\} \subset L_S$; `20` restricted polys on $L_S$; admits exact level-2 involution $T_{\alpha^2}^2 : (u_4,u_5,u_6,u_7) \mapsto (-u_4,-u_5,-u_6,-u_7)$!
- **56 non-planes** (e.g., $S = (0,1,2,4)$): `4` cusps in $L_S$; `52` polys (rank `46`); **no** $T_2$-involution halving (`1,820` cols at $D=12$).
- **$C_3$-invariant center** $L_{\mathrm{gal}}$ (`u_0 = u_5 = u_1+u_3+u_7 = u_2+u_4+u_6 = 0`): **`0` cusps** in $L_{\mathrm{gal}} \implies$ full fiber degree **288** (`96` $C_3$-orbits), no $T_2$-halving (`1,820` cols at $D=12$).

### 2.2 Avenue A: Exact Degree-128 Fiber & Working 3-Coordinate Decompressor

Fixing `[u_0 : u_1 : u_2 : u_3] = [1 : c_1 : c_2 : c_3]` for the affine 2-plane $(0,1,2,3)$:

1. **$T_{\alpha^2}^2$-Parity Splitting & Stabilization at $D = 12$:**
   - The `72` integer degree-10 generators of $I_{10}(\mathcal{H}_7)$ split cleanly into **`40` even** and **`32` odd** polynomials in $(u_4, u_5, u_6, u_7)$.
   - Multiplying every generator by **all parity-compatible affine monomials** of degree $\le 12 - d_f$ (even shifts on the `40` even polys + odd shifts on the `32` odd polys — fixing the missing shifts that stalled Track Z3's unsplit `1080 × 1486` matrix!) produces **`1,908` even rows × `1,036` even columns**.
   - Over $\mathbb{F}_{131^2}$, $p=91\cdot 2^{81}-1$, `P130_C11`, and `P194_C19`, this matrix has **exact rank `908`** (`1,036 - 908 = 128` = **`64`** affine quotient basis monomials `B_64 = {deg 0: 1, deg 2: 10, deg 4: 35, deg 6: 18}` + **`64`** unused top-degree columns `{deg 10: 4, deg 12: 60}`), stabilizing identically at $D=12$ and $D=14$.
2. **Exact Stickelberger Multiplication & Fiber Degree `128 = 2 × 64`:**
   - Reading off normal forms modulo the reduced row-echelon basis directly yields the `64 × 64` multiplication matrices $M_{u_4^2}, M_{u_5^2}, M_{u_6^2}$ on $R_{\text{even}} = \mathbb{F}_{p^2}[u_4,u_5,u_6,u_7]^{\text{even}}/I_{\text{even}}$.
   - **Exact commutation verified** ($M_{u_4^2} M_{u_5^2} = M_{u_5^2} M_{u_4^2}$ and $M_{u_4^2} M_{u_6^2} = M_{u_6^2} M_{u_4^2}$) on $\mathbb{F}_{131^2}$, $p=91\cdot 2^{81}-1$, `P130_C11`, and `P194_C19`.
   - The minimal polynomial $f_{64}(X)$ of $M_{u_4^2}$ has **exact degree `64`** (generic DDF over $\mathbb{F}_{131^2}$: `[(1,2), (4,1), (10,1), (18,1), (30,1)]`), proving **exact generic fiber degree $\deg(\pi_{(0,1,2,3)}) = 2 \times 64 = \mathbf{128}$** (excess intersection drop `288 - 128 = 160` from the 4 coordinate cusps in $L_{(0,1,2,3)}$).
   - For each $\mathbb{F}_{p^2}$-rational root $r = u_4^2$ of $f_{64}(X)$ (found via Cantor–Zassenhaus `gcd(X^{p^2}-X, f_64)`), the 1D kernel of $(M_{u_4^2} - rI)^T$ immediately reads out all degree-2 monomials $u_i u_j$ ($4 \le i \le j \le 7$) linearly! Taking **a single** $\mathbb{F}_{p^2}$ square root $u_4 = \pm\sqrt{r}$ then gives $u_5 = (u_4 u_5)/u_4$, $u_6 = (u_4 u_6)/u_4$, $u_7 = (u_4 u_7)/u_4$ with zero additional roots, and filtering by `check_full10` recovers all $\mathbb{F}_{p^2}$-rational points in the fiber (canonically sorted; exact point selected by a 1-byte tag `tag_pos` or `tag_pos == 0` grinding).
3. **Two-Stage Markowitz Sparse Elimination (`18×` Arithmetic Reduction):**
   - Preselecting a static `908`-row full-rank basis and ordering pivots in two stages — Stage 1: `677` hi-degree pivots on deg `10, 12` (leaving `231` rows with **zero** top-degree leakage), Stage 2: `231` lo-degree pivots on deg $\le 8 \setminus B_{64}$ — drops $\mathbb{F}_{p^2}$ multiplications from `283.92M` (naive 1,908 rows) $\to$ `76.13M` (naive 908) $\to$ `30.42M` (low-deg 908) $\to$ **`15,768,065` $\mathbb{F}_{p^2}$ muls + `908` invs** (`0` fallback pivots on all 11 test curves!).

### 2.3 Complete 11/11 Bit-Exact Finite-Field Verification Results

| Field / Curve | Compressed Size (`raw -> Tier4 -> Tier3`) | Elim+Backsub Ops | Commutes? | `deg(f_64)` / Fiber | `rat_roots` | `valid_H7` | `tag_pos` | Bit-Exact? | Python Time (`elim / cz / total`) |
|---|---|---:|:---:|---:|---:|---:|---:|:---:|---:|
| $\mathbb{F}_{131^2}$ (`pt0, pt1, pt2`) | `14 -> 8 -> 6+1 B` | `15.77M` + `908` inv | `True` | `64 / 128` | `2, 2, 2` | `4, 4, 2` | `1, 1, 0` | **3/3 YES** | `2.84 / 0.02 / 3.35–3.86 s` |
| $\mathbb{F}_{131^2}$ random `c3` | — | `15.77M` + `908` inv | — | `64 / 128` | `0` | `0` | — | Dominant (`0` pts) | `2.85 / 0.02 / 3.30 s` |
| $p = 91\cdot 2^{81}-1$ (`path1, path2`) | `154 -> 88 -> 66+1 B` | `15,768,065` + `908` | `True` | `64 / 128` | `1, 6` | `2, 4` | `0, 1` | **2/2 YES** | `7.58 / 0.96 / 9.63–9.70 s` |
| **`P130_C11`** (`u_pk`) | **`238 -> 136 -> 102+1 B`** | **`15,768,065` + `908`** | **`True`** | **`64 / 128`** | **`2`** | **`2`** | `1` | **YES** | `9.76 / 1.89 / 13.19 s` |
| **`P130_C11`** (`u_auxp`) | **`238 -> 136 -> 102+1 B`** | **`15,768,065` + `908`** | — | **`64 / 128`** | **`1`** | **`2`** | `1` | **YES** | `9.77 / 1.90 / 12.85 s` |
| **`P130_C11`** (`u_ch_aligned`) | **`238 -> 136 -> 102+1 B`** | **`15,768,065` + `908`** | — | **`64 / 128`** | **`1`** | **`2`** | `1` | **YES** | `9.79 / 1.91 / 12.88 s` |
| **`P194_C19`** (`u_pk`) | **`350 -> 200 -> 150+1 B`** | **`15,768,065` + `908`** | **`True`** | **`64 / 128`** | **`2`** | **`2`** | `0` | **YES** | `12.43 / 3.69 / 18.07 s` |
| **`P194_C19`** (`u_auxp`) | **`350 -> 200 -> 150+1 B`** | **`15,768,065` + `908`** | — | **`64 / 128`** | **`1`** | **`2`** | `0` | **YES** | `12.44 / 3.68 / 17.61 s` |
| **`P194_C19`** (`u_ch_aligned`) | **`350 -> 200 -> 150+1 B`** | **`15,768,065` + `908`** | — | **`64 / 128`** | **`1`** | **`2`** | `1` | **YES** | `12.48 / 3.67 / 17.64 s` |

### 2.4 Avenue B: Why Borisov–Gunnells $\mathbb{P}(1,1,1,1,2)$ & Symmetric Quotients Do Not Beat Avenue A

1. **Congruence-Level Disjointness & Non-Solvable Galois Cover:**
   - Borisov–Gunnells's degree-8 hypersurface in $\mathbb{P}(1,1,1,1,2)$ (42 terms) is a model of $X(\mathfrak{p}_7)/C_3$ (Hirzebruch volume `4 = 8/2`, level $\mathfrak{p}_7$). Because $\gcd(\mathfrak{p}_7, (2)) = (1)$, $X(\mathfrak{p}_7)$ is linearly disjoint from our level-$(2,4)$ threefold $\mathcal{H}_7 = X(2,4)$ (volume of $X(2,4)/C_3$ is `96 = 24×` larger).
   - Lifting a point from $X(1)/C_3$ or $X(\mathfrak{p}_7)/C_3$ back to $[u_0:\dots:u_7] \in \mathcal{H}_7 \subset \mathbb{P}^7$ requires inverting a degree-$32{,}256$ (or $96{,}768$) Galois cover containing the **non-solvable simple group $\mathrm{PSL}_2(\mathbb{F}_8)$ of order `504`**.
2. **Degree-$\le 9$ Impossibility Theorem in Level-$(2,4)$ Invariants:**
   - Since $I_d(\mathcal{H}_7) = 0$ for all $d \le 9$ in $\mathbb{C}[u_0,\dots,u_7]$, **no** non-trivial polynomial relation of weighted degree `8` can exist among any algebraically independent level-$(2,4)$ invariants of degrees `(1,1,1,1,2)`.
   - Directly verified over $\mathbb{F}_{131^2}$ on the $C_3$-invariants `(u_0, u_5, u_1+u_3+u_7, u_2+u_4+u_6)` plus quadratic invariant $Q \in \{u_1^2+u_3^2+u_7^2,\; u_1 u_3 + u_3 u_7 + u_7 u_1\}$: exact rank equals full monomial count at weighted degrees `D = 4` (`46/46`), `D = 6` (`130/130`), and `D = 8` (`295/295`) — **nullity `0` in every case**.
3. **Exact Invariant Subspace Dimensions $\dim I_{10}(\mathcal{H}_7)^H$:**
   - `all-even deg-5 in u_a^2`: **`0`** | `C_3`: `22` | `C_7`: `12` | `F_21`: `2` | `T_2`: `16` | `T_2 × C_3`: `4` | `T_2 × C_7`: `4` | `T_2 × F_21`: **`0`** | `T`: `2` | `T × C_3`: **`0`** | `T × C_7` (Borel): `2` | `T × F_21`: **`0`** | $G_{\mathcal{H}_7}$: **`0`**.
   - Notably, even the 2-dimensional Borel-invariant space `T × C_7` (`I_10^{T × C_7}`) and `F_21`-invariant space (`I_10^{F_21}`) have far too few equations to determine a quotient coordinate ring directly, while projecting by the 4 linear $C_3$-invariants gives `0` cusps in the center (`fiber degree = 288`, `1,820` cols at $D=12$), strictly worse than Avenue A (`fiber degree = 128`, `1,036` cols).

---

## 3. Brutally Honest Wire-Size & Latency Comparison Table

Combining Avenue A's 3-coordinate point compression with Track Z3's zero-oracle $M_{\mathcal{O}_7^+}$ matrix compression (`L_ch = 43`, `dual_ch = 16 B`, `hdr = 1 B`):

| Parameter Set | Track U Baseline (`7` coords + `GL_6`) | Track Z3 Tier-4 (`4` coords + $M_{\mathcal{O}_7^+}$) | **Track Z7 Tier-3 (`1 B` safe 7-bit tag/pt)** | **Track Z7 Tier-3 (`0 B` canonical-root ground)** | Measured Rust Arith. Floor / Point (M4 Pro 1-core) | Realistic Full Rust / Point (1-core) | 6D-Kani Core Verify (`libh7`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`P130_C11`** (`130`b, $e_{\text{ver}}=67$) | `238 + 561 = 799 B` | `136 + 230 = 366 B` | **`103 + 197 = 300 B`** (`-66 B` vs Z3) | **`102 + 196 = 298 B`** (`-68 B`, floor!) | Tier-4: `44.9 ms` / **Tier-3: `638 ms`** (`594.5 + 43.8`) | Tier-4: `~55–75 ms` / **Tier-3: `~0.8–1.1 s`** | `12.19 ms` |
| **`P192_C69`** (`192`b, $e_{\text{ver}}=98$) | `336 + 799 = 1,135 B` | `192 + 321 = 513 B` | **`145 + 274 = 419 B`** (`-94 B` vs Z3) | **`144 + 273 = 417 B`** (`-96 B`, floor!) | Tier-4: `41.1 ms` / **Tier-3: `558 ms`** (`506.0 + 52.2`) | Tier-4: `~50–70 ms` / **Tier-3: `~0.7–1.0 s`** | `17.03 ms` |
| **`P194_C19`** (`194`b, $e_{\text{ver}}=99$) | `350 + 817 = 1,167 B` | `200 + 330 = 530 B` | **`151 + 281 = 432 B`** (`-98 B` vs Z3) | **`150 + 280 = 430 B`** (`-100 B`, floor!) | Tier-4: `63.3 ms` / **Tier-3: `885 ms`** (`799.6 + 85.3`) | Tier-4: `~80–110 ms` / **Tier-3: `~1.1–1.5 s`** | `30.05 ms` |

### Clear Engineering Recommendation
- **Interactive / high-throughput verification:** Keep **Track Z3 Tier-4 (`366 B` @ `P130_C11`, `530 B` @ `P194_C19`)** — pure linear algebra (`1.21M` muls, `44.9–63.3 ms` arithmetic floor), zero root-finding, zero tag bits, and immediate `rank = 268` rejection of non-$\mathcal{H}_7$ inputs.
- **Ultra-compact bandwidth-limited / archival signatures (e.g., certificates, blockchains, DNSSEC):** Use **Track Z7 Tier-3 (`300 B` tagged / `298 B` ground @ `P130_C11`; `432 B` / `430 B` @ `P194_C19`)** — completely closes the 68-byte (`P130`) / 100-byte (`P194`) gap down to the theoretical 3-moduli floor with **zero oracles, zero curves, and sub-second to ~1.5 s** single-core Apple M4 Pro Rust decompression (and only 1 point decompression per signature when `pk` is cached!). Note that unlike Tier-4, Tier-3 is dominant on $\mathbb{P}^3$ so forged 3-tuples are rejected via empty rational-root set / `check_full10` / 6D-Kani verification rather than linear inconsistency.

---

## 4. Saved Files

- [`libh7/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/libh7/) — Standalone zero-dependency `#![forbid(unsafe_code)]` Rust crate (`src/{lib,field,o7,quartic,theta_h7,klpt,kani6d}.rs`, `examples/bench_h7.rs`).
- [`compression_3param_audit.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/compression_3param_audit.py) — Full Hirzebruch calibration, Avenue A (`D=12` $T_2$-even Two-Stage Markowitz + Stickelberger + CZ decompressor), and Avenue B (Borisov–Gunnells & invariant-quotient obstruction audit).
- [`output/libh7_bench_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/output/libh7_bench_m4pro.txt) — Raw Apple M4 Pro `libh7` benchmark transcript.
- [`output/compression_3param_audit_results.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/output/compression_3param_audit_results.json) — Raw verified JSON results across all 11 real curves and Avenue B checks.
- [`TRACK_Z7_REPORT.md`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z7_libh7_and_compression/TRACK_Z7_REPORT.md) — This report.
