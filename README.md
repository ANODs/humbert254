# Real-Multiplication Isogenies on $\mathcal{H}_5$ & $\mathcal{H}_7$: Post-Wesolowski Cryptanalysis, Safe-Rust Signatures & Lean 4.36 Verification

[![Humbert254 CI](https://github.com/ANODs/humbert254/actions/workflows/ci.yml/badge.svg)](https://github.com/ANODs/humbert254/actions/workflows/ci.yml)

**Author:** Timofei Timoshkin (`timoshkin.timofey@gmail.com`)  
**Flagship Paper 1 (Genus-3 $\mathcal{H}_7$, 27 pp v2, ANTS / *Math. Comp.*, ePrint `xxxx/114187`):** [`paper/Genus3_H7_ANTS_Standalone.pdf`](./paper/Genus3_H7_ANTS_Standalone.pdf)  
**Flagship Paper 2 (Post-Wesolowski Scaling & `HumbertSign-2D v3`, 35 pp v2, ePrint `xxxx/114045`):** [`paper/Post_Wesolowski_HigherDim_RM_Paper.pdf`](./paper/Post_Wesolowski_HigherDim_RM_Paper.pdf)  
**Live Browser Post-Quantum WASM Wallet (`wallet/`):** https://anods.github.io/humbert254/wallet/  
**Post-Quantum Comparison & QR Demo (`pqc2027/`):** https://anods.github.io/humbert254/pqc2027/  
**Interactive Laboratory (`site/`):** https://anods.github.io/humbert254/

---

## For Referees & Reviewers (Start Here)

This repository contains exploratory post-quantum cryptography and computational algebraic geometry research developed with AI-assisted formalization and engineering tools. Please evaluate every claim strictly on its **machine-checked algebraic identities, reproducible zero-dependency Rust/Python executables, and explicit cryptanalytic caveats**.

### Quick Verification Entry Points
1. **Strongest Verifiable Pure Mathematics — Genus-3 Cubic RM ($\phi_7$) & Exact Graded Ideal $I_{\le 12}(\mathcal{H}_7) \subset \mathbb{P}^7$:**  
   Read [`paper/Genus3_H7_ANTS_Standalone.pdf`](./paper/Genus3_H7_ANTS_Standalone.pdf) (27 pp v2), [`genus3_highlight/GENUS3_HIGHLIGHT.md`](./genus3_highlight/GENUS3_HIGHLIGHT.md), and [`pqc_v6/track_z6_h7_ideal_deg11_12/TRACK_Z6_REPORT.md`](./pqc_v6/track_z6_h7_ideal_deg11_12/TRACK_Z6_REPORT.md), then run the `< 0.4 s` verifier (`python3 genus3_highlight/verify_genus3_math.py`) and the complete exact-$\mathbb{Z}/\mathbb{Q}$ ideal verifier:
   ```bash
   python3 pqc_v6/track_z6_h7_ideal_deg11_12/verify_h7_ideal_d9_d12.py
   ```
   - **Unconditional graded ideal through degree $11$ & minimum separating degree $12$ (Theorems 4.3–4.4, Borisov–Gunnells `arXiv:1108.1820` boundary bound):** Proves $I_d(\mathcal{H}_7) = 0$ ($0 \le d \le 9$, rank `11,440/11,440`), $I_{10}(\mathcal{H}_7) = I_{10}^{\mathrm{gen}} \cong S^2(\mathbb{Q}(i)^8)\otimes_{\mathbb{Q}} V_2$ ($\dim 72$, rank `19,376/19,448`, cutoff $4\operatorname{Tr}(v\eta) \le 16$), and $I_{11}(\mathcal{H}_7) = (u_0\dots u_7)\cdot I_{10} \oplus W_{11}^{\mathrm{new}}$ ($\dim 576 + 216 = 792$, rank `31,032/31,824`, single $C_3$-invariant seed $H_{11}$, cutoff $4\operatorname{Tr}(v\eta) \le 17$ via $f^2$ of weight $11$), with all `792/792` degree-$11$ forms still vanishing on both $L_{\mathrm{diag}}$ and $L_{\mathrm{coord}}$. In degree $12$ (rank `44,544/50,388` over $\mathbb{F}_{65537},\mathbb{F}_{65521}$, cutoff $4\operatorname{Tr}(v\eta) \le 19$), a single 48-dimensional full-Heisenberg-invariant subspace $V_{12}^{\mathrm{Heis}} \subset I_{12}(\mathcal{H}_7)$ (seed $K_{12}$) simultaneously eliminates **all `252` boundary coordinate lines** ($K_{12}(a,c,0,\dots,0)=a^6 c^6$) and **all `2,304` extraneous $F_{21}$-diagonal lines** ($\gcd = c^4(a-c)^4(2a^2+7ac+7c^2)$, leaving strictly the 2 cusps and 2 Klein-quartic $X(7)$ CM points $[(-7\pm i\sqrt{7})/4:1:\dots:1]$), collapsing exhaustive $\mathbb{P}^7(\mathbb{F}_5)$ (`97,656` points) from `10,296 -> 72` cusps (`100%` extraneous removal).
   - **Quartics, symplectic collapse & bridge:** Explicit cubic RM $\phi_7$ ($x^3+x^2-2x-1=0$) on smooth plane quartics $Q_{E,T}$, $\mathbb{F}_8$-symplectic $135 \to 9$ $(2,2,2)$-isogeny collapse, exhaustive zero-filter classification of all $7$ non-isomorphic superspecial smooth quartic seeds for $p \le 97$ (`verify_qet_exhaustive.py`), and orthogonal Cholesky $\mathcal{O}_7^+$-`IdealToIsogeny` bridge on $E_0^3$.

2. **Post-Wesolowski (`ePrint 2026/1486`) Frobenius-Lattice Theory & Effective $P_g \ge p^{-o(1)}$ Proof:**  
   Read [`paper/Post_Wesolowski_HigherDim_RM_Paper.pdf`](./paper/Post_Wesolowski_HigherDim_RM_Paper.pdf) (35 pp v2), [`SECURITY_ANALYSIS.md`](./SECURITY_ANALYSIS.md), and [`pqc_v5/track_y_frobenius_lattice_distribution/TRACK_Y_REPORT.md`](./pqc_v5/track_y_frobenius_lattice_distribution/TRACK_Y_REPORT.md).
   - **Unconditional effective lower bound $P_g \ge \exp(-O_g(\sqrt{\log p \log\log p})) = p^{-o(1)}$** on split $\mathcal{H}_5$ ($g=2$) and $\mathcal{H}_7$ ($g=3$), combining exact normalized covolume $\Delta_F^{3/2}/2^g$, basis-free $F$-rank-2 concentration ($\lambda_I < g^{3/2}/(2R^2) \Rightarrow \operatorname{rank}_F(B(0,R)\cap L_I) \le 2$), exact `56D` hexagonal Voronoi rebalancing on $\mathcal{O}_7^+$ (with direct 3-line sharpness proof via $\nu = \delta_7 = 7/(2-\alpha)$), exact $\gamma_9 = 2 \Rightarrow \delta_A \le \frac{98}{27} p$, effective polylog tail $K \ll_F (\log p)^g(\log\log p)^{2g}$ (Louboutin), and **Stark's multiplicity-$g$ zero-free bound** ($2g - 3 \ge 1$ for $g \ge 2$), transferred via Nicole's bijection (Thm 5.6/Cor 5.7, Rapoport condition) and Blasius's Ramanujan mixing. Proposition 2.4's inert-prime rank-8/rank-6 index and covolume identities are independently certified across all $A_5$-orbits for $p \in \{3,7,13,17,23,37,43\}$ (`verify_prop24_inert.py`).
   - **Conditional $\mathsf{OneEnd}_{\mathcal{O}_F}$ runtime & $\mathsf{EndRing}_{\mathcal{O}_F}$ reduction:** $p^{g/3+o(1)} = |V_g|^{1/3+o(1)}$ classically (in the oriented cyclic $\mathcal{O}_F$-isogeny & canonical-invariant evaluation model) and $p^{2g/9+o(1)}$ quantumly (assuming QRAM), plus $\mathsf{OneEnd}_{\mathcal{O}_F} \to \mathsf{EndRing}_{\mathcal{O}_F}$ via the explicit $p$-quotient order $\widetilde{\mathcal{R}}$ (stripping the forced $p^g$ index factor), deterministic ramified saturation at all $\mathfrak{p}_i \mid p$, and Bruhat–Tits prime-power saturation at all $N\mathfrak{q} \le B$ — isolating large unramified primes $\mathfrak{q}\nmid p$ ($N\mathfrak{q}>B$) as one clean open lemma (higher-dimensional Page–Wesolowski `2023/1399`).
   - **Empirical & Lean certification:** Verified across **72 prime-regime scaling instances** (52 distinct primes up to $p=50{,}023$), exhaustive $\mathrm{Cl}(\mathcal{O})$ distribution audits (`13` split-$\mathcal{H}_5$ primes, `1,160` classes, `13/13` exact Kuroda ratio `1.0000`, `0/60` $F$-rank-$>2$ violations), `236/236` exact 9D Fincke–Pohst `56D` Voronoi certifications, `175/175` 12D partial-Frobenius checks, and **31 Tier-A Lean 4.36 theorems**.

3. **Stratified Standalone Lean 4.36 Suite (`22` files · `16,306` lines · `270` public theorems == `270` `#print axioms`):**  
   Read [`LEAN_VERIFICATION_GUIDE.md`](./LEAN_VERIFICATION_GUIDE.md). Zero Mathlib, `0 sorry`, `0 native_decide`, `0 warnings`, strictly standard axioms (`629` internal `private theorem` helpers):
   - **Tier A (15 files, 11,774 lines, 178 theorems):** Algebraic, geometric, symplectic, distribution & ZK theorems (`WesolowskiHigherDimBounds.lean` [15], `FrobeniusDistributionBounds.lean` [16], `H7SchemeIdeal.lean` [7], `HumbertSignZKv4.lean` [9], `Phi7QuarticRM.lean` [10], `H7Level2ThetaLocus.lean` [13], `Genus3CubicRMIsogeny.lean` [17], `H5KummerPushforward.lean` [16], etc.).
   - **Tier B (6 files, 3,308 lines, 79 theorems):** Quaternion/KLPT algebra, symplectic compression & protocol checks.
   - **Tier C (1 file, 1,224 lines, 13 theorems):** `lean/DLPBarriers.lean` — finite model-restricted checks (**not** asymptotic ECDLP lower bounds).

---

## Post-Quantum Signature Comparison (Honest Controls & Caveats)

All attack exponents below are **best-known attacks** (not proven hardness lower bounds on structured RM isogeny assumptions). Real standardized/R2 `SQIsign` Level 1 is **`213 B`** (`65 + 148 B`, 251b $p$); `SQIsign-384 (~320 B)` is our **extrapolation** (Wesolowski `2026/1486` notes that concrete parameter impact remains open given the $p^{o(1)}$ factor and large memory). Latencies for our crates are Apple M4 Pro medians in pure safe Rust (`#![forbid(unsafe_code)]`, `0` external crates); **Cold Verify** is listed first.

| Scheme | `pk` | `sig` | `pk+sig` | Verify (Cold / Warm) | Sign (Online) | Best-Known Cl. / Zero-QRAM Q / QRAM Q | Status |
| :--- | ---: | ---: | ---: | :---: | :---: | :---: | :--- |
| **`HumbertSign-2D v3` (`P208_C3`)** | 104 B | 202 B | **306 B** | **13.5 ms** / 10.7 ms | 101.7 ms (4T) / 127.6 ms (1T) | `~2^{138.4}` / `2^{102.1}` / `~2^{92.3}` | Safe Rust E2E + Live WASM + 1.49 ms HD |
| **`HumbertSign-2D v3` (`P251_C5`)** | 128 B | 243 B | **371 B** | **17.5 ms** / 13.8 ms | 134.3 ms (4T) / 196.1 ms (1T) | `~2^{166.9}` / `2^{123.5}` / `~2^{111.3}` | Exact SQI-I prime; passes all 4 Z4 NIST L1 models |
| **`HumbertSign-2D v4` (`ZK-NIST-64`)** | 104 / 128 B | 215 / 256 B | **319 / 384 B** | ~15.7 / 19.7 ms | +1 ms GPV | Same as `v3` (`+13 B` ZK) | Provable $Q_s = 2^{64}$ Rényi HVZK (Track Z1) |
| **`Humbert7Sign-2D` Tier-4 (`P130` / `P194`)** | 136 / 200 B | 230 / 330 B | **366 / 530 B** | **980 ms / 2.22 s** *(Warm 674 ms / 1.47 s)* | Z10 E2E Rust (`libh7` + SHA-256) | `2^{130}`/`2^{193}` · `2^{97}`/`2^{145}` · `2^{87}`/`2^{128.8}` | Safe Rust E2E (`22/22` tests; decomp `48.1 / 65.0 ms/pt`) |
| **`Humbert7Sign-2D` Tier-3 (`P130` / `P194`)** | 98 / 146 B | 192 / 276 B *(Z11: 190 / 274 B)* | **290 / 422 B** *(Z11: 288 / 420 B)* | **Z9 decomp 37.7 / 66.1 ms/pt** *(1T; 31.7 / 56.8 ms 4T)* | Z8 + Z9 + Z10 + Z11 | Same as Tier-4 (`-76` / `-110 B`) | `133×197` ZERO-Stage-1 (`20×` vs Z7; faster than Tier-4 @ P130!) |
| **NIST `SQIsign` R2 (Real, 251b)** | 65 B | 148 B | **213 B** | ~1.5–3.6 ms (C/asm) | ~20–30 ms | Pre-Wes. L1 (`~2^{83.4}` Cl-Wes) | Real NIST R2 isogeny leader (6+ yr review) |
| *`SQIsign-384` (Extrapolated)* | *~96 B* | *~224 B* | *~320 B* | *~8–15 ms (est.)* | *~60–120 ms (est.)* | `~2^{128}` / `2^{96}` / `~2^{85.3}` | Extrapolated post-Wes. estimate (not official) |
| **NIST R2 `MAYO-1` (OQS R2)** | 1,420 B | 454 B | **1,874 B** | ~0.10 ms | ~0.2 ms | NIST L1 (MQ) | Fast non-lattice (R1 was `1,489 B`) |
| **NIST `FN-DSA-512` (Falcon)** | 897 B | 666 B | **1,563 B** | ~0.04 ms | ~0.2 ms | NIST L1 (NTRU) | Compact lattice standard |
| **NIST `ML-DSA-44` (FIPS 204)** | 1,312 B | 2,420 B | **3,732 B** | ~0.03 ms | ~0.1 ms | NIST L2 (Mod-LWE) | Primary NIST standard (`10.1×` > `P251_C5`) |
| **NIST `SLH-DSA-128s` (FIPS 205)** | 32 B | 7,856 B | **7,888 B** | ~0.90 ms | ~500+ ms | NIST L1 (Hash) | Most conservative (`3` max QRs) |

- **Retired historical prototype:** Earlier `HumbertSign-2D v2` (`P136_C115`, `207 B`, `5.73 ms` Cold / `4.36 ms` Warm) drops to best-known Cl-Wes `2^{90.6+o(1)} < 2^{128}` and is **retired as a historical benchmark**.
- **Deployment status:** No novel isogeny signature here is recommended for standalone production without independent external cryptanalysis and full-pipeline integration of Z1 (`v4` ZK) and Z2 (full-pipeline CT hardening + `ctgrind`/zeroization). Today's Strong-Nesting hybrid `ML-DSA-44 + HumbertSign` (`HybridSign-v1`, `9/9` attack rejections) reduces unforgeability to FIPS 204 `ML-DSA-44`.

---

## PQC v5 & v6 Technical Highlights

- **Browser Rust-WASM PQ Wallet (`wallet/humbertsign_2d_v3.wasm`, `pqc_v5/track_v_wasm_wallet_v3/`):** Both `P208_C3` and `P251_C5` compiled into a single **`757.2 KB` raw / `214.4 KB` gzip** WASM binary (`0` `unsafe`, `0` external crates, `0` WASM imports); Node V8 verified `P208_C3` Cold Verify `81.2 ms` (Warm `60.6 ms`), Sign Online `688.7 ms`, watch-only HD `9.37 ms`; `P251_C5` Cold Verify `94.9 ms` (Warm `75.8 ms`), Sign Online `1020.3 ms`, HD `10.82 ms`.
- **Track Z1 — Formal Zero-Knowledge `HumbertSign-2D v4` (`pqc_v6/track_z1_zk_formal_v4/`):** 8D Klein–GPV discrete Gaussian + fixed-band rejection eliminates plain LLL's `-11σ` `Tr(q_resp)` leak (`t = -10.88/-11.32 -> -0.52/-0.22`, `KS p = 0.888` on 4,000 real ideals) and yields provable $Q_s = 2^{64}$ Rényi HVZK (`ZK-NIST-64`) for only **`+13 B`** (`319 B` / `384 B`), certified in `HumbertSignZKv4.lean` (`9/9` Tier-A theorems).
- **Track Z2 — Constant-Time Signer Hardening (`pqc_v6/track_z2_constant_time_signer/`):** `#![forbid(unsafe_code)]` Rust crate `rust_ct_signer_audit` (`CtU768`/`CtI768`, Gaussian $\mathbb{Z}[i]$ Bernstein–Yang `divstep` Cornacchia at `30.1 µs` — `1.88×` faster than VT Euclid, 251-bit CT Montgomery ladder + Okeya–Sakurai on $E_0$ at `69.6 µs`, oblivious fixed-sweep 8D LLL at `12.56 / 14.63 ms`); **`9/9` `dudect` PASS (`|t_crop95| < 4.5`)** on both ARM64 and x86_64 CI, `0` ARM64 `udiv`/`sdiv`.
- **Track Z3 — $\mathcal{H}_7$ Pure-$\mathbb{P}^7$ Compression (`pqc_v6/track_z3_h7_compression_298b/`):** Compresses 6D-Kani `Humbert7Sign-2D` from `799 B -> 366 B` (`P130_C11`, `2.18×`) and `1,167 B -> 530 B` (`P194_C19`, `2.20×`) via 4-walk $\Phi_7$ recovery + Macaulay $D=11$ elimination, with honest proof of the remaining `68 B` obstruction to `298 B`.
- **Track Z4 — Concrete NIST Quantum Cost (`pqc_v6/track_z4_quantum_concrete_cost/`):** Exact Dickman $\rho(u)$ smoothness (`+17.5..+31.2` bits Q) + Circuit-QRAM (JSS/`QROAM`) restoring $\Omega(p^{g/3+o(1)})$; `P251_C5` passes all 4 NIST L1 criteria (`2^{136.0}` Free-QRAM ops / `2^{160.1}` gates w/ Dickman), and `Humbert7Sign-P194_C19` passes all 4 even without Dickman (`2^{128.8}`).
- **Track Z5 — Exhaustive RM Field Optimality (`pqc_v6/track_z5_new_rm_varieties/`):** Screening all 60 quadratic ($\Delta \le 200$) and 27 cubic ($\Delta \le 1000$) fields confirms $\mathcal{H}_5$ and $\mathcal{H}_7$ are strict global optima (zero split-2 quadratic fields have $h(\mathcal{O}_F[i])=1$; $\mathcal{H}_9$ requires degree $d = 17$ in $\mathbb{P}^7$, `35×` heavier than $\mathcal{H}_7$'s $d = 10$).
- **Track Z6 — Exact Graded Ideal $I_{\le 12}(\mathcal{H}_7)$ & Extraneous-Line Elimination (`pqc_v6/track_z6_h7_ideal_deg11_12/`):** Closes Open Problems 3(a) & 3(b) of Paper 1 via Borisov–Gunnells (`arXiv:1108.1820`), certifying $I_{\le 9}=0$, $\dim I_{10}=72$, $\dim I_{11}=792=576+216$, exact min separating degree `12`, and eliminating all `252` coordinate lines + `2,304` $F_{21}$-diagonal lines via $V_{12}^{\mathrm{Heis}}$ (`dim 48`) and $V_{12}^{\mathrm{diag}}$ (`dim 63`).
- **Track Z7 — Standalone Safe-Rust `libh7` & Tier-3 $\mathcal{H}_7$ Compression (`pqc_v6/track_z7_libh7_and_compression/`):** Zero-dependency `#![forbid(unsafe_code)]` Rust library `libh7` (`6,313` LOC, `14/14` tests passing in `0.21 s`; M4 Pro: `O7::mul = 7.38 ns`, `WHT-16 = 24.76 / 42.84 µs`, `6D-Kani` core `12.19 / 17.03 / 30.05 ms`), plus Avenue A affine-plane parity-split $D=12$ elimination (`128 = 2×64` exact fiber, `11/11` real curves bit-exact) cracking Track Z3's 68-byte barrier (`300 / 432 B`).
- **Track Z8 — Base-$p$ Mixed-Radix Wire Packing (`pqc_v6/track_z8_mixed_radix_wire/`):** Eliminates byte-alignment waste by packing $(u_1,u_2,u_3,\mathrm{tag})$ into a single fixed-width base-$p$ integer $N < 128 p^6$ (`98 B` / `146 B`) + bit-packed `94 B` / `130 B` body $\Rightarrow$ **`290 B`** (`P130_C11`) and **`422 B`** (`P194_C19`); `20,000` synthetic round-trips + `6/6` real curve replays verified.
- **Track Z9 — Fast `37.7 ms / 66.1 ms` Safe-Rust Tier-3 Decompression (`pqc_v6/track_z9_fast_h7_decompression/`):** Switching to the $T_{\alpha^2}^2$-odd quotient (`B_64^odd`) and mining `132` degree-13 + `1` $C_3$-invariant degree-14 exact-$\mathbb{Z}$ equations collapses Track Z7's `908 × 1,036` Macaulay matrix (`15.77M` muls) to a **ZERO-Stage-1 `133 × 197` system** (`1.21M–1.39M` muls, `9,576/9,576` zero Fourier residuals through Borisov–Gunnells cutoff $4\operatorname{Tr}(v\eta) \le 22$). Pure safe Rust (`rust_z9_decompressor`, `0` external crates) recovers `6/6` real curves bit-exact in **`37.68 ms` 1T / `31.73 ms` 4T** (`P130_C11`, **`20.1×` faster than Z10's Z7 decomp and faster than Tier-4's `48.1 ms`!**), **`41.65 ms`** (`P192_C69`), and **`66.10 ms` 1T / `56.84 ms` 4T** (`P194_C19`) — eliminating the Tier-3 vs Tier-4 speed tradeoff completely!
- **Track Z10 — Full End-to-End Safe-Rust `Humbert7Sign-2D` (`pqc_v6/track_z10_humbert7sign_rust_e2e/`):** Standalone `#![forbid(unsafe_code)]`, `0`-dep Rust crate (`11,984` LOC, **`22/22` tests PASS** including adversarial bit-flip/overflow/tamper rejections) unifying `libh7`, pure-Rust SHA-256 Fiat–Shamir (`L_ch = 43`, `0` `fs_xor_pad`), Tier-4 (`366 / 529–530 B`) & Z8 Tier-3 (`290 / 421–422 B`) stateless zero-oracle `Verify` (Cold `980 ms` / Warm `674 ms` Tier-4 @ `P130_C11`; Cold `2.22 s` / Warm `1.47 s` @ `P194_C19`; with Z9 Tier-3 decomp `~958 / 663 ms` @ `P130_C11` and `~2.22 / 1.47 s` @ `P194_C19`; `E_0^3[2^f]` Qlapoti/12D-LLL signer witness generated via Python `scripts/gen_z10_sha256_vectors.py`).
- **Track Z11 — Algebraic Signature Compression & Zero-Variety Impossibility (`pqc_v6/track_z11_algebraic_sig_compression/`):** Proves (and demonstrates by concrete 1-signature key-recovery attack on real `P130_C11`) that naive zero-variety East ($E_0^3 \times A_{\mathrm{ch}} \to A_{\mathrm{com}} \times A'$) leaks a non-scalar endomorphism in 1 signature and that every zero-variety $2g$-Kani scheme violates Soundness or ZK; simultaneously proves **zero-cost `-15.02` bit algebraic compression** on $M_{\mathcal{O}_7^+}$ via kernel-lift invariance $\bmod 2^{e_{\mathrm{ver}}}$ + exact $\mathrm{PSL}_2(\mathcal{O}_7^+/2^{e_{\mathrm{ver}}})$ bijection (`288 B` 0-grind / `286 B` @ `P130_C11`, `420 B` 0-grind / `417 B` @ `P194_C19`, verified on real Track U vectors `n_van=784/2080`).
- **Track U — 6D-Kani & $g \ge 4$ Barriers (`pqc_v5/track_u_genus3_6dkani_and_higher_g/`):** Zero-dep Rust 6D-Kani ($\mathbb{P}^{63}$, WHT-64) verifier (`rust_kani6d`, bit-exact Python match `n_van = 784/2080`) + four geometric/engineering barriers at $g \ge 4$ (Schottky gap, $4^g$ theta explosion, codimension-1 floor, cyclotomic ramification/unit obstruction).
- **Classical Constant-Time Genus-2 RM-5 Arithmetic (`rust/`, `curve_gen/`):** Twist-secure 251-bit prime-order curve `Humbert254` ($p = 2^{127} - 14{,}420{,}319$, $\operatorname{Aut}(X)=\{\pm 1\}$; classical ECC, not PQC). Zero-dep branchless Rust 2D GLV runs in `14.3–14.5 µs` (Fixed CT) vs OpenSSL ARM64 `X25519` (`18.0 µs`) on Apple M4 Pro (genus-2 Kummer surfaces have outperformed Curve25519 since *"Kummer strikes back"* 2014, and *FourQ* 2015 is faster still with 4D GLV + SIMD).

---

## Preprint Manuscripts (`paper/`) & Repository Map

### Manuscripts (`paper/`)
- **Flagship 1 (27 pp v2, ANTS / *Math. Comp.*, ePrint `xxxx/114187`):** [`paper/Genus3_H7_ANTS_Standalone.pdf`](./paper/Genus3_H7_ANTS_Standalone.pdf)
- **Flagship 2 (35 pp v2, Post-Wesolowski RM & `HumbertSign-2D v3`, ePrint `xxxx/114045`):** [`paper/Post_Wesolowski_HigherDim_RM_Paper.pdf`](./paper/Post_Wesolowski_HigherDim_RM_Paper.pdf)
- **Executive Brief (2 pp):** [`paper/PQC_v4_Executive_Technical_Brief.pdf`](./paper/PQC_v4_Executive_Technical_Brief.pdf)
- **Historical Series (Papers 1–5):** [`main.pdf`](./paper/main.pdf) · [`HumbertSign_Standalone_Paper.pdf`](./paper/HumbertSign_Standalone_Paper.pdf) · [`Genus3_H7_CubicRM_Isogenies_Paper.pdf`](./paper/Genus3_H7_CubicRM_Isogenies_Paper.pdf) · [`H7_Degree10_Equations_CubicKLPT_Paper.pdf`](./paper/H7_Degree10_Equations_CubicKLPT_Paper.pdf) · [`HumbertSign151_and_Humbert7Sign_Paper5.pdf`](./paper/HumbertSign151_and_Humbert7Sign_Paper5.pdf)

### Key Directories
- `genus3_highlight/` — `< 0.4 s` standalone verifier of Genus-3 $\phi_7$, $\mathcal{H}_7$ degree-10 $P_0(u)$, and $\mathcal{O}_7^+$-bridge.
- `pqc_v5/` — Tracks R (Wesolowski scaling), S (ANTS Genus-3 paper + `verify_qet_exhaustive.py` + `H7SchemeIdeal.lean`), T (`HumbertSign-2D v3` safe Rust), U (6D-Kani Rust + $g\ge 4$), V (WASM v3 source & Node benchmark), Y ($P_g \ge p^{-o(1)}$ proof + `FrobeniusDistributionBounds.lean`).
- `pqc_v6/` — Tracks Z1 (`v4` ZK + `HumbertSignZKv4.lean`), Z2 (CT signer `dudect` Rust crate), Z3 ($\mathcal{H}_7$ compression), Z4 (concrete NIST quantum cost), Z5 (87-field RM census), Z6 (exact $I_{\le 12}(\mathcal{H}_7)$ Borisov–Gunnells proof), Z7 (`libh7` + Tier-3 `300/432 B`), Z8 (mixed-radix `290/422 B`), Z9 (`37.7/66.1 ms` `133×197` Rust decompressor), Z10 (full E2E safe-Rust `Humbert7Sign-2D`, `22/22` tests), Z11 (Zero-Variety Impossibility + `-15.02b` $\mathrm{PSL}_2$ `288/420 B`).
- `wallet/` · `pqc2027/` · `site/` — Static GitHub Pages web demos (live WASM wallet, PQC comparison/QR test, interactive lab).
- `lean/` · `higher_genus_rm/` · `pqc_isogenies/` · `pqc_v2/` · `pqc_v3/` · `pqc_v4/` · `rust/` — Historical milestones and core Lean/Rust crates.

---

## Reproducible Verification

```bash
# 0.3-second standalone check of our strongest verifiable math (Genus-3 phi_7 & H_7 deg-10):
python3 genus3_highlight/verify_genus3_math.py

# Concrete NIST quantum resource audit (Dickman rho(u) & Circuit-QRAM):
python3 pqc_v6/track_z4_quantum_concrete_cost/quantum_cost_model.py

# Fast full suite (all zero-dep Rust crates including Track T+X v3, Track U 6D-Kani, Track V WASM & Track Z2 CT dudect + 20 fast Lean files):
./verify_all.sh --fast

# Complete suite (compiles ALL 22 standalone Lean 4.36 files = 270 audited public theorems):
./verify_all.sh
```
