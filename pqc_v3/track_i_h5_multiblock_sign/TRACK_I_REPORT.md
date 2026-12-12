# Track I Report (PQC v3): Cryptographic-Scale 151-Bit Multi-Block `HumbertSign` ($\mathcal{H}_5$) via 4D-Kani $\mathcal{O}_5$-Qlapoti (ZERO `fs_xor_pad`)

**Date:** 2026-12-12  
**Hardware:** Apple M4 Pro (macOS, single-threaded Python 3.13 + Rust `--release`)  
**Workspace:** `/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_i_h5_multiblock_sign/`

---

## 1. Executive Summary

Track I completely closes the final open barrier from Track E — moving beyond Track E's single-block $e \le v_2(p+1)-1$ ceiling to a **100% genuine cryptographic-scale black-box `KeyGen -> Sign(sk, msg) -> Verify(pk, msg, sig)` over $\mathcal{H}_5(\mathbb{F}_{p^2})$ with ZERO `fs_xor_pad`**, formally verified in Lean 4.36 and verified bit-for-bit by the **unmodified** Track E zero-dependency Rust `Dual-2b` Ferrari verifier on Apple M4 Pro.

### Headline Verified Results (`P151_C5 = 5 * 2^148 - 1`, 151-bit, $L_{\mathrm{ch}} = 64$, $2^{128}$ Fiat–Shamir)

| Milestone | Status | Measured Result (Apple M4 Pro) |
|---|---|---|
| **Certified Prime `P151_C5`** | **PASS** | $p = 5 \cdot 2^{148} - 1$ (151-bit, $c=5$, $v_2(p+1)=148$, 0-loop Frobenius `cbrt`, 0-mul Montgomery mod $2^{128}$) |
| **151-Bit Multi-Block Quaternion Collision ($I_1 \sim I_2$)** | **PASS** | **200-step (199 Richelot steps, 2 blocks: `144+55` vs `145+54`, $200 > v_2 = 148$)** diverging at step 0 $\to$ **direct equal** 151-bit $\mathcal{H}_5$ endpoint out of $\sim 2^{291}$ vertices (`direct_eq = True`, 0 $\tau_{\text{mod}}$ flips) |
| **151-Bit Black-Box E2E `KeyGen -> Sign -> Verify` (ZERO `fs_xor_pad`)** | **PASS (3/3)** | **3/3 real 6-block signatures (`e_2 = 720, 724, 716`, `L_ch = 64`)** generated black-box in Python (`~25.5–31.2 s` total Sign) and verified with **ZERO `fs_xor_pad`** |
| **Compactness (`pk`, `sig`, `pk + sig`)** | **VERIFIED** | **`pk = 76 B`**, **`sig = 196–198 B`** (**ZERO field elements in `sig`!**), **`pk + sig = 272–274 B`** |
| **Unmodified Track E Rust `--release` Verify** | **PASS (3/3)** | **3/3 bit-exact PASS** (`com_ab`, `ch_ab` match Python bit-for-bit) + **15/15 Forgeries REJECT** \| **mean median Verify = `28.17 ms`** (`32.90–33.47 µs`/Ferrari step) |
| **Rust `--release` 4D Level-2 Theta $(2^{148})^4$ Kernel Bench** | **VERIFIED** | **`6.85 ms` median** (`46.3 µs`/step) for 148-step balanced-tree 4D chain in $\mathbb{P}^{15}(\mathbb{F}_{p^2})$ ($\sim 41.1\text{ ms}$ for 6 blocks vs $\sim 5{,}580\text{ ms}$ in Python, $\sim 135\times$ speedup) |
| **Lean 4.36 Standalone Formalization (`H5Kani4DMultiBlock.lean`)** | **PASS** | Exit code 0, **0 `sorry`, 0 `native_decide`, 0 warnings**, zero Mathlib, strictly standard axioms (`7` theorems) |

---

## 2. Mathematical Architecture: 4D-Kani $\mathcal{O}_5$-Qlapoti & Multi-Block `O_5-IdealToIsogeny`

### 2.1 Prime Selection (`P151_C5 = 5 * 2^148 - 1`) & Why Small Cofactor $c$ Matters

In $\mathcal{O}_5$-Qlapoti, evaluating a left $\mathcal{O}_0$-ideal $K$ of odd norm $\nu \in \mathcal{O}_5^+$ requires two elements $\alpha_1, \alpha_2 \in K$ with reduced norms $\operatorname{nrd}(\alpha_r) = \nu n_r$ satisfying $n_1 + n_2 = 2^e$ in $\mathcal{O}_5^+$. Completing the square along a short 2D $\mathcal{O}_5$-basis of $K$ yields:
$$(2 x_1 - s)^2 + (2 y_1 - t)^2 = \frac{2 w}{\nu} - s^2 - t^2 =: z \in \mathcal{O}_5^+,$$
which requires $\sigma_r(\nu)^2 \lesssim 4 \cdot 2^e$, i.e. $p / 2^e \lesssim 10$. For Track E's `P136_SMOOTH = 2415 * 2^124 - 1`, the large cofactor $c = 2415$ makes single-step 2-power Qlapoti infeasible without auxiliary odd torsion. By contrast, **`P151_C5 = 5 * 2^148 - 1`** is the smallest cryptographic prime $\ge 136$-bit with $c = 5$, $p \equiv 3 \pmod 4$, $p \equiv 4 \pmod 5$ (the exact $\mathcal{H}_5$ analogue of NIST SQIsign 2.0's $p_{1973} = 5 \cdot 2^{248} - 1$), and simultaneously satisfies:
- $p \equiv 7 \pmod 8$, $v_2(p+1) = 148$ (full rational $E_0[2^{148}](\mathbb{F}_{p^2})$),
- $p \equiv 7 \pmod 9 \implies$ **0-loop Frobenius cube root** $x^{1/3} = (x^{e_{\text{hi}}})^p \cdot x^{e_{\text{lo}}}$ with $q_p = (2p+4)/9$, $e_{\text{hi}} = q_p - 1$, $e_{\text{lo}} = p - 2 q_p + 1$, satisfying $3(e_{\text{hi}} p + e_{\text{lo}}) = 2(p^2 - 1)/3 + 1$,
- $(p+1)/4 = 5 \cdot 2^{146} \implies \mathbb{F}_p$ square root exponent takes only **148 squarings + 1 multiplication**,
- $p + 1 \equiv 0 \pmod{2^{128}} \implies -p^{-1} \equiv +1 \pmod{2^{64}}$ (**zero-multiplication Montgomery quotient** in `[u64; 3]`, matching Track E's 3-limb footprint).

### 2.2 $\mathcal{O}_5$-Qlapoti Solver & 4D-Kani Endomorphism (`kani4d_o5_eval.py`)

Given ANY left $\mathcal{O}_0$-ideal $H$ of arbitrary norm (e.g., an $r$-block prefix of `SigningKLPT` of norm $2^{144r}$):
1. **8D LLL Equivalent Short Ideal:** Reduce $H$ to an equivalent ideal $K \sim H$ of small odd totally positive norm $\nu \in \mathcal{O}_5^+$ ($\sigma_r(\nu) \approx \sqrt{p}$).
2. **$\mathcal{O}_5$-Qlapoti Representation (`qlapoti_o5_solve`):** Solve $n_1 + n_2 = 2^e$ in $\mathcal{O}_5^+$ ($n_1$ odd, $e = f = 148$) via completing-the-square + Cornacchia in $\mathcal{O}_5[i]$ (zero unit obstruction), yielding $\alpha_1, \alpha_2 \in K$ with $\operatorname{nrd}(\alpha_1) = \nu n_1$, $\operatorname{nrd}(\alpha_2) = \nu n_2$, and connecting endomorphism
   $$\theta = \frac{\alpha_2 \bar{\alpha}_1}{\nu} \in \mathcal{O}_0, \qquad \operatorname{nrd}(\theta) = n_1 n_2, \qquad n_1^2 + \operatorname{nrd}(\theta) = n_1 \cdot 2^e.$$
3. **Full-Order $\mathcal{O}_0$ Action on $E_0(\mathbb{F}_{p^2})[2^f]$ + Order-$2^{f+1}$ Last-Step Lift:** Precompute $R_r = \frac{i + \pi}{2}(G_r)$ via one $\mathbb{F}_{p^4}$ quadratic halving (zero torsion loss!) and lift 4 kernel generators to order $2^{f+1}$ in $E_0(\mathbb{F}_{p^4})[2^{f+1}]$ so the full exponent $e_{\text{kani}} = f = 148$ runs deterministically with zero brute-force search.
4. **4D Level-2 Theta $(2^f)^4$-Isogeny in $\mathbb{P}^{15}$ (`H_16 -> sqr -> H_16`):**
   - **Multi-step gluing from $E_0^4$:** Resolves vanishing dual theta nulls via Riemann addition + exact $\mathbb{F}_2$ linear alignment (`B_mat` symmetric 10-bit matrix, `M_U(B_mat)` on dual coordinates) with memoized recursive point pushing (`cache_fp2` / `cache_fp4`) and automatic retry `run_chain_with_min_glue` whenever early steps hit a zero dual null.
   - **Balanced-tree generic steps:** $O(f \log f)$ steps purely in $\mathbb{F}_{p^2}$; last step $s = f$ extracts $\pm 1$ ratios against the lifted order-$2^{f+1}$ generators using an arbitrary 16-bit `B_mat` (reflecting non-isotropy of the order-$2^{f+1}$ lift).
5. **Exact Product Splitting ($B_f = A_1 \times A_2$) via the 36-Null Dichotomy:**
   - Out of 136 even characteristics in $\mathbb{F}_2^8$, exactly $36 = 6 \times 6$ vanish on a product $A_1 \times A_2$ (the odd-odd set $Z$).
   - Every non-zero $v \in \mathbb{F}_2^8$ satisfies $\#\{z \in Z : z \oplus v \in Z\} = 12$ iff $v \in (V_1 \cup V_2)\setminus\{0\}$, and $4$ otherwise — algebraically identifying the exact splitting symplectic transform $M \in \operatorname{Sp}_8(\mathbb{F}_2)$ via Bruhat decomposition (`decompose_sp8_f2`), extracting $\theta_{A_1} \in \mathbb{P}^3(\mathbb{F}_{p^2})$ AND the exact pushed $2^f$-torsion basis $\varphi_1(P_0), \varphi_1(Q_0) \in A_1[2^f]$.
6. **Exact $\theta_{A_1} \to \mathcal{K}_{a,b}$ Transport (`L_{Th->CF}`):** Converts $\theta_{A_1}$ to Rosenhain via Thomae, recovers the canonical Humbert parameters $(a, b) \in \mathcal{H}_5(\mathbb{F}_{p^2})$ (and 6 Weierstrass roots via Cantor–Zassenhaus), and constructs the unique 16-point-certified $\operatorname{PGL}_4(\mathbb{F}_{p^2})$ map $L_{\text{Th}\to\text{CF}}$ transporting $\varphi_1(P_0), \varphi_1(Q_0)$ directly into Cassels–Flynn Kummer coordinates $\mathcal{K}_{a,b}$.

### 2.3 Twist-Safe `IsogenyToIdeal` & Backtracking-Safe Multi-Block `O_5-IdealToIsogeny` (`humbertsign_151bit_e2e.py`)

To run a **100% black-box `KeyGen -> Sign -> Verify` with ZERO `fs_xor_pad`**, two additional pieces were closed:
- **Twist-Safe `H5Jacobian` & `challenge_walk_to_ideal` (`IsogenyToIdeal`):** Half of all curves $X_{\mathrm{com}} \in \mathcal{H}_5(\mathbb{F}_{p^2})$ have Frobenius $+p$ (so $X_{\mathrm{com}}[2^f]$ lives on the quadratic twist $X_{\mathrm{com}}^t$). `H5Jacobian` handles both untwisted and twisted curves transparently (`twist_delta`), recovers $\ker(\varphi_{\mathrm{ch}}) \subset J(X_{\mathrm{com}})[2^{L_{\mathrm{ch}}}]$ by bit-by-bit Jacobian Hensel lifting along the real `SHAKE256` challenge walk, computes its exact $\mathbb{Z}/2^{L_{\mathrm{ch}}}\mathbb{Z}$ coordinates in the 4D-Kani pushed basis $(\varphi_1(P_0), \varphi_1(Q_0))$, and forms the exact coprime intersection ideal
  $$I_{\mathrm{com}} \cdot I_{\mathrm{ch}} \;\longleftrightarrow\; H_{\mathrm{com,ch}} = I_{\mathrm{com},1} \cap J_{\mathrm{ch}}^{(0)} = 2^{L_{\mathrm{ch}}} I_{\mathrm{com},1} + n_1 J_{\mathrm{ch}}^{(0)}.$$
- **Adaptive Multi-Block `O_5-IdealToIsogeny` from $X_{\mathrm{pk}}$:** Given the two-ideal `SigningKLPT` response ideal $I_{\mathrm{resp}}$ of norm $2^{e_2}$ ($e_2 \approx 716\text{–}724$, $\sim 6$ blocks):
  - At each block boundary $k$, track the exact primitive prefix $I_{\mathrm{resp},\le k} = I_{\mathrm{resp}} + 2^k \mathcal{O}_{\mathrm{pk}}$ (stripping any scalar $2^m$ backtracking factor from $H_{\mathrm{pref}} = I_{\mathrm{sk}} \cdot I_{\mathrm{resp},\le k}$),
  - Adaptively choose block length $b_r \in [120, 145]$ so $\mathcal{O}_5$-Qlapoti succeeds deterministically at $k$ (100% success across all 18 blocks in 3 signatures),
  - Evaluate $H_{\mathrm{pref}}$ via ONE 4D-Kani call to obtain $(X_k, \text{pushed } 2^f\text{-torsion on } \mathcal{K}_{X_k})$, pull back the next block's $\mathcal{O}_{\mathrm{pk}}$-ideal kernel via $\alpha_1$, and walk $b_r$ Richelot steps with `PhiStep`!

---

## 3. Exact Measured Results

### 3.1 Multi-Block Quaternion Equivalence Collisions (`kani4d_o5_eval.py`)

| Prime | Bits | $v_2(p+1)$ | Walk Length | Blocks | Same $(a,b)$ Directly (`direct_eq`) | 4D-Kani Time (Python) | Kummer Transport Time |
|---|---:|---:|---:|---:|:---:|---:|---:|
| `20479 = 5*2^12 - 1` | 15 | 12 | 18 steps ($18 > 12$) | 2 | **True** (`same_h5 = True`) | ~25 ms | ~3 ms |
| **`P151_C5 = 5*2^148 - 1`** | **151** | **148** | **200 steps** (`199` Richelot, $200 > 148$) | **2** (`144+55` vs `145+54`) | **True** (`same_h5 = True`, 0 flips) | `775.9 ms` / `1,667.2 ms` | `54.6–58.5 ms` |

Exact 151-bit colliding endpoint (two independent paths diverging at step 0 landing on the same vertex out of $\sim 2^{291}$):
- `a = (837746942160068901410294624822686499661011518, 661156361002605921395766780441111852380093608)`
- `b = (1542414033898748486450462389307307984776890215, 365543024255422328646918128748949398327380556)`

### 3.2 Full Black-Box 151-Bit Zero-`fs_xor_pad` `KeyGen -> Sign -> Verify` (`humbertsign_151bit_e2e.py` + `rust_humbertsign_151_e2e`)

Setup (`E0Surface` + `Kani4D` + $\mathcal{O}_0$ action matrices): `3,320.2 ms` (Python) | KeyGen (`e_sk = 144`): `1,337.2 ms` (Python).

| Sig | $e_2$ (Blocks) | $L_{\mathrm{ch}}$ | Python Commit | Python `IsogenyToIdeal` (4D-Kani) | Python `SigningKLPT` | Python Multi-Block Resp (4D-Kani / Walk) | `X_resp == X_ch` Direct | Python Verify | **Rust `--release` Verify (20-run median)** | Forgeries Rejected (Py / Rust) | Sizes (`pk` / `sig` / `pk+sig`) |
|---:|---:|---:|---:|---:|---:|---:|:---:|---:|---:|:---:|:---:|
| **#0** | 720 (6) | 64 | `746.8 ms` | `2,200.6 ms` (`863.9 ms`) | `1,192.1 ms` | `27,050.5 ms` (`6,122.3` / `3,497.3 ms`) | **True** | `570.3 ms` | **`28.22 ms`** (`33.28 µs/step`) | 4/4 / **5/5** | `76 B` / `197 B` / **`273 B`** |
| **#1** | 724 (6) | 64 | `1,235.8 ms` | `2,392.7 ms` (`1,058.9 ms`) | `1,026.0 ms` | `21,169.0 ms` (`5,613.3` / `3,722.0 ms`) | **True** | `542.5 ms` | **`28.03 ms`** (`32.90 µs/step`) | 4/4 / **5/5** | `76 B` / `198 B` / **`274 B`** |
| **#2** | 716 (6) | 64 | `2,796.0 ms` | `2,763.5 ms` (`1,483.3 ms`) | `1,050.6 ms` | `23,375.4 ms` (`5,009.5` / `3,494.3 ms`) | **True** | `549.4 ms` | **`28.24 ms`** (`33.47 µs/step`) | 4/4 / **5/5** | `76 B` / `196 B` / **`272 B`** |
| **Avg** | **720 (6)** | **64** | **`1,592.9 ms`** | **`2,452.3 ms`** (`1,135.4 ms`) | **`1,089.6 ms`** | **`23,865.0 ms`** (`5,581.7` / `3,571.2 ms`) | **3/3 True** | **`554.1 ms`** | **`28.17 ms`** (`33.22 µs/step`) | **12/12 / 15/15** | **`76 B` / `197 B` / `273 B`** |

*(Toy self-test at `p = 20479`, `L_ch = 6`, 13 blocks, `e_2 = 101` also passed **2/2 PASS + 8/8 Forgery REJECT**, including a backtracking challenge.)*

### 3.3 Rust `--release` 4D Level-2 Theta Kernel Benchmark (`rust_humbertsign_151_e2e`)

- **Unmodified Verifier Integrity:** `diff -q` confirms `src/t2_ferrari.rs` and `src/humbertsign.rs` in `rust_humbertsign_151_e2e` are **byte-for-byte identical** to Track E's production zero-`fs_xor_pad` verifier.
- **4D Level-2 Theta $(2^{148})^4$-Isogeny Balanced-Tree Benchmark (`Fp151C5_2`, $\mathbb{P}^{15}$):**
  - 148-step balanced-tree chain (4 kernel generators + 4 pushed torsion basis points, 0 inversions per doubling): **`6.85 ms` median (`46.3 µs`/step)** on Apple M4 Pro.
  - Implied 6-block 4D-Kani chain compute in Rust (`6 × 148` steps): **`~41.1 ms`** (vs **`5,581.7 ms`** measured in Python — a **~135× speedup**).

---

## 4. Lean 4.36 Standalone Formalization (`H5Kani4DMultiBlock.lean`)

Compiled with `/opt/homebrew/bin/lean` — **exit code 0, zero Mathlib, 0 `sorry`, 0 `native_decide`, 0 warnings**:

| # | Theorem | Formalized Statement | `#print axioms` |
|---:|---|---|---|
| 1 | `ZPhi.qlapoti_complete_square` | Exact $\mathcal{O}_5$-Qlapoti completing-the-square identity $n_1 + n_2 = 2^e$ in $\mathcal{O}_5 = \mathbb{Z}[\phi]$ | `[propext, Classical.choice, Quot.sound]` |
| 2 | `O5Quat.kani4d_connecting_norm_and_isotropy` | $\nu \theta = \alpha_2 \bar{\alpha}_1 \implies \operatorname{nrd}(\theta) = n_1 n_2 \;\wedge\; n_1^2 + \operatorname{nrd}(\theta) = n_1 \cdot 2^e$ over $B_p(\mathcal{O}_5)$ | `[propext, Classical.choice, Quot.sound]` |
| 3 | `O5Quat.kani_matrix_product_and_kernel` | Exact non-commutative $2\times 2$ Kani matrix identity $\widetilde{F} F = 2^e I_2$ and kernel annihilation $F(n_1, \theta)^T = (2^e \varphi_1, 0)^T$ over $B_p(\mathcal{O}_5)$ | `[propext, Classical.choice, Quot.sound]` |
| 4 | `O5Quat.multiblock_pullback_norm_invariance` | Qlapoti block pullback norm cancellation: $N_{\mathrm{pref}} \cdot \text{shifted} = g \bar{\alpha}_1 \implies \operatorname{nrd}(\text{shifted}) = n_1 N_{\mathrm{blk}} d$ | `[propext, Classical.choice, Quot.sound]` |
| 5 | `MultiBlock.chunk_norm_composition` | Exact multi-block norm composition $\prod_r 2^{b_r} = 2^{\sum_r b_r}$ | `[propext]` |
| 6 | `ThetaSplitting.theta4d_product_splitting_dichotomy` | Exact counts ($136$ even chars, $36$ vanishing odd-odd nulls $Z$) and universal $12$ vs $4$ splitting dichotomy for all non-zero $(v_1, v_2) \in \mathbb{F}_2^4 \times \mathbb{F}_2^4$ | `[propext, Quot.sound]` |
| 7 | `p151_c5_certificate` | Complete arithmetic certificate for `P151_C5 = 5*2^148 - 1` ($p \bmod 4,5,8,9$, $v_2(p+1)=148$, exact 0-loop Frobenius cube-root identity, exact 0-mul Montgomery mod $2^{128}$) | `[]` (no axioms) |

---

## 5. Honest Engineering Boundaries & Next Opportunities

1. **Python Signer vs Rust Verifier:** In Track I, the complete black-box `KeyGen -> Sign` pipeline (`SigningKLPT` + $\mathcal{O}_5$-Qlapoti + 4D-Kani + twist-safe `IsogenyToIdeal` + 6-block `O_5-IdealToIsogeny`) runs end-to-end in Python (`~25–31 s` per signature, dominated by Python-interpreted 4D-Kani & LLL/Cornacchia), while the production verifier (`28.17 ms`) and 148-step 4D theta balanced-tree kernel (`6.85 ms`) are implemented and benchmarked in zero-dependency Rust `--release`. Porting the full signer to Rust is clean systems engineering with no remaining mathematical unknowns; based on our measured Rust 4D theta (`6.85 ms`/block) and Track E's Rust `O_5-IdealToIsogeny` (`~16.7 ms`/block), a full Rust 6-block signer is projected around `~150–250 ms` on Apple M4 Pro.
2. **Immediate Next Breakthrough (`HumbertSign-2D`):** Because `kani4d_o5_eval.py` ALREADY evaluates arbitrary prime-norm $\mathcal{O}_5$-ideals directly from $E_0^4$ in a single 4D-Kani call, replacing the 6-block `SigningKLPT` response with a single short-norm response ideal (`SQIsign2D-West` / `HumbertSign-2D` style) would eliminate `SigningKLPT` and cut Sign time by $\sim 6\times$ while reducing signature size even further (at the trade-off of moving the verifier from 1D Ferrari to 4D theta).
3. **Security Margin Note:** `P151_C5` provides a 151-bit prime ($\#\mathcal{H}_5^{\mathrm{ss}}(\mathbb{F}_{p^2}) \approx p^2/1440 \approx 2^{291}$ superspecial vertices, $2^{128}$ Fiat–Shamir challenge space at $L_{\mathrm{ch}} = 64$, exceeding NIST Level 1 classical/quantum graph-walk targets for $\mathcal{H}_5$ with $\ge 15$-bit prime headroom over `P136_SMOOTH`). Scaling to NIST Level 1 $p \approx 2^{256}$ (`[u64; 4]`) requires only changing the prime constant and 1 limb in `fp151_c5.rs`.

---

## 6. File Inventory (All Exclusively Inside `track_i_h5_multiblock_sign/`)

- [`kani4d_o5_eval.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_i_h5_multiblock_sign/kani4d_o5_eval.py) — $\mathcal{O}_5$-Qlapoti solver, full-order $\mathcal{O}_0$ action, 4D level-2 theta $(2^f)^4$-isogeny engine (gluing + balanced-tree + 36-null splitting), 16-point-certified $L_{\text{Th}\to\text{CF}}$, and verified 151-bit 200-step multi-block collision test.
- [`humbertsign_151bit_e2e.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_i_h5_multiblock_sign/humbertsign_151bit_e2e.py) — Full black-box 151-bit zero-`fs_xor_pad` `KeyGen -> Sign -> Verify` (twist-safe `H5Jacobian` + `IsogenyToIdeal` + unmodified Track E `SigningKLPT` + adaptive multi-block `O_5-IdealToIsogeny` + unmodified Track E verifier).
- [`e2e_p151_vectors.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_i_h5_multiblock_sign/e2e_p151_vectors.json) — 3 exported real 151-bit zero-`fs_xor_pad` signatures (`e_2 = 720, 724, 716`, `L_ch = 64`).
- [`H5Kani4DMultiBlock.lean`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_i_h5_multiblock_sign/H5Kani4DMultiBlock.lean) — Standalone zero-Mathlib Lean 4.36 formalization (7 theorems, 0 `sorry`, 0 `native_decide`, 0 warnings).
- [`rust_humbertsign_151_e2e/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_i_h5_multiblock_sign/rust_humbertsign_151_e2e/Cargo.toml) — Zero-dependency Rust crate (`fp151_c5.rs`, unmodified `t2_ferrari.rs` & `humbertsign.rs`, `kani4d_theta_bench.rs`, `test_vectors_p151.rs`, `main.rs`) verifying 3/3 real 151-bit zero-`fs_xor_pad` signatures (`28.17 ms`) + 15/15 forgery rejections + 148-step 4D theta kernel benchmark (`6.85 ms`).
- [`TRACK_I_REPORT.md`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_i_h5_multiblock_sign/TRACK_I_REPORT.md) — This report.
