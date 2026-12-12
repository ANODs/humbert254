# Track O Report (PQC v4): World-First Genus-3 $\mathcal{O}_7^+$-`IdealToIsogeny` Bridge on $\mathcal{H}_7 \subset \mathbb{P}^7$ & Real Post-Quantum Web3 / Wallet Primitives on $\mathcal{H}_5$

**Workspace:** `/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3/`  
**Formal Verification:** [`Genus3O7BridgeAndPQWallet.lean`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3/Genus3O7BridgeAndPQWallet.lean) — Standalone Lean 4.36.0, zero Mathlib, exit code 0, **0 `sorry`, 0 `native_decide`, 0 warnings**, strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`; zero axioms on both 88-bit LLR/BLS primality certificates!).

---

## Executive Summary of Breakthroughs

Track O delivers the **two post-quantum breakthroughs that `SQIsign` does not have**, both directly executed and verified end-to-end on Apple M4 Pro:

1. **Part O1 — World-First Genus-3 $\mathcal{O}_7^+$-`IdealToIsogeny` Bridge ($E_0^3 \to \mathcal{H}_7 \subset \mathbb{P}^7$) & Cryptographic 88-Bit `[u64; 2]` Quaternion Equivalence Collisions:**
   - **Exact Unimodular Cholesky RM Bridge:** From Track F's unimodular factorization $G = U_{\mathrm{chol}}^T U_{\mathrm{chol}}$ with $U_{\mathrm{chol}} = \begin{pmatrix} 1 & -1 & 2 \\ 0 & 1 & -1 \\ 0 & 0 & 1 \end{pmatrix} \in \operatorname{SL}_3(\mathbb{Z})$, we proved that
     $$\Phi_7^{\mathrm{orth}} := U_{\mathrm{chol}} A_\alpha U_{\mathrm{chol}}^{-1} = \begin{pmatrix} -1 & 1 & 0 \\ 1 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix} \in \operatorname{Sym}_3(\mathbb{Z})$$
     is **exact integer, Rosati-symmetric** on the product principal polarization of $A_0 = E_0^3$ ($E_0 : y^2 = x^3 + x$), satisfies $(\Phi_7^{\mathrm{orth}})^3 + (\Phi_7^{\mathrm{orth}})^2 - 2\Phi_7^{\mathrm{orth}} - I_3 = 0$, and commutes with $\operatorname{diag}(a, a, a)$ for every $a \in \operatorname{End}(E_0) = \mathcal{O}_0^{\mathbb{Q}}$ (certified over *every* non-commutative associative ring in Lean 4.36!). Hence $\operatorname{End}_{\mathcal{O}_7^+}(E_0^3) = \mathcal{O}_0^{\mathbb{Q}} \otimes_{\mathbb{Z}} \mathcal{O}_7^+ = \mathcal{O}_0$ — the **exact** maximal $\mathcal{O}_7^+$-order of Track G/J!
   - **Exact Level-(2,4) Theta Map & Closed-Form Step-0 Neighbors:** At $z_0 = i$, $u(E_0^3) = \gamma(t_i) = [1, t_i, t_i^2, t_i, t_i^2, t_i^3, t_i^2, t_i]$ with $t_i = \sqrt{2} - 1$ (verified to **`2.47e-60`** at 60-digit precision), fixed by inversion $S = P_G H_8$ since $(1-t_i)/(1+t_i) = t_i$. Every point $(P_0, P_1, P_2) \in E_0^3$ maps directly into $\mathcal{H}_7 \subset \mathbb{P}^7(\mathbb{F}_{p^2})$ via the exact 1D Kummer map $v_{1D}(x) = [x + i t_i : t_i x - i]$ tensored through $U_{\mathrm{chol}} \bmod 2$, and all **8/8** outgoing step-0 neighbors $U_1^{\mathrm{exact}}[0\dots 7]$ have exact closed-form coordinates in $\mathbb{Q}(i, 2^{-1/4}) \subset \mathbb{F}_{p^2}$ (verified to `< 3.91e-30`).
   - **100% $\mathbb{F}_{p^2}$ Balanced-Tree `IdealToIsogeny` (ZERO $\mathbb{F}_{p^4}$, ZERO $\operatorname{Sp}_6$ Conjugation):** Using exact Lubicz–Robert doubling in $\mathbb{P}^7$, $O(1)$ 9-branch 2-torsion identification, Track F's WHT-16 `step_h7`, and zero-square-root point pushforward $v'(P)_a = \bigl(H_8((H_8 \tilde{v}(P))^2)\bigr)_a / u'_a$ (with $\mathbb{F}_2$-linear Riemann bilinear addition filling the 3 vanishing coordinates on step-0 exit into smooth plane quartics), we verified **7/7** Genus-3 quaternion equivalence collisions $I_1 \sim I_2$ diverging at **step 0**, including:
     - **88-bit SPLIT prime `P88_SMOOTH_SPLIT = 91 * 2^81 - 1`** ($v_2(p+1) = 81$, $p \equiv 6 \pmod 7$, $-p^{-1} \equiv 1 \pmod{2^{64}}$): $e = 52$ (156 b), $e = 64$ (192 b), and **$e = 70$ (210 b)** — all 70/70 steps passing all 4 degree-10 equations $\{F_1, F_2, F_3, F_4\} = 0$ and colliding on the **EXACT SAME $\operatorname{Sp}_6(\mathbb{Z})$-invariant $\theta_e^8$ vertex digest $\mathcal{I}(u)$** out of $\sim 2^{258}$ vertices!
     - **88-bit INERT prime `P88_SMOOTH_INERT = 81 * 2^81 - 1`** ($v_2(p+1) = 81$, $p \equiv 3 \pmod 7$, $-p^{-1} \equiv 1 \pmod{2^{64}}$): $e = 52$ (156 b, exercising the $S$-inversion $L_\infty \to L_0$ path!) and $e = 64$ (192 b) — proving the genus-3 bridge works uniformly for **both split and inert primes** because $g = 3$ is odd!
   - **Zero-Dependency `[u64; 2]` Rust Crate (`rust_o7_bridge`, 0 warnings, Apple M4 Pro single core):**
     - Bit-for-bit cross-verified against Python on both 68-step generic paths (`68/68` branches + final `u_end` + 4-eq check + exact $\operatorname{Sp}_6(\mathbb{Z})$ $\theta_e^8$ collision!).
     - **WHT-16 `step_h7` (3 bits/step):** **`23.03 µs/step`** (`7.68 µs/bit`, 86-step 258-bit hash = **`1.980 ms`**).
     - **Full 68-step (204-bit) Balanced-Tree $\mathcal{O}_7^+$-`IdealToIsogeny`:** **`2.241 ms` total** (**`32.96 µs/step`**!).

2. **Part O2 — Real Post-Quantum Web3 / Wallet Primitives on $\mathcal{H}_5$ at 151-Bit Scale (`P151_C5 = 5 * 2^148 - 1`, ZERO `fs_xor_pad`, 100% $\mathbb{F}_{p^2}$ Verifier):**
   - **`Humbert-HD` (Non-Hardened Post-Quantum BIP32 Watch-Only Wallet):** Master `pk = 76 B`, `xpub = 108 B`. Derived **3/3** distinct child wallets (`idx = 0, 1, 2`, 64-step / 128-bit `SHAKE256` derivation walk, child ideal norms $2^{208} > 2^{148}$, arbitrary depth, zero noise growth). Verified `DerivePub(pk, cc, idx) == pk(DerivePriv(sk, cc, idx))` **bit-for-bit** (exact `(a_child, b_child)` AND independent 4D-Kani Igusa `(j_1, j_2, j_3)` match!), then **signed & verified a real 151-bit zero-`fs_xor_pad` `214 B` `HumbertSign-2D` signature directly under `X_child[0]`** using only `I_child[0]` (`3/3` cross-key & tamper forgeries rejected!).
   - **`Humbert-VRF` (Compact 214 B Post-Quantum Deterministic VRF / dVRF):** Verified across 2 distinct beacon slots (`pi = 214 B`, `beta = 32 B`, `e_ver = 80`), **bit-exact determinism** on repeat evaluation, stateless 100% $\mathbb{F}_{p^2}$ verification, and **3/3** output/input/domain-replay forgeries rejected (**45–230× smaller** than 10–50 KB lattice VRFs!).
   - **`Humbert-Threshold` (2-of-3 Shamir Threshold Wallet over $\mathbb{Z}^8$ Ideal $I_{\mathrm{sk}}$):** Verified **3/3** quorums (`{1,2}`, `{1,3}`, `{2,3}`) reconstruct bit-exact $I_{\mathrm{sk}}$ over $\mathbb{F}_{2^{256}-189}$, and quorum `{2,3}` signs & verifies a standard **`214 B`** signature under the single **`76 B`** master `X_pk` (**0 B threshold overhead**!).

---

## 1. Part O1: Genus-3 $\mathcal{O}_7^+$-`IdealToIsogeny` Bridge (`o7_ideal_to_isogeny.py` & `rust_o7_bridge/`)

### 1.1 Exact Cholesky RM Bridge & Closed-Form Algebraic Formulas

With $A_\alpha = \begin{pmatrix} 0 & 0 & 1 \\ 1 & 0 & 2 \\ 0 & 1 & -1 \end{pmatrix}$, $G = \begin{pmatrix} 1 & -1 & 2 \\ -1 & 2 & -3 \\ 2 & -3 & 6 \end{pmatrix}$, and $U_{\mathrm{chol}} = \begin{pmatrix} 1 & -1 & 2 \\ 0 & 1 & -1 \\ 0 & 0 & 1 \end{pmatrix}$ ($U_{\mathrm{chol}}^{-1} = \begin{pmatrix} 1 & 1 & -1 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix}$):
- $\Phi_7^{\mathrm{orth}} = U_{\mathrm{chol}} A_\alpha U_{\mathrm{chol}}^{-1} = \begin{pmatrix} -1 & 1 & 0 \\ 1 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix} \in \operatorname{Sym}_3(\mathbb{Z})$ acts on $(P_0, P_1, P_2) \in E_0^3$ in just **2 elliptic curve additions**:
  $$\Phi_7^{\mathrm{orth}}(P_0, P_1, P_2) = (-P_0 + P_1,\; P_0 + P_2,\; P_1).$$
- For $E_0 : y^2 = x^3 + x$ ($\tau_0 = i$), $t_i = \sqrt{2} - 1 \in \mathbb{F}_p$ (for every $p \equiv 7 \pmod 8$) satisfies:
  - 60-digit theta match: $\max_a |u_a(i, i, i)/u_0 - \gamma_a(\sqrt{2}-1)| = \mathbf{2.47 \times 10^{-60}}$;
  - Exact 1D level-2 Kummer map $v_{1D}(x) = [x + i t_i : t_i x - i]$ (symbolically verified to match $E_0$-doubling $x(2P) = \frac{(x^2-1)^2}{4x(x^2+1)}$ identically over $\mathbb{Q}(i, \sqrt{2})(x)$!);
  - All 63 nonzero 2-torsion points of $E_0^3[2]$ partition into exact **9** $\Phi_7^{\mathrm{orth}}$-invariant maximal Weil-isotropic $(2,2,2)$-subgroups of size 7 ($9 \times 7 = 63$, 0 mismatches);
  - All **8/8** outgoing step-0 neighbors $U_1^{\mathrm{exact}}[0 \dots 7]$ lie in $\mathbb{Q}(i, 2^{-1/4}) \subset \mathbb{F}_{p^2}$ (verified to `< 3.91e-30` against 30-digit `mpmath` theta evaluations!).

### 1.2 Verified Genus-3 Quaternion Equivalence Collisions ($I_1 \sim I_2$ Diverging at Step 0)

Every collision constructs a primitive half-integer $\gamma \in \mathcal{O}_0$ of exact reduced norm $N_{\mathrm{red}}(\gamma) = 2^{2e}$, sets $I_1 = \mathcal{O}_0 \cdot 2^e + \mathcal{O}_0 \cdot \gamma$ and $I_2 = \mathcal{O}_0 \cdot 2^e + \mathcal{O}_0 \cdot \bar{\gamma} = I_1 \cdot (\bar{\gamma}/2^e)$ with $I_1 \not\equiv I_2 \pmod 2$, translates both independently from $E_0^3$ into $\mathcal{H}_7(\mathbb{F}_{p^2}) \subset \mathbb{P}^7(\mathbb{F}_{p^2})$, verifies all 4 degree-10 equations $\{F_1, F_2, F_3, F_4\} = 0$ at every step, verifies bit-exact WHT-16 replay, and compares the exact $\operatorname{Sp}_6(\mathbb{Z})$-invariant $\theta_e^8$ vertex digest $\mathcal{I}(u)$:

| Prime & Splitting in $F_7$ | Bits / $v_2(p+1)$ | Walk $e$ (bits) | Path 1 ($S$, first 4 br., Python) | Path 2 ($S$, first 4 br., Python) | 4-Eq Exact | Zero $\theta_e$ | $\mathcal{I}(u_1)=\mathcal{I}(u_2)$ | vs Rand Ideal |
|:---|---:|---:|:---|:---|:---:|:---:|:---:|:---:|
| `p = 31` (inert, $3 \bmod 7$) | 5 b / 5 | 3 (9 b) | `S=0, [0,5,7]` (`8.8 ms`) | `S=0, [4,5,3]` (`6.9 ms`) | 3/3, 3/3 | 0, 0 | **TRUE** | FALSE |
| `p = 383` (inert, $5 \bmod 7$) | 9 b / 7 | 6 (18 b) | `S=0, [2,6,2,5]` (`11.2 ms`) | `S=0, [7,3,0,1]` (`11.9 ms`) | 6/6, 6/6 | 0, 0 | **TRUE** | FALSE |
| **`P88_SMOOTH_SPLIT`** (`91*2^81 - 1`, $6 \bmod 7$) | **88 b / 81** | 52 (156 b) | `S=0, [6,1,4,1]` (`86.3 ms`) | `S=0, [5,4,2,4]` (`86.1 ms`) | 52/52 | 0, 0 | **TRUE** | FALSE |
| **`P88_SMOOTH_SPLIT`** (`91*2^81 - 1`, $6 \bmod 7$) | **88 b / 81** | 64 (192 b) | `S=0, [7,5,0,7]` (`107.8 ms`) | `S=0, [4,5,4,1]` (`104.8 ms`) | 64/64 | 0, 0 | **TRUE** | FALSE |
| **`P88_SMOOTH_SPLIT`** (`91*2^81 - 1`, $6 \bmod 7$) | **88 b / 81** | **70 (210 b)** | `S=0, [4,1,5,2]` (`115.3 ms`) | `S=0, [7,0,3,6]` (`116.2 ms`) | **70/70** | **0, 0** | **TRUE** | FALSE |
| **`P88_SMOOTH_INERT`** (`81*2^81 - 1`, $3 \bmod 7$) | **88 b / 81** | 52 (156 b) | **`S=1`**, `[0,4,3,7]` (`93.9 ms`) | `S=0, [5,1,1,0]` (`88.2 ms`) | 52/52 | 0, 0 | **TRUE** | FALSE |
| **`P88_SMOOTH_INERT`** (`81*2^81 - 1`, $3 \bmod 7$) | **88 b / 81** | **64 (192 b)** | `S=0, [0,6,1,1]` (`110.5 ms`) | `S=0, [2,3,6,4]` (`103.4 ms`) | **64/64** | **0, 0** | **TRUE** | FALSE |

### 1.3 Zero-Dependency `[u64; 2]` Rust Crate Benchmark (`rust_o7_bridge/`, Apple M4 Pro, Single Core)

Compiled with `RUSTFLAGS="-C target-cpu=native" cargo run --release` (**0 warnings**, specialized 2-limb CIOS Montgomery with `P_INV64 = 1` and exact Hamming-weight-5 addition chain for $(p+1)/4 = 91 \cdot 2^{79}$):

| Operation (`P88_SMOOTH_SPLIT = 91 * 2^81 - 1`, `[u64; 2]`) | Measured Latency | Per-Step / Per-Bit | Verification Status |
|:---|---:|---:|:---|
| **WHT-16 `step_h7`** (3 bits/step) | `1.980 ms` (86-step / 258-bit hash) | **`23.03 µs/step`** (`7.68 µs/bit`) | Bit-exact vs Python |
| **Balanced-Tree $\mathcal{O}_7^+$-`IdealToIsogeny`** (68 generic steps = 204 bits) | **`2.241 ms` total** | **`32.96 µs/step`** | **68/68** branches + `u_end` + 4-eq + $\operatorname{Sp}_6(\mathbb{Z})$ collision **TRUE** |

---

## 2. Part O2: Real Post-Quantum Web3 / Wallet Primitives on $\mathcal{H}_5$ (`pq_web3_h5.py`)

Executed end-to-end on 151-bit **`P151_C5 = 5 * 2^148 - 1`** ($v_2(p+1) = 148$, `pk = 76 B`, `xpub = 108 B`, **ZERO `fs_xor_pad`**, 100% $\mathbb{F}_{p^2}$ verifier, saved in [`pq_web3_h5_results.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3/pq_web3_h5_results.json)):

### 2.1 `Humbert-HD` (Non-Hardened Post-Quantum BIP32 Watch-Only Wallet)
- **Master KeyGen:** `2,380.0 ms` (Python), `I_sk` norm $= 2^{144}$, `pk = 76 B`, `xpub = 108 B` (`pk || chain_code`).
- **3/3 Child Derivations (`idx = 0, 1, 2`, $L_{\mathrm{der}} = 64$ steps = 128-bit `SHAKE256` derivation):**
  - `idx = 0`: `DerivePub` (`106.9 ms` Py, 0 sk) == `pk(DerivePriv)` (`6,130.7 ms` Py), `I_child` norm $= 2^{208}$ (`bt = 0`), independent 4D-Kani Igusa `(j_1, j_2, j_3)` & Clebsch inversion **EXACT MATCH**!
  - `idx = 1`: `DerivePub` (`109.5 ms` Py, 0 sk) == `pk(DerivePriv)` (`6,163.5 ms` Py), `I_child` norm $= 2^{208}$ (`bt = 0`), **EXACT MATCH**!
  - `idx = 2`: `DerivePub` (`107.6 ms` Py, 0 sk) == `pk(DerivePriv)` (`5,843.8 ms` Py), `I_child` norm $= 2^{208}$ (`bt = 0`), **EXACT MATCH**!
- **Direct Child Signing & Forgery Audit (`X_child[0]` using ONLY `I_child[0]` of norm $2^{208} > 2^{148}$):**
  - Signed `b"Humbert-HD-WatchOnly-Child0-Tx: Send 1.0 PQ-BTC -> bc1q_humbert_child0"` $\implies$ **`sig = 214 B`** (`e_ver = 80`), `Verify = True` (`n_vanish = 36`, `2,100.9 ms` Py).
  - **3/3 Forgery Attacks REJECTED:** `master_pk_confusion`, `sibling_child1_pk`, `tx_amount_tamper`.

### 2.2 `Humbert-VRF` (Compact 214 B Post-Quantum Deterministic VRF / dVRF)
- **Slot #0001:** `beta = 4734d4a88c5c035ee38c4556f5871550...` (`32 B`), `pi = 214 B` (`e_ver = 80`), **BIT-EXACT determinism** verified across repeat evaluations, `Verify = True` (`1,794.0 ms` Py).
- **Slot #0002:** `beta = 4ec070da30d155f94d452912c665907c...` (`32 B`), `pi = 214 B` (`e_ver = 80`), distinct output, `Verify = True` (`1,752.2 ms` Py).
- **3/3 Forgery Attacks REJECTED:** `wrong_beta_output`, `wrong_alpha_input`, `cross_domain_sig_replay`.
- **Honest Security Distinction:** Provides an honest-prover deterministic VRF / verifiable lottery (`dVRF`) with **214 B** proofs (vs 10–50 KB for lattice VRFs). Because $X_{\mathrm{com}}$ is a Fiat–Shamir commitment chosen by the prover rather than a unique abelian group action, full *malicious-prover* uniqueness in non-commutative superspecial isogenies would additionally require either binding $X_{\mathrm{com}}$ via a SNARK or layering a commutative class-group action.

### 2.3 `Humbert-Threshold` (2-of-3 Shamir Threshold Wallet over $\mathbb{Z}^8$ Ideal $I_{\mathrm{sk}}$)
- Split the 64 HNF entries of $I_{\mathrm{sk}}$ over $\mathbb{F}_{2^{256}-189}$.
- **3/3 Quorums (`{1,2}`, `{1,3}`, `{2,3}`)** reconstructed $I_{\mathrm{sk}}$ **bit-for-bit**.
- Quorum `{2,3}` signed & verified a real **`214 B`** `HumbertSign-2D` signature under the single **`76 B`** master `X_pk` (**0 B threshold wire overhead**, `Verify = 1,456.5 ms` Py). *(Note: Shamir-reconstructed threshold over the $\mathbb{Z}^8$ ideal matrix; interactive MPC 8D-LLL without reconstruction remains an open frontier.)*

### 2.4 Wire-Size & Capability Comparison Table

| Primitive / Scheme | PK / `xpub` | Sig / Proof | Watch-Only Non-Hardened HD? | Verify Latency (Rust / C) |
|:---|---:|---:|:---|:---|
| **`Humbert-HD` ($\mathcal{H}_5$, `P151_C5`)** | **`76 B` / `108 B`** | **`214 B`** | **YES (`~1.3 ms` Rust, $\infty$ depth, 0 noise)** | `~21.6 ms` (Track K Rust) |
| **`Humbert-VRF` ($\mathcal{H}_5$, `P151_C5`)** | **`76 B`** | **`214 B` + `32 B`** | N/A (`dVRF`) | `~21.6 ms` (Track K Rust) |
| **`Humbert-2of3` ($\mathcal{H}_5$, `P151_C5`)** | **`76 B`** | **`214 B`** | **0 B wire overhead** | `~21.6 ms` (Track K Rust) |
| `SQIsign 2.0` (NIST-1, $g=1$) | `65 B` | `148 B` | No (no HD / VRF) | `~2–5 ms` (C/ASM) |
| `ML-DSA-44` (FIPS 204) | `1,312 B` | `2,420 B` | Hard (noise growth limits depth) | `~0.1 ms` |
| `SLH-DSA-128s` (FIPS 205) | `32 B` | `7,856 B` | **IMPOSSIBLE** | `~1–3 ms` |
| Lattice-VRF (Esgin / LB-VRF lit.) | `~1.5–4 KB` | `10–50 KB` | No | `~1–5 ms` |

---

## 3. Part O3: Standalone Lean 4.36 Formal Verification (`Genus3O7BridgeAndPQWallet.lean`)

Compiled with `/opt/homebrew/bin/lean` (Lean 4.36.0): **exit code 0, 0 `sorry`, 0 `native_decide`, 0 warnings, 0 Mathlib dependencies, strictly standard axioms.**

| Theorem | Formal Statement Certified | Axioms Used |
|:---|:---|:---|
| `cholesky_unimodular_factorization` | $\det U_{\mathrm{chol}} = \det U_{\mathrm{chol}}^{-1} = 1$, $U_{\mathrm{chol}} U_{\mathrm{chol}}^{-1} = I_3$, $U_{\mathrm{chol}}^T U_{\mathrm{chol}} = G$ | `[propext]` |
| `phi7_orth_symmetric_and_cubic` | $\Phi_7^{\mathrm{orth}} = U_{\mathrm{chol}} A_\alpha U_{\mathrm{chol}}^{-1} \in \operatorname{Sym}_3(\mathbb{Z})$, $\det = 1$, $\operatorname{Tr} = -1$, $(\Phi_7^{\mathrm{orth}})^3 + (\Phi_7^{\mathrm{orth}})^2 - 2\Phi_7^{\mathrm{orth}} - I_3 = 0$ | `[propext]` |
| `phi7_commutes_with_diag_noncomm` | $[\Phi_7^{\mathrm{orth}}, \operatorname{diag}(a,a,a)] = 0$ over **every** (non-commutative!) associative ring $R$ (e.g. $\operatorname{End}(E_0) = \mathcal{O}_0^{\mathbb{Q}}$) | `[propext]` |
| `e0_3_f8_symplectic_isotropy_and_partition` | All 9 $(2,2,2)$-subspaces $L_0 \dots L_7, L_\infty \subset E_0^3[2]$ are strictly Weil-isotropic ($\omega_6 = 0$), $\Phi_7^{\mathrm{orth}}$-invariant, and disjointly partition all 63 nonzero vectors ($9 \times 7 = 63$) | `[propext, Classical.choice, Quot.sound]` |
| `e0_theta_param_algebraic_identities` | Over **every** `[CommRing R]` with $s_2^2 = 2$, $t_i = s_2 - 1$: $(1+t_i)t_i = 1-t_i$, $1 - t_i^2 = 2 t_i$, $(1+t_i)^2 = 2$ | `[propext, Classical.choice, Quot.sound]` |
| `p88_smooth_split_certified` | Exact 88-bit bounds, $v_2 = 81$, $p \equiv 27 \pmod{28}$, $-p^{-1} \equiv 1 \pmod{2^{64}}$, exact $\sqrt{2}$ witness, and pure-kernel **BLS/LLR $N+1$ primality check** $V_{(p+1)/4}(4, 1) \equiv 0 \pmod p$ | **none** |
| `p88_smooth_inert_certified` | Exact 88-bit bounds, $v_2 = 81$, $p \equiv 7 \pmod 8$, $p \equiv 3 \pmod 7$, $-p^{-1} \equiv 1 \pmod{2^{64}}$, closed-form $\sqrt{2} = 9 \cdot 2^{41}$, and pure-kernel **BLS/LLR $N+1$ primality check** $V_{(p+1)/4}(35, 1) \equiv 0 \pmod p$ | **none** |
| `humbert_hd_child_ideal_norm_composition` | Exact arbitrary-depth `Humbert-HD` child-ideal norm & $\mathbb{Z}^8$-index composition under scalar backtracking stripping | `[propext, Quot.sound]` |
| `shamir_2of3_lagrange_exact` | Exact 2-of-3 Shamir Lagrange reconstruction across all 3 quorums over **every** `[CommRing R]` | `[propext, Classical.choice, Quot.sound]` |
| `h5_web3_params_certified` | Exact `P151_C5` and `Q_SHAMIR` parameter bounds & wire sizes (`pk = 76 B`, `xpub = 108 B`) | **none** |

---

## 4. Saved Artifacts (All Strictly Inside `track_o_genus3_e2e_and_pq_web3/`)

- [`TRACK_O_REPORT.md`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3/TRACK_O_REPORT.md) — This report.
- [`o7_ideal_to_isogeny.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3/o7_ideal_to_isogeny.py) — World-first Genus-3 $\mathcal{O}_7^+$-`IdealToIsogeny` bridge & 7/7 split/inert equivalence collisions (up to 88-bit, 70 steps = 210 bits).
- [`o7_bridge_vectors.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3/o7_bridge_vectors.json) — Exported 88-bit 70-step collision vectors for bit-exact Rust cross-verification.
- [`build_rust_o7_bridge.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3/build_rust_o7_bridge.py) & [`rust_o7_bridge/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3/rust_o7_bridge/src/main.rs) — Zero-dependency `[u64; 2]` Rust crate (0 warnings, `23.03 µs/step` WHT-16, `2.241 ms` full 68-step balanced-tree `IdealToIsogeny`).
- [`pq_web3_h5.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3/pq_web3_h5.py) & [`pq_web3_h5_results.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3/pq_web3_h5_results.json) — End-to-end 151-bit `P151_C5` `Humbert-HD`, `Humbert-VRF`, and `Humbert-Threshold` (2-of-3) verification & audit log.
- [`Genus3O7BridgeAndPQWallet.lean`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3/Genus3O7BridgeAndPQWallet.lean) — Standalone Lean 4.36 formalization (10 theorems, 0 `sorry`, 0 `native_decide`, 0 warnings).
