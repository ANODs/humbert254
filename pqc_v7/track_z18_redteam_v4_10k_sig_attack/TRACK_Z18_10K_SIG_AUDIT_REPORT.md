# Track Z18 — 10,000-Signature Hostile Statistical, ML & Lattice Cryptanalysis of Compiled Rust `HumbertSign-2D v4` (`P208_C3`)

**Audit Directory:** [`track_z18_redteam_v4_10k_sig_attack/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z18_redteam_v4_10k_sig_attack/)  
**Audited Source (Read-Only, Unmodified):** [`humbert_v4.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z13_hybrid_mldsa_humbertsign_sdk/humbert_hybrid_sdk/src/humbert_v4.rs) · [`e2e_rust_signer.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z13_hybrid_mldsa_humbertsign_sdk/humbert_hybrid_sdk/src/humbert_core/e2e_rust_signer.rs) · [`o5_signer_core.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z13_hybrid_mldsa_humbertsign_sdk/humbert_hybrid_sdk/src/humbert_core/o5_signer_core.rs)  
**Reproducible Harness & Analyzer:** [`rust_v4_sampler/src/main.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z18_redteam_v4_10k_sig_attack/rust_v4_sampler/src/main.rs) · [`analyze_10k_v4_sigs.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z18_redteam_v4_10k_sig_attack/analyze_10k_v4_sigs.py)  
**Raw Evidence:** [`track_z18_cryptanalysis_results.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z18_redteam_v4_10k_sig_attack/output/track_z18_cryptanalysis_results.json) · [`generation_summary.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z18_redteam_v4_10k_sig_attack/output/generation_summary.json) · [`keys_meta.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z18_redteam_v4_10k_sig_attack/output/keys_meta.json) · [`generation.log`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z18_redteam_v4_10k_sig_attack/output/generation.log) · [`analysis.log`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z18_redteam_v4_10k_sig_attack/output/analysis.log)

---

## 1. Executive Summary & Honest Verdict

We generated **14,000 real, full-cold compiled Rust signatures** (`P208_C3 = 3·2²⁰⁶ - 1`, 12 cores on Apple M4 Pro, `401.3 s` total) with a built-in bit-exact wire parity self-test (`5/5` byte-identical to unmodified `track_z13::sign_full`) and full stateless verification of **12,000 / 12,000 `v4` signatures** (`10,000` `SK_1` + `2,000` `SK_2`, `0` commitment restarts, `100.00%` `e_ver = 125`, `215 B` wire):

| Dataset | Algorithm / Key | Count | Verified | Wall Time (12T) | Purpose |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **Dataset A** | Compiled Rust `v4` (`ZK-NIST-64`), `SK_1` (`0x11..11`) | `10,000` | `10,000 / 10,000` | `290.1 s` (`34.5 sig/s`) | Primary white-box, wire, Nguyen–Regev & `E_COM` audit |
| **Dataset B** | Compiled Rust `v4` (`ZK-NIST-64`), `SK_2` (`0x22..22`) | `2,000` | `2,000 / 2,000` | `56.7 s` (`35.3 sig/s`) | Cross-key distinguisher & key-independence audit |
| **Dataset C1** | Compiled Rust `v3` (plain LLL, `e_ver ∈ {107,108}`), `SK_1` | `1,000` | `1,000 / 1,000` | `26.4 s` (`37.9 sig/s`) | `v3` positive control (generic key) |
| **Dataset C2** | Compiled Rust `v3` (plain LLL, `e_ver ∈ {107,108}`), `SK_2` | `1,000` | `1,000 / 1,000` | `26.8 s` (`37.3 sig/s`) | `v3` cross-key positive control |
| **Dataset D** | Compiled Rust `v3` & `v4` responses on `O_0` cusp (`e_sk = 0`) | `1,000` | `999 v3` / `1,000 v4` | `1.2 s` | Track Z1 extreme-cusp positive control |

### Bottom-Line Security Verdict (Zero Hype)

1. **Black-Box Wire & Secret-Key Indistinguishability — PASS (0 secret-key leaks detected across 10,000 signatures):**
   - **No secret-key recovery or cross-key distinguishability** was found on the `215`-byte wire (`Test 2` & `Test 3`): all `1,698` unconstrained wire bits pass Bonferroni uniformity (`max |z| = 3.920`, Bonferroni `p = 0.150`, `z`-score KS vs $\mathcal{N}(0,1)$ `p = 0.810`), `M mod 2` matches exact 60-state uniform $\mathrm{SL}_2(\mathbb{F}_4)$ (`χ² = 56.76, p = 0.559`), and every cross-key ML/statistical classifier (`SK_1` vs `SK_2`, stripped of `pk`) sits at random chance (`46.8%–51.0%` acc, `AUC = 0.467–0.504`, Hotelling $T^2$ `p = 0.293–0.953`, univariate 215-byte Bonferroni `p = 1.000`).
   - **Track Z1 `v3 -> v4` secret-key leak elimination is confirmed in compiled Rust (`Test 1`):** our exact analyzer re-detected the `v3` leak on `SK_1` vs `O_0` cusp at **`Welch t = -8.077` (`p = 1.13e-15`, `KS D = 0.1617`, `Δ = +0.2523 b` matching exact $2^{1/4} = +0.250\text{ b}$ theory, `999/1000` cusp success, `e_ver` leaking `{107:943, 108:51, 109:5}`)** — and confirmed that compiled Rust `v4` collapses it to noise (**`t = +1.347, p = 0.178`, `1000/1000` success, constant `e_ver = 125`**), while `v4` `SK_1` vs `SK_2` gives **`Tr(q_resp)` `t = +0.055` (`p = 0.956`), `KS p = 0.710`** and matches exact truncated $\chi^2_8$ (`KS p = 0.581`).
   - **Zero secret-basis alignment in Nguyen–Regev attacks (`Test 4`):** public 8D `M` has isotropic covariance (`κ = 1.1117`, Wishart `p = 0.124`) and exact uniform hypercube kurtosis (`1.774–1.808` vs `9/5 = 1.800`); white-box 8D `gamma_ortho` shows zero PCA or 4th-moment alignment with `SK_1`'s true `I_sk` or `O_sk` LLL bases (`max |cos| = 0.764 / 0.738` vs random-frame null `median = 0.797, p95 = 0.902`).

2. **HOWEVER — Our 10,000-Signature Audit Uncovered THREE REAL Defects Blocking Formal End-to-End Statistical HVZK:**

| # | Severity | Real Finding (Compiled Rust `track_z13` `v4`) | Observed Statistical Evidence ($N = 10{,}000$) | Secret-Key Dependent? | Concrete Fix |
| :-: | :--- | :--- | :--- | :--- | :--- |
| **F1** | **HIGH (New Implementation Bug!)** | **`fp_stage1_lll_8d` early-stall bypasses `exact_integer_lll_8d`** because [`o5_signer_core.rs:1990`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z13_hybrid_mldsa_humbertsign_sdk/humbert_hybrid_sdk/src/humbert_core/o5_signer_core.rs#L1986-L2003) only falls back when `max_bs > C_GS_NIST64 = 131,072` instead of `> 16.0`. | **`8.34%`** (`834/10,000` `SK_1`; `8.55%` `SK_2`) enter Klein–GPV unreduced (`max_bs` up to `130,897`; `|z|` explodes `150,000×` to `10⁸–10¹⁰`), corrupting `f64` GS: on those `834` sigs, **`κ = 3.2774` (`p < 5e-4`)**, **`coord 0` collapses `-19.98σ` (`p = 7.65e-73`)**, **`Tr/s²` drops `-5.08σ` (`p = 4.55e-7`)**; drags pooled `10k` to **`κ = 1.1354` (`p = 0.0030`)** & `coord 0` **`-5.89σ` (`p = 3.87e-9`)**. | **No** (same rate `8.34%` vs `8.55%` on `SK_1`/`SK_2`; collapses public scalar axis `1`, not `I_sk`; invisible on wire `Bonf p = 1.0`). Violates formal `δ_coord = 2⁻⁴⁰` HVZK! | **1-line fix** in `o5_signer_core.rs:1990`: trigger `exact_integer_lll_8d` whenever `max_bs > 16.0` (`< 0.05 ms` avg). |
| **F2** | **MEDIUM-HIGH (Stronger Than Track Z1 Noted!)** | **`NU_RATIO_CAP = 0.85` AND Brahmagupta Qlapoti rejection** in Stage S4 ([`e2e_rust_signer.rs:2754-2768`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z13_hybrid_mldsa_humbertsign_sdk/humbert_hybrid_sdk/src/humbert_core/e2e_rust_signer.rs#L2754-L2768)) & `precompute_commitment` (`:141-162`) heavily bias BOTH `X_com` and **published `X'_aux`** toward $E_0^2$. | On **published `X'_aux`**: `6.25%` rejected by `>0.85` + **`27.83%` rejected by Qlapoti below `0.85`** ⇒ **`t = -21.28` (`p = 2.46e-99`), `KS p = 1.37e-58`, `Δ_TV = 0.1144`**. **New discovery:** even strictly below `0.85`, Qlapoti failure *alone* causes **`t = -10.48` (`p = 1.24e-25`, `KS p = 5.35e-23`)**! Raising `NU_RATIO_CAP` alone will NOT fix this! | **No** (`SK_1` vs `SK_2` `nu_ratio_aux` `t = -0.099, p = 0.921`; black-box `A_aux` KS `p ≥ 0.306`). Breaks **unbounded** HVZK in `O(1)` sigs (`Δ_TV = 0.114`). | Sample ONE uniform `I'_aux` and solve Qlapoti on *that fixed* ideal using `find_top_odd_nus_in_ideal` (do not resample `I'_aux` on failure). |
| **F3** | **MEDIUM (Formal Mixing Gap)** | **Single-step `E_COM = 202`** ([`fp4_limb.rs:1270`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z13_hybrid_mldsa_humbertsign_sdk/humbert_hybrid_sdk/src/humbert_core/fp4_limb.rs#L1270)) is shorter than $\log_4 |\mathcal{H}_5| \approx 204.1$. | Graph coverage **$\le 1.628\%$** of $\mathcal{H}_5$ (`2^{402.32} / 2^{408.26}` ⇒ unbounded `Δ_TV ≥ 0.9837` on verifier-recovered `X_com`). **Empirically undetected** on `10,000` sigs: raw `E_COM=202` vs `E_CH=266` `nu_ratio` `t = -0.140` (`p = 0.888`, `KS p = 0.297`); `0` collisions; all cross-correlations Bonferroni `p = 0.428`. | **No** (independent of `SK`; 64-step challenge walk washes out `nu_ratio_com`: `r = +0.0028, p = 0.777`). | Upgrade offline `precompute_commitment` to a 2-step walk of total length `≥ 268` (`0 B` wire overhead). |

---

## 2. Detailed Test-by-Test Cryptanalysis Results

### Test 1 — White-Box Response Distribution vs Track Z1 Ideal, `v3` Positive Control & `NU_RATIO_CAP = 0.85` Audit

#### 1A. Positive Control Confirmation (`v3` Plain LLL vs `v4` Klein–GPV on Compiled Rust)

| Comparison | `Tr(q_resp)` Metric | Mean (`Key A` vs `Key B`) | Welch `t` (`p`-value) | 2-Sample KS `D` (`p`-value) | `N(q_resp)` Welch `t` (`p`) | `e_ver` Distribution | Verdict |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`v3` Positive Control: `SK_1` (`1k`) vs `O_0` cusp (`999`)** | `log2(Tr)` | `105.4480` vs `105.7003` (`+0.2523 b`) | **`-8.077`** (`1.13e-15`) | **`0.1617`** (`6.38e-12`) | **`-8.188`** (`4.69e-16`) | `SK_1`: `{107:1000}` / `O_0`: `{107:943, 108:51, 109:5}` + **1 fail** | ❌ **LEAK RE-DETECTED** |
| **`v4` Audited: `SK_1` (`10k`) vs `O_0` cusp (`1k`)** | `log2(Tr)` | `124.0177` vs `123.9927` (`-0.0250 b`) | **`+1.347`** (`0.178`) | `0.0348` (`0.217`) | `+1.209` (`0.227`) | Strictly `125` (`10,000` & `1,000`, `0` fails) | ✅ **LEAK ELIMINATED** |
| **`v3` Control: `SK_1` (`1k`) vs `SK_2` (`1k`)** | `log2(Tr)` | `105.4480` vs `105.4067` | `+1.343` (`0.179`) | `0.0350` (`0.573`) | `+1.359` (`0.174`) | `SK_1`: `{107:1000}` / `SK_2`: `{107:999, 108:1}` | Generic random pair |
| **`v4` Audited: `SK_1` (`10k`) vs `SK_2` (`2k`)** | `Tr / s²` | `6.9488` vs `6.9455` | **`+0.055`** (`0.956`) | `0.0171` (`0.710`) | `+0.096` (`0.923`) | Strictly `125` (`10,000` & `2,000`) | ✅ **INDISTINGUISHABLE** |

*Note on `v3` `t = -8.08` vs Track Z1's `t = -10.88`:* Both measure the exact same **`+0.252 b`** shift (`2^{1/4}` extra-unit packing on $\mathcal{O}_0$, matching Track Z1's `+0.250 b` theory). Here the full compiled `v3` signer allows `e_ver ∈ {107, 108, 109}` (giving slightly larger variance on the 56 cusp samples with `e_ver > 107`); `KS D = 0.1617` (`p = 6.38e-12`) matches Track Z1's `KS D = 0.1620` (`p = 7.22e-12`) to three decimal places, and the `1/1000` singular-subspace failure on `O_0` cusp also reproduced identically.

#### 1B. `v4` (`10,000` `SK_1` & `2,000` `SK_2`) vs Track Z1 Theoretical Distributions

- **`Tr(q_resp) / s²`:** Theory truncated $\chi^2_8$ on `[2.5, 12.0]` has mean `6.9665` (prime-density tilted: `6.9706`), std `2.4491`.
  - Observed `SK_1` (`10,000`): mean **`6.9488`** (well-reduced `9,166`: **`6.9861`**; poorly-reduced `834`: **`6.5389`**, Welch `t = +5.078, p = 4.55e-7` — see Finding F1!), std `2.4341`, min `2.5017`, max `11.9995`.
  - 1-sample KS vs raw truncated $\chi^2_8$: `SK_1` `D = 0.0078` (**`p = 0.581`**), `SK_2` `D = 0.0132` (**`p = 0.873`**); vs prime-tilted $\chi^2_8$: `SK_1` `p = 0.471`, `SK_2` `p = 0.843`.
- **Balanced-wedge ratio `u = σ₁(q_resp) / Tr(q_resp)`:** 1-sample KS vs exact truncated $\mathrm{Beta}(2,2)$ on `[0.2764, 0.7236]`: `SK_1` `D = 0.0098` (**`p = 0.294`**), `SK_2` `D = 0.0228` (**`p = 0.248`**); `SK_1` vs `SK_2`: `t = +0.962` (`p = 0.336`, `KS p = 0.271`).
- **`gpv_tries` (runtime side-channel check):** `SK_1` mean `156.10` (median `107`, p95 `466`, max `1,447`) vs `SK_2` mean `151.56` ⇒ `Welch t = +1.252` (`p = 0.211`), `KS p = 0.669`.
- **8D `gamma_ortho_8d` coordinates (`SK_1` vs `SK_2`):** across all 8 coordinates, `max |t| = 1.633` (`coord 1`, `p = 0.103`), `min KS p = 0.183` — zero inter-key shift. *(However, within BOTH `SK_1` and `SK_2`, `coord 0` has reduced variance `0.816` vs `~0.880` due to Finding F1; see Test 4!)*

#### 1C. Ruthless `NU_RATIO_CAP = 0.85` & Brahmagupta Qlapoti Rejection Audit (`Dataset A`, `10,000` Sigs)

| Stage / Ideal | Total Trials (`mean/sig`) | Rejected by `> 0.85` Cap | Rejected by Qlapoti (`≤ 0.85`) | Accepted vs Raw First Mean (`std`) | Accepted vs Raw First Welch `t` (`p`) | Accepted vs Raw First KS `D` (`p`) | Hist `Δ_TV` | **Below-`0.85` Only** Qlapoti Bias `t` (`p`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Commitment `X_com`** | `14,899` (`1.490`) | `921` (**`6.18%`**) | `3,978` (**`28.46%`**) | `0.5565 (0.1337)` vs `0.6045 (0.1750)` | **`-21.768`** (`8.99e-104`) ❌ | **`0.1139`** (`6.91e-57`) ❌ | **`0.1122`** | **`-11.352`** (`9.06e-30`) ❌ |
| **Public Aux `X'_aux`** | `14,779` (`1.478`) | `923` (**`6.25%`**) | `3,856` (**`27.83%`**) | `0.5564 (0.1334)` vs `0.6029 (0.1732)` | **`-21.283`** (`2.46e-99`) ❌ | **`0.1156`** (`1.37e-58`) ❌ | **`0.1144`** | **`-10.481`** (`1.24e-25`) ❌ |

- **Critical finding (`Finding F2`):** On published `X'_aux`, accepted `nu_ratio_aux` is hard-truncated at `0.8498` (raw unfiltered `p95 = 0.8798`, `max = 2.5732`), creating a **`-21.3σ` (`p = 2.46e-99`, `Δ_TV = 0.1144`)** bias toward $E_0^2$. **Crucially, even restricting strictly to ideals with `nu_ratio <= 0.85`, Qlapoti's `27.83%` failure rate causes an independent `-10.48σ` (`p = 1.24e-25`, `KS D = 0.0732, p = 5.35e-23`) downward skew** (`mean 0.5564` vs `0.5769`).
- **Key-independence check:** `SK_1` vs `SK_2` shows zero difference in `nu_ratio_com` (`t = +0.263, p = 0.792`), `nu_ratio_aux` (`t = -0.099, p = 0.921`), or `aux_tries` (`t = +0.802, p = 0.422`). Thus F2 is **key-independent** and computationally hidden behind the Endomorphism Ring problem, but breaks strict **statistical (unbounded) HVZK**.

---

### Test 2 — Black-Box Public Wire Uniformity (`215 B`, `1,720` Bits, `Dataset A`, `N = 10,000`)

#### 2A. Header Byte (`hdr`, Byte 0) & `e_ver`
- **`e_ver`:** Strictly constant `125` on **`10,000 / 10,000`** (`SK_1`) and **`2,000 / 2,000`** (`SK_2`); `e_off` bits `5..7` strictly `0`.
- **`u2_idx`:** Eliminated in `v4` canonical non-malleable `M` compression (`0` bits on wire).
- **`piv` (`bits 3..4`):** Observed counts **`[8058, 1942, 0, 0]`** (`80.58% / 19.42% / 0% / 0%`). Because $\det(M) \equiv -1 \equiv 1 \in \mathbb{F}_4^\times$, `piv` is the first-unit pivot of a uniform $\mathrm{SL}_2(\mathbb{F}_4)$ matrix (`|SL_2(F_4)| = 60`), whose exact theoretical distribution is **`[80%, 20%, 0%, 0%]`** (`piv ∈ {2, 3}` is algebraically impossible!). Goodness-of-fit vs exact $\mathrm{SL}_2(\mathbb{F}_4)$: **`χ² = 2.1025, p = 0.1471`** ✅.
- **`ch_factor` (`bit 2`):** `4,911 / 10,000 = 49.11%` (two-sided binomial vs `50%`: `p = 0.0767`) ✅.
- **`orient_idx` (`bit 1`):** `4,953 / 10,000 = 49.53%` (binomial vs `50%`: `p = 0.3524`) ✅.
- **`dual_step0_is4` (`bit 0`):** `2,030 / 10,000 = 20.30%` (binomial vs exact 5-regular $T_2$-graph `20.0%`: `p = 0.4533`) ✅.
- **Cross-key `hdr` (`SK_1` vs `SK_2`):** `χ² = 14.15, dof = 15, p = 0.5144` ✅.

#### 2B. Exhaustive Bit-Level Scan Across All `215 × 8 = 1,720` Wire Bit Positions
We classified all `1,720` bits into their exact protocol-theoretic null probabilities:
- **6 strict-zero bits** (`hdr` bits `4..7`, `M_comp` byte `198` padding bits `6..7`): **100% strictly `0`** (`0 / 60,000` ones) ✅.
- **16 protocol-constrained nonzero bits:**
  - `hdr` bit 0 (`dual_step0_is4`, exp `0.20`): `0.2030` (`z = +0.75`); `hdr` bit 3 (`piv` bit 0, exp `0.20`): `0.1942` (`z = -1.45`).
  - `A_aux` MSB bytes `26, 52, 78, 104`, bits `6 & 7` (8 bits; $p = 3 \cdot 2^{206} - 1 \implies \text{MSB} \in [0, 191]$, exact uniform-$\mathbb{F}_p$ `p_exp = 1/3`): all 8 observed in `[0.3304, 0.3381]`, `|z_theo| ≤ 1.01` ✅.
  - `M_comp` $\mathrm{SL}_2(\mathbb{F}_4)$ pivot LSBs (4 bits at wire positions `840, 965, 1090, 1215`, exact `p_exp = 8/15 = 0.53333`): all within `|z_theo| ≤ 1.50` ✅.
  - `dual_ch[0]` bits `0 & 1` (wire positions `1592, 1593`, forced `00` w.p. `1/5` ⇒ exact `p_exp = 0.40`): both within `|z_theo| ≤ 1.2` ✅.
- **All `1,698` unconstrained payload bits:**
  - Maximum raw `|z|` vs `0.5`: **`3.920`** at wire bit `320` (byte `40`, bit `0`, `p_obs = 0.4804`) ⇒ **Bonferroni `p = 0.1504`** (across `1,698` bits; `p = 0.1518` across all `1,714` active bits vs exact theory) ✅!
  - Global KS test of all `1,698` empirical $z$-scores against $\mathcal{N}(0, 1)$: **`D = 0.0154, p = 0.8096`** ✅!

#### 2C. Decoded `M` Modular Residues (`mod 2^k`) & High-Bit Uniformity, and `A_aux` $\mathbb{F}_{p^2}$ Uniformity
- **`M mod 2`:** All `60 / 60` elements of $\mathrm{SL}_2(\mathbb{F}_4)$ observed uniformly (**`χ² = 56.756, dof = 59, p = 0.5587`**) ✅. *(Note: testing individual `M` entry LSBs naively against `50/50` yields `p ~ 1e-15` because the uniform marginal of $\mathrm{SL}_2(\mathbb{F}_4)$ has `P(LSB=1) = 8/15 = 53.333%`; tested against `8/15`, all 8 entries have `p_obs ∈ [0.5302, 0.5408]`, `|z| ≤ 1.50`!)*
- **`M` upper low-bits `(entry >> 1) mod 2^{k-1}` (`k = 2, 4, 8`, independent of $\mathrm{SL}_2(\mathbb{F}_4)$):**
  - `mod 4` (bit 1): `min p = 0.1052`; `mod 16` (bits 1..3): `min p = 0.2219`; `mod 256` (bits 1..7): `min p = 0.0283` (Bonferroni across 8 entries `p = 0.227`) ✅.
- **`M` high bits (`m_decompressed_norm_f64` vs `Unif(0, 1)`):** Across all 8 entries, `KS p ∈ [0.0395, 0.9487]` (Bonferroni `p = 0.316`) ✅.
- **`A_aux` (`auxp_a.c0, auxp_a.c1, auxp_b.c0, auxp_b.c1` in $\mathbb{F}_p$):** 1-sample KS vs `Unif(0, 1)` gives `p = 0.710, 0.306, 0.959, 0.486`; max pairwise `|r| = 0.0202` ✅.

---

### Test 3 — Cross-Key Distinguisher (`SK_1` vs `SK_2`, Stripped of `pk`)

Evaluated on `2,000` held-out `SK_1` signatures (`8000..9999`) vs `2,000` `SK_2` signatures (`0..1999`), AND on message-matched `SK_1` (`0..1999`) vs `SK_2` (`0..1999`), using 5-fold stratified CV (standardization strictly inside each fold), clean 70/30 holdout (`1,400+1,400` train, `600+600` test), and multivariate Hotelling's $T^2$ (`null = 50.0% ± 0.79%` for `N=4,000`, `± 1.44%` for `N=1,200`):

| Feature Set (Stripped of `pk`) | Dim | 5-Fold LR (`C=0.01`) Acc / AUC (`p`) | 5-Fold Shrinkage LDA Acc / AUC (`p`) | 5-Fold Quad LR Acc / AUC (`p`) | Clean 70/30 Holdout LR Acc / AUC (`p`) | Hotelling $T^2$ (PCA-16) `p` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`F1` Public wire w/o `dual_ch` (`hdr, A_aux, M` + decoded)** | `223` | `48.63%` / `0.4840` (`0.080`) | `48.55%` / `0.4843` (`0.086`) | `50.03%` / `0.4986` (`0.882`) | `48.58%` / `0.4756` (`0.143`) | `0.9001` |
| **`F2` Full 215B public wire + decoded** | `239` | `48.53%` / `0.4803` (`0.031`*) | `48.53%` / `0.4805` (`0.033`*) | `49.58%` / `0.4951` (`0.592`) | `47.67%` / `0.4777` (`0.181`) | `0.9529` |
| **`F3` Decoded compact fields (`hdr, A_aux, M`)** | `24` | `49.23%` / `0.4969` (`0.732`) | `49.25%` / `0.4968` (`0.725`) | `49.98%` / `0.4992` (`0.928`) | `48.92%` / `0.4752` (`0.137`) | `0.6116` |
| **`F4` Public `M` only** | `110` | `48.93%` / `0.4927` (`0.423`) | `48.93%` / `0.4920` (`0.380`) | `51.63%` / `0.5155` (`0.090`) | `46.83%` / `0.4665` (`0.045`*) | `0.2931` |
| **`F5` Public `A_aux` only** | `108` | `48.40%` / `0.4836` (`0.073`) | `48.43%` / `0.4839` (`0.078`) | `49.05%` / `0.4848` (`0.096`) | `51.00%` / `0.5041` (`0.807`) | `0.8793` |
| **`F1` Matched messages (`msg_0..1999`, no `dual_ch`)** | `223` | `49.28%` / `0.4988` (`0.896`) | `49.33%` / `0.4992` (`0.932`) | `49.80%` / `0.4965` (`0.704`) | — | `0.8378` |
| **`F3` Matched messages (`msg_0..1999`, compact 24D)** | `24` | `49.60%` / `0.4989` (`0.905`) | `49.58%` / `0.4987` (`0.888`) | `49.75%` / `0.4980` (`0.827`) | — | `0.6760` |

*\*All `< 50%` accuracies (`46.8%–48.6%`) are strictly below chance (standard finite-sample anti-correlation in null balanced folds; zero predictive power above `50%`).*
- **Exhaustive univariate scan across all `215` wire bytes (`10,000` `SK_1` vs `2,000` `SK_2`):** minimum raw `KS p = 0.0288` (byte `88`, **Bonferroni `p = 1.000`**), minimum raw `Welch p = 0.0064` (byte `44`, **Bonferroni `p = 1.000`**).
- **Verdict:** **PASS** — zero black-box key-fingerprinting signal on `v4` public signatures.

---

### Test 4 — Nguyen–Regev Parallelepiped / Covariance & 4th-Moment Lattice Attack (DISCOVERY OF FINDING F1!)

| Target 8D Vector Space | `N` | 8D Covariance `κ(Σ)` | Wishart Isotropic Null `p` | $\mathbb{H}_1$ / $\mathbb{H}_2$ 4D `κ` (`p`) | Whitened 4th-Moment `m₄` (`min / max`) | Max `|cos|` vs `I_sk` / `O_sk` (Null med / p95) | Status |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`v4` `SK_1` Public Decoded 8D `M`** | `10,000` | **`1.1117`** | **`0.1240`** | — | `1.772 / 2.973` (exact `Unif` cube: `1.800 / ~2.85`) | `0.827 / 0.890` (`0.797 / 0.902`) | ✅ **PASS (Exact Uniform Cube)** |
| **`v4` `SK_1` White-Box 8D `gamma_ortho` (ALL `10k`)** | `10,000` | **`1.1354`** ⚠️ | **`0.0030`** ⚠️ | **`1.1031 (0.0010)`** / `1.0670 (0.214)` | `2.326 / 2.902` (public wedge theory: `2.388 / 2.774`) | `0.764 / 0.738` (`0.797 / 0.902`) | ⚠️ **CAUGHT BUG F1!** |
| ↳ **`v4` `SK_1` Well-Reduced (`max_bs ≤ 16`)** | `9,166` (`91.7%`) | **`1.0966`** | **`0.6080`** | **`1.0522 (0.649)`** / **`1.0521 (0.664)`** | `2.332 / 2.468` within $\mathbb{H}_1$, `2.329 / 2.440` within $\mathbb{H}_2$ | `0.830 / 0.693` (`0.797 / 0.902`) | ✅ **100% ISOTROPIC!** |
| ↳ **`v4` `SK_1` Poorly-Reduced (`max_bs > 16`)** | `834` (`8.34%`) | **`3.2774`** ❌ | **`< 0.0005`** ❌ | **`3.1078 (<5e-4)`** / **`1.4935 (<5e-4)`** | **`coord 0` var `0.324` (`-19.98σ, p=7.65e-73`)** | `0.883 / 0.853` (aligns w/ **public axis `e₀`**, `cos=0.986`!) | ❌ **`fp_stage1_lll_8d` BUG F1** |
| **`v4` `SK_2` White-Box 8D `gamma_ortho`** | `2,000` | `1.2263` | `0.5110` | `1.1513 (0.256)` / `1.1391 (0.374)` | `2.252 / 3.102` | `0.815 / 0.813` (`0.795 / 0.904`) | Same `8.55%` F1 rate (`171/2000`) |
| **`v3` `SK_1` Positive Control 8D `gamma_ortho`** | `1,000` | `1.2967` | `0.7975` | `1.1161 (0.939)` / `1.2108 (0.313)` | `2.323 / 4.233` (heavy tails vs `v4`!) | `0.796 / 0.892` (`0.797 / 0.902`) | Generic `SK_1` |
| **`v3` `O_0` Cusp Control 8D `gamma_ortho`** | `999` | **`1.5764`** ❌ | **`< 0.0005`** ❌ | **`1.3931 (0.0005)`** / `1.1713 (0.632)` | `2.308 / 4.975` | `cov[0,1] = -0.085` (orbit bias!) | ❌ **`v3` CUSP ANISOTROPY** |
| **`v4` `O_0` Cusp Fixed 8D `gamma_ortho`** | `1,000` | **`1.2783`** | **`0.8875`** | **`1.1638 (0.672)`** / **`1.1639 (0.679)`** | `2.198 / 3.324` | `0.764 / 0.764` (`0.790 / 0.903`) | ✅ **ERASED BY `v4`!** |

#### Exact Root-Cause Analysis of Finding F1 (`o5_signer_core.rs:1986–2003`)
1. In [`find_zk_gpv_resp_and_aux_prime_rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z13_hybrid_mldsa_humbertsign_sdk/humbert_hybrid_sdk/src/humbert_core/o5_signer_core.rs#L1986-L2003), `fp_stage1_lll_8d` runs floating-point Gram–Schmidt LLL on the ~1,000-bit raw HNF of $J$, then checks:
   ```rust
   Some((_, bs)) => bs.iter().copied().fold(0.0f64, f64::max) > C_GS_NIST64, // 131,072.0 !!
   ```
2. On **`8.34%`** of `SK_1` signatures (`834 / 10,000`) and **`8.55%`** of `SK_2` signatures (`171 / 2,000`), `fp_stage1_lll_8d` stalls with an unreduced basis whose `max_bs` lands between `1,000` and `130,897` (p99 = `103,102`, whereas Track Z1's exact LLL gave p99 = `3.76`!). Because `max_bs <= 131,072`, **`exact_integer_lll_8d` is skipped**!
3. Entering `extract_gs_from_gram` and Klein–GPV with an unreduced basis (Gram condition number $> 10^{12}$) causes `f64` Gram–Schmidt precision collapse and integer coefficient explosion:
   - Well-reduced (`9,166` sigs): `median |z| = 247..374` (`max 3,270`), `var(x₀..x₇) = [0.861, 0.888, 0.869, 0.872, 0.867, 0.882, 0.860, 0.886]`, **`κ = 1.0966` (`p = 0.608`)**, `Tr/s² = 6.986`.
   - Poorly-reduced (`834` sigs): **`median |z| = 50.5M .. 61.8M` (`max 1.036 × 10¹⁰`, `150,000×` explosion!)**, `var(x₀..x₇) = [0.324, 0.953, 0.995, 0.962, 0.634, 0.876, 0.905, 0.895]`, **`κ = 3.2774` (`p < 5e-4`)**, **`coord 0` paired `t = -19.98` (`p = 7.65e-73`)**, **`coord 4` paired `t = -6.84` (`p = 1.50e-11`)**, **`Tr/s²` drops to `6.539` (`t = +5.08, p = 4.55e-7`)**!
4. **Why it did NOT leak `SK_1`:** The collapsed eigenvector `[0.986, -0.019, 0.007, -0.055, -0.150, 0.021, -0.013, 0.026]` points along the **public** $\mathbb{H}_1$ scalar axis `1` (inherited from the HNF structure of $J$), occurs at the same rate on `SK_1` and `SK_2`, and is undetectable on the public `215`-byte wire (`215`-byte `bad` vs `good` `Bonferroni KS p = 1.000`). **Still, it breaks Track Z1's formal `SampleD` closeness theorem on `8.3%` of signatures** and MUST be fixed by changing `> C_GS_NIST64` to `> 16.0` on line `1990` (keeping the public abort gate `max_bs > C_GS_NIST64` on line `2007` unchanged!).

#### Analytical Confirmation of the Public $\mathbb{H}_1 \oplus \mathbb{H}_2$ 4th-Moment Geometry
In `v4`, the **public, secret-independent** balanced-wedge filter $\sigma_1(q)/\sigma_2(q) \in [\varepsilon^{-1}, \varepsilon)$ positively correlates $\|\gamma^{(1)}\|^2$ and $\|\gamma^{(2)}\|^2$, producing exact theoretical 4th moments `m₄ = 2.388` along pure $\mathbb{H}_1$ or $\mathbb{H}_2$ directions and `m₄ = 2.774` along 45° $\mathbb{H}_1\text{–}\mathbb{H}_2$ diagonals. Our 10,000-signature Nguyen–Regev gradient optimizer matched this prediction quantitatively: global `m₄` minima (`2.326`) had `H_1` energy fraction `0.002` or `0.998`, global `m₄` maxima (`2.902`) had `H_1` energy fraction `0.474–0.489`, and **within each 4D subspace $\mathbb{H}_1$ and $\mathbb{H}_2$ separately, `m₄` is flat (`2.33–2.47`) with zero secret-basis leakage**.

---

### Test 5 — Single-Step `E_COM = 202` Commitment Correlation & Mixing Audit (`Dataset A`, `N = 10,000`)

1. **Exact Theoretical Coverage Deficit (`Finding F3`):**
   - $|\mathcal{H}_5(\text{P208\_C3})| \approx \frac{(p-1)^2}{120} = 2^{408.263}$.
   - Single-step `E_COM = 202` performs `e - 1 = 201` non-backtracking $T_2$-steps from $E_0^2$, reaching at most $5 \cdot 4^{200} = 2^{402.322}$ vertices — **at most `1.628%`** of $\mathcal{H}_5$ (`unbounded Δ_TV ≥ 0.9837` on verifier-recovered `X_com`).
2. **Empirical Mixing & Correlation Checks (All PASS on `10,000` Real Signatures):**
   - **Unfiltered `E_COM = 202` vs Well-Mixed `E_CH = 266` (`nu_ratio`):** `nu_ratio_com_raw_first` (`mean 0.6045, std 0.1750`) vs `nu_ratio_ch` (`mean 0.6049, std 0.2107`): **`Welch t = -0.140` (`p = 0.888`), `KS D = 0.0138` (`p = 0.297`)**; vs unfiltered `nu_ratio_aux_raw_first` (`mean 0.6029`): `t = +0.631` (`p = 0.528`), `KS p = 0.863` ✅.
   - **Commitment `A_com` Uniformity & Uniqueness:** `10,000 / 10,000` unique `X_com`, `X_ch`, `X'_aux`, and `dual_ch` (`0` collisions); 4 `Fp208` coordinates of `A_com` pass KS vs `Unif(0, 1)` (`p = 0.114, 0.344, 0.376, 0.449`); lag-1 serial autocorrelations across `sig_0..sig_9999`: `|r| ≤ 0.0095` (`p ≥ 0.344`) ✅.
   - **Cross-Field Correlations (`16` pairs across `X_com`, `X_ch`, `X'_aux`, `dual_ch`, `nu_ratio_*`, `q_resp`, `gpv_tries`, `max_bstar_sq`):**
     - `corr(nu_ratio_com, nu_ratio_ch) = +0.0028` (`p = 0.777`) — the 64-step challenge walk completely washes out `nu_ratio_com`'s `0.85` truncation.
     - `corr(nu_ratio_com, nu_ratio_aux) = -0.0090` (`p = 0.371`).
     - Maximum `|r|` across all 16 pairs: `0.0222` (`nu_ratio_com` vs `q_resp_tr_bits`, raw `p = 0.0268`, **Bonferroni `p = 0.428`**) ✅.
   - **`e_ch` & `strip_m` distributions:** `e_ch = 266` (`80.24%`), `264` (`14.97%`), `262` (`3.43%`), `260` (`1.03%`), `≤ 258` (`0.33%`) — matches exact 5-regular $T_2$ backtracking probability `1/5 = 20%` (`19.76%` observed!). `strip_m`: `{1: 7486, 2: 1900, 3: 450, 4: 131, 5: 27, 6: 5, 7: 1}` — matches exact geometric `(3/4) · (1/4)^{m-1}` (`75%, 18.75%, 4.69%, 1.17%`)!

---

## 3. Prioritized Remediation Roadmap for `HumbertSign-2D v4.1` (Zero Wire-Size Cost!)

All three defects discovered in this 10,000-signature audit can be fixed with **ZERO extra wire bytes** (`sig` stays `215 B` on `P208_C3`, `256 B` on `P251_C5`):

1. **[MUST FIX — 1 Line, `< 0.05 ms` avg] Eliminate Finding F1 (`o5_signer_core.rs:1990`):**
   Change the `exact_integer_lll_8d` fallback threshold from `> C_GS_NIST64` (`131,072`) to **`> 16.0`** (while keeping the public abort gate `max_bs > C_GS_NIST64` on line `2007`). This eliminates the `8.34%` unreduced-basis / `150,000×` `|z|` explosion / `κ = 3.28×` / `-20σ` `f64` GS corruption completely.
2. **[FOR FORMAL HVZK — Stage S4 & Commit] Eliminate Finding F2 (`e2e_rust_signer.rs:2754-2768`):**
   Do **not** resample `I'_aux` when `nu_ratio > 0.85` or when Qlapoti fails on the single shortest `nu`. Instead, draw ONE uniformly random `I'_aux` and solve Qlapoti on *that fixed* ideal by enumerating `find_top_odd_nus_in_ideal` (mirroring `derive_hd_child_sk`). This removes BOTH the `6.25%` cap truncation AND the newly discovered `-10.5σ` below-`0.85` Qlapoti bias (`Δ_TV = 0.114 -> 0`).
3. **[FOR FORMAL HVZK — Offline Only] Eliminate Finding F3 (`precompute_commitment`):**
   Replace single-step `E_COM = 202` (`≤ 1.63%` graph coverage) with a 2-step offline commitment walk of total length `≥ 268` (`P208_C3`) / `≥ 311` (`P251_C5`).
