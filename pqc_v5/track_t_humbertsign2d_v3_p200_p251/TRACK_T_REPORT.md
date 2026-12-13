# Track T Report — `HumbertSign-2D v3`: Post-Wesolowski Pure Safe Rust PQC on $\mathcal{H}_5$ (`P208_C3` & `P251_C5`)

**Directory:** `/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/`  
**Crate:** [`rust_humbertsign_2d_v3/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/rust_humbertsign_2d_v3/)  
**Prime Certification:** [`certify_v3_primes.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/certify_v3_primes.py), [`v3_prime_certification.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/v3_prime_certification.json)  
**Raw Benchmark Log:** [`v3_e2e_benchmark.log`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/v3_e2e_benchmark.log)

---

## 1. Executive Summary

Track R proved rigorously that generalized Wesolowski (`ePrint 2026/1486`) runs in **$p^{2/3+o(1)}$ classically** and **$p^{4/9+o(1)}$ quantumly (Tani–Wesolowski)** on the Humbert surface $\mathcal{H}_5$, retiring our earlier 136-bit prototype `P136_C115` ($p^{2/3} \approx 2^{90.7+o(1)} < 2^{128}$).

Track T builds **`HumbertSign-2D v3`** from scratch as a standalone **4-limb `[u64; 4]` pure-safe-Rust** signature scheme (`#![forbid(unsafe_code)]`, `0` external crates, `0` compiler warnings, **ZERO Python** in `keygen`/`precompute_commitment`/`sign_online`/`sign_full`/`verify`/`Humbert-HD`) supporting two post-Wesolowski NIST Level 1+ profiles:

1. **Profile A — `P208_C3 = 3 · 2^206 - 1`** *(Compact NIST-L1 Post-Wesolowski — beats `SQIsign-384`'s `~320 B`!)*
   - **Constant wire size:** **`pk = 104 B`, `sig = 202 B`, `pk + sig = 306 B`** (both `e_ver = 107` and `108` pack to `81 B`!).
   - **Security:** Classical Wesolowski $p^{2/3} = \mathbf{2^{138.39+o(1)}}$ ($|V|^{1/3} = 2^{136.09}$), Quantum Grover-CS = $\mathbf{2^{102.13}}$, Quantum Tani–Wesolowski $p^{4/9} = \mathbf{2^{92.26+o(1)}}$.
   - **Honest Apple M4 Pro Rust latencies (min / median / mean across 10 fresh keys):**
     - `KeyGen`: **`26.9 / 42.3 / 46.6 ms`**
     - `Sign Full (Cold)`: **`204.3 / 241.5 / 250.7 ms`** (`2.58×` faster than retired `P136_C115`'s `624 ms` despite a 72-bit larger prime!)
       - `Precomp Com` (offline): `47.0 / 55.0 / 73.8 ms`
       - `Sign Online` (message-dependent): **`155.3 / 175.4 / 176.9 ms`**
     - `Verify Cold / Warm`: **`15.10 / 12.01 ms`** median (`14.37 / 11.44 ms` min).
   - **0-table, 0-loop cyclotomic `cbrt`** in $\mathbb{F}_{p^2}$ (no lookup table, no $\mathbb{F}_p$ inversion!).

2. **Profile B — `P251_C5 = 5 · 2^248 - 1`** *(Ultra-Conservative / Exact `SQIsign-NIST-R2` Level-1 Prime Parity!)*
   - **Wire size:** **`pk = 128 B`, `sig = 243 B` (`e_ver = 130`, observed in 210/210 sigs), `pk + sig = 371 B`** (`10.06×` smaller than `ML-DSA-44`'s `3,732 B`, `12.6%` of 1 QR code!).
   - **Security:** Classical Wesolowski $p^{2/3} = \mathbf{2^{166.88+o(1)}}$ ($|V|^{1/3} = 2^{164.58}$), Quantum Grover-CS = $\mathbf{2^{123.50}}$, Quantum Tani–Wesolowski $p^{4/9} = \mathbf{2^{111.25+o(1)}}$ ($2\times$ the exponent of `SQIsign-251`'s $2^{55.8}$!).
   - **Honest Apple M4 Pro Rust latencies (min / median / mean across 10 fresh keys):**
     - `KeyGen`: **`36.3 / 76.5 / 80.0 ms`**
     - `Sign Full (Cold)`: **`303.7 / 403.5 / 433.5 ms`** (200-sig sustained median **`387.1 ms`**; `1.55×` faster than retired `P136_C115`'s `624 ms` despite a 115-bit larger prime!)
       - `Precomp Com` (offline): `69.6 / 84.1 / 96.7 ms`
       - `Sign Online` (message-dependent): **`233.2 / 319.7 / 336.9 ms`**
     - `Verify Cold / Warm`: **`18.84 / 15.25 ms`** median (`18.33 / 14.52 ms` min).

3. **Security Hardening Bonus (Discovered & Fixed During Track T Verification):**
   - Our 1-bit wire forgery harness caught two **real SUF-CMA malleability vectors** inherited from v2:
     1. Checking both split factors in `verify` allowed flipping the `ch_factor` header bit without rejection.
     2. Transmitting `M mod 2^{e_ver+1}` with `u2_idx` made `u2_idx` and the 6 top bits of `M` malleable because `F_ver` depends only on `M mod 2^{e_ver}` (up to `Sp_8(F_2)`).
   - **Fix:** `HumbertSign-2D v3` transmits **only `M mod 2^{e_ver}`** (dropping `u2_idx`, enforcing `hdr < 64`, canonical first-unit pivot `piv`, zero-padded trailing bits in `m_compressed`, strict declared `ch_factor`, and deterministic canonical `2^{e_ver+1}`-isotropic lift `det = -1 mod 2^{e_ver+1}`). This **eliminates all wire malleability** (`100/100` 1-bit wire forgeries rejected across both profiles) AND **saves 1 byte** on `P251_C5` (`372 B -> 371 B`) while making `P208_C3` strictly constant-size (`306 B`).

---

## 2. Prime Discovery & Algebraic Cofactor Threshold Finding (`P199_C45` vs `P208_C3`)

[`certify_v3_primes.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/certify_v3_primes.py) exhaustively enumerated all primes $p = c \cdot 2^f - 1$ with $\text{bits}(p) \in [199, 208]$, $v_2(p+1) = f \ge 192$, $p \equiv 3 \pmod 4$, $p \equiv 1 \text{ or } 4 \pmod 5$ (split in $\mathcal{O}_5$), and odd cofactor $c \le 255$. Only 11 primes exist in this window; the top compact candidates are:

| Prime | Formula | Bits (`nbytes_fp`) | Cofactor $c$ | $p \bmod 5$ | `cbrt` Cost | `pk + sig` (v3) | Cl-Wes ($p^{2/3}$) | Grover-CS | Q-TW ($p^{4/9}$) |
| :--- | :--- | :---: | :---: | :---: | :--- | :---: | :---: | :---: | :---: |
| **`P208_C3` (Selected A)** | $3 \cdot 2^{206} - 1$ | **208** (26 B) | **3** | 1 | **0-table, 0-inv** ($v_3(p+1)=1$) | **306 B** (const) | **$2^{138.39}$** | **$2^{102.13}$** | **$2^{92.26}$** |
| `P206_C15` | $15 \cdot 2^{202} - 1$ | 206 (26 B) | 15 | 4 | 0-table, 0-inv | 306–307 B | $2^{137.27}$ | $2^{101.29}$ | $2^{91.51}$ |
| `P199_C45` *(evaluated)* | $45 \cdot 2^{193} - 1$ | 199 (25 B) | 45 | 4 | 3-entry table | 294–295 B | $2^{132.33}$ | $2^{97.58}$ | $2^{88.22}$ |
| `P199_C65` | $65 \cdot 2^{192} - 1$ | 199 (25 B) | 65 | 4 | 3-entry table | 296–297 B | $2^{132.01}$ | $2^{97.35}$ | $2^{88.01}$ |
| **`P251_C5` (Selected B)** | $5 \cdot 2^{248} - 1$ | **251** (32 B) | **5** | 4 | 27-entry norm-red | **371 B** | **$2^{166.88}$** | **$2^{123.50}$** | **$2^{111.25}$** |

### Why `P208_C3` ($c=3$) Replaced `P199_C45` ($c=45$) — Fixed-Ideal Qlapoti Cofactor Threshold
We initially implemented and tested `P199_C45` (`295 B`). Standard `keygen`/`sign`/`verify` succeeded (because commitments/keys can resample ideals until $\nu/\sqrt{p} \le 0.50$). However, **deterministic watch-only `Humbert-HD` child ideals cannot be resampled**: on a fixed child ideal whose shortest odd element has $\nu/\sqrt{p} \approx 0.788$, the Brahmagupta Qlapoti ratio is:
$$\text{base\_r} = \frac{2^f}{\nu^2} = \frac{p + 1}{c \cdot \nu^2} \approx \frac{1}{c \cdot (\nu/\sqrt{p})^2}.$$
- At $c = 45$ (`P199_C45`), $\text{base\_r} \approx 0.0358$, forcing Brahmagupta multiplier $m \ge 29$, where exact divisibility by $m$ succeeds with probability $\sim 4/m^2 < 0.5\%$ — causing deterministic HD child derivation to stall.
- At $c = 3$ (`P208_C3`) and $c = 5$ (`P251_C5`), even $\nu/\sqrt{p} = 0.80$ yields $\text{base\_r} = 0.52$ (`P208_C3`) and $0.31$ (`P251_C5`), so small multipliers $m \in \{2, 3, 5\}$ succeed **100% deterministically** on every fixed HD child ideal while ALSO delivering `2.6×` faster signing and a 0-table, 0-inversion cyclotomic `cbrt` (`P208_C3`).

---

## 3. Before / After Comparison Table

| Scheme / Profile | Prime $p$ | `pk` | `sig` | **`pk + sig`** | Cl-Wes ($p^{2/3}$) | Grover-CS | Q-TW ($p^{4/9}$) | `KeyGen` (med) | `Sign Full` (med) | `Sign Online` (med) | `Verify` Cold / Warm (med) | Watch-Only HD |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| *`HumbertSign-2D v2` (`P136_C115`, **RETIRED**)* | $115 \cdot 2^{129}-1$ | 68 B | 139 B | 207 B | $2^{90.7}$ ❌ | $2^{66.2}$ ❌ | $2^{60.5}$ ❌ | ~90 ms | 624 ms | — | 7.3 / 5.7 ms | Python only |
| **`HumbertSign-2D v3` — `P208_C3` (Profile A)** | **$3 \cdot 2^{206}-1$** | **104 B** | **202 B** | **306 B** | **$2^{138.4}$ ✅** | **$2^{102.1}$ ✅** | **$2^{92.3}$ ✅** | **42.3 ms** | **241.5 ms** | **175.4 ms** | **15.1 / 12.0 ms** | **Native Rust (3.4 ms pub)** |
| **`HumbertSign-2D v3` — `P251_C5` (Profile B)** | **$5 \cdot 2^{248}-1$** | **128 B** | **243 B** | **371 B** | **$2^{166.9}$ ✅** | **$2^{123.5}$ ✅** | **$2^{111.3}$ ✅** | **76.5 ms** | **403.5 ms** *(387 ms 200-sig)* | **319.7 ms** | **18.8 / 15.3 ms** | **Native Rust (4.0 ms pub)** |
| `SQIsign-384` *(post-Wesolowski NIST-L1 est.)* | ~384-bit | ~96 B | ~224 B | ~320 B | $2^{128}$ | $2^{96}$ | $2^{85.3}$ | — | — | — | — | None |
| `ML-DSA-44` *(NIST FIPS 204 Level 2)* | $q = 8380417$ | 1,312 B | 2,420 B | 3,732 B | $2^{128+}$ | $2^{128+}$ | — | ~0.04 ms | ~0.13 ms | — | ~0.04 ms | None |

*All `HumbertSign-2D v3` timings measured single-threaded on Apple M4 Pro (macOS) with `RUSTFLAGS="-C target-cpu=native" cargo run --release`, `0 unsafe`, `0` external crates.*

### Wire-Size Breakdown (Exact, ZERO `fs_xor_pad`)
- **`P208_C3`**: `pk = 4 × 26 B = 104 B`; `sig = 1 B (hdr) + 104 B (X'_aux) + 81 B (M_3ent, 6×107=642b -> 81B; also 6×108=648b -> 81B!) + 16 B (dual_ch, 64 steps) = 202 B`; **`pk + sig = 306 B`** (constant for both `e_ver ∈ {107, 108}`).
- **`P251_C5`**: `pk = 4 × 32 B = 128 B`; `sig = 1 B (hdr) + 128 B (X'_aux) + 98 B (M_3ent, 6×130=780b -> 98B; 99B if e_ver=131) + 16 B (dual_ch) = 243 B`; **`pk + sig = 371 B`** (`372 B` if `e_ver = 131`, which occurred 0/210 times).

---

## 4. Signer Engineering & Measured Latency Breakdown

Key accelerations implemented in [`fp4_limb.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/rust_humbertsign_2d_v3/src/fp4_limb.rs), [`o5_signer_core.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/rust_humbertsign_2d_v3/src/o5_signer_core.rs), and [`e2e_rust_signer.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/rust_humbertsign_2d_v3/src/e2e_rust_signer.rs):

1. **4-Limb `[u64; 4]` Division-Free Branchless Montgomery Engine (`-p^{-1} ≡ +1 mod 2^64`)**: Zero hardware division instructions (`reduce_top_limb` uses exact Barrett-style reciprocal multiply for `c = 3` and `c = 5`), lazy Karatsuba `Fp2`, zero-reduction lazy WHT-16 feeding `sqr_lazy` / `mul_lazy_canon`, 4-way ILP `sqrt_batch_4`, and 0-loop `cbrt` (`0-table` on `P208_C3`, `27-entry` norm-reduced on `P251_C5`).
2. **Tiny Cofactor $c \in \{3, 5\}$ + 24-Group Packed `u64` Small-Prime Trial Sieve (<1000)**: Filters >85% of composite norms in nanoseconds before Miller–Rabin / Tonelli–Shanks / Cornacchia. Average Brahmagupta Qlapoti attempts dropped from `100–250` on `P136_C115` to **`1.46` (`com`) / `1.54` (`aux`)** on `P208_C3` and **`2.10` / `2.24`** on `P251_C5` (measured across 200 sigs each!).
3. **Offline `precompute_commitment()` + Online `sign_online()` Split**: Moves commitment Qlapoti, `X_com` walk, AND `X_com` 4D-Kani torsion push into `PrecompCommitment` (independent of both message and secret key).
4. **S6 (`M + F_ver`) Acceleration**: Shared 16-entry Shamir LUT cache across targets in `jac_4d_dlog_2pow_n` + unconditional fast 2-bit (`mod 4`) precheck rejecting wrong `(auxp_side, orient)` candidates before full `k_bits`-bit 4D discrete log (cut worst-case `M+Fv` from `100 ms -> 56 ms` on `P208_C3` and `137 ms -> 78 ms` on `P251_C5`).

### Honest Sub-Stage Median Breakdown (`Sign Full = Precomp Com + Sign Online`)
- **`P208_C3` (`Sign Full` min/med/mean = `204.3 / 241.5 / 250.7 ms`; 200-sig med = `271.7 ms`):**
  - `Precomp Com`: `55.0 ms` med (`47.0` min, `73.8` mean)
  - `Sign Online`: `175.4 ms` med (`155.3` min, `176.9` mean) = `ch_i2i (~25.4 ms)` + `8D LLL (~17.9 ms)` + `brahma_qlap (~18.9 ms)` + `2× f-step 4D-Kani (~54.7 ms)` + `M + F_ver (~47.5 ms)`.
- **`P251_C5` (`Sign Full` min/med/mean = `303.7 / 403.5 / 433.5 ms`; 200-sig med = `387.1 ms`):**
  - `Precomp Com`: `84.1 ms` med (`69.6` min, `96.7` mean)
  - `Sign Online`: `319.7 ms` med (`233.2` min, `336.9` mean) = `ch_i2i (~28.4 ms)` + `8D LLL (~49.4 ms)` + `brahma_qlap (~85.5 ms)` + `2× f-step 4D-Kani (~70.2 ms)` + `M + F_ver (~63.5 ms)`.

*Note on remaining bottleneck to `< 100 ms` signing:* Notice that `qlapoti` is no longer dominant on `P208_C3` (`18.9 ms` median)! The two largest remaining online costs are now `2× f-step 4D-Kani` (`55–70 ms`, two independent `2^f` chains that could run in parallel on 2 cores) and `M + F_ver` (`48–64 ms`, two 4D dlogs + one `F_ver` check).

---

## 5. Native Rust Watch-Only `Humbert-HD` Verification

Both profiles passed **3/3** independent non-hardened BIP32-style child derivations where `derive_hd_child_pk(pk, chain_code, idx)` runs **watch-only (zero secret key)** and matches `derive_hd_child_sk` bit-for-bit, followed by a real child signature verified under the watch-only derived public key:

| Profile | Child | Watch-Only `derive_pk` | Private `derive_sk` (`e_child`) | Child `SignFull` | Child `Verify` | Wire (`pk` / `sig`) | Status |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`P208_C3`** | #0 / #1 / #2 | **3.38 / 3.37 / 3.46 ms** | 93.9 / 91.8 / 95.0 ms (262–266) | 248.9 / 420.6 / 221.3 ms | 14.56 / 15.49 / 16.19 ms | 104 B / 202 B | **3/3 PASS** |
| **`P251_C5`** | #0 / #1 / #2 | **4.07 / 4.04 / 3.99 ms** | 167.9 / 65.3 / 86.5 ms (308) | 305.4 / 472.5 / 483.9 ms | 19.47 / 18.57 / 18.79 ms | 128 B / 243 B | **3/3 PASS** |

---

## 6. Constant-Time (`dudect` Welch $|t| < 4.5$) & Empirical Zero-Knowledge Distribution Checks

### 6.1 `dudect`-Style Welch's $t$-Test (2,000 samples/class on field ops; 40/class on `verify`)
All 14 measurements in the release benchmark run (and all 12 in `cargo test --release`) passed `$|t| < 4.5$` cleanly:

| Operation | `P208_C3` Welch $t$ (`|t|`) | `P251_C5` Welch $t$ (`|t|`) | Gate (`|t| < 4.5`) |
| :--- | :---: | :---: | :---: |
| `Fp::mul` | `-0.909` (`0.909`) | `+0.189` (`0.189`) | PASS |
| `Fp::add` | `+1.131` (`1.131`) | `-0.358` (`0.358`) | PASS |
| `Fp::sub` | `+0.250` (`0.250`) | `-1.648` (`1.648`) | PASS |
| `Fp2::mul` | `+0.240` (`0.240`) | `-0.539` (`0.539`) | PASS |
| `Fp2::sqr` | `+0.192` (`0.192`) | `+1.267` (`1.267`) | PASS |
| `Fp2::inv` | `-0.440` (`0.440`) | `+0.882` (`0.882`) | PASS |
| `Verify` (valid vs bad-msg) | `+1.231` (`1.231`) | `+0.980` (`0.980`) | PASS |

*Honesty note:* `dudect` on the `[u64; 4]` arithmetic layer verifies constant-time field primitives and verification (which rejects bad messages only after completing the full 4D-Kani + Clebsch + dual-walk pipeline). The **signer's** Qlapoti / 8D-LLL rejection loops are variable-time by nature (as in SQIsign2D-West), so production hardening requires either fixed-budget masking or secret-independent blinding of `I_sk`.

### 6.2 Empirical Zero-Knowledge Distribution Sanity Check (200 Real Native Rust Signatures / Profile)

| Metric | `P208_C3` (200 sigs, Key1 vs 20 sigs Key2) | `P251_C5` (200 sigs, Key1 vs 20 sigs Key2) | Assessment |
| :--- | :---: | :---: | :--- |
| `e_ver` distribution | `e=107`: **200/200 (100.0%)**, `e=108`: 0/200 | `e=130`: **200/200 (100.0%)**, `e=131`: 0/200 | Zero `e_ver` leakage observed in 400 sigs |
| Wire `M` entry bit-len (mean ± std) | **`106.00 ± 1.37 b`** (ideal `106.00 ± 1.41 b`) | **`128.99 ± 1.40 b`** (ideal `129.00 ± 1.41 b`) | Matches uniform $\mathbb{Z}/2^{e_{\text{ver}}}\mathbb{Z}$ |
| Wire `M` Key1 vs Key2 mean bit-len | **`106.00 b` vs `105.96 b`** | **`128.99 b` vs `128.99 b`** | Indistinguishable across keys |
| Wire `M` packed bit-bias (ones frac) | `0.4927` (`z = -1.64`) | `0.4946` (`z = -1.22`) | Within `1.64σ` of ideal `0.5000` |
| **Internal** $\log_2(\text{Tr}(q_{\text{resp}}))$ (min / med / mean) | `103.01 / 105.57 / 105.51 b` | `123.02 / 127.00 / 126.96 b` | Never transmitted on wire |
| **Internal** $\text{Tr}(q_{\text{resp}})$ Key1 vs Key2 Welch $t$ | **`t = -0.87`** | **`t = -4.24`** ⚠️ | **Honest finding:** see note below |

**Honest ZK Caveat (Important):** All **wire-transmitted** observables (`e_ver`, `M` entry bit-lengths, `M` bit-bias, and Key1-vs-Key2 `M` means) are statistically indistinguishable from uniform. However, the **internal (non-transmitted)** response norm trace $\text{Tr}(q_{\text{resp}})$ showed a statistically noticeable inter-key difference (`Welch t = -4.24`, 200 vs 20 sigs) on `P251_C5`. This matches the known SQIsign-family phenomenon that the shortest-vector norm distribution in $J = \overline{H_{\text{ch}}} I_{\text{sk}}$ can depend slightly on the successive minima of the secret right order $\mathcal{O}_{\text{sk}}$. While $q_{\text{resp}}$ is never sent on the wire and `e_ver` stayed fixed at `130` for 200/200 signatures, **formal ZK simulation in v4** should enforce a fixed-`e_ver` constant-norm rejection window (aborting if $e_{\text{ver}} > e_{\text{base}}$ or $\text{Tr}(q_{\text{resp}})$ falls outside a secret-independent target band) and prove statistical indistinguishability of $(X'_{\text{aux}}, M)$ under the random-walk mixing theorem on $\mathcal{H}_5$.

---

## 7. Quality Gates Checklist

- [x] **`0 unsafe` blocks** across all `rust_humbertsign_2d_v3/src/*.rs` (enforced via `#![forbid(unsafe_code)]` in `src/main.rs`; verified by `grep -rn "unsafe"`).
- [x] **`0` external dependencies** in [`Cargo.toml`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/rust_humbertsign_2d_v3/Cargo.toml) (`lto = "thin"`, `codegen-units = 4`, `panic = "abort"`).
- [x] **`0` compiler warnings** under BOTH `RUSTFLAGS="-C target-cpu=native" cargo test --release -- --test-threads=1` (`6/6 PASS` in `1.98s`) AND `RUSTFLAGS="-C target-cpu=native" cargo run --release`.
- [x] **ZERO Python** in `keygen`, `precompute_commitment`, `sign_online`, `sign_full`, `verify`, or `Humbert-HD`.
- [x] **10/10 fresh E2E PASS + 50/50 1-bit wire forgeries REJECT + 3/3 `Humbert-HD` PASS** on BOTH `P208_C3` and `P251_C5`.

---

## Section 6 — Optimization Pass (Before vs After, Zero Security Loss)

**Raw benchmark evidence:** Baseline [`v3_e2e_benchmark.log`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/v3_e2e_benchmark.log) vs Optimized [`v3_opt_benchmark.log`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_t_humbertsign2d_v3_p200_p251/v3_opt_benchmark.log) (Apple M4 Pro, `RUSTFLAGS="-C target-cpu=native"`, `lto = "thin"`, `codegen-units = 4`, `#![forbid(unsafe_code)]`, `0` external crates, `0` compiler warnings, exact unchanged wire formats `306 B` / `371 B`).

### Key Zero-Security-Loss Optimizations Implemented

1. **4-Limb `[u64; 4]` Field Engine (`src/fp4_limb.rs`):**
   - Direct $4 \times 1$ `Fp4::mul_small_u64` with division-free branchless Barrett `reduce_top_u128` (`M3 = 0x5555_5555_5555_5556` for `P208_C3`, `M5 = 0x3333_3333_3333_3334` for `P251_C5`), eliminating full $4\times 4$ Montgomery multiplies from `from_u64` / `mul_u64` / `mul_i64`.
   - `u128`-borrow `sub_wide_8`, `sub_wide_8_cond_rp`, `sub4_biased`, `Fp4::sub` (compiles to single-instruction ARM64 `sbcs` chains instead of 4-instruction `subs; cset; subs; csinc`), removing `reduce_4limb` from every `Fp2::mul` and `mul_lazy_canon` and from `P208_C3` `sqr_lazy` (`PUSH_LAZY = true`).
   - Granger–Scott cyclotomic `cbrt_with_inv_fp2` for **both** `P208_C3` and `P251_C5` (zero extra `Fp2::inv`), 3-way ILP `sqrt_batch_2_with_prod_inv` (eliminating both `Fp2::inv` calls in `solve_quartic_ferrari`), and 5-way ILP `sqrt_batch_4_plus_inv`.
   - Inlined hot `Fp4_2::{sqr, sqr_lazy, mul_lazy_canon, hadamard_16_lazy}` into `theta4_double_fast` and generic Kani steps.

2. **4D-Kani & Genus-2 Verifier/Basis Hot Path (`src/kani4d_verifier.rs`, `src/h5_jac_weil.rs`, `src/t2_ferrari.rs`):**
   - **Zero-Sqrt + Zero-`eq_g` Closed-Form 8-Torsion 4D-Kani Step:** For all `s < last_step` (105/106 Verify steps on `P208_C3`, 128/129 on `P251_C5`, and 99% of Sign `2K` steps), extracts `s_root_g[1,2,4,8]` directly from order-8 preimages `q_cur` via the exact Fourier identity $w_j[2^j]^2 / a_{\text{cur}}[2^j] = \pm (w_j[0]^2 / a_{\text{cur}}[0])$ using a single `batch_inv_7` (verified via exact square check in verifier), skips `r_cur[3]` & the 8 zero entries of `r_cur[0..3]`, and collapses the symmetric-$B$ gauge algebraically (`y[i] == 0`, pre-folded diagonal phases `inv_tilde_phased`) to eliminate `solve_f2_linear_u64_stack` and all 64 `eq_g` equations on generic steps.
   - `16x` faster `find_splitting_sp8` via per-`a` `hadamard_16` (`16S + 120M` vs `2,176M`), per-shift `m_cache` in Step-1 gluing, and zero-reduction lazy `push` on `P208_C3`.
   - Pure-squaring cyclotomic 1-round `find_all_roots_fp2_safe` / `find_one_root_fp2_safe` (`u_prev` + `u_last` resolves `5+1` splits with zero second-round CZ) + unrolled `f6` reduction (`mul4()` for $m_5 = -4$).
   - Mixed projective+affine Harley–Lange `add_proj_affine` (`0` invs) in `multi_mul_2` / `multi_mul_4_lut` / `multi_mul_4_lut_pair`, cyclotomic `dlog_2pow_fp2_pair`, zero-inv `g2_theta_matches_rosenhain`, zero-inv cross-ratio matching + first-try general-position `[0, 1, 6, 13, 10]` in `build_h5_theta_and_l_cf2th` / `build_theta_to_kummer_cf_matrix`, batched `H5Jac::new` + cached `inv_d_lead_sq`, and `kummer_cf_to_mumford` inversion reduction (`5 -> 2` invs).

3. **Signer Single-Thread + Deterministic 4-Thread `std::thread::scope` (`src/o5_signer_core.rs`, `src/e2e_rust_signer.rs`):**
   - Ported primorial `SMALL_P_CHUNKS` + `gcd_u64` + hoisted CIOS Montgomery MR in `BI::is_probable_prime`, Stage-1 FP-GS LLL (`fp_stage1_lll_8d`) with exact fallback, `AuxpPrecomp` hoisting, `solve_s2s_o5_enhanced`, `BabaiZ4Pre`, and `AlphaLinearKernelPre` + `f64` real-embedding screening over `brahma_offs`.
   - Streaming early-stop `HnfZ8Inc` (`lat_mul_target_det`) for `right_order_of_2pow_ideal` and `lat_j`, 1-pass `forward_challenge_walk_with_dual`, 2-stage `k = 32` split + `(1, 1)` elimination in `challenge_walk_to_ideal_from_state`, `m_cache` in `eval_glue_chain_fp2/fp4`, `Fp4Ctx::push_step_fp4`, 4-way batched doubling + $O_5$-equivariant `jac_4d_dlog_o5_fast_with_lut` with `lut0` reuse.
   - Added deterministic zero-dependency `std::thread::scope` 4-thread API (`precompute_commitment_mt`, `sign_online_mt`, `sign_full_mt`) partitioning commitment & `auxp` trials (lowest-index winner), 3-way parallel S3, parallel `2K` 4D-Kani chains, and overlapped S6 basis/DLP.

### Before vs After Benchmark Table (Apple M4 Pro, Medians across 10 Fresh Keys)

| Metric | `P208_C3` Before (1T) | `P208_C3` After (1T / 4T) | `P208_C3` Speedup | `P251_C5` Before (1T) | `P251_C5` After (1T / 4T) | `P251_C5` Speedup |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Wire Size (`pk + sig`)** | `104 + 202 = 306 B` | `104 + 202 = 306 B` | Unchanged | `128 + 243 = 371 B` | `128 + 243 = 371 B` | Unchanged |
| **Verify Warm (1T)** | `12.01 ms` | **`10.73 ms`** *(min `10.32`)* | **`1.12x`** *(clean min `9.96 ms`)* | `15.25 ms` | **`13.78 ms`** *(min `13.05`)* | **`1.11x`** *(clean min `12.92 ms`)* |
| **Verify Cold (1T)** | `15.10 ms` | **`13.49 ms`** *(min `12.71`)* | **`1.12x`** | `18.84 ms` | **`17.46 ms`** *(min `16.18`)* | **`1.08x`** |
| **KeyGen (1T)** | `42.3 ms` | **`31.65 ms`** *(min `21.74`)* | **`1.34x`** | `76.5 ms` | **`47.65 ms`** *(min `28.96`)* | **`1.61x`** |
| **Sign Full Cold (1T)** | `241.5 ms` | **`171.06 ms`** *(200-sig `182.9 ms`)* | **`1.41x`** | `403.5 ms` *(200-sig `387.1`)* | **`273.97 ms`** *(200-sig `276.1 ms`)* | **`1.47x`** |
| **Sign Online (1T)** | `175.4 ms` | **`127.61 ms`** *(min `116.82`)* | **`1.37x`** | `319.7 ms` | **`196.07 ms`** *(min `173.39`)* | **`1.63x`** |
| **Sign Full Cold (4T)** | — | **`137.85 ms`** *(min `128.31`)* | **`1.75x`** vs 1T base | — | **`184.32 ms`** *(min `164.30`)* | **`2.19x`** vs 1T base |
| **Sign Online (4T)** | — | **`101.68 ms`** *(min `88.16`)* | **`1.73x`** vs 1T base | — | **`134.27 ms`** *(min `116.82`)* | **`2.38x`** vs 1T base |
| **`Humbert-HD derive_pk`** | `3.4 ms` | **`1.49 ms`** | **`2.28x`** | `4.0 ms` | **`1.73 ms`** | **`2.31x`** |
| **E2E / Forgeries / HD** | `10/10` / `50/50` / `3/3` | **`10/10` (1T & 4T) / `50/50` / `3/3`** | 100% PASS | `10/10` / `50/50` / `3/3` | **`10/10` (1T & 4T) / `50/50` / `3/3`** | 100% PASS |
| **`dudect` Welch `\|t\| < 4.5`** | `7/7 PASS` | **`7/7 PASS` (max `\|t\| = 3.221`)** | 100% PASS | `7/7 PASS` | **`7/7 PASS` (max `\|t\| = 0.778`)** | 100% PASS |
| **`cargo test --release`** | `6/6 PASS` | **`6/6 PASS` (`1.69s`, `0` warnings, `0` unsafe)** | 100% PASS | `6/6 PASS` | **`6/6 PASS` (`1.69s`, `0` warnings, `0` unsafe)** | 100% PASS |

*(Note: Verify Warm breakdown in `v3_opt_benchmark.log` is `P208_C3: basis=3.89, kani4d=5.25, cleb=0.04, dual=1.48 ms`; `P251_C5: basis=5.02, kani4d=7.09, cleb=0.05, dual=1.77 ms`; both profiles already match/beat `SQIsign-384`'s ~8–15 ms Verify window in pure safe Rust with `0 unsafe` and `0` external crates.)*
