# Track Z10 — Full End-to-End Safe-Rust `Humbert7Sign-2D` Signer & Verifier

**Crate:** [`rust_humbert7sign_e2e`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/Cargo.toml)  
**Location:** `research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/`  
**Safety & Dependencies:** `#![forbid(unsafe_code)]`, **0 external crates**, Rust 2024 (`rustc 1.99.1`), **0 compiler warnings**, **22/22 release tests passing** (`17` unit + `5` end-to-end/adversarial integration tests).  
**Hardware:** Apple M4 Pro (macOS 27.2.1, arm64).  
**Raw Benchmark Log:** [`output/z10_e2e_bench_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/output/z10_e2e_bench_m4pro.txt)

---

## 1. Executive Summary & Honest Architectural Boundary

Track Z10 delivers a self-contained, zero-dependency, `#![forbid(unsafe_code)]` Rust implementation (`11,984` LOC of Rust across `11` library modules, integration tests, and benchmark harness) of **`Humbert7Sign-2D`** for both NIST-I (`P130_C11`, 130-bit prime, 3-limb Montgomery) and NIST-III (`P194_C19`, 194-bit prime, 4-limb Montgomery), supporting **both** compressed wire formats simultaneously:

1. **Track Z3 Tier-4 (`366 B` @ `P130_C11`, `529 B` / `530 B` @ `P194_C19`):** exact 4-coordinate Macaulay $D=11$ (`288×268`, rank `267`) deterministic decompression (`48.1 ms` / `65.0 ms` per point on M4 Pro).
2. **Track Z8 Mixed-Radix Tier-3 (`290 B` @ `P130_C11`, `421 B` / `422 B` @ `P194_C19`):** exact base-$p$ mixed-radix packing $N = \sum_{i=0}^{5} a_i p^i + t p^6 < 128 p^6$ (`98 B` / `146 B` per point) with Two-Stage Markowitz (`677 hi + 231 lo`) + $64\times 64$ Stickelberger + Brent–Kung Frobenius $X^{p^2}\bmod f_{64}$ decompression (`757 ms` / `1,045 ms` per point), verified **byte-exact on 6/6 Track Z8 JSONL vectors**.

### 100% Honest Signer vs Verifier Scope Boundary

- **Verifier (`verify_full` & `verify_diamond_wire`): 100% Standalone Pure Safe-Rust, Zero Oracles.**
  Given **only** raw wire bytes `(pk_bytes, sig_bytes, msg)` and public domain parameters `(e_ver_base, L_ch = 43)`, the Rust verifier performs the entire protocol with zero external data or precomputed torsion hints:
  1. Strict canonical wire unpack (rejecting $N \ge 128 p^6$, non-zero trailing padding bits, header/step-0 mismatch, out-of-range tags),
  2. Point recovery (`Tier-4` Macaulay or `Z8 Tier-3` Stickelberger),
  3. $\mathcal{H}_7$ membership verification (`check_4eq` + `check_full10` on both `u_pk` and `u_auxp`),
  4. Zero-oracle canonical $\mathcal{O}_7^+$-symplectic `2^{e_ver+1}`-torsion basis construction purely in $\mathbb{P}^7$ (`build_canonical_o7_symplectic_basis_p7`, 4 deterministic $\mathcal{H}_7$ walks + guided halving + recursive 3D Pohlig–Hellman + Lubicz–Robert Weil pairing),
  5. $\mathcal{O}_7^+$-compressed $M_{\mathcal{O}_7^+}$ decompression (`piv`, `u2'`, `9*(e_ver+1)` bits) and pure-$\mathbb{P}^{63}$ `6D-Kani` `e_ver`-step balanced-tree isogeny chain,
  6. `WHT-4096` splitting check (`n_van == 784/2080`) + `Sp_12(F_2)` factor extraction + `Sp_6(F_2)` $\mathcal{H}_7$ frame alignment,
  7. Full 43-step backward `dual_ch` walk (`u_ch -> u_com`) + pure-Rust FIPS 180-4 **SHA-256** Fiat–Shamir re-derivation $H(\text{"Humbert7Sign-2D-Z10-FS-v1|"} \| \mathrm{pk}_{\mathrm{canon}} \| \mathrm{vid}_{\mathrm{com}} \| \mathrm{msg})$ + full 43-step forward `WHT-16` challenge walk (`u_com -> u_ch'`) verifying $\mathrm{vid}(\mathrm{u}_{\mathrm{ch}}') = \mathrm{vid}(\mathrm{u}_{\mathrm{ch}})$.

- **Signer (`keygen_wht16_online`, `commit_and_challenge_walk_online`, `sign_from_z10_witness`): Transparent Separation of Pure-Rust vs Precomputed `E_0^3` Witness.**
  - **Implemented & timed in 100% pure Safe-Rust:** online `WHT-16` secret-walk `KeyGen` + Tier-4 / Z8 Tier-3 encoding + canonical basis; online `Commit` + real SHA-256 43-step forward & backward (`dual_ch`) challenge walks on arbitrary messages; `O_7^+`-KLPT core primitives (`voronoi_cvp_o7`, `cornacchia_o7i`, `reduce_o7_ideal`, `represent_integer_o0`); canonical $\mathcal{O}_7^+$-symplectic basis build; recursive `O(k log k)` 6D Pohlig–Hellman basis translation & mod-16 Kummer sign pinning; `M_{O_7^+}` extraction & `8u_2'` compression; 6D-Kani self-verification; and both Tier-4 and Z8 Tier-3 wire encoding (explicitly including the signer-side Tier-3 candidate `tag` search cost!).
  - **Generated offline via Track U Python engine (`6,853` LOC arbitrary-precision endomorphism-ring engine):** the `E_0^3[2^f]` endomorphism-ring `IdealToIsogeny` / 12D HNF+LLL / $\mathcal{O}_7^+$-Brahmagupta Qlapoti witness (`keygen_e0`, `commit_e0`, `hensel_isog2ideal`, `lll_hnf`, `s4_qlapoti`, `s5_push_e0`), generated with **real SHA-256 (`L_ch = 43`, zero `fs_xor_pad`)** by [`scripts/gen_z10_sha256_vectors.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/scripts/gen_z10_sha256_vectors.py) and stored in [`output/z10_sha256_vectors.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/output/z10_sha256_vectors.json) (`111.0 s` Python @ `P130_C11`, `142.3 s` Python @ `P194_C19`, itemized below). Porting the 12D LLL / arbitrary-precision $E_0^3$ Qlapoti endomorphism engine to standalone Rust remains a separate future engineering track.

---

## 2. Exact Wire Sizes (`Tier-4` & `Z8 Mixed-Radix Tier-3`)

All byte counts below are directly asserted in `cargo test --release` (`test_track_u_z3_diamonds_exact_wire_sizes_and_verify`, `test_full_e2e_real_sha256_p130_c11_and_security_negatives`, `test_full_e2e_real_sha256_p194_c19_and_security_negatives`).

| Profile | Prime / Limbs | `e_ver` (`e_off`) | Wire Format | `pk` (B) | `aux'` (B) | Body (B) | `sig` (B) | **`pk + sig` (B)** | Vector Source |
| :--- | :--- | :---: | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`P130_C11`** | 130b / 3L | 67 (`+0`) | **Tier-4 (Track Z3)** | **136** | 136 | 94 | **230** | **366** | Track U/Z3 & Z10 SHA-256 |
| **`P130_C11`** | 130b / 3L | 67 (`+0`) | **Z8 Mixed-Radix Tier-3** | **98** | 98 | 94 | **192** | **290** | Track U/Z8 & Z10 SHA-256 |
| **`P194_C19`** | 194b / 4L | 98 (`+0`) | **Tier-4 (Track Z3)** | **200** | 200 | 129 | **329** | **529** | Z10 Real SHA-256 (`e_off=0`) |
| **`P194_C19`** | 194b / 4L | 99 (`+1`) | **Tier-4 (Track Z3)** | **200** | 200 | 130 | **330** | **530** | Track U/Z3 (`e_off=1`) |
| **`P194_C19`** | 194b / 4L | 98 (`+0`) | **Z8 Mixed-Radix Tier-3** | **146** | 146 | 129 | **275** | **421** | Z10 Real SHA-256 (`e_off=0`) |
| **`P194_C19`** | 194b / 4L | 99 (`+1`) | **Z8 Mixed-Radix Tier-3** | **146** | 146 | 130 | **276** | **422** | Track U/Z8 (`e_off=1`) |

### Two Exact Wire-Layout Notes (Verified Against Track Z3 & Track Z8)

1. **Exact Track Z3 Tier-4 `pk` / `sig` split (`136+230 = 366 B`, `200+330 = 530 B`):** Each Tier-4 point stores 4 coordinates in $\mathbb{F}_{p^2}$ (`8` elements of $\mathbb{F}_p$): at `P130_C11` (`17 B` per $\mathbb{F}_p$ limb), `8 × 17 = 136 B` per point (`pk = 136 B`, `sig = 136 + 94 = 230 B`, total **`366 B`**); at `P194_C19` (`25 B` per $\mathbb{F}_p$ limb), `8 × 25 = 200 B` per point (`pk = 200 B`, `sig = 200 + 130 = 330 B`, total **`530 B`** at `e_ver=99`, or `200 + 129 = 329 B`, total **`529 B`** at `e_ver=98`). Note that the `100 / 148 B` figure corresponds to 3-coordinate byte-aligned Tier-3 (`6×17 - 2` / `6×25 - 2`, superseded by Z8 mixed-radix `98 / 146 B`), while Track Z3's `366 / 530 B` totals are exact `136+230` and `200+330`.
2. **Exact Z8 Contiguous Bit-Packed Body (`94 B` @ `e_ver=67`, `129 B` @ `e_ver=98`, `130 B` @ `e_ver=99`):** Packing the 1-byte header (`8` bits: `e_off[7:6] | piv[5:4] | u2'[3:1] | ch_factor[0]`? Note: in `wire.rs` bit layout is `dual_step0_is8[0] | ch_factor[1] | u2'[4:2] | piv[6:5] | e_off[7]`, matching Track Z3/Z8), `9*(e_ver+1)` matrix bits, and `43*3 = 129` `dual_ch` bits contiguously yields `ceil((8 + 9*(e_ver+1) + 129)/8)` = **`94 B`** (`749` used bits, `3` zero padding bits) at `e_ver=67`, **`129 B`** (`1028` used bits, `4` zero padding bits) at `e_ver=98`, and **`130 B`** (`1037` used bits, `3` zero padding bits) at `e_ver=99`. This resolves Track Z3's 1-bit `dual_ch` byte-alignment note losslessly for all 43 steps while matching both the exact `366/530 B` (Tier-4) and `290/422 B` (Z8 Tier-3) totals.
3. **Z8 JSONL Byte-Exact Replay (`6/6`):** All 6 Track Z8 reference hex encodings (`P130_C11.jsonl` `98 B × 3`, `P194_C19.jsonl` `146 B × 3`) decode to the bit-exact ground-truth $\mathcal{H}_7$ points and re-encode byte-for-byte identically (`BYTE-EXACT=true`, `6/6`).

---

## 3. Honest End-to-End Benchmarks on Apple M4 Pro

All verification timings below are **medians over 5 independent full runs** from raw wire bytes (`RUSTFLAGS="-C target-cpu=native" cargo run --release --example bench_z10_e2e`, single-threaded, `#![forbid(unsafe_code)]`, 0 external crates; raw log in [`output/z10_e2e_bench_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/output/z10_e2e_bench_m4pro.txt)). One-time static `OnceLock` initialization of the 72 $I_{10}(\mathcal{H}_7)$ polynomials + Tier-4 & Two-Stage Markowitz Tier-3 schedules + first solve takes `1,384.02 ms` once per process.

### 3.1 Full End-to-End Verification Breakdown — `P130_C11` (`130b`, `e_ver = 67`, `L_ch = 43`)

| Verification Phase | Tier-4 **COLD** (`366 B`) | Tier-4 **WARM** (cached `pk`) | Z8 Tier-3 **COLD** (`290 B`) | Z8 Tier-3 **WARM** (cached `pk`) |
| :--- | :---: | :---: | :---: | :---: |
| Wire unpack (strict canonicality) | `0.002 ms` | `0.002 ms` | `0.065 ms` | `0.030 ms` |
| Point decomp `pk` / `aux'` | `48.19 / 48.06 ms` (`96.26 ms`) | `0.00 / 48.09 ms` (`48.09 ms`) | `757.15 / 757.29 ms` (`1514.43 ms`) | `0.00 / 761.55 ms` (`761.55 ms`) |
| $\mathcal{H}_7$ membership (`4eq+full10` ×2) | `0.297 ms` | `0.296 ms` | `0.312 ms` | `0.319 ms` |
| Canonical $\mathcal{O}_7^+$ basis (`pk` / `aux'`) | `259.28 / 257.53 ms` | `0.00 / 257.80 ms` | `259.85 / 258.29 ms` | `0.00 / 257.13 ms` |
| 6D-Kani `e_ver=67` chain (`k1/glue/init/tree`) | `316.42 ms` (`0.05/1.26/266.26/49.23`) | `317.40 ms` (`0.05/1.25/266.44/49.64`) | `317.92 ms` (`0.06/1.28/267.38/49.17`) | `316.65 ms` (`0.05/1.27/266.08/49.27`) |
| `WHT-4096` split (`n_van = 784/2080`) | `0.465 ms` | `0.463 ms` | `0.466 ms` | `0.461 ms` |
| `Sp_6(F_2)` $\mathcal{H}_7$ frame alignment | `0.163 ms` | `0.163 ms` | `0.164 ms` | `0.165 ms` |
| 43-step `WHT-16` SHA-256 walk (bwd+fwd, 9-nb sorted) | `49.04 ms` | `49.56 ms` | `48.93 ms` | `49.17 ms` |
| **Pure Core (Basis + 6D-Kani + Walk)** | **`882.90 ms`** | **`625.38 ms`** | **`885.62 ms`** | **`623.57 ms`** |
| **TOTAL END-TO-END VERIFY (from wire bytes)** | **`980.31 ms`** | **`674.27 ms`** | **`2402.62 ms`** | **`1384.59 ms`** |

*(For reference, raw 43-step fixed-frame `WHT-16` walk without 9-neighbor canonical sorting is `2.137 ms` (`49.70 us/step`); full 9-neighbor `Sp_6(Z)`-invariant sorting + SHA-256 verification takes `24.63 ms` backward + `25.34 ms` forward = `49.97 ms`.)*

### 3.2 Full End-to-End Verification Breakdown — `P194_C19` (`194b`, `e_ver = 98`, `L_ch = 43`)

| Verification Phase | Tier-4 **COLD** (`529 B`) | Tier-4 **WARM** (cached `pk`) | Z8 Tier-3 **COLD** (`421 B`) | Z8 Tier-3 **WARM** (cached `pk`) |
| :--- | :---: | :---: | :---: | :---: |
| Wire unpack (strict canonicality) | `0.003 ms` | `0.002 ms` | `0.094 ms` | `0.048 ms` |
| Point decomp `pk` / `aux'` | `65.07 / 64.90 ms` (`129.98 ms`) | `0.00 / 65.06 ms` (`65.06 ms`) | `1028.34 / 1055.28 ms` (`2083.62 ms`) | `0.00 / 1056.90 ms` (`1056.90 ms`) |
| $\mathcal{H}_7$ membership (`4eq+full10` ×2) | `0.408 ms` | `0.412 ms` | `0.448 ms` | `0.455 ms` |
| Canonical $\mathcal{O}_7^+$ basis (`pk` / `aux'`) | `686.47 / 690.30 ms` | `0.00 / 692.44 ms` | `684.84 / 688.79 ms` | `0.00 / 692.90 ms` |
| 6D-Kani `e_ver=98` chain (`k1/glue/init/tree`) | `633.60 ms` (`0.07/1.75/525.05/106.98`) | `628.46 ms` (`0.07/1.69/519.73/106.62`) | `629.10 ms` (`0.07/1.72/520.98/106.47`) | `629.43 ms` (`0.07/1.71/520.31/106.13`) |
| `WHT-4096` split (`n_van = 784/2080`) | `0.481 ms` | `0.478 ms` | `0.471 ms` | `0.464 ms` |
| `Sp_6(F_2)` $\mathcal{H}_7$ frame alignment | `0.216 ms` | `0.212 ms` | `0.210 ms` | `0.206 ms` |
| 43-step `WHT-16` SHA-256 walk (bwd+fwd, 9-nb sorted) | `78.32 ms` | `78.21 ms` | `77.88 ms` | `78.08 ms` |
| **Pure Core (Basis + 6D-Kani + Walk)** | **`2089.39 ms`** | **`1399.80 ms`** | **`2081.29 ms`** | **`1401.09 ms`** |
| **TOTAL END-TO-END VERIFY (from wire bytes)** | **`2218.80 ms`** | **`1465.03 ms`** | **`4175.23 ms`** | **`2485.12 ms`** |

*(Original Track U/Z3 diamonds without the 43-step walk verify cold in `933.3 ms` Tier-4 / `2373.8 ms` Z8 Tier-3 on `P130_C11` (`366/290 B`) and `2184.4 ms` Tier-4 / `4102.2 ms` Z8 Tier-3 on `P194_C19` (`530/422 B`, `e_ver=99`).)*

### 3.3 Signer-Side Component Timings (Pure Rust vs Precomputed Python `E_0^3` Witness)

| Component | Runtime Environment | `P130_C11` | `P194_C19` |
| :--- | :--- | :---: | :---: |
| Online `KeyGen` WHT-16 walk (`120` / `180` steps) | **Pure Safe-Rust** | `5.73 ms` | `13.90 ms` |
| Online `KeyGen` `pk` encode (Tier-4 / Z8 Tier-3 incl. `tag` search) | **Pure Safe-Rust** | `0.002 ms` / `761.08 ms` | `0.004 ms` / `1032.07 ms` |
| Online `SHA-256` 43-step challenge walk (`fwd` + `dual_ch`) | **Pure Safe-Rust** | `25.34 + 24.63 = 49.97 ms` | `39.48 + 38.85 = 78.33 ms` |
| Signer canonical $\mathcal{O}_7^+$ bases (`pk` + `aux'`) | **Pure Safe-Rust** | `259.61 + 258.49 ms` | `696.24 + 688.41 ms` |
| Signer 6D Pohlig–Hellman + `M_{O_7^+}` extraction & compression | **Pure Safe-Rust** | `885.60 ms` | `1954.54 ms` |
| Signer 6D-Kani self-verification (`n_van == 784/2080`) | **Pure Safe-Rust** | `316.51 ms` | `631.65 ms` |
| Signer `sig` wire encode (Tier-4 / **Z8 Tier-3 incl. `tag` search!**) | **Pure Safe-Rust** | `0.001 ms` / `763.14 ms` | `<0.001 ms` / `1064.83 ms` |
| `O_7^+`-KLPT primitives (`CVP`, `ideal_reduce`, `RepInt`, `Cornacchia`) | **Pure Safe-Rust** | `0.026 ms` (self-check) | `0.026 ms` (self-check) |
| Offline `E_0^3` `keygen_e0` + `commit_e0` | Python (`z10_sha256_vectors.json`) | `28,735 + 16,345 ms` | `54,490 + 33,697 ms` |
| Offline `E_0^3` `hensel_isog2ideal` + `lll_hnf` + `s4_qlapoti` + `s5_push_e0` | Python (`z10_sha256_vectors.json`) | `1,904 + 1,496 + 39,660 + 20,639 ms` | `2,283 + 3,553 + 30,986 + 14,322 ms` |

> **Key Engineering Insight:** Tier-4 (`366 B` @ `P130_C11`) achieves **sub-second cold end-to-end verification (`980.31 ms`)** and **`674.27 ms` warm verification** on M4 Pro, with near-zero encoding cost (`0.002 ms`). Z8 Mixed-Radix Tier-3 cuts another `76 B` (`290 B`, `-20.8%`) at the cost of `~757 ms` per point on both Signer (candidate `tag` search) and Verifier (`1,384.59 ms` warm / `2,402.62 ms` cold).

---

## 4. Security & Negative Rejection Test Matrix (`22/22` PASS)

Both `cargo test --release` (default flags) and `RUSTFLAGS="-C target-cpu=native" cargo test --release` pass **100% (`17/17` unit + `5/5` integration tests, 0 warnings, 0 panics)**.

| # | Test / Adversarial Scenario | Profiles & Formats Covered | Expected & Verified Outcome |
| :-: | :--- | :--- | :--- |
| 1 | NIST FIPS 180-4 SHA-256 test vectors (empty, `"abc"`, 448-bit, streaming) | Pure-Rust `sha256.rs` | Exact digest match |
| 2 | Track Z8 JSONL byte-exact decompression & re-encoding | `P130_C11` (`98 B × 3`), `P194_C19` (`146 B × 3`) | **6/6** bit-exact point + byte-exact wire |
| 3 | Track U / Z3 cryptographic 6D-Kani diamonds | `P130_C11` (`366/290 B`), `P194_C19` (`530/422 B`) | `n_van == 784/2080`, `check_full10 == true` |
| 4 | Real-SHA-256 (`L_ch = 43`) Full E2E Sign $\to$ Verify (Cold & Warm) | `P130_C11` & `P194_C19`, Tier-4 & Z8 Tier-3 | **ACCEPT** (`n_van == 784/2080`, exact `vid_ch`) |
| 5 | **Wrong message** (1-bit flip in `msg`) | `P130_C11` & `P194_C19`, Tier-4 & Z8 Tier-3 | **REJECT** (`VerifyError::ChallengeWalkMismatch`) |
| 6 | **1-bit flip in `pk`** | `P130_C11` & `P194_C19`, Tier-4 & Z8 Tier-3 | **REJECT** (clean error, 0 panics) |
| 7 | **1-bit flip in `sig`** (`aux'` point, `M_{O_7^+}` matrix, `dual_ch` walk) | `P130_C11` & `P194_C19`, Tier-4 & Z8 Tier-3 | **REJECT** across all 3 signature sections |
| 8 | **Non-canonical Z8 overflow** ($N = 128 p^6 \ge 128 p^6$) in `pk` and `sig` | `P130_C11` & `P194_C19`, Z8 Tier-3 | **REJECT** (`WireError::NonCanonicalMixedRadixOverflow`) |
| 9 | **Non-zero trailing padding bit** (`|= 0x80` on final body byte) | `P130_C11` & `P194_C19`, Tier-4 & Z8 Tier-3 | **REJECT** (`WireError::NonCanonicalTrailingBits`) |
| 10 | **Header / step-0 mismatch** (`dual_step0_is8 == 1` with `digits[0] != 0`) | `P130_C11` & `P194_C19`, Z8 Tier-3 | **REJECT** (`WireError::HeaderStep0Mismatch`) |
| 11 | **Z8 Tier-3 tag out of range** (`tag = 99` > candidate count, plus `tag >= 128`) | `P130_C11` & `P194_C19`, Z8 Tier-3 | **REJECT** (`VerifyError::TagOutOfCandidates` / `TagOutOfRange`) |
| 12 | **Invalid $\mathcal{H}_7$ point** (perturbed coordinate off $\mathcal{H}_7$) | `P130_C11` & `P194_C19` | **REJECT** (`check_4eq == false`, `check_full10 == false`, Tier-4 rank `268`) |
| 13 | **Invalid 6D-Kani matrix** (non-isotropic / corrupted `M`) | `P130_C11` & `P194_C19` | **REJECT** cleanly by `run_generic_6d_kani_p7_checked` (0 panics) |
| 14 | **Online fresh KeyGen + 43-step SHA-256 walks** on multiple messages | `P130_C11` (32-step KeyGen, 2 random msgs) | Distinct `vid_ch` & `dual_ch`, bit-exact wire roundtrip |

---

## 5. Crate Layout & Verification Artifacts

| File | LOC | Role |
| :--- | :---: | :--- |
| [`Cargo.toml`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/Cargo.toml) | 13 | Zero-dependency Rust 2024 crate manifest (`opt-level=3`, `lto="thin"`, `codegen-units=1`) |
| [`src/lib.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/src/lib.rs) | 31 | `#![forbid(unsafe_code)]` crate root exporting all 10 modules |
| [`src/field.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/src/field.rs) | 910 | Multi-limb Montgomery $\mathbb{F}_p, \mathbb{F}_{p^2}$ (`P83`, `P88`, `P130`, `P130_C11`, `P192_C69`, `P194_C19`) + strict byte I/O |
| [`src/o7.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/src/o7.rs) | 670 | $\mathcal{O}_7^+ = \mathbb{Z}[\alpha]$ norm-Euclidean ring, $\mathbb{F}_8$, symplectic $135\to 9$ |
| [`src/theta_h7.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/src/theta_h7.rs) | 671 | `P_0..P_2`, `check_4eq`, `check_full10`, `WHT-16` $(2,2,2)$-isogeny step (`step_h7_first9`, `step_h7_push_fast`) |
| [`src/klpt.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/src/klpt.rs) | 689 | Voronoi CVP ($R_3^2 = 53/28$), $\mathcal{O}_7^+[i]$-Cornacchia, ideal reduction, $\mathcal{O}_0$-`RepresentInteger` |
| [`src/kani6d.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/src/kani6d.rs) | 2,649 | Pure-$\mathbb{P}^7$ / $\mathbb{P}^{63}$ 6D-Kani checked engine, dynamic `t2_ab6`, active-subset + precomputed `h_sq` 6D ladder, `WHT-4096` split |
| [`src/sha256.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/src/sha256.rs) | 274 | Pure-Rust FIPS 180-4 SHA-256, `Sp_6(Z)`-invariant vertex IDs, domain-separated Fiat–Shamir challenge |
| [`src/wire.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/src/wire.rs) | 638 | Pure-Rust `BigUint`, Track Z3 Tier-4 & Track Z8 Mixed-Radix Tier-3 codecs + strict canonicality checks |
| [`src/i10_compress.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/src/i10_compress.rs) | 1,590 | Exact 72 $I_{10}(\mathcal{H}_7)$ polynomials, Tier-4 Macaulay `288×268` & Tier-3 Two-Stage Markowitz + Stickelberger + Brent–Kung Frobenius |
| [`src/o7_basis.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/src/o7_basis.rs) | 1,776 | Zero-oracle canonical $\mathcal{O}_7^+$-symplectic basis builder, Weil pairing, recursive `O(k log k)` 3D/6D Pohlig–Hellman, `M_{O_7^+}` codec |
| [`src/protocol.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/src/protocol.rs) | 1,246 | Complete `verify_full` (Cold/Warm), `verify_diamond_wire`, `keygen_wht16_online`, `commit_and_challenge_walk_online`, `sign_from_z10_witness` |
| [`tests/e2e_security_tests.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/tests/e2e_security_tests.rs) | 433 | End-to-end positive & adversarial negative security test suite |
| [`examples/bench_z10_e2e.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/examples/bench_z10_e2e.rs) | 407 | Apple M4 Pro 5-run median benchmark harness |
| [`scripts/gen_z10_sha256_vectors.py`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/scripts/gen_z10_sha256_vectors.py) | 501 | Real-SHA-256 (`L_ch = 43`, zero `fs_xor_pad`) `E_0^3` witness generator for `P130_C11` & `P194_C19` |
| [`output/z10_sha256_vectors.json`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/output/z10_sha256_vectors.json) | — | Real-SHA-256 `P130_C11` & `P194_C19` cryptographic witnesses |
| [`output/z10_e2e_bench_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z10_humbert7sign_rust_e2e/output/z10_e2e_bench_m4pro.txt) | 150 | Raw Apple M4 Pro benchmark output log |
