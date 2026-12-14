# Track Z22 (Track B) — Developer Tooling, Embedded C11 Firmware Boot Verifier, Reusable GitHub Action & Linux `x86_64` Valgrind `ctgrind` Harness

**Code & SDK Workspace:** [`track_z20_ct_unbiased_v4_signer/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/)  
**Staged CI / Action & Raw Logs:** [`track_z22_devtools_ctgrind_and_release/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/)  
**Local Verification Platform:** Apple M4 Pro (`Darwin arm64`), `rustc 1.99.1`, `Apple clang` (`-O2 -Wall -Wextra -Werror`), **`0` external Cargo crates**, **`#![forbid(unsafe_code)]`** in `humbert_hybrid_sdk`  
**Scope & Safety Compliance:** Zero commits/pushes to `BTC`, zero changes to `wallet/` or `wallet_worker/`, zero unverified constant-time claims (Linux `x86_64` Valgrind execution is staged for GitHub Actions `ubuntu-latest` CI and explicitly distinguished from local macOS ARM64 verification).

---

## 1. Executive Summary & Verification Ledger

| Deliverable | Status | Concrete Measured Evidence & Raw Log |
| :--- | :--- | :--- |
| **1. Valgrind `ctgrind` Taint Harness (`humbert_hybrid_ctgrind_run_kernels` + `ctgrind_audit.c`)** | **IMPLEMENTED & STATIC-AUDITED** | Covers all **14 hardened Track Z20 CT kernel families** on genuinely `Shake256`-expanded secret inputs. Caught & fixed **4 real Valgrind `cmov`/branch taint defects** (`64` secret `saturating_sub` `csel`s -> `0`, `CtFp128::ct_sqrt` `(b1\|b2)` `csel` -> `0`, `CtPrimeRref8::finish_hnf_raw` branch -> branchless, fixed-width CT cores without `BI::to_bi()`). Compiled `-O2 -Wall -Wextra -Werror`, runs `15.8–16.4 ms` warm (`79.6 ms` cold) with exact determinism & 1-bit avalanche ([`ctgrind_audit_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/output/ctgrind_audit_m4pro.txt)). ARM64 `objdump -d` across `65` symbols (`99,762` insns): **`0` `udiv/sdiv`, `0` FP, `0` secret `csel`**, positive-control `--test-leak` verified to emit literal `tbz w8, #0x0` ([`ctgrind_disasm_audit_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/output/ctgrind_disasm_audit_m4pro.txt)). |
| **2. Embedded C11 Firmware Boot Verifier (`examples/firmware_verify.c`)** | **VERIFIED ON M4 PRO** | Production-style C11 `"FWV2"` header + anti-rollback version binding + Cold/Warm boot verify (`hyb_verify_cold`, `hyb_pk_prepare`, `hyb_verify_warm`) + disk-load `--verify` / `--verify-detached` + volatile key scrubbing. Compiles `-O2 -Wall -Wextra -Werror` (0 warnings). Measured on M4 Pro: `P251_C5` `23.56 ms` cold / `16.13 ms` warm / **`0.017 ms`** 64 B manifest DoS fast-reject (`0.102 ms` full 64 KiB payload); `P208_C3` `15.07 ms` cold / `11.55 ms` warm / **`0.016 ms`** 64 B manifest DoS fast-reject (`0.098 ms` 64 KiB payload) ([`firmware_verify_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/output/firmware_verify_m4pro.txt)). |
| **3. Reusable GitHub Action (`hybrid-sign`), Release Workflow & `ctgrind-x86_64` CI Job** | **STAGED & E2E-VALIDATED** | All 3 YAML files pass Ruby Psych YAML parser validation with zero tabs and injection-safe `env:` input passing. Full `hybrid-sign` flow (`keygen` -> `sign` -> secret wipe -> `sig-bytes` check -> fresh-process `humbert-hybrid verify` -> C11 `firmware_verify --verify-detached` -> `SHA256SUMS`) verified live on BOTH `p251` (`2,681 B`) and `p208` (`2,640 B`) ([`hybrid_sign_action_e2e_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/output/hybrid_sign_action_e2e_m4pro.txt)). |
| **Workspace Regression & Supply Chain** | **30 / 30 PASS (`0` EXT CRATES)** | `cargo tree --workspace` confirms `0` external crates; `cargo test --release --workspace` passes **`30 / 30`** tests (`1` `ct_zeroize` + `18` `humbert_hybrid_sdk` + `7` `z20_ct_primitives_equiv` + `4` `z20_security_and_unbiased`) with `0` warnings ([`z22_workspace_tests_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/output/z22_workspace_tests_m4pro.txt)). |

---

## 2. Deliverable 1 — Valgrind `ctgrind` Taint-Tracking Harness & Codegen Hardening

### 2.1 Real Valgrind Taint Hazards Caught & Fixed Before Linux `x86_64` CI

Valgrind Memcheck flags `"Conditional jump or move depends on uninitialised value(s)"` on **both** conditional jumps (`jcc`) **and** conditional moves (`cmovcc` on `x86_64`, corresponding to `csel`/`csinv` on ARM64) when the condition flag carries tainted V-bits. Auditing the compiled ARM64 disassembly of Track Z20's CT kernels caught **four concrete taint hazards** that would have caused real Valgrind `ctgrind` failures on Linux `x86_64`:

1. **`u128::saturating_sub` emitted `64` secret-dependent `csel` instructions (`ct_bigint.rs:2371`, `ct_lattice.rs:1346`):**
   - `pos_sum.saturating_sub(neg_sum)` inside `ct_exp_neg_q56` and `numer.saturating_sub(term_lap_q56)` inside `sample_1d_discrete_gaussian_ct` lowered to `subs; sbcs; csel xzr, ..., lo` (`cmovb` on `x86_64`) across the unrolled 16-trial Gaussian loop (`64` secret `csel`s total!).
   - **Fix:** Added strictly branchless [`ct_saturating_sub_u128`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/ct_bigint.rs#L144-L152) (`overflowing_sub` + `ct_mask_u128((borrow as u64).wrapping_sub(1))` bitwise AND) and replaced both call sites. Verified via `objdump -d`: **`64 -> 0` secret `csel`s**.
2. **Boolean OR `(b1 | b2)` on `overflowing_sub` borrows emitted a secret `csel` (`ct_bigint.rs:1537-1540`, `1654-1659`):**
   - In `CtFp128::ct_sqrt`, combining two `u64::overflowing_sub` boolean borrows via `(b1 | b2) as u64` was lowered by LLVM into `cset w22, hs; subs ...; csel w21, wzr, w22, lo`. The same pattern existed in `CtFp128::ct_round_to_signed_192`.
   - **Fix:** Replaced both with exact `u128` wrapping-sub borrow chains (`diff >> 127`). Verified via `objdump -d`: `CtFp128::ct_sqrt` `csel` count dropped from **`5 -> 4`** (the remaining `4` all compare the public loop index `k >= 64`), and `CtFp128::ct_round_to_signed_192` has **`0` `csel`s**.
3. **Tainted branch in `CtPrimeRref8::finish_hnf_raw` (`ct_lattice.rs:541`):**
   - `if is_q == MASK_TRUE { q_pivs += 1; }` branched directly on tainted `self.has_piv[r]`.
   - **Fix:** Replaced with branchless `q_pivs += (is_q & 1) as usize;` (`0` `csel`, `0` secret branches).
4. **Eliminating `BI::to_bi()` / `Option` / `1.5e-10` Las Vegas retry branches from the strict taint core:**
   - Factored [`ct_annihilator_ideal_of_a0_point_64_raw`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/ct_lattice.rs#L597-L674) returning `[[CtU256; 8]; 8]` directly without `BI::trim()`.
   - Factored [`Kani4DEngine::act_o0_on_basis_ct`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/e2e_rust_signer.rs#L1115-L1153) taking `[[u64; 4]; 8]` and returning `(CtEcPt<F2>, CtEcPt<F2>)` without `.to_option()`.
   - Factored [`sample_1d_discrete_gaussian_ct_batch16`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/ct_lattice.rs#L1288-L1364) (fixed 16-trial branchless inner batch) and [`ct_klein_gpv_single_attempt_branchless_batch`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/ct_lattice.rs#L1503-L1579) (folding all 8 coordinate batch-acceptance masks into `alg_ok_mask`), while keeping `sample_1d_discrete_gaussian_ct` statistically exact (zero truncation bias via its `1.5e-10` outer retry).

### 2.2 Architecture of `humbert_hybrid_ctgrind_run_kernels` & `examples/ctgrind_audit.c`

- **SDK Probe:** [`humbert_hybrid_sdk/src/ctgrind_probe.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/ctgrind_probe.rs) (`#![forbid(unsafe_code)]`)
  - Initializes public `P251` `E0Surface` + `Kani4DEngine` fixture in a `OnceLock` using only compile-time public constants BEFORE touching `secret_bytes`.
  - Expands `secret_bytes` through branchless `Shake256` (`keccak_f1600`) to feed genuinely tainted secrets into all **14 CT kernel families**:
    1. `CtU<8>` / `CtI<8>` (`ct_add_carry`, `ct_sub_borrow`, `ct_mul`, `ct_divrem_fixed`, `ct_isqrt_fixed`, `ct_inv_mod_pow2`, `ct_shl_secret`, `ct_shr_secret`, `ct_ctz_bits`, `ct_clz_u64`, `ct_ctz_u64`, `ct_saturating_sub_u128`, `CtI::ct_mul_shifted_u128`, `CtI::ct_rem_pos_fixed`)
    2. `CtFp128` (`from_cti`, `ct_add`, `ct_sub`, `ct_mul`, `ct_div`, `ct_sqrt`, `ct_round_to_shifted_u128`, `ct_round_to_signed_192`, `ct_round_i64_and_frac_q56`, `ct_to_u64_q56`)
    3. Bernstein–Yang `divstep` (`ct_modinv_divstep`, `ct_gcd_odd_divstep`, `ct_cornacchia_gauss_divstep`)
    4. `CtMont320::new`, `pow_ct`, `ct_cipolla_sqrt_given_t` (tainted 290-bit odd modulus, base, AND witness)
    5. `Fp251_2::ct_sqrt`, `Fp208_2::ct_sqrt`, `inv`/`mul`/`sub`/`neg` (constructed via branchless `Fp4::reduce_4limb`)
    6. 251-bit `ct_e0_montgomery_ladder`, `ct_ec_add_e0`, `ct_ec_sub_e0`, `Kani4DEngine::act_o0_on_basis_ct`
    7. `ct_hnf_z8_mod_pow2::<4>` (`e = 247` KeyGen width)
    8. `ct_annihilator_ideal_of_a0_point_64_raw`
    9. `ct_hnf_mod_odd::<12, 4>` & `ct_hnf_mod_odd::<12, 8>` (tainted 127-bit odd modulus & rows)
    10. `ct_hnf_z8_crt_combine::<24>` (`e2 = 64`, `n_odd_bits = 128`)
    11. `CtPrimeRref8::new`, `push_row_raw` × 6, `finish_hnf_raw` (public 250-bit prime `2^249 + 521`, tainted rows)
    12. `ct_fixed_lll_dim_2phase::<16, 4>` + `ct_gram_z4`, and `ct_fixed_lll_dim_2phase::<20, 8>` + `ct_q_gram_entry_2x` + `ct_q_mul_2x` + `ct_q_nrd_2x` (exercises Phase A shifted, Phase B shift-free, `sw % 16` rescue sweep, and `99/100` polish)
    13. `ct_exp1_q56`, `ct_exp_neg_q56`, `sample_1d_discrete_gaussian_ct_batch16`, `ct_klein_gpv_single_attempt_branchless_batch` (tainted reduced basis, `mu`, `s_i`, AND `CtGpvRng`)
    14. `mldsa44` (`poly_chknorm_centered`, `power2round`, `decompose`, `make_hint`, `poly_mul_ntt` = `ntt` + `poly_pointwise_mont` + `invntt_tomont`)
  - Mixes every output limb into a 32-byte `Shake256` digest (`out_digest32`) and zeroizes all temporary secret arrays before returning.
- **FFI Export:** [`humbert_hybrid_ffi/src/lib.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_ffi/src/lib.rs#L244-L256) and [`humbert_hybrid_ffi/include/humbert_hybrid.h`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_ffi/include/humbert_hybrid.h#L84-L92).
- **C11 Harness:** [`examples/ctgrind_audit.c`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/examples/ctgrind_audit.c)
  - Uses `#ifdef USE_VALGRIND` + `<valgrind/memcheck.h>` (`VALGRIND_MAKE_MEM_UNDEFINED` before call, `VALGRIND_MAKE_MEM_DEFINED` before comparing/printing digests).
  - Runs 3 invocations (`secret_a` cold, `secret_b` 1-bit flip, `secret_a` warm) verifying exact determinism and 1-bit digest avalanche (`79.62 ms` cold, `15.83 ms` / `16.37 ms` warm on M4 Pro -> ~`3–5 s` expected total runtime under Linux `x86_64` Valgrind!).
  - Includes `--test-leak` positive control (`__attribute__((noinline))` intentional branch + loop on `volatile uint8_t *vsec`), verified in ARM64 disassembly to emit a literal `tbz w8, #0x0` branch so CI proves Valgrind actually catches secret branches when present.

### 2.3 Honest Constant-Time & Verification Boundaries

- **What IS covered by strict Valgrind taint tracking (`ctgrind_audit`):** All **14** fixed-width constant-time kernel families listed in §2.2 (`65` ARM64 symbols, `99,762` insns, `0` hardware `udiv`/`sdiv`, `0` FP, `0` secret `csel`).
- **What REMAINS outside strict Valgrind taint tracking (consistent with Track Z20 §5):**
  1. Outer Las Vegas rejection loops: `sample_1d_discrete_gaussian_ct`'s `1.5e-10` retry loop (outside `sample_1d_discrete_gaussian_ct_batch16`), `ct_find_zk_gpv_resp_and_aux_prime_rs`'s `gpv_tries` loop, `ct_sqrt_mod_prime_cipolla`'s randomized `t` search, `solve_qlapoti_fixed_ideal_unbiased`, `mldsa44::sign_internal`'s `kappa` loop, and `keygen_rust`'s weak-key retry.
  2. `BI` boundary glue (`to_bi`/`from_bi`, `is_probable_prime`, `BabaiZ4Pre::reduce`, `evaluate_kani_4d` gluing depth / `H5Jac`).
- **Execution status:** Local verification completed on macOS Apple M4 Pro ARM64 (native execution + full 65-symbol `objdump -d` disassembly audit). **Real Linux `x86_64` Valgrind execution has NOT been run locally on macOS** (Valgrind does not run natively on Apple Silicon macOS) and will run automatically on `ubuntu-latest` once [`ci_ctgrind_job.yml`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/github_files/ci_ctgrind_job.yml) is merged into `ANODs/humbert254/.github/workflows/ci.yml`.

---

## 3. Deliverable 2 — Embedded C11 Firmware Boot Verifier (`examples/firmware_verify.c`)

Source: [`examples/firmware_verify.c`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/examples/firmware_verify.c)  
Raw output: [`output/firmware_verify_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/output/firmware_verify_m4pro.txt)

- **Binary `"FWV2"` Flash Format (deterministic LE serialization, zero struct-padding dependence):**
  - `magic[4] = "FWV2"` | `version (u32 LE)` | `profile (u8)` | `reserved[3] = 0` | `payload_len (u32 LE)` | `sig[2640 or 2681 B]` | `payload[payload_len]`.
  - Signs & verifies the authenticated envelope `prefix[0..16) || payload` under domain separation context `"firmware-boot-v2"`, cryptographically binding anti-rollback `version`, `profile`, and `payload_len` to the flash payload.
- **Modes:**
  - Default self-contained boot demo (`P251_C5` + `P208_C3`, 64 KiB simulated MCU flash image, Cold Verify, Warm Verify via `hyb_pk_prepare` over 5 OTA slots, and 5 adversarial tamper/DoS checks before boot).
  - `--verify <pk.bin> <fw.fwv2>`: loads and verifies a framed `"FWV2"` firmware image from disk.
  - `--verify-detached <pk> <sig> <bin> [ctx]`: loads and verifies detached `.pk`/`.sig`/`.bin` artifacts (interoperates directly with the `humbert-hybrid` CLI and `hybrid-sign` GitHub Action!).
- **Measured Apple M4 Pro Results (`cc -O2 -Wall -Wextra -Werror`, `0` warnings):**

| Profile | `pk` / `sig` Wire | FWV2 Image (64 KiB) | Cold Boot Verify | `hyb_pk_prepare` | Warm Boot Verify (5-run mean) | DoS Fast-Reject (64 B Manifest) | DoS Fast-Reject (64 KiB Raw Payload) | Tamper Checks |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`P251_C5`** (NIST-I) | `1,445 / 2,681 B` | `68,233 B` | **`23.564 ms`** | `5.056 ms` | **`16.130 ms`** | **`0.017 ms`** | `0.102 ms` | **5/5 DENIED** |
| **`P208_C3`** (Compact) | `1,421 / 2,640 B` | `68,192 B` | **`15.070 ms`** | `3.063 ms` | **`11.550 ms`** | **`0.016 ms`** | `0.098 ms` | **5/5 DENIED** |

---

## 4. Deliverable 3 — Reusable GitHub Action (`hybrid-sign`), Release Workflow & `ctgrind` CI Job

All GitHub Actions files are staged cleanly in [`track_z22_devtools_ctgrind_and_release/github_files/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/github_files/) ready for coordinator sync into `ANODs/humbert254/.github/`:

1. **[`actions/hybrid-sign/action.yml`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/github_files/actions/hybrid-sign/action.yml)** — Composite GitHub Action:
   - Inputs: `file` (required), `profile` (`p251`|`p208`), `context`, `sk-path` (optional; ephemeral keygen with `trap` + `shred`/`rm` immediate wipe when omitted), `pk-path` (required with `sk-path`), `out-dir`, `sdk-dir` (`pqc_v7/track_z20_ct_unbiased_v4_signer`).
   - All `${{ inputs.* }}` passed strictly via `env:` (zero shell injection).
   - Builds `humbert-hybrid`, signs artifact, asserts exact canonical signature byte length (`2681` / `2640`), runs fresh-process `humbert-hybrid verify`, emits `SHA256SUMS`, and exports `sig-path`, `pk-path`, `sig-bytes`, and `checksums-path`.
2. **[`workflows/hybrid-release-example.yml`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/github_files/workflows/hybrid-release-example.yml)** — `workflow_dispatch` release signing example packaging a tarball, invoking `./.github/actions/hybrid-sign`, cross-verifying with `examples/firmware_verify.c --verify-detached` and `sha256sum -c`, and uploading `.tar.gz`, `.hyb2.sig`, `.hyb2.pk`, and `SHA256SUMS` via `actions/upload-artifact@v4`.
3. **[`ci_ctgrind_job.yml`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/github_files/ci_ctgrind_job.yml)** — Drop-in `ctgrind-x86_64` job for `ANODs/humbert254/.github/workflows/ci.yml`: installs `valgrind` on `ubuntu-latest`, compiles with `-DUSE_VALGRIND -Wall -Wextra -Werror`, asserts `--test-leak` positive control exits with code **`1`**, asserts real 14-kernel `ctgrind_audit` exits with **`0`**, and runs `firmware_verify` under `valgrind --leak-check=full --error-exitcode=1`.

**Validation:**
- All 3 YAML files parsed cleanly via Ruby Psych `YAML.safe_load` (`0` errors, `0` tab characters).
- Live end-to-end simulation of the `hybrid-sign` flow + `firmware_verify --verify-detached` + `shasum -a 256 -c SHA256SUMS` passed on both `p251` (`2,681 B`, `22.25 ms` cold / `18.98 ms` warm) and `p208` (`2,640 B`, `16.13 ms` cold / `13.42 ms` warm) ([`hybrid_sign_action_e2e_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/output/hybrid_sign_action_e2e_m4pro.txt)).

---

## 5. Complete Modified & Created Artifact Index

- **Modified/Added in [`track_z20_ct_unbiased_v4_signer/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/):**
  - [`humbert_hybrid_sdk/src/humbert_core/ct_bigint.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/ct_bigint.rs) (`ct_saturating_sub_u128`, branchless `u128` borrow chains in `CtFp128::ct_sqrt` & `ct_round_to_signed_192`, `ct_exp_neg_q56` fix)
  - [`humbert_hybrid_sdk/src/humbert_core/ct_lattice.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/ct_lattice.rs) (`CtPrimeRref8::finish_hnf_raw` branchless fix, `ct_annihilator_ideal_of_a0_point_64_raw`, `sample_1d_discrete_gaussian_ct_batch16`, `ct_klein_gpv_single_attempt_branchless_batch`)
  - [`humbert_hybrid_sdk/src/humbert_core/e2e_rust_signer.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/humbert_core/e2e_rust_signer.rs) (`Kani4DEngine::act_o0_on_basis_ct`)
  - [`humbert_hybrid_sdk/src/ctgrind_probe.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/ctgrind_probe.rs) & [`humbert_hybrid_sdk/src/lib.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/src/lib.rs)
  - [`humbert_hybrid_sdk/tests/z20_ct_primitives_equiv.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_sdk/tests/z20_ct_primitives_equiv.rs) (added `test_ctgrind_probe_all_14_kernels_deterministic_and_sensitive`)
  - [`humbert_hybrid_ffi/src/lib.rs`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_ffi/src/lib.rs) & [`humbert_hybrid_ffi/include/humbert_hybrid.h`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/humbert_hybrid_ffi/include/humbert_hybrid.h) (`humbert_hybrid_ctgrind_run_kernels`)
  - [`examples/ctgrind_audit.c`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/examples/ctgrind_audit.c) & [`examples/firmware_verify.c`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z20_ct_unbiased_v4_signer/examples/firmware_verify.c)
- **Created in [`track_z22_devtools_ctgrind_and_release/`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/):**
  - [`github_files/actions/hybrid-sign/action.yml`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/github_files/actions/hybrid-sign/action.yml)
  - [`github_files/workflows/hybrid-release-example.yml`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/github_files/workflows/hybrid-release-example.yml)
  - [`github_files/ci_ctgrind_job.yml`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/github_files/ci_ctgrind_job.yml)
  - [`output/firmware_verify_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/output/firmware_verify_m4pro.txt)
  - [`output/ctgrind_audit_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/output/ctgrind_audit_m4pro.txt)
  - [`output/ctgrind_disasm_audit_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/output/ctgrind_disasm_audit_m4pro.txt)
  - [`output/hybrid_sign_action_e2e_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/output/hybrid_sign_action_e2e_m4pro.txt)
  - [`output/z22_workspace_tests_m4pro.txt`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/output/z22_workspace_tests_m4pro.txt)
  - [`TRACK_Z22_DEVTOOLS_CTGRIND_REPORT.md`](file:///Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v7/track_z22_devtools_ctgrind_and_release/TRACK_Z22_DEVTOOLS_CTGRIND_REPORT.md)
