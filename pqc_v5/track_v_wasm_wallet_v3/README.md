# Track V — Live Rust-WASM Post-Wesolowski Wallet & Mini Block Explorer (`HumbertWallet` v3)

In-browser post-quantum wallet and mini block explorer sandbox powered by pure-safe-Rust (**`#![forbid(unsafe_code)]` on all cryptographic & arithmetic modules**, `0` external Rust crates, `0` external JS dependencies) **`HumbertSign-2D v3`** — genuinely post-Wesolowski (`ePrint 2026/1486`), SUF-CMA hardened, with native watch-only & private `Humbert-HD` derivation, compiled directly to a single compact dual-profile `wasm32-unknown-unknown` binary:

- **Default Profile — `P208_C3 = 3·2^{206} - 1`**: `pk = 104 B`, `sig = 202 B`, `pk + sig = 306 B < SQIsign-384 (~320 B)`, Cl-Wes `2^{138.4}`, Grover-CS `2^{102.1}`, SUF-CMA hardened.
- **Selectable Profile — `P251_C5 = 5·2^{248} - 1`**: `pk = 128 B`, `sig = 243 B` (`244 B` at `e_ver = 131`), `pk + sig = 371 B`, exact `SQIsign-I` prime parity, Cl-Wes `2^{166.9}`, SUF-CMA hardened.

## Directory Layout

- `rust_wallet_wasm_v3/` — Standalone `cdylib` + `rlib` Rust crate (`humbertsign_2d_v3`) compiling both `P208_C3` and `P251_C5` into one `.wasm` (`opt-level = "z"`, `lto = "fat"`, `codegen-units = 1`, `panic = "abort"`, `strip = "symbols"`, shared profile-independent `quat_o5` quaternion/Qlapoti core + leaf-inlined `fp4_limb` arithmetic). Includes all Track X algorithmic & field-arithmetic speedups (single-threaded on `wasm32`, `#[forbid(unsafe_code)]` on all crypto/arithmetic modules, `0` external crates, `0` WASM imports). Exposes identical zero-unsafe FFI exports: `has_profile`, `set_profile`, `get_profile`, `init_ctx`, `keygen`, `precompute_commit`, `sign_tx`, `verify_tx`, `derive_hd_pub`, `derive_hd_sk`, and safe I/O buffer helpers (`in_clear`, `in_set_byte`, `out_ptr`, `out_len`).
- `wallet/` — Static zero-dependency frontend (`index.html`, `styles.css`, `app.js`, `worker.js`, `qr.js`, `humbertsign_2d_v3.wasm`) with live profile switcher, QR code rendering, watch-only `Humbert-HD` child derivation, interactive 306 B / 371 B wire hex map with 1-bit tamper audit, and 1,000-TX Post-Wesolowski block-size comparison chart & table.
- `bench_wasm_v3.mjs` — Node.js V8 WebAssembly harness verifying all FFI exports on both `P208_C3` and `P251_C5` (`init_ctx`, `keygen`, `precompute_commit`, `sign_tx` with & without precomp, `verify_tx` Cold & Warm, `derive_hd_pub` × 3, `derive_hd_sk` child pk match & child signature verification, and 1-bit tamper rejection).

## Binary Size (`humbertsign_2d_v3.wasm`, Dual-Profile `P208_C3` + `P251_C5`)

| Build | Raw Size | Gzip-9 Size | Notes |
| --- | --- | --- | --- |
| Initial `opt-level = 3` (`lto = "fat"`) | `3,601,078 B` (`3.43 MB`) | `904,190 B` (`883.0 KB`) | Aggressive loop unrolling across both profiles |
| Pre-Track-X `opt-level = "z"` (`lto = "fat"`) | `743,404 B` (`726.0 KB` / `0.71 MB`) | `203,348 B` (`198.6 KB`) | Initial dual-profile compact WASM baseline |
| **Shipped Track-X `opt-level = "z"` (`lto = "fat"`)** | **`775,397 B` (`757.2 KB` / `0.74 MB`)** | **`221,345 B` (`216.2 KB`)** | **All Track X optimizations ported; `< 800 KB` raw & `< 220 KB` gzip-9, `0` WASM imports, shared `quat_o5` core** |

## Measured Benchmarks (Mac M4 Pro)

### 1. Node.js v22.14.0 V8 WebAssembly (`node bench_wasm_v3.mjs wallet/humbertsign_2d_v3.wasm`)

Before-vs-after single-threaded Node V8 WebAssembly timings comparing the pre-Track-X dual-profile `.wasm` (`726.0 KB` raw) against the shipped Track-X `.wasm` (`757.2 KB` raw) on the same Mac M4 Pro (`bench_wasm_v3.mjs`: `5` iters median on `P208_C3`, `3` iters median on `P251_C5`; pre-Track-X live re-run matched original baseline within `~1-2%`):

| Operation | `P208_C3` Pre-Track-X | `P208_C3` **Track-X** (Speedup) | `P251_C5` Pre-Track-X | `P251_C5` **Track-X** (Speedup) | Verification |
| --- | --- | --- | --- | --- | --- |
| `init_ctx` | `164.9 ms` (`149.0 ms` live) | **`122.6 ms`** (`1.35×` / `1.22×`) | `154.8 ms` (`155.1 ms` live) | **`132.4 ms`** (`1.17×`) | `0` WASM imports |
| `keygen` | `207.6 ms` (`208.7 ms` live) | **`123.9 ms`** (**`1.68×`**) | `335.2 ms` (`332.7 ms` live) | **`163.7 ms`** (**`2.05×`**) | `104 B` / `128 B` pk |
| `precompute_commit` | `454.3 ms` (`448.2 ms` live) | **`253.6 ms`** (**`1.79×`**) | `607.5 ms` (`592.5 ms` live) | **`337.6 ms`** (**`1.80×`**) | background Worker precomp |
| `sign_tx` (with precomp / online) | `1361.4 ms` (`1344.2 ms` live) | **`688.7 ms`** (**`1.98×`**) | `1725.4 ms` (`1701.7 ms` live) | **`1020.3 ms`** (**`1.69×`**) | `pk + sig = 306 B / 371 B` |
| `sign_tx` (full cold, no precomp) | `1486.3 ms` (`1490.5 ms` live) | **`972.5 ms`** (**`1.53×`**) | `2260.1 ms` (`2293.2 ms` live) | **`1207.7 ms`** (**`1.87×`**) | `5/5` & `3/3` PASS |
| `verify_tx` Cold | `111.2 ms` (`111.0 ms` live) | **`81.2 ms`** (**`1.37×`**) | `134.1 ms` (`133.0 ms` live) | **`94.9 ms`** (**`1.41×`**) | `5/5` & `3/3` PASS |
| `verify_tx` Warm | `89.5 ms` (`89.6 ms` live) | **`60.6 ms`** (**`1.48×`**) | `109.3 ms` (`109.1 ms` live) | **`75.8 ms`** (**`1.44×`**) | `5/5` & `3/3` PASS |
| `derive_hd_pub` (3 children med) | `24.07 ms` (`25.93 ms` live) | **`9.37 ms`** (**`2.57×`** / `2.77×`) | `28.46 ms` (`28.38 ms` live) | **`10.82 ms`** (**`2.63×`**) | watch-only `Humbert-HD` |
| `derive_hd_sk` (`m/0`) + child sign/ver | `508.9 ms` (`515.7 ms` live) | **`256.6 ms`** (**`1.98×`**) | `547.6 ms` (`529.6 ms` live) | **`300.6 ms`** (**`1.82×`**) | byte-for-byte pk match & valid sig |
| 1-bit wire tamper rejection | `20/20 REJECT` | **`20/20 REJECT`** | `12/12 REJECT` | **`12/12 REJECT`** | `100%` rejected |
| Native `cargo test --release` | — | **PASS (`2.28 s`, both profiles)** | — | **PASS (both profiles)** | cold/warm, tamper, HD child |

### 2. Live Chrome Browser E2E QA (Pre-Track-X Baseline, `1440×900`, `http://127.0.0.1:18422/wallet/`)

- **WASM Load & Boot (`P208_C3`)**: `726.0 KB` binary, `init_ctx = 137.1 ms`, `keygen = 194.9 ms`, Genesis Block `#0` signed in `1333.6 ms` and verified in `78.0 ms (warm pk)` (`104 + 202 = 306 B`, `PASS · CRYPTOGRAPHICALLY VALID`).
- **`Humbert-HD` Watch-Only Derivation**: `+ Derive Next Child` derived `m/2` in `35.0 ms`.
- **`Create PQ Wallet` + `Sign & Broadcast` (`P208_C3`)**: `keygen = 216.1 ms` (`104 B` pk), Block `#1` signed with background precomp in `1036.3 ms (pre)`, verified in `79.7 ms (warm pk)`.
- **1-Bit Tamper Audit (`P208_C3`)**: `Flip 1 Bit (Tamper)` -> `REJECT · FORGERY / TAMPER DETECTED` (`67.8 ms`); `Restore Valid Bytes` -> `PASS · CRYPTOGRAPHICALLY VALID` (`94.5 ms`).
- **Live Profile Switch to `P251_C5` (`371 B`)**: `init_ctx = 149.2 ms`, `keygen = 287.8 ms` (`128 B` pk), Block `#2` signed in `1939.9 ms` (`128 + 243 = 371 B`), verified `PASS` in `94.5 ms (warm pk)`, `Flip 1 Bit (Tamper)` -> `REJECT` (`96.0 ms`).
- **Diagnostics**: `0` console errors, `0` uncaught page errors, `0` failed network requests, zero horizontal overflow, clean QR and 7-row 1,000-TX comparison rendering.
