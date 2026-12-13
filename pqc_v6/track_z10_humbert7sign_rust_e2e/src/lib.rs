//! # `rust_humbert7sign_e2e`: Full End-to-End Safe-Rust `Humbert7Sign-2D` Signer & Verifier
//!
//! Zero external crates. `#![forbid(unsafe_code)]`.
//!
//! Integrates:
//! - Vendored `libh7` core primitives (`field`, `o7`, `theta_h7`, `klpt`, `kani6d`),
//! - Pure-Rust FIPS 180-4 `SHA-256` (`sha256`) and $\mathrm{Sp}_6(\mathbb{Z})$-invariant vertex IDs,
//! - Pure-Rust $I_{10}(\mathcal{H}_7)$ Tier-4 (`288×268` Macaulay $D=11$) and Tier-3
//!   (`908`-row Two-Stage Markowitz + Stickelberger `64×64` + Brent–Kung Frobenius + CZ)
//!   algebraic point compressors & decompressors (`i10_compress`),
//! - Both wire formats (`wire`): Track Z3 Tier-4 (`366 B` @ `P130_C11`, `530 B` @ `P194_C19`)
//!   and Track Z8 Mixed-Radix Tier-3 (`290 B` @ `P130_C11`, `422 B` @ `P194_C19`) with strict
//!   canonicality validation,
//! - Pure-$\mathbb{P}^7$ zero-oracle canonical $\mathcal{O}_7^+$-symplectic basis construction,
//!   Lubicz–Robert Weil pairing, recursive 3D/6D Pohlig–Hellman, and 3-entry $M_{\mathcal{O}_7^+}$
//!   compression (`o7_basis`),
//! - End-to-end `Humbert7Sign-2D` protocol (`KeyGen`, `Sign`, `Verify` cold & warm) and
//!   minimal zero-dependency JSON/JSONL loader (`protocol`).

#![forbid(unsafe_code)]

pub mod field;
pub mod i10_compress;
pub mod kani6d;
pub mod klpt;
pub mod o7;
pub mod o7_basis;
pub mod protocol;
pub mod sha256;
pub mod theta_h7;
pub mod wire;
mod ladder_plan;
