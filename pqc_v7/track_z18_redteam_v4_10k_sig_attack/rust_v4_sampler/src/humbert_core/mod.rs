//! Track Z18 Audit Copy of Track Z13 `HumbertSign-2D v4` core (`P208_C3` profile).
//! Core signing algorithms are byte-identical to `track_z13_hybrid_mldsa_humbertsign_sdk`;
//! only read-only white-box audit instrumentation wrappers are appended.

#![allow(dead_code)]

pub mod compat_time;
pub mod field_trait;
pub mod fp4_limb;
pub mod o5_signer_core;
pub mod quat_o5;
pub mod t2_ferrari;
pub mod u256;

pub mod p208 {
    pub type F2 = crate::humbert_core::fp4_limb::Fp208_2;
    pub mod h5_jac_weil {
        include!("h5_jac_weil.rs");
    }
    pub mod kani4d_verifier {
        include!("kani4d_verifier.rs");
    }
    pub mod e2e_rust_signer {
        include!("e2e_rust_signer.rs");
    }
}
