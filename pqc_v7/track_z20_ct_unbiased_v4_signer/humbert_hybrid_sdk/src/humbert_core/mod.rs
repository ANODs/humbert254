//! Ported Track T+X+Z2 safe-Rust `HumbertSign-2D` core engine upgraded with
//! Track Z1 `v4` (`ZK-NIST-64`) 8D Klein–GPV discrete Gaussian + fixed-band rejection sampler.

#![allow(dead_code)]

pub mod compat_time;
pub mod ct_bigint;
pub mod ct_e0;
pub mod ct_lattice;
#[cfg(not(target_arch = "wasm32"))]
pub mod dudect;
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

pub mod p251 {
    pub type F2 = crate::humbert_core::fp4_limb::Fp251_2;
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
