//! 100% Real `HumbertSign-2D v4` (`ZK-NIST-64`) Pure-Safe-Rust Engine (`#![forbid(unsafe_code)]`, 0 external crates).
//!
//! Combines:
//! - Track T+X+Z2 4-limb `[u64; 4]` Montgomery `Fp2` engine (with `core::hint::black_box` CT masks),
//!   `O_5`-KLPT / Brahmagupta Qlapoti, 4D-Kani level-2 theta balanced-tree verifier & signer,
//!   and Ferrari `(2,2)` dual-challenge walks;
//! - Track Z1 `v4` (`ZK-NIST-64`) 8D Klein–GPV discrete Gaussian + fixed-band rejection sampler
//!   eliminating the v3 LLL trace-norm secret-key leak with strictly fixed public `e_ver`:
//!   - `P208_C3` (`p = 3*2^206 - 1`): `e_ver = 125`, `pk = 104 B`, `sig = 215 B` (`pk + sig = 319 B`)
//!   - `P251_C5` (`p = 5*2^248 - 1`): `e_ver = 147`, `pk = 128 B`, `sig = 256 B` (`pk + sig = 384 B`)

use ct_zeroize::Zeroize;
use crate::humbert_core::{p208, p251};

pub const L_CH: usize = 64;

pub const P208_PK_BYTES: usize = 104;
pub const P208_SIG_BYTES: usize = 215; // 1 (hdr) + 104 (X'_aux) + ceil(6*125/8)=94 (M) + 16 (dual_ch)
pub const P208_E_VER: usize = 125;

pub const P251_PK_BYTES: usize = 128;
pub const P251_SIG_BYTES: usize = 256; // 1 (hdr) + 128 (X'_aux) + ceil(6*147/8)=111 (M) + 16 (dual_ch)
pub const P251_E_VER: usize = 147;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum HumbertProfile {
    /// `P208_C3 = 3 * 2^206 - 1` (208-bit, `ZK-NIST-64`: `e_ver = 125`, `pk = 104 B`, `sig = 215 B`).
    P208C3 = 0x01,
    /// `P251_C5 = 5 * 2^248 - 1` (251-bit SQIsign-I prime, `ZK-NIST-64`: `e_ver = 147`, `pk = 128 B`, `sig = 256 B`).
    P251C5 = 0x02,
}

impl HumbertProfile {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0x01 => Some(Self::P208C3),
            0x02 => Some(Self::P251C5),
            _ => None,
        }
    }

    pub fn from_name(s: &str) -> Option<Self> {
        match s.to_ascii_lowercase().as_str() {
            "p208" | "p208_c3" | "p208-c3" => Some(Self::P208C3),
            "p251" | "p251_c5" | "p251-c5" => Some(Self::P251C5),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::P208C3 => "P208_C3",
            Self::P251C5 => "P251_C5",
        }
    }

    pub const fn pk_bytes(self) -> usize {
        match self {
            Self::P208C3 => P208_PK_BYTES,
            Self::P251C5 => P251_PK_BYTES,
        }
    }

    pub const fn sig_bytes(self) -> usize {
        match self {
            Self::P208C3 => P208_SIG_BYTES,
            Self::P251C5 => P251_SIG_BYTES,
        }
    }

    pub const fn e_ver(self) -> usize {
        match self {
            Self::P208C3 => P208_E_VER,
            Self::P251C5 => P251_E_VER,
        }
    }
}

/// Reusable per-profile mathematical context (caches `E_0` surface, `Kani4DEngine`, `CanonicalParams`).
pub enum HumbertCtx {
    P208(Box<p208::e2e_rust_signer::SignerCtx>),
    P251(Box<p251::e2e_rust_signer::SignerCtx>),
}

impl HumbertCtx {
    pub fn new(profile: HumbertProfile) -> Self {
        match profile {
            HumbertProfile::P208C3 => Self::P208(Box::new(p208::e2e_rust_signer::SignerCtx::new())),
            HumbertProfile::P251C5 => Self::P251(Box::new(p251::e2e_rust_signer::SignerCtx::new())),
        }
    }

    pub fn profile(&self) -> HumbertProfile {
        match self {
            Self::P208(_) => HumbertProfile::P208C3,
            Self::P251(_) => HumbertProfile::P251C5,
        }
    }
}

/// Lightweight verifier-only parameters (no `E_0` surface or Qlapoti cache needed).
pub enum HumbertVerifyCtx {
    P208(p208::h5_jac_weil::CanonicalParams),
    P251(p251::h5_jac_weil::CanonicalParams),
}

impl HumbertVerifyCtx {
    pub fn new(profile: HumbertProfile) -> Self {
        match profile {
            HumbertProfile::P208C3 => Self::P208(p208::h5_jac_weil::CanonicalParams::new()),
            HumbertProfile::P251C5 => Self::P251(p251::h5_jac_weil::CanonicalParams::new()),
        }
    }

    pub fn profile(&self) -> HumbertProfile {
        match self {
            Self::P208(_) => HumbertProfile::P208C3,
            Self::P251(_) => HumbertProfile::P251C5,
        }
    }
}

pub enum HumbertSecretKeyInner {
    P208(Box<p208::e2e_rust_signer::SecretKey>),
    P251(Box<p251::e2e_rust_signer::SecretKey>),
}

pub struct HumbertSecretKey {
    pub profile: HumbertProfile,
    pub seed: [u8; 32],
    pub pk_wire: Vec<u8>,
    pub(crate) inner: HumbertSecretKeyInner,
}

impl HumbertSecretKey {
    pub fn e_sk(&self) -> usize {
        match &self.inner {
            HumbertSecretKeyInner::P208(s) => s.e_sk,
            HumbertSecretKeyInner::P251(s) => s.e_sk,
        }
    }
}

impl Drop for HumbertSecretKey {
    fn drop(&mut self) {
        self.seed.zeroize();
    }
}

pub enum HumbertPrecompInner {
    P208(Box<p208::e2e_rust_signer::PrecompCommitment>),
    P251(Box<p251::e2e_rust_signer::PrecompCommitment>),
}

pub struct HumbertPrecompCommitment {
    pub profile: HumbertProfile,
    pub(crate) inner: HumbertPrecompInner,
}

pub enum PreparedHumbertPkInner {
    P208(
        crate::humbert_core::fp4_limb::Fp208_2,
        crate::humbert_core::fp4_limb::Fp208_2,
        Box<p208::h5_jac_weil::CanonicalBasis>,
    ),
    P251(
        crate::humbert_core::fp4_limb::Fp251_2,
        crate::humbert_core::fp4_limb::Fp251_2,
        Box<p251::h5_jac_weil::CanonicalBasis>,
    ),
}

/// Precomputed canonical `O_5`-symplectic basis on `X_pk` for fast Warm Verify.
pub struct PreparedHumbertPk {
    pub profile: HumbertProfile,
    pub pk_wire: Vec<u8>,
    pub(crate) inner: PreparedHumbertPkInner,
}

#[derive(Clone, Debug, Default)]
pub struct HumbertSignReport {
    pub total_ms: f64,
    pub commit_ms: f64,
    pub online_ms: f64,
    pub ch_i2i_ms: f64,
    pub lll_gpv_ms: f64,
    pub brahma_qlap_ms: f64,
    pub kani4d_2x_ms: f64,
    pub basis_m_fver_ms: f64,
    pub com_tries: usize,
    pub gpv_tries: usize,
    pub aux_tries: usize,
    pub e_com: usize,
    pub e_ver: usize,
    pub q_resp_tr_bits: f64,
    pub max_bs_ratio: f64,
    pub aux_nu_ratio: f64,
}

#[derive(Clone, Debug, Default)]
pub struct HumbertVerifyReport {
    pub total_us: f64,
    pub basis_us: f64,
    pub kani4d_us: f64,
    pub clebsch_us: f64,
    pub ch_dual_fwd_us: f64,
    pub e_ver: usize,
    pub warm: bool,
}

pub fn keygen(ctx: &HumbertCtx, seed: &[u8; 32]) -> (Vec<u8>, HumbertSecretKey) {
    match ctx {
        HumbertCtx::P208(c) => {
            let (sk, pk) = p208::e2e_rust_signer::keygen_rust(c, seed);
            debug_assert_eq!(pk.wire.len(), P208_PK_BYTES);
            let pk_wire = pk.wire.clone();
            (
                pk_wire.clone(),
                HumbertSecretKey {
                    profile: HumbertProfile::P208C3,
                    seed: *seed,
                    pk_wire,
                    inner: HumbertSecretKeyInner::P208(Box::new(sk)),
                },
            )
        }
        HumbertCtx::P251(c) => {
            let (sk, pk) = p251::e2e_rust_signer::keygen_rust(c, seed);
            debug_assert_eq!(pk.wire.len(), P251_PK_BYTES);
            let pk_wire = pk.wire.clone();
            (
                pk_wire.clone(),
                HumbertSecretKey {
                    profile: HumbertProfile::P251C5,
                    seed: *seed,
                    pk_wire,
                    inner: HumbertSecretKeyInner::P251(Box::new(sk)),
                },
            )
        }
    }
}

pub fn precompute_commitment(ctx: &HumbertCtx, nonce: &[u8; 32]) -> HumbertPrecompCommitment {
    match ctx {
        HumbertCtx::P208(c) => HumbertPrecompCommitment {
            profile: HumbertProfile::P208C3,
            inner: HumbertPrecompInner::P208(Box::new(
                p208::e2e_rust_signer::precompute_commitment(c, nonce),
            )),
        },
        HumbertCtx::P251(c) => HumbertPrecompCommitment {
            profile: HumbertProfile::P251C5,
            inner: HumbertPrecompInner::P251(Box::new(
                p251::e2e_rust_signer::precompute_commitment(c, nonce),
            )),
        },
    }
}

pub fn sign_online(
    ctx: &HumbertCtx,
    sk: &HumbertSecretKey,
    com: &HumbertPrecompCommitment,
    msg: &[u8],
) -> Option<(Vec<u8>, HumbertSignReport)> {
    match (ctx, &sk.inner, &com.inner) {
        (
            HumbertCtx::P208(c),
            HumbertSecretKeyInner::P208(s),
            HumbertPrecompInner::P208(pc),
        ) => {
            let (_sig, wire, t) = p208::e2e_rust_signer::sign_online(c, s, pc, msg)?;
            debug_assert_eq!(wire.len(), P208_SIG_BYTES);
            Some((
                wire,
                HumbertSignReport {
                    total_ms: t.total_ms,
                    commit_ms: t.commit_ms,
                    online_ms: t.online_ms,
                    ch_i2i_ms: t.ch_i2i_ms,
                    lll_gpv_ms: t.lll_8d_ms,
                    brahma_qlap_ms: t.brahma_qlap_ms,
                    kani4d_2x_ms: t.kani4d_2x_ms,
                    basis_m_fver_ms: t.basis_m_fver_ms,
                    com_tries: t.com_tries,
                    gpv_tries: t.gpv_tries,
                    aux_tries: t.aux_tries,
                    e_com: t.e_com,
                    e_ver: t.e_ver,
                    q_resp_tr_bits: t.q_resp_tr_bits,
                    max_bs_ratio: t.max_bs_ratio,
                    aux_nu_ratio: t.aux_nu_ratio,
                },
            ))
        }
        (
            HumbertCtx::P251(c),
            HumbertSecretKeyInner::P251(s),
            HumbertPrecompInner::P251(pc),
        ) => {
            let (_sig, wire, t) = p251::e2e_rust_signer::sign_online(c, s, pc, msg)?;
            debug_assert_eq!(wire.len(), P251_SIG_BYTES);
            Some((
                wire,
                HumbertSignReport {
                    total_ms: t.total_ms,
                    commit_ms: t.commit_ms,
                    online_ms: t.online_ms,
                    ch_i2i_ms: t.ch_i2i_ms,
                    lll_gpv_ms: t.lll_8d_ms,
                    brahma_qlap_ms: t.brahma_qlap_ms,
                    kani4d_2x_ms: t.kani4d_2x_ms,
                    basis_m_fver_ms: t.basis_m_fver_ms,
                    com_tries: t.com_tries,
                    gpv_tries: t.gpv_tries,
                    aux_tries: t.aux_tries,
                    e_com: t.e_com,
                    e_ver: t.e_ver,
                    q_resp_tr_bits: t.q_resp_tr_bits,
                    max_bs_ratio: t.max_bs_ratio,
                    aux_nu_ratio: t.aux_nu_ratio,
                },
            ))
        }
        _ => None,
    }
}

/// Full standalone `HumbertSign-2D v4` (`ZK-NIST-64`) signature (commitment + online).
pub fn sign_full(
    ctx: &HumbertCtx,
    sk: &HumbertSecretKey,
    msg: &[u8],
    nonce: &[u8; 32],
) -> Option<(Vec<u8>, HumbertSignReport)> {
    match (ctx, &sk.inner) {
        (HumbertCtx::P208(c), HumbertSecretKeyInner::P208(s)) => {
            let (_sig, wire, t) = p208::e2e_rust_signer::sign_full(c, s, msg, nonce);
            debug_assert_eq!(wire.len(), P208_SIG_BYTES);
            Some((
                wire,
                HumbertSignReport {
                    total_ms: t.total_ms,
                    commit_ms: t.commit_ms,
                    online_ms: t.online_ms,
                    ch_i2i_ms: t.ch_i2i_ms,
                    lll_gpv_ms: t.lll_8d_ms,
                    brahma_qlap_ms: t.brahma_qlap_ms,
                    kani4d_2x_ms: t.kani4d_2x_ms,
                    basis_m_fver_ms: t.basis_m_fver_ms,
                    com_tries: t.com_tries,
                    gpv_tries: t.gpv_tries,
                    aux_tries: t.aux_tries,
                    e_com: t.e_com,
                    e_ver: t.e_ver,
                    q_resp_tr_bits: t.q_resp_tr_bits,
                    max_bs_ratio: t.max_bs_ratio,
                    aux_nu_ratio: t.aux_nu_ratio,
                },
            ))
        }
        (HumbertCtx::P251(c), HumbertSecretKeyInner::P251(s)) => {
            let (_sig, wire, t) = p251::e2e_rust_signer::sign_full(c, s, msg, nonce);
            debug_assert_eq!(wire.len(), P251_SIG_BYTES);
            Some((
                wire,
                HumbertSignReport {
                    total_ms: t.total_ms,
                    commit_ms: t.commit_ms,
                    online_ms: t.online_ms,
                    ch_i2i_ms: t.ch_i2i_ms,
                    lll_gpv_ms: t.lll_8d_ms,
                    brahma_qlap_ms: t.brahma_qlap_ms,
                    kani4d_2x_ms: t.kani4d_2x_ms,
                    basis_m_fver_ms: t.basis_m_fver_ms,
                    com_tries: t.com_tries,
                    gpv_tries: t.gpv_tries,
                    aux_tries: t.aux_tries,
                    e_com: t.e_com,
                    e_ver: t.e_ver,
                    q_resp_tr_bits: t.q_resp_tr_bits,
                    max_bs_ratio: t.max_bs_ratio,
                    aux_nu_ratio: t.aux_nu_ratio,
                },
            ))
        }
        _ => None,
    }
}

pub fn prepare_pk(vctx: &HumbertVerifyCtx, pk_wire: &[u8]) -> Option<PreparedHumbertPk> {
    match vctx {
        HumbertVerifyCtx::P208(params) => {
            if pk_wire.len() != P208_PK_BYTES {
                return None;
            }
            let (pk_a, pk_b, basis) = p208::e2e_rust_signer::prepare_pk_basis(pk_wire, params)?;
            Some(PreparedHumbertPk {
                profile: HumbertProfile::P208C3,
                pk_wire: pk_wire.to_vec(),
                inner: PreparedHumbertPkInner::P208(pk_a, pk_b, Box::new(basis)),
            })
        }
        HumbertVerifyCtx::P251(params) => {
            if pk_wire.len() != P251_PK_BYTES {
                return None;
            }
            let (pk_a, pk_b, basis) = p251::e2e_rust_signer::prepare_pk_basis(pk_wire, params)?;
            Some(PreparedHumbertPk {
                profile: HumbertProfile::P251C5,
                pk_wire: pk_wire.to_vec(),
                inner: PreparedHumbertPkInner::P251(pk_a, pk_b, Box::new(basis)),
            })
        }
    }
}

pub fn verify_cold(
    vctx: &HumbertVerifyCtx,
    pk_wire: &[u8],
    msg: &[u8],
    sig_wire: &[u8],
) -> Result<HumbertVerifyReport, &'static str> {
    match vctx {
        HumbertVerifyCtx::P208(params) => {
            if pk_wire.len() != P208_PK_BYTES {
                return Err("invalid P208_C3 pk length");
            }
            if sig_wire.len() != P208_SIG_BYTES {
                return Err("invalid P208_C3 sig length");
            }
            let (pk_a, pk_b) = p208::e2e_rust_signer::deserialize_pk_wire(pk_wire)
                .ok_or("invalid P208_C3 pk field encoding")?;
            let sig = p208::e2e_rust_signer::deserialize_sig_wire(sig_wire, L_CH)
                .ok_or("invalid P208_C3 sig wire encoding")?;
            let vt = p208::kani4d_verifier::verify_humbertsign_2d_v2(
                pk_a, pk_b, msg, &sig, L_CH, params, None,
            )?;
            Ok(HumbertVerifyReport {
                total_us: vt.total_us,
                basis_us: vt.basis_us,
                kani4d_us: vt.kani4d_us,
                clebsch_us: vt.clebsch_us,
                ch_dual_fwd_us: vt.ch_dual_fwd_us,
                e_ver: vt.e_ver,
                warm: false,
            })
        }
        HumbertVerifyCtx::P251(params) => {
            if pk_wire.len() != P251_PK_BYTES {
                return Err("invalid P251_C5 pk length");
            }
            if sig_wire.len() != P251_SIG_BYTES {
                return Err("invalid P251_C5 sig length");
            }
            let (pk_a, pk_b) = p251::e2e_rust_signer::deserialize_pk_wire(pk_wire)
                .ok_or("invalid P251_C5 pk field encoding")?;
            let sig = p251::e2e_rust_signer::deserialize_sig_wire(sig_wire, L_CH)
                .ok_or("invalid P251_C5 sig wire encoding")?;
            let vt = p251::kani4d_verifier::verify_humbertsign_2d_v2(
                pk_a, pk_b, msg, &sig, L_CH, params, None,
            )?;
            Ok(HumbertVerifyReport {
                total_us: vt.total_us,
                basis_us: vt.basis_us,
                kani4d_us: vt.kani4d_us,
                clebsch_us: vt.clebsch_us,
                ch_dual_fwd_us: vt.ch_dual_fwd_us,
                e_ver: vt.e_ver,
                warm: false,
            })
        }
    }
}

pub fn verify_warm(
    vctx: &HumbertVerifyCtx,
    prep: &PreparedHumbertPk,
    msg: &[u8],
    sig_wire: &[u8],
) -> Result<HumbertVerifyReport, &'static str> {
    match (vctx, &prep.inner) {
        (HumbertVerifyCtx::P208(params), PreparedHumbertPkInner::P208(pk_a, pk_b, basis)) => {
            if sig_wire.len() != P208_SIG_BYTES {
                return Err("invalid P208_C3 sig length");
            }
            let sig = p208::e2e_rust_signer::deserialize_sig_wire(sig_wire, L_CH)
                .ok_or("invalid P208_C3 sig wire encoding")?;
            let vt = p208::kani4d_verifier::verify_humbertsign_2d_v2(
                *pk_a,
                *pk_b,
                msg,
                &sig,
                L_CH,
                params,
                Some(basis),
            )?;
            Ok(HumbertVerifyReport {
                total_us: vt.total_us,
                basis_us: vt.basis_us,
                kani4d_us: vt.kani4d_us,
                clebsch_us: vt.clebsch_us,
                ch_dual_fwd_us: vt.ch_dual_fwd_us,
                e_ver: vt.e_ver,
                warm: true,
            })
        }
        (HumbertVerifyCtx::P251(params), PreparedHumbertPkInner::P251(pk_a, pk_b, basis)) => {
            if sig_wire.len() != P251_SIG_BYTES {
                return Err("invalid P251_C5 sig length");
            }
            let sig = p251::e2e_rust_signer::deserialize_sig_wire(sig_wire, L_CH)
                .ok_or("invalid P251_C5 sig wire encoding")?;
            let vt = p251::kani4d_verifier::verify_humbertsign_2d_v2(
                *pk_a,
                *pk_b,
                msg,
                &sig,
                L_CH,
                params,
                Some(basis),
            )?;
            Ok(HumbertVerifyReport {
                total_us: vt.total_us,
                basis_us: vt.basis_us,
                kani4d_us: vt.kani4d_us,
                clebsch_us: vt.clebsch_us,
                ch_dual_fwd_us: vt.ch_dual_fwd_us,
                e_ver: vt.e_ver,
                warm: true,
            })
        }
        _ => Err("profile mismatch between VerifyCtx and PreparedHumbertPk"),
    }
}
