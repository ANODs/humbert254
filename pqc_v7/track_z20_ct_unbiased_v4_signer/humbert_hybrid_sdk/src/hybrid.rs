//! `HybridSign-v2`: Real Strong-Nesting Hybrid Post-Quantum Signature Combiner
//! (`NIST FIPS 204 ML-DSA-44` + `HumbertSign-2D v4 (ZK-NIST-64)`).
//!
//! ### Wire Formats
//! - **Public Key (`pk`):**
//!   `"HYB2" (4 B) || profile (1 B) || mldsa_pk (1,312 B) || humbert_pk (104 B or 128 B)`
//!   - `P208_C3`: raw crypto payload = `1,416 B`, framed wire = `1,421 B` (`+5 B` header)
//!   - `P251_C5`: raw crypto payload = `1,440 B`, framed wire = `1,445 B` (`+5 B` header)
//! - **Signature (`sig`):**
//!   `"HYB2" (4 B) || profile (1 B) || mldsa_sig (2,420 B) || humbert_sig (215 B or 256 B)`
//!   - `P208_C3`: raw crypto payload = `2,635 B`, framed wire = `2,640 B` (`+5 B` header)
//!   - `P251_C5`: raw crypto payload = `2,676 B`, framed wire = `2,681 B` (`+5 B` header)
//! - **Secret Key Wire (`sk_wire`):**
//!   `"HYB2SK" (6 B) || profile (1 B) || mldsa_sk (2,560 B) || humbert_seed (32 B)` = `2,599 B`
//!
//! ### Strong-Nesting Cryptographic Construction
//! ```text
//! ctx_h = SHAKE256("HYB2-INNER" || profile || mldsa_pk || humbert_pk || u32_le(|ctx|) || ctx || msg, 64)
//! sig_h = HumbertSign_v4.Sign(sk_h, ctx_h)
//! ctx_m = SHAKE256("HYB2-OUTER" || profile || mldsa_pk || humbert_pk || sig_h || u32_le(|ctx|) || ctx || msg, 64)
//! sig_m = ML_DSA_44.Sign(sk_m, ctx_m, ctx = b"HYB2-OUTER")
//! ```
//! Verification checks **`ML-DSA-44` FIRST** (`< 0.1 ms` DoS fast-reject against any tampered
//! message, signature, profile, or inner `sig_h`), and only then verifies **`HumbertSign-2D v4`**
//! (supporting both Cold Verify and Warm Verify via `PreparedHybridPk`).
//!
//! ### NIST Compliance Caveat (Explicit Disclaimer)
//! Per NIST's Post-Quantum Cryptography FAQ on composite/hybrid signatures: pairing a
//! NIST-standardized algorithm (`FIPS 204 ML-DSA-44`) with an additional non-standardized
//! scheme (`HumbertSign-2D v4`) in a dual-signature / composite combiner **does NOT imply
//! NIST validation, endorsement, or FIPS certification of `HumbertSign-2D v4`**.

use ct_zeroize::Zeroize;
use crate::humbert_core::compat_time::Timer;
use crate::humbert_v4::{
    self, HumbertCtx, HumbertPrecompCommitment, HumbertProfile, HumbertSecretKey,
    HumbertSignReport, HumbertVerifyCtx, HumbertVerifyReport, PreparedHumbertPk,
};
use crate::keccak::Shake256;
use crate::mldsa44::{self, PreparedMlDsa44Pk};

pub const MAGIC: &[u8; 4] = b"HYB2";
pub const SK_MAGIC: &[u8; 6] = b"HYB2SK";
pub const HEADER_BYTES: usize = 5; // 4 B magic + 1 B profile
pub const SK_WIRE_BYTES: usize = 6 + 1 + mldsa44::SK_BYTES + 32; // 2_599 B
const MLDSA_HYBRID_CTX: &[u8] = b"HYB2-OUTER";

pub type HybridProfile = HumbertProfile;

pub const fn hybrid_pk_raw_bytes(profile: HybridProfile) -> usize {
    mldsa44::PK_BYTES + profile.pk_bytes()
}

pub const fn hybrid_pk_wire_bytes(profile: HybridProfile) -> usize {
    HEADER_BYTES + hybrid_pk_raw_bytes(profile)
}

pub const fn hybrid_sig_raw_bytes(profile: HybridProfile) -> usize {
    mldsa44::SIG_BYTES + profile.sig_bytes()
}

pub const fn hybrid_sig_wire_bytes(profile: HybridProfile) -> usize {
    HEADER_BYTES + hybrid_sig_raw_bytes(profile)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyError {
    InvalidPkHeader,
    UnknownPkProfile,
    InvalidPkLength,
    InvalidSigHeader,
    UnknownSigProfile,
    ProfileMismatch,
    InvalidSigLength,
    MlDsaRejected,
    HumbertRejected(&'static str),
}

impl VerifyError {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InvalidPkHeader => "invalid hybrid pk header (expected HYB2)",
            Self::UnknownPkProfile => "unknown profile byte in hybrid pk",
            Self::InvalidPkLength => "invalid hybrid pk wire length",
            Self::InvalidSigHeader => "invalid hybrid sig header (expected HYB2)",
            Self::UnknownSigProfile => "unknown profile byte in hybrid sig",
            Self::ProfileMismatch => "profile mismatch between hybrid pk and sig",
            Self::InvalidSigLength => "invalid hybrid sig wire length",
            Self::MlDsaRejected => "outer ML-DSA-44 verification failed (fast-reject)",
            Self::HumbertRejected(reason) => reason,
        }
    }
}

/// Reusable hybrid signing/verification context for a profile.
pub struct HybridCtx {
    pub humbert: HumbertCtx,
}

impl HybridCtx {
    pub fn new(profile: HybridProfile) -> Self {
        Self {
            humbert: HumbertCtx::new(profile),
        }
    }

    pub fn profile(&self) -> HybridProfile {
        self.humbert.profile()
    }

    pub fn verify_ctx(&self) -> HumbertVerifyCtx {
        HumbertVerifyCtx::new(self.profile())
    }
}

pub struct HybridSecretKey {
    pub profile: HybridProfile,
    pub pk_wire: Vec<u8>,
    pub mldsa_pk: [u8; mldsa44::PK_BYTES],
    pub mldsa_sk: [u8; mldsa44::SK_BYTES],
    pub humbert_sk: HumbertSecretKey,
}

impl Drop for HybridSecretKey {
    fn drop(&mut self) {
        self.mldsa_sk.zeroize();
    }
}

impl HybridSecretKey {
    /// Serialize secret key (`2,599 B`: `"HYB2SK" || profile || mldsa_sk (2,560 B) || humbert_seed (32 B)`).
    pub fn to_wire(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(SK_WIRE_BYTES);
        out.extend_from_slice(SK_MAGIC);
        out.push(self.profile as u8);
        out.extend_from_slice(&self.mldsa_sk);
        out.extend_from_slice(&self.humbert_sk.seed);
        debug_assert_eq!(out.len(), SK_WIRE_BYTES);
        out
    }

    /// Reconstruct `HybridSecretKey` from serialized wire bytes and a matching `HybridCtx`.
    /// Note: derives `mldsa_pk` directly from `mldsa_sk` (`A * s1 + s2 -> t1`) and deterministically
    /// expands `humbert_sk` from its 32-byte seed.
    pub fn from_wire(ctx: &HybridCtx, wire: &[u8]) -> Option<Self> {
        if wire.len() != SK_WIRE_BYTES || &wire[0..6] != SK_MAGIC {
            return None;
        }
        let profile = HybridProfile::from_u8(wire[6])?;
        if profile != ctx.profile() {
            return None;
        }
        let mut mldsa_sk = [0u8; mldsa44::SK_BYTES];
        mldsa_sk.copy_from_slice(&wire[7..7 + mldsa44::SK_BYTES]);
        let mut humbert_seed = [0u8; 32];
        humbert_seed.copy_from_slice(&wire[7 + mldsa44::SK_BYTES..SK_WIRE_BYTES]);

        let Some(mldsa_pk) = derive_mldsa44_pk_from_sk(&mldsa_sk) else {
            mldsa_sk.zeroize();
            humbert_seed.zeroize();
            return None;
        };
        let (humbert_pk, humbert_sk) = humbert_v4::keygen(&ctx.humbert, &humbert_seed);
        humbert_seed.zeroize();
        let pk_wire = encode_hybrid_pk(profile, &mldsa_pk, &humbert_pk);
        Some(Self {
            profile,
            pk_wire,
            mldsa_pk,
            mldsa_sk,
            humbert_sk,
        })
    }
}

/// Derive `mldsa_pk` from an expanded 2,560-byte FIPS 204 `ML-DSA-44` `sk` by verifying
/// `tr == SHAKE256(pk, 64)` after recomputing `t1 = HighBits(A*s1 + s2)`.
fn derive_mldsa44_pk_from_sk(sk: &[u8; mldsa44::SK_BYTES]) -> Option<[u8; mldsa44::PK_BYTES]> {
    // Re-encode pk via ML-DSA-44 internal decoding: rho is sk[0..32], tr is sk[64..128],
    // s1 is sk[128..512], s2 is sk[512..896], t0 is sk[896..2560].
    // Rather than exposing internals, sign a test probe or directly compute t1!
    // We expose a clean helper in mldsa44? Let's compute directly via mldsa44::pk_from_sk.
    mldsa44_pk_from_sk_bytes(sk)
}

fn mldsa44_pk_from_sk_bytes(sk: &[u8; mldsa44::SK_BYTES]) -> Option<[u8; mldsa44::PK_BYTES]> {
    mldsa44::pk_from_sk(sk)
}

/// Precomputed hybrid public key caching BOTH `PreparedMlDsa44Pk` and `PreparedHumbertPk`.
pub struct PreparedHybridPk {
    pub profile: HybridProfile,
    pub pk_wire: Vec<u8>,
    pub mldsa: PreparedMlDsa44Pk,
    pub humbert: PreparedHumbertPk,
}

#[derive(Clone, Debug, Default)]
pub struct HybridKeyGenTimings {
    pub total_ms: f64,
    pub mldsa_ms: f64,
    pub humbert_ms: f64,
}

#[derive(Clone, Debug, Default)]
pub struct HybridSignTimings {
    pub total_ms: f64,
    pub mldsa_ms: f64,
    pub humbert_ms: f64,
    pub humbert: HumbertSignReport,
}

#[derive(Clone, Debug, Default)]
pub struct HybridVerifyTimings {
    pub total_ms: f64,
    pub mldsa_ms: f64,
    pub humbert_ms: f64,
    pub humbert: HumbertVerifyReport,
}

pub fn encode_hybrid_pk(profile: HybridProfile, mldsa_pk: &[u8], humbert_pk: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(hybrid_pk_wire_bytes(profile));
    out.extend_from_slice(MAGIC);
    out.push(profile as u8);
    out.extend_from_slice(mldsa_pk);
    out.extend_from_slice(humbert_pk);
    out
}

pub fn decode_hybrid_pk(pk_wire: &[u8]) -> Result<(HybridProfile, &[u8], &[u8]), VerifyError> {
    if pk_wire.len() < HEADER_BYTES || &pk_wire[0..4] != MAGIC {
        return Err(VerifyError::InvalidPkHeader);
    }
    let profile = HybridProfile::from_u8(pk_wire[4]).ok_or(VerifyError::UnknownPkProfile)?;
    if pk_wire.len() != hybrid_pk_wire_bytes(profile) {
        return Err(VerifyError::InvalidPkLength);
    }
    let mldsa_pk = &pk_wire[HEADER_BYTES..HEADER_BYTES + mldsa44::PK_BYTES];
    let humbert_pk = &pk_wire[HEADER_BYTES + mldsa44::PK_BYTES..];
    Ok((profile, mldsa_pk, humbert_pk))
}

pub fn encode_hybrid_sig(profile: HybridProfile, mldsa_sig: &[u8], humbert_sig: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(hybrid_sig_wire_bytes(profile));
    out.extend_from_slice(MAGIC);
    out.push(profile as u8);
    out.extend_from_slice(mldsa_sig);
    out.extend_from_slice(humbert_sig);
    out
}

pub fn decode_hybrid_sig(sig_wire: &[u8]) -> Result<(HybridProfile, &[u8], &[u8]), VerifyError> {
    if sig_wire.len() < HEADER_BYTES || &sig_wire[0..4] != MAGIC {
        return Err(VerifyError::InvalidSigHeader);
    }
    let profile = HybridProfile::from_u8(sig_wire[4]).ok_or(VerifyError::UnknownSigProfile)?;
    if sig_wire.len() != hybrid_sig_wire_bytes(profile) {
        return Err(VerifyError::InvalidSigLength);
    }
    let mldsa_sig = &sig_wire[HEADER_BYTES..HEADER_BYTES + mldsa44::SIG_BYTES];
    let humbert_sig = &sig_wire[HEADER_BYTES + mldsa44::SIG_BYTES..];
    Ok((profile, mldsa_sig, humbert_sig))
}

/// Inner digest for `HumbertSign-2D v4`:
/// `SHAKE256("HYB2-INNER" || profile || mldsa_pk || humbert_pk || u32_le(ctx.len()) || ctx || msg, 64)`.
pub fn derive_inner_digest(
    profile: HybridProfile,
    mldsa_pk: &[u8],
    humbert_pk: &[u8],
    ctx: &[u8],
    msg: &[u8],
) -> [u8; 64] {
    let mut xof = Shake256::new();
    xof.absorb(b"HYB2-INNER");
    xof.absorb(&[profile as u8]);
    xof.absorb(mldsa_pk);
    xof.absorb(humbert_pk);
    xof.absorb(&(ctx.len() as u32).to_le_bytes());
    xof.absorb(ctx);
    xof.absorb(msg);
    xof.squeeze_array::<64>()
}

/// Outer digest for `ML-DSA-44` (Strong-Nesting: binds `sig_h`!):
/// `SHAKE256("HYB2-OUTER" || profile || mldsa_pk || humbert_pk || sig_h || u32_le(ctx.len()) || ctx || msg, 64)`.
pub fn derive_outer_digest(
    profile: HybridProfile,
    mldsa_pk: &[u8],
    humbert_pk: &[u8],
    sig_h: &[u8],
    ctx: &[u8],
    msg: &[u8],
) -> [u8; 64] {
    let mut xof = Shake256::new();
    xof.absorb(b"HYB2-OUTER");
    xof.absorb(&[profile as u8]);
    xof.absorb(mldsa_pk);
    xof.absorb(humbert_pk);
    xof.absorb(sig_h);
    xof.absorb(&(ctx.len() as u32).to_le_bytes());
    xof.absorb(ctx);
    xof.absorb(msg);
    xof.squeeze_array::<64>()
}

/// Derive independent 32-byte component seeds from a 32-byte master seed.
fn expand_master_seed(profile: HybridProfile, master_seed: &[u8; 32]) -> ([u8; 32], [u8; 32]) {
    let mut xof = Shake256::new();
    xof.absorb(b"HYB2-KEYGEN-SEEDS");
    xof.absorb(&[profile as u8]);
    xof.absorb(master_seed);
    let mut out = xof.squeeze_array::<64>();
    let mut s_m = [0u8; 32];
    let mut s_h = [0u8; 32];
    s_m.copy_from_slice(&out[0..32]);
    s_h.copy_from_slice(&out[32..64]);
    out.zeroize();
    (s_m, s_h)
}

/// Derive independent 32-byte component signing nonces from a 32-byte master nonce.
fn expand_sign_nonce(profile: HybridProfile, nonce: &[u8; 32]) -> ([u8; 32], [u8; 32]) {
    let mut xof = Shake256::new();
    xof.absorb(b"HYB2-SIGN-NONCE");
    xof.absorb(&[profile as u8]);
    xof.absorb(nonce);
    let mut out = xof.squeeze_array::<64>();
    let mut r_m = [0u8; 32];
    let mut r_h = [0u8; 32];
    r_m.copy_from_slice(&out[0..32]);
    r_h.copy_from_slice(&out[32..64]);
    out.zeroize();
    (r_m, r_h)
}

/// Deterministic `HybridSign-v2` KeyGen (`ML-DSA-44` + `HumbertSign-2D v4`).
pub fn keygen(
    ctx: &HybridCtx,
    master_seed: &[u8; 32],
) -> (Vec<u8>, HybridSecretKey, HybridKeyGenTimings) {
    let t_tot = Timer::now();
    let profile = ctx.profile();
    let (mut seed_m, mut seed_h) = expand_master_seed(profile, master_seed);

    let t_m = Timer::now();
    let (mldsa_pk, mldsa_sk) = mldsa44::keygen_internal(&seed_m);
    seed_m.zeroize();
    let mldsa_ms = t_m.elapsed_ms();

    let t_h = Timer::now();
    let (humbert_pk, humbert_sk) = humbert_v4::keygen(&ctx.humbert, &seed_h);
    seed_h.zeroize();
    let humbert_ms = t_h.elapsed_ms();

    let pk_wire = encode_hybrid_pk(profile, &mldsa_pk, &humbert_pk);
    let total_ms = t_tot.elapsed_ms();

    (
        pk_wire.clone(),
        HybridSecretKey {
            profile,
            pk_wire,
            mldsa_pk,
            mldsa_sk,
            humbert_sk,
        },
        HybridKeyGenTimings {
            total_ms,
            mldsa_ms,
            humbert_ms,
        },
    )
}

/// Offline commitment precomputation for fast online `HybridSign-v2` signing.
pub fn precompute_commitment(ctx: &HybridCtx, nonce: &[u8; 32]) -> HumbertPrecompCommitment {
    let (mut rnd_m, mut nonce_h) = expand_sign_nonce(ctx.profile(), nonce);
    rnd_m.zeroize();
    let com = humbert_v4::precompute_commitment(&ctx.humbert, &nonce_h);
    nonce_h.zeroize();
    com
}

/// Full Strong-Nesting `HybridSign-v2` Sign (includes `HumbertSign-2D v4` commitment + online + `ML-DSA-44`).
pub fn sign(
    ctx: &HybridCtx,
    sk: &HybridSecretKey,
    msg: &[u8],
    domain_ctx: &[u8],
    nonce: &[u8; 32],
) -> Option<(Vec<u8>, HybridSignTimings)> {
    if ctx.profile() != sk.profile {
        return None;
    }
    let t_tot = Timer::now();
    let profile = sk.profile;
    let (mut rnd_m, mut nonce_h) = expand_sign_nonce(profile, nonce);

    // 1. Inner digest & HumbertSign-2D v4 signature
    let ctx_h = derive_inner_digest(
        profile,
        &sk.mldsa_pk,
        &sk.humbert_sk.pk_wire,
        domain_ctx,
        msg,
    );
    let t_h = Timer::now();
    let h_res = humbert_v4::sign_full(&ctx.humbert, &sk.humbert_sk, &ctx_h, &nonce_h);
    nonce_h.zeroize();
    let (sig_h, h_rep) = match h_res {
        Some(v) => v,
        None => {
            rnd_m.zeroize();
            return None;
        }
    };
    let humbert_ms = t_h.elapsed_ms();

    // 2. Outer digest (binds sig_h!) & FIPS 204 ML-DSA-44 signature
    let ctx_m = derive_outer_digest(
        profile,
        &sk.mldsa_pk,
        &sk.humbert_sk.pk_wire,
        &sig_h,
        domain_ctx,
        msg,
    );
    let t_m = Timer::now();
    let sig_m = mldsa44::sign(&sk.mldsa_sk, &ctx_m, MLDSA_HYBRID_CTX, &rnd_m);
    rnd_m.zeroize();
    let sig_m = sig_m?;
    let mldsa_ms = t_m.elapsed_ms();

    let sig_wire = encode_hybrid_sig(profile, &sig_m, &sig_h);
    let total_ms = t_tot.elapsed_ms();

    Some((
        sig_wire,
        HybridSignTimings {
            total_ms,
            mldsa_ms,
            humbert_ms,
            humbert: h_rep,
        },
    ))
}

/// Online-only Strong-Nesting `HybridSign-v2` Sign using a precomputed commitment.
pub fn sign_online(
    ctx: &HybridCtx,
    sk: &HybridSecretKey,
    com: &HumbertPrecompCommitment,
    msg: &[u8],
    domain_ctx: &[u8],
    mldsa_rnd: &[u8; 32],
) -> Option<(Vec<u8>, HybridSignTimings)> {
    if ctx.profile() != sk.profile || com.profile != sk.profile {
        return None;
    }
    let t_tot = Timer::now();
    let profile = sk.profile;

    let ctx_h = derive_inner_digest(
        profile,
        &sk.mldsa_pk,
        &sk.humbert_sk.pk_wire,
        domain_ctx,
        msg,
    );
    let t_h = Timer::now();
    let (sig_h, h_rep) = humbert_v4::sign_online(&ctx.humbert, &sk.humbert_sk, com, &ctx_h)?;
    let humbert_ms = t_h.elapsed_ms();

    let ctx_m = derive_outer_digest(
        profile,
        &sk.mldsa_pk,
        &sk.humbert_sk.pk_wire,
        &sig_h,
        domain_ctx,
        msg,
    );
    let t_m = Timer::now();
    let sig_m = mldsa44::sign(&sk.mldsa_sk, &ctx_m, MLDSA_HYBRID_CTX, mldsa_rnd)?;
    let mldsa_ms = t_m.elapsed_ms();

    let sig_wire = encode_hybrid_sig(profile, &sig_m, &sig_h);
    let total_ms = t_tot.elapsed_ms();

    Some((
        sig_wire,
        HybridSignTimings {
            total_ms,
            mldsa_ms,
            humbert_ms,
            humbert: h_rep,
        },
    ))
}

/// Precompute `PreparedHybridPk` for repeated Warm Verify (caches `ML-DSA-44` NTT matrix + `HumbertSign` canonical basis).
pub fn prepare_pk(vctx: &HumbertVerifyCtx, pk_wire: &[u8]) -> Result<PreparedHybridPk, VerifyError> {
    let (profile, mldsa_pk, humbert_pk) = decode_hybrid_pk(pk_wire)?;
    if profile != vctx.profile() {
        return Err(VerifyError::ProfileMismatch);
    }
    let mldsa = PreparedMlDsa44Pk::from_bytes(mldsa_pk).ok_or(VerifyError::InvalidPkLength)?;
    let humbert = humbert_v4::prepare_pk(vctx, humbert_pk)
        .ok_or(VerifyError::HumbertRejected("invalid HumbertSign pk encoding or basis"))?;
    Ok(PreparedHybridPk {
        profile,
        pk_wire: pk_wire.to_vec(),
        mldsa,
        humbert,
    })
}

/// Cold `HybridSign-v2` verification (stateless from wire `pk` and `sig`).
/// Checks outer `ML-DSA-44` FIRST (`< 0.1 ms` DoS fast-reject!), then inner `HumbertSign-2D v4`.
pub fn verify_cold(
    vctx: &HumbertVerifyCtx,
    pk_wire: &[u8],
    msg: &[u8],
    domain_ctx: &[u8],
    sig_wire: &[u8],
) -> Result<HybridVerifyTimings, VerifyError> {
    let t_tot = Timer::now();
    let (pk_prof, mldsa_pk, humbert_pk) = decode_hybrid_pk(pk_wire)?;
    let (sig_prof, mldsa_sig, humbert_sig) = decode_hybrid_sig(sig_wire)?;
    if pk_prof != sig_prof || pk_prof != vctx.profile() {
        return Err(VerifyError::ProfileMismatch);
    }

    // 1. FAST-REJECT: Verify outer FIPS 204 ML-DSA-44 FIRST (< 0.1 ms!)
    let t_m = Timer::now();
    let ctx_m = derive_outer_digest(pk_prof, mldsa_pk, humbert_pk, humbert_sig, domain_ctx, msg);
    if !mldsa44::verify(mldsa_pk, &ctx_m, mldsa_sig, MLDSA_HYBRID_CTX) {
        return Err(VerifyError::MlDsaRejected);
    }
    let mldsa_ms = t_m.elapsed_ms();

    // 2. Verify inner HumbertSign-2D v4 (ZK-NIST-64)
    let t_h = Timer::now();
    let ctx_h = derive_inner_digest(pk_prof, mldsa_pk, humbert_pk, domain_ctx, msg);
    let h_rep = humbert_v4::verify_cold(vctx, humbert_pk, &ctx_h, humbert_sig)
        .map_err(VerifyError::HumbertRejected)?;
    let humbert_ms = t_h.elapsed_ms();

    let total_ms = t_tot.elapsed_ms();
    Ok(HybridVerifyTimings {
        total_ms,
        mldsa_ms,
        humbert_ms,
        humbert: h_rep,
    })
}

/// Warm `HybridSign-v2` verification using `PreparedHybridPk` (reuses cached `ML-DSA-44` & `HumbertSign` `X_pk` basis).
pub fn verify_warm(
    vctx: &HumbertVerifyCtx,
    prep: &PreparedHybridPk,
    msg: &[u8],
    domain_ctx: &[u8],
    sig_wire: &[u8],
) -> Result<HybridVerifyTimings, VerifyError> {
    let t_tot = Timer::now();
    let (sig_prof, mldsa_sig, humbert_sig) = decode_hybrid_sig(sig_wire)?;
    if sig_prof != prep.profile || sig_prof != vctx.profile() {
        return Err(VerifyError::ProfileMismatch);
    }

    // 1. FAST-REJECT: Verify outer FIPS 204 ML-DSA-44 FIRST (warm)
    let t_m = Timer::now();
    let ctx_m = derive_outer_digest(
        prep.profile,
        &prep.mldsa.pk,
        &prep.humbert.pk_wire,
        humbert_sig,
        domain_ctx,
        msg,
    );
    if !mldsa44::verify_prepared(&prep.mldsa, &ctx_m, mldsa_sig, MLDSA_HYBRID_CTX) {
        return Err(VerifyError::MlDsaRejected);
    }
    let mldsa_ms = t_m.elapsed_ms();

    // 2. Verify inner HumbertSign-2D v4 (warm)
    let t_h = Timer::now();
    let ctx_h = derive_inner_digest(
        prep.profile,
        &prep.mldsa.pk,
        &prep.humbert.pk_wire,
        domain_ctx,
        msg,
    );
    let h_rep = humbert_v4::verify_warm(vctx, &prep.humbert, &ctx_h, humbert_sig)
        .map_err(VerifyError::HumbertRejected)?;
    let humbert_ms = t_h.elapsed_ms();

    let total_ms = t_tot.elapsed_ms();
    Ok(HybridVerifyTimings {
        total_ms,
        mldsa_ms,
        humbert_ms,
        humbert: h_rep,
    })
}
