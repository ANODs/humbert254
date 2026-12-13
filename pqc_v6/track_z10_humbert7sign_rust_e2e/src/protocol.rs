//! Complete End-to-End `Humbert7Sign-2D` Protocol (`KeyGen`, `Sign`, `Verify` Cold & Warm)
//! supporting BOTH wire formats (`Tier-4` and `Z8 Mixed-Radix Tier-3`) with zero external crates
//! and zero panics on adversarial inputs.

use std::collections::HashMap;
use std::time::Instant;

use crate::field::FieldExt2;
use crate::i10_compress::{
    compress_tier3_with_tag, compress_tier4, decompress_tier3_candidates, decompress_tier4,
};
use crate::kani6d::{run_generic_6d_kani_p7_checked, KaniError};
use crate::o7_basis::{
    build_canonical_o7_symplectic_basis_p7, canonical_zeta_2pow, compress_o7_matrix_8u2,
    decompress_o7_matrix, extract_o7_2x2_from_mat6, m_o7_to_ctx_k_mat, mat6_inv_2k, mat6_mul_2k,
    neg_2k, recover_pushed_matrix_in_basis, translate_track_u_m_to_o7, CanonicalO7Basis,
};
use crate::sha256::{
    canon_sorted_neighbors_sha256, canon_vid_h7_sha256, fiat_shamir_challenge_sha256,
};
use crate::theta_h7::{check_4eq, check_full10, norm_p8, step_h7_first9};
use crate::wire::{
    pack_body_z8, pack_hdr_z3, pack_point_tier4, pack_point_z8, tier4_point_size, unpack_body_z8,
    unpack_hdr_z3, unpack_point_tier4, unpack_point_z8, z8_point_size, WireError,
};

/// Wire encoding format selector.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum WireFormat {
    /// Track Z3 Tier-4: 4 `F_{p^2}` coords per point (`136/200 B`) + Z8 bit-packed body (`94/130 B`)
    /// = `366 B` @ `P130_C11`, `529/530 B` @ `P194_C19`.
    Tier4,
    /// Track Z8 Mixed-Radix Tier-3: `N < 128 p^6` per point (`98/146 B`) + Z8 bit-packed body (`94/130 B`)
    /// = `290 B` @ `P130_C11`, `421/422 B` @ `P194_C19`.
    Z8Tier3,
}

/// Comprehensive verification failure reasons (returned cleanly, never panics).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    Wire(WireError),
    PointDecompressionFailed(&'static str),
    TagOutOfCandidates { which: &'static str, tag: u8, n_candidates: usize },
    NotOnH7(&'static str),
    MatrixDecompressionFailed,
    ZetaRootNotFound,
    BasisBuildFailed(&'static str),
    Kani6d(KaniError),
    AlignmentNotOnH7,
    InvalidDualChBranch { step: usize, branch: u8, available: usize },
    BacktrackingInDualCh { step: usize },
    ChallengeWalkMismatch { step: usize },
    VertexIdFailed,
    DiamondDigestMismatch,
    SignWitnessFailed(&'static str),
}

impl From<WireError> for VerifyError {
    fn from(e: WireError) -> Self {
        Self::Wire(e)
    }
}

impl From<KaniError> for VerifyError {
    fn from(e: KaniError) -> Self {
        Self::Kani6d(e)
    }
}

/// Detailed millisecond breakdown of every verification phase.
#[derive(Clone, Debug, Default)]
pub struct VerifyTimings {
    pub wire_unpack_ms: f64,
    pub point_decomp_pk_ms: f64,
    pub point_decomp_aux_ms: f64,
    pub h7_check_ms: f64,
    pub basis_pk_ms: f64,
    pub basis_aux_ms: f64,
    pub kani6d_chain_ms: f64,
    pub wht4096_split_ms: f64,
    pub align_ms: f64,
    pub challenge_walk_ms: f64,
    pub total_ms: f64,
    pub kani_prof_ms: [f64; 6],
}

/// Successful verification outcome with telemetry.
#[derive(Clone, Debug)]
pub struct VerifyOutcome<F: FieldExt2> {
    pub e_ver: usize,
    pub n_van: usize,
    pub u_pk: [F; 8],
    pub u_auxp: [F; 8],
    pub u_ch_aligned: [F; 8],
    pub u_com: Option<[F; 8]>,
    pub timings: VerifyTimings,
}

/// Pre-decoded and basis-cached public key for Warm `Verify`.
pub struct PreparedPk<F: FieldExt2> {
    pub u_pk: [F; 8],
    pub b_pk: CanonicalO7Basis<F>,
    pub k_bits: usize,
    pub zeta_can: F,
}

/// Signer-side timing telemetry for all pure-Rust signing components.
#[derive(Clone, Debug, Default)]
pub struct SignRustTimings {
    pub challenge_check_ms: f64,
    pub basis_pk_ms: f64,
    pub basis_aux_ms: f64,
    pub ph6d_and_m_o7_ms: f64,
    pub kani6d_selfcheck_ms: f64,
    pub wire_encode_pk_ms: f64,
    pub wire_encode_sig_ms: f64,
    pub total_rust_ms: f64,
}

// ============================================================================
// 1. Point Wire Encoding & Decoding Helpers (Both Tier-4 & Z8 Mixed-Radix Tier-3)
// ============================================================================

pub fn point_wire_len<F: FieldExt2>(format: WireFormat) -> usize {
    match format {
        WireFormat::Tier4 => tier4_point_size::<F>(),
        WireFormat::Z8Tier3 => z8_point_size::<F>(),
    }
}

/// Compress and encode a point `u in H_7` into wire bytes for `format`.
/// For `Z8Tier3`, this INCLUDES running full Tier-3 decompression on the signer side
/// to determine the exact canonical candidate index `tag` (`0 <= tag < 128`).
pub fn encode_point_wire<F: FieldExt2>(
    format: WireFormat,
    u: &[F; 8],
) -> Result<(Vec<u8>, Option<u8>), VerifyError> {
    match format {
        WireFormat::Tier4 => {
            let c4 = compress_tier4(u).ok_or(VerifyError::NotOnH7("encode_tier4"))?;
            Ok((pack_point_tier4(&c4), None))
        }
        WireFormat::Z8Tier3 => {
            let (c3, tag, _) = compress_tier3_with_tag(u)
                .ok_or(VerifyError::PointDecompressionFailed("encode_tier3_tag"))?;
            let wire = pack_point_z8(&c3, tag)?;
            Ok((wire, Some(tag)))
        }
    }
}

/// Strictly unpack raw wire bytes AND algebraically decompress the `H_7` point.
/// Returns `(u_pt, wire_unpack_ms, point_decomp_ms)`.
pub fn decode_point_wire<F: FieldExt2>(
    format: WireFormat,
    data: &[u8],
    which: &'static str,
) -> Result<([F; 8], f64, f64), VerifyError> {
    match format {
        WireFormat::Tier4 => {
            let tu0 = Instant::now();
            let c4 = unpack_point_tier4::<F>(data)?;
            let unpack_ms = tu0.elapsed().as_secs_f64() * 1000.0;
            let td0 = Instant::now();
            let (u_pt, _) =
                decompress_tier4(&c4).ok_or(VerifyError::PointDecompressionFailed(which))?;
            let decomp_ms = td0.elapsed().as_secs_f64() * 1000.0;
            Ok((u_pt, unpack_ms, decomp_ms))
        }
        WireFormat::Z8Tier3 => {
            let tu0 = Instant::now();
            let (c3, tag) = unpack_point_z8::<F>(data)?;
            let unpack_ms = tu0.elapsed().as_secs_f64() * 1000.0;
            let td0 = Instant::now();
            let (cands, _) = decompress_tier3_candidates(&c3)
                .ok_or(VerifyError::PointDecompressionFailed(which))?;
            if cands.len() > 128 || (tag as usize) >= cands.len() {
                return Err(VerifyError::TagOutOfCandidates {
                    which,
                    tag,
                    n_candidates: cands.len(),
                });
            }
            let u_pt = cands[tag as usize];
            let decomp_ms = td0.elapsed().as_secs_f64() * 1000.0;
            Ok((u_pt, unpack_ms, decomp_ms))
        }
    }
}

/// Precompute `PreparedPk` from raw `pk_bytes` for warm verification.
pub fn prepare_pk_from_wire<F: FieldExt2>(
    format: WireFormat,
    pk_bytes: &[u8],
    e_ver: usize,
) -> Result<(PreparedPk<F>, f64, f64, f64), VerifyError> {
    let _verification = crate::ladder_plan::VerifyScope::enter();
    let (u_pk, unpack_ms, decomp_ms) = decode_point_wire::<F>(format, pk_bytes, "pk")?;
    if !check_4eq(&u_pk) || !check_full10(&u_pk) {
        return Err(VerifyError::NotOnH7("pk"));
    }
    let k_bits = e_ver + 1;
    let zeta_can = canonical_zeta_2pow::<F>(k_bits - 1).ok_or(VerifyError::ZetaRootNotFound)?;
    let tb0 = Instant::now();
    let b_pk = build_canonical_o7_symplectic_basis_p7(u_pk, k_bits, zeta_can)
        .ok_or(VerifyError::BasisBuildFailed("pk"))?;
    let basis_ms = tb0.elapsed().as_secs_f64() * 1000.0;
    Ok((PreparedPk { u_pk, b_pk, k_bits, zeta_can }, unpack_ms, decomp_ms, basis_ms))
}

// ============================================================================
// 2. Complete Stateless Zero-Oracle Verifier (Cold & Warm, Tier-4 & Z8 Tier-3)
// ============================================================================

/// Complete end-to-end verification from raw wire bytes `(pk_bytes, sig_bytes, msg)`:
/// 1. Strict wire unpack (`Tier-4` or `Z8 Tier-3` + Z8 bit-packed body),
/// 2. Algebraic point decompression (`u_pk` if cold, `u_auxp`),
/// 3. Explicit `H_7` membership check (`check_4eq` + `check_full10`),
/// 4. `M_{O_7^+}` 3-entry decompression (`det = -1 + 2^e u_2'`),
/// 5. Zero-oracle canonical `O_7^+`-symplectic bases (`b_pk` if cold, `b_ap`),
/// 6. Full `e_ver`-step `6D-Kani` `P^63` chain + `WHT-4096` `784/2080` split + `Sp_6` alignment,
/// 7. `43`-step backward `dual_ch` walk + pure-Rust `SHA-256` + `43`-step forward `WHT-16` walk!
pub fn verify_full<F: FieldExt2>(
    format: WireFormat,
    e_ver_base: usize,
    l_ch: usize,
    pk_bytes: &[u8],
    sig_bytes: &[u8],
    msg: &[u8],
    prepared_pk: Option<&PreparedPk<F>>,
) -> Result<VerifyOutcome<F>, VerifyError> {
    let _verification = crate::ladder_plan::VerifyScope::enter();
    let t_total = Instant::now();
    let mut timings = VerifyTimings::default();

    // 1. Split signature into point prefix + Z8 bit-packed body & strictly unpack body
    let pt_len = point_wire_len::<F>(format);
    if sig_bytes.len() <= pt_len {
        return Err(VerifyError::Wire(WireError::InvalidLength {
            expected: pt_len + 1,
            got: sig_bytes.len(),
        }));
    }
    let aux_wire = &sig_bytes[..pt_len];
    let body_wire = &sig_bytes[pt_len..];

    let tb_u0 = Instant::now();
    let hdr = body_wire[0];
    let (e_off, piv, u2_bits, ch_factor, _ds0_is8) = unpack_hdr_z3(hdr);
    let e_ver = e_ver_base + (e_off as usize);
    let k_bits = e_ver + 1;
    let (_hdr2, mat9, dual_ch) = unpack_body_z8(e_ver, l_ch, body_wire)?;
    let kept_3 = [
        [mat9[0], mat9[1], mat9[2]],
        [mat9[3], mat9[4], mat9[5]],
        [mat9[6], mat9[7], mat9[8]],
    ];
    let m_o7 = decompress_o7_matrix(piv, u2_bits, &kept_3, e_ver)
        .ok_or(VerifyError::MatrixDecompressionFailed)?;
    timings.wire_unpack_ms += tb_u0.elapsed().as_secs_f64() * 1000.0;

    // 2. Decode pk (if cold) & aux' from wire bytes
    let (u_pk, owned_b_pk, zeta_can) = if let Some(prep) = prepared_pk {
        if prep.k_bits != k_bits {
            let z = canonical_zeta_2pow::<F>(k_bits - 1).ok_or(VerifyError::ZetaRootNotFound)?;
            let tb = Instant::now();
            let b = build_canonical_o7_symplectic_basis_p7(prep.u_pk, k_bits, z)
                .ok_or(VerifyError::BasisBuildFailed("pk"))?;
            timings.basis_pk_ms = tb.elapsed().as_secs_f64() * 1000.0;
            (prep.u_pk, Some(b), z)
        } else {
            (prep.u_pk, None, prep.zeta_can)
        }
    } else {
        let (u_p, u_ms, d_ms) = decode_point_wire::<F>(format, pk_bytes, "pk")?;
        timings.wire_unpack_ms += u_ms;
        timings.point_decomp_pk_ms = d_ms;
        let z = canonical_zeta_2pow::<F>(k_bits - 1).ok_or(VerifyError::ZetaRootNotFound)?;
        (u_p, None, z)
    };

    let (u_auxp, aux_u_ms, aux_d_ms) = decode_point_wire::<F>(format, aux_wire, "aux'")?;
    timings.wire_unpack_ms += aux_u_ms;
    timings.point_decomp_aux_ms = aux_d_ms;

    // 3. Explicit H_7 membership check (check_4eq + check_full10)
    let th0 = Instant::now();
    if !check_4eq(&u_pk) || !check_full10(&u_pk) {
        return Err(VerifyError::NotOnH7("pk"));
    }
    if !check_4eq(&u_auxp) || !check_full10(&u_auxp) {
        return Err(VerifyError::NotOnH7("aux'"));
    }
    timings.h7_check_ms = th0.elapsed().as_secs_f64() * 1000.0;

    // 4. Zero-oracle canonical O_7^+-symplectic bases on u_pk (if cold) & u_auxp
    let owned_b_pk = if prepared_pk.is_some() && owned_b_pk.is_none() {
        None
    } else if owned_b_pk.is_some() {
        owned_b_pk
    } else {
        let tb = Instant::now();
        let b = build_canonical_o7_symplectic_basis_p7(u_pk, k_bits, zeta_can)
            .ok_or(VerifyError::BasisBuildFailed("pk"))?;
        timings.basis_pk_ms = tb.elapsed().as_secs_f64() * 1000.0;
        Some(b)
    };
    let b_pk_ref: &CanonicalO7Basis<F> = match (&owned_b_pk, prepared_pk) {
        (Some(b), _) => b,
        (None, Some(prep)) => &prep.b_pk,
        _ => unreachable!(),
    };

    let tba = Instant::now();
    let b_ap = build_canonical_o7_symplectic_basis_p7(u_auxp, k_bits, zeta_can)
        .ok_or(VerifyError::BasisBuildFailed("aux'"))?;
    timings.basis_aux_ms = tba.elapsed().as_secs_f64() * 1000.0;

    // 5. 6D-Kani P^63 e_ver-step chain + WHT-4096 784/2080 split + Sp_6 alignment
    let m_k = m_o7_to_ctx_k_mat(b_pk_ref, &b_ap, &m_o7, k_bits);
    let kres = run_generic_6d_kani_p7_checked(
        &b_pk_ref.ctx_k,
        &b_ap.ctx_k,
        &m_k,
        e_ver,
        ch_factor as usize,
    )?;
    timings.kani_prof_ms = kres.prof_ms;
    timings.kani6d_chain_ms =
        kres.prof_ms[0] + kres.prof_ms[1] + kres.prof_ms[2] + kres.prof_ms[3];
    timings.wht4096_split_ms = kres.prof_ms[4];
    timings.align_ms = kres.prof_ms[5];

    if kres.n_van != 784 {
        return Err(VerifyError::Kani6d(KaniError::SplittingFailed { n_van: kres.n_van }));
    }
    let u_ch_aligned = kres.u_ch_aligned.ok_or(VerifyError::AlignmentNotOnH7)?;
    if !check_full10(&u_ch_aligned) {
        return Err(VerifyError::AlignmentNotOnH7);
    }

    // 6. 43-step backward dual_ch walk -> u_com -> SHA-256 -> 43-step forward WHT-16 walk!
    let tw0 = Instant::now();
    let vid_ch = canon_vid_h7_sha256(&u_ch_aligned).ok_or(VerifyError::VertexIdFailed)?;
    let mut rev_vids = Vec::with_capacity(l_ch + 1);
    rev_vids.push(vid_ch);
    let mut u_w = u_ch_aligned;
    let mut vid_w = vid_ch;
    let mut vid_prev: Option<[u8; 32]> = None;

    for (step_i, &b_i) in dual_ch.iter().enumerate() {
        let nbs = canon_sorted_neighbors_sha256(&u_w, vid_prev);
        if (b_i as usize) >= nbs.len() {
            return Err(VerifyError::InvalidDualChBranch {
                step: step_i,
                branch: b_i,
                available: nbs.len(),
            });
        }
        let (vid_nxt, u_nxt, _) = nbs[b_i as usize];
        if step_i >= 1 && vid_nxt == rev_vids[step_i - 1] {
            return Err(VerifyError::BacktrackingInDualCh { step: step_i });
        }
        rev_vids.push(vid_nxt);
        vid_prev = Some(vid_w);
        u_w = u_nxt;
        vid_w = vid_nxt;
    }
    let u_com = u_w;
    let vid_com = vid_w;

    // Pure-Rust FIPS 180-4 SHA-256 Fiat–Shamir challenge
    let c_vec = fiat_shamir_challenge_sha256(&u_pk, &vid_com, msg, l_ch);
    let mut uf_w = u_com;
    let mut vid_fw = vid_com;
    let mut vid_fp: Option<[u8; 32]> = None;
    for k_i in 0..l_ch {
        let nbs_f = canon_sorted_neighbors_sha256(&uf_w, vid_fp);
        let idx = c_vec[k_i] as usize;
        if idx >= nbs_f.len() {
            return Err(VerifyError::ChallengeWalkMismatch { step: k_i });
        }
        let (vid_fnxt, u_fnxt, _) = nbs_f[idx];
        if vid_fnxt != rev_vids[l_ch - 1 - k_i] {
            return Err(VerifyError::ChallengeWalkMismatch { step: k_i });
        }
        vid_fp = Some(vid_fw);
        uf_w = u_fnxt;
        vid_fw = vid_fnxt;
    }
    timings.challenge_walk_ms = tw0.elapsed().as_secs_f64() * 1000.0;
    timings.total_ms = t_total.elapsed().as_secs_f64() * 1000.0;

    Ok(VerifyOutcome {
        e_ver,
        n_van: kres.n_van,
        u_pk,
        u_auxp,
        u_ch_aligned,
        u_com: Some(u_com),
        timings,
    })
}

/// Verify a compressed Track U/Z3 6D-Kani diamond wire `(pk_bytes, sig_bytes)` directly against
/// expected `vid_ch_expected` (steps 1..5 of `verify_full`, without a 43-step `u_com` walk).
pub fn verify_diamond_wire<F: FieldExt2>(
    format: WireFormat,
    e_ver_base: usize,
    l_ch: usize,
    pk_bytes: &[u8],
    sig_bytes: &[u8],
    vid_ch_expected: &[u8; 32],
    prepared_pk: Option<&PreparedPk<F>>,
) -> Result<VerifyOutcome<F>, VerifyError> {
    let _verification = crate::ladder_plan::VerifyScope::enter();
    let t_total = Instant::now();
    let mut timings = VerifyTimings::default();

    let pt_len = point_wire_len::<F>(format);
    if sig_bytes.len() <= pt_len {
        return Err(VerifyError::Wire(WireError::InvalidLength {
            expected: pt_len + 1,
            got: sig_bytes.len(),
        }));
    }
    let aux_wire = &sig_bytes[..pt_len];
    let body_wire = &sig_bytes[pt_len..];

    let tb_u0 = Instant::now();
    let hdr = body_wire[0];
    let (e_off, piv, u2_bits, ch_factor, _) = unpack_hdr_z3(hdr);
    let e_ver = e_ver_base + (e_off as usize);
    let k_bits = e_ver + 1;
    let (_hdr2, mat9, _dual_ch) = unpack_body_z8(e_ver, l_ch, body_wire)?;
    let kept_3 = [
        [mat9[0], mat9[1], mat9[2]],
        [mat9[3], mat9[4], mat9[5]],
        [mat9[6], mat9[7], mat9[8]],
    ];
    let m_o7 = decompress_o7_matrix(piv, u2_bits, &kept_3, e_ver)
        .ok_or(VerifyError::MatrixDecompressionFailed)?;
    timings.wire_unpack_ms += tb_u0.elapsed().as_secs_f64() * 1000.0;

    let (u_pk, owned_b_pk, zeta_can) = if let Some(prep) = prepared_pk {
        if prep.k_bits != k_bits {
            let z = canonical_zeta_2pow::<F>(k_bits - 1).ok_or(VerifyError::ZetaRootNotFound)?;
            let tb = Instant::now();
            let b = build_canonical_o7_symplectic_basis_p7(prep.u_pk, k_bits, z)
                .ok_or(VerifyError::BasisBuildFailed("pk"))?;
            timings.basis_pk_ms = tb.elapsed().as_secs_f64() * 1000.0;
            (prep.u_pk, Some(b), z)
        } else {
            (prep.u_pk, None, prep.zeta_can)
        }
    } else {
        let (u_p, u_ms, d_ms) = decode_point_wire::<F>(format, pk_bytes, "pk")?;
        timings.wire_unpack_ms += u_ms;
        timings.point_decomp_pk_ms = d_ms;
        let z = canonical_zeta_2pow::<F>(k_bits - 1).ok_or(VerifyError::ZetaRootNotFound)?;
        (u_p, None, z)
    };

    let (u_auxp, aux_u_ms, aux_d_ms) = decode_point_wire::<F>(format, aux_wire, "aux'")?;
    timings.wire_unpack_ms += aux_u_ms;
    timings.point_decomp_aux_ms = aux_d_ms;

    let th0 = Instant::now();
    if !check_4eq(&u_pk) || !check_full10(&u_pk) {
        return Err(VerifyError::NotOnH7("pk"));
    }
    if !check_4eq(&u_auxp) || !check_full10(&u_auxp) {
        return Err(VerifyError::NotOnH7("aux'"));
    }
    timings.h7_check_ms = th0.elapsed().as_secs_f64() * 1000.0;

    let owned_b_pk = if prepared_pk.is_some() && owned_b_pk.is_none() {
        None
    } else if owned_b_pk.is_some() {
        owned_b_pk
    } else {
        let tb = Instant::now();
        let b = build_canonical_o7_symplectic_basis_p7(u_pk, k_bits, zeta_can)
            .ok_or(VerifyError::BasisBuildFailed("pk"))?;
        timings.basis_pk_ms = tb.elapsed().as_secs_f64() * 1000.0;
        Some(b)
    };
    let b_pk_ref: &CanonicalO7Basis<F> = match (&owned_b_pk, prepared_pk) {
        (Some(b), _) => b,
        (None, Some(prep)) => &prep.b_pk,
        _ => unreachable!(),
    };

    let tba = Instant::now();
    let b_ap = build_canonical_o7_symplectic_basis_p7(u_auxp, k_bits, zeta_can)
        .ok_or(VerifyError::BasisBuildFailed("aux'"))?;
    timings.basis_aux_ms = tba.elapsed().as_secs_f64() * 1000.0;

    let m_k = m_o7_to_ctx_k_mat(b_pk_ref, &b_ap, &m_o7, k_bits);
    let kres = run_generic_6d_kani_p7_checked(
        &b_pk_ref.ctx_k,
        &b_ap.ctx_k,
        &m_k,
        e_ver,
        ch_factor as usize,
    )?;
    timings.kani_prof_ms = kres.prof_ms;
    timings.kani6d_chain_ms =
        kres.prof_ms[0] + kres.prof_ms[1] + kres.prof_ms[2] + kres.prof_ms[3];
    timings.wht4096_split_ms = kres.prof_ms[4];
    timings.align_ms = kres.prof_ms[5];

    if kres.n_van != 784 {
        return Err(VerifyError::Kani6d(KaniError::SplittingFailed { n_van: kres.n_van }));
    }
    let u_ch_aligned = kres.u_ch_aligned.ok_or(VerifyError::AlignmentNotOnH7)?;
    let vid_got = canon_vid_h7_sha256(&u_ch_aligned).ok_or(VerifyError::VertexIdFailed)?;
    if &vid_got != vid_ch_expected {
        return Err(VerifyError::DiamondDigestMismatch);
    }
    timings.total_ms = t_total.elapsed().as_secs_f64() * 1000.0;

    Ok(VerifyOutcome {
        e_ver,
        n_van: kres.n_van,
        u_pk,
        u_auxp,
        u_ch_aligned,
        u_com: None,
        timings,
    })
}

// ============================================================================
// 3. Pure-Rust Online KeyGen, Challenge Walk, & Signer Witness Assembly
// ============================================================================

/// Pure-Rust online `KeyGen` walk component: walks `secret_steps` non-backtracking `WHT-16`
/// steps on `H_7` from a smooth superspecial vertex `seed_u`, compresses `u_pk` in BOTH
/// `Tier-4` and `Z8 Tier-3` (including signer-side Tier-3 candidate `tag` search), and builds
/// the canonical `O_7^+`-symplectic basis `b_pk`.
pub struct OnlineKeyGenResult<F: FieldExt2> {
    pub u_pk: [F; 8],
    pub pk_tier4: Vec<u8>,
    pub pk_z8_tier3: Vec<u8>,
    pub tier3_tag: u8,
    pub b_pk: CanonicalO7Basis<F>,
    pub walk_ms: f64,
    pub encode_tier4_ms: f64,
    pub encode_z8_tier3_ms: f64,
    pub basis_ms: f64,
}

pub fn keygen_wht16_online<F: FieldExt2>(
    seed_u: [F; 8],
    secret_steps: &[usize],
    e_ver: usize,
) -> Result<OnlineKeyGenResult<F>, VerifyError> {
    let tw0 = Instant::now();
    let mut cur = norm_p8(seed_u);
    for &b9 in secret_steps {
        cur = step_h7_first9(&cur, b9).ok_or(VerifyError::SignWitnessFailed("wht16 walk step"))?;
    }
    let walk_ms = tw0.elapsed().as_secs_f64() * 1000.0;
    if !check_full10(&cur) {
        return Err(VerifyError::NotOnH7("keygen_u_pk"));
    }

    let t4_0 = Instant::now();
    let (pk_tier4, _) = encode_point_wire(WireFormat::Tier4, &cur)?;
    let encode_tier4_ms = t4_0.elapsed().as_secs_f64() * 1000.0;

    let t3_0 = Instant::now();
    let (pk_z8_tier3, tag_opt) = encode_point_wire(WireFormat::Z8Tier3, &cur)?;
    let encode_z8_tier3_ms = t3_0.elapsed().as_secs_f64() * 1000.0;

    let k_bits = e_ver + 1;
    let zeta = canonical_zeta_2pow::<F>(k_bits - 1).ok_or(VerifyError::ZetaRootNotFound)?;
    let tb0 = Instant::now();
    let b_pk = build_canonical_o7_symplectic_basis_p7(cur, k_bits, zeta)
        .ok_or(VerifyError::BasisBuildFailed("keygen_pk"))?;
    let basis_ms = tb0.elapsed().as_secs_f64() * 1000.0;

    Ok(OnlineKeyGenResult {
        u_pk: cur,
        pk_tier4,
        pk_z8_tier3,
        tier3_tag: tag_opt.unwrap(),
        b_pk,
        walk_ms,
        encode_tier4_ms,
        encode_z8_tier3_ms,
        basis_ms,
    })
}

/// Pure-Rust online `Commit -> SHA-256 -> 43-Step WHT-16 Challenge Walk + dual_ch`!
pub struct OnlineChallengeWalkResult<F: FieldExt2> {
    pub u_ch: [F; 8],
    pub vid_ch: [u8; 32],
    pub raw_c: Vec<u8>,
    pub dual_ch: Vec<u8>,
    pub fwd_ms: f64,
    pub dual_ms: f64,
}

pub fn commit_and_challenge_walk_online<F: FieldExt2>(
    u_pk: &[F; 8],
    u_com: &[F; 8],
    msg: &[u8],
    l_ch: usize,
) -> Result<OnlineChallengeWalkResult<F>, VerifyError> {
    let tf0 = Instant::now();
    let vid_com = canon_vid_h7_sha256(u_com).ok_or(VerifyError::VertexIdFailed)?;
    let raw_c = fiat_shamir_challenge_sha256(u_pk, &vid_com, msg, l_ch);
    let mut fwd_path: Vec<([F; 8], [u8; 32])> = Vec::with_capacity(l_ch + 1);
    fwd_path.push((*u_com, vid_com));
    let mut u_cur = *u_com;
    let mut vid_cur = vid_com;
    let mut vid_prev: Option<[u8; 32]> = None;
    for s_i in 0..l_ch {
        let nbs = canon_sorted_neighbors_sha256(&u_cur, vid_prev);
        let (vid_nxt, u_nxt, _) = nbs[raw_c[s_i] as usize];
        fwd_path.push((u_nxt, vid_nxt));
        vid_prev = Some(vid_cur);
        u_cur = u_nxt;
        vid_cur = vid_nxt;
    }
    let fwd_ms = tf0.elapsed().as_secs_f64() * 1000.0;

    let td0 = Instant::now();
    let mut dual_ch = Vec::with_capacity(l_ch);
    let mut rev_prev: Option<[u8; 32]> = None;
    for idx_rev in (0..l_ch).rev() {
        let nbs_b = canon_sorted_neighbors_sha256(&fwd_path[idx_rev + 1].0, rev_prev);
        let pos = nbs_b
            .iter()
            .position(|t| t.0 == fwd_path[idx_rev].1)
            .ok_or(VerifyError::SignWitnessFailed("dual_ch lookup"))?;
        dual_ch.push(pos as u8);
        rev_prev = Some(fwd_path[idx_rev + 1].1);
    }
    let dual_ms = td0.elapsed().as_secs_f64() * 1000.0;

    Ok(OnlineChallengeWalkResult {
        u_ch: u_cur,
        vid_ch: vid_cur,
        raw_c,
        dual_ch,
        fwd_ms,
        dual_ms,
    })
}

/// Real `E_0^3`-pushed endomorphism witness (loaded from `output/z10_sha256_vectors.json`).
pub struct Z10E0Witness<F: FieldExt2> {
    pub key_id: String,
    pub e_ver_base: usize,
    pub e_ver: usize,
    pub l_ch: usize,
    pub msg: Vec<u8>,
    pub u_pk: [F; 8],
    pub u_com: [F; 8],
    pub u_ch: [F; 8],
    pub vid_ch: [u8; 32],
    pub dual_ch: Vec<u8>,
    pub u_pk_pts_11: [[F; 8]; 11],
    pub aux_candidates: [([F; 8], [[F; 8]; 11]); 2],
}

/// Signed wire bundle containing BOTH `Tier-4` and `Z8 Mixed-Radix Tier-3` encodings.
pub struct DualFormatSignature {
    pub pk_tier4: Vec<u8>,
    pub sig_tier4: Vec<u8>,
    pub pk_z8_tier3: Vec<u8>,
    pub sig_z8_tier3: Vec<u8>,
    pub pk_tier3_tag: u8,
    pub aux_tier3_tag: u8,
    pub piv: u8,
    pub u2_bits: u8,
    pub ch_factor: u8,
    pub e_ver: usize,
    pub timings_tier4: SignRustTimings,
    pub timings_z8_tier3: SignRustTimings,
}

/// Pure-Rust Signer completion from a `Z10E0Witness`:
/// verifies the 43-step SHA-256 challenge walk in Rust, builds canonical `O_7^+`-symplectic bases,
/// recovers `M_{O_7^+}` via recursive 6D Pohlig–Hellman, compresses to 3 entries, self-checks
/// 6D-Kani splitting, and packs BOTH `Tier-4` and `Z8 Mixed-Radix Tier-3` wire signatures!
pub fn sign_from_z10_witness<F: FieldExt2>(
    w: &Z10E0Witness<F>,
) -> Result<DualFormatSignature, VerifyError> {
    let t_core0 = Instant::now();
    let k_bits = w.e_ver + 1;
    let zeta = canonical_zeta_2pow::<F>(k_bits - 1).ok_or(VerifyError::ZetaRootNotFound)?;

    // 1. Re-verify 43-step SHA-256 challenge walk + dual_ch in pure Rust
    let tch0 = Instant::now();
    let walk = commit_and_challenge_walk_online(&w.u_pk, &w.u_com, &w.msg, w.l_ch)?;
    if walk.vid_ch != w.vid_ch || walk.dual_ch != w.dual_ch {
        return Err(VerifyError::SignWitnessFailed("SHA-256 challenge walk mismatch"));
    }
    let challenge_check_ms = tch0.elapsed().as_secs_f64() * 1000.0;

    // 2. Build canonical O_7^+-symplectic basis on u_pk & recover U_mat via 6D PH
    let tbp = Instant::now();
    let b_pk = build_canonical_o7_symplectic_basis_p7(w.u_pk, k_bits, zeta)
        .ok_or(VerifyError::BasisBuildFailed("sign_pk"))?;
    let basis_pk_ms = tbp.elapsed().as_secs_f64() * 1000.0;

    let tph0 = Instant::now();
    let u_mat = recover_pushed_matrix_in_basis(&b_pk.ctx_k, &w.u_pk_pts_11, k_bits)
        .ok_or(VerifyError::SignWitnessFailed("U_mat 6D PH"))?;
    let u_inv = mat6_inv_2k(&u_mat, k_bits)
        .ok_or(VerifyError::SignWitnessFailed("U_mat non-invertible"))?;
    let mut ph6d_and_m_o7_ms = tph0.elapsed().as_secs_f64() * 1000.0;

    let mut basis_aux_ms = 0.0;
    let mut kani6d_selfcheck_ms = 0.0;
    let mut chosen: Option<([F; 8], u8, u8, u8, [[u128; 3]; 3])> = None;

    for (u_ap, v_ap_pts) in &w.aux_candidates {
        let tba = Instant::now();
        let b_ap = build_canonical_o7_symplectic_basis_p7(*u_ap, k_bits, zeta)
            .ok_or(VerifyError::BasisBuildFailed("sign_aux"))?;
        basis_aux_ms += tba.elapsed().as_secs_f64() * 1000.0;

        let tph1 = Instant::now();
        let v_mat = recover_pushed_matrix_in_basis(&b_ap.ctx_k, v_ap_pts, k_bits)
            .ok_or(VerifyError::SignWitnessFailed("V_mat 6D PH"))?;
        let m_k_cand = mat6_mul_2k(&v_mat, &u_inv, k_bits);
        let m_can_cand = mat6_mul_2k(&mat6_mul_2k(&b_ap.b_to_k_inv, &m_k_cand, k_bits), &b_pk.b_to_k, k_bits);
        let Some(m_o7_base) = extract_o7_2x2_from_mat6(&m_can_cand, k_bits) else {
            ph6d_and_m_o7_ms += tph1.elapsed().as_secs_f64() * 1000.0;
            continue;
        };
        ph6d_and_m_o7_ms += tph1.elapsed().as_secs_f64() * 1000.0;

        for negate in [false, true] {
            let m_o7_try = if !negate {
                m_o7_base
            } else {
                let mut neg_m = [[0u128; 3]; 4];
                for i in 0..4 {
                    for c in 0..3 {
                        neg_m[i][c] = neg_2k(m_o7_base[i][c], k_bits);
                    }
                }
                neg_m
            };
            let Some((piv, u2_b, kept_3)) = compress_o7_matrix_8u2(&m_o7_try, w.e_ver) else {
                continue;
            };
            let m_k_try = m_o7_to_ctx_k_mat(&b_pk, &b_ap, &m_o7_try, k_bits);
            let tk0 = Instant::now();
            let Ok(kres) = run_generic_6d_kani_p7_checked(&b_pk.ctx_k, &b_ap.ctx_k, &m_k_try, w.e_ver, 0) else {
                kani6d_selfcheck_ms += tk0.elapsed().as_secs_f64() * 1000.0;
                continue;
            };
            kani6d_selfcheck_ms += tk0.elapsed().as_secs_f64() * 1000.0;
            if kres.n_van == 784 {
                let d1 = canon_vid_h7_sha256(&kres.th_c1);
                let d2 = canon_vid_h7_sha256(&kres.th_c2);
                if d1 == Some(w.vid_ch) || d2 == Some(w.vid_ch) {
                    let cf = if d1 == Some(w.vid_ch) { 0u8 } else { 1u8 };
                    chosen = Some((*u_ap, piv, u2_b, cf, kept_3));
                    break;
                }
            }
        }
        if chosen.is_some() {
            break;
        }
    }

    let (u_auxp, piv, u2_bits, ch_factor, kept_3) =
        chosen.ok_or(VerifyError::SignWitnessFailed("no splitting (aux_side, +-M) found"))?;
    let core_ms = t_core0.elapsed().as_secs_f64() * 1000.0;

    // 3. Pack contiguous Z8 body (94 B @ P130, 129/130 B @ P194)
    let hdr = pack_hdr_z3(
        (w.e_ver - w.e_ver_base) as u8,
        piv,
        u2_bits,
        ch_factor,
        u8::from(w.dual_ch[0] == 8),
    )?;
    let mat9 = [
        kept_3[0][0], kept_3[0][1], kept_3[0][2],
        kept_3[1][0], kept_3[1][1], kept_3[1][2],
        kept_3[2][0], kept_3[2][1], kept_3[2][2],
    ];
    let body = pack_body_z8(w.e_ver, hdr, &mat9, &w.dual_ch)?;

    // 4. Encode Tier-4 wire
    let t4p = Instant::now();
    let (pk_tier4, _) = encode_point_wire(WireFormat::Tier4, &w.u_pk)?;
    let ms_pk_t4 = t4p.elapsed().as_secs_f64() * 1000.0;
    let t4s = Instant::now();
    let (aux_t4, _) = encode_point_wire(WireFormat::Tier4, &u_auxp)?;
    let mut sig_tier4 = Vec::with_capacity(aux_t4.len() + body.len());
    sig_tier4.extend_from_slice(&aux_t4);
    sig_tier4.extend_from_slice(&body);
    let ms_sig_t4 = t4s.elapsed().as_secs_f64() * 1000.0;

    // 5. Encode Z8 Mixed-Radix Tier-3 wire (INCLUDING signer-side candidate index tag search!)
    let t3p = Instant::now();
    let (pk_z8_tier3, pk_tag_opt) = encode_point_wire(WireFormat::Z8Tier3, &w.u_pk)?;
    let ms_pk_t3 = t3p.elapsed().as_secs_f64() * 1000.0;
    let t3s = Instant::now();
    let (aux_t3, aux_tag_opt) = encode_point_wire(WireFormat::Z8Tier3, &u_auxp)?;
    let mut sig_z8_tier3 = Vec::with_capacity(aux_t3.len() + body.len());
    sig_z8_tier3.extend_from_slice(&aux_t3);
    sig_z8_tier3.extend_from_slice(&body);
    let ms_sig_t3 = t3s.elapsed().as_secs_f64() * 1000.0;

    let timings_tier4 = SignRustTimings {
        challenge_check_ms,
        basis_pk_ms,
        basis_aux_ms,
        ph6d_and_m_o7_ms,
        kani6d_selfcheck_ms,
        wire_encode_pk_ms: ms_pk_t4,
        wire_encode_sig_ms: ms_sig_t4,
        total_rust_ms: core_ms + ms_sig_t4,
    };
    let timings_z8_tier3 = SignRustTimings {
        challenge_check_ms,
        basis_pk_ms,
        basis_aux_ms,
        ph6d_and_m_o7_ms,
        kani6d_selfcheck_ms,
        wire_encode_pk_ms: ms_pk_t3,
        wire_encode_sig_ms: ms_sig_t3,
        total_rust_ms: core_ms + ms_sig_t3,
    };

    Ok(DualFormatSignature {
        pk_tier4,
        sig_tier4,
        pk_z8_tier3,
        sig_z8_tier3,
        pk_tier3_tag: pk_tag_opt.unwrap(),
        aux_tier3_tag: aux_tag_opt.unwrap(),
        piv,
        u2_bits,
        ch_factor,
        e_ver: w.e_ver,
        timings_tier4,
        timings_z8_tier3,
    })
}

/// Track U cryptographic diamond vector (loaded from `kani6d_vectors_p130_p192.json`).
pub struct TrackUDiamond<F: FieldExt2> {
    pub e_ver: usize,
    pub ch_factor: u8,
    pub u_pk: [F; 8],
    pub u_auxp: [F; 8],
    pub u_ch_aligned: [F; 8],
    pub m_old: [[u128; 6]; 6],
    pub old_pk_top6: [[F; 8]; 6],
    pub old_ap_top6: [[F; 8]; 6],
}

/// Compress a Track U cryptographic diamond into BOTH `Tier-4` (`366/530 B`) and `Z8 Tier-3`
/// (`290/422 B`) wire bundles using pure-Rust canonical `O_7^+`-symplectic translation!
pub fn compress_track_u_diamond<F: FieldExt2>(
    d: &TrackUDiamond<F>,
    e_ver_base: usize,
    l_ch: usize,
) -> Result<(DualFormatSignature, [u8; 32]), VerifyError> {
    let t0 = Instant::now();
    let k_bits = d.e_ver + 1;
    let zeta = canonical_zeta_2pow::<F>(k_bits - 1).ok_or(VerifyError::ZetaRootNotFound)?;

    let tbp = Instant::now();
    let b_pk = build_canonical_o7_symplectic_basis_p7(d.u_pk, k_bits, zeta)
        .ok_or(VerifyError::BasisBuildFailed("track_u_pk"))?;
    let basis_pk_ms = tbp.elapsed().as_secs_f64() * 1000.0;

    let tba = Instant::now();
    let b_ap = build_canonical_o7_symplectic_basis_p7(d.u_auxp, k_bits, zeta)
        .ok_or(VerifyError::BasisBuildFailed("track_u_aux"))?;
    let basis_aux_ms = tba.elapsed().as_secs_f64() * 1000.0;

    let tph = Instant::now();
    let m_o7_base = translate_track_u_m_to_o7(
        &b_pk,
        &b_ap,
        &d.old_pk_top6,
        &d.old_ap_top6,
        &d.m_old,
        k_bits,
    )
    .ok_or(VerifyError::SignWitnessFailed("translate_track_u_m_to_o7"))?;
    let ph6d_and_m_o7_ms = tph.elapsed().as_secs_f64() * 1000.0;

    let vid_ch_gt = canon_vid_h7_sha256(&d.u_ch_aligned).ok_or(VerifyError::VertexIdFailed)?;
    let mut found = None;
    let mut kani_ms = 0.0;
    for negate in [false, true] {
        let m_o7 = if !negate {
            m_o7_base
        } else {
            let mut nm = [[0u128; 3]; 4];
            for i in 0..4 {
                for c in 0..3 {
                    nm[i][c] = neg_2k(m_o7_base[i][c], k_bits);
                }
            }
            nm
        };
        let Some((piv, u2_b, kept_3)) = compress_o7_matrix_8u2(&m_o7, d.e_ver) else {
            continue;
        };
        let m_k = m_o7_to_ctx_k_mat(&b_pk, &b_ap, &m_o7, k_bits);
        let tk = Instant::now();
        let Ok(kres) = run_generic_6d_kani_p7_checked(&b_pk.ctx_k, &b_ap.ctx_k, &m_k, d.e_ver, 0) else {
            kani_ms += tk.elapsed().as_secs_f64() * 1000.0;
            continue;
        };
        kani_ms += tk.elapsed().as_secs_f64() * 1000.0;
        if kres.n_van == 784 {
            let d1 = canon_vid_h7_sha256(&kres.th_c1);
            let d2 = canon_vid_h7_sha256(&kres.th_c2);
            if d1 == Some(vid_ch_gt) || d2 == Some(vid_ch_gt) {
                let cf = if d1 == Some(vid_ch_gt) { 0u8 } else { 1u8 };
                found = Some((piv, u2_b, cf, kept_3));
                break;
            }
        }
    }
    let (piv, u2_bits, ch_factor, kept_3) =
        found.ok_or(VerifyError::SignWitnessFailed("Track U diamond split check"))?;
    let core_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let dummy_path = vec![0u8; l_ch];
    let hdr = pack_hdr_z3((d.e_ver - e_ver_base) as u8, piv, u2_bits, ch_factor, 0)?;
    let mat9 = [
        kept_3[0][0], kept_3[0][1], kept_3[0][2],
        kept_3[1][0], kept_3[1][1], kept_3[1][2],
        kept_3[2][0], kept_3[2][1], kept_3[2][2],
    ];
    let body = pack_body_z8(d.e_ver, hdr, &mat9, &dummy_path)?;

    let t4p = Instant::now();
    let (pk_tier4, _) = encode_point_wire(WireFormat::Tier4, &d.u_pk)?;
    let ms_pk_t4 = t4p.elapsed().as_secs_f64() * 1000.0;
    let t4s = Instant::now();
    let (aux_t4, _) = encode_point_wire(WireFormat::Tier4, &d.u_auxp)?;
    let mut sig_tier4 = Vec::with_capacity(aux_t4.len() + body.len());
    sig_tier4.extend_from_slice(&aux_t4);
    sig_tier4.extend_from_slice(&body);
    let ms_sig_t4 = t4s.elapsed().as_secs_f64() * 1000.0;

    let t3p = Instant::now();
    let (pk_z8_tier3, pk_tag_opt) = encode_point_wire(WireFormat::Z8Tier3, &d.u_pk)?;
    let ms_pk_t3 = t3p.elapsed().as_secs_f64() * 1000.0;
    let t3s = Instant::now();
    let (aux_t3, aux_tag_opt) = encode_point_wire(WireFormat::Z8Tier3, &d.u_auxp)?;
    let mut sig_z8_tier3 = Vec::with_capacity(aux_t3.len() + body.len());
    sig_z8_tier3.extend_from_slice(&aux_t3);
    sig_z8_tier3.extend_from_slice(&body);
    let ms_sig_t3 = t3s.elapsed().as_secs_f64() * 1000.0;

    let bundle = DualFormatSignature {
        pk_tier4,
        sig_tier4,
        pk_z8_tier3,
        sig_z8_tier3,
        pk_tier3_tag: pk_tag_opt.unwrap(),
        aux_tier3_tag: aux_tag_opt.unwrap(),
        piv,
        u2_bits,
        ch_factor,
        e_ver: d.e_ver,
        timings_tier4: SignRustTimings {
            challenge_check_ms: 0.0,
            basis_pk_ms,
            basis_aux_ms,
            ph6d_and_m_o7_ms,
            kani6d_selfcheck_ms: kani_ms,
            wire_encode_pk_ms: ms_pk_t4,
            wire_encode_sig_ms: ms_sig_t4,
            total_rust_ms: core_ms + ms_sig_t4,
        },
        timings_z8_tier3: SignRustTimings {
            challenge_check_ms: 0.0,
            basis_pk_ms,
            basis_aux_ms,
            ph6d_and_m_o7_ms,
            kani6d_selfcheck_ms: kani_ms,
            wire_encode_pk_ms: ms_pk_t3,
            wire_encode_sig_ms: ms_sig_t3,
            total_rust_ms: core_ms + ms_sig_t3,
        },
    };
    Ok((bundle, vid_ch_gt))
}

// ============================================================================
// 4. Zero-Dependency Minimal JSON Loader for Track U & Track Z10 Vectors
// ============================================================================

#[derive(Clone, Debug)]
pub enum JsonVal {
    Str(String),
    Int(u128),
    Float(f64),
    Bool(bool),
    Null,
    Arr(Vec<JsonVal>),
    Obj(HashMap<String, JsonVal>),
}

impl JsonVal {
    pub fn as_obj(&self) -> &HashMap<String, JsonVal> {
        match self {
            JsonVal::Obj(m) => m,
            _ => panic!("expected JSON object"),
        }
    }
    pub fn as_arr(&self) -> &[JsonVal] {
        match self {
            JsonVal::Arr(a) => a,
            _ => panic!("expected JSON array"),
        }
    }
    pub fn as_str(&self) -> &str {
        match self {
            JsonVal::Str(s) => s,
            _ => panic!("expected JSON string"),
        }
    }
    pub fn as_u128(&self) -> u128 {
        match self {
            JsonVal::Int(v) => *v,
            _ => panic!("expected JSON integer"),
        }
    }
    pub fn as_f64(&self) -> f64 {
        match self {
            JsonVal::Float(v) => *v,
            JsonVal::Int(v) => *v as f64,
            _ => panic!("expected JSON number"),
        }
    }
}

struct JsonParser<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\n' | b'\r' | b'\t') {
            self.i += 1;
        }
    }
    fn parse_str(&mut self) -> String {
        assert_eq!(self.b[self.i], b'"');
        self.i += 1;
        let start = self.i;
        while self.b[self.i] != b'"' {
            if self.b[self.i] == b'\\' {
                self.i += 2;
            } else {
                self.i += 1;
            }
        }
        let s = std::str::from_utf8(&self.b[start..self.i]).unwrap().to_string();
        self.i += 1;
        s
    }
    fn parse_val(&mut self) -> JsonVal {
        self.skip_ws();
        match self.b[self.i] {
            b'"' => JsonVal::Str(self.parse_str()),
            b'{' => {
                self.i += 1;
                let mut map = HashMap::new();
                loop {
                    self.skip_ws();
                    if self.b[self.i] == b'}' {
                        self.i += 1;
                        break;
                    }
                    let k = self.parse_str();
                    self.skip_ws();
                    assert_eq!(self.b[self.i], b':');
                    self.i += 1;
                    let v = self.parse_val();
                    map.insert(k, v);
                    self.skip_ws();
                    if self.b[self.i] == b',' {
                        self.i += 1;
                    }
                }
                JsonVal::Obj(map)
            }
            b'[' => {
                self.i += 1;
                let mut arr = Vec::new();
                loop {
                    self.skip_ws();
                    if self.b[self.i] == b']' {
                        self.i += 1;
                        break;
                    }
                    arr.push(self.parse_val());
                    self.skip_ws();
                    if self.b[self.i] == b',' {
                        self.i += 1;
                    }
                }
                JsonVal::Arr(arr)
            }
            b't' => {
                self.i += 4;
                JsonVal::Bool(true)
            }
            b'f' => {
                self.i += 5;
                JsonVal::Bool(false)
            }
            b'n' => {
                self.i += 4;
                JsonVal::Null
            }
            b'0'..=b'9' | b'-' => {
                let start = self.i;
                let mut is_float = false;
                while self.i < self.b.len()
                    && (self.b[self.i].is_ascii_digit()
                        || matches!(self.b[self.i], b'.' | b'-' | b'e' | b'E' | b'+'))
                {
                    if matches!(self.b[self.i], b'.' | b'e' | b'E') {
                        is_float = true;
                    }
                    self.i += 1;
                }
                let s = std::str::from_utf8(&self.b[start..self.i]).unwrap();
                if is_float {
                    JsonVal::Float(s.parse::<f64>().unwrap())
                } else {
                    JsonVal::Int(s.parse::<u128>().unwrap())
                }
            }
            c => panic!("unexpected JSON char {}", c as char),
        }
    }
}

pub fn parse_json(raw: &str) -> JsonVal {
    JsonParser { b: raw.as_bytes(), i: 0 }.parse_val()
}

pub fn hex_to_bytes(h: &str) -> Vec<u8> {
    assert_eq!(h.len() % 2, 0);
    (0..h.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&h[i..i + 2], 16).unwrap())
        .collect()
}

pub fn parse_p8<F: FieldExt2>(val: &JsonVal) -> [F; 8] {
    let arr = val.as_arr();
    assert_eq!(arr.len(), 8);
    let mut out = [F::ZERO; 8];
    for i in 0..8 {
        let pair = arr[i].as_arr();
        let re = hex_to_bytes(pair[0].as_str());
        let im = hex_to_bytes(pair[1].as_str());
        out[i] = F::from_le_bytes(&re, &im);
    }
    norm_p8(out)
}

pub fn parse_track_u_diamond<F: FieldExt2>(entry: &HashMap<String, JsonVal>) -> TrackUDiamond<F> {
    let m_rows = entry["M_mat"].as_arr();
    let mut m_old = [[0u128; 6]; 6];
    for r in 0..6 {
        let cols = m_rows[r].as_arr();
        for c in 0..6 {
            m_old[r][c] = cols[c].as_u128();
        }
    }
    let pk_arr = entry["ctx_pk_top6"].as_arr();
    let ap_arr = entry["ctx_ap_top6"].as_arr();
    let mut old_pk_top6 = [[F::ZERO; 8]; 6];
    let mut old_ap_top6 = [[F::ZERO; 8]; 6];
    for i in 0..6 {
        old_pk_top6[i] = parse_p8(&pk_arr[i]);
        old_ap_top6[i] = parse_p8(&ap_arr[i]);
    }
    TrackUDiamond {
        e_ver: entry["e_ver"].as_u128() as usize,
        ch_factor: entry["ch_factor"].as_u128() as u8,
        u_pk: parse_p8(&entry["u_pk"]),
        u_auxp: parse_p8(&entry["u_auxp"]),
        u_ch_aligned: parse_p8(&entry["u_ch_aligned"]),
        m_old,
        old_pk_top6,
        old_ap_top6,
    }
}

pub fn parse_z10_e0_witness<F: FieldExt2>(entry: &HashMap<String, JsonVal>) -> Z10E0Witness<F> {
    let vid_bytes = hex_to_bytes(entry["vid_ch_hex"].as_str());
    let mut vid_ch = [0u8; 32];
    vid_ch.copy_from_slice(&vid_bytes);
    let dual_ch: Vec<u8> = entry["dual_ch"].as_arr().iter().map(|v| v.as_u128() as u8).collect();
    let upk_arr = entry["U_pk_pts"].as_arr();
    assert_eq!(upk_arr.len(), 11);
    let mut u_pk_pts_11 = [[F::ZERO; 8]; 11];
    for i in 0..11 {
        u_pk_pts_11[i] = parse_p8(&upk_arr[i]);
    }
    let aux_arr = entry["aux_candidates"].as_arr();
    assert_eq!(aux_arr.len(), 2);
    let mut aux_candidates = [([F::ZERO; 8], [[F::ZERO; 8]; 11]); 2];
    for side in 0..2 {
        let obj = aux_arr[side].as_obj();
        let u_ap = parse_p8(&obj["u_auxp"]);
        let v_arr = obj["V_ap_pts"].as_arr();
        let mut v_pts = [[F::ZERO; 8]; 11];
        for i in 0..11 {
            v_pts[i] = parse_p8(&v_arr[i]);
        }
        aux_candidates[side] = (u_ap, v_pts);
    }
    Z10E0Witness {
        key_id: entry["key_id"].as_str().to_string(),
        e_ver_base: entry["e_ver_base"].as_u128() as usize,
        e_ver: entry["e_ver"].as_u128() as usize,
        l_ch: entry["l_ch"].as_u128() as usize,
        msg: entry["msg_utf8"].as_str().as_bytes().to_vec(),
        u_pk: parse_p8(&entry["u_pk"]),
        u_com: parse_p8(&entry["u_com"]),
        u_ch: parse_p8(&entry["u_ch"]),
        vid_ch,
        dual_ch,
        u_pk_pts_11,
        aux_candidates,
    }
}
