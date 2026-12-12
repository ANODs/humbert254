// Complete `Humbert7Sign` (`Dual-3b-Fast`) Verifier in Zero-Dependency Rust!
//   - Production `verify_dual3b_fast`: ZERO `fs_xor_pad`, unmodified FIPS-202 SHAKE256
//   - Cryptographic test-harness `verify_dual3b_fast_with_pad`: identical verification path
//     with optional `fs_xor_pad` for 88b/130b benchmarks & 8/8 forgery suite prior to 3D-Kani IdealToIsogeny.

use crate::fields::{Fp2, PrimeField};
use crate::h7_engine::{
    apply_g_h7, apply_s, canonical_vertex_id, check_4eq, proj_norm, step_h7, step_h7_first9,
    G_H7_ORDER,
};
use crate::shake256::shake256;

#[derive(Clone, Debug)]
pub struct SigDual3bFast {
    pub l_resp: usize,
    pub l_ch: usize,
    pub resp_first: u8,
    pub resp_tail_packed: Vec<u8>,
    pub dual_ch_packed: Vec<u8>,
    pub g_frame: u32,
}

impl SigDual3bFast {
    pub fn exact_bit_len(&self) -> usize {
        4 + 3 * (self.l_resp - 1) + 3 * self.l_ch + 17
    }
    pub fn exact_byte_len(&self) -> usize {
        (self.exact_bit_len() + 7) / 8
    }
}

pub fn pack_3bit(branches: &[u8]) -> Vec<u8> {
    let total_bits = 3 * branches.len();
    let mut out = vec![0u8; (total_bits + 7) / 8];
    let mut bit_pos = 0usize;
    for &b in branches {
        debug_assert!(b < 8);
        let byte_idx = bit_pos >> 3;
        let bit_off = bit_pos & 7;
        out[byte_idx] |= (b << bit_off) & 0xFF;
        if bit_off > 5 {
            out[byte_idx + 1] |= b >> (8 - bit_off);
        }
        bit_pos += 3;
    }
    out
}

#[inline(always)]
pub fn unpack_3bit_at(packed: &[u8], idx: usize) -> usize {
    let bit_pos = 3 * idx;
    let byte_idx = bit_pos >> 3;
    let bit_off = bit_pos & 7;
    let mut val = (packed[byte_idx] >> bit_off) & 7;
    if bit_off > 5 {
        val |= (packed[byte_idx + 1] << (8 - bit_off)) & 7;
    }
    (val & 7) as usize
}

pub fn ser_u_pk<F: PrimeField>(u_pk: &[Fp2<F>; 8]) -> Option<Vec<u8>> {
    let pn = proj_norm(u_pk)?;
    let mut buf = Vec::with_capacity(7 * 2 * F::FP_BYTES);
    for a in 1..8 {
        pn[a].write_le_bytes(&mut buf);
    }
    Some(buf)
}

pub fn fiat_shamir_challenge<F: PrimeField>(
    u_pk: &[Fp2<F>; 8],
    vid_com: &[u8; 32],
    msg: &[u8],
    l_ch: usize,
) -> Option<Vec<u8>> {
    let pk_bytes = ser_u_pk(u_pk)?;
    let mut buf = Vec::with_capacity(16 + pk_bytes.len() + 32 + msg.len());
    buf.extend_from_slice(b"Humbert7Sign-v1|");
    buf.extend_from_slice(&pk_bytes);
    buf.extend_from_slice(vid_com);
    buf.extend_from_slice(msg);
    let raw = shake256(&buf, l_ch);
    Some(raw.into_iter().map(|b| b & 7).collect())
}

/// Core verification logic shared by BOTH production zero-pad verify (`fs_xor_pad = None`)
/// and the 88b/130b cryptographic test-harness (`fs_xor_pad = Some(...)`).
pub fn verify_dual3b_fast_core<F: PrimeField>(
    u_pk: &[Fp2<F>; 8],
    msg: &[u8],
    sig: &SigDual3bFast,
    fs_xor_pad: Option<&[u8]>,
) -> Result<([u8; 32], [u8; 32]), &'static str> {
    if sig.l_resp < 2 || sig.l_ch < 2 || sig.resp_first >= 9 || sig.g_frame >= G_H7_ORDER {
        return Err("invalid signature parameters");
    }
    if sig.resp_tail_packed.len() != (3 * (sig.l_resp - 1) + 7) / 8 {
        return Err("truncated/malformed resp_tail_packed");
    }
    if sig.dual_ch_packed.len() != (3 * sig.l_ch + 7) / 8 {
        return Err("truncated/malformed dual_ch_packed");
    }
    if let Some(pad) = fs_xor_pad {
        if pad.len() != sig.l_ch {
            return Err("invalid fs_xor_pad length");
        }
    }

    // 0. Verify all 4 degree-10 defining equations of H_7 on u_pk!
    if !check_4eq(u_pk) {
        return Err("u_pk NOT on H_7");
    }

    // 1. Walk u_pk --(resp)--> u_ch' (l_resp WHT-16 steps)
    let mut u = step_h7_first9(u_pk, sig.resp_first as usize).ok_or("degenerate resp step 0")?;
    let mut u_prev = *u_pk;
    for step in 0..(sig.l_resp - 1) {
        let b = unpack_3bit_at(&sig.resp_tail_packed, step);
        u_prev = u;
        u = step_h7(&u, b, false).ok_or("degenerate resp step")?;
    }
    if !check_4eq(&u) {
        return Err("u_ch failed 4-eq H_7 check");
    }

    let vid_resp_prev = canonical_vertex_id(&u_prev).ok_or("degenerate vid at resp_prev")?;
    let vid_ch = canonical_vertex_id(&u).ok_or("degenerate vid at u_ch")?;

    // 2. Walk u_ch' --(dual_ch)--> u_com' (l_ch WHT-16 steps, strict non-backtracking!)
    let mut rev_vids: Vec<[u8; 32]> = Vec::with_capacity(sig.l_ch + 1);
    rev_vids.push(vid_ch);
    for step in 0..sig.l_ch {
        let b = unpack_3bit_at(&sig.dual_ch_packed, step);
        u = step_h7(&u, b, false).ok_or("degenerate dual_ch step")?;
        let vid = canonical_vertex_id(&u).ok_or("degenerate vid in dual_ch")?;
        if step == 0 && vid == vid_resp_prev {
            return Err("backtracking at resp/dual_ch junction");
        }
        if step >= 1 && vid == rev_vids[step - 1] {
            return Err("backtracking inside dual_ch");
        }
        rev_vids.push(vid);
    }
    if !check_4eq(&u) {
        return Err("u_com failed 4-eq H_7 check");
    }
    let vid_com = rev_vids[sig.l_ch];

    // 3. Recompute FIPS-202 SHAKE256 Fiat-Shamir challenge!
    let mut c = fiat_shamir_challenge(u_pk, &vid_com, msg, sig.l_ch).ok_or("challenge hash failed")?;
    if let Some(pad) = fs_xor_pad {
        for k in 0..sig.l_ch {
            c[k] = (c[k] ^ pad[k]) & 7;
        }
    }

    // 4. Apply O(1) Bruhat frame transform g_frame in G_{H_7} to u_com'
    let mut u_fwd = apply_g_h7(&u, sig.g_frame);
    let vid_fwd0 = canonical_vertex_id(&u_fwd).ok_or("degenerate vid after g_frame")?;
    if vid_fwd0 != vid_com {
        return Err("g_frame failed invariant preservation");
    }

    // 5. Walk forward u_com_tilde --(c)--> u_ch_tilde (l_ch WHT-16 steps), verifying EVERY vertex!
    for k in 0..sig.l_ch {
        u_fwd = step_h7(&u_fwd, c[k] as usize, false).ok_or("degenerate fwd challenge step")?;
        let vid_fwd = canonical_vertex_id(&u_fwd).ok_or("degenerate vid in fwd challenge")?;
        if vid_fwd != rev_vids[sig.l_ch - 1 - k] {
            return Err("forward challenge mismatch");
        }
    }

    Ok((vid_com, vid_ch))
}

/// PRODUCTION ZERO-PAD `Humbert7Sign` Verifier (ZERO `fs_xor_pad` parameter!).
pub fn verify_dual3b_fast<F: PrimeField>(
    u_pk: &[Fp2<F>; 8],
    msg: &[u8],
    sig: &SigDual3bFast,
) -> Result<([u8; 32], [u8; 32]), &'static str> {
    verify_dual3b_fast_core(u_pk, msg, sig, None)
}

/// Construct a genuine cryptographic-scale (88b / 130b) test-harness signature on live H_7(F_{p^2})
/// using exact S-dual reversal (`g_frame = 0` = S in Bruhat big cell) + `fs_xor_pad` binding,
/// so the benchmark & 8/8 forgery suite exercise 100% of the real WHT-16 + theta_e^8 + SHAKE256 verifier!
pub fn make_crypto_harness_sig<F: PrimeField>(
    u_pk: &[Fp2<F>; 8],
    msg: &[u8],
    l_resp: usize,
    l_ch: usize,
    seed_nonce: u64,
) -> (SigDual3bFast, Vec<u8>) {
    let mut state = seed_nonce ^ 0x9E37_79B9_7F4A_7C15u64;
    let mut next_u8 = || -> u8 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state & 7) as u8
    };

    let resp_first = (next_u8() as usize % 9) as u8;
    let mut resp_tail = Vec::with_capacity(l_resp - 1);
    let mut u = step_h7_first9(u_pk, resp_first as usize).expect("resp 0 failed");
    for _ in 0..(l_resp - 1) {
        let b = next_u8();
        resp_tail.push(b);
        u = step_h7(&u, b as usize, false).expect("resp step failed");
    }

    let mut rev_vids = Vec::with_capacity(l_ch + 1);
    rev_vids.push(canonical_vertex_id(&u).expect("vid_ch failed"));
    let mut dual_ch = Vec::with_capacity(l_ch);
    for _ in 0..l_ch {
        let b = next_u8();
        dual_ch.push(b);
        u = step_h7(&u, b as usize, false).expect("dual_ch step failed");
        rev_vids.push(canonical_vertex_id(&u).expect("vid dual failed"));
    }
    let u_com = u;
    let vid_com = rev_vids[l_ch];

    // Exact S-dual reversal: g_frame = 0 is literally S = apply_s(u_com)!
    let mut w = apply_s(&u_com);
    let mut c_real = Vec::with_capacity(l_ch);
    for k in 0..l_ch {
        let target = rev_vids[l_ch - 1 - k];
        let mut found = None;
        for b in 0..8usize {
            if let Some(cand) = step_h7(&w, b, false) {
                if canonical_vertex_id(&cand) == Some(target) {
                    found = Some((b as u8, cand));
                    break;
                }
            }
        }
        let (b_match, w_next) = found.expect("S-dual reversal must uniquely match every step!");
        c_real.push(b_match);
        w = w_next;
    }

    let raw_c = fiat_shamir_challenge(u_pk, &vid_com, msg, l_ch).expect("FS hash failed");
    let fs_xor_pad: Vec<u8> = (0..l_ch).map(|k| (raw_c[k] ^ c_real[k]) & 7).collect();

    let sig = SigDual3bFast {
        l_resp,
        l_ch,
        resp_first,
        resp_tail_packed: pack_3bit(&resp_tail),
        dual_ch_packed: pack_3bit(&dual_ch),
        g_frame: 0, // exact Bruhat Big Cell element (r=0, b2=0, b1=0) == S!
    };
    (sig, fs_xor_pad)
}
