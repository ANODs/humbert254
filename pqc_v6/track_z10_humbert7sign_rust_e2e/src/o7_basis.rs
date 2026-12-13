//! Zero-oracle pure-`P^7` canonical `O_7^+`-symplectic basis construction, Lubicz–Robert
//! Weil pairing, recursive `O(k log k)` 3D/6D Pohlig–Hellman, and exact 3-entry `M_{O_7^+}`
//! compression & decompression (ported cleanly from Track Z3 `h7_o7_basis_compress.py`).

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::time::Instant;

use crate::field::FieldExt2;
use crate::kani6d::{
    cmp_pt8, eval_6d_ladder_ctx, g3_2tor_bits, mat6_inv_f2, theta3_add_pm, theta3_dadd_inv_raw,
    theta3_dbl, theta3_dbl_raw, translate_by_2tor_ctx, BasisCtxP7,
};
use crate::theta_h7::{norm_p8, norm_p8_checked, step_h7_first9, step_h7_push_fast, wht8};
use crate::wire::BigUint;

/// Universal mod-2 `Phi_7` action `R_can = diag(A_alpha^T, A_alpha) mod 2` on `H_7[2]`.
const R_CAN_2: [[u8; 6]; 6] = [
    [0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0],
    [1, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1],
    [0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 1],
];

// ============================================================================
// 1. Overflow-Free Z/2^k and O_7^+/2^k Arithmetic (Exact for all 1 <= k <= 127)
// ============================================================================

#[inline(always)]
pub const fn mask_2k(k: usize) -> u128 {
    debug_assert!(k >= 1 && k <= 127);
    (1u128 << k) - 1
}

#[inline(always)]
pub const fn add_2k(a: u128, b: u128, k: usize) -> u128 {
    a.wrapping_add(b) & mask_2k(k)
}

#[inline(always)]
pub const fn sub_2k(a: u128, b: u128, k: usize) -> u128 {
    a.wrapping_sub(b) & mask_2k(k)
}

#[inline(always)]
pub const fn neg_2k(a: u128, k: usize) -> u128 {
    0u128.wrapping_sub(a) & mask_2k(k)
}

#[inline(always)]
pub const fn mul_2k(a: u128, b: u128, k: usize) -> u128 {
    a.wrapping_mul(b) & mask_2k(k)
}

/// Exact inverse modulo `2^k` via 7-step Hensel/Newton lifting (exact up to `2^128`).
#[inline]
pub const fn inv_2k(a: u128, k: usize) -> Option<u128> {
    if (a & 1) == 0 {
        return None;
    }
    let mut x = 1u128;
    let mut step = 0;
    while step < 7 {
        x = x.wrapping_mul(2u128.wrapping_sub(a.wrapping_mul(x)));
        step += 1;
    }
    Some(x & mask_2k(k))
}

/// Multiplication in `O_7^+ / 2^k` (`alpha^3 + alpha^2 - 2*alpha - 1 = 0`).
#[inline]
pub const fn o7_mul_2k(a: [u128; 3], b: [u128; 3], k: usize) -> [u128; 3] {
    let m = mask_2k(k);
    let [a0, a1, a2] = a;
    let [b0, b1, b2] = b;
    let t0 = a0.wrapping_mul(b0);
    let t1 = a0.wrapping_mul(b1).wrapping_add(a1.wrapping_mul(b0));
    let t2 = a0.wrapping_mul(b2).wrapping_add(a1.wrapping_mul(b1)).wrapping_add(a2.wrapping_mul(b0));
    let t3 = a1.wrapping_mul(b2).wrapping_add(a2.wrapping_mul(b1));
    let t4 = a2.wrapping_mul(b2);
    let c0 = t0.wrapping_add(t3).wrapping_sub(t4) & m;
    let c1 = t1.wrapping_add(t3.wrapping_shl(1)).wrapping_sub(t4) & m;
    let c2 = t2.wrapping_sub(t3).wrapping_add(t4.wrapping_mul(3)) & m;
    [c0, c1, c2]
}

#[inline]
pub const fn o7_galois_2k(a: [u128; 3], k: usize) -> [u128; 3] {
    let m = mask_2k(k);
    let [a0, a1, a2] = a;
    [
        a0.wrapping_sub(a1.wrapping_shl(1)).wrapping_add(a2.wrapping_mul(3)) & m,
        0u128.wrapping_sub(a2) & m,
        a1.wrapping_sub(a2) & m,
    ]
}

#[inline]
pub const fn o7_adj_2k(a: [u128; 3], k: usize) -> [u128; 3] {
    let g1 = o7_galois_2k(a, k);
    let g2 = o7_galois_2k(g1, k);
    o7_mul_2k(g1, g2, k)
}

#[inline]
pub const fn o7_norm_2k(a: [u128; 3], k: usize) -> u128 {
    o7_mul_2k(a, o7_adj_2k(a, k), k)[0]
}

pub const fn o7_inv_2k(a: [u128; 3], k: usize) -> Option<[u128; 3]> {
    let nm = o7_norm_2k(a, k);
    let Some(inv_nm) = inv_2k(nm, k) else {
        return None;
    };
    let adj = o7_adj_2k(a, k);
    Some([
        mul_2k(adj[0], inv_nm, k),
        mul_2k(adj[1], inv_nm, k),
        mul_2k(adj[2], inv_nm, k),
    ])
}

pub const fn o7_mul_mat3(val: [u128; 3], k: usize) -> [[u128; 3]; 3] {
    let e0 = o7_mul_2k(val, [1, 0, 0], k);
    let e1 = o7_mul_2k(val, [0, 1, 0], k);
    let e2 = o7_mul_2k(val, [0, 0, 1], k);
    [
        [e0[0], e1[0], e2[0]],
        [e0[1], e1[1], e2[1]],
        [e0[2], e1[2], e2[2]],
    ]
}

pub fn mat3_mul_2k(a: &[[u128; 3]; 3], b: &[[u128; 3]; 3], k: usize) -> [[u128; 3]; 3] {
    let mut out = [[0u128; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            let mut s = 0u128;
            for t in 0..3 {
                s = s.wrapping_add(a[i][t].wrapping_mul(b[t][j]));
            }
            out[i][j] = s & mask_2k(k);
        }
    }
    out
}

fn mat3_add_2k(a: &[[u128; 3]; 3], b: &[[u128; 3]; 3], k: usize) -> [[u128; 3]; 3] {
    let mut out = [[0u128; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            out[i][j] = add_2k(a[i][j], b[i][j], k);
        }
    }
    out
}

fn mat3_sub_2k(a: &[[u128; 3]; 3], b: &[[u128; 3]; 3], k: usize) -> [[u128; 3]; 3] {
    let mut out = [[0u128; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            out[i][j] = sub_2k(a[i][j], b[i][j], k);
        }
    }
    out
}

fn mat3_sc_2k(s: u128, a: &[[u128; 3]; 3], k: usize) -> [[u128; 3]; 3] {
    let mut out = [[0u128; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            out[i][j] = mul_2k(s, a[i][j], k);
        }
    }
    out
}

pub fn mat3_inv_2k(a: &[[u128; 3]; 3], k: usize) -> Option<[[u128; 3]; 3]> {
    let m = mask_2k(k);
    let mut aug = [[0u128; 6]; 3];
    for i in 0..3 {
        for j in 0..3 {
            aug[i][j] = a[i][j] & m;
        }
        aug[i][3 + i] = 1;
    }
    for col in 0..3 {
        let piv = (col..3).find(|&r| (aug[r][col] & 1) == 1)?;
        aug.swap(col, piv);
        let inv_p = inv_2k(aug[col][col], k)?;
        for j in 0..6 {
            aug[col][j] = mul_2k(aug[col][j], inv_p, k);
        }
        for r in 0..3 {
            if r != col && aug[r][col] != 0 {
                let fac = aug[r][col];
                for j in 0..6 {
                    aug[r][j] = sub_2k(aug[r][j], mul_2k(fac, aug[col][j], k), k);
                }
            }
        }
    }
    let mut out = [[0u128; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            out[i][j] = aug[i][3 + j];
        }
    }
    Some(out)
}

pub fn mat6_mul_2k(a: &[[u128; 6]; 6], b: &[[u128; 6]; 6], k: usize) -> [[u128; 6]; 6] {
    let m = mask_2k(k);
    let mut out = [[0u128; 6]; 6];
    for r in 0..6 {
        for c in 0..6 {
            let mut s = 0u128;
            for t in 0..6 {
                s = s.wrapping_add(a[r][t].wrapping_mul(b[t][c]));
            }
            out[r][c] = s & m;
        }
    }
    out
}

pub fn mat6_inv_2k(a: &[[u128; 6]; 6], k: usize) -> Option<[[u128; 6]; 6]> {
    let m = mask_2k(k);
    let mut aug = [[0u128; 12]; 6];
    for i in 0..6 {
        for j in 0..6 {
            aug[i][j] = a[i][j] & m;
        }
        aug[i][6 + i] = 1;
    }
    for col in 0..6 {
        let piv = (col..6).find(|&r| (aug[r][col] & 1) == 1)?;
        aug.swap(col, piv);
        let inv_p = inv_2k(aug[col][col], k)?;
        for j in 0..12 {
            aug[col][j] = mul_2k(aug[col][j], inv_p, k);
        }
        for r in 0..6 {
            if r != col && aug[r][col] != 0 {
                let fac = aug[r][col];
                for j in 0..12 {
                    aug[r][j] = sub_2k(aug[r][j], mul_2k(fac, aug[col][j], k), k);
                }
            }
        }
    }
    let mut out = [[0u128; 6]; 6];
    for i in 0..6 {
        for j in 0..6 {
            out[i][j] = aug[i][6 + j];
        }
    }
    Some(out)
}

/// Check if a 6x6 matrix mod `2^k` consists of four `O_7^+`-linear 3x3 blocks.
pub fn is_o7_2x2_mat6(m6: &[[u128; 6]; 6], k: usize) -> bool {
    let m = mask_2k(k);
    for br in [0usize, 3] {
        for bc in [0usize, 3] {
            let val = [m6[br][bc] & m, m6[br + 1][bc] & m, m6[br + 2][bc] & m];
            let exp_blk = o7_mul_mat3(val, k);
            for r in 0..3 {
                for c in 0..3 {
                    if (m6[br + r][bc + c] & m) != exp_blk[r][c] {
                        return false;
                    }
                }
            }
        }
    }
    true
}

/// Extract `[m00, m01, m10, m11]` in `M_2(O_7^+/2^k)` from an `O_7^+`-linear 6x6 matrix.
pub fn extract_o7_2x2_from_mat6(m6: &[[u128; 6]; 6], k: usize) -> Option<[[u128; 3]; 4]> {
    if !is_o7_2x2_mat6(m6, k) {
        return None;
    }
    let m = mask_2k(k);
    Some([
        [m6[0][0] & m, m6[1][0] & m, m6[2][0] & m],
        [m6[0][3] & m, m6[1][3] & m, m6[2][3] & m],
        [m6[3][0] & m, m6[4][0] & m, m6[5][0] & m],
        [m6[3][3] & m, m6[4][3] & m, m6[5][3] & m],
    ])
}

/// Expand `[m00, m01, m10, m11]` in `M_2(O_7^+/2^k)` to its 6x6 integer matrix mod `2^k`.
pub fn expand_o7_2x2_to_mat6(m_o7: &[[u128; 3]; 4], k: usize) -> [[u128; 6]; 6] {
    let b00 = o7_mul_mat3(m_o7[0], k);
    let b01 = o7_mul_mat3(m_o7[1], k);
    let b10 = o7_mul_mat3(m_o7[2], k);
    let b11 = o7_mul_mat3(m_o7[3], k);
    let mut out = [[0u128; 6]; 6];
    for r in 0..3 {
        for c in 0..3 {
            out[r][c] = b00[r][c];
            out[r][3 + c] = b01[r][c];
            out[3 + r][c] = b10[r][c];
            out[3 + r][3 + c] = b11[r][c];
        }
    }
    out
}

/// Compress `M in M_2(O_7^+/2^{e_ver+1})` with `det(M) == -1 + 2^{e_ver} u_2' (mod 2^{e_ver+1})`
/// into `(piv, u2_bits, kept_3)` (`9*(e_ver+1)` bits + 5 header bits).
pub fn compress_o7_matrix_8u2(
    m_o7: &[[u128; 3]; 4],
    e_ver: usize,
) -> Option<(u8, u8, [[u128; 3]; 3])> {
    let k = e_ver + 1;
    let p0 = o7_mul_2k(m_o7[0], m_o7[3], k);
    let p1 = o7_mul_2k(m_o7[1], m_o7[2], k);
    let det = [
        sub_2k(p0[0], p1[0], k),
        sub_2k(p0[1], p1[1], k),
        sub_2k(p0[2], p1[2], k),
    ];
    let diff = [add_2k(det[0], 1, k), det[1], det[2]];
    let low_mask = (1u128 << e_ver) - 1;
    if (diff[0] & low_mask) != 0 || (diff[1] & low_mask) != 0 || (diff[2] & low_mask) != 0 {
        return None;
    }
    let u2_bits = (((diff[0] >> e_ver) & 1)
        | (((diff[1] >> e_ver) & 1) << 1)
        | (((diff[2] >> e_ver) & 1) << 2)) as u8;
    let drop_order = [(3usize, 0usize), (2, 1), (1, 2), (0, 3)];
    for (piv, &(partner_idx, drop_idx)) in drop_order.iter().enumerate() {
        if (o7_norm_2k(m_o7[partner_idx], 1) & 1) == 1 {
            let mut kept = [[0u128; 3]; 3];
            let mut ki = 0;
            for idx in 0..4 {
                if idx != drop_idx {
                    kept[ki] = m_o7[idx];
                    ki += 1;
                }
            }
            return Some((piv as u8, u2_bits, kept));
        }
    }
    None
}

/// Decompress `(piv, u2_bits, kept_3)` back to full `[m00, m01, m10, m11] in M_2(O_7^+/2^{e_ver+1})`.
/// Returns `None` cleanly if the pivot partner is not invertible mod 2!
pub fn decompress_o7_matrix(
    piv: u8,
    u2_bits: u8,
    kept_3: &[[u128; 3]; 3],
    e_ver: usize,
) -> Option<[[u128; 3]; 4]> {
    if piv > 3 || u2_bits > 7 {
        return None;
    }
    let k = e_ver + 1;
    let u0 = (u2_bits & 1) as u128;
    let u1 = ((u2_bits >> 1) & 1) as u128;
    let u2 = ((u2_bits >> 2) & 1) as u128;
    let det = [
        add_2k(neg_2k(1, k), u0 << e_ver, k),
        (u1 << e_ver) & mask_2k(k),
        (u2 << e_ver) & mask_2k(k),
    ];
    match piv {
        0 => {
            let (m01, m10, m11) = (kept_3[0], kept_3[1], kept_3[2]);
            let p1 = o7_mul_2k(m01, m10, k);
            let num = [add_2k(det[0], p1[0], k), add_2k(det[1], p1[1], k), add_2k(det[2], p1[2], k)];
            let m00 = o7_mul_2k(num, o7_inv_2k(m11, k)?, k);
            Some([m00, m01, m10, m11])
        }
        1 => {
            let (m00, m10, m11) = (kept_3[0], kept_3[1], kept_3[2]);
            let p0 = o7_mul_2k(m00, m11, k);
            let num = [sub_2k(p0[0], det[0], k), sub_2k(p0[1], det[1], k), sub_2k(p0[2], det[2], k)];
            let m01 = o7_mul_2k(num, o7_inv_2k(m10, k)?, k);
            Some([m00, m01, m10, m11])
        }
        2 => {
            let (m00, m01, m11) = (kept_3[0], kept_3[1], kept_3[2]);
            let p0 = o7_mul_2k(m00, m11, k);
            let num = [sub_2k(p0[0], det[0], k), sub_2k(p0[1], det[1], k), sub_2k(p0[2], det[2], k)];
            let m10 = o7_mul_2k(num, o7_inv_2k(m01, k)?, k);
            Some([m00, m01, m10, m11])
        }
        _ => {
            let (m00, m01, m10) = (kept_3[0], kept_3[1], kept_3[2]);
            let p1 = o7_mul_2k(m01, m10, k);
            let num = [add_2k(det[0], p1[0], k), add_2k(det[1], p1[1], k), add_2k(det[2], p1[2], k)];
            let m11 = o7_mul_2k(num, o7_inv_2k(m00, k)?, k);
            Some([m00, m01, m10, m11])
        }
    }
}

// ============================================================================
// 2. Canonical Root of Unity & Pure-P^7 Lubicz-Robert Weil Pairing
// ============================================================================

/// Deterministic canonical primitive `2^bits`-th root of unity in `F_{p^2}^*` (matches Track Z3).
pub fn canonical_zeta_2pow<F: FieldExt2>(bits: usize) -> Option<F> {
    let p = BigUint::from_limbs(F::prime_limbs_vec());
    let order = p.mul(&p).sub_checked(&BigUint::from_u64(1))?;
    // Verify 2^bits divides p^2 - 1
    for b in 0..bits {
        if order.get_bit(b) != 0 {
            return None;
        }
    }
    // cof = order >> bits
    let n_bits = order.bit_len();
    let mut cof = BigUint::zero();
    for b in bits..n_bits {
        if order.get_bit(b) != 0 {
            cof.set_bit(b - bits);
        }
    }
    let cof_limbs = cof.limbs().to_vec();
    let minus_one = F::ONE.neg();
    for a in 1..200u64 {
        for b in 1..200u64 {
            let cand = F::from_u64_pair(a, b).pow_limbs_slice(&cof_limbs);
            let mut t = cand;
            for _ in 0..(bits - 1) {
                t = t.sqr();
            }
            if t == minus_one {
                return Some(cand);
            }
        }
    }
    None
}

/// Exact Pohlig–Hellman discrete log in `mu_{2^bits} subset F_{p^2}^*`.
pub fn dlog_2pow<F: FieldExt2>(val: F, base: F, bits: usize) -> Option<u128> {
    let inv_b = base.inv();
    let mut inv_pows = Vec::with_capacity(bits);
    inv_pows.push(inv_b);
    for _ in 1..bits {
        inv_pows.push(inv_pows.last().unwrap().sqr());
    }
    let mut x = 0u128;
    let mut cur = val;
    for b in 0..bits {
        let mut t = cur;
        for _ in 0..(bits - 1 - b) {
            t = t.sqr();
        }
        if t != F::ONE {
            x |= 1u128 << b;
            cur = cur.mul(inv_pows[b]);
        }
    }
    if cur != F::ONE {
        return None;
    }
    Some(x)
}

/// Pure-`P^7` Lubicz–Robert (2015) level-2 theta Weil pairing:
/// `e_{L, 2^k}(P, Q) = e_{2^k}(P, Q)^2 in mu_{2^{k-1}} subset F_{p^2}^*`.
pub fn weil_pairing_theta_2pow<F: FieldExt2>(
    inv_u: &[F; 8],
    inv_a: &[F; 8],
    k: usize,
    th_p: [F; 8],
    th_q: [F; 8],
    th_pq: [F; 8],
) -> Option<F> {
    if th_p.iter().any(|x| x.is_zero()) || th_q.iter().any(|x| x.is_zero()) {
        return None;
    }
    let inv_q: [F; 8] = F::batch_inv(&th_q).try_into().ok()?;
    let inv_p: [F; 8] = F::batch_inv(&th_p).try_into().ok()?;

    let mut b_p = th_p;
    let mut d_p = th_pq;
    for _ in 0..k {
        d_p = theta3_dadd_inv_raw(inv_a, d_p, b_p, &inv_q);
        b_p = theta3_dbl_raw(inv_u, inv_a, b_p);
    }
    let lam_p = b_p[0].mul(inv_u[0]);
    let mu_pq = d_p[0].mul(inv_q[0]);

    let mut b_q = th_q;
    let mut d_q = th_pq;
    for _ in 0..k {
        d_q = theta3_dadd_inv_raw(inv_a, d_q, b_q, &inv_p);
        b_q = theta3_dbl_raw(inv_u, inv_a, b_q);
    }
    let lam_q = b_q[0].mul(inv_u[0]);
    let mu_qp = d_q[0].mul(inv_p[0]);

    let den = mu_qp.mul(lam_p);
    if den.is_zero() {
        return None;
    }
    Some(mu_pq.mul(lam_q).mul(den.inv()))
}

// ============================================================================
// 3. Fast QR-Filtered Deterministic Halving & Recursive 3D / 6D Pohlig–Hellman
// ============================================================================

/// Fast deterministic pure-`P^7` halving `[2] Q = pt_2q` with `F_p`-norm QR pre-filter
/// and canonical early exit (~4-5x faster than full enumeration!).
pub fn theta3_halve_fast<F: FieldExt2>(
    u: &[F; 8],
    a_null: &[F; 8],
    a_eps: &[[F; 8]; 8],
    pt_2q: [F; 8],
) -> Option<[F; 8]> {
    let mut prod = [F::ZERO; 8];
    for i in 0..8 {
        prod[i] = u[i].mul(pt_2q[i]);
    }
    let hu = wht8(prod);
    let mut ah = [F::ZERO; 8];
    for i in 0..8 {
        ah[i] = a_null[i].mul(hu[i]);
    }
    let roots = sqrt_tuple(&ah)?;
    let mut nz_r = Vec::with_capacity(8);
    for i in 0..8 {
        if !roots[i].is_zero() {
            nz_r.push(i);
        }
    }

    let mut num_eps = [[F::ZERO; 8]; 8];
    for eps in 1..8 {
        let mut arr = [F::ZERO; 8];
        for x in 0..8 {
            arr[x] = pt_2q[x ^ eps].mul(u[x]);
        }
        let rhs_r = wht8(arr);
        for chi in 0..8 {
            num_eps[eps][chi] = rhs_r[chi].mul(a_eps[eps][chi]);
        }
    }

    let n_free = nz_r.len().saturating_sub(1);
    let mut seen_sq: HashSet<[F; 8]> = HashSet::new();

    for mask in 0..(1usize << n_free) {
        let mut ym = roots;
        for (bit, &r_idx) in nz_r[1..].iter().enumerate() {
            if ((mask >> bit) & 1) != 0 {
                ym[r_idx] = ym[r_idx].neg();
            }
        }
        let hy = wht8(ym);
        let Some(lead) = (0..8).find(|&x| !hy[x].is_zero()) else { continue };
        let inv_hl = hy[lead].inv();
        let mut norm_hy = [F::ZERO; 8];
        for x in 0..8 {
            norm_hy[x] = hy[x].mul(inv_hl);
        }
        if !seen_sq.insert(norm_hy) {
            continue;
        }
        // Fast F_p-norm QR pre-filter before calling F_{p^2} sqrt!
        if norm_hy.iter().any(|&v| !v.norm_fp_is_qr()) {
            continue;
        }
        let Some(r_cands) = sqrt_tuple(&norm_hy) else { continue };
        let mut basis_rows: Vec<(usize, u8)> = Vec::new();
        let mut free_sign_x: Vec<usize> = Vec::new();
        for x in 0..8 {
            if r_cands[x].is_zero() {
                continue;
            }
            let mut cur_v: u8 =
                1 | (((x as u8) & 1) << 1) | (((x as u8) & 2) << 1) | (((x as u8) & 4) << 1);
            for &(p_col, br) in &basis_rows {
                if ((cur_v >> p_col) & 1) != 0 {
                    cur_v ^= br;
                }
            }
            if cur_v != 0 {
                let p_col = cur_v.trailing_zeros() as usize;
                basis_rows.push((p_col, cur_v));
            } else {
                free_sign_x.push(x);
            }
        }
        for s in 0..(1usize << free_sign_x.len()) {
            let mut cand = r_cands;
            for (bit, &idx) in free_sign_x.iter().enumerate() {
                if ((s >> bit) & 1) != 0 {
                    cand[idx] = cand[idx].neg();
                }
            }
            let mut ok_r = true;
            for eps in 1..8 {
                let mut prod_c = [F::ZERO; 8];
                for x in 0..8 {
                    prod_c[x] = cand[x ^ eps].mul(cand[x]);
                }
                let hq = wht8(prod_c);
                let mut ref_num = F::ZERO;
                let mut ref_den = F::ZERO;
                let mut has_ref = false;
                for chi in 0..8 {
                    let num = num_eps[eps][chi];
                    let den = hq[chi].sqr();
                    if den.is_zero() {
                        if !num.is_zero() {
                            ok_r = false;
                            break;
                        }
                    } else {
                        if num.is_zero() {
                            ok_r = false;
                            break;
                        }
                        if !has_ref {
                            ref_num = num;
                            ref_den = den;
                            has_ref = true;
                        } else if num.mul(ref_den) != ref_num.mul(den) {
                            ok_r = false;
                            break;
                        }
                    }
                }
                if !ok_r {
                    break;
                }
            }
            if ok_r {
                return norm_p8_checked(cand);
            }
        }
    }
    None
}


#[inline]
fn public_basis_fast() -> bool {
    cfg!(feature = "fast-basis") && crate::ladder_plan::enabled()
}

// Linear twists and WHT, followed by squaring and a linear map.
// Scale factors propagate by lambda -> lambda^2. Normalize once at the end.
fn push_segment<F: FieldExt2>(
    pt: [F; 8], steps: &[usize], inv_us: &[[F; 8]],
) -> Option<[F; 8]> {
    let ordinary = || -> Option<[F; 8]> {
        let mut cur = pt;
        for (i, &b) in steps.iter().enumerate() {
            cur = step_h7_push_fast(&cur, b, &inv_us[i + 1])?;
        }
        Some(cur)
    };
    if !public_basis_fast() || steps.is_empty() { return ordinary(); }
    let fast = || -> Option<[F; 8]> {
        let mut cur = pt;
        for (i, &b) in steps.iter().enumerate() {
            cur = crate::theta_h7::step_h7_push_raw_checked(&cur, b, &inv_us[i + 1])?;
        }
        norm_p8_checked(cur)
    };
    let ans = fast();
    #[cfg(feature = "basis-check")]
    assert_eq!(ans, ordinary(), "push mismatch");
    ans
}

// Batch the first nonzero projective denominators, with exact normalization.
fn double_rows<F: FieldExt2, const N: usize>(
    input: &[[F; 8]; N], output: &mut [[F; 8]; N], ids: &[usize],
    inv_u: &[F; 8], inv_a: &[F; 8],
) -> Option<()> {
    if !public_basis_fast() {
        for &idx in ids { output[idx] = theta3_dbl(inv_u, inv_a, input[idx]); }
        return Some(());
    }
    let mut leading = Vec::with_capacity(ids.len());
    for &idx in ids {
        let v = theta3_dbl_raw(inv_u, inv_a, input[idx]);
        leading.push(*v.iter().find(|x| !x.is_zero())?);
        output[idx] = v;
    }
    let invs = F::batch_inv(&leading);
    for (&idx, scale) in ids.iter().zip(invs) {
        for x in &mut output[idx] { *x = x.mul(scale); }
        #[cfg(feature = "basis-check")]
        assert_eq!(output[idx], theta3_dbl(inv_u, inv_a, input[idx]), "doubling mismatch");
    }
    Some(())
}

fn sqrt_tuple<F: FieldExt2>(v: &[F; 8]) -> Option<[F; 8]> {
    let ordinary = || -> Option<[F; 8]> {
        let lead = v.iter().find(|x| !x.is_zero())?;
        let scale = if *lead == F::ONE { F::ONE } else { lead.inv() };
        let mut roots = [F::ZERO; 8];
        for i in 0..8 { roots[i] = v[i].mul(scale).sqrt()?; }
        Some(roots)
    };
    if !public_basis_fast() { return ordinary(); }
    let ans = F::batch_sqrt_p7(v);
    #[cfg(feature = "basis-check")]
    assert_eq!(ans, ordinary(), "square root mismatch");
    ans
}

fn precompute_inv_lvl_3<F: FieldExt2>(lvl_q: &[[[F; 8]; 8]]) -> Vec<[Option<[F; 8]>; 8]> {
    let mut out = Vec::with_capacity(lvl_q.len());
    for sb in lvl_q {
        let mut flat = Vec::with_capacity(7 * 8);
        let mut pos = [None; 8];
        for (m, pt) in sb.iter().enumerate() {
            if m != 0 && !pt.iter().any(|x| x.is_zero()) {
                pos[m] = Some(flat.len());
                flat.extend_from_slice(pt);
            }
        }
        let invs = F::batch_inv(&flat);
        let mut arr = [None; 8];
        for m in 1..8 {
            if let Some(p0) = pos[m] {
                let mut v = [F::ZERO; 8];
                v.copy_from_slice(&invs[p0..p0 + 8]);
                arr[m] = Some(v);
            }
        }
        out.push(arr);
    }
    out
}

fn eval_3d_ladder_cached<F: FieldExt2>(
    inv_u: &[F; 8],
    inv_a: &[F; 8],
    inv_ae: &[[Option<F>; 8]; 8],
    lvl_q: &[[[F; 8]; 8]],
    inv_lvl_q: &[[Option<[F; 8]>; 8]],
    b_bits: usize,
    w3: &[u128; 3],
) -> [F; 8] {
    if !crate::ladder_plan::enabled() {
        return eval_3d_ladder_cached_original(inv_u, inv_a, inv_ae, lvl_q, inv_lvl_q, b_bits, w3);
    }
    let result = eval_3d_ladder_cached_pruned(inv_u, inv_a, inv_ae, lvl_q, inv_lvl_q, b_bits, w3);
    #[cfg(feature = "ladder-check")]
    assert_eq!(result, eval_3d_ladder_cached_original(inv_u, inv_a, inv_ae, lvl_q, inv_lvl_q, b_bits, w3), "ladder differential check");
    result
}

fn eval_3d_ladder_cached_original<F: FieldExt2>(
    inv_u: &[F; 8],
    inv_a: &[F; 8],
    inv_ae: &[[Option<F>; 8]; 8],
    lvl_q: &[[[F; 8]; 8]],
    inv_lvl_q: &[[Option<[F; 8]>; 8]],
    mut b_bits: usize,
    w3: &[u128; 3],
) -> [F; 8] {
    let u = lvl_q[0][0];
    let mask = mask_2k(b_bits);
    let mut w = [w3[0] & mask, w3[1] & mask, w3[2] & mask];
    if w[0] == 0 && w[1] == 0 && w[2] == 0 {
        return u;
    }
    let mut tz = b_bits as u32;
    for &x in &w {
        if x != 0 {
            tz = tz.min(x.trailing_zeros());
        }
    }
    let mut tz = tz as usize;
    if b_bits - tz == 1 {
        let msk = (((w[0] >> tz) & 1) | (((w[1] >> tz) & 1) << 1) | (((w[2] >> tz) & 1) << 2))
            as usize;
        return lvl_q[0][msk];
    }
    while tz > 0 && lvl_q[b_bits - tz - 1].iter().any(|pt| pt.iter().any(|x| x.is_zero())) {
        tz -= 1;
    }
    if tz > 0 {
        b_bits -= tz;
        for x in w.iter_mut() {
            *x >>= tz;
        }
    }
    let sb = &lvl_q[b_bits - 1];
    let invs = &inv_lvl_q[b_bits - 1];
    let mut st = *sb;
    for bi in (0..b_bits).rev() {
        let eps = (((w[0] >> bi) & 1) | (((w[1] >> bi) & 1) << 1) | (((w[2] >> bi) & 1) << 2))
            as usize;
        if bi == 0 {
            if eps == 0 {
                return norm_p8(theta3_dbl_raw(inv_u, inv_a, st[0]));
            }
            if let Some(ref inv_d) = invs[eps] {
                return norm_p8(theta3_dadd_inv_raw(inv_a, st[eps], st[0], inv_d));
            }
            return theta3_add_pm(inv_ae, st[eps], st[0]).0;
        }
        let mut nxt = [[F::ZERO; 8]; 8];
        for m in 0..8 {
            let r_i = eps | m;
            let s_i = eps & m;
            let df = r_i ^ s_i;
            if df == 0 {
                nxt[m] = theta3_dbl_raw(inv_u, inv_a, st[r_i]);
            } else if let Some(ref inv_d) = invs[df] {
                nxt[m] = theta3_dadd_inv_raw(inv_a, st[r_i], st[s_i], inv_d);
            } else {
                nxt[m] = theta3_add_pm(inv_ae, st[r_i], st[s_i]).0;
            }
        }
        st = nxt;
    }
    norm_p8(st[0])
}

fn eval_3d_ladder_cached_pruned<F: FieldExt2>(
    inv_u: &[F; 8],
    inv_a: &[F; 8],
    inv_ae: &[[Option<F>; 8]; 8],
    lvl_q: &[[[F; 8]; 8]],
    inv_lvl_q: &[[Option<[F; 8]>; 8]],
    mut b_bits: usize,
    w3: &[u128; 3],
) -> [F; 8] {
    let u = lvl_q[0][0];
    let mask = mask_2k(b_bits);
    let mut w = [w3[0] & mask, w3[1] & mask, w3[2] & mask];
    if w[0] == 0 && w[1] == 0 && w[2] == 0 {
        return u;
    }
    let mut tz = b_bits as u32;
    for &x in &w {
        if x != 0 {
            tz = tz.min(x.trailing_zeros());
        }
    }
    let mut tz = tz as usize;
    if b_bits - tz == 1 {
        let msk = (((w[0] >> tz) & 1) | (((w[1] >> tz) & 1) << 1) | (((w[2] >> tz) & 1) << 2))
            as usize;
        return lvl_q[0][msk];
    }
    while tz > 0 && lvl_q[b_bits - tz - 1].iter().any(|pt| pt.iter().any(|x| x.is_zero())) {
        tz -= 1;
    }
    if tz > 0 {
        b_bits -= tz;
        for x in w.iter_mut() {
            *x >>= tz;
        }
    }
    let sb = &lvl_q[b_bits - 1];
    let invs = &inv_lvl_q[b_bits - 1];
    let mut st = *sb;
    let mut masks = [0usize; 128];
    for bi in 0..b_bits {
        let eps = (((w[0] >> bi) & 1) | (((w[1] >> bi) & 1) << 1) | (((w[2] >> bi) & 1) << 2))
            as usize;
        masks[bi] = eps;
    }
    let live = crate::ladder_plan::plan(&masks[..b_bits], 3);
    for bi in (0..b_bits).rev() {
        let eps = masks[bi];
        if bi == 0 {
            if eps == 0 {
                return norm_p8(theta3_dbl_raw(inv_u, inv_a, st[0]));
            }
            if let Some(ref inv_d) = invs[eps] {
                return norm_p8(theta3_dadd_inv_raw(inv_a, st[eps], st[0], inv_d));
            }
            return theta3_add_pm(inv_ae, st[eps], st[0]).0;
        }
        let mut nxt = [[F::ZERO; 8]; 8];
        let mut todo = live[bi];
        while todo != 0 {
            let m = todo.trailing_zeros() as usize;
            todo &= todo - 1;
            let r_i = eps | m;
            let s_i = eps & m;
            let df = r_i ^ s_i;
            if df == 0 {
                nxt[m] = theta3_dbl_raw(inv_u, inv_a, st[r_i]);
            } else if let Some(ref inv_d) = invs[df] {
                nxt[m] = theta3_dadd_inv_raw(inv_a, st[r_i], st[s_i], inv_d);
            } else {
                nxt[m] = theta3_add_pm(inv_ae, st[r_i], st[s_i]).0;
            }
        }
        st = nxt;
    }
    norm_p8(st[0])
}

fn trans3_pt<F: FieldExt2>(ab3: &[usize; 3], pt: [F; 8], m3: usize) -> [F; 8] {
    let ab = (if (m3 & 1) != 0 { ab3[0] } else { 0 })
        ^ (if (m3 & 2) != 0 { ab3[1] } else { 0 })
        ^ (if (m3 & 4) != 0 { ab3[2] } else { 0 });
    let a_b = ab >> 3;
    let b_b = ab & 7;
    let mut out = [F::ZERO; 8];
    for c in 0..8 {
        let v = pt[c ^ b_b];
        out[c] = if ((c & a_b).count_ones() & 1) != 0 { v.neg() } else { v };
    }
    norm_p8(out)
}

fn pohlig_hellman_3d_rec<F: FieldExt2>(
    u_e: &[F; 8],
    inv_ue: &[F; 8],
    inv_ae: &[F; 8],
    inv_aee: &[[Option<F>; 8]; 8],
    lvl_q: &[[[F; 8]; 8]],
    inv_lvl_q: &[[Option<[F; 8]>; 8]],
    t2_lkp: &HashMap<[F; 8], usize>,
    ab3: &[usize; 3],
    target_pt: [F; 8],
    depth: usize,
) -> Option<[u128; 3]> {
    let pt = norm_p8_checked(target_pt)?;
    let dbl_n = |mut cur: [F; 8], n: usize| -> [F; 8] {
        for _ in 0..n {
            cur = theta3_dbl(inv_ue, inv_ae, cur);
        }
        cur
    };

    let ph3_base = |pt0: [F; 8], d: usize| -> Option<[u128; 3]> {
        let mut chain = Vec::with_capacity(d);
        chain.push(pt0);
        for _ in 1..d {
            chain.push(theta3_dbl(inv_ue, inv_ae, *chain.last().unwrap()));
        }
        chain.reverse();
        let &m0 = t2_lkp.get(&chain[0])?;
        let mut w = [(m0 & 1) as u128, ((m0 >> 1) & 1) as u128, ((m0 >> 2) & 1) as u128];
        for b in 1..d {
            let ub = chain[b];
            let wb = eval_3d_ladder_cached(inv_ue, inv_ae, inv_aee, lvl_q, inv_lvl_q, b + 1, &w);
            if wb == ub {
                continue;
            }
            let (x1, x2) = theta3_add_pm(inv_aee, ub, wb);
            let mut picked = None;
            for x in [x1, x2] {
                if let Some(&msk) = t2_lkp.get(&x) {
                    if trans3_pt(ab3, wb, msk) == ub {
                        picked = Some([
                            add_2k(w[0], ((msk & 1) as u128) << b, b + 1),
                            add_2k(w[1], (((msk >> 1) & 1) as u128) << b, b + 1),
                            add_2k(w[2], (((msk >> 2) & 1) as u128) << b, b + 1),
                        ]);
                        break;
                    }
                }
            }
            w = picked?;
        }
        Some(w)
    };

    if depth <= 10 {
        return ph3_base(pt, depth);
    }
    let m = depth / 2;
    let hi_d = depth - m;
    let pt_lo = dbl_n(pt, hi_d);
    let w_lo = pohlig_hellman_3d_rec(u_e, inv_ue, inv_ae, inv_aee, lvl_q, inv_lvl_q, t2_lkp, ab3, pt_lo, m)?;
    let s_lo = eval_3d_ladder_cached(inv_ue, inv_ae, inv_aee, lvl_q, inv_lvl_q, depth, &w_lo);
    let (r1, r2) = theta3_add_pm(inv_aee, pt, s_lo);
    let d1 = dbl_n(r1, hi_d) == *u_e;
    let d2 = dbl_n(r2, hi_d) == *u_e;
    if d1 == d2 {
        return ph3_base(pt, depth);
    }
    let rem = if d1 { r1 } else { r2 };
    let w_hi = pohlig_hellman_3d_rec(u_e, inv_ue, inv_ae, inv_aee, lvl_q, inv_lvl_q, t2_lkp, ab3, rem, hi_d)?;
    let w_plus = [
        add_2k(w_lo[0], w_hi[0] << m, depth),
        add_2k(w_lo[1], w_hi[1] << m, depth),
        add_2k(w_lo[2], w_hi[2] << m, depth),
    ];
    if eval_3d_ladder_cached(inv_ue, inv_ae, inv_aee, lvl_q, inv_lvl_q, depth, &w_plus) == pt {
        return Some(w_plus);
    }
    let w_minus = [
        sub_2k(w_lo[0], w_hi[0] << m, depth),
        sub_2k(w_lo[1], w_hi[1] << m, depth),
        sub_2k(w_lo[2], w_hi[2] << m, depth),
    ];
    if eval_3d_ladder_cached(inv_ue, inv_ae, inv_aee, lvl_q, inv_lvl_q, depth, &w_minus) == pt {
        Some(w_minus)
    } else {
        None
    }
}

/// Recursive `O(k log k)` 6D Pohlig–Hellman in pure `P^7` (recovers `w in (Z/2^k)^6` up to `+-1`).
pub fn pohlig_hellman_6d_rec<F: FieldExt2>(
    ctx: &BasisCtxP7<F>,
    target_pt: [F; 8],
) -> Option<[u128; 6]> {
    fn solve<F: FieldExt2>(ctx: &BasisCtxP7<F>, pt_in: [F; 8], depth: usize) -> Option<[u128; 6]> {
        let pt = norm_p8_checked(pt_in)?;
        let dbl_n = |mut cur: [F; 8], n: usize| -> [F; 8] {
            for _ in 0..n {
                cur = theta3_dbl(&ctx.inv_u, &ctx.inv_a, cur);
            }
            cur
        };
        let ph6_base = |pt0: [F; 8], d: usize| -> Option<[u128; 6]> {
            let mut chain = Vec::with_capacity(d);
            chain.push(pt0);
            for _ in 1..d {
                chain.push(theta3_dbl(&ctx.inv_u, &ctx.inv_a, *chain.last().unwrap()));
            }
            chain.reverse();
            let &m0 = ctx.t2_lookup.get(&chain[0])?;
            let mut w = [0u128; 6];
            for c in 0..6 {
                w[c] = ((m0 >> c) & 1) as u128;
            }
            for b in 1..d {
                let ub = chain[b];
                let wb = eval_6d_ladder_ctx(ctx, b + 1, &w);
                if wb == ub {
                    continue;
                }
                let (x1, x2) = theta3_add_pm(&ctx.inv_a_eps, ub, wb);
                let mut picked = None;
                for x in [x1, x2] {
                    if let Some(&msk) = ctx.t2_lookup.get(&x) {
                        if translate_by_2tor_ctx(ctx, wb, msk as usize) == ub {
                            let mut nw = [0u128; 6];
                            for c in 0..6 {
                                nw[c] = add_2k(w[c], (((msk >> c) & 1) as u128) << b, b + 1);
                            }
                            picked = Some(nw);
                            break;
                        }
                    }
                }
                w = picked?;
            }
            Some(w)
        };

        if depth <= 10 {
            return ph6_base(pt, depth);
        }
        let m = depth / 2;
        let hi_d = depth - m;
        let pt_lo = dbl_n(pt, hi_d);
        let w_lo = solve(ctx, pt_lo, m)?;
        let s_lo = eval_6d_ladder_ctx(ctx, depth, &w_lo);
        let (r1, r2) = theta3_add_pm(&ctx.inv_a_eps, pt, s_lo);
        let d1 = dbl_n(r1, hi_d) == ctx.u;
        let d2 = dbl_n(r2, hi_d) == ctx.u;
        if d1 == d2 {
            return ph6_base(pt, depth);
        }
        let rem = if d1 { r1 } else { r2 };
        let w_hi = solve(ctx, rem, hi_d)?;
        let mut w_plus = [0u128; 6];
        for c in 0..6 {
            w_plus[c] = add_2k(w_lo[c], w_hi[c] << m, depth);
        }
        if eval_6d_ladder_ctx(ctx, depth, &w_plus) == pt {
            return Some(w_plus);
        }
        let mut w_minus = [0u128; 6];
        for c in 0..6 {
            w_minus[c] = sub_2k(w_lo[c], w_hi[c] << m, depth);
        }
        if eval_6d_ladder_ctx(ctx, depth, &w_minus) == pt {
            Some(w_minus)
        } else {
            None
        }
    }
    solve(ctx, target_pt, ctx.k_exp)
}

// ============================================================================
// 4. Zero-Oracle Pure-P^7 Canonical O_7^+-Symplectic Basis Builder
// ============================================================================

#[derive(Clone, Debug, Default)]
pub struct BasisTimingsMs {
    pub walks: f64,
    pub halve: f64,
    pub phi7: f64,
    pub weil: f64,
    pub assemble_6d: f64,
    pub total: f64,
}

/// Complete zero-oracle canonical `O_7^+`-symplectic basis for `A[2^{k_exp}]` in pure `P^7`.
pub struct CanonicalO7Basis<F: FieldExt2> {
    pub u: [F; 8],
    pub ctx_k: BasisCtxP7<F>,
    pub b_to_k: [[u128; 6]; 6],
    pub b_to_k_inv: [[u128; 6]; 6],
    pub m1: [[u128; 3]; 3],
    pub m2: [[u128; 3]; 3],
    pub s_o7: [u128; 3],
    pub timings_ms: BasisTimingsMs,
}

fn prep_u_p7<F: FieldExt2>(
    u_in: [F; 8],
) -> Option<(
    [F; 8],
    [F; 8],
    [F; 8],
    [F; 8],
    [[F; 8]; 8],
    [[Option<F>; 8]; 8],
)> {
    let u = norm_p8_checked(u_in)?;
    if u.iter().any(|x| x.is_zero()) {
        return None;
    }
    let mut u_sq = [F::ZERO; 8];
    for i in 0..8 {
        u_sq[i] = u[i].sqr();
    }
    let a_null = wht8(u_sq);
    if a_null.iter().any(|x| x.is_zero()) {
        return None;
    }
    let inv_u: [F; 8] = F::batch_inv(&u).try_into().ok()?;
    let inv_a: [F; 8] = F::batch_inv(&a_null).try_into().ok()?;
    let mut a_eps = [[F::ZERO; 8]; 8];
    let mut inv_a_eps = [[None; 8]; 8];
    for eps in 0..8 {
        let mut prod = [F::ZERO; 8];
        for x in 0..8 {
            prod[x] = u[x ^ eps].mul(u[x]);
        }
        a_eps[eps] = wht8(prod);
        let nz_vals: Vec<F> = a_eps[eps].iter().copied().filter(|x| !x.is_zero()).collect();
        let nz_invs = F::batch_inv(&nz_vals);
        let mut it = nz_invs.into_iter();
        for chi in 0..8 {
            if !a_eps[eps][chi].is_zero() {
                inv_a_eps[eps][chi] = it.next();
            }
        }
    }
    Some((u, a_null, inv_u, inv_a, a_eps, inv_a_eps))
}

/// Build the 100% deterministic, zero-oracle canonical `O_7^+`-symplectic basis
/// `[P, Phi P, Phi^2 P, Q, Phi Q, Phi^2 Q]` of `A[2^{k_exp}]` purely from `u0 in H_7(F_{p^2})`.
pub fn build_canonical_o7_symplectic_basis_p7<F: FieldExt2>(
    u0: [F; 8],
    k_exp: usize,
    zeta_can: F,
) -> Option<CanonicalO7Basis<F>> {
    let t_total = Instant::now();
    let (u, a_null, inv_u, inv_a, a_eps, inv_a_eps) = prep_u_p7(u0)?;

    // 1. Four deterministic non-backtracking k_exp-step H_7 walks (b0 in {8, 0, 1, 2}, rest 0)
    let t_w0 = Instant::now();
    let build_walk = |b0: usize| -> Option<(Vec<[F; 8]>, Vec<[F; 8]>, Vec<usize>)> {
        let mut us = Vec::with_capacity(k_exp + 1);
        let mut inv_us = Vec::with_capacity(k_exp + 1);
        let mut b9s = Vec::with_capacity(k_exp);
        us.push(u);
        inv_us.push(inv_u);
        for s in 0..k_exp {
            let b9 = if s == 0 { b0 } else { 0 };
            b9s.push(b9);
            let u_nxt = step_h7_first9(us.last().unwrap(), b9)?;
            if u_nxt.iter().any(|x| x.is_zero()) {
                return None;
            }
            let inv_nxt: [F; 8] = F::batch_inv(&u_nxt).try_into().ok()?;
            us.push(u_nxt);
            inv_us.push(inv_nxt);
        }
        Some((us, inv_us, b9s))
    };
    let w8 = build_walk(8)?;
    let w0 = build_walk(0)?;
    let w1 = build_walk(1)?;
    let w2 = build_walk(2)?;
    let ms_walks = t_w0.elapsed().as_secs_f64() * 1000.0;

    // 2. Guided halving directly inside K_0 = ker(W_0) and K_inf = ker(W_8)
    let t_h0 = Instant::now();
    let t2_masks = [8usize, 16, 32, 1, 2, 4];
    let mask_to_ab = |m6: usize| -> usize {
        let mut ab = 0usize;
        for c in 0..6 {
            if ((m6 >> c) & 1) != 0 {
                ab ^= t2_masks[c];
            }
        }
        ab
    };
    let t2_pt = |u_ref: &[F; 8], ab: usize| -> [F; 8] {
        let a_b = ab >> 3;
        let b_b = ab & 7;
        let mut pt = [F::ZERO; 8];
        for c in 0..8 {
            let val = u_ref[c ^ b_b];
            pt[c] = if ((c & a_b).count_ones() & 1) != 0 { val.neg() } else { val };
        }
        norm_p8(pt)
    };
    let trans_2tor = |pt: [F; 8], m6: usize| -> [F; 8] {
        let ab = mask_to_ab(m6);
        let a_b = ab >> 3;
        let b_b = ab & 7;
        let mut out = [F::ZERO; 8];
        for c in 0..8 {
            let val = pt[c ^ b_b];
            out[c] = if ((c & a_b).count_ones() & 1) != 0 { val.neg() } else { val };
        }
        norm_p8(out)
    };

    let step_ker_bits =
        |u_cur: &[F; 8], b9: usize, u_nxt: &[F; 8], inv_unxt: &[F; 8]| -> Option<[[u8; 6]; 3]> {
            let mut bas = [[0u8; 6]; 3];
            let mut nb = 0usize;
            let mut sp = [false; 64];
            sp[0] = true;
            for ab in 1..64usize {
                let pt = t2_pt(u_cur, ab);
                if step_h7_push_fast(&pt, b9, inv_unxt)? == *u_nxt {
                    let v = g3_2tor_bits(u_cur, &pt)?;
                    let vm = (v[0] as usize)
                        | ((v[1] as usize) << 1)
                        | ((v[2] as usize) << 2)
                        | ((v[3] as usize) << 3)
                        | ((v[4] as usize) << 4)
                        | ((v[5] as usize) << 5);
                    if !sp[vm] {
                        bas[nb] = v;
                        nb += 1;
                        let mut new_sp = sp;
                        for x in 0..64 {
                            if sp[x] {
                                new_sp[x ^ vm] = true;
                            }
                        }
                        sp = new_sp;
                        if nb == 3 {
                            return Some(bas);
                        }
                    }
                }
            }
            None
        };

    let build_ker_3d =
        |walk: &(Vec<[F; 8]>, Vec<[F; 8]>, Vec<usize>)| -> Option<Vec<[[F; 8]; 8]>> {
            let (us, inv_us, b9s) = walk;
            let mut ker_sp = [false; 64];
            ker_sp[0] = true;
            let mut k_b = [0usize; 3];
            let mut nk = 0usize;
            for m in 1..64usize {
                if step_h7_push_fast(&t2_pt(&u, mask_to_ab(m)), b9s[0], &inv_us[1])? == us[1]
                    && !ker_sp[m]
                {
                    k_b[nk] = m;
                    nk += 1;
                    let mut nsp = ker_sp;
                    for x in 0..64 {
                        if ker_sp[x] {
                            nsp[x ^ m] = true;
                        }
                    }
                    ker_sp = nsp;
                    if nk == 3 {
                        break;
                    }
                }
            }
            if nk != 3 {
                return None;
            }
            let mut full_sp = ker_sp;
            let mut t_b = [0usize; 3];
            let mut nt = 0usize;
            for m in 1..64usize {
                if !full_sp[m] {
                    t_b[nt] = m;
                    nt += 1;
                    let mut nsp = full_sp;
                    for x in 0..64 {
                        if full_sp[x] {
                            nsp[x ^ m] = true;
                        }
                    }
                    full_sp = nsp;
                    if nt == 3 {
                        break;
                    }
                }
            }
            let l0_bits = step_ker_bits(&us[1], b9s[1], &us[2], &inv_us[2])?;
            let mut inv_frames: Vec<Option<[[u8; 6]; 6]>> = Vec::with_capacity(k_exp);
            inv_frames.push(None);
            let mut cur_t = [
                t2_pt(&u, mask_to_ab(t_b[0])),
                t2_pt(&u, mask_to_ab(t_b[1])),
                t2_pt(&u, mask_to_ab(t_b[2])),
            ];
            for j in 1..k_exp {
                for tp in cur_t.iter_mut() {
                    *tp = step_h7_push_fast(tp, b9s[j - 1], &inv_us[j])?;
                }
                let t_bits = [
                    g3_2tor_bits(&us[j], &cur_t[0])?,
                    g3_2tor_bits(&us[j], &cur_t[1])?,
                    g3_2tor_bits(&us[j], &cur_t[2])?,
                ];
                let cols = [l0_bits[0], l0_bits[1], l0_bits[2], t_bits[0], t_bits[1], t_bits[2]];
                let mut m6 = [[0u8; 6]; 6];
                for r in 0..6 {
                    for c in 0..6 {
                        m6[r][c] = cols[c][r];
                    }
                }
                inv_frames.push(Some(mat6_inv_f2(&m6)?));
            }

            let lift_in_ker = |pt_prev: [F; 8], j: usize| -> Option<[F; 8]> {
                let q = theta3_halve_fast(&u, &a_null, &a_eps, pt_prev)?;
                let r_pt = push_segment(q, &b9s[..j], inv_us)?;
                let rv = g3_2tor_bits(&us[j], &r_pt)?;
                let minv = inv_frames[j].unwrap();
                let mut d_mask = 0usize;
                for s in 0..3 {
                    let mut bit = 0u8;
                    for c in 0..6 {
                        bit ^= minv[3 + s][c] & rv[c];
                    }
                    if bit != 0 {
                        d_mask ^= t_b[s];
                    }
                }
                Some(if d_mask != 0 { trans_2tor(q, d_mask) } else { q })
            };

            let mut s1 = [[F::ZERO; 8]; 8];
            s1[0] = u;
            for m in 1..8usize {
                let m6 = (if (m & 1) != 0 { k_b[0] } else { 0 })
                    ^ (if (m & 2) != 0 { k_b[1] } else { 0 })
                    ^ (if (m & 4) != 0 { k_b[2] } else { 0 });
                s1[m] = t2_pt(&u, mask_to_ab(m6));
            }
            let mut lvl_sums = Vec::with_capacity(k_exp);
            lvl_sums.push(s1);

            let p2 = [
                lift_in_ker(s1[1], 1)?,
                lift_in_ker(s1[2], 1)?,
                lift_in_ker(s1[4], 1)?,
            ];
            let mut s2 = [[F::ZERO; 8]; 8];
            s2[0] = u;
            s2[1] = p2[0];
            s2[2] = p2[1];
            s2[4] = p2[2];
            let (x1, x2) = theta3_add_pm(&inv_a_eps, p2[0], p2[1]);
            s2[3] = if cmp_pt8(&x1, &x2) != Ordering::Greater { x1 } else { x2 };
            let (y1, y2) = theta3_add_pm(&inv_a_eps, p2[0], p2[2]);
            let (s02, d02) = if cmp_pt8(&y1, &y2) != Ordering::Greater { (y1, y2) } else { (y2, y1) };
            s2[5] = s02;
            let (a1, a2) = theta3_add_pm(&inv_a_eps, p2[1], p2[2]);
            let (c1, c2) = theta3_add_pm(&inv_a_eps, s2[3], d02);
            s2[6] = if a1 == c1 || a1 == c2 { a1 } else { a2 };
            let (t1a, t1b) = theta3_add_pm(&inv_a_eps, s2[3], p2[2]);
            let (t2a, t2b) = theta3_add_pm(&inv_a_eps, s2[5], p2[1]);
            s2[7] = if t1a == t2a || t1a == t2b { t1a } else { t1b };
            lvl_sums.push(s2);

            for lvl in 3..=k_exp {
                let prev = *lvl_sums.last().unwrap();
                let p_cur = [
                    lift_in_ker(prev[1], lvl - 1)?,
                    lift_in_ker(prev[2], lvl - 1)?,
                    lift_in_ker(prev[4], lvl - 1)?,
                ];
                let mut s_cur = [[F::ZERO; 8]; 8];
                s_cur[0] = u;
                s_cur[1] = p_cur[0];
                s_cur[2] = p_cur[1];
                s_cur[4] = p_cur[2];
                for m in [3usize, 5, 6, 7] {
                    let c = m.trailing_zeros() as usize;
                    let (xa, xb) = theta3_add_pm(&inv_a_eps, s_cur[m ^ (1 << c)], p_cur[c]);
                    let d1 = theta3_dbl(&inv_u, &inv_a, xa);
                    s_cur[m] = if d1 == prev[m] { xa } else { xb };
                }
                lvl_sums.push(s_cur);
            }
            Some(lvl_sums)
        };

    let k0_sums = build_ker_3d(&w0)?;
    let kinf_sums = build_ker_3d(&w8)?;
    let inv_k0 = precompute_inv_lvl_3(&k0_sums);
    let inv_kinf = precompute_inv_lvl_3(&kinf_sums);
    let ms_halve = t_h0.elapsed().as_secs_f64() * 1000.0;

    // 3. Recover T_1, T_2 along W_1 and W_2 via recursive O(k log k) 3D PH -> M_1, M_2
    let t_p0 = Instant::now();
    let recover_t = |walk: &(Vec<[F; 8]>, Vec<[F; 8]>, Vec<usize>)| -> Option<[[u128; 3]; 3]> {
        let (us, inv_us, b9s) = walk;
        let push_w = |cur: [F; 8]| push_segment(cur, &b9s[..k_exp], inv_us);
        let (u_e, _, inv_ue, inv_ae, _, inv_aee) = prep_u_p7(*us.last().unwrap())?;
        let mut q_bar = [[F::ZERO; 8]; 8];
        q_bar[0] = u_e;
        for m in 1..8 {
            q_bar[m] = push_w(kinf_sums[k_exp - 1][m])?;
        }
        let p_bar = [
            push_w(k0_sums[k_exp - 1][1])?,
            push_w(k0_sums[k_exp - 1][2])?,
            push_w(k0_sums[k_exp - 1][4])?,
        ];
        let p_sbar = [push_w(k0_sums[k_exp - 1][3])?, push_w(k0_sums[k_exp - 1][5])?];

        let mut lvl_q = vec![[[F::ZERO; 8]; 8]; k_exp];
        let mut cur = q_bar;
        for lvl in (0..k_exp).rev() {
            lvl_q[lvl] = cur;
            if lvl > 0 {
                let mut nxt = [[F::ZERO; 8]; 8];
                nxt[0] = u_e;
                double_rows(&cur, &mut nxt, &[1,2,3,4,5,6,7], &inv_ue, &inv_ae)?;
                cur = nxt;
            }
        }
        let inv_lvl_q = precompute_inv_lvl_3(&lvl_q);
        let mut t2_lkp = HashMap::with_capacity(8);
        for (m, &pt) in lvl_q[0].iter().enumerate() {
            t2_lkp.insert(pt, m);
        }
        let mut ab3 = [0usize; 3];
        for c in 0..3 {
            let bits = g3_2tor_bits(&u_e, &lvl_q[0][1 << c])?;
            ab3[c] = ((bits[0] as usize) << 3)
                | ((bits[1] as usize) << 4)
                | ((bits[2] as usize) << 5)
                | (bits[3] as usize)
                | ((bits[4] as usize) << 1)
                | ((bits[5] as usize) << 2);
        }
        let mut cols = [[0u128; 3]; 3];
        for c in 0..3 {
            cols[c] = pohlig_hellman_3d_rec(
                &u_e,
                &inv_ue,
                &inv_ae,
                &inv_aee,
                &lvl_q,
                &inv_lvl_q,
                &t2_lkp,
                &ab3,
                p_bar[c],
                k_exp,
            )?;
        }
        for (idx, j) in [(0usize, 1usize), (1, 2)] {
            let w_p = [
                add_2k(cols[0][0], cols[j][0], k_exp),
                add_2k(cols[0][1], cols[j][1], k_exp),
                add_2k(cols[0][2], cols[j][2], k_exp),
            ];
            if eval_3d_ladder_cached(&inv_ue, &inv_ae, &inv_aee, &lvl_q, &inv_lvl_q, k_exp, &w_p)
                != p_sbar[idx]
            {
                cols[j] = [
                    neg_2k(cols[j][0], k_exp),
                    neg_2k(cols[j][1], k_exp),
                    neg_2k(cols[j][2], k_exp),
                ];
                let w_m = [
                    add_2k(cols[0][0], cols[j][0], k_exp),
                    add_2k(cols[0][1], cols[j][1], k_exp),
                    add_2k(cols[0][2], cols[j][2], k_exp),
                ];
                if eval_3d_ladder_cached(&inv_ue, &inv_ae, &inv_aee, &lvl_q, &inv_lvl_q, k_exp, &w_m)
                    != p_sbar[idx]
                {
                    return None;
                }
            }
        }
        let mut mat = [[0u128; 3]; 3];
        for r in 0..3 {
            for c in 0..3 {
                mat[r][c] = cols[c][r];
            }
        }
        Some(mat)
    };

    let t1 = recover_t(&w1)?;
    let t2 = recover_t(&w2)?;
    let t1_inv = mat3_inv_2k(&t1, k_exp)?;
    let t_op = mat3_mul_2k(&t1_inv, &t2, k_exp);
    let t_op2 = mat3_mul_2k(&t_op, &t_op, k_exp);
    let i3: [[u128; 3]; 3] = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];

    let k0_2bits = [
        g3_2tor_bits(&u, &k0_sums[0][1])?,
        g3_2tor_bits(&u, &k0_sums[0][2])?,
        g3_2tor_bits(&u, &k0_sums[0][4])?,
    ];
    let mut m1_2 = [[0u8; 3]; 3];
    for c in 0..3 {
        let mut img = [0u8; 6];
        for r in 0..6 {
            let mut bit = 0u8;
            for j in 0..6 {
                bit ^= R_CAN_2[r][j] & k0_2bits[c][j];
            }
            img[r] = bit;
        }
        let mut matched = false;
        for msk in 0..8u8 {
            let mut comb = [0u8; 6];
            for r in 0..6 {
                comb[r] = ((msk & 1) & k0_2bits[0][r])
                    ^ (((msk >> 1) & 1) & k0_2bits[1][r])
                    ^ (((msk >> 2) & 1) & k0_2bits[2][r]);
            }
            if comb == img {
                for r in 0..3 {
                    m1_2[r][c] = (msk >> r) & 1;
                }
                matched = true;
                break;
            }
        }
        if !matched {
            return None;
        }
    }
    let mut a012 = None;
    for m in 0..8u128 {
        let (a0, a1, a2) = (m & 1, (m >> 1) & 1, (m >> 2) & 1);
        let mut ok = true;
        for r in 0..3 {
            for c in 0..3 {
                let val = (a0 * i3[r][c] + a1 * t_op[r][c] + a2 * t_op2[r][c]) & 1;
                if val as u8 != m1_2[r][c] {
                    ok = false;
                    break;
                }
            }
            if !ok {
                break;
            }
        }
        if ok {
            a012 = Some((a0, a1, a2));
            break;
        }
    }
    let (a0, a1, a2) = a012?;
    let mut x_mat = [[0u128; 3]; 3];
    for r in 0..3 {
        for c in 0..3 {
            x_mat[r][c] = add_2k(
                add_2k(mul_2k(a0, i3[r][c], k_exp), mul_2k(a1, t_op[r][c], k_exp), k_exp),
                mul_2k(a2, t_op2[r][c], k_exp),
                k_exp,
            );
        }
    }
    for _ in 0..15 {
        let x2 = mat3_mul_2k(&x_mat, &x_mat, k_exp);
        let x3 = mat3_mul_2k(&x2, &x_mat, k_exp);
        let fx = mat3_sub_2k(
            &mat3_add_2k(&x3, &x2, k_exp),
            &mat3_add_2k(&mat3_sc_2k(2, &x_mat, k_exp), &i3, k_exp),
            k_exp,
        );
        if fx.iter().all(|row| row.iter().all(|&v| v == 0)) {
            break;
        }
        let dfx = mat3_sub_2k(
            &mat3_add_2k(&mat3_sc_2k(3, &x2, k_exp), &mat3_sc_2k(2, &x_mat, k_exp), k_exp),
            &mat3_sc_2k(2, &i3, k_exp),
            k_exp,
        );
        let dfx_inv = mat3_inv_2k(&dfx, k_exp)?;
        x_mat = mat3_sub_2k(&x_mat, &mat3_mul_2k(&dfx_inv, &fx, k_exp), k_exp);
    }
    let m1 = x_mat;
    let m2 = mat3_mul_2k(&mat3_mul_2k(&t1, &x_mat, k_exp), &t1_inv, k_exp);
    let ms_phi7 = t_p0.elapsed().as_secs_f64() * 1000.0;

    // 4. Canonical 3-Pairing Lubicz–Robert Weil Normalization Q <- s * Q_raw
    let t_we0 = Instant::now();
    let m1_sq = mat3_mul_2k(&m1, &m1, k_exp);
    let m2_sq = mat3_mul_2k(&m2, &m2, k_exp);
    let mut p_in_k0 = [[0u128; 3]; 3];
    let mut qraw_in_kinf = [[0u128; 3]; 3];
    for r in 0..3 {
        p_in_k0[r] = [if r == 0 { 1 } else { 0 }, m1[r][0], m1_sq[r][0]];
        qraw_in_kinf[r] = [if r == 0 { 1 } else { 0 }, m2[r][0], m2_sq[r][0]];
    }

    let p_pt = k0_sums[k_exp - 1][1];
    let mut qraw_pts = [[F::ZERO; 8]; 3];
    for c in 0..3 {
        let w = [qraw_in_kinf[0][c], qraw_in_kinf[1][c], qraw_in_kinf[2][c]];
        qraw_pts[c] = eval_3d_ladder_cached(&inv_u, &inv_a, &inv_a_eps, &kinf_sums, &inv_kinf, k_exp, &w);
    }
    let (s0_a, s0_b) = theta3_add_pm(&inv_a_eps, p_pt, qraw_pts[0]);
    let pq_raw_0 = if cmp_pt8(&s0_a, &s0_b) != Ordering::Greater { s0_a } else { s0_b };
    let mut pq_pts = [pq_raw_0; 3];
    for r in [1usize, 2] {
        let w_diff = [
            sub_2k(qraw_in_kinf[0][0], qraw_in_kinf[0][r], k_exp),
            sub_2k(qraw_in_kinf[1][0], qraw_in_kinf[1][r], k_exp),
            sub_2k(qraw_in_kinf[2][0], qraw_in_kinf[2][r], k_exp),
        ];
        let q_diff = eval_3d_ladder_cached(&inv_u, &inv_a, &inv_a_eps, &kinf_sums, &inv_kinf, k_exp, &w_diff);
        let (sr_a, sr_b) = theta3_add_pm(&inv_a_eps, p_pt, qraw_pts[r]);
        let (ta1, ta2) = theta3_add_pm(&inv_a_eps, pq_raw_0, sr_a);
        let (tb1, tb2) = theta3_add_pm(&inv_a_eps, pq_raw_0, sr_b);
        let in_a = q_diff == ta1 || q_diff == ta2;
        let in_b = q_diff == tb1 || q_diff == tb2;
        if in_a == in_b {
            return None;
        }
        pq_pts[r] = if in_a { sr_a } else { sr_b };
    }

    let k_pair = k_exp - 1;
    let mut es = [0u128; 3];
    for r in 0..3 {
        let wp = weil_pairing_theta_2pow(&inv_u, &inv_a, k_exp, p_pt, qraw_pts[r], pq_pts[r])?;
        es[r] = dlog_2pow(wp, zeta_can, k_pair)?;
    }
    let e3 = sub_2k(add_2k(es[0], mul_2k(2, es[1], k_pair), k_pair), es[2], k_pair);
    let e4 = sub_2k(add_2k(es[1], mul_2k(2, es[2], k_pair), k_pair), e3, k_pair);
    let hankel = [[es[0], es[1], es[2]], [es[1], es[2], e3], [es[2], e3, e4]];
    let h_inv = mat3_inv_2k(&hankel, k_pair)?;
    let s_o7 = [h_inv[0][0], h_inv[1][0], h_inv[2][0]];
    let q_in_kinf = mat3_mul_2k(&qraw_in_kinf, &o7_mul_mat3(s_o7, k_exp), k_exp);
    let ms_weil = t_we0.elapsed().as_secs_f64() * 1000.0;

    // 5. Assemble complete 6D ctx_K via ONLY 48 top-level add_pm + pure doubling tower!
    let t_a0 = Instant::now();
    let mut s_top = [[F::ZERO; 8]; 64];
    for m0 in 0..8 {
        s_top[m0] = k0_sums[k_exp - 1][m0];
    }
    for m1 in 1..8 {
        s_top[m1 << 3] = kinf_sums[k_exp - 1][m1];
    }
    s_top[1 | 8] = pq_raw_0;
    for m1 in 2..8usize {
        let w_d = [
            sub_2k(1, (m1 & 1) as u128, k_exp),
            neg_2k(((m1 >> 1) & 1) as u128, k_exp),
            neg_2k(((m1 >> 2) & 1) as u128, k_exp),
        ];
        let q_d = eval_3d_ladder_cached(&inv_u, &inv_a, &inv_a_eps, &kinf_sums, &inv_kinf, k_exp, &w_d);
        let (fa, fb) = theta3_add_pm(&inv_a_eps, k0_sums[k_exp - 1][1], kinf_sums[k_exp - 1][m1]);
        let (ta1, ta2) = theta3_add_pm(&inv_a_eps, pq_raw_0, fa);
        let (tb1, tb2) = theta3_add_pm(&inv_a_eps, pq_raw_0, fb);
        let in_a = q_d == ta1 || q_d == ta2;
        let in_b = q_d == tb1 || q_d == tb2;
        if in_a == in_b {
            return None;
        }
        s_top[1 | (m1 << 3)] = if in_a { fa } else { fb };
    }
    let mut p_diffs = [[F::ZERO; 8]; 8];
    for m0 in 2..8usize {
        let w_d = [
            sub_2k(1, (m0 & 1) as u128, k_exp),
            neg_2k(((m0 >> 1) & 1) as u128, k_exp),
            neg_2k(((m0 >> 2) & 1) as u128, k_exp),
        ];
        p_diffs[m0] = eval_3d_ladder_cached(&inv_u, &inv_a, &inv_a_eps, &k0_sums, &inv_k0, k_exp, &w_d);
    }
    for m0 in 2..8usize {
        let p_d = p_diffs[m0];
        for m1 in 1..8usize {
            let ref_pt = s_top[1 | (m1 << 3)];
            let (fa, fb) = theta3_add_pm(&inv_a_eps, k0_sums[k_exp - 1][m0], kinf_sums[k_exp - 1][m1]);
            let (ta1, ta2) = theta3_add_pm(&inv_a_eps, ref_pt, fa);
            let (tb1, tb2) = theta3_add_pm(&inv_a_eps, ref_pt, fb);
            let in_a = p_d == ta1 || p_d == ta2;
            let in_b = p_d == tb1 || p_d == tb2;
            if in_a == in_b {
                return None;
            }
            s_top[m0 | (m1 << 3)] = if in_a { fa } else { fb };
        }
    }

    let mut lvl_sums = vec![[[F::ZERO; 8]; 64]; k_exp];
    lvl_sums[k_exp - 1] = s_top;
    let mixed: [usize; 49] = std::array::from_fn(|i| (1 + i % 7) | ((1 + i / 7) << 3));
    for lvl in (0..(k_exp - 1)).rev() {
        let mut cur_lvl = [[F::ZERO; 8]; 64];
        for m0 in 0..8 {
            cur_lvl[m0] = k0_sums[lvl][m0];
        }
        for m1 in 1..8 {
            cur_lvl[m1 << 3] = kinf_sums[lvl][m1];
        }
        double_rows(&lvl_sums[lvl + 1], &mut cur_lvl, &mixed, &inv_u, &inv_a)?;
        lvl_sums[lvl] = cur_lvl;
    }

    let ctx_k = BasisCtxP7::from_parts(u, a_null, inv_u, inv_a, a_eps, inv_a_eps, lvl_sums, k_exp)?;
    let mut b_to_k = [[0u128; 6]; 6];
    for r in 0..3 {
        for c in 0..3 {
            b_to_k[r][c] = p_in_k0[r][c];
            b_to_k[3 + r][3 + c] = q_in_kinf[r][c];
        }
    }
    let b_to_k_inv = mat6_inv_2k(&b_to_k, k_exp)?;
    let ms_assem = t_a0.elapsed().as_secs_f64() * 1000.0;
    let ms_tot = t_total.elapsed().as_secs_f64() * 1000.0;

    Some(CanonicalO7Basis {
        u,
        ctx_k,
        b_to_k,
        b_to_k_inv,
        m1,
        m2,
        s_o7,
        timings_ms: BasisTimingsMs {
            walks: ms_walks,
            halve: ms_halve,
            phi7: ms_phi7,
            weil: ms_weil,
            assemble_6d: ms_assem,
            total: ms_tot,
        },
    })
}

/// Convert canonical `2x2` `O_7^+` matrix `M_o7` to the `6x6` matrix between `b_pk.ctx_k` and `b_ap.ctx_k`.
pub fn m_o7_to_ctx_k_mat<F: FieldExt2>(
    b_pk: &CanonicalO7Basis<F>,
    b_ap: &CanonicalO7Basis<F>,
    m_o7: &[[u128; 3]; 4],
    k_exp: usize,
) -> [[u128; 6]; 6] {
    let m6_can = expand_o7_2x2_to_mat6(m_o7, k_exp);
    mat6_mul_2k(&mat6_mul_2k(&b_ap.b_to_k, &m6_can, k_exp), &b_pk.b_to_k_inv, k_exp)
}

/// Translate a Track U 6x6 matrix `M_old` (expressed in `old_pk_top6`, `old_ap_top6`) into
/// our canonical `O_7^+`-symplectic bases `(b_pk, b_ap)` via recursive 6D Pohlig–Hellman +
/// mod-16 Kummer sign pinning (exact Rust port of Track Z3 lines 1337–1383).
pub fn translate_track_u_m_to_o7<F: FieldExt2>(
    b_pk: &CanonicalO7Basis<F>,
    b_ap: &CanonicalO7Basis<F>,
    old_pk_top6: &[[F; 8]; 6],
    old_ap_top6: &[[F; 8]; 6],
    m_old: &[[u128; 6]; 6],
    k_exp: usize,
) -> Option<[[u128; 3]; 4]> {
    let mut d_pk_raw = [[0u128; 6]; 6];
    let mut d_ap_raw = [[0u128; 6]; 6];
    for c in 0..6 {
        let col_pk = pohlig_hellman_6d_rec(&b_pk.ctx_k, old_pk_top6[c])?;
        let col_ap = pohlig_hellman_6d_rec(&b_ap.ctx_k, old_ap_top6[c])?;
        for r in 0..6 {
            d_pk_raw[r][c] = col_pk[r];
            d_ap_raw[r][c] = col_ap[r];
        }
    }
    let d_pk_inv = mat6_inv_2k(&d_pk_raw, k_exp)?;
    let a_base = mat6_mul_2k(&b_ap.b_to_k_inv, &d_ap_raw, k_exp);
    let c_base = mat6_mul_2k(&d_pk_inv, &b_pk.b_to_k, k_exp);

    let mut a16 = [[0u128; 6]; 6];
    let mut m16 = [[0u128; 6]; 6];
    let mut c16 = [[0u128; 6]; 6];
    for r in 0..6 {
        for c in 0..6 {
            a16[r][c] = a_base[r][c] & 15;
            m16[r][c] = m_old[r][c] & 15;
            c16[r][c] = c_base[r][c] & 15;
        }
    }
    let mut am16 = Vec::with_capacity(32);
    for sa in 0..32u8 {
        let mut as_mat = [[0u128; 6]; 6];
        for r in 0..6 {
            as_mat[r][0] = a16[r][0];
            for c in 1..6 {
                as_mat[r][c] = if ((sa >> (c - 1)) & 1) != 0 { neg_2k(a16[r][c], 4) } else { a16[r][c] };
            }
        }
        am16.push((sa, mat6_mul_2k(&as_mat, &m16, 4)));
    }
    let mut sc16 = Vec::with_capacity(32);
    for sp in 0..32u8 {
        let mut cs_mat = [[0u128; 6]; 6];
        for c in 0..6 {
            cs_mat[0][c] = c16[0][c];
            for r in 1..6 {
                cs_mat[r][c] = if ((sp >> (r - 1)) & 1) != 0 { neg_2k(c16[r][c], 4) } else { c16[r][c] };
            }
        }
        sc16.push((sp, cs_mat));
    }

    for &(sa, ref am) in &am16 {
        for &(sp, ref sc) in &sc16 {
            let cand16 = mat6_mul_2k(am, sc, 4);
            if is_o7_2x2_mat6(&cand16, 4) {
                let mut a_full = [[0u128; 6]; 6];
                let mut c_full = [[0u128; 6]; 6];
                for r in 0..6 {
                    a_full[r][0] = a_base[r][0];
                    for c in 1..6 {
                        a_full[r][c] = if ((sa >> (c - 1)) & 1) != 0 {
                            neg_2k(a_base[r][c], k_exp)
                        } else {
                            a_base[r][c]
                        };
                    }
                }
                for c in 0..6 {
                    c_full[0][c] = c_base[0][c];
                    for r in 1..6 {
                        c_full[r][c] = if ((sp >> (r - 1)) & 1) != 0 {
                            neg_2k(c_base[r][c], k_exp)
                        } else {
                            c_base[r][c]
                        };
                    }
                }
                let m_can = mat6_mul_2k(&mat6_mul_2k(&a_full, m_old, k_exp), &c_full, k_exp);
                if let Some(m_o7) = extract_o7_2x2_from_mat6(&m_can, k_exp) {
                    return Some(m_o7);
                }
            }
        }
    }
    None
}

/// Signer-side projection of 11 pushed torsion points (`6` basis + `5` sums `P_0 + P_j`)
/// into a canonical `O_7^+`-symplectic basis via recursive 6D Pohlig–Hellman.
pub fn recover_pushed_matrix_in_basis<F: FieldExt2>(
    ctx_k: &BasisCtxP7<F>,
    pushed_11: &[[F; 8]; 11],
    k_exp: usize,
) -> Option<[[u128; 6]; 6]> {
    let mut cols = [[0u128; 6]; 6];
    for j in 0..6 {
        cols[j] = pohlig_hellman_6d_rec(ctx_k, pushed_11[j])?;
    }
    for j in 1..6 {
        let sum_target = norm_p8(pushed_11[5 + j]);
        let mut w_plus = [0u128; 6];
        for r in 0..6 {
            w_plus[r] = add_2k(cols[0][r], cols[j][r], k_exp);
        }
        if eval_6d_ladder_ctx(ctx_k, k_exp, &w_plus) != sum_target {
            for r in 0..6 {
                cols[j][r] = neg_2k(cols[j][r], k_exp);
            }
            let mut w_minus = [0u128; 6];
            for r in 0..6 {
                w_minus[r] = add_2k(cols[0][r], cols[j][r], k_exp);
            }
            if eval_6d_ladder_ctx(ctx_k, k_exp, &w_minus) != sum_target {
                return None;
            }
        }
    }
    let mut mat = [[0u128; 6]; 6];
    for r in 0..6 {
        for c in 0..6 {
            mat[r][c] = cols[c][r];
        }
    }
    Some(mat)
}
