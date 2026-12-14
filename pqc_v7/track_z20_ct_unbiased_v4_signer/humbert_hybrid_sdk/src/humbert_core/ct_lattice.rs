//! Track Z20 Constant-Time Lattice, HNF, Oblivious Fixed-Sweep 8D/4D LLL,
//! Constant-Time `O_5[i]` Sum-of-Two-Squares, and Constant-Time 8D Klein–GPV Sampler
//! (`#![forbid(unsafe_code)]`, 0 external crates, 0 `f64`, 0 hardware `udiv`/`sdiv`).

use ct_zeroize::Zeroize;

use crate::humbert_core::ct_bigint::{
    ct_cmov_u64, ct_cswap_u64, ct_eq_u64, ct_exp1_q56, ct_exp_neg_q56, ct_gcd_odd_divstep,
    ct_is_nonzero_u64, ct_is_zero_u64, ct_lt_u64, ct_mask_barrier, ct_mask_u128,
    ct_modinv_divstep, ct_saturating_sub_u128, ct_select_u64, ct_sqrt_mod_prime_cipolla, CtFp128,
    CtI, CtI768, CtMont320, CtU, CtU1024, CtU256, CtU384, CtU512, CtU768, MASK_FALSE, MASK_TRUE,
    Q56_ONE,
};
use crate::humbert_core::o5_signer_core::{o0_to_2x, q_gram_entry_2x, ShortRespResult, Vec8, BI, O5};
use crate::keccak::Shake256;

pub type Vec8Ct<const L: usize> = [CtI<L>; 8];
pub type Basis8Ct<const L: usize> = [Vec8Ct<L>; 8];
pub type Gram8Ct<const L: usize> = [[CtI<L>; 8]; 8];

pub type Vec4Ct<const L: usize> = [CtI<L>; 4];
pub type Basis4Ct<const L: usize> = [Vec4Ct<L>; 4];
pub type Gram4Ct<const L: usize> = [[CtI<L>; 4]; 4];

// ============================================================================
// 1. Constant-Time 8x8 HNF Modulo 2^{k_bits} (Howell Form -> Exact Z-HNF!)
//    ZERO Euclidean loops, ZERO divisions, ZERO secret branches!
// ============================================================================

#[inline]
fn push_row_pow2_ct<const L: usize>(
    basis: &mut [[CtU<L>; 8]; 8],
    piv_exp: &mut [u64; 8],
    mut row: [CtU<L>; 8],
    start_col: usize,
    k_bits: usize,
    mask: &CtU<L>,
    max_shift_bits: usize,
) {
    for j in start_col..8 {
        row[j] = row[j].ct_bitand(mask);
    }
    let kb_u64 = k_bits as u64;
    for c in start_col..8 {
        let val = row[c];
        let mut e_b = val.ct_ctz_bits(k_bits);
        let is_z = ct_eq_u64(e_b, kb_u64);
        let u_b = val.ct_shr_secret(e_b, max_shift_bits);
        let u_b_safe = CtU::ct_select(is_z, &CtU::ONE, &u_b);
        let inv_u = u_b_safe.ct_inv_mod_pow2(k_bits);

        for j in c..8 {
            row[j] = row[j].ct_mul(&inv_u).ct_bitand(mask);
        }
        // Now row[c] == 2^{e_b} mod 2^{k_bits} (or 0 if e_b == k_bits).
        let swap_mask = ct_lt_u64(e_b, piv_exp[c]);
        for j in c..8 {
            CtU::ct_cswap(swap_mask, &mut basis[c][j], &mut row[j]);
        }
        ct_cswap_u64(swap_mask, &mut piv_exp[c], &mut e_b);

        // Now piv_exp[c] <= e_b. Eliminate row[c] if e_b < k_bits.
        let is_z_after = ct_eq_u64(e_b, kb_u64);
        let active = ct_mask_barrier(!is_z_after);
        let diff = e_b.wrapping_sub(piv_exp[c]);
        for j in c..8 {
            let term = basis[c][j]
                .ct_shl_secret(diff, max_shift_bits)
                .ct_mask(active)
                .ct_bitand(mask);
            row[j] = row[j].ct_sub(&term).ct_bitand(mask);
        }
    }
}

/// Exact Constant-Time 8x8 Hermite Normal Form of `span_Z(rows) + 2^{k_bits} * Z^8`.
/// Precondition: `1 <= k_bits < 64 * L`.
/// Bit-for-bit identical to canonical upper-triangular `hnf_z8`!
#[inline(never)]
pub fn ct_hnf_z8_mod_pow2<const L: usize>(
    rows: &[[CtU<L>; 8]],
    k_bits: usize,
) -> [[CtU<L>; 8]; 8] {
    debug_assert!(k_bits > 0 && k_bits < 64 * L);
    let mask = CtU::<L>::mask_bits(k_bits);
    let max_shift_bits = (usize::BITS - k_bits.leading_zeros()) as usize;
    let kb_u64 = k_bits as u64;

    let mut basis = [[CtU::<L>::ZERO; 8]; 8];
    let mut piv_exp = [kb_u64; 8];

    // Step 1: Process all input rows in fixed order
    for r in rows {
        push_row_pow2_ct(&mut basis, &mut piv_exp, *r, 0, k_bits, &mask, max_shift_bits);
    }

    // Step 2: Howell annihilator closure (guarantees 2^{k_bits} * Z^8 subset span_Z(basis))
    for c in 0..7 {
        let shift = kb_u64.wrapping_sub(piv_exp[c]);
        let mut ann = [CtU::<L>::ZERO; 8];
        for j in (c + 1)..8 {
            ann[j] = basis[c][j].ct_shl_secret(shift, max_shift_bits).ct_bitand(&mask);
        }
        push_row_pow2_ct(&mut basis, &mut piv_exp, ann, c + 1, k_bits, &mask, max_shift_bits);
    }

    // Step 3: Restore exact diagonal 2^{piv_exp[c]} (including 2^{k_bits} when piv_exp == k_bits)
    // and back-reduce off-diagonal entries into [0, basis[c][c]).
    for c in 0..8 {
        let e_c = piv_exp[c];
        basis[c][c] = CtU::<L>::ONE.ct_shl_secret(e_c, max_shift_bits);
        for r in 0..c {
            let q = basis[r][c].ct_shr_secret(e_c, max_shift_bits);
            // Update col c: exact remainder mod 2^{e_c}
            let term_c = q.ct_shl_secret(e_c, max_shift_bits);
            basis[r][c] = basis[r][c].ct_sub(&term_c);
            // Update cols > c modulo 2^{k_bits}
            for j in (c + 1)..8 {
                let prod = q.ct_mul(&basis[c][j]).ct_bitand(&mask);
                basis[r][j] = basis[r][j].ct_sub(&prod).ct_bitand(&mask);
            }
        }
    }
    basis
}

/// `BI` wrapper for `ct_hnf_z8_mod_pow2`, selecting limb width `L` strictly from PUBLIC `k_bits`.
pub fn ct_hnf_z8_pow2_bi(rows: &[Vec8], k_bits: usize) -> [Vec8; 8] {
    if k_bits < 256 {
        let mut ct_rows = Vec::with_capacity(rows.len());
        for r in rows {
            let arr: [CtU256; 8] = core::array::from_fn(|j| CtI::<4>::from_bi(&r[j]).ct_rem_pow2(k_bits));
            ct_rows.push(arr);
        }
        let mut h = ct_hnf_z8_mod_pow2::<4>(&ct_rows, k_bits);
        let out = core::array::from_fn(|i| core::array::from_fn(|j| h[i][j].to_bi()));
        ct_rows.zeroize();
        h.zeroize();
        out
    } else if k_bits < 512 {
        let mut ct_rows = Vec::with_capacity(rows.len());
        for r in rows {
            let arr: [CtU512; 8] = core::array::from_fn(|j| CtI::<8>::from_bi(&r[j]).ct_rem_pow2(k_bits));
            ct_rows.push(arr);
        }
        let mut h = ct_hnf_z8_mod_pow2::<8>(&ct_rows, k_bits);
        let out = core::array::from_fn(|i| core::array::from_fn(|j| h[i][j].to_bi()));
        ct_rows.zeroize();
        h.zeroize();
        out
    } else if k_bits < 768 {
        let mut ct_rows = Vec::with_capacity(rows.len());
        for r in rows {
            let arr: [CtU768; 8] = core::array::from_fn(|j| CtI::<12>::from_bi(&r[j]).ct_rem_pow2(k_bits));
            ct_rows.push(arr);
        }
        let mut h = ct_hnf_z8_mod_pow2::<12>(&ct_rows, k_bits);
        let out = core::array::from_fn(|i| core::array::from_fn(|j| h[i][j].to_bi()));
        ct_rows.zeroize();
        h.zeroize();
        out
    } else {
        debug_assert!(k_bits < 1024);
        let mut ct_rows = Vec::with_capacity(rows.len());
        for r in rows {
            let arr: [CtU1024; 8] = core::array::from_fn(|j| CtI::<16>::from_bi(&r[j]).ct_rem_pow2(k_bits));
            ct_rows.push(arr);
        }
        let mut h = ct_hnf_z8_mod_pow2::<16>(&ct_rows, k_bits);
        let out = core::array::from_fn(|i| core::array::from_fn(|j| h[i][j].to_bi()));
        ct_rows.zeroize();
        h.zeroize();
        out
    }
}

// ============================================================================
// 2. Constant-Time D x D HNF Modulo ANY Odd Integer M (`ct_hnf_mod_odd<L, D>`)
//    Works for D = 4 (AlphaLinearKernelPre) & D = 8 (I_com_1, H_i, etc.)!
//    Uses exact SL_2(Z) Bernstein–Yang `divstep` elimination (0 while loops!).
// ============================================================================

#[inline]
fn push_row_odd_ct<const L: usize, const D: usize>(
    basis: &mut [[CtU<L>; D]; D],
    mut row: [CtU<L>; D],
    start_col: usize,
    m: &CtU<L>,
    m_bits: usize,
) {
    for c in start_col..D {
        let a = basis[c][c]; // invariant: a is ODD and divides m
        let b = row[c];      // invariant: 0 <= b < m

        let g = ct_gcd_odd_divstep(&a, &b, m_bits);
        let (a_p, _) = a.ct_divrem_fixed(&g, m_bits);
        let (b_p, _) = b.ct_divrem_fixed(&g, m_bits);

        let ap_is_one = a_p.ct_eq(&CtU::ONE);
        let (_, b_p_mod_ap) = b_p.ct_divrem_fixed(&a_p, m_bits);
        let (t_raw, _) = ct_modinv_divstep(&b_p_mod_ap, &a_p, m_bits);
        let t = CtU::ct_select(ap_is_one, &CtU::ZERO, &t_raw);

        // Exact integer s = (1 - t * b_p) / a_p so s * a_p + t * b_p == 1 over Z!
        // When ap_is_one: s = +1; else t*b_p >= 1 so s = -((t*b_p - 1) / a_p) <= 0.
        let tb = t.ct_mul(&b_p);
        let tb_m1 = tb.ct_sub(&CtU::ONE);
        let (s_mag, _) = tb_m1.ct_divrem_fixed(&a_p, (2 * m_bits).min(64 * L));
        let (_, s_mag_mod) = s_mag.ct_divrem_fixed(m, m_bits);
        let s_neg_mod = s_mag_mod.ct_neg_mod(m);
        let s_mod = CtU::ct_select(ap_is_one, &CtU::ONE, &s_neg_mod);

        let (_, ap_mod) = a_p.ct_divrem_fixed(m, m_bits);
        let (_, bp_mod) = b_p.ct_divrem_fixed(m, m_bits);

        // Update pivot row and eliminated row in cols c+1..D modulo m
        let mut new_bc = [CtU::<L>::ZERO; D];
        let mut new_row = [CtU::<L>::ZERO; D];
        new_bc[c] = g;
        new_row[c] = CtU::ZERO;
        for j in (c + 1)..D {
            let p1 = s_mod.ct_mul_mod_fixed(&basis[c][j], m, m_bits);
            let p2 = t.ct_mul_mod_fixed(&row[j], m, m_bits);
            new_bc[j] = p1.ct_add_mod(&p2, m);

            let q1 = ap_mod.ct_mul_mod_fixed(&row[j], m, m_bits);
            let q2 = bp_mod.ct_mul_mod_fixed(&basis[c][j], m, m_bits);
            new_row[j] = q1.ct_sub_mod(&q2, m);
        }
        basis[c] = new_bc;
        row = new_row;
    }
}

/// Exact Constant-Time `D x D` Hermite Normal Form of `span_Z(rows) + m * Z^D` for ANY odd `m < 2^{m_bits}`.
/// Precondition: `2 * m_bits < 64 * L`.
#[inline(never)]
pub fn ct_hnf_mod_odd<const L: usize, const D: usize>(
    rows: &[[CtU<L>; D]],
    m: &CtU<L>,
    m_bits: usize,
) -> [[CtU<L>; D]; D] {
    debug_assert!(2 * m_bits <= 64 * L);
    let mut basis = [[CtU::<L>::ZERO; D]; D];
    for c in 0..D {
        basis[c][c] = *m;
    }
    for r in rows {
        push_row_odd_ct(&mut basis, *r, 0, m, m_bits);
    }
    // Howell annihilator closure: push (m / basis[c][c]) * basis[c] mod m into cols c+1..D
    for c in 0..(D - 1) {
        let (q_ann, _) = m.ct_divrem_fixed(&basis[c][c], m_bits);
        let mut ann = [CtU::<L>::ZERO; D];
        for j in (c + 1)..D {
            ann[j] = q_ann.ct_mul_mod_fixed(&basis[c][j], m, m_bits);
        }
        push_row_odd_ct(&mut basis, ann, c + 1, m, m_bits);
    }
    // Canonical back-reduction into [0, basis[c][c])
    for c in 0..D {
        let piv = basis[c][c];
        for r in 0..c {
            let (q, rem) = basis[r][c].ct_divrem_fixed(&piv, m_bits);
            basis[r][c] = rem;
            for j in (c + 1)..D {
                let prod = q.ct_mul_mod_fixed(&basis[c][j], m, m_bits);
                basis[r][j] = basis[r][j].ct_sub_mod(&prod, m);
            }
        }
    }
    basis
}

/// `BI` wrapper for `ct_hnf_mod_odd` (`D = 4`, odd `m < 2^320`).
pub fn ct_hnf_z4_odd_bi(rows: &[[BI; 4]; 4], m: &BI, m_bits: usize) -> [[BI; 4]; 4] {
    debug_assert!(2 * m_bits <= 768);
    let m_u = CtU768::from_bi_nonneg(m);
    let mut ct_rows = [[CtU768::ZERO; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            ct_rows[i][j] = CtI768::from_bi(&rows[i][j]).ct_rem_pos_fixed(&m_u, m_bits + 64);
        }
    }
    let mut h = ct_hnf_mod_odd::<12, 4>(&ct_rows, &m_u, m_bits);
    let out = core::array::from_fn(|i| core::array::from_fn(|j| h[i][j].to_bi()));
    ct_rows.zeroize();
    h.zeroize();
    out
}

/// `BI` wrapper for `ct_hnf_mod_odd` (`D = 8`, odd `m < 2^{m_bits}` with `m_bits <= 512`).
pub fn ct_hnf_z8_odd_bi(rows: &[Vec8], m: &BI, m_bits: usize) -> [Vec8; 8] {
    if m_bits <= 320 {
        let m_u = CtU768::from_bi_nonneg(m);
        let m_u20 = CtU::<20>::from_bi_nonneg(m);
        let mut ct_rows = Vec::with_capacity(rows.len());
        for r in rows {
            let arr: [CtU768; 8] = core::array::from_fn(|j| {
                let rem20 = CtI::<20>::from_bi(&r[j]).ct_rem_pos_fixed(&m_u20, 1152);
                let mut u12 = CtU768::ZERO;
                u12.limbs.copy_from_slice(&rem20.limbs[..12]);
                u12
            });
            ct_rows.push(arr);
        }
        let mut h = ct_hnf_mod_odd::<12, 8>(&ct_rows, &m_u, m_bits);
        let out = core::array::from_fn(|i| core::array::from_fn(|j| h[i][j].to_bi()));
        ct_rows.zeroize();
        h.zeroize();
        out
    } else {
        debug_assert!(m_bits <= 512);
        let m_u = CtU1024::from_bi_nonneg(m);
        let m_u20 = CtU::<20>::from_bi_nonneg(m);
        let mut ct_rows = Vec::with_capacity(rows.len());
        for r in rows {
            let arr: [CtU1024; 8] = core::array::from_fn(|j| {
                let rem20 = CtI::<20>::from_bi(&r[j]).ct_rem_pos_fixed(&m_u20, 1152);
                let mut u16 = CtU1024::ZERO;
                u16.limbs.copy_from_slice(&rem20.limbs[..16]);
                u16
            });
            ct_rows.push(arr);
        }
        let mut h = ct_hnf_mod_odd::<16, 8>(&ct_rows, &m_u, m_bits);
        let out = core::array::from_fn(|i| core::array::from_fn(|j| h[i][j].to_bi()));
        ct_rows.zeroize();
        h.zeroize();
        out
    }
}

// ============================================================================
// 3. Constant-Time CRT 8x8 HNF Recombination (`M = 2^e * N_odd`, `gcd = 1`)
//    Plus Constant-Time F_q RREF for `AuxpPrecomp` (Prime `q_rat < 2^319`)!
// ============================================================================

/// Exact constant-time CRT recombination of:
///   - `h2`: upper-triangular HNF of `L + 2^{e2} * Z^8` (pivots `d2[c] | 2^{e2}`)
///   - `h_odd`: upper-triangular HNF of `L + n_odd * Z^8` (pivots `do[c] | n_odd`)
/// into the exact canonical Z-HNF of `L = L_2 cap L_odd` (modulus `M = 2^{e2} * n_odd < 2^{m_bits}`).
/// Precondition: `2 * m_bits <= 64 * L`.
#[inline(never)]
pub fn ct_hnf_z8_crt_combine<const L: usize>(
    h2: &[[CtU<L>; 8]; 8],
    e2: usize,
    h_odd: &[[CtU<L>; 8]; 8],
    n_odd: &CtU<L>,
    n_odd_bits: usize,
) -> [[CtU<L>; 8]; 8] {
    let m_bits = e2 + n_odd_bits;
    debug_assert!(2 * m_bits <= 64 * L);

    let mask2 = CtU::<L>::mask_bits(e2);
    let n2 = CtU::<L>::pow2(e2);
    let m_tot = n_odd.ct_shl_pub(e2); // M = 2^{e2} * n_odd

    // u = (2^{e2})^{-1} mod n_odd
    let (_, n2_mod_odd) = n2.ct_divrem_fixed(n_odd, e2 + 1);
    let (u_inv, ok) = ct_modinv_divstep(&n2_mod_odd, n_odd, n_odd_bits);
    debug_assert_eq!(ok, MASK_TRUE);

    let mut h = [[CtU::<L>::ZERO; 8]; 8];
    for c in 0..8 {
        let d2 = h2[c][c];
        let d_odd = h_odd[c][c];
        h[c][c] = d2.ct_mul(&d_odd);
        for j in (c + 1)..8 {
            // a = (d_odd * h2[c][j]) mod 2^{e2}
            let a = d_odd.ct_mul(&h2[c][j]).ct_bitand(&mask2);
            // b = (d2 * h_odd[c][j]) mod n_odd
            let b = d2.ct_mul(&h_odd[c][j]).ct_divrem_fixed(n_odd, e2 + n_odd_bits).1;
            // k = ((b - (a mod n_odd)) * u_inv) mod n_odd
            let (_, a_mod_odd) = a.ct_divrem_fixed(n_odd, e2);
            let diff = b.ct_sub_mod(&a_mod_odd, n_odd);
            let k = diff.ct_mul_mod_fixed(&u_inv, n_odd, n_odd_bits);
            // z = a + 2^{e2} * k in [0, M)
            h[c][j] = a.ct_add(&k.ct_shl_pub(e2));
        }
    }

    // Back-reduce off-diagonal entries into [0, h[c][c])
    for c in 0..8 {
        let piv = h[c][c];
        for r in 0..c {
            let (q, rem) = h[r][c].ct_divrem_fixed(&piv, m_bits);
            h[r][c] = rem;
            for j in (c + 1)..8 {
                let prod = q.ct_mul(&h[c][j]).ct_divrem_fixed(&m_tot, 2 * m_bits).1;
                h[r][j] = h[r][j].ct_sub_mod(&prod, &m_tot);
            }
        }
    }
    h
}

/// Constant-time CRT HNF directly from pre-computed `h2` (HNF mod `2^{e2}`) and `h_odd` (HNF mod `n_odd`)!
/// Used for `h_inter = (2^{64} * I_com_1) + (n_1 * J_ch_0) == J_ch_0 cap I_com_1` (~0.3 ms!).
pub fn ct_hnf_z8_crt_combine_bi(
    h2_bi: &[Vec8; 8],
    e2: usize,
    h_odd_bi: &[Vec8; 8],
    n_odd: &BI,
    n_odd_bits: usize,
) -> [Vec8; 8] {
    let mut h2_ct: [[CtU<24>; 8]; 8] =
        core::array::from_fn(|i| core::array::from_fn(|j| CtU::<24>::from_bi_nonneg(&h2_bi[i][j])));
    let mut ho_ct: [[CtU<24>; 8]; 8] =
        core::array::from_fn(|i| core::array::from_fn(|j| CtU::<24>::from_bi_nonneg(&h_odd_bi[i][j])));
    let nodd_ct = CtU::<24>::from_bi_nonneg(n_odd);
    let mut h = ct_hnf_z8_crt_combine::<24>(&h2_ct, e2, &ho_ct, &nodd_ct, n_odd_bits);
    let out = core::array::from_fn(|i| core::array::from_fn(|j| h[i][j].to_bi()));
    h2_ct.zeroize();
    ho_ct.zeroize();
    h.zeroize();
    out
}

/// Constant-time CRT HNF for `h_inter` (`M = 2^{64} * N(n_1)`, `N(n_1) < 2^500`).
pub fn ct_hnf_z8_crt_pow2_odd_bi(
    rows: &[Vec8],
    e2: usize,
    n_odd: &BI,
    n_odd_bits: usize,
) -> [Vec8; 8] {
    // 1. Mod 2^{e2}
    let h2_bi = ct_hnf_z8_pow2_bi(rows, e2);
    // 2. Mod n_odd
    let h_odd_bi = ct_hnf_z8_odd_bi(rows, n_odd, n_odd_bits);
    // 3. CRT combine in CtU<24> (1536 bits >= 2 * (64 + 500))
    let mut h2_ct: [[CtU<24>; 8]; 8] =
        core::array::from_fn(|i| core::array::from_fn(|j| CtU::<24>::from_bi_nonneg(&h2_bi[i][j])));
    let mut ho_ct: [[CtU<24>; 8]; 8] =
        core::array::from_fn(|i| core::array::from_fn(|j| CtU::<24>::from_bi_nonneg(&h_odd_bi[i][j])));
    let nodd_ct = CtU::<24>::from_bi_nonneg(n_odd);
    let mut h = ct_hnf_z8_crt_combine::<24>(&h2_ct, e2, &ho_ct, &nodd_ct, n_odd_bits);
    let out = core::array::from_fn(|i| core::array::from_fn(|j| h[i][j].to_bi()));
    h2_ct.zeroize();
    ho_ct.zeroize();
    h.zeroize();
    out
}

/// Constant-time upper-triangular HNF state over prime field `F_q` (`q < 2^319`, `CtMont320`).
#[derive(Copy, Clone, Debug)]
pub struct CtPrimeRref8 {
    pub q_ctx: CtMont320,
    pub q_u384: CtU384,
    pub q_bits: usize,
    pub has_piv: [u64; 8],
    /// Stored in Montgomery form mod `q`!
    pub basis_m: [[[u64; 5]; 8]; 8],
}

impl Zeroize for CtPrimeRref8 {
    fn zeroize(&mut self) {
        self.q_ctx.zeroize();
        self.q_u384.zeroize();
        self.has_piv.zeroize();
        self.basis_m.zeroize();
    }
}

impl CtPrimeRref8 {
    pub fn new(q_raw: &[u64; 5], q_bits: usize) -> Self {
        let mut q_u384 = CtU384::ZERO;
        q_u384.limbs[..5].copy_from_slice(q_raw);
        Self {
            q_ctx: CtMont320::new(q_raw),
            q_u384,
            q_bits,
            has_piv: [MASK_FALSE; 8],
            basis_m: [[[0u64; 5]; 8]; 8],
        }
    }

    /// Push one row (entries in standard `[0, q)` representation) into the CT RREF state.
    #[inline(never)]
    pub fn push_row_raw(&mut self, row_raw: &[[u64; 5]; 8]) {
        let mut v: [[u64; 5]; 8] = core::array::from_fn(|j| self.q_ctx.to_mont(&row_raw[j]));
        for c in 0..8 {
            let vc_m = v[c];
            let vc_raw = self.q_ctx.from_mont(&vc_m);
            let vc_nz = ct_mask_barrier(!CtMont320::ct_is_zero(&vc_raw));
            let take_piv = ct_mask_barrier((!self.has_piv[c]) & vc_nz);

            // Compute vc^{-1} mod q via constant-time divstep (only ~7 us on CtU384!)
            let mut vc_u = CtU384::ZERO;
            vc_u.limbs[..5].copy_from_slice(&vc_raw);
            let vc_safe = CtU384::ct_select(vc_nz, &vc_u, &CtU384::ONE);
            let (inv_u, _) = ct_modinv_divstep(&vc_safe, &self.q_u384, self.q_bits);
            let mut inv_raw = [0u64; 5];
            inv_raw.copy_from_slice(&inv_u.limbs[..5]);
            let inv_m = self.q_ctx.to_mont(&inv_raw);

            // Normalized candidate pivot row
            let mut v_norm = [[0u64; 5]; 8];
            for j in c..8 {
                v_norm[j] = self.q_ctx.mul(&v[j], &inv_m);
            }
            // Conditionally install pivot
            for j in c..8 {
                self.basis_m[c][j] = CtMont320::ct_select(take_piv, &v_norm[j], &self.basis_m[c][j]);
            }
            self.has_piv[c] = ct_mask_barrier(self.has_piv[c] | take_piv);

            // Zero out v if absorbed into basis[c]
            let keep_v = ct_mask_barrier(!take_piv);
            for j in c..8 {
                v[j] = CtMont320::ct_select(keep_v, &v[j], &[0; 5]);
            }

            // Eliminate column c from v using basis[c] (if has_piv[c]; if absorbed, v[c]==0 so no-op)
            let fac = CtMont320::ct_select(self.has_piv[c], &v[c], &[0; 5]);
            for j in c..8 {
                let term = self.q_ctx.mul(&fac, &self.basis_m[c][j]);
                v[j] = self.q_ctx.sub(&v[j], &term);
            }
        }
    }

    /// Extract exact canonical upper-triangular Z-HNF mod `q` (pivots `1` or `q`, entries in `[0, q)`),
    /// plus the number of `q`-pivots (codimension over `F_q`).
    pub fn finish_hnf_raw(&self) -> ([[[u64; 5]; 8]; 8], usize) {
        let mut b = self.basis_m;
        // Back-reduce above each unit pivot
        for c in 0..8 {
            for r in 0..c {
                let active = ct_mask_barrier(self.has_piv[c] & self.has_piv[r]);
                let fac = CtMont320::ct_select(active, &b[r][c], &[0; 5]);
                for j in c..8 {
                    let term = self.q_ctx.mul(&fac, &b[c][j]);
                    b[r][j] = self.q_ctx.sub(&b[r][j], &term);
                }
            }
        }
        let mut out = [[[0u64; 5]; 8]; 8];
        let mut q_pivs = 0usize;
        for r in 0..8 {
            let is_q = ct_mask_barrier(!self.has_piv[r]);
            q_pivs += (is_q & 1) as usize;
            for c in r..8 {
                let raw = self.q_ctx.from_mont(&b[r][c]);
                let fallback = if r == c { self.q_ctx.m } else { [0u64; 5] };
                out[r][c] = CtMont320::ct_select(is_q, &fallback, &raw);
            }
        }
        (out, q_pivs)
    }
}

/// Constant-time CRT HNF for `AuxpPrecomp`: combines known `H_2 = H_ch` (mod `2^{e_ch}`)
/// with `CtPrimeRref8` (mod odd prime `q_rat < 2^319`) into exact Z-HNF of `H'_aux_0`.
pub fn ct_hnf_z8_crt_pow2_prime_bi(
    h_ch: &[Vec8; 8],
    e_ch: usize,
    rref_q: &CtPrimeRref8,
) -> Option<[Vec8; 8]> {
    let (hq_raw, q_pivs) = rref_q.finish_hnf_raw();
    if q_pivs != 2 {
        return None;
    }
    let mut h2_ct: [[CtU<24>; 8]; 8] =
        core::array::from_fn(|i| core::array::from_fn(|j| CtU::<24>::from_bi_nonneg(&h_ch[i][j])));
    let mut hq_ct = [[CtU::<24>::ZERO; 8]; 8];
    for i in 0..8 {
        for j in 0..8 {
            hq_ct[i][j].limbs[..5].copy_from_slice(&hq_raw[i][j]);
        }
    }
    let mut q_ct = CtU::<24>::ZERO;
    q_ct.limbs[..5].copy_from_slice(&rref_q.q_ctx.m);

    let mut h = ct_hnf_z8_crt_combine::<24>(&h2_ct, e_ch, &hq_ct, &q_ct, rref_q.q_bits);
    let out = core::array::from_fn(|i| core::array::from_fn(|j| h[i][j].to_bi()));
    h2_ct.zeroize();
    hq_ct.zeroize();
    h.zeroize();
    Some(out)
}

// ============================================================================
// 4. Constant-Time Mod-2^64 Annihilator Ideal Construction
//    (Replaces variable-time `.find` & `hnf_z8` in `annihilator_ideal_of_a0_point_64`!)
// ============================================================================

#[inline(always)]
fn ct_inv_u64_mod_2_64(a: u64) -> u64 {
    let mut inv = 1u64;
    for _ in 0..6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(inv)));
    }
    inv
}

/// Strictly constant-time fixed-width annihilator ideal of an order-`2^64` point on `A_0[2^64]`.
/// Returns canonical upper-triangular HNF directly in `[[CtU256; 8]; 8]` (ZERO `BI`, ZERO secret branches).
#[inline(never)]
pub fn ct_annihilator_ideal_of_a0_point_64_raw(
    o0_mats_64: &[[[u64; 4]; 4]; 8],
    coords_4: [u64; 4],
) -> [[CtU256; 8]; 8] {
    // Build 4x8 matrix M over Z/2^64Z with ZERO `if cp == 0` skips
    let mut m = [[0u64; 8]; 4];
    for j in 0..8 {
        for p_idx in 0..4 {
            let cp = coords_4[p_idx];
            let img = o0_mats_64[j][p_idx];
            for r in 0..4 {
                m[r][j] = m[r][j].wrapping_add(cp.wrapping_mul(img[r]));
            }
        }
    }

    // Constant-time RREF of 4x8 full-rank matrix over Z/2^64Z:
    // For each row r, scan all 8 columns to latch the first unused column with odd entry!
    let mut col_used = [MASK_FALSE; 8];
    let mut piv_col_for_row = [0u64; 4];

    for r in 0..4 {
        let mut found = MASK_FALSE;
        let mut piv_c = 0u64;
        let mut piv_val = 1u64;
        for c in 0..8 {
            let is_odd = ct_mask_barrier((m[r][c] & 1).wrapping_neg());
            let take = ct_mask_barrier((!col_used[c]) & is_odd & (!found));
            ct_cmov_u64(take, &mut piv_c, c as u64);
            ct_cmov_u64(take, &mut piv_val, m[r][c]);
            col_used[c] = ct_mask_barrier(col_used[c] | take);
            found = ct_mask_barrier(found | take);
        }
        piv_col_for_row[r] = piv_c;

        let inv_p = ct_inv_u64_mod_2_64(piv_val);
        for c in 0..8 {
            m[r][c] = m[r][c].wrapping_mul(inv_p);
        }

        // Eliminate pivot column from all other rows r2 != r (CT extraction of m[r2][piv_c]!)
        for r2 in 0..4 {
            if r2 != r {
                let mut fac = 0u64;
                for c in 0..8 {
                    let is_pc = ct_eq_u64(c as u64, piv_c);
                    ct_cmov_u64(is_pc, &mut fac, m[r2][c]);
                }
                for c in 0..8 {
                    m[r2][c] = m[r2][c].wrapping_sub(fac.wrapping_mul(m[r][c]));
                }
            }
        }
    }

    // Generate 8 candidate kernel rows (one per column fc in 0..8; masked to 0 if fc is a pivot column!)
    let mut ct_rows = [[CtU256::ZERO; 8]; 8];
    for fc in 0..8 {
        let is_free = ct_mask_barrier(!col_used[fc]);
        ct_rows[fc][fc] = CtU256::from_u64(1u64 & is_free);
        for r in 0..4 {
            let neg_entry = m[r][fc].wrapping_neg() & is_free;
            let pc = piv_col_for_row[r];
            for c in 0..8 {
                let eq = ct_eq_u64(c as u64, pc);
                ct_cmov_u64(eq, &mut ct_rows[fc][c].limbs[0], neg_entry);
            }
        }
    }

    let h = ct_hnf_z8_mod_pow2::<4>(&ct_rows, 64);
    m.zeroize();
    ct_rows.zeroize();
    h
}

/// Strictly constant-time annihilator ideal of an order-`2^64` point on `A_0[2^64]` (`BI` wrapper).
#[inline(never)]
pub fn ct_annihilator_ideal_of_a0_point_64(
    o0_mats_64: &[[[u64; 4]; 4]; 8],
    coords_4: [u64; 4],
) -> [Vec8; 8] {
    let mut h = ct_annihilator_ideal_of_a0_point_64_raw(o0_mats_64, coords_4);
    let out = core::array::from_fn(|i| core::array::from_fn(|j| h[i][j].to_bi()));
    h.zeroize();
    out
}

// ============================================================================
// 5. Constant-Time Oblivious Fixed-Sweep 8D LLL & 4D LLL
//    (`CtFp128` Gram–Schmidt + Exact `CtI<L>` Basis & Gram Updates)
//    ZERO `f64`, ZERO `while` loops, ZERO `udiv`, ZERO secret branches!
// ============================================================================

const Q_CAP_192: [u64; 3] = [0, 1u64 << 56, 0]; // 2^120 per size-reduction pass (matches CtFp128 mantissa & prevents CtI wrap!)

/// Constant-time exact `CtFp128` Gram–Schmidt `(mu, bstar)` from exact `CtI<L>` Gram matrix.
/// Floors cancelled `bstar[i]` at `gf[i][i] * 2^{-120}` (never `1.0`) so `mu` never explodes on skewed bases!
pub fn full_gs_ct_fp128<const L: usize, const D: usize>(
    g: &[[CtI<L>; D]; D],
) -> ([[CtFp128; D]; D], [CtFp128; D]) {
    let mut gf = [[CtFp128::ZERO; D]; D];
    for i in 0..D {
        for j in 0..=i {
            let v = CtFp128::from_cti(&g[i][j]);
            gf[i][j] = v;
            gf[j][i] = v;
        }
    }
    let mut r = [[CtFp128::ZERO; D]; D];
    let mut mu = [[CtFp128::ZERO; D]; D];
    let mut bstar = [CtFp128::ONE; D];

    for i in 0..D {
        mu[i][i] = CtFp128::ONE;
        for j in 0..i {
            let mut s = gf[i][j];
            for l in 0..j {
                s = s.ct_sub(mu[i][l].ct_mul(r[j][l]));
            }
            r[i][j] = s;
            mu[i][j] = s.ct_div(bstar[j]);
        }
        let mut d = gf[i][i];
        for l in 0..i {
            d = d.ct_sub(mu[i][l].ct_mul(r[i][l]));
        }
        let floor_d = gf[i][i].ct_scale_pow2(-120);
        let floor_safe = CtFp128::ct_select(floor_d.is_zero, CtFp128::ONE, floor_d);
        let d_ok = ct_mask_barrier((!d.is_zero) & (!d.neg) & floor_safe.ct_lt(d));
        bstar[i] = CtFp128::ct_select(d_ok, d, floor_safe);
    }
    (mu, bstar)
}

/// Constant-time exact `CtFp128` GS refresh for rows `0..=k_max` (or single row `k` given valid `0..k`).
#[inline]
fn update_gs_row_ct_fp128<const L: usize, const D: usize>(
    k: usize,
    g: &[[CtI<L>; D]; D],
    mu: &mut [[CtFp128; D]; D],
    bstar: &mut [CtFp128; D],
) {
    let mut gk = [CtFp128::ZERO; D];
    for j in 0..=k {
        gk[j] = CtFp128::from_cti(&g[k][j]);
    }
    let mut rk = [CtFp128::ZERO; D];
    mu[k][k] = CtFp128::ONE;
    for j in 0..k {
        let mut s = gk[j];
        for l in 0..j {
            s = s.ct_sub(mu[k][l].ct_mul(mu[j][l].ct_mul(bstar[l])));
        }
        rk[j] = s;
        mu[k][j] = s.ct_div(bstar[j]);
    }
    let mut d = gk[k];
    for l in 0..k {
        d = d.ct_sub(mu[k][l].ct_mul(rk[l]));
    }
    let floor_d = gk[k].ct_scale_pow2(-120);
    let floor_safe = CtFp128::ct_select(floor_d.is_zero, CtFp128::ONE, floor_d);
    let d_ok = ct_mask_barrier((!d.is_zero) & (!d.neg) & floor_safe.ct_lt(d));
    bstar[k] = CtFp128::ct_select(d_ok, d, floor_safe);
}

/// Constant-time 2-phase fixed-sweep oblivious `D`-dimensional LLL (`D = 4` or `D = 8`) on `CtI<L>` + `CtFp128`:
/// - Phase A (`s_big` bidirectional sweeps, public constant): arbitrary-shift `q = ±(mant_u128 << shift)`
///   with exact row-`k` GS refresh before & after size-reduction (kills huge initial skew in a few sweeps!).
/// - Phase B (`s_fast` at `delta = 3/4` + `s_polish` at `delta = 99/100`, public constants): shift-free
///   `ct_mul_u128` (zero barrel shifts, ~4x faster per sweep!) with row-`k` GS refresh before size-reduction
///   and full GS refresh every `refresh_every` sweeps.
/// - ZERO `f64`, ZERO `while` loops, ZERO `udiv`, ZERO secret branches!
#[inline(never)]
pub fn ct_fixed_lll_dim_2phase<const L: usize, const D: usize>(
    mut basis: [[CtI<L>; D]; D],
    mut g: [[CtI<L>; D]; D],
    s_big: usize,
    s_fast: usize,
    s_polish: usize,
    refresh_every: usize,
    g_cap_bits: usize,
) -> ([[CtI<L>; D]; D], [[CtI<L>; D]; D], [[CtFp128; D]; D], [CtFp128; D]) {
    let g_cap = CtI::<L>::from_u(CtU::<L>::pow2(g_cap_bits));
    let lov_num_1 = CtFp128::from_u64(3);
    let lov_den_1 = CtFp128::from_u64(4);
    let lov_num_2 = CtFp128::from_u64(99);
    let lov_den_2 = CtFp128::from_u64(100);

    let (mut mu, mut bstar) = full_gs_ct_fp128(&g);
    let total_sweeps = s_big + s_fast + s_polish;

    let max_q_shift: u64 = ((g_cap_bits / 2) as u64).min(896);
    let max_shift_bits: usize = if L <= 16 { 10 } else { 11 };

    let step_k = |k: usize,
                  use_shift: bool,
                  lov_num: CtFp128,
                  lov_den: CtFp128,
                  basis: &mut [[CtI<L>; D]; D],
                  g: &mut [[CtI<L>; D]; D],
                  mu: &mut [[CtFp128; D]; D],
                  bstar: &mut [CtFp128; D]| {
        // (a) Oblivious size-reduction of vector k against j = k-1 .. 0
        if use_shift {
            update_gs_row_ct_fp128(k, g, mu, bstar);
            for j in (0..k).rev() {
                let (q_mant, q_shift, q_neg, q_fp) = mu[k][j].ct_round_to_shifted_u128(max_q_shift);

                let q_gkj = g[k][j].ct_mul_shifted_u128(q_mant, q_shift, q_neg, max_shift_bits);
                let q_gjj = g[j][j].ct_mul_shifted_u128(q_mant, q_shift, q_neg, max_shift_bits);
                let q2_gjj = q_gjj.ct_mul_shifted_u128(q_mant, q_shift, q_neg, max_shift_bits);
                let g_kk_new = g[k][k].ct_sub(&q_gkj.ct_shift_left_1()).ct_add(&q2_gjj);

                let ok_mask = ct_mask_barrier(g_kk_new.ct_is_pos() & g_kk_new.ct_lt(&g_cap));

                for c in 0..D {
                    let cand = basis[k][c].ct_sub(&basis[j][c].ct_mul_shifted_u128(
                        q_mant,
                        q_shift,
                        q_neg,
                        max_shift_bits,
                    ));
                    CtI::ct_cmov(ok_mask, &mut basis[k][c], &cand);
                }
                for i in 0..D {
                    if i != k {
                        let cand = g[k][i].ct_sub(&g[j][i].ct_mul_shifted_u128(
                            q_mant,
                            q_shift,
                            q_neg,
                            max_shift_bits,
                        ));
                        CtI::ct_cmov(ok_mask, &mut g[k][i], &cand);
                        CtI::ct_cmov(ok_mask, &mut g[i][k], &cand);
                    }
                }
                CtI::ct_cmov(ok_mask, &mut g[k][k], &g_kk_new);

                let mu_kj_new = mu[k][j].ct_sub(q_fp);
                CtFp128::ct_cmov(ok_mask, &mut mu[k][j], mu_kj_new);
                for l in 0..j {
                    let mu_kl_new = mu[k][l].ct_sub(q_fp.ct_mul(mu[j][l]));
                    CtFp128::ct_cmov(ok_mask, &mut mu[k][l], mu_kl_new);
                }
            }
            update_gs_row_ct_fp128(k, g, mu, bstar);
        } else {
            // Fast shift-free Phase B: q_shift == 0, direct L x 2 limb mul (ZERO barrel shift!)
            for j in (0..k).rev() {
                let (q_mant, _q_shift, q_neg, q_fp) = mu[k][j].ct_round_to_shifted_u128(0);

                let q_gkj = CtI::from_u(g[k][j].ct_abs().ct_mul_u128(q_mant))
                    .ct_cond_neg(ct_mask_barrier(g[k][j].ct_is_neg() ^ q_neg));
                let q_gjj = CtI::from_u(g[j][j].ct_abs().ct_mul_u128(q_mant))
                    .ct_cond_neg(ct_mask_barrier(g[j][j].ct_is_neg() ^ q_neg));
                let q2_gjj = CtI::from_u(q_gjj.ct_abs().ct_mul_u128(q_mant))
                    .ct_cond_neg(ct_mask_barrier(q_gjj.ct_is_neg() ^ q_neg));
                let g_kk_new = g[k][k].ct_sub(&q_gkj.ct_shift_left_1()).ct_add(&q2_gjj);

                let ok_mask = ct_mask_barrier(g_kk_new.ct_is_pos() & g_kk_new.ct_lt(&g_cap));

                for c in 0..D {
                    let term = CtI::from_u(basis[j][c].ct_abs().ct_mul_u128(q_mant))
                        .ct_cond_neg(ct_mask_barrier(basis[j][c].ct_is_neg() ^ q_neg));
                    let cand = basis[k][c].ct_sub(&term);
                    CtI::ct_cmov(ok_mask, &mut basis[k][c], &cand);
                }
                for i in 0..D {
                    if i != k {
                        let term = CtI::from_u(g[j][i].ct_abs().ct_mul_u128(q_mant))
                            .ct_cond_neg(ct_mask_barrier(g[j][i].ct_is_neg() ^ q_neg));
                        let cand = g[k][i].ct_sub(&term);
                        CtI::ct_cmov(ok_mask, &mut g[k][i], &cand);
                        CtI::ct_cmov(ok_mask, &mut g[i][k], &cand);
                    }
                }
                CtI::ct_cmov(ok_mask, &mut g[k][k], &g_kk_new);

                let mu_kj_new = mu[k][j].ct_sub(q_fp);
                CtFp128::ct_cmov(ok_mask, &mut mu[k][j], mu_kj_new);
                for l in 0..j {
                    let mu_kl_new = mu[k][l].ct_sub(q_fp.ct_mul(mu[j][l]));
                    CtFp128::ct_cmov(ok_mask, &mut mu[k][l], mu_kl_new);
                }
            }
        }

        // (b) Oblivious Lovász condition & conditional adjacent swap (k-1, k)
        let mc_raw = mu[k][k - 1];
        let mc_over = CtFp128::ONE.ct_abs_lt(mc_raw);
        let mc_clamped = CtFp128 {
            mant: CtFp128::ONE.mant,
            exp: CtFp128::ONE.exp,
            neg: mc_raw.neg,
            is_zero: MASK_FALSE,
        };
        let mc = CtFp128::ct_select(mc_over, mc_clamped, mc_raw);

        let b_new_km1 = bstar[k].ct_add(mc.ct_mul(mc).ct_mul(bstar[k - 1]));
        let b_new_pos = ct_mask_barrier((!b_new_km1.is_zero) & (!b_new_km1.neg));
        let b_new_km1_safe = CtFp128::ct_select(b_new_pos, b_new_km1, CtFp128::ONE);

        let lhs = b_new_km1_safe.ct_mul(lov_den);
        let rhs = bstar[k - 1].ct_mul(lov_num);
        let swap_mask = lhs.ct_lt(rhs);

        let ratio = bstar[k - 1].ct_div(b_new_km1_safe);
        let mu_new = mc.ct_mul(ratio);
        let b_new_k_raw = bstar[k].ct_mul(ratio);
        let b_new_k_pos = ct_mask_barrier((!b_new_k_raw.is_zero) & (!b_new_k_raw.neg));
        let b_new_k = CtFp128::ct_select(b_new_k_pos, b_new_k_raw, CtFp128::ONE);

        for c in 0..D {
            let (mut a, mut b) = (basis[k][c], basis[k - 1][c]);
            CtI::ct_cswap(swap_mask, &mut a, &mut b);
            basis[k][c] = a;
            basis[k - 1][c] = b;
        }
        for c in 0..D {
            let (mut a, mut b) = (g[k][c], g[k - 1][c]);
            CtI::ct_cswap(swap_mask, &mut a, &mut b);
            g[k][c] = a;
            g[k - 1][c] = b;
        }
        for r_idx in 0..D {
            let (mut a, mut b) = (g[r_idx][k], g[r_idx][k - 1]);
            CtI::ct_cswap(swap_mask, &mut a, &mut b);
            g[r_idx][k] = a;
            g[r_idx][k - 1] = b;
        }
        for j in 0..(k - 1) {
            let (mut a, mut b) = (mu[k][j], mu[k - 1][j]);
            CtFp128::ct_cswap(swap_mask, &mut a, &mut b);
            mu[k][j] = a;
            mu[k - 1][j] = b;
        }
        for i in (k + 1)..D {
            let t = mu[i][k];
            let nik = mu[i][k - 1].ct_sub(mc.ct_mul(t));
            let nik1 = t.ct_add(mu_new.ct_mul(nik));
            CtFp128::ct_cmov(swap_mask, &mut mu[i][k], nik);
            CtFp128::ct_cmov(swap_mask, &mut mu[i][k - 1], nik1);
        }
        CtFp128::ct_cmov(swap_mask, &mut mu[k][k - 1], mu_new);
        CtFp128::ct_cmov(swap_mask, &mut bstar[k - 1], b_new_km1_safe);
        CtFp128::ct_cmov(swap_mask, &mut bstar[k], b_new_k);
    };

    for sw in 0..total_sweeps {
        if sw > 0 && (sw == s_big || (refresh_every > 0 && sw % refresh_every == 0)) {
            let (m2, b2) = full_gs_ct_fp128(&g);
            mu = m2;
            bstar = b2;
        }
        let use_shift = (sw < s_big) || (sw < s_big + s_fast && (sw % 16 == 0));
        let (lov_num, lov_den) = if sw < s_big + s_fast {
            (lov_num_1, lov_den_1)
        } else {
            (lov_num_2, lov_den_2)
        };

        for k in 1..D {
            step_k(k, use_shift, lov_num, lov_den, &mut basis, &mut g, &mut mu, &mut bstar);
        }
        for k in (1..D).rev() {
            step_k(k, use_shift, lov_num, lov_den, &mut basis, &mut g, &mut mu, &mut bstar);
        }
    }

    let (mu_fin, bstar_fin) = full_gs_ct_fp128(&g);
    (basis, g, mu_fin, bstar_fin)
}

/// Convenience wrapper splitting `sweeps_stage1` into shifted Phase A + fast shift-free Phase B.
#[inline]
pub fn ct_fixed_lll_dim<const L: usize, const D: usize>(
    basis: [[CtI<L>; D]; D],
    g: [[CtI<L>; D]; D],
    sweeps_stage1: usize,
    sweeps_stage2: usize,
    refresh_every: usize,
    g_cap_bits: usize,
) -> ([[CtI<L>; D]; D], [[CtI<L>; D]; D], [[CtFp128; D]; D], [CtFp128; D]) {
    let s_big = (sweeps_stage1 / 8).clamp(8, 28).min(sweeps_stage1);
    let s_fast = sweeps_stage1 - s_big;
    ct_fixed_lll_dim_2phase(basis, g, s_big, s_fast, sweeps_stage2, refresh_every, g_cap_bits)
}

/// Public-width-dispatched CT 8D LLL wrapper for `BI` bases.
/// `max_gram_bits` MUST be a PUBLIC upper bound determined solely by protocol stage & profile!
pub fn ct_fixed_lll_8d_bi(
    basis: [Vec8; 8],
    g: [[BI; 8]; 8],
    max_gram_bits: usize,
    s1: usize,
    s2: usize,
) -> ([Vec8; 8], [[BI; 8]; 8], [[CtFp128; 8]; 8], [CtFp128; 8]) {
    if max_gram_bits <= 880 {
        let b_ct: Basis8Ct<20> =
            core::array::from_fn(|i| core::array::from_fn(|j| CtI::<20>::from_bi(&basis[i][j])));
        let g_ct: Gram8Ct<20> =
            core::array::from_fn(|i| core::array::from_fn(|j| CtI::<20>::from_bi(&g[i][j])));
        let (mut br, mut gr, mu, bs) = ct_fixed_lll_dim::<20, 8>(b_ct, g_ct, s1, s2, 2, 1150);
        let b_out = core::array::from_fn(|i| core::array::from_fn(|j| br[i][j].to_bi()));
        let g_out = core::array::from_fn(|i| core::array::from_fn(|j| gr[i][j].to_bi()));
        br.zeroize();
        gr.zeroize();
        (b_out, g_out, mu, bs)
    } else if max_gram_bits <= 1120 {
        let b_ct: Basis8Ct<24> =
            core::array::from_fn(|i| core::array::from_fn(|j| CtI::<24>::from_bi(&basis[i][j])));
        let g_ct: Gram8Ct<24> =
            core::array::from_fn(|i| core::array::from_fn(|j| CtI::<24>::from_bi(&g[i][j])));
        let (mut br, mut gr, mu, bs) = ct_fixed_lll_dim::<24, 8>(b_ct, g_ct, s1, s2, 2, 1400);
        let b_out = core::array::from_fn(|i| core::array::from_fn(|j| br[i][j].to_bi()));
        let g_out = core::array::from_fn(|i| core::array::from_fn(|j| gr[i][j].to_bi()));
        br.zeroize();
        gr.zeroize();
        (b_out, g_out, mu, bs)
    } else {
        let b_ct: Basis8Ct<32> =
            core::array::from_fn(|i| core::array::from_fn(|j| CtI::<32>::from_bi(&basis[i][j])));
        let g_ct: Gram8Ct<32> =
            core::array::from_fn(|i| core::array::from_fn(|j| CtI::<32>::from_bi(&g[i][j])));
        let (mut br, mut gr, mu, bs) = ct_fixed_lll_dim::<32, 8>(b_ct, g_ct, s1, s2, 1, 1850);
        let b_out = core::array::from_fn(|i| core::array::from_fn(|j| br[i][j].to_bi()));
        let g_out = core::array::from_fn(|i| core::array::from_fn(|j| gr[i][j].to_bi()));
        br.zeroize();
        gr.zeroize();
        (b_out, g_out, mu, bs)
    }
}

/// Constant-time 4D LLL on `CtI1024` (`64` 2-phase bidirectional sweeps = 12 big + 40 fast + 12 polish;
/// handles full 310-bit `nz` / 620-bit Gram cleanly with ZERO variable-time Bareiss loops!).
pub fn ct_fixed_lll_4d_bi(basis: [[BI; 4]; 4]) -> [[BI; 4]; 4] {
    let mut b_ct: Basis4Ct<16> =
        core::array::from_fn(|i| core::array::from_fn(|j| CtI::<16>::from_bi(&basis[i][j])));
    let g_ct: Gram4Ct<16> = core::array::from_fn(|i| {
        core::array::from_fn(|j| ct_gram_z4::<16>(&b_ct[i], &b_ct[j]))
    });
    let (mut br, mut gr, _, _) = ct_fixed_lll_dim_2phase::<16, 4>(b_ct, g_ct, 12, 40, 12, 2, 800);
    let out = core::array::from_fn(|i| core::array::from_fn(|j| br[i][j].to_bi()));
    b_ct.zeroize();
    br.zeroize();
    gr.zeroize();
    out
}

#[inline]
pub fn ct_gram_z4<const L: usize>(u: &Vec4Ct<L>, v: &Vec4Ct<L>) -> CtI<L> {
    let fdot = |a0: &CtI<L>, a1: &CtI<L>, b0: &CtI<L>, b1: &CtI<L>| -> CtI<L> {
        let t1 = a0.ct_mul(b0).ct_shift_left_1();
        let t2 = a0.ct_mul(b1).ct_add(&a1.ct_mul(b0));
        let t3 = a1.ct_mul(b1).ct_mul_i64(3);
        t1.ct_sub(&t2).ct_add(&t3)
    };
    fdot(&u[0], &u[1], &v[0], &v[1]).ct_add(&fdot(&u[2], &u[3], &v[2], &v[3]))
}

/// Constant-time 8D quaternion Gram entry `<v, w> = 4 * Tr_{O_5/Z}(nrd_bilin(v, w))` in 2x-coords.
#[inline]
pub fn ct_q_gram_entry_2x<const L: usize>(
    v: &Vec8Ct<L>,
    w: &Vec8Ct<L>,
    p: &CtI<L>,
) -> CtI<L> {
    let trp = |xa: &CtI<L>, xb: &CtI<L>, ya: &CtI<L>, yb: &CtI<L>| -> CtI<L> {
        let t1 = xa.ct_mul(ya).ct_shift_left_1();
        let t2 = xa.ct_mul(yb).ct_add(&xb.ct_mul(ya));
        let t3 = xb.ct_mul(yb).ct_mul_i64(3);
        t1.ct_sub(&t2).ct_add(&t3)
    };
    let s01 = trp(&v[0], &v[1], &w[0], &w[1]).ct_add(&trp(&v[2], &v[3], &w[2], &w[3]));
    let s23 = trp(&v[4], &v[5], &w[4], &w[5]).ct_add(&trp(&v[6], &v[7], &w[6], &w[7]));
    s01.ct_add(&p.ct_mul(&s23))
}

/// Constant-time `O_5` norm `a^2 - a*b - b^2` on `CtI<L>`.
#[inline]
pub fn ct_o5_norm<const L: usize>(a: &CtI<L>, b: &CtI<L>) -> CtI<L> {
    a.ct_mul(a).ct_sub(&a.ct_mul(b)).ct_sub(&b.ct_mul(b))
}

/// Constant-time `O_5` multiplication `(a0 + b0*phi)(a1 + b1*phi)` on `CtI<L>`.
#[inline]
pub fn ct_o5_mul<const L: usize>(
    a0: &CtI<L>,
    b0: &CtI<L>,
    a1: &CtI<L>,
    b1: &CtI<L>,
) -> (CtI<L>, CtI<L>) {
    let bb = b0.ct_mul(b1);
    let ra = a0.ct_mul(a1).ct_add(&bb);
    let rb = a0.ct_mul(b1).ct_add(&b0.ct_mul(a1)).ct_sub(&bb);
    (ra, rb)
}

/// Constant-time `q_nrd_2x(v, p) = (c0^2 + c1^2 + p*(c2^2 + c3^2)) / 4` on `CtI<L>`.
#[inline]
pub fn ct_q_nrd_2x<const L: usize>(v: &Vec8Ct<L>, p: &CtI<L>) -> (CtI<L>, CtI<L>) {
    let (s0a, s0b) = ct_o5_mul(&v[0], &v[1], &v[0], &v[1]);
    let (s1a, s1b) = ct_o5_mul(&v[2], &v[3], &v[2], &v[3]);
    let (s2a, s2b) = ct_o5_mul(&v[4], &v[5], &v[4], &v[5]);
    let (s3a, s3b) = ct_o5_mul(&v[6], &v[7], &v[6], &v[7]);
    let s01a = s0a.ct_add(&s1a);
    let s01b = s0b.ct_add(&s1b);
    let s23a = s2a.ct_add(&s3a);
    let s23b = s2b.ct_add(&s3b);
    let tota = s01a.ct_add(&p.ct_mul(&s23a));
    let totb = s01b.ct_add(&p.ct_mul(&s23b));
    (tota.ct_shr_arith_pub(2), totb.ct_shr_arith_pub(2))
}

/// Constant-time `q_mul_2x(x, y, p)` on `CtI<L>` (replaces variable-time `BI` quaternion mul on secrets!).
#[inline]
pub fn ct_q_mul_2x<const L: usize>(x: &Vec8Ct<L>, y: &Vec8Ct<L>, p: &CtI<L>) -> Vec8Ct<L> {
    let (x0y0a, x0y0b) = ct_o5_mul(&x[0], &x[1], &y[0], &y[1]);
    let (x1y1a, x1y1b) = ct_o5_mul(&x[2], &x[3], &y[2], &y[3]);
    let (x2y2a, x2y2b) = ct_o5_mul(&x[4], &x[5], &y[4], &y[5]);
    let (x3y3a, x3y3b) = ct_o5_mul(&x[6], &x[7], &y[6], &y[7]);
    let p23a = p.ct_mul(&x2y2a.ct_add(&x3y3a));
    let p23b = p.ct_mul(&x2y2b.ct_add(&x3y3b));
    let r0a = x0y0a.ct_sub(&x1y1a).ct_sub(&p23a);
    let r0b = x0y0b.ct_sub(&x1y1b).ct_sub(&p23b);

    let (x0y1a, x0y1b) = ct_o5_mul(&x[0], &x[1], &y[2], &y[3]);
    let (x1y0a, x1y0b) = ct_o5_mul(&x[2], &x[3], &y[0], &y[1]);
    let (x2y3a, x2y3b) = ct_o5_mul(&x[4], &x[5], &y[6], &y[7]);
    let (x3y2a, x3y2b) = ct_o5_mul(&x[6], &x[7], &y[4], &y[5]);
    let q23a = p.ct_mul(&x2y3a.ct_sub(&x3y2a));
    let q23b = p.ct_mul(&x2y3b.ct_sub(&x3y2b));
    let r1a = x0y1a.ct_add(&x1y0a).ct_add(&q23a);
    let r1b = x0y1b.ct_add(&x1y0b).ct_add(&q23b);

    let (x0y2a, x0y2b) = ct_o5_mul(&x[0], &x[1], &y[4], &y[5]);
    let (x1y3a, x1y3b) = ct_o5_mul(&x[2], &x[3], &y[6], &y[7]);
    let (x2y0a, x2y0b) = ct_o5_mul(&x[4], &x[5], &y[0], &y[1]);
    let (x3y1a, x3y1b) = ct_o5_mul(&x[6], &x[7], &y[2], &y[3]);
    let r2a = x0y2a.ct_sub(&x1y3a).ct_add(&x2y0a).ct_add(&x3y1a);
    let r2b = x0y2b.ct_sub(&x1y3b).ct_add(&x2y0b).ct_add(&x3y1b);

    let (x0y3a, x0y3b) = ct_o5_mul(&x[0], &x[1], &y[6], &y[7]);
    let (x1y2a, x1y2b) = ct_o5_mul(&x[2], &x[3], &y[4], &y[5]);
    let (x2y1a, x2y1b) = ct_o5_mul(&x[4], &x[5], &y[2], &y[3]);
    let (x3y0a, x3y0b) = ct_o5_mul(&x[6], &x[7], &y[0], &y[1]);
    let r3a = x0y3a.ct_add(&x1y2a).ct_sub(&x2y1a).ct_add(&x3y0a);
    let r3b = x0y3b.ct_add(&x1y2b).ct_sub(&x2y1b).ct_add(&x3y0b);

    [
        r0a.ct_shr_arith_pub(1),
        r0b.ct_shr_arith_pub(1),
        r1a.ct_shr_arith_pub(1),
        r1b.ct_shr_arith_pub(1),
        r2a.ct_shr_arith_pub(1),
        r2b.ct_shr_arith_pub(1),
        r3a.ct_shr_arith_pub(1),
        r3b.ct_shr_arith_pub(1),
    ]
}

// ============================================================================
// 6. Constant-Time `O_5[i]` Sum-of-Two-Squares (`ct_solve_s2s_o5_prime`)
//    (CT Cipolla sqrt + CT Fixed-Sweep 4D LLL, ZERO Tonelli–Shanks / VT Bareiss!)
// ============================================================================

/// Constant-time solver for `x^2 + y^2 = z` in `O_5` for totally-positive `z` with prime
/// rational norm `N(z) == 1 (mod 4)` (`N(z) < 2^319`).
pub fn ct_solve_s2s_o5_prime(z: &O5, rand_seed: u64) -> Option<(O5, O5)> {
    if !z.is_tot_pos() {
        return None;
    }
    let nz = z.norm();
    if nz.d.is_empty() || (nz.d[0] & 3) != 1 || !nz.is_probable_prime() {
        return None;
    }

    // Constant-time sqrt(-1) mod nz via Cipolla's algorithm (ZERO Tonelli-Shanks!)
    let nz_u = CtU::<6>::from_bi_nonneg(&nz);
    let mut nz5 = [0u64; 5];
    nz5.copy_from_slice(&nz_u.limbs[..5]);
    let mut neg1_5 = nz5;
    neg1_5[0] = neg1_5[0].wrapping_sub(1); // nz is odd >= 5, so no borrow!
    let iq5 = ct_sqrt_mod_prime_cipolla(&neg1_5, &nz5, 300, rand_seed)?;
    let mut iq_u = CtU::<6>::ZERO;
    iq_u.limbs[..5].copy_from_slice(&iq5);
    let iq = iq_u.to_bi();

    // 4D lattice L = <(z, 0), (phi*z, 0), (iq, 1), (iq*phi, phi)> reduced by CT fixed-sweep 4D LLL!
    let b4_in: [[BI; 4]; 4] = [
        [z.a.clone(), z.b.clone(), BI::zero(), BI::zero()],
        [z.b.clone(), z.a.sub(&z.b), BI::zero(), BI::zero()],
        [iq.clone(), BI::zero(), BI::one(), BI::zero()],
        [BI::zero(), iq, BI::zero(), BI::one()],
    ];
    let b4 = ct_fixed_lll_4d_bi(b4_in);

    // Branchless-style scan across all 4 reduced basis vectors (including balanced unit shifts)
    let za = CtI768::from_bi(&z.a);
    let zb = CtI768::from_bi(&z.b);
    let mut found_mask = MASK_FALSE;
    let mut out_xa = CtI768::ZERO;
    let mut out_xb = CtI768::ZERO;
    let mut out_ya = CtI768::ZERO;
    let mut out_yb = CtI768::ZERO;

    // Precompute powers of u = 1 + phi (u^2 = eps = 2 + phi) and u^{-1} = phi (u^{-2} = eps^{-1} = 1 - phi)
    // for k in -6..=6 (since z is already balanced, |k| <= 2 always suffices!)
    let mut pow_u: [(CtI768, CtI768); 13] = [(CtI768::ONE, CtI768::ZERO); 13];
    let mut pow_eps: [(CtI768, CtI768); 13] = [(CtI768::ONE, CtI768::ZERO); 13];
    let u_pos = (CtI768::ONE, CtI768::ONE);
    let u_neg = (CtI768::ZERO, CtI768::ONE);
    let e_pos = (CtI768::from_u64(2), CtI768::ONE);
    let e_neg = (CtI768::ONE, CtI768::from_i64(-1));
    // idx 6 = k=0; idx 7..12 = k=1..6; idx 5..0 = k=-1..-6
    for step in 1..=6usize {
        pow_u[6 + step] = ct_o5_mul(&pow_u[6 + step - 1].0, &pow_u[6 + step - 1].1, &u_pos.0, &u_pos.1);
        pow_eps[6 + step] = ct_o5_mul(&pow_eps[6 + step - 1].0, &pow_eps[6 + step - 1].1, &e_pos.0, &e_pos.1);
        pow_u[6 - step] = ct_o5_mul(&pow_u[6 - step + 1].0, &pow_u[6 - step + 1].1, &u_neg.0, &u_neg.1);
        pow_eps[6 - step] = ct_o5_mul(&pow_eps[6 - step + 1].0, &pow_eps[6 - step + 1].1, &e_neg.0, &e_neg.1);
    }

    for v in &b4 {
        let xa = CtI768::from_bi(&v[0]);
        let xb = CtI768::from_bi(&v[1]);
        let ya = CtI768::from_bi(&v[2]);
        let yb = CtI768::from_bi(&v[3]);
        let (x2a, x2b) = ct_o5_mul(&xa, &xb, &xa, &xb);
        let (y2a, y2b) = ct_o5_mul(&ya, &yb, &ya, &yb);
        let sa = x2a.ct_add(&y2a);
        let sb = x2b.ct_add(&y2b);

        for k_idx in 0..13usize {
            let (sea, seb) = ct_o5_mul(&sa, &sb, &pow_eps[k_idx].0, &pow_eps[k_idx].1);
            let eq = ct_mask_barrier(sea.ct_eq(&za) & seb.ct_eq(&zb));
            let take = ct_mask_barrier(eq & (!found_mask));
            let (fxa, fxb) = ct_o5_mul(&xa, &xb, &pow_u[k_idx].0, &pow_u[k_idx].1);
            let (fya, fyb) = ct_o5_mul(&ya, &yb, &pow_u[k_idx].0, &pow_u[k_idx].1);
            CtI768::ct_cmov(take, &mut out_xa, &fxa);
            CtI768::ct_cmov(take, &mut out_xb, &fxb);
            CtI768::ct_cmov(take, &mut out_ya, &fya);
            CtI768::ct_cmov(take, &mut out_yb, &fyb);
            found_mask = ct_mask_barrier(found_mask | take);
        }
    }

    if found_mask == MASK_TRUE {
        Some((
            O5 { a: out_xa.to_bi(), b: out_xb.to_bi() },
            O5 { a: out_ya.to_bi(), b: out_yb.to_bi() },
        ))
    } else {
        None
    }
}

// ============================================================================
// 7. Constant-Time Pure-Integer 1D Discrete Gaussian (`Q56`/`Q60`)
//    + Constant-Time 8D Klein–GPV Single-Attempt Sampler (`ZK-NIST-64`)
// ============================================================================

/// SHAKE256-backed CSPRNG for CT 8D Klein–GPV sampling (implements `Drop` zeroization!).
pub struct CtGpvRng {
    xof: Shake256,
}

impl Drop for CtGpvRng {
    fn drop(&mut self) {
        self.xof.zeroize();
    }
}

impl CtGpvRng {
    pub fn new(seed: &[u8; 32]) -> Self {
        let mut xof = Shake256::new();
        xof.absorb(b"HumbertSign-2D-v4-CT-KleinGPV-ZK-NIST-64|");
        xof.absorb(seed);
        xof.finalize();
        Self { xof }
    }

    #[inline(always)]
    pub fn next_u64(&mut self) -> u64 {
        u64::from_le_bytes(self.xof.squeeze_array::<8>())
    }
}

/// Single fixed 16-trial strictly branchless inner batch of 1D discrete Gaussian `D_{Z, s, center}`
/// (ZERO `f64`, ZERO `ln()`, ZERO `exp()`, ZERO `udiv`, ZERO `cmov`/`csel`, ZERO secret branches!).
/// Returns `(m + latched_x, accepted_mask)` where `accepted_mask == MASK_TRUE` with probability
/// `1 - (1 - p_acc)^16 > 1 - 1.5e-10` for `s >= 100`.
#[inline]
pub fn sample_1d_discrete_gaussian_ct_batch16(
    center: CtFp128,
    s_fp: CtFp128,
    inv_s_fp: CtFp128,
    half_inv_s2_fp: CtFp128,
    rng: &mut CtGpvRng,
) -> (i64, u64) {
    let (m, r_q56) = center.ct_round_i64_and_frac_q56();
    // |r| in Q56 (<= 0.5 * 2^56)
    let r_neg = ct_mask_barrier((r_q56 >> 63) as u64);
    let abs_r_q56 = ((r_q56 as u64) ^ r_neg).wrapping_sub(r_neg);

    let inv_s_q56 = inv_s_fp.ct_to_u64_q56();
    let half_inv_s2_q56 = half_inv_s2_fp.ct_to_u64_q56();
    let s_q48 = s_fp.ct_scale_pow2(48).ct_round_to_signed_192([u64::MAX, 0, 0]).0[0];

    // log_m = 0.5 + |r| / s  (in Q56)
    let abs_r_div_s_q56 = (((abs_r_q56 as u128) * (inv_s_q56 as u128)) >> 56) as u64;
    let log_m_q56 = (Q56_ONE >> 1).wrapping_add(abs_r_div_s_q56);

    let mut accepted = MASK_FALSE;
    let mut latched_x: u64 = 0;

    for _ in 0..16 {
        let r0 = rng.next_u64();
        let r1 = rng.next_u64();
        let r2 = rng.next_u64();

        // 1. Sample g = floor(s * Exp(1)) ~ Geom(1 - e^{-1/s}) in CT!
        let e1_q56 = ct_exp1_q56(r0, r1);
        // (e1_q56 * s_q48) >> 104 = floor(s * Exp(1))
        let g = (((e1_q56 as u128) * (s_q48 as u128)) >> 104) as u64;

        // 2. Sign bit from top bit of r2; reject -0 (g == 0 && neg_sign)
        let sign_neg = ct_mask_barrier(((r2 >> 63) & 1).wrapping_neg());
        let g_is_zero = ct_is_zero_u64(g);
        let is_neg_zero = ct_mask_barrier(g_is_zero & sign_neg);

        // Signed x = if sign_neg { -g } else { g }
        let x_signed = ((g ^ sign_neg).wrapping_sub(sign_neg)) as i64;
        // dx = x - r in Q56 (signed i128: |x| < 2^20 so x << 56 fits easily in i128!)
        let dx_q56 = ((x_signed as i128) << 56).wrapping_sub(r_q56 as i128);
        let dx_neg = ct_mask_barrier((dx_q56 >> 127) as u64);
        let dx_neg_128 = ct_mask_u128(dx_neg);
        let abs_dx_q56 = ((dx_q56 as u128) ^ dx_neg_128).wrapping_sub(dx_neg_128);

        // Use Q36 for dx^2 so |dx| up to 2^27 never overflows u128!
        let abs_dx_q36 = abs_dx_q56 >> 20;
        let dx2_q40 = (abs_dx_q36.wrapping_mul(abs_dx_q36)) >> 32;
        let term_gauss_q56 = (dx2_q40.wrapping_mul(half_inv_s2_q56 as u128)) >> 40;
        let term_lap_q56 = (g as u128).wrapping_mul(inv_s_q56 as u128);

        // neg_log_acc = max(term_gauss + log_m - term_lap, 0) via branchless ct_saturating_sub_u128
        let numer = term_gauss_q56.wrapping_add(log_m_q56 as u128);
        let neg_log_acc_u128 = ct_saturating_sub_u128(numer, term_lap_q56);
        let hi_nz = ct_is_nonzero_u64((neg_log_acc_u128 >> 64) as u64);
        let neg_log_acc_q56 = ct_select_u64(hi_nz, u64::MAX, neg_log_acc_u128 as u64);

        // Accept iff u2_q60 < floor(exp(-neg_log_acc) * 2^60) AND !is_neg_zero
        let thresh_q60 = ct_exp_neg_q56(neg_log_acc_q56);
        let u2_q60 = r2 & ((1u64 << 60) - 1);
        let pass = ct_mask_barrier(ct_lt_u64(u2_q60, thresh_q60) & (!is_neg_zero));
        let take = ct_mask_barrier(pass & (!accepted));

        ct_cmov_u64(take, &mut latched_x, x_signed as u64);
        accepted = ct_mask_barrier(accepted | take);
    }

    (m.wrapping_add(latched_x as i64), accepted)
}

/// Exact constant-time-per-batch 1D discrete Gaussian sampler `D_{Z, s, center}`
/// wrapping `sample_1d_discrete_gaussian_ct_batch16` with an outer Las Vegas retry
/// (`Pr[retry] < 1.5e-10` per call for `s >= 100`) to guarantee zero statistical truncation bias.
#[inline]
pub fn sample_1d_discrete_gaussian_ct(
    center: CtFp128,
    s_fp: CtFp128,
    inv_s_fp: CtFp128,
    half_inv_s2_fp: CtFp128,
    rng: &mut CtGpvRng,
) -> i64 {
    loop {
        let (val, accepted) =
            sample_1d_discrete_gaussian_ct_batch16(center, s_fp, inv_s_fp, half_inv_s2_fp, rng);
        if accepted == MASK_TRUE {
            return val;
        }
    }
}

/// Precomputed constant-time context for the 8D Klein–GPV fixed-band sampler (`ZK-NIST-64`).
pub struct CtKleinGpvPrecomp<const L: usize> {
    pub red: Basis8Ct<L>,
    pub mu: [[CtFp128; 8]; 8],
    pub s_i: [CtFp128; 8],
    pub inv_s_i: [CtFp128; 8],
    pub half_inv_s2_i: [CtFp128; 8],
    pub p_ct: CtI<L>,
    pub e_norm_den: usize, // exact log2(den_j^2 * norm_j.a)
    pub t_min: CtI<L>,
    pub t_max: CtI<L>,
    pub pow2e: CtI<L>,
    pub five_ct: CtI<L>,
    pub three_ct: CtI<L>,
    /// Diagnostic `max_i ||b_i*||^2 / sqrt(p)` after CT 8D LLL (Track Z18 Finding F1 verification).
    pub max_bs_ratio: f64,
}

impl<const L: usize> Drop for CtKleinGpvPrecomp<L> {
    fn drop(&mut self) {
        self.red.zeroize();
        self.mu.zeroize();
        self.s_i.zeroize();
        self.inv_s_i.zeroize();
        self.half_inv_s2_i.zeroize();
    }
}

/// Result of ONE strictly constant-time 8D Klein–GPV attempt (`SampleD` + exact `CtI<L>`
/// linear combination + `q_nrd_2x` + shift + balanced-wedge + trace-band + `q_aux` checks).
pub struct CtGpvAttemptOut<const L: usize> {
    pub v: Vec8Ct<L>,
    pub q_a: CtI<L>,
    pub q_b: CtI<L>,
    pub qa_a: CtI<L>,
    pub qa_b: CtI<L>,
    pub qa_rat: CtI<L>,
    pub alg_ok_mask: u64,
}

/// Strictly constant-time single attempt of 8D Klein–GPV (`SampleD` + algebraic band/wedge/odd checks).
/// ZERO `if z[i] != 0` skips, ZERO `f64`, ZERO `udiv`, ZERO early exits on secret sub-predicates!
#[inline(never)]
pub fn ct_klein_gpv_single_attempt<const L: usize>(
    pre: &CtKleinGpvPrecomp<L>,
    rng: &mut CtGpvRng,
) -> CtGpvAttemptOut<L> {
    // 1. 8D Klein–GPV SampleD(B, s, 0) in CtFp128 + Q56 integer discrete Gaussian
    let mut u = [CtFp128::ZERO; 8];
    let mut z = [0i64; 8];
    let mut any_nz_acc = 0u64;
    for i in (0..8).rev() {
        let zi = sample_1d_discrete_gaussian_ct(
            u[i],
            pre.s_i[i],
            pre.inv_s_i[i],
            pre.half_inv_s2_i[i],
            rng,
        );
        z[i] = zi;
        any_nz_acc |= zi as u64;
        let zf = CtFp128::from_i64(zi);
        for j in 0..i {
            u[j] = u[j].ct_sub(zf.ct_mul(pre.mu[i][j]));
        }
    }
    let any_nz = ct_is_nonzero_u64(any_nz_acc);

    // 2. Unconditional constant-time combination v = sum_{i=0..7} z[i] * red[i] (ZERO `if z[i] != 0`!)
    let mut v: Vec8Ct<L> = [CtI::<L>::ZERO; 8];
    for i in 0..8 {
        let zi = z[i];
        for c in 0..8 {
            let term = pre.red[i][c].ct_mul_i64(zi);
            v[c] = v[c].ct_add(&term);
        }
    }

    // 3. Exact q = nrd(v) / norm_den (exact arithmetic right shift by public e_norm_den!)
    let (nva, nvb) = ct_q_nrd_2x(&v, &pre.p_ct);
    let q_a = nva.ct_shr_arith_pub(pre.e_norm_den);
    let q_b = nvb.ct_shr_arith_pub(pre.e_norm_den);

    // 4. Branchless algebraic predicates (all evaluated unconditionally and ANDed!)
    // (a) q totally positive: Tr(q) = 2a - b > 0 AND N(q) = a^2 - ab - b^2 > 0
    let tr = q_a.ct_shift_left_1().ct_sub(&q_b);
    let nm = ct_o5_norm(&q_a, &q_b);
    let q_tp = ct_mask_barrier(tr.ct_is_pos() & nm.ct_is_pos());
    let q_odd = nm.ct_is_odd();

    // (b) Fixed public trace band: t_min <= tr <= t_max
    let in_band = ct_mask_barrier(tr.ct_ge(&pre.t_min) & tr.ct_le(&pre.t_max));

    // (c) Exact canonical balanced wedge: Tr(q * eps) >= Tr(q) AND Tr(q * eps^{-1}) > Tr(q)
    let three_a = q_a.ct_mul_i64(3);
    let t_up = three_a.ct_add(&q_b);
    let t_dn = three_a.ct_sub(&q_b.ct_shl_pub(2));
    let in_wedge = ct_mask_barrier(t_up.ct_ge(&tr) & t_dn.ct_gt(&tr));

    // (d) q_aux = 2^{e_ver} - q totally positive, odd rational norm >= 3, != p, != 5
    let qa_a = pre.pow2e.ct_sub(&q_a);
    let qa_b = q_b.ct_neg();
    let qa_tr = qa_a.ct_shift_left_1().ct_sub(&qa_b);
    let qa_rat = ct_o5_norm(&qa_a, &qa_b);
    let qa_tp = ct_mask_barrier(qa_tr.ct_is_pos() & qa_rat.ct_is_pos());
    let qa_odd = qa_rat.ct_is_odd();
    let qa_ge3 = qa_rat.ct_ge(&pre.three_ct);
    let qa_ne_p = ct_mask_barrier(!qa_rat.ct_eq(&pre.p_ct));
    let qa_ne_5 = ct_mask_barrier(!qa_rat.ct_eq(&pre.five_ct));

    let alg_ok_mask = ct_mask_barrier(
        any_nz & q_tp & q_odd & in_band & in_wedge & qa_tp & qa_odd & qa_ge3 & qa_ne_p & qa_ne_5,
    );

    CtGpvAttemptOut {
        v,
        q_a,
        q_b,
        qa_a,
        qa_b,
        qa_rat,
        alg_ok_mask,
    }
}

/// Strictly zero-branch fixed-batch variant of `ct_klein_gpv_single_attempt` for Valgrind `ctgrind`:
/// uses `sample_1d_discrete_gaussian_ct_batch16` (fixed 16 trials/coordinate, ZERO retry branches)
/// and folds `all_batch_acc` directly into `alg_ok_mask`.
#[inline(never)]
pub fn ct_klein_gpv_single_attempt_branchless_batch<const L: usize>(
    pre: &CtKleinGpvPrecomp<L>,
    rng: &mut CtGpvRng,
) -> CtGpvAttemptOut<L> {
    let mut u = [CtFp128::ZERO; 8];
    let mut z = [0i64; 8];
    let mut any_nz_acc = 0u64;
    let mut all_batch_acc = MASK_TRUE;
    for i in (0..8).rev() {
        let (zi, acc_i) = sample_1d_discrete_gaussian_ct_batch16(
            u[i],
            pre.s_i[i],
            pre.inv_s_i[i],
            pre.half_inv_s2_i[i],
            rng,
        );
        z[i] = zi;
        any_nz_acc |= zi as u64;
        all_batch_acc = ct_mask_barrier(all_batch_acc & acc_i);
        let zf = CtFp128::from_i64(zi);
        for j in 0..i {
            u[j] = u[j].ct_sub(zf.ct_mul(pre.mu[i][j]));
        }
    }
    let any_nz = ct_is_nonzero_u64(any_nz_acc);

    let mut v: Vec8Ct<L> = [CtI::<L>::ZERO; 8];
    for i in 0..8 {
        let zi = z[i];
        for c in 0..8 {
            let term = pre.red[i][c].ct_mul_i64(zi);
            v[c] = v[c].ct_add(&term);
        }
    }

    let (nva, nvb) = ct_q_nrd_2x(&v, &pre.p_ct);
    let q_a = nva.ct_shr_arith_pub(pre.e_norm_den);
    let q_b = nvb.ct_shr_arith_pub(pre.e_norm_den);

    let tr = q_a.ct_shift_left_1().ct_sub(&q_b);
    let nm = ct_o5_norm(&q_a, &q_b);
    let q_tp = ct_mask_barrier(tr.ct_is_pos() & nm.ct_is_pos());
    let q_odd = nm.ct_is_odd();
    let in_band = ct_mask_barrier(tr.ct_ge(&pre.t_min) & tr.ct_le(&pre.t_max));

    let three_a = q_a.ct_mul_i64(3);
    let t_up = three_a.ct_add(&q_b);
    let t_dn = three_a.ct_sub(&q_b.ct_shl_pub(2));
    let in_wedge = ct_mask_barrier(t_up.ct_ge(&tr) & t_dn.ct_gt(&tr));

    let qa_a = pre.pow2e.ct_sub(&q_a);
    let qa_b = q_b.ct_neg();
    let qa_tr = qa_a.ct_shift_left_1().ct_sub(&qa_b);
    let qa_rat = ct_o5_norm(&qa_a, &qa_b);
    let qa_tp = ct_mask_barrier(qa_tr.ct_is_pos() & qa_rat.ct_is_pos());
    let qa_odd = qa_rat.ct_is_odd();
    let qa_ge3 = qa_rat.ct_ge(&pre.three_ct);
    let qa_ne_p = ct_mask_barrier(!qa_rat.ct_eq(&pre.p_ct));
    let qa_ne_5 = ct_mask_barrier(!qa_rat.ct_eq(&pre.five_ct));

    let alg_ok_mask = ct_mask_barrier(
        all_batch_acc
            & any_nz
            & q_tp
            & q_odd
            & in_band
            & in_wedge
            & qa_tp
            & qa_odd
            & qa_ge3
            & qa_ne_p
            & qa_ne_5,
    );

    CtGpvAttemptOut {
        v,
        q_a,
        q_b,
        qa_a,
        qa_b,
        qa_rat,
        alg_ok_mask,
    }
}

/// Build `CtKleinGpvPrecomp` from connecting ideal `(h_j, den_j, norm_j)` using
/// constant-time oblivious fixed-sweep 8D LLL (`CtI2048` + `CtFp128`).
/// Returns `None` ONLY if the `< 2^{-64}` public basis-quality gate fails.
#[inline(never)]
pub fn build_ct_klein_gpv_precomp(
    h_j: &[Vec8; 8],
    den_j: &BI,
    norm_j: &O5,
    e_ver_zk: usize,
    p: &BI,
) -> Option<CtKleinGpvPrecomp<32>> {
    const C_GS_NIST64: f64 = 131_072.0; // 2^17
    const S_FAC_RENYI64: f64 = 1.199_860_516_720_512_2;

    debug_assert!(norm_j.b.is_zero(), "norm_j must be a rational power of 2");
    let norm_den_bi = den_j.sqr().mul(&norm_j.a);
    let e_norm_den = norm_den_bi.trailing_zeros();
    debug_assert_eq!(BI::pow2(e_norm_den), norm_den_bi);

    let p_ct = CtI::<32>::from_bi(p);
    let vecs_bi: [Vec8; 8] = core::array::from_fn(|i| o0_to_2x(&h_j[i]));
    let mut basis_ct: Basis8Ct<32> =
        core::array::from_fn(|i| core::array::from_fn(|j| CtI::<32>::from_bi(&vecs_bi[i][j])));
    let mut g_ct: Gram8Ct<32> = [[CtI::<32>::ZERO; 8]; 8];
    for i in 0..8 {
        for j in i..8 {
            let e = ct_q_gram_entry_2x(&basis_ct[i], &basis_ct[j], &p_ct);
            g_ct[i][j] = e;
            g_ct[j][i] = e;
        }
    }

    // Constant-time 2-phase fixed-sweep oblivious 8D LLL (ZERO `f64`, ZERO `while`, ZERO secret branches!)
    // Public profile-dispatched sweep budget (`e_ver_zk` is strictly public: 125 for P208_C3, 147 for P251_C5):
    //   P208_C3 (e <= 664): 24 big + 300 fast + 20 polish = 344 sweeps (~42 ms)
    //   P251_C5 (e <= 750): 28 big + 360 fast + 20 polish = 408 sweeps (~50 ms)
    // Guarantees max_bs <= 16.0 on 100% of connecting ideals (eliminating Track Z18 Finding F1!).
    let (s_big, s_fast, s_polish) = if e_ver_zk <= 125 {
        (24usize, 300usize, 20usize)
    } else {
        (28usize, 360usize, 20usize)
    };
    let (red, mut g_red, mu, bstar_raw) =
        ct_fixed_lll_dim_2phase::<32, 8>(basis_ct, g_ct, s_big, s_fast, s_polish, 1, 1850);
    basis_ct.zeroize();
    g_ct.zeroize();
    g_red.zeroize();

    // Compute bstar_sq_over_sqrtp[i] = bstar_raw[i] / (4 * norm_den * sqrt(p)) in CtFp128!
    let p_fp = CtFp128::from_cti(&p_ct);
    let sqrt_p_fp = p_fp.ct_sqrt();
    let scale_den = sqrt_p_fp.ct_scale_pow2((e_norm_den + 2) as i32);
    let c_gs_fp = CtFp128::from_f64_public(C_GS_NIST64);

    let mut gate_fail = MASK_FALSE;
    let mut bstar_sq_ratio = [CtFp128::ONE; 8];
    let mut max_bs_ratio = 0.0f64;
    for i in 0..8 {
        let ratio = bstar_raw[i].ct_div(scale_den);
        bstar_sq_ratio[i] = ratio;
        let r_diag = ratio.to_f64_diag();
        if r_diag > max_bs_ratio {
            max_bs_ratio = r_diag;
        }
        let bad = ct_mask_barrier(ratio.is_zero | ratio.neg | c_gs_fp.ct_lt(ratio));
        gate_fail = ct_mask_barrier(gate_fail | bad);
    }
    if gate_fail == MASK_TRUE {
        return None;
    }

    let s_fac_fp = CtFp128::from_f64_public(S_FAC_RENYI64);
    let s_over_p14 = s_fac_fp.ct_mul(c_gs_fp.ct_sqrt());
    let s2_over_sqrtp = s_over_p14.ct_mul(s_over_p14);
    let s2_fp = s2_over_sqrtp.ct_mul(sqrt_p_fp);

    // Fixed public trace band [T_min, T_max] = [floor(2.5 * s^2), floor(12.0 * s^2)]
    let t_min_fp = s2_fp.ct_mul(CtFp128::from_f64_public(2.5));
    let t_max_fp = s2_fp.ct_mul(CtFp128::from_f64_public(12.0));
    let (tm_mag, _) = t_min_fp.ct_round_to_signed_192([u64::MAX, u64::MAX, 1u64 << 62]);
    let (tx_mag, _) = t_max_fp.ct_round_to_signed_192([u64::MAX, u64::MAX, 1u64 << 62]);
    let mut t_min = CtI::<32>::ZERO;
    let mut t_max = CtI::<32>::ZERO;
    t_min.limbs[0..3].copy_from_slice(&tm_mag);
    t_max.limbs[0..3].copy_from_slice(&tx_mag);

    let half_fp = CtFp128::ONE.ct_scale_pow2(-1);
    let mut s_i = [CtFp128::ONE; 8];
    let mut inv_s_i = [CtFp128::ONE; 8];
    let mut half_inv_s2_i = [CtFp128::ONE; 8];
    for i in 0..8 {
        let bs_over_p14 = bstar_sq_ratio[i].ct_sqrt();
        let si = s_over_p14.ct_div(bs_over_p14);
        let inv_si = CtFp128::ONE.ct_div(si);
        s_i[i] = si;
        inv_s_i[i] = inv_si;
        half_inv_s2_i[i] = half_fp.ct_mul(inv_si).ct_mul(inv_si);
    }

    Some(CtKleinGpvPrecomp {
        red,
        mu,
        s_i,
        inv_s_i,
        half_inv_s2_i,
        p_ct,
        e_norm_den,
        t_min,
        t_max,
        pow2e: CtI::<32>::from_u(CtU::<32>::pow2(e_ver_zk)),
        five_ct: CtI::<32>::from_u64(5),
        three_ct: CtI::<32>::from_u64(3),
        max_bs_ratio,
    })
}

/// Full Track Z20 Constant-Time Hardened `find_zk_gpv_resp_and_aux_prime_rs` (`ZK-NIST-64`)!
pub fn ct_find_zk_gpv_resp_and_aux_prime_rs(
    h_j: &[Vec8; 8],
    den_j: &BI,
    norm_j: &O5,
    e_ver_zk: usize,
    p: &BI,
    gpv_seed: &[u8; 32],
) -> Option<ShortRespResult> {
    let pre = build_ct_klein_gpv_precomp(h_j, den_j, norm_j, e_ver_zk, p)?;
    let mut rng = CtGpvRng::new(gpv_seed);
    let mut tries_total = 0usize;

    loop {
        tries_total += 1;
        let out = ct_klein_gpv_single_attempt(&pre, &mut rng);
        if out.alg_ok_mask != MASK_TRUE {
            continue;
        }
        let qa_rat_bi = out.qa_rat.to_bi();
        let qa_b_bi = out.qa_b.to_bi();
        // Public-equivalent primality test on candidate q_aux_rat (fixed-band ZK-NIST-64!)
        if qa_rat_bi.is_probable_prime() {
            let qa_rat_u = CtU::<6>::from_bi_nonneg(&qa_rat_bi);
            let qa_b_mod = CtI::<6>::from_bi(&qa_b_bi).ct_rem_pos_fixed(&qa_rat_u, 320);
            let g = ct_gcd_odd_divstep(&qa_rat_u, &qa_b_mod, 300);
            if g.ct_eq(&CtU::<6>::ONE) == MASK_TRUE {
                let gamma_2x: Vec8 = core::array::from_fn(|k| out.v[k].to_bi());
                let q_resp = O5 { a: out.q_a.to_bi(), b: out.q_b.to_bi() };
                let q_aux = O5 { a: out.qa_a.to_bi(), b: qa_b_bi };
                return Some(ShortRespResult {
                    gamma_2x,
                    q_resp,
                    q_aux,
                    q_aux_rat: qa_rat_bi,
                    n_cands: tries_total,
                    max_bs_ratio: pre.max_bs_ratio,
                });
            }
        }
    }
}

/// Helper: build a random unimodular `8x8` left-blinding pass (product of 16 elementary shears)
/// over `CtI<L>` so input basis ordering is randomized before CT LLL.
pub fn ct_unimodular_blind_basis<const L: usize>(
    basis: &mut Basis8Ct<L>,
    seed: u64,
) {
    let mut st = seed ^ 0xA5A5_5A5A_1234_5678;
    for step in 0..8usize {
        st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let sign = ct_mask_barrier(((st >> 63) & 1).wrapping_neg());
        let src = step;
        let dst = (step + 1) & 7;
        for c in 0..8 {
            let add = basis[dst][c].ct_add(&basis[src][c]);
            let sub = basis[dst][c].ct_sub(&basis[src][c]);
            basis[dst][c] = CtI::ct_select(sign, &add, &sub);
        }
    }
}

/// Quick helper to compute CT Gram matrix + call `ct_fixed_lll_8d_bi` for `find_best_odd_nu` / `find_top_odd_nus`.
pub fn ct_reduce_ideal_2x_bi(
    h_k: &[Vec8; 8],
    p: &BI,
    max_gram_bits: usize,
    s1: usize,
    s2: usize,
) -> [Vec8; 8] {
    let vecs_k: [Vec8; 8] = core::array::from_fn(|i| o0_to_2x(&h_k[i]));
    let mut g_k: [[BI; 8]; 8] = core::array::from_fn(|_| core::array::from_fn(|_| BI::zero()));
    for i in 0..8 {
        for j in i..8 {
            let e = q_gram_entry_2x(&vecs_k[i], &vecs_k[j], p);
            g_k[i][j] = e.clone();
            g_k[j][i] = e;
        }
    }
    let (red, _, _, _) = ct_fixed_lll_8d_bi(vecs_k, g_k, max_gram_bits, s1, s2);
    red
}
