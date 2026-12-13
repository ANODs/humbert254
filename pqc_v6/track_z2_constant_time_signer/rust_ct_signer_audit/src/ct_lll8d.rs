//! Module 4 — Fixed-Sweep Oblivious 8D LLL (`ct_fixed_lll_8d`) on `CtI768`
//! + Real 8D `P208_C3` / `P251_C5` Quaternion Ideal Gram Matrix Generator
//! + Variable-Time Exact Cohen Alg. 2.6.7 8D LLL (`vt_lll_8d`) Baseline.
//!
//! Zero floating-point (`f64`), zero `while` loops, zero dynamic limbs, zero heap allocations
//! inside `ct_fixed_lll_8d`! Every size-reduction guard, quotient clamp, Gram–Schmidt update,
//! and Lovász adjacent-pair swap `(k - 1, k)` executes unconditionally via `ct_cmov` / `ct_cswap`.

use core::cmp::Ordering;

use crate::ct_bigint::{ct_mask_barrier, CtI768, CtU768, VtBigInt};

pub type Vec8Ct = [CtI768; 8];
pub type Basis8Ct = [Vec8Ct; 8];
pub type Gram8Ct = [[CtI768; 8]; 8];

pub type Vec8Vt = [VtBigInt; 8];
pub type Basis8Vt = [Vec8Vt; 8];
pub type Gram8Vt = [[VtBigInt; 8]; 8];

/// Public bit-width passed to `ct_div_round_shifted_256` inside 8D LLL:
/// Covers all `P208_C3` (<= 480b) and `P251_C5` (<= 660b) Gram–Schmidt numerators
/// while keeping every intermediate strictly `< 760` bits inside `CtI768`.
const GS_DIV_BITS: usize = 672;
/// Quotient magnitude cap `2^48` per size-reduction pass: guarantees `q^2 * G[j][j] <= 2^756 < 2^767`!
const Q_CAP_U64: u64 = 1u64 << 48;

// ============================================================================
// 1. Constant-Time Fixed-Sweep Oblivious 8D LLL (`ct_fixed_lll_8d`)
// ============================================================================

/// Compute fixed-point (`F = 256` fractional bits) Gram–Schmidt `(mu, bstar)` directly from
/// exact `CtI768` Gram matrix `g` with zero branches and zero floating-point operations.
fn full_gs_ct(g: &Gram8Ct, mu_cap: &CtU768) -> (Gram8Ct, Vec8Ct) {
    let mut r = [[CtI768::ZERO; 8]; 8];
    let mut mu = [[CtI768::ZERO; 8]; 8];
    let mut bstar = [CtI768::ZERO; 8];

    for i in 0..8 {
        for j in 0..i {
            let mut s = g[i][j];
            for l in 0..j {
                let prod = mu[i][l].ct_mul_trunc_shr_256(&r[j][l]);
                s = s.ct_sub(&prod);
            }
            r[i][j] = s;
            let m = s.ct_div_round_shifted_256(&bstar[j], GS_DIV_BITS);
            mu[i][j] = m.ct_clamp(mu_cap);
        }
        let mut d = g[i][i];
        for l in 0..i {
            let prod = mu[i][l].ct_mul_trunc_shr_256(&r[i][l]);
            d = d.ct_sub(&prod);
        }
        let d_pos = d.ct_is_pos();
        bstar[i] = CtI768::ct_select(d_pos, &d, &CtI768::ONE);
    }
    (mu, bstar)
}

/// Fixed-schedule oblivious 8D LLL on `CtI768` (`[u64; 12]`):
/// - Runs `sweeps_stage1` sweeps at Lovász `delta = 3/4`, followed by `sweeps_stage2` polishing
///   sweeps at Lovász `delta = 99/100` (total fixed sweep count `S = sweeps_stage1 + sweeps_stage2`).
/// - Refreshes fixed-point Gram–Schmidt from the exact `CtI768` Gram matrix every `refresh_every`
///   sweeps to prevent cumulative rounding drift.
/// - **ZERO** data-dependent `while k < 8` backtracking, **ZERO** secret branches, **ZERO** floats!
pub fn ct_fixed_lll_8d(
    mut basis: Basis8Ct,
    mut g: Gram8Ct,
    sweeps_stage1: usize,
    sweeps_stage2: usize,
    refresh_every: usize,
) -> (Basis8Ct, Gram8Ct) {
    let one_fp = CtU768::pow2(256);
    let mu_cap = CtU768::pow2(120 + 256); // 2^376 -> mu * r >> 256 <= 2^750 < 2^767
    let g_cap = CtI768::from_u768(CtU768::pow2(660));

    let (mut mu, mut bstar) = full_gs_ct(&g, &mu_cap);
    let total_sweeps = sweeps_stage1 + sweeps_stage2;

    for sw in 0..total_sweeps {
        if sw > 0 && refresh_every > 0 && sw % refresh_every == 0 {
            let (m2, b2) = full_gs_ct(&g, &mu_cap);
            mu = m2;
            bstar = b2;
        }
        // Public stage schedule (depends ONLY on public loop counter `sw`)
        let (lov_num, lov_den): (i64, i64) = if sw < sweeps_stage1 { (3, 4) } else { (99, 100) };

        for k in 1..8 {
            // (a) Oblivious size-reduction of vector k against j = k-1 .. 0
            for j in (0..k).rev() {
                let q_big = mu[k][j].ct_round_shr_256();
                let q = q_big.ct_clamp_to_i64(Q_CAP_U64);

                // Candidate exact Gram diagonal: g_kk_new = g[k][k] - 2*q*g[k][j] + q*(q*g[j][j])
                // Since |q| <= 2^48 and g <= 2^660, every intermediate is <= 2^756 < 2^767!
                let q_gkj = g[k][j].ct_mul_i64(q);
                let q_gjj = g[j][j].ct_mul_i64(q);
                let q2_gjj = q_gjj.ct_mul_i64(q);
                let g_kk_new = g[k][k].ct_sub(&q_gkj.ct_shift_left_1()).ct_add(&q2_gjj);

                let ok_mask = ct_mask_barrier(g_kk_new.ct_is_pos() & g_kk_new.ct_lt(&g_cap));

                for c in 0..8 {
                    let cand = basis[k][c].ct_sub(&basis[j][c].ct_mul_i64(q));
                    CtI768::ct_cmov(ok_mask, &mut basis[k][c], &cand);
                }
                for i in 0..8 {
                    if i != k {
                        let cand = g[k][i].ct_sub(&g[j][i].ct_mul_i64(q));
                        CtI768::ct_cmov(ok_mask, &mut g[k][i], &cand);
                        CtI768::ct_cmov(ok_mask, &mut g[i][k], &cand);
                    }
                }
                CtI768::ct_cmov(ok_mask, &mut g[k][k], &g_kk_new);

                let q_fp = CtI768::from_i64(q).ct_shift_left_256();
                let mu_kj_new = mu[k][j].ct_sub(&q_fp).ct_clamp(&mu_cap);
                CtI768::ct_cmov(ok_mask, &mut mu[k][j], &mu_kj_new);

                for l in 0..j {
                    let mu_kl_new = mu[k][l].ct_sub(&mu[j][l].ct_mul_i64(q)).ct_clamp(&mu_cap);
                    CtI768::ct_cmov(ok_mask, &mut mu[k][l], &mu_kl_new);
                }
            }

            // (b) Oblivious Lovász condition & conditional incremental swap on adjacent pair (k-1, k)
            let mc = mu[k][k - 1].ct_clamp(&one_fp);
            let m2_s = mc.ct_mul_trunc_shr_256(&mc); // (mc^2) >> 256, scaled by 2^256
            let b_new_km1 = bstar[k].ct_add(&m2_s.ct_mul_trunc_shr_256(&bstar[k - 1]));
            let b_new_km1_safe = CtI768::ct_select(b_new_km1.ct_is_pos(), &b_new_km1, &CtI768::ONE);

            let lhs = b_new_km1.ct_mul_i64(lov_den);
            let rhs = bstar[k - 1].ct_mul_i64(lov_num);
            let swap_mask = lhs.ct_lt(&rhs);

            // Always compute incremental swap parameters (1 CT division per pair, ZERO branches!)
            let ratio = bstar[k - 1]
                .ct_div_round_shifted_256(&b_new_km1_safe, GS_DIV_BITS)
                .ct_clamp(&mu_cap);
            let mu_new = mc.ct_mul_trunc_shr_256(&ratio).ct_clamp(&mu_cap);
            let b_new_k_raw = bstar[k].ct_mul_trunc_shr_256(&ratio);
            let b_new_k = CtI768::ct_select(b_new_k_raw.ct_is_pos(), &b_new_k_raw, &CtI768::ONE);

            // Conditionally swap basis vectors k and k-1
            for c in 0..8 {
                let (mut a, mut b) = (basis[k][c], basis[k - 1][c]);
                CtI768::ct_cswap(swap_mask, &mut a, &mut b);
                basis[k][c] = a;
                basis[k - 1][c] = b;
            }
            // Conditionally swap Gram rows k and k-1, then cols k and k-1 (preserves symmetry!)
            for c in 0..8 {
                let (mut a, mut b) = (g[k][c], g[k - 1][c]);
                CtI768::ct_cswap(swap_mask, &mut a, &mut b);
                g[k][c] = a;
                g[k - 1][c] = b;
            }
            for r_idx in 0..8 {
                let (mut a, mut b) = (g[r_idx][k], g[r_idx][k - 1]);
                CtI768::ct_cswap(swap_mask, &mut a, &mut b);
                g[r_idx][k] = a;
                g[r_idx][k - 1] = b;
            }
            // Conditionally swap mu[k][j] and mu[k-1][j] for j < k-1
            for j in 0..(k - 1) {
                let (mut a, mut b) = (mu[k][j], mu[k - 1][j]);
                CtI768::ct_cswap(swap_mask, &mut a, &mut b);
                mu[k][j] = a;
                mu[k - 1][j] = b;
            }
            // Conditionally update mu[i][k] and mu[i][k-1] for i > k
            for i in (k + 1)..8 {
                let t = mu[i][k];
                let nik = mu[i][k - 1]
                    .ct_sub(&mc.ct_mul_trunc_shr_256(&t))
                    .ct_clamp(&mu_cap);
                let nik1 = t
                    .ct_add(&mu_new.ct_mul_trunc_shr_256(&nik))
                    .ct_clamp(&mu_cap);
                CtI768::ct_cmov(swap_mask, &mut mu[i][k], &nik);
                CtI768::ct_cmov(swap_mask, &mut mu[i][k - 1], &nik1);
            }
            CtI768::ct_cmov(swap_mask, &mut mu[k][k - 1], &mu_new);
            CtI768::ct_cmov(swap_mask, &mut bstar[k - 1], &b_new_km1_safe);
            CtI768::ct_cmov(swap_mask, &mut bstar[k], &b_new_k);
        }
    }

    (basis, g)
}

// ============================================================================
// 2. Variable-Time Exact Integer 8D LLL (Cohen Alg. 2.6.7, Matching `o5_signer_core.rs`)
// ============================================================================

/// Fast Stage-1 floating-point Gram–Schmidt 8D integer LLL (exact replica of
/// `o5_signer_core.rs::fast_fp_lll_8d`, falling back to `vt_lll_8d` if needed).
/// Used as the **honest fast VT baseline** for CT-vs-VT speed overhead and `dudect`!
pub fn vt_fast_fp_lll_8d(mut basis: Basis8Vt, mut g: Gram8Vt) -> (Basis8Vt, VtBigInt, usize) {
    let n = 8usize;
    let to_f64_shifted = |x: &VtBigInt, shift: usize| -> f64 {
        if x.is_zero() {
            return 0.0;
        }
        let w = shift / 64;
        if w >= x.d.len() {
            return 0.0;
        }
        let b = shift % 64;
        let mut acc = 0.0f64;
        for i in (w..x.d.len()).rev() {
            let limb = if b == 0 {
                x.d[i]
            } else {
                let hi = if i + 1 < x.d.len() {
                    x.d[i + 1] << (64 - b)
                } else {
                    0
                };
                (x.d[i] >> b) | hi
            };
            acc = acc * 18446744073709551616.0 + (limb as f64);
        }
        if x.neg { -acc } else { acc }
    };
    let build_gf = |g: &Gram8Vt| -> ([[f64; 8]; 8], usize) {
        let max_bits = (0..n).map(|i| g[i][i].bit_len()).max().unwrap_or(0);
        let shift = if max_bits > 900 { max_bits - 900 } else { 0 };
        let mut gf = [[0.0f64; 8]; 8];
        for i in 0..n {
            for j in 0..=i {
                let v = to_f64_shifted(&g[i][j], shift);
                gf[i][j] = v;
                gf[j][i] = v;
            }
        }
        (gf, shift)
    };
    let update_gs_row =
        |i: usize, gf: &[[f64; 8]; 8], mu: &mut [[f64; 8]; 8], b_star: &mut [f64; 8]| {
            for j in 0..i {
                let mut s = gf[i][j];
                for l in 0..j {
                    s -= mu[i][l] * mu[j][l] * b_star[l];
                }
                mu[i][j] = if b_star[j] > 0.0 { s / b_star[j] } else { 0.0 };
            }
            let mut d = gf[i][i];
            for l in 0..i {
                d -= mu[i][l] * mu[i][l] * b_star[l];
            }
            b_star[i] = d.max(1e-300);
        };
    let (mut gf, mut shift) = build_gf(&g);
    let mut mu = [[0.0f64; 8]; 8];
    let mut b_star = [0.0f64; 8];
    b_star[0] = gf[0][0].max(1e-300);
    let mut k = 1usize;
    let mut iters = 0usize;
    let mut swaps = 0usize;
    while k < n && iters < 4000 {
        iters += 1;
        update_gs_row(k, &gf, &mut mu, &mut b_star);
        let mut changed = false;
        for j in (0..k).rev() {
            let m = mu[k][j];
            if m.is_finite() && m.abs() > 0.501 {
                let q = if m.abs() < 4.5e15 {
                    VtBigInt::from_i64(m.round() as i64)
                } else {
                    let neg = m < 0.0;
                    let am = m.abs();
                    let exp = am.log2().floor() as usize;
                    let mant = (am / 2.0f64.powi(exp as i32 - 50)).round() as u64;
                    let bi = VtBigInt::from_u64(mant).shl(exp - 50);
                    if neg { bi.neg() } else { bi }
                };
                if !q.is_zero() {
                    for c in 0..8 {
                        basis[k][c] = basis[k][c].sub(&q.mul(&basis[j][c]));
                    }
                    let q2 = q.sqr();
                    let g_kk_new = g[k][k]
                        .sub(&q.mul(&g[k][j]).shl(1))
                        .add(&q2.mul(&g[j][j]));
                    for i in 0..n {
                        if i != k {
                            let val = g[k][i].sub(&q.mul(&g[j][i]));
                            g[k][i] = val.clone();
                            g[i][k] = val;
                        }
                    }
                    g[k][k] = g_kk_new;
                    let qf = q.to_f64();
                    mu[k][j] -= qf;
                    for l in 0..j {
                        mu[k][l] -= qf * mu[j][l];
                    }
                    changed = true;
                }
            }
        }
        if changed {
            let k_bits = g[k][k].bit_len();
            if k_bits > shift + 950 || (shift > 0 && k_bits < shift + 200) {
                let res = build_gf(&g);
                gf = res.0;
                shift = res.1;
                b_star[0] = gf[0][0].max(1e-300);
                for i in 1..k {
                    update_gs_row(i, &gf, &mut mu, &mut b_star);
                }
            } else {
                for i in 0..n {
                    let v = to_f64_shifted(&g[k][i], shift);
                    gf[k][i] = v;
                    gf[i][k] = v;
                }
            }
            continue;
        }
        if b_star[k] < (0.75 - mu[k][k - 1] * mu[k][k - 1]) * b_star[k - 1] {
            swaps += 1;
            basis.swap(k, k - 1);
            g.swap(k, k - 1);
            gf.swap(k, k - 1);
            for r in 0..n {
                g[r].swap(k, k - 1);
                gf[r].swap(k, k - 1);
            }
            update_gs_row(k - 1, &gf, &mut mu, &mut b_star);
            k = if k > 1 { k - 1 } else { 1 };
        } else {
            k += 1;
        }
    }
    // Stage 2: Exact Cohen Alg. 2.6.7 certification (runs in ~0.1 ms on the Stage-1 reduced basis!)
    let (b_cert, d1_cert, sw2) = vt_lll_8d(basis, &g);
    (b_cert, d1_cert, swaps + sw2)
}

/// Reference exact integer 8D LLL (`while k < 8` backtracking, dynamic `VtBigInt`),
/// returning `(reduced_basis, shortest_gram_norm_d1, swap_count)`.
pub fn vt_lll_8d(mut basis: Basis8Vt, g: &Gram8Vt) -> (Basis8Vt, VtBigInt, usize) {
    let n = 8usize;
    let mut d: [VtBigInt; 9] = core::array::from_fn(|_| VtBigInt::one());
    let mut lam: [[VtBigInt; 8]; 8] =
        core::array::from_fn(|_| core::array::from_fn(|_| VtBigInt::zero()));
    d[0] = VtBigInt::one();
    for i in 0..n {
        for j in 0..=i {
            let mut u = g[i][j].clone();
            for l in 0..j {
                u = d[l + 1]
                    .mul(&u)
                    .sub(&lam[i][l].mul(&lam[j][l]))
                    .div_exact(&d[l])
                    .expect("exact Bareiss division");
            }
            if j < i {
                lam[i][j] = u;
            } else {
                d[i + 1] = u;
            }
        }
    }
    let mut k = 1usize;
    let mut swaps = 0usize;
    let three = VtBigInt::from_u64(3);
    let four = VtBigInt::from_u64(4);
    while k < n {
        for j in (0..k).rev() {
            if lam[k][j].abs().shl(1).cmp_mag(&d[j + 1]) == Ordering::Greater {
                let q = lam[k][j].div_round(&d[j + 1]);
                if !q.is_zero() {
                    for c in 0..8 {
                        basis[k][c] = basis[k][c].sub(&q.mul(&basis[j][c]));
                    }
                    lam[k][j] = lam[k][j].sub(&q.mul(&d[j + 1]));
                    for i in 0..j {
                        lam[k][i] = lam[k][i].sub(&q.mul(&lam[j][i]));
                    }
                }
            }
        }
        let b_num = d[k + 1].mul(&d[k - 1]).add(&lam[k][k - 1].sqr());
        let lhs = four.mul(&b_num);
        let rhs = three.mul(&d[k].sqr());
        if lhs.cmp_signed(&rhs) == Ordering::Less {
            swaps += 1;
            basis.swap(k, k - 1);
            for j in 0..(k - 1) {
                let tmp = lam[k][j].clone();
                lam[k][j] = lam[k - 1][j].clone();
                lam[k - 1][j] = tmp;
            }
            let lam_kk1 = lam[k][k - 1].clone();
            let b_new = b_num.div_exact(&d[k]).expect("exact swap b_new");
            for i in (k + 1)..n {
                let t = lam[i][k].clone();
                let new_ik = d[k + 1]
                    .mul(&lam[i][k - 1])
                    .sub(&lam_kk1.mul(&t))
                    .div_exact(&d[k])
                    .expect("exact new_ik");
                let new_ik1 = b_new
                    .mul(&t)
                    .add(&lam_kk1.mul(&new_ik))
                    .div_exact(&d[k + 1])
                    .expect("exact new_ik1");
                lam[i][k] = new_ik;
                lam[i][k - 1] = new_ik1;
            }
            d[k] = b_new;
            k = if k > 1 { k - 1 } else { 1 };
        } else {
            k += 1;
        }
    }
    (basis, d[1].clone(), swaps)
}

// ============================================================================
// 3. Real 8D `P208_C3` & `P251_C5` Quaternion Ideal Gram Matrix Generator
//    (Exact `B_p(O_5)` arithmetic matching `o5_signer_core.rs` & `u256.rs`)
// ============================================================================

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
struct U256([u64; 4]);

impl U256 {
    const ZERO: Self = Self([0, 0, 0, 0]);
    const ONE: Self = Self([1, 0, 0, 0]);

    fn mask_bits(k_bits: usize) -> Self {
        if k_bits == 0 {
            return Self::ZERO;
        }
        if k_bits >= 256 {
            return Self([u64::MAX; 4]);
        }
        let mut out = [0u64; 4];
        let full = k_bits / 64;
        let rem = k_bits % 64;
        for i in 0..full {
            out[i] = u64::MAX;
        }
        if rem > 0 {
            out[full] = (1u64 << rem) - 1;
        }
        Self(out)
    }

    fn bitand(self, rhs: Self) -> Self {
        Self([
            self.0[0] & rhs.0[0],
            self.0[1] & rhs.0[1],
            self.0[2] & rhs.0[2],
            self.0[3] & rhs.0[3],
        ])
    }

    fn shr1(self) -> Self {
        Self([
            (self.0[0] >> 1) | (self.0[1] << 63),
            (self.0[1] >> 1) | (self.0[2] << 63),
            (self.0[2] >> 1) | (self.0[3] << 63),
            self.0[3] >> 1,
        ])
    }

    fn wrapping_add(self, rhs: Self) -> Self {
        let (s0, c0) = self.0[0].overflowing_add(rhs.0[0]);
        let (s1, c1a) = self.0[1].overflowing_add(rhs.0[1]);
        let (s1, c1b) = s1.overflowing_add(c0 as u64);
        let (s2, c2a) = self.0[2].overflowing_add(rhs.0[2]);
        let (s2, c2b) = s2.overflowing_add((c1a | c1b) as u64);
        let s3 = self.0[3]
            .wrapping_add(rhs.0[3])
            .wrapping_add((c2a | c2b) as u64);
        Self([s0, s1, s2, s3])
    }

    fn wrapping_sub(self, rhs: Self) -> Self {
        let (d0, b0) = self.0[0].overflowing_sub(rhs.0[0]);
        let (d1, b1a) = self.0[1].overflowing_sub(rhs.0[1]);
        let (d1, b1b) = d1.overflowing_sub(b0 as u64);
        let (d2, b2a) = self.0[2].overflowing_sub(rhs.0[2]);
        let (d2, b2b) = d2.overflowing_sub((b1a | b1b) as u64);
        let d3 = self.0[3]
            .wrapping_sub(rhs.0[3])
            .wrapping_sub((b2a | b2b) as u64);
        Self([d0, d1, d2, d3])
    }

    fn wrapping_neg(self) -> Self {
        Self::ZERO.wrapping_sub(self)
    }

    fn wrapping_mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;
        let mut r = [0u64; 4];
        let p00 = (a[0] as u128) * (b[0] as u128);
        r[0] = p00 as u64;
        let p01 = (a[0] as u128) * (b[1] as u128) + (p00 >> 64);
        r[1] = p01 as u64;
        let p02 = (a[0] as u128) * (b[2] as u128) + (p01 >> 64);
        r[2] = p02 as u64;
        r[3] = a[0].wrapping_mul(b[3]).wrapping_add((p02 >> 64) as u64);

        let p10 = (a[1] as u128) * (b[0] as u128) + (r[1] as u128);
        r[1] = p10 as u64;
        let p11 = (a[1] as u128) * (b[1] as u128) + (r[2] as u128) + (p10 >> 64);
        r[2] = p11 as u64;
        r[3] = r[3]
            .wrapping_add(a[1].wrapping_mul(b[2]))
            .wrapping_add((p11 >> 64) as u64);

        let p20 = (a[2] as u128) * (b[0] as u128) + (r[2] as u128);
        r[2] = p20 as u64;
        r[3] = r[3]
            .wrapping_add(a[2].wrapping_mul(b[1]))
            .wrapping_add((p20 >> 64) as u64);

        r[3] = r[3].wrapping_add(a[3].wrapping_mul(b[0]));
        Self(r)
    }

    fn to_vt(self) -> VtBigInt {
        let mut d = self.0.to_vec();
        while d.last() == Some(&0) {
            d.pop();
        }
        VtBigInt { neg: false, d }
    }
}

type O5Mod = (U256, U256);

fn o5_mul_mod(x: O5Mod, y: O5Mod, mask: U256) -> O5Mod {
    let x1y1 = x.1.wrapping_mul(y.1);
    let u = x.0.wrapping_mul(y.0).wrapping_add(x1y1).bitand(mask);
    let v = x
        .0
        .wrapping_mul(y.1)
        .wrapping_add(x.1.wrapping_mul(y.0))
        .wrapping_sub(x1y1)
        .bitand(mask);
    (u, v)
}

fn o5_inv_mod_2k(x: O5Mod, mask: U256) -> O5Mod {
    let a = x.0.bitand(mask);
    let b = x.1.bitand(mask);
    let norm = a
        .wrapping_mul(a)
        .wrapping_sub(a.wrapping_mul(b))
        .wrapping_sub(b.wrapping_mul(b))
        .bitand(mask);
    let two = U256([2, 0, 0, 0]);
    let mut inv_n = U256::ONE;
    for _ in 0..8 {
        inv_n = inv_n
            .wrapping_mul(two.wrapping_sub(norm.wrapping_mul(inv_n)))
            .bitand(mask);
    }
    let ca = a.wrapping_sub(b).bitand(mask);
    let cb = b.wrapping_neg().bitand(mask);
    (ca.wrapping_mul(inv_n).bitand(mask), cb.wrapping_mul(inv_n).bitand(mask))
}

fn o5_hensel_sqrt_mod_2_256(target: O5Mod) -> O5Mod {
    let full = U256([u64::MAX; 4]);
    let mut r = (U256::ONE, U256::ZERO);
    let mut prec = 2usize;
    while prec < 256 {
        let r2 = o5_mul_mod(r, r, full);
        let diff = (target.0.wrapping_sub(r2.0), target.1.wrapping_sub(r2.1));
        let half = (diff.0.shr1(), diff.1.shr1());
        let inv_r = o5_inv_mod_2k(r, full);
        let corr = o5_mul_mod(half, inv_r, full);
        r = (r.0.wrapping_add(corr.0), r.1.wrapping_add(corr.1));
        prec *= 2;
    }
    r
}

fn o5_mul_vt(x: (&VtBigInt, &VtBigInt), y: (&VtBigInt, &VtBigInt)) -> (VtBigInt, VtBigInt) {
    let x1y1 = x.1.mul(y.1);
    (
        x.0.mul(y.0).add(&x1y1),
        x.0.mul(y.1).add(&x.1.mul(y.0)).sub(&x1y1),
    )
}

fn o5_add_vt(x: &(VtBigInt, VtBigInt), y: &(VtBigInt, VtBigInt)) -> (VtBigInt, VtBigInt) {
    (x.0.add(&y.0), x.1.add(&y.1))
}

fn o5_sub_vt(x: &(VtBigInt, VtBigInt), y: &(VtBigInt, VtBigInt)) -> (VtBigInt, VtBigInt) {
    (x.0.sub(&y.0), x.1.sub(&y.1))
}

fn o0_to_2x_vt(r: &Vec8Vt) -> Vec8Vt {
    [
        r[0].shl(1).add(&r[6]),
        r[1].shl(1).add(&r[7]),
        r[2].shl(1).add(&r[4]),
        r[3].shl(1).add(&r[5]),
        r[4].clone(),
        r[5].clone(),
        r[6].clone(),
        r[7].clone(),
    ]
}

fn x2_to_o0_vt(v: &Vec8Vt) -> Vec8Vt {
    let two = VtBigInt::from_u64(2);
    [
        v[0].sub(&v[6]).div_exact(&two).expect("even 0"),
        v[1].sub(&v[7]).div_exact(&two).expect("even 1"),
        v[2].sub(&v[4]).div_exact(&two).expect("even 2"),
        v[3].sub(&v[5]).div_exact(&two).expect("even 3"),
        v[4].clone(),
        v[5].clone(),
        v[6].clone(),
        v[7].clone(),
    ]
}

fn q_mul_2x_vt(x: &Vec8Vt, y: &Vec8Vt, p: &VtBigInt) -> Vec8Vt {
    let x0 = (&x[0], &x[1]);
    let x1 = (&x[2], &x[3]);
    let x2 = (&x[4], &x[5]);
    let x3 = (&x[6], &x[7]);
    let y0 = (&y[0], &y[1]);
    let y1 = (&y[2], &y[3]);
    let y2 = (&y[4], &y[5]);
    let y3 = (&y[6], &y[7]);
    let scale_p = |v: &(VtBigInt, VtBigInt)| -> (VtBigInt, VtBigInt) { (p.mul(&v.0), p.mul(&v.1)) };

    let r0 = o5_sub_vt(
        &o5_sub_vt(&o5_mul_vt(x0, y0), &o5_mul_vt(x1, y1)),
        &scale_p(&o5_add_vt(&o5_mul_vt(x2, y2), &o5_mul_vt(x3, y3))),
    );
    let r1 = o5_add_vt(
        &o5_add_vt(&o5_mul_vt(x0, y1), &o5_mul_vt(x1, y0)),
        &scale_p(&o5_sub_vt(&o5_mul_vt(x2, y3), &o5_mul_vt(x3, y2))),
    );
    let r2 = o5_add_vt(
        &o5_add_vt(&o5_sub_vt(&o5_mul_vt(x0, y2), &o5_mul_vt(x1, y3)), &o5_mul_vt(x2, y0)),
        &o5_mul_vt(x3, y1),
    );
    let r3 = o5_add_vt(
        &o5_sub_vt(&o5_add_vt(&o5_mul_vt(x0, y3), &o5_mul_vt(x1, y2)), &o5_mul_vt(x2, y1)),
        &o5_mul_vt(x3, y0),
    );
    [
        r0.0.shr_mag(1),
        r0.1.shr_mag(1),
        r1.0.shr_mag(1),
        r1.1.shr_mag(1),
        r2.0.shr_mag(1),
        r2.1.shr_mag(1),
        r3.0.shr_mag(1),
        r3.1.shr_mag(1),
    ]
}

/// Exact 8D quaternion Gram entry `<v, w> = 4 * Tr_{O_5/Z}(nrd_bilin(v, w))` in 2x-coords.
pub fn q_gram_entry_2x_vt(v: &Vec8Vt, w: &Vec8Vt, p: &VtBigInt) -> VtBigInt {
    let three = VtBigInt::from_u64(3);
    let trp = |xa: &VtBigInt, xb: &VtBigInt, ya: &VtBigInt, yb: &VtBigInt| -> VtBigInt {
        xa.mul(ya)
            .shl(1)
            .sub(&xa.mul(yb).add(&xb.mul(ya)))
            .add(&xb.mul(yb).mul(&three))
    };
    let s01 = trp(&v[0], &v[1], &w[0], &w[1]).add(&trp(&v[2], &v[3], &w[2], &w[3]));
    let s23 = trp(&v[4], &v[5], &w[4], &w[5]).add(&trp(&v[6], &v[7], &w[6], &w[7]));
    s01.add(&p.mul(&s23))
}

fn hnf_z8_vt(rows_in: &[Vec8Vt]) -> Basis8Vt {
    let mut basis: [Option<Vec8Vt>; 8] = core::array::from_fn(|_| None);
    for raw in rows_in {
        let mut row = raw.clone();
        for c in 0..8 {
            if row[c].is_zero() {
                continue;
            }
            if basis[c].is_none() {
                if row[c].neg {
                    for j in c..8 {
                        row[j] = row[j].neg();
                    }
                }
                basis[c] = Some(row);
                break;
            }
            let mut b = basis[c].take().unwrap();
            if b[c].neg {
                for j in c..8 {
                    b[j] = b[j].neg();
                }
            }
            if row[c].neg {
                for j in c..8 {
                    row[j] = row[j].neg();
                }
            }
            while !row[c].is_zero() {
                if row[c].cmp_mag(&b[c]) == Ordering::Less {
                    core::mem::swap(&mut b, &mut row);
                }
                let (q, _) = row[c].div_rem_euclid(&b[c]);
                for j in c..8 {
                    row[j] = row[j].sub(&q.mul(&b[j]));
                }
            }
            for j in (c + 1)..8 {
                if let Some(ref bj) = basis[j] {
                    if !b[j].is_zero() {
                        let (qj, _) = b[j].div_rem_euclid(&bj[j]);
                        if !qj.is_zero() {
                            for t in j..8 {
                                b[t] = b[t].sub(&qj.mul(&bj[t]));
                            }
                        }
                    }
                }
            }
            basis[c] = Some(b);
        }
    }
    let mut out: Basis8Vt = core::array::from_fn(|i| basis[i].take().expect("rank 8 in HNF"));
    for c in 0..8 {
        let piv = out[c][c].clone();
        for r in 0..c {
            if !out[r][c].is_zero() {
                let (q, _) = out[r][c].div_rem_euclid(&piv);
                if !q.is_zero() {
                    for j in c..8 {
                        let term = q.mul(&out[c][j]);
                        out[r][j] = out[r][j].sub(&term);
                    }
                }
            }
        }
    }
    out
}

pub struct IdealGramInstance {
    pub basis_vt: Basis8Vt,
    pub gram_vt: Gram8Vt,
    pub basis_ct: Basis8Ct,
    pub gram_ct: Gram8Ct,
}

/// Generate `count` genuine primitive left `O_0`-ideals of norm `2^e_norm` in `B_p(O_5)`
/// (`P208_C3`: `e_norm = 104`; `P251_C5`: `e_norm = 125`), matching the exact HNF index `2^{4e}`
/// and Gram lattice geometry of `HumbertSign-2D v3` connecting ideals.
pub fn generate_real_o5_ideal_grams(
    p_limbs: [u64; 4],
    e_norm: usize,
    count: usize,
    seed: u64,
) -> Vec<IdealGramInstance> {
    let p_vt = VtBigInt::from_ct_u768(&CtU768::from_limbs_4(p_limbs));
    let p_u256 = U256(p_limbs);
    let mask_e1 = U256::mask_bits(e_norm + 1);
    let mask_e2 = U256::mask_bits(e_norm + 2);
    let target_idx = VtBigInt::pow2(4 * e_norm);

    let o0_b: [Vec8Vt; 8] = core::array::from_fn(|i| {
        let mut u: Vec8Vt = core::array::from_fn(|_| VtBigInt::zero());
        u[i] = VtBigInt::one();
        o0_to_2x_vt(&u)
    });

    let mut st = seed ^ 0x517c_c1b7_2722_0a95;
    let mut nxt = || -> u64 {
        st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        st ^ (st >> 33)
    };
    let mut rand_u256 = |m: U256| -> U256 { U256([nxt(), nxt(), nxt(), nxt()]).bitand(m) };

    let mut out = Vec::with_capacity(count);
    while out.len() < count {
        let c1 = (rand_u256(mask_e1), rand_u256(mask_e1));
        let c2 = (rand_u256(mask_e1), rand_u256(mask_e1));
        let c3 = (rand_u256(mask_e1), rand_u256(mask_e1));

        let c1_sq = o5_mul_mod(c1, c1, mask_e2);
        let c2_sq = o5_mul_mod(c2, c2, mask_e2);
        let c3_sq = o5_mul_mod(c3, c3, mask_e2);
        let s23 = (
            c2_sq.0.wrapping_add(c3_sq.0).bitand(mask_e2),
            c2_sq.1.wrapping_add(c3_sq.1).bitand(mask_e2),
        );
        let ps23 = (
            p_u256.wrapping_mul(s23.0).bitand(mask_e2),
            p_u256.wrapping_mul(s23.1).bitand(mask_e2),
        );
        let rhs = (
            c1_sq.0.wrapping_add(ps23.0).bitand(mask_e2),
            c1_sq.1.wrapping_add(ps23.1).bitand(mask_e2),
        );
        let target = (
            rhs.0.wrapping_neg().bitand(mask_e2),
            rhs.1.wrapping_neg().bitand(mask_e2),
        );
        if (target.0 .0[0] & 7) != 1 || (target.1 .0[0] & 7) != 0 {
            continue;
        }
        let c0_full = o5_hensel_sqrt_mod_2_256(target);
        let c0 = (c0_full.0.bitand(mask_e2), c0_full.1.bitand(mask_e2));
        // Parity constraint for membership in O_0 (2x representation)
        if ((c0.0 .0[0] ^ c3.0 .0[0]) & 1) != 0
            || ((c0.1 .0[0] ^ c3.1 .0[0]) & 1) != 0
            || ((c1.0 .0[0] ^ c2.0 .0[0]) & 1) != 0
            || ((c1.1 .0[0] ^ c2.1 .0[0]) & 1) != 0
        {
            continue;
        }
        let alpha: Vec8Vt = [
            c0.0.to_vt(),
            c0.1.to_vt(),
            c1.0.to_vt(),
            c1.1.to_vt(),
            c2.0.to_vt(),
            c2.1.to_vt(),
            c3.0.to_vt(),
            c3.1.to_vt(),
        ];
        let mut rows = Vec::with_capacity(16);
        let pow2e = VtBigInt::pow2(e_norm);
        for i in 0..8 {
            let mut r: Vec8Vt = core::array::from_fn(|_| VtBigInt::zero());
            r[i] = pow2e.clone();
            rows.push(r);
        }
        for b in &o0_b {
            rows.push(x2_to_o0_vt(&q_mul_2x_vt(b, &alpha, &p_vt)));
        }
        let h = hnf_z8_vt(&rows);
        let mut idx = VtBigInt::one();
        for i in 0..8 {
            idx = idx.mul(&h[i][i]);
        }
        if idx != target_idx {
            continue;
        }
        let basis_vt: Basis8Vt = core::array::from_fn(|i| o0_to_2x_vt(&h[i]));
        let mut gram_vt: Gram8Vt =
            core::array::from_fn(|_| core::array::from_fn(|_| VtBigInt::zero()));
        for i in 0..8 {
            for j in i..8 {
                let entry = q_gram_entry_2x_vt(&basis_vt[i], &basis_vt[j], &p_vt);
                gram_vt[i][j] = entry.clone();
                gram_vt[j][i] = entry;
            }
        }
        let basis_ct: Basis8Ct =
            core::array::from_fn(|i| core::array::from_fn(|j| basis_vt[i][j].to_ct_i768()));
        let gram_ct: Gram8Ct =
            core::array::from_fn(|i| core::array::from_fn(|j| gram_vt[i][j].to_ct_i768()));
        out.push(IdealGramInstance {
            basis_vt,
            gram_vt,
            basis_ct,
            gram_ct,
        });
    }
    out
}

/// Helper to build the exact `Gram8Vt` from a reduced `Basis8Vt` (for verifying basis/Gram consistency).
pub fn gram_from_basis_vt(basis: &Basis8Vt, p_limbs: [u64; 4]) -> Gram8Vt {
    let p_vt = VtBigInt::from_ct_u768(&CtU768::from_limbs_4(p_limbs));
    let mut g: Gram8Vt = core::array::from_fn(|_| core::array::from_fn(|_| VtBigInt::zero()));
    for i in 0..8 {
        for j in i..8 {
            let e = q_gram_entry_2x_vt(&basis[i], &basis[j], &p_vt);
            g[i][j] = e.clone();
            g[j][i] = e;
        }
    }
    g
}

/// Convert a `CtI768` shortest Gram norm to `f64` for computing exact bit-length quality gaps.
pub fn ct_i768_to_f64(x: &CtI768) -> f64 {
    VtBigInt::from_ct_i768(x).to_f64()
}
