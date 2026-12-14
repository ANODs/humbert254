//! Constant-Time Elliptic Curve Arithmetic & 251-Bit Montgomery Ladder on `E_0(F_{p^2}): y^2 = x^3 + x`
//! (generic over `FieldExt2`, wired directly into `HumbertSign-2D v4` `P208_C3` & `P251_C5`).
//!
//! - Fixed `LADDER_BITS = 251` projective Montgomery `(X:Z)` ladder (`ct_cswap` + `xADD` + `xDBL` per bit).
//! - Constant-time Okeya–Sakurai projective `y`-recovery with branchless edge cases
//!   (`k = 0`, `kP = O`, `(k+1)P = O`, 2-torsion points `y_P = 0`, `P = O`).
//! - Complete branchless affine group law `ct_ec_add_e0` (ONLY 1 `F::inv`, ZERO branches on `P == Q`,
//!   `P == -Q`, `P == O`, `Q == O`, or 2-torsion!).
//! - Zero `unsafe`, zero external crates, zero hardware division instructions.

use ct_zeroize::Zeroize;

use crate::humbert_core::ct_bigint::{ct_mask_barrier, MASK_FALSE, MASK_TRUE};
use crate::humbert_core::field_trait::FieldExt2;

pub const LADDER_BITS: usize = 251;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct CtEcPt<F: FieldExt2> {
    pub x: F,
    pub y: F,
    /// `u64::MAX` (`MASK_TRUE`) if point at infinity `O`, `0` (`MASK_FALSE`) if affine.
    pub is_inf: u64,
}

impl<F: FieldExt2 + Zeroize> Zeroize for CtEcPt<F> {
    fn zeroize(&mut self) {
        self.x.zeroize();
        self.y.zeroize();
        self.is_inf.zeroize();
    }
}

impl<F: FieldExt2> CtEcPt<F> {
    pub const INFINITY: Self = Self {
        x: F::ZERO,
        y: F::ZERO,
        is_inf: MASK_TRUE,
    };

    #[inline(always)]
    pub const fn affine(x: F, y: F) -> Self {
        Self { x, y, is_inf: MASK_FALSE }
    }

    #[inline(always)]
    pub fn from_option(pt: Option<(F, F)>) -> Self {
        match pt {
            Some((x, y)) => Self::affine(x, y),
            None => Self::INFINITY,
        }
    }

    #[inline(always)]
    pub fn to_option(self) -> Option<(F, F)> {
        if self.is_inf == MASK_TRUE {
            None
        } else {
            Some((self.x, self.y))
        }
    }

    #[inline(always)]
    pub fn ct_cmov(mask: u64, dst: &mut Self, src: Self) {
        let m = ct_mask_barrier(mask);
        F::ct_cmov(m, &mut dst.x, src.x);
        F::ct_cmov(m, &mut dst.y, src.y);
        dst.is_inf ^= (dst.is_inf ^ src.is_inf) & m;
    }

    #[inline(always)]
    pub fn ct_select(mask: u64, if_true: Self, if_false: Self) -> Self {
        let m = ct_mask_barrier(mask);
        Self {
            x: F::ct_select(m, if_true.x, if_false.x),
            y: F::ct_select(m, if_true.y, if_false.y),
            is_inf: if_false.is_inf ^ ((if_true.is_inf ^ if_false.is_inf) & m),
        }
    }

    pub fn is_on_e0(self) -> bool {
        if self.is_inf == MASK_TRUE {
            return true;
        }
        self.y.sqr() == self.x.sqr().mul(self.x).add(self.x)
    }
}

#[derive(Copy, Clone, Debug)]
struct MontXZ<F: FieldExt2> {
    x: F,
    z: F,
}

impl<F: FieldExt2> MontXZ<F> {
    #[inline(always)]
    fn ct_cswap(mask: u64, a: &mut Self, b: &mut Self) {
        F::ct_cswap(mask, &mut a.x, &mut b.x);
        F::ct_cswap(mask, &mut a.z, &mut b.z);
    }
}

/// Montgomery projective doubling on `E_0: y^2 = x^3 + x` (`A = 0`, `(A+2)/4 = 1/2`):
///   `X_{2P} = (X + Z)^2 * (X - Z)^2`
///   `Z_{2P} = 4XZ * ((X - Z)^2 + (1/2) * 4XZ)`
#[inline(always)]
fn xdbl_a0<F: FieldExt2>(p: MontXZ<F>) -> MontXZ<F> {
    let t0 = p.x.add(p.z).sqr();
    let t1 = p.x.sub(p.z).sqr();
    let t2 = t0.sub(t1);
    let x_out = t0.mul(t1);
    let z_out = t2.mul(t1.add(t2.mul(F::inv2())));
    MontXZ { x: x_out, z: z_out }
}

/// Montgomery projective differential addition on `E_0` with affine difference `P - Q = (x_diff : 1)`.
#[inline(always)]
fn xadd_a0<F: FieldExt2>(p: MontXZ<F>, q: MontXZ<F>, x_diff: F) -> MontXZ<F> {
    let a = p.x.add(p.z);
    let b = p.x.sub(p.z);
    let c = q.x.add(q.z);
    let d = q.x.sub(q.z);
    let da = d.mul(a);
    let cb = c.mul(b);
    let x_out = da.add(cb).sqr();
    let z_out = da.sub(cb).sqr().mul(x_diff);
    MontXZ { x: x_out, z: z_out }
}

/// Fixed 251-bit constant-time projective Montgomery ladder on `E_0(F_{p^2}): y^2 = x^3 + x`
/// with constant-time Okeya–Sakurai `y`-coordinate recovery and branchless edge-case handling.
#[inline(never)]
pub fn ct_e0_montgomery_ladder<F: FieldExt2>(scalar: [u64; 4], p: CtEcPt<F>) -> CtEcPt<F> {
    let mut r0 = MontXZ { x: F::ONE, z: F::ZERO };
    let mut r1 = MontXZ { x: p.x, z: F::ONE };
    let mut prev_bit = 0u64;

    for i in (0..LADDER_BITS).rev() {
        let bit = (scalar[i >> 6] >> (i & 63)) & 1;
        let swap = ct_mask_barrier((bit ^ prev_bit).wrapping_neg());
        MontXZ::ct_cswap(swap, &mut r0, &mut r1);
        prev_bit = bit;

        let r_sum = xadd_a0(r0, r1, p.x);
        let r_dbl = xdbl_a0(r0);
        r0 = r_dbl;
        r1 = r_sum;
    }
    let final_swap = ct_mask_barrier(prev_bit.wrapping_neg());
    MontXZ::ct_cswap(final_swap, &mut r0, &mut r1);

    // Okeya–Sakurai exact projective y-recovery for E_0 (A = 0, B = 1)
    let xp_z1 = p.x.mul(r0.z);
    let t_plus = r0.x.add(xp_z1);
    let t_minus = r0.x.sub(xp_z1);
    let t_cross = r0.x.mul(p.x).add(r0.z);
    let y_num = t_plus
        .mul(t_cross)
        .mul(r1.z)
        .sub(t_minus.sqr().mul(r1.x));

    let c = p.y.double().mul(r0.z).mul(r1.z);
    let x_num = c.mul(r0.x);
    let z_den = c.mul(r0.z);
    let inv_z = z_den.inv(); // fixed addition chain; 0.inv() == 0

    let mut out_x = x_num.mul(inv_z);
    let mut out_y = y_num.mul(inv_z);

    let r0_inf = r0.z.ct_is_zero();
    let r1_inf = r1.z.ct_is_zero();
    let p_2tor = p.y.ct_is_zero();

    // Case A: r1 == O and r0 != O => (k + 1)P = O => kP = -P
    let is_neg_p = ct_mask_barrier(r1_inf & (!r0_inf) & (!p_2tor));
    F::ct_cmov(is_neg_p, &mut out_x, p.x);
    F::ct_cmov(is_neg_p, &mut out_y, p.y.neg());

    // Case B: P is 2-torsion (y_P == 0) => kP = P if k odd, else O
    let k_odd = ct_mask_barrier((scalar[0] & 1).wrapping_neg());
    let tor2_finite = ct_mask_barrier(p_2tor & k_odd);
    F::ct_cmov(tor2_finite, &mut out_x, p.x);
    F::ct_cmov(tor2_finite, &mut out_y, F::ZERO);

    let tor2_inf = ct_mask_barrier(!k_odd);
    let out_inf = ct_mask_barrier((tor2_inf & p_2tor) | (r0_inf & (!p_2tor)) | p.is_inf);
    F::ct_cmov(out_inf, &mut out_x, F::ZERO);
    F::ct_cmov(out_inf, &mut out_y, F::ZERO);

    CtEcPt { x: out_x, y: out_y, is_inf: out_inf }
}

/// Complete branchless constant-time affine addition on `E_0(F_{p^2}): y^2 = x^3 + x`.
/// Handles `O + O`, `O + Q`, `P + O`, `P + (-P)`, `T + T` (2-torsion), `P + P`, and `P + Q`
/// using ONLY 1 `F::inv` and ZERO secret branches!
#[inline(never)]
pub fn ct_ec_add_e0<F: FieldExt2>(p: CtEcPt<F>, q: CtEcPt<F>) -> CtEcPt<F> {
    let dx = q.x.sub(p.x);
    let dy = q.y.sub(p.y);
    let ysum = p.y.add(q.y);

    let same_x = dx.ct_is_zero();
    let opp_y = ysum.ct_is_zero();
    let is_cancel = ct_mask_barrier(same_x & opp_y);
    let is_dbl = ct_mask_barrier(same_x & (!opp_y));

    let x1_sq = p.x.sqr();
    let num_dbl = x1_sq.double().add(x1_sq).add(F::ONE);
    let den_dbl = p.y.double();

    let num = F::ct_select(is_dbl, num_dbl, dy);
    let den = F::ct_select(is_dbl, den_dbl, dx);
    let lam = num.mul(den.inv());

    let mut rx = lam.sqr().sub(p.x).sub(q.x);
    let mut ry = lam.mul(p.x.sub(rx)).sub(p.y);

    let p_inf = ct_mask_barrier(p.is_inf);
    let q_inf = ct_mask_barrier(q.is_inf);
    let both_fin = ct_mask_barrier((!p_inf) & (!q_inf));
    let only_p_inf = ct_mask_barrier(p_inf & (!q_inf));
    let only_q_inf = ct_mask_barrier((!p_inf) & q_inf);
    let res_inf = ct_mask_barrier((p_inf & q_inf) | (both_fin & is_cancel));

    F::ct_cmov(only_p_inf, &mut rx, q.x);
    F::ct_cmov(only_p_inf, &mut ry, q.y);
    F::ct_cmov(only_q_inf, &mut rx, p.x);
    F::ct_cmov(only_q_inf, &mut ry, p.y);
    F::ct_cmov(res_inf, &mut rx, F::ZERO);
    F::ct_cmov(res_inf, &mut ry, F::ZERO);

    CtEcPt { x: rx, y: ry, is_inf: res_inf }
}

#[inline(always)]
pub fn ct_ec_neg_e0<F: FieldExt2>(p: CtEcPt<F>) -> CtEcPt<F> {
    CtEcPt { x: p.x, y: p.y.neg(), is_inf: p.is_inf }
}

#[inline(always)]
pub fn ct_ec_sub_e0<F: FieldExt2>(p: CtEcPt<F>, q: CtEcPt<F>) -> CtEcPt<F> {
    ct_ec_add_e0(p, ct_ec_neg_e0(q))
}

#[inline(always)]
pub fn ct_act_i<F: FieldExt2>(p: CtEcPt<F>) -> CtEcPt<F> {
    CtEcPt { x: p.x.neg(), y: p.y.mul_imag_unit(), is_inf: p.is_inf }
}

#[inline(always)]
pub fn ct_act_pi<F: FieldExt2>(p: CtEcPt<F>) -> CtEcPt<F> {
    CtEcPt { x: p.x.frob(), y: p.y.frob(), is_inf: p.is_inf }
}

#[inline(always)]
pub fn ct_act_k<F: FieldExt2>(p: CtEcPt<F>) -> CtEcPt<F> {
    ct_act_i(ct_act_pi(p))
}
