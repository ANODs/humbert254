//! Module 3 — Constant-Time Projective Montgomery Ladder on `E_0(F_{p^2}): y^2 = x^3 + x`
//! for BOTH `P208_C3 = 3 * 2^206 - 1` and `P251_C5 = 5 * 2^248 - 1` using `[u64; 4]` arithmetic.
//!
//! Features:
//! - Self-contained, zero-dependency, `#![forbid(unsafe_code)]` 4-limb `[u64; 4]` Montgomery field
//!   engine `Fp4<S>` / `Fp4_2<S>` hardened with `ct_mask_barrier` on every conditional selection.
//! - Fixed 251-bit constant-time projective Montgomery `(X:Z)` ladder (`ct_cswap` on every bit,
//!   uniform `xDBL` + `xADD` per bit, ZERO secret-bit branches!).
//! - Constant-time Okeya–Sakurai `y`-coordinate recovery with branchless edge-case handling
//!   (`k = 0`, `kP = O`, `(k+1)P = O`, 2-torsion points `y_P = 0`, and `P = O`).
//! - Variable-time Jacobian double-and-add (`vt_e0_ec_mul`, matching `e2e_rust_signer.rs`) for
//!   bit-exact verification and Before-vs-After `dudect` verification.

use core::fmt::Debug;
use core::marker::PhantomData;

use crate::ct_bigint::{ct_is_zero_u64, ct_mask_barrier, MASK_FALSE, MASK_TRUE};

pub const LADDER_BITS: usize = 251;

// ============================================================================
// 1. Low-Level 4-Limb & 8-Limb Comba Arithmetic (`[u64; 4]`)
// ============================================================================

#[inline(always)]
fn add4_unreduced(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    let (s0, c0) = a[0].overflowing_add(b[0]);
    let (s1, c1a) = a[1].overflowing_add(b[1]);
    let (s1, c1b) = s1.overflowing_add(c0 as u64);
    let (s2, c2a) = a[2].overflowing_add(b[2]);
    let (s2, c2b) = s2.overflowing_add((c1a | c1b) as u64);
    let s3 = a[3]
        .wrapping_add(b[3])
        .wrapping_add((c2a | c2b) as u64);
    [s0, s1, s2, s3]
}

#[inline(always)]
fn sub4_biased(a: [u64; 4], b: [u64; 4], kp: [u64; 4]) -> [u64; 4] {
    let (t0, b0) = kp[0].overflowing_sub(b[0]);
    let (t1, b1a) = kp[1].overflowing_sub(b[1]);
    let (t1, b1b) = t1.overflowing_sub(b0 as u64);
    let (t2, b2a) = kp[2].overflowing_sub(b[2]);
    let (t2, b2b) = t2.overflowing_sub((b1a | b1b) as u64);
    let t3 = kp[3]
        .wrapping_sub(b[3])
        .wrapping_sub((b2a | b2b) as u64);
    add4_unreduced(a, [t0, t1, t2, t3])
}

#[inline(always)]
fn shl1_4(a: [u64; 4]) -> [u64; 4] {
    [
        a[0] << 1,
        (a[1] << 1) | (a[0] >> 63),
        (a[2] << 1) | (a[1] >> 63),
        (a[3] << 1) | (a[2] >> 63),
    ]
}

#[inline]
fn mul_wide_8(a: [u64; 4], b: [u64; 4]) -> [u64; 8] {
    let (a0, a1, a2, a3) = (a[0] as u128, a[1] as u128, a[2] as u128, a[3] as u128);
    let (b0, b1, b2, b3) = (b[0] as u128, b[1] as u128, b[2] as u128, b[3] as u128);

    let p00 = a0 * b0;
    let p01 = a0 * b1 + (p00 >> 64);
    let p02 = a0 * b2 + (p01 >> 64);
    let p03 = a0 * b3 + (p02 >> 64);
    let t0 = p00 as u64;
    let mut t1 = p01 as u64;
    let mut t2 = p02 as u64;
    let mut t3 = p03 as u64;
    let mut t4 = (p03 >> 64) as u64;

    let p10 = a1 * b0 + (t1 as u128);
    t1 = p10 as u64;
    let p11 = a1 * b1 + (t2 as u128) + (p10 >> 64);
    t2 = p11 as u64;
    let p12 = a1 * b2 + (t3 as u128) + (p11 >> 64);
    t3 = p12 as u64;
    let p13 = a1 * b3 + (t4 as u128) + (p12 >> 64);
    t4 = p13 as u64;
    let mut t5 = (p13 >> 64) as u64;

    let p20 = a2 * b0 + (t2 as u128);
    t2 = p20 as u64;
    let p21 = a2 * b1 + (t3 as u128) + (p20 >> 64);
    t3 = p21 as u64;
    let p22 = a2 * b2 + (t4 as u128) + (p21 >> 64);
    t4 = p22 as u64;
    let p23 = a2 * b3 + (t5 as u128) + (p22 >> 64);
    t5 = p23 as u64;
    let mut t6 = (p23 >> 64) as u64;

    let p30 = a3 * b0 + (t3 as u128);
    t3 = p30 as u64;
    let p31 = a3 * b1 + (t4 as u128) + (p30 >> 64);
    t4 = p31 as u64;
    let p32 = a3 * b2 + (t5 as u128) + (p31 >> 64);
    t5 = p32 as u64;
    let p33 = a3 * b3 + (t6 as u128) + (p32 >> 64);
    t6 = p33 as u64;
    let t7 = (p33 >> 64) as u64;

    [t0, t1, t2, t3, t4, t5, t6, t7]
}

#[inline]
fn sqr_wide_8(a: [u64; 4]) -> [u64; 8] {
    let (a0, a1, a2, a3) = (a[0] as u128, a[1] as u128, a[2] as u128, a[3] as u128);

    let p01 = a0 * a1;
    let p02 = a0 * a2 + (p01 >> 64);
    let p03 = a0 * a3 + (p02 >> 64);
    let r1 = p01 as u64;
    let r2 = p02 as u64;
    let mut r3 = p03 as u64;
    let mut r4 = (p03 >> 64) as u64;

    let p12 = a1 * a2 + (r3 as u128);
    r3 = p12 as u64;
    let p13 = a1 * a3 + (r4 as u128) + (p12 >> 64);
    r4 = p13 as u64;
    let mut r5 = (p13 >> 64) as u64;

    let p23 = a2 * a3 + (r5 as u128);
    r5 = p23 as u64;
    let r6 = (p23 >> 64) as u64;

    let d1 = r1 << 1;
    let d2 = (r2 << 1) | (r1 >> 63);
    let d3 = (r3 << 1) | (r2 >> 63);
    let d4 = (r4 << 1) | (r3 >> 63);
    let d5 = (r5 << 1) | (r4 >> 63);
    let d6 = (r6 << 1) | (r5 >> 63);
    let d7 = r6 >> 63;

    let s0 = a0 * a0;
    let t0 = s0 as u64;
    let u1 = (d1 as u128) + (s0 >> 64);
    let t1 = u1 as u64;

    let s1 = a1 * a1;
    let u2 = (d2 as u128) + (s1 as u64 as u128) + (u1 >> 64);
    let t2 = u2 as u64;
    let u3 = (d3 as u128) + (s1 >> 64) + (u2 >> 64);
    let t3 = u3 as u64;

    let s2 = a2 * a2;
    let u4 = (d4 as u128) + (s2 as u64 as u128) + (u3 >> 64);
    let t4 = u4 as u64;
    let u5 = (d5 as u128) + (s2 >> 64) + (u4 >> 64);
    let t5 = u5 as u64;

    let s3 = a3 * a3;
    let u6 = (d6 as u128) + (s3 as u64 as u128) + (u5 >> 64);
    let t6 = u6 as u64;
    let t7 = d7
        .wrapping_add((s3 >> 64) as u64)
        .wrapping_add((u6 >> 64) as u64);

    [t0, t1, t2, t3, t4, t5, t6, t7]
}

#[inline(always)]
fn add_wide_8(a: [u64; 8], b: [u64; 8]) -> [u64; 8] {
    let mut out = [0u64; 8];
    let mut carry = 0u64;
    for i in 0..8 {
        let (s1, c1) = a[i].overflowing_add(b[i]);
        let (s2, c2) = s1.overflowing_add(carry);
        out[i] = s2;
        carry = (c1 | c2) as u64;
    }
    out
}

#[inline(always)]
fn sub_wide_8(a: [u64; 8], b: [u64; 8]) -> [u64; 8] {
    let mut out = [0u64; 8];
    let mut borrow = 0u64;
    for i in 0..8 {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        out[i] = d2;
        borrow = (b1 | b2) as u64;
    }
    out
}

#[inline(always)]
fn sub_wide_8_padded_r_p(p0: [u64; 8], p1: [u64; 8], p: [u64; 4]) -> [u64; 8] {
    let (s4, c4) = p0[4].overflowing_add(p[0]);
    let (s5, c5a) = p0[5].overflowing_add(p[1]);
    let (s5, c5b) = s5.overflowing_add(c4 as u64);
    let (s6, c6a) = p0[6].overflowing_add(p[2]);
    let (s6, c6b) = s6.overflowing_add((c5a | c5b) as u64);
    let s7 = p0[7]
        .wrapping_add(p[3])
        .wrapping_add((c6a | c6b) as u64);
    sub_wide_8([p0[0], p0[1], p0[2], p0[3], s4, s5, s6, s7], p1)
}

// ============================================================================
// 2. Certified `P208_C3` and `P251_C5` Field Specs (Exact Parity with v3)
// ============================================================================

pub trait Fp4Spec: Copy + Clone + Debug + PartialEq + Eq + Default + 'static {
    const NAME: &'static str;
    const PRIME_F: usize;
    const PRIME_C: u64;
    const P: [u64; 4];
    const P3_P1: u64;
    const R1: [u64; 4];
    const R2: [u64; 4];
    const INV2_M: [u64; 4];

    fn reduce_top_limb(s3: u64) -> (u64, u64);
    fn pow_pp1d4(x: Fp4<Self>) -> Fp4<Self>;
    fn pow_pm3d4(x: Fp4<Self>) -> Fp4<Self>;
    fn inv_fp(x: Fp4<Self>) -> Fp4<Self>;
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp4<S: Fp4Spec> {
    pub limbs: [u64; 4],
    _marker: PhantomData<S>,
}

impl<S: Fp4Spec> Fp4<S> {
    pub const ZERO: Self = Self { limbs: [0, 0, 0, 0], _marker: PhantomData };
    pub const ONE: Self = Self { limbs: S::R1, _marker: PhantomData };

    #[inline(always)]
    pub const fn from_mont_limbs(limbs: [u64; 4]) -> Self {
        Self { limbs, _marker: PhantomData }
    }

    #[inline(always)]
    pub fn ct_is_zero(self) -> u64 {
        ct_is_zero_u64(self.limbs[0] | self.limbs[1] | self.limbs[2] | self.limbs[3])
    }

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        self.ct_is_zero() == MASK_TRUE
    }

    #[inline(always)]
    pub fn ct_cswap(mask: u64, a: &mut Self, b: &mut Self) {
        let m = ct_mask_barrier(mask);
        for i in 0..4 {
            let t = (a.limbs[i] ^ b.limbs[i]) & m;
            a.limbs[i] ^= t;
            b.limbs[i] ^= t;
        }
    }

    #[inline(always)]
    pub fn ct_cmov(mask: u64, dst: &mut Self, src: Self) {
        let m = ct_mask_barrier(mask);
        for i in 0..4 {
            dst.limbs[i] ^= (dst.limbs[i] ^ src.limbs[i]) & m;
        }
    }

    #[inline(always)]
    pub fn ct_select(mask: u64, if_true: Self, if_false: Self) -> Self {
        let m = ct_mask_barrier(mask);
        Self::from_mont_limbs([
            if_false.limbs[0] ^ ((if_true.limbs[0] ^ if_false.limbs[0]) & m),
            if_false.limbs[1] ^ ((if_true.limbs[1] ^ if_false.limbs[1]) & m),
            if_false.limbs[2] ^ ((if_true.limbs[2] ^ if_false.limbs[2]) & m),
            if_false.limbs[3] ^ ((if_true.limbs[3] ^ if_false.limbs[3]) & m),
        ])
    }

    #[inline(always)]
    pub fn sub_p_if_ge_branchless(r: [u64; 4]) -> Self {
        let (d0, c0) = r[0].overflowing_add(1);
        let (d1, c1) = r[1].overflowing_add(c0 as u64);
        let (d2, c2) = r[2].overflowing_add(c1 as u64);
        let (d3, c3) = r[3].overflowing_add(c2 as u64);
        let (d3_sub, borrow) = d3.overflowing_sub(S::P3_P1);
        let ge = c3 | !borrow;
        let mask = ct_mask_barrier((ge as u64).wrapping_neg());
        Self::from_mont_limbs([
            r[0] ^ ((d0 ^ r[0]) & mask),
            r[1] ^ ((d1 ^ r[1]) & mask),
            r[2] ^ ((d2 ^ r[2]) & mask),
            r[3] ^ ((d3_sub ^ r[3]) & mask),
        ])
    }

    #[inline(always)]
    pub fn reduce_4limb(s: [u64; 4]) -> Self {
        let (q, r3) = S::reduce_top_limb(s[3]);
        let (d0, c0) = s[0].overflowing_add(q);
        let (d1, c1) = s[1].overflowing_add(c0 as u64);
        let (d2, c2) = s[2].overflowing_add(c1 as u64);
        let d3 = r3.wrapping_add(c2 as u64);
        Self::sub_p_if_ge_branchless([d0, d1, d2, d3])
    }

    #[inline(always)]
    fn mont_reduce_8_raw(t: [u64; 8]) -> [u64; 4] {
        let k = S::P3_P1 as u128;
        let u3 = (t[3] as u128) + (t[0] as u128) * k;
        let u4 = (t[4] as u128) + (t[1] as u128) * k + (u3 >> 64);
        let u5 = (t[5] as u128) + (t[2] as u128) * k + (u4 >> 64);
        let u6 = (t[6] as u128) + ((u3 as u64) as u128) * k + (u5 >> 64);
        let u7 = t[7].wrapping_add((u6 >> 64) as u64);
        [u4 as u64, u5 as u64, u6 as u64, u7]
    }

    #[inline(always)]
    fn mont_reduce_8(t: [u64; 8]) -> Self {
        Self::sub_p_if_ge_branchless(Self::mont_reduce_8_raw(t))
    }

    #[inline(always)]
    fn mont_reduce_8_lazy(t: [u64; 8]) -> Self {
        Self::reduce_4limb(Self::mont_reduce_8_raw(t))
    }

    #[inline]
    fn mul_raw(self, rhs: Self) -> Self {
        Self::from_mont_limbs(Self::mont_reduce_8_raw(mul_wide_8(self.limbs, rhs.limbs)))
    }

    #[inline]
    fn sqr_raw(self) -> Self {
        Self::from_mont_limbs(Self::mont_reduce_8_raw(sqr_wide_8(self.limbs)))
    }

    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        Self::mont_reduce_8(mul_wide_8(self.limbs, rhs.limbs))
    }

    #[inline]
    pub fn sqr(self) -> Self {
        Self::mont_reduce_8(sqr_wide_8(self.limbs))
    }

    #[inline(always)]
    pub fn from_u64(v: u64) -> Self {
        Self::from_mont_limbs([v, 0, 0, 0]).mul(Self::from_mont_limbs(S::R2))
    }

    #[inline(always)]
    pub fn from_raw(limbs: [u64; 4]) -> Self {
        Self::from_mont_limbs(limbs).mul(Self::from_mont_limbs(S::R2))
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        Self::sub_p_if_ge_branchless(add4_unreduced(self.limbs, rhs.limbs))
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        let (d0, b0) = self.limbs[0].overflowing_sub(rhs.limbs[0]);
        let (d1, b1a) = self.limbs[1].overflowing_sub(rhs.limbs[1]);
        let (d1, b1b) = d1.overflowing_sub(b0 as u64);
        let (d2, b2a) = self.limbs[2].overflowing_sub(rhs.limbs[2]);
        let (d2, b2b) = d2.overflowing_sub((b1a | b1b) as u64);
        let (d3, b3a) = self.limbs[3].overflowing_sub(rhs.limbs[3]);
        let (d3, b3b) = d3.overflowing_sub((b2a | b2b) as u64);
        let mask = ct_mask_barrier(((b3a | b3b) as u64).wrapping_neg());
        let (r0, bb0) = d0.overflowing_sub(1);
        let (r1, bb1) = d1.overflowing_sub(bb0 as u64);
        let (r2, bb2) = d2.overflowing_sub(bb1 as u64);
        let r3 = d3.wrapping_add(S::P3_P1).wrapping_sub(bb2 as u64);
        Self::from_mont_limbs([
            d0 ^ ((r0 ^ d0) & mask),
            d1 ^ ((r1 ^ d1) & mask),
            d2 ^ ((r2 ^ d2) & mask),
            d3 ^ ((r3 ^ d3) & mask),
        ])
    }

    #[inline(always)]
    pub fn neg(self) -> Self {
        let mask = ct_mask_barrier(!self.ct_is_zero());
        Self::from_mont_limbs([
            (!self.limbs[0]) & mask,
            (!self.limbs[1]) & mask,
            (!self.limbs[2]) & mask,
            S::P[3].wrapping_sub(self.limbs[3]) & mask,
        ])
    }

    #[inline(always)]
    pub fn double(self) -> Self {
        Self::sub_p_if_ge_branchless(shl1_4(self.limbs))
    }

    #[inline]
    pub fn inv(self) -> Self {
        S::inv_fp(self)
    }

    #[inline]
    pub fn pow_pp1d4(self) -> Self {
        S::pow_pp1d4(self)
    }

    #[inline]
    pub fn pow_pm3d4(self) -> Self {
        S::pow_pm3d4(self)
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp4_2<S: Fp4Spec> {
    pub c0: Fp4<S>,
    pub c1: Fp4<S>,
}

impl<S: Fp4Spec> Fp4_2<S> {
    pub const ZERO: Self = Self { c0: Fp4::ZERO, c1: Fp4::ZERO };
    pub const ONE: Self = Self { c0: Fp4::ONE, c1: Fp4::ZERO };

    #[inline(always)]
    pub fn from_u64(v: u64) -> Self {
        Self { c0: Fp4::from_u64(v), c1: Fp4::ZERO }
    }

    #[inline(always)]
    pub fn inv2() -> Self {
        Self { c0: Fp4::from_mont_limbs(S::INV2_M), c1: Fp4::ZERO }
    }

    #[inline(always)]
    pub fn ct_is_zero(self) -> u64 {
        ct_mask_barrier(self.c0.ct_is_zero() & self.c1.ct_is_zero())
    }

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        self.ct_is_zero() == MASK_TRUE
    }

    #[inline(always)]
    pub fn ct_cswap(mask: u64, a: &mut Self, b: &mut Self) {
        Fp4::ct_cswap(mask, &mut a.c0, &mut b.c0);
        Fp4::ct_cswap(mask, &mut a.c1, &mut b.c1);
    }

    #[inline(always)]
    pub fn ct_cmov(mask: u64, dst: &mut Self, src: Self) {
        Fp4::ct_cmov(mask, &mut dst.c0, src.c0);
        Fp4::ct_cmov(mask, &mut dst.c1, src.c1);
    }

    #[inline(always)]
    pub fn ct_select(mask: u64, if_true: Self, if_false: Self) -> Self {
        Self {
            c0: Fp4::ct_select(mask, if_true.c0, if_false.c0),
            c1: Fp4::ct_select(mask, if_true.c1, if_false.c1),
        }
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        Self { c0: self.c0.add(rhs.c0), c1: self.c1.add(rhs.c1) }
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        Self { c0: self.c0.sub(rhs.c0), c1: self.c1.sub(rhs.c1) }
    }

    #[inline(always)]
    pub fn neg(self) -> Self {
        Self { c0: self.c0.neg(), c1: self.c1.neg() }
    }

    #[inline(always)]
    pub fn double(self) -> Self {
        Self { c0: self.c0.double(), c1: self.c1.double() }
    }

    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        let a0 = self.c0.limbs;
        let a1 = self.c1.limbs;
        let b0 = rhs.c0.limbs;
        let b1 = rhs.c1.limbs;
        let sa = add4_unreduced(a0, a1);
        let sb = add4_unreduced(b0, b1);
        let p0 = mul_wide_8(a0, b0);
        let p1 = mul_wide_8(a1, b1);
        let p2 = mul_wide_8(sa, sb);
        let d0 = sub_wide_8_padded_r_p(p0, p1, S::P);
        let d1 = sub_wide_8(sub_wide_8(p2, p0), p1);
        Self {
            c0: Fp4::mont_reduce_8_lazy(d0),
            c1: Fp4::mont_reduce_8(d1),
        }
    }

    #[inline]
    pub fn sqr(self) -> Self {
        let a0 = self.c0.limbs;
        let a1 = self.c1.limbs;
        let t0 = add4_unreduced(a0, a1);
        let t1 = sub4_biased(a0, a1, S::P);
        let a0x2 = shl1_4(a0);
        Self {
            c0: Fp4::mont_reduce_8(mul_wide_8(t0, t1)),
            c1: Fp4::mont_reduce_8(mul_wide_8(a0x2, a1)),
        }
    }

    #[inline(always)]
    pub fn norm_fp(self) -> Fp4<S> {
        let p0 = sqr_wide_8(self.c0.limbs);
        let p1 = sqr_wide_8(self.c1.limbs);
        Fp4::mont_reduce_8(add_wide_8(p0, p1))
    }

    /// Fixed addition-chain inversion in `F_{p^2}` (strictly constant-time; `0.inv() == 0`).
    #[inline]
    pub fn inv(self) -> Self {
        let norm = self.norm_fp();
        let inorm = norm.inv();
        Self { c0: self.c0.mul(inorm), c1: self.c1.neg().mul(inorm) }
    }

    /// Public test-vector helper for sampling curve points on `E_0: y^2 = x^3 + x`.
    pub fn sqrt_public(self) -> Option<Self> {
        if self.c1.is_zero() {
            if self.c0.is_zero() {
                return Some(Self::ZERO);
            }
            let x = self.c0.pow_pp1d4();
            if x.sqr() == self.c0 {
                return Some(Self { c0: x, c1: Fp4::ZERO });
            } else {
                return Some(Self { c0: Fp4::ZERO, c1: x });
            }
        }
        let norm = self.norm_fp();
        let r = norm.pow_pp1d4();
        if r.sqr() != norm {
            return None;
        }
        let inv2 = Fp4::from_mont_limbs(S::INV2_M);
        let mut u = self.c0.add(r).mul(inv2);
        if u.is_zero() {
            u = self.c0.sub(r).mul(inv2);
        }
        let v = u.pow_pm3d4();
        let x = u.mul(v);
        if x.sqr() == u {
            let y = self.c1.mul(inv2).mul(v);
            Some(Self { c0: x, c1: y })
        } else {
            let x2 = self.c1.neg().mul(inv2).mul(v);
            Some(Self { c0: x2, c1: x })
        }
    }
}

// ---- Profile A: P208_C3 = 3 * 2^206 - 1 ----

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct P208Spec;
pub type Fp208 = Fp4<P208Spec>;
#[allow(non_camel_case_types)]
pub type Fp208_2 = Fp4_2<P208Spec>;

#[inline]
fn p208_pow_2m1_204_raw(x1: Fp208) -> Fp208 {
    #[inline(always)]
    fn sqr_n(mut v: Fp208, n: usize) -> Fp208 {
        for _ in 0..n {
            v = v.sqr_raw();
        }
        v
    }
    let x2 = x1.sqr_raw().mul_raw(x1);
    let x3 = x2.sqr_raw().mul_raw(x1);
    let x6 = sqr_n(x3, 3).mul_raw(x3);
    let x12 = sqr_n(x6, 6).mul_raw(x6);
    let x24 = sqr_n(x12, 12).mul_raw(x12);
    let x48 = sqr_n(x24, 24).mul_raw(x24);
    let x51 = sqr_n(x48, 3).mul_raw(x3);
    let x102 = sqr_n(x51, 51).mul_raw(x51);
    sqr_n(x102, 102).mul_raw(x102)
}

impl Fp4Spec for P208Spec {
    const NAME: &'static str = "P208_C3 (3*2^206 - 1)";
    const PRIME_F: usize = 206;
    const PRIME_C: u64 = 3;
    const P: [u64; 4] = [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x000000000000bfff];
    const P3_P1: u64 = 0xc000;
    const R1: [u64; 4] = [0x0001555555555555, 0x0000000000000000, 0x0000000000000000, 0x0000000000004000];
    const R2: [u64; 4] = [0x71c71c71c71c71c7, 0x555555571c71c71c, 0x5555555555555555, 0x0000000000001555];
    const INV2_M: [u64; 4] = [0x0000aaaaaaaaaaaa, 0x0000000000000000, 0x0000000000000000, 0x0000000000008000];

    #[inline(always)]
    fn reduce_top_limb(s3: u64) -> (u64, u64) {
        const M3: u128 = 0x5555_5555_5555_5556;
        let top = s3 >> 14;
        let q = (((top as u128) * M3) >> 64) as u64;
        let r_top = top.wrapping_sub(q.wrapping_mul(3));
        let r3 = (r_top << 14) | (s3 & 0x3fff);
        (q, r3)
    }

    #[inline]
    fn pow_pp1d4(mut y: Fp208) -> Fp208 {
        for _ in 0..204 {
            y = y.sqr_raw();
        }
        let y2 = y.sqr_raw();
        Fp208::sub_p_if_ge_branchless(y2.mul_raw(y).limbs)
    }

    #[inline]
    fn pow_pm3d4(x: Fp208) -> Fp208 {
        let x204 = p208_pow_2m1_204_raw(x);
        let y = x204.mul_raw(x);
        let y2 = y.sqr_raw();
        Fp208::sub_p_if_ge_branchless(y2.mul_raw(x204).limbs)
    }

    #[inline]
    fn inv_fp(x: Fp208) -> Fp208 {
        let x204 = p208_pow_2m1_204_raw(x);
        let y = x204.mul_raw(x);
        let pm3d4 = y.sqr_raw().mul_raw(x204);
        Fp208::sub_p_if_ge_branchless(pm3d4.sqr_raw().sqr_raw().mul_raw(x).limbs)
    }
}

// ---- Profile B: P251_C5 = 5 * 2^248 - 1 (Exact SQIsign-I prime!) ----

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct P251Spec;
pub type Fp251 = Fp4<P251Spec>;
#[allow(non_camel_case_types)]
pub type Fp251_2 = Fp4_2<P251Spec>;

#[inline]
fn p251_pow_2m1_246_raw(x1: Fp251) -> Fp251 {
    #[inline(always)]
    fn sqr_n(mut v: Fp251, n: usize) -> Fp251 {
        for _ in 0..n {
            v = v.sqr_raw();
        }
        v
    }
    let x2 = x1.sqr_raw().mul_raw(x1);
    let x3 = x2.sqr_raw().mul_raw(x1);
    let x6 = sqr_n(x3, 3).mul_raw(x3);
    let x12 = sqr_n(x6, 6).mul_raw(x6);
    let x15 = sqr_n(x12, 3).mul_raw(x3);
    let x30 = sqr_n(x15, 15).mul_raw(x15);
    let x60 = sqr_n(x30, 30).mul_raw(x30);
    let x120 = sqr_n(x60, 60).mul_raw(x60);
    let x123 = sqr_n(x120, 3).mul_raw(x3);
    sqr_n(x123, 123).mul_raw(x123)
}

impl Fp4Spec for P251Spec {
    const NAME: &'static str = "P251_C5 (5*2^248 - 1)";
    const PRIME_F: usize = 248;
    const PRIME_C: u64 = 5;
    const P: [u64; 4] = [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x04ffffffffffffff];
    const P3_P1: u64 = 0x0500_0000_0000_0000;
    const R1: [u64; 4] = [0x0000000000000033, 0x0000000000000000, 0x0000000000000000, 0x0100000000000000];
    const R2: [u64; 4] = [0x3333333333333d70, 0x3333333333333333, 0x3333333333333333, 0x0333333333333333];
    const INV2_M: [u64; 4] = [0x0000000000000019, 0x0000000000000000, 0x0000000000000000, 0x0300000000000000];

    #[inline(always)]
    fn reduce_top_limb(s3: u64) -> (u64, u64) {
        let top = s3 >> 56;
        let q = (top * 205) >> 10;
        let r_top = top - 5 * q;
        let r3 = (r_top << 56) | (s3 & 0x00ff_ffff_ffff_ffff);
        (q, r3)
    }

    #[inline]
    fn pow_pp1d4(mut y: Fp251) -> Fp251 {
        for _ in 0..246 {
            y = y.sqr_raw();
        }
        let y4 = y.sqr_raw().sqr_raw();
        Fp251::sub_p_if_ge_branchless(y4.mul_raw(y).limbs)
    }

    #[inline]
    fn pow_pm3d4(x: Fp251) -> Fp251 {
        let x246 = p251_pow_2m1_246_raw(x);
        let y = x246.mul_raw(x);
        let y4 = y.sqr_raw().sqr_raw();
        Fp251::sub_p_if_ge_branchless(y4.mul_raw(x246).limbs)
    }

    #[inline]
    fn inv_fp(x: Fp251) -> Fp251 {
        let x246 = p251_pow_2m1_246_raw(x);
        let y = x246.mul_raw(x);
        let pm3d4 = y.sqr_raw().sqr_raw().mul_raw(x246);
        Fp251::sub_p_if_ge_branchless(pm3d4.sqr_raw().sqr_raw().mul_raw(x).limbs)
    }
}

// ============================================================================
// 3. Constant-Time Montgomery Ladder on E_0: y^2 = x^3 + x (A = 0, B = 1)
// ============================================================================

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct CtEcPt<S: Fp4Spec> {
    pub x: Fp4_2<S>,
    pub y: Fp4_2<S>,
    /// `u64::MAX` if point at infinity `O`, `0` if finite affine point.
    pub is_inf: u64,
}

impl<S: Fp4Spec> CtEcPt<S> {
    pub const INFINITY: Self = Self {
        x: Fp4_2::ZERO,
        y: Fp4_2::ZERO,
        is_inf: MASK_TRUE,
    };

    #[inline(always)]
    pub const fn affine(x: Fp4_2<S>, y: Fp4_2<S>) -> Self {
        Self { x, y, is_inf: MASK_FALSE }
    }

    pub fn to_option(self) -> Option<(Fp4_2<S>, Fp4_2<S>)> {
        if self.is_inf == MASK_TRUE {
            None
        } else {
            Some((self.x, self.y))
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
struct MontXZ<S: Fp4Spec> {
    x: Fp4_2<S>,
    z: Fp4_2<S>,
}

impl<S: Fp4Spec> MontXZ<S> {
    #[inline(always)]
    fn ct_cswap(mask: u64, a: &mut Self, b: &mut Self) {
        Fp4_2::ct_cswap(mask, &mut a.x, &mut b.x);
        Fp4_2::ct_cswap(mask, &mut a.z, &mut b.z);
    }
}

/// Montgomery projective doubling on `E_0: y^2 = x^3 + x` (`A = 0`, `(A+2)/4 = 1/2`):
///   `X_{2P} = (X + Z)^2 * (X - Z)^2`
///   `Z_{2P} = 4XZ * ((X - Z)^2 + (1/2) * 4XZ) = 4XZ * (X^2 + Z^2)`
/// Cost: 2S + 3M in `F_{p^2}`, ZERO branches!
#[inline(always)]
fn xdbl_a0<S: Fp4Spec>(p: MontXZ<S>) -> MontXZ<S> {
    let t0 = p.x.add(p.z).sqr();
    let t1 = p.x.sub(p.z).sqr();
    let t2 = t0.sub(t1); // 4*X*Z
    let x_out = t0.mul(t1);
    let z_out = t2.mul(t1.add(t2.mul(Fp4_2::inv2())));
    MontXZ { x: x_out, z: z_out }
}

/// Montgomery projective differential addition on `E_0` with affine difference `P - Q = (x_diff : 1)`:
///   `X_{P+Q} = (DA + CB)^2`
///   `Z_{P+Q} = x_diff * (DA - CB)^2`
/// Cost: 2S + 3M in `F_{p^2}`, ZERO branches!
#[inline(always)]
fn xadd_a0<S: Fp4Spec>(p: MontXZ<S>, q: MontXZ<S>, x_diff: Fp4_2<S>) -> MontXZ<S> {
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

/// Fixed 251-bit constant-time projective Montgomery ladder on `E_0(F_{p^2}): y^2 = x^3 + x`,
/// with constant-time Okeya–Sakurai `y`-coordinate recovery and branchless edge-case handling!
///
/// - Always executes **exactly 251 iterations** (1 `ct_cswap` + 1 `xADD` + 1 `xDBL` per bit).
/// - ZERO branches on secret scalar bits (`scalar[0..4]`) or intermediate point states.
pub fn ct_e0_montgomery_ladder<S: Fp4Spec>(scalar: [u64; 4], p: CtEcPt<S>) -> CtEcPt<S> {
    let mut r0 = MontXZ { x: Fp4_2::ONE, z: Fp4_2::ZERO };
    let mut r1 = MontXZ { x: p.x, z: Fp4_2::ONE };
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

    // Okeya–Sakurai exact projective y-recovery for E_0 (A = 0, B = 1):
    //   2 * y_P * Z1^2 * Z2 * y1 = (X1 + x_P*Z1)*(X1*x_P + Z1)*Z2 - (X1 - x_P*Z1)^2 * X2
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
    let inv_z = z_den.inv(); // constant-time fixed addition chain; 0.inv() == 0

    let mut out_x = x_num.mul(inv_z);
    let mut out_y = y_num.mul(inv_z);

    // Branchless edge-case handling:
    let r0_inf = r0.z.ct_is_zero();
    let r1_inf = r1.z.ct_is_zero();
    let p_2tor = p.y.ct_is_zero();

    // Case A: r1 == O and r0 != O => (k + 1)P = O => kP = -P = (p.x, -p.y)!
    let is_neg_p = ct_mask_barrier(r1_inf & (!r0_inf) & (!p_2tor));
    Fp4_2::ct_cmov(is_neg_p, &mut out_x, p.x);
    Fp4_2::ct_cmov(is_neg_p, &mut out_y, p.y.neg());

    // Case B: P is a 2-torsion point (y_P == 0) => kP = P if k is odd, else O.
    let k_odd = ct_mask_barrier((scalar[0] & 1).wrapping_neg());
    let tor2_finite = ct_mask_barrier(p_2tor & k_odd);
    Fp4_2::ct_cmov(tor2_finite, &mut out_x, p.x);
    Fp4_2::ct_cmov(tor2_finite, &mut out_y, Fp4_2::ZERO);

    let normal_inf = r0_inf;
    let tor2_inf = ct_mask_barrier(!k_odd);
    let mut out_inf = ct_mask_barrier(
        (tor2_inf & p_2tor) | (normal_inf & (!p_2tor)) | p.is_inf,
    );
    // Clear coordinates when infinity so representation is canonical!
    Fp4_2::ct_cmov(out_inf, &mut out_x, Fp4_2::ZERO);
    Fp4_2::ct_cmov(out_inf, &mut out_y, Fp4_2::ZERO);
    out_inf = ct_mask_barrier(out_inf);

    CtEcPt {
        x: out_x,
        y: out_y,
        is_inf: out_inf,
    }
}

// ============================================================================
// 4. Variable-Time Reference Double-and-Add on E_0 (Exact Replica of `ec_mul_bi`)
// ============================================================================

#[inline]
fn jac_dbl<S: Fp4Spec>(p: (Fp4_2<S>, Fp4_2<S>, Fp4_2<S>)) -> (Fp4_2<S>, Fp4_2<S>, Fp4_2<S>) {
    let (x1, y1, z1) = p;
    if z1.is_zero() || y1.is_zero() {
        return (Fp4_2::ONE, Fp4_2::ONE, Fp4_2::ZERO);
    }
    let xx = x1.sqr();
    let yy = y1.sqr();
    let yyyy = yy.sqr();
    let zz = z1.sqr();
    let zzzz = zz.sqr();
    let s = x1.mul(yy).double().double();
    let m = xx.double().add(xx).add(zzzz);
    let x3 = m.sqr().sub(s.double());
    let y3 = m.mul(s.sub(x3)).sub(yyyy.double().double().double());
    let z3 = y1.mul(z1).double();
    (x3, y3, z3)
}

#[inline]
fn jac_add_affine<S: Fp4Spec>(
    p: (Fp4_2<S>, Fp4_2<S>, Fp4_2<S>),
    q: (Fp4_2<S>, Fp4_2<S>),
) -> (Fp4_2<S>, Fp4_2<S>, Fp4_2<S>) {
    let (x1, y1, z1) = p;
    let (x2, y2) = q;
    if z1.is_zero() {
        return (x2, y2, Fp4_2::ONE);
    }
    let z1z1 = z1.sqr();
    let u2 = x2.mul(z1z1);
    let s2 = y2.mul(z1).mul(z1z1);
    let h = u2.sub(x1);
    let r = s2.sub(y1);
    if h.is_zero() {
        if r.is_zero() {
            return jac_dbl(p);
        }
        return (Fp4_2::ONE, Fp4_2::ONE, Fp4_2::ZERO);
    }
    let hh = h.sqr();
    let hhh = h.mul(hh);
    let v = x1.mul(hh);
    let x3 = r.sqr().sub(hhh).sub(v.double());
    let y3 = r.mul(v.sub(x3)).sub(y1.mul(hhh));
    let z3 = z1.mul(h);
    (x3, y3, z3)
}

#[inline]
fn jac_to_affine<S: Fp4Spec>(
    p: (Fp4_2<S>, Fp4_2<S>, Fp4_2<S>),
) -> Option<(Fp4_2<S>, Fp4_2<S>)> {
    let (x, y, z) = p;
    if z.is_zero() {
        return None;
    }
    let inv_z = z.inv();
    let iz2 = inv_z.sqr();
    let iz3 = iz2.mul(inv_z);
    Some((x.mul(iz2), y.mul(iz3)))
}

fn scalar_bit_len(n: [u64; 4]) -> usize {
    for i in (0..4).rev() {
        if n[i] != 0 {
            return i * 64 + (64 - n[i].leading_zeros() as usize);
        }
    }
    0
}

/// Variable-time double-and-add scalar multiplication on `E_0(F_{p^2})`,
/// matching `e2e_rust_signer.rs::E0Surface::ec_mul_bi` (`if bit == 1`, dynamic `bit_len`).
pub fn vt_e0_ec_mul<S: Fp4Spec>(
    scalar: [u64; 4],
    p: Option<(Fp4_2<S>, Fp4_2<S>)>,
) -> Option<(Fp4_2<S>, Fp4_2<S>)> {
    let bits = scalar_bit_len(scalar);
    if bits == 0 {
        return None;
    }
    let (px, py) = p?;
    let mut acc = (Fp4_2::ONE, Fp4_2::ONE, Fp4_2::ZERO);
    for i in (0..bits).rev() {
        acc = jac_dbl(acc);
        if ((scalar[i >> 6] >> (i & 63)) & 1) != 0 {
            acc = jac_add_affine(acc, (px, py));
        }
    }
    jac_to_affine(acc)
}

/// Deterministically sample a non-trivial affine point of full `2^f`-torsion order on `E_0(F_{p^2})`.
pub fn sample_e0_torsion_point<S: Fp4Spec>(seed: u64) -> CtEcPt<S> {
    let mut st = seed ^ 0xd1b5_4a32_d192_ed03;
    let mut nxt = || -> u64 {
        st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        st ^ (st >> 33)
    };
    loop {
        let c0 = Fp4::<S>::from_raw([nxt(), nxt(), nxt(), nxt() & (S::P[3] >> 1)]);
        let c1 = Fp4::<S>::from_raw([nxt(), nxt(), nxt(), nxt() & (S::P[3] >> 1)]);
        let x = Fp4_2 { c0, c1 };
        let rhs = x.sqr().mul(x).add(x);
        let Some(y) = rhs.sqrt_public() else { continue };
        // Clear cofactor c = 3 (P208_C3) or c = 5 (P251_C5)
        let Some((px, py)) = vt_e0_ec_mul([S::PRIME_C, 0, 0, 0], Some((x, y))) else {
            continue;
        };
        // Check point has exact order 2^f (2^{f-1} * P != O)
        let mut cur = (px, py, Fp4_2::ONE);
        for _ in 0..(S::PRIME_F - 1) {
            cur = jac_dbl(cur);
        }
        if !cur.2.is_zero() {
            return CtEcPt::affine(px, py);
        }
    }
}
