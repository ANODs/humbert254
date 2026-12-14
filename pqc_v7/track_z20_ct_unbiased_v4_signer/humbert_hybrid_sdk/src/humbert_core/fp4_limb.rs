// fp4_limb.rs
// High-speed 4-limb [u64; 4] Pure Safe Rust Montgomery Field Engine for HumbertSign-2D v3:
//   - Profile A: P199_C45 = 45 * 2^193 - 1 = 90 * 2^192 - 1 (199b, 25B/limb, pk=100B, pk+sig=295..296B!)
//   - Profile B: P251_C5  = 5 * 2^248 - 1 (251b, 32B/limb, pk=128B, pk+sig=372B, exact SQIsign-I prime!)
//
// Features:
//   - Zero unsafe, zero external crates, zero hardware division instructions in field ops!
//   - Exploits P + 1 = P3_P1 * 2^192 => -P^{-1} == +1 (mod 2^64) => 4-step Montgomery reduction
//     with ZERO 64x64 N_PRIME muls!
//   - Constant-time branchless add/sub/neg/double/sub_p_if_ge/reduce_4limb!
//   - Lazy-reduction Karatsuba F_{p^2} mul & sqr + zero-reduction 4-stage lazy WHT-16!
//   - 2-way & 4-way ILP batch F_{p^2} sqrt + optimal addition chains + 0-loop cbrt!

use std::cmp::Ordering;
use std::fmt::Debug;
use std::marker::PhantomData;
use ct_zeroize::Zeroize;
use crate::humbert_core::ct_bigint::{ct_is_zero_u64, ct_mask_barrier, MASK_TRUE};
use crate::humbert_core::field_trait::FieldExt2;

// ============================================================================
// 1. Shared Low-Level 4-Limb & 8-Limb Comba Arithmetic
// ============================================================================

#[inline(always)]
pub(crate) fn add4_unreduced(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    let s0 = (a[0] as u128) + (b[0] as u128);
    let s1 = (a[1] as u128) + (b[1] as u128) + (s0 >> 64);
    let s2 = (a[2] as u128) + (b[2] as u128) + (s1 >> 64);
    let s3 = a[3]
        .wrapping_add(b[3])
        .wrapping_add((s2 >> 64) as u64);
    [s0 as u64, s1 as u64, s2 as u64, s3]
}

/// Computes `a + (kp - b)` with ZERO branches and ZERO underflow whenever `b < kp`.
#[inline(always)]
pub(crate) fn sub4_biased(a: [u64; 4], b: [u64; 4], kp: [u64; 4]) -> [u64; 4] {
    let d0 = (kp[0] as u128).wrapping_sub(b[0] as u128);
    let d1 = (kp[1] as u128).wrapping_sub(b[1] as u128).wrapping_sub(d0 >> 127);
    let d2 = (kp[2] as u128).wrapping_sub(b[2] as u128).wrapping_sub(d1 >> 127);
    let d3 = kp[3].wrapping_sub(b[3]).wrapping_sub((d2 >> 127) as u64);
    add4_unreduced(a, [d0 as u64, d1 as u64, d2 as u64, d3])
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

/// Exact 4x4 -> 8-limb multiplication (full 256x256 -> 512-bit Comba).
#[inline(always)]
pub(crate) fn mul_wide_8(a: [u64; 4], b: [u64; 4]) -> [u64; 8] {
    let (a0, a1, a2, a3) = (a[0] as u128, a[1] as u128, a[2] as u128, a[3] as u128);
    let (b0, b1, b2, b3) = (b[0] as u128, b[1] as u128, b[2] as u128, b[3] as u128);

    // Row 0
    let p00 = a0 * b0;
    let p01 = a0 * b1 + (p00 >> 64);
    let p02 = a0 * b2 + (p01 >> 64);
    let p03 = a0 * b3 + (p02 >> 64);
    let t0 = p00 as u64;
    let mut t1 = p01 as u64;
    let mut t2 = p02 as u64;
    let mut t3 = p03 as u64;
    let mut t4 = (p03 >> 64) as u64;

    // Row 1
    let p10 = a1 * b0 + (t1 as u128);
    t1 = p10 as u64;
    let p11 = a1 * b1 + (t2 as u128) + (p10 >> 64);
    t2 = p11 as u64;
    let p12 = a1 * b2 + (t3 as u128) + (p11 >> 64);
    t3 = p12 as u64;
    let p13 = a1 * b3 + (t4 as u128) + (p12 >> 64);
    t4 = p13 as u64;
    let mut t5 = (p13 >> 64) as u64;

    // Row 2
    let p20 = a2 * b0 + (t2 as u128);
    t2 = p20 as u64;
    let p21 = a2 * b1 + (t3 as u128) + (p20 >> 64);
    t3 = p21 as u64;
    let p22 = a2 * b2 + (t4 as u128) + (p21 >> 64);
    t4 = p22 as u64;
    let p23 = a2 * b3 + (t5 as u128) + (p22 >> 64);
    t5 = p23 as u64;
    let mut t6 = (p23 >> 64) as u64;

    // Row 3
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

/// Exact 4-limb -> 8-limb squaring (only 10 64x64 muls instead of 16!).
#[inline(always)]
pub(crate) fn sqr_wide_8(a: [u64; 4]) -> [u64; 8] {
    let (a0, a1, a2, a3) = (a[0] as u128, a[1] as u128, a[2] as u128, a[3] as u128);

    // Off-diagonal products: a0*a1, a0*a2, a0*a3, a1*a2, a1*a3, a2*a3
    let p01 = a0 * a1;
    let p02 = a0 * a2 + (p01 >> 64);
    let p03 = a0 * a3 + (p02 >> 64);
    let r1 = p01 as u64;
    let mut r2 = p02 as u64;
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

    // Double off-diagonals
    let d1 = r1 << 1;
    let d2 = (r2 << 1) | (r1 >> 63);
    let d3 = (r3 << 1) | (r2 >> 63);
    let d4 = (r4 << 1) | (r3 >> 63);
    let d5 = (r5 << 1) | (r4 >> 63);
    let d6 = (r6 << 1) | (r5 >> 63);
    let d7 = r6 >> 63;

    // Add diagonals a_i^2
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

    let _ = &mut r2;
    [t0, t1, t2, t3, t4, t5, t6, t7]
}

#[inline(always)]
fn add_wide_8(a: [u64; 8], b: [u64; 8]) -> [u64; 8] {
    let mut out = [0u64; 8];
    let mut carry = 0u128;
    for i in 0..8 {
        let s = (a[i] as u128) + (b[i] as u128) + carry;
        out[i] = s as u64;
        carry = s >> 64;
    }
    out
}

#[inline(always)]
fn sub_wide_8(a: [u64; 8], b: [u64; 8]) -> [u64; 8] {
    let mut out = [0u64; 8];
    let mut borrow = 0u128;
    for i in 0..8 {
        let d = (a[i] as u128).wrapping_sub(b[i] as u128).wrapping_sub(borrow);
        out[i] = d as u64;
        borrow = d >> 127;
    }
    out
}

/// Branchless `p0 - p1` if `p0 >= p1`, else `p0 - p1 + 2^256 * P`!
/// Precondition: `p0 < 2^256 * P` and `p1 < 2^256 * P`.
/// Postcondition: `0 <= out < 2^256 * P`, so `mont_reduce_8_raw(out) < 2 * P` (ZERO `reduce_4limb` needed!).
#[inline(always)]
fn sub_wide_8_cond_rp(p0: [u64; 8], p1: [u64; 8], p: [u64; 4]) -> [u64; 8] {
    let mut out = [0u64; 8];
    let mut borrow = 0u128;
    for i in 0..8 {
        let d = (p0[i] as u128).wrapping_sub(p1[i] as u128).wrapping_sub(borrow);
        out[i] = d as u64;
        borrow = d >> 127;
    }
    let mask = core::hint::black_box((borrow as u64).wrapping_neg());
    let s4 = (out[4] as u128) + ((p[0] & mask) as u128);
    let s5 = (out[5] as u128) + ((p[1] & mask) as u128) + (s4 >> 64);
    let s6 = (out[6] as u128) + ((p[2] & mask) as u128) + (s5 >> 64);
    let s7 = out[7]
        .wrapping_add(p[3] & mask)
        .wrapping_add((s6 >> 64) as u64);
    [out[0], out[1], out[2], out[3], s4 as u64, s5 as u64, s6 as u64, s7]
}

// ============================================================================
// 2. Const-Trait Profile Specification for 4-Limb Primes P = P3_P1 * 2^192 - 1
// ============================================================================

pub trait Fp4Spec: Copy + Clone + Debug + PartialEq + Eq + Default + 'static {
    const NAME: &'static str;
    const PROFILE_ID: &'static str;
    const NBYTES_FP: usize;
    const PRIME_F: usize;
    const PRIME_C: u64;
    const E_COM_1: usize;
    const E_COM_2: usize;
    const E_COM: usize;
    const E_VER_BASE: usize;
    const NU_RATIO_CAP: f64;
    const P_DEC: &'static str;

    const P: [u64; 4];
    const P2: [u64; 4];
    const P4: [u64; 4];
    const P8: [u64; 4];
    const P16: [u64; 4];
    /// P + 1 = P3_P1 * 2^192
    const P3_P1: u64;
    /// True iff `1024 * P >= 2^256` (so `sqr_lazy` needs `mont_reduce_8_lazy` instead of `mont_reduce_8`).
    const LAZY_SQR_NEEDS_FULL_RED: bool;

    const R1: [u64; 4];
    const R2: [u64; 4];
    const INV2_M: [u64; 4];
    const INV3_M: [u64; 4];
    const INV4_M: [u64; 4];
    const INV27_M: [u64; 4];
    const OM0_M: [u64; 4];
    const OM1_M: [u64; 4];
    const OM2_0_M: [u64; 4];
    const OM2_1_M: [u64; 4];

    /// Branchless division-free quotient & remainder of `s3` modulo `P3_P1` (i.e. `s3 * 2^192 mod P`).
    /// Returns `(q, rem_limb3)` such that `s3 * 2^192 == rem_limb3 * 2^192 + q (mod P)` and `rem_limb3 < P3_P1`.
    fn reduce_top_limb(s3: u64) -> (u64, u64);

    /// Branchless division-free quotient & remainder of `p3: u128 < P3_P1 * 2^58` modulo `P3_P1`.
    /// Used by fast direct `Fp4::mul_small_u64` (4 muls + 1 Barrett mul, ZERO R2 Mont mul!).
    fn reduce_top_u128(p3: u128) -> (u64, u64);

    /// Optimal addition chain for x^{(p+1)/4} in F_p.
    fn pow_pp1d4(x: Fp4<Self>) -> Fp4<Self>;
    /// Optimal addition chain for x^{(p-3)/4} in F_p.
    fn pow_pm3d4(x: Fp4<Self>) -> Fp4<Self>;
    /// Optimal addition chain for x^{p-2} = x^{-1} in F_p.
    fn inv_fp(x: Fp4<Self>) -> Fp4<Self>;
    /// 2-way ILP pow_pp1d4.
    fn pow_pp1d4_2(x: [Fp4<Self>; 2]) -> [Fp4<Self>; 2];
    /// 2-way ILP pow_pm3d4.
    fn pow_pm3d4_2(x: [Fp4<Self>; 2]) -> [Fp4<Self>; 2];
    /// 3-way ILP pow_pm3d4 (used for fused `sqrt_batch_2_with_prod_inv`).
    fn pow_pm3d4_3(x: [Fp4<Self>; 3]) -> [Fp4<Self>; 3];
    /// 4-way ILP pow_pp1d4.
    fn pow_pp1d4_4(x: [Fp4<Self>; 4]) -> [Fp4<Self>; 4];
    /// 4-way ILP pow_pm3d4.
    fn pow_pm3d4_4(x: [Fp4<Self>; 4]) -> [Fp4<Self>; 4];
    /// 5-way ILP pow_pm3d4 (used for fused `sqrt_batch_4_plus_inv`).
    fn pow_pm3d4_5(x: [Fp4<Self>; 5]) -> [Fp4<Self>; 5];
    /// 0-loop cbrt in F_{p^2}, returning `(r, r^{-1})` for nonzero `a` (ZERO extra inv!).
    fn cbrt_with_inv_fp2(a: Fp4_2<Self>) -> Option<(Fp4_2<Self>, Fp4_2<Self>)>;
    /// 0-loop cbrt in F_{p^2}.
    fn cbrt_fp2(a: Fp4_2<Self>) -> Option<Fp4_2<Self>> {
        if a.is_zero() {
            return Some(Fp4_2::ZERO);
        }
        Self::cbrt_with_inv_fp2(a).map(|(r, _)| r)
    }
    /// Raise F_{p^2} element to PRIME_C.
    fn pow_cofactor_fp2(x: Fp4_2<Self>) -> Fp4_2<Self>;
}

// ============================================================================
// 3. Generic 4-Limb Montgomery F_p and F_{p^2}
// ============================================================================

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
    pub fn is_zero(self) -> bool {
        (self.limbs[0] | self.limbs[1] | self.limbs[2] | self.limbs[3]) == 0
    }

    #[inline(always)]
    pub fn ct_is_zero(self) -> u64 {
        ct_is_zero_u64(self.limbs[0] | self.limbs[1] | self.limbs[2] | self.limbs[3])
    }

    #[inline(always)]
    pub fn ct_eq(self, rhs: Self) -> u64 {
        ct_is_zero_u64(
            (self.limbs[0] ^ rhs.limbs[0])
                | (self.limbs[1] ^ rhs.limbs[1])
                | (self.limbs[2] ^ rhs.limbs[2])
                | (self.limbs[3] ^ rhs.limbs[3]),
        )
    }

    #[inline(always)]
    pub fn ct_cmov(mask: u64, dst: &mut Self, src: Self) {
        let m = ct_mask_barrier(mask);
        for i in 0..4 {
            dst.limbs[i] ^= (dst.limbs[i] ^ src.limbs[i]) & m;
        }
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
    pub fn ct_select(mask: u64, if_true: Self, if_false: Self) -> Self {
        let m = ct_mask_barrier(mask);
        Self::from_mont_limbs([
            if_false.limbs[0] ^ ((if_true.limbs[0] ^ if_false.limbs[0]) & m),
            if_false.limbs[1] ^ ((if_true.limbs[1] ^ if_false.limbs[1]) & m),
            if_false.limbs[2] ^ ((if_true.limbs[2] ^ if_false.limbs[2]) & m),
            if_false.limbs[3] ^ ((if_true.limbs[3] ^ if_false.limbs[3]) & m),
        ])
    }

    /// Truly constant-time branchless reduction for `0 <= r < 2*P`:
    /// Since `P = P3_P1 * 2^192 - 1`, `r >= P <=> r + 1 >= P3_P1 * 2^192`,
    /// and `r - P = (r + 1) - P3_P1 * 2^192`!
    #[inline(always)]
    pub fn sub_p_if_ge_branchless(r: [u64; 4]) -> Self {
        let d0 = (r[0] as u128) + 1;
        let d1 = (r[1] as u128) + (d0 >> 64);
        let d2 = (r[2] as u128) + (d1 >> 64);
        let d3 = (r[3] as u128) + (d2 >> 64);
        let diff = d3.wrapping_sub(S::P3_P1 as u128);
        let mask = core::hint::black_box(((diff >> 127) as u64).wrapping_sub(1));
        let d3_sub = diff as u64;
        Self::from_mont_limbs([
            ((d0 as u64) & mask) | (r[0] & !mask),
            ((d1 as u64) & mask) | (r[1] & !mask),
            ((d2 as u64) & mask) | (r[2] & !mask),
            (d3_sub & mask) | (r[3] & !mask),
        ])
    }

    /// Branchless exact reduction of ANY `[u64; 4]` modulo `P = P3_P1 * 2^192 - 1`!
    #[inline(always)]
    pub fn reduce_4limb(s: [u64; 4]) -> Self {
        let (q, r3) = S::reduce_top_limb(s[3]);
        let d0 = (s[0] as u128) + (q as u128);
        let d1 = (s[1] as u128) + (d0 >> 64);
        let d2 = (s[2] as u128) + (d1 >> 64);
        let d3 = r3.wrapping_add((d2 >> 64) as u64);
        Self::sub_p_if_ge_branchless([d0 as u64, d1 as u64, d2 as u64, d3])
    }

    /// Unreduced 4-step Montgomery reduction on 8-limb `t` with ZERO N_PRIME muls!
    /// Exact for ALL `T < 2^256 * P` (outputs `[0, 2*P)`), and also safe for lazy `T < 2^511`
    /// when followed by `reduce_4limb`!
    #[inline(always)]
    pub(crate) fn mont_reduce_8_raw(t: [u64; 8]) -> [u64; 4] {
        let k = S::P3_P1 as u128;
        let u3 = (t[3] as u128) + (t[0] as u128) * k;
        let u4 = (t[4] as u128) + (t[1] as u128) * k + (u3 >> 64);
        let u5 = (t[5] as u128) + (t[2] as u128) * k + (u4 >> 64);
        let u6 = (t[6] as u128) + ((u3 as u64) as u128) * k + (u5 >> 64);
        let u7 = t[7].wrapping_add((u6 >> 64) as u64);
        [u4 as u64, u5 as u64, u6 as u64, u7]
    }

    #[inline(always)]
    pub(crate) fn mont_reduce_8(t: [u64; 8]) -> Self {
        Self::sub_p_if_ge_branchless(Self::mont_reduce_8_raw(t))
    }

    #[inline(always)]
    pub(crate) fn mont_reduce_8_lazy(t: [u64; 8]) -> Self {
        Self::reduce_4limb(Self::mont_reduce_8_raw(t))
    }

    /// Unreduced Montgomery multiply on `[0, 2*P) -> [0, 2*P)` (ZERO final sub_p!).
    #[inline]
    pub(crate) fn mul_raw(self, rhs: Self) -> Self {
        Self::from_mont_limbs(Self::mont_reduce_8_raw(mul_wide_8(self.limbs, rhs.limbs)))
    }

    /// Unreduced Montgomery squaring on `[0, 2*P) -> [0, 2*P)` (ZERO final sub_p!).
    #[inline]
    pub(crate) fn sqr_raw(self) -> Self {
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

    /// Direct 4x1-limb multiplication by `k < 2^58` in Montgomery form:
    /// ONLY 4 `u64*u64` muls + 1 Barrett mul (ZERO `R2` Mont mul, ~10x faster!).
    #[inline]
    pub(crate) fn mul_small_u64(self, k: u64) -> Self {
        let k128 = k as u128;
        let p0 = (self.limbs[0] as u128) * k128;
        let p1 = (self.limbs[1] as u128) * k128 + (p0 >> 64);
        let p2 = (self.limbs[2] as u128) * k128 + (p1 >> 64);
        let p3 = (self.limbs[3] as u128) * k128 + (p2 >> 64);
        let (q, r3) = S::reduce_top_u128(p3);
        let d0 = (p0 as u64 as u128) + (q as u128);
        let d1 = (p1 as u64 as u128) + (d0 >> 64);
        let d2 = (p2 as u64 as u128) + (d1 >> 64);
        let d3 = r3.wrapping_add((d2 >> 64) as u64);
        Self::sub_p_if_ge_branchless([d0 as u64, d1 as u64, d2 as u64, d3])
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn from_u64(v: u64) -> Self {
        if v < (1u64 << 58) {
            Self::ONE.mul_small_u64(v)
        } else {
            Self::from_mont_limbs([v, 0, 0, 0]).mul(Self::from_mont_limbs(S::R2))
        }
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn from_raw(limbs: [u64; 4]) -> Self {
        Self::from_mont_limbs(limbs).mul(Self::from_mont_limbs(S::R2))
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn to_canonical(self) -> [u64; 4] {
        Self::mont_reduce_8([
            self.limbs[0],
            self.limbs[1],
            self.limbs[2],
            self.limbs[3],
            0,
            0,
            0,
            0,
        ])
        .limbs
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn add(self, rhs: Self) -> Self {
        Self::sub_p_if_ge_branchless(add4_unreduced(self.limbs, rhs.limbs))
    }

    /// Truly constant-time branchless subtraction mod P = P3_P1 * 2^192 - 1 (u128 borrow -> ARM64 sbcs!).
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn sub(self, rhs: Self) -> Self {
        let d0 = (self.limbs[0] as u128).wrapping_sub(rhs.limbs[0] as u128);
        let d1 = (self.limbs[1] as u128).wrapping_sub(rhs.limbs[1] as u128).wrapping_sub(d0 >> 127);
        let d2 = (self.limbs[2] as u128).wrapping_sub(rhs.limbs[2] as u128).wrapping_sub(d1 >> 127);
        let d3 = (self.limbs[3] as u128).wrapping_sub(rhs.limbs[3] as u128).wrapping_sub(d2 >> 127);
        let mask = core::hint::black_box(((d3 >> 127) as u64).wrapping_neg());
        // d + P = (d - 1) + P3_P1 * 2^192
        let r0 = (d0 as u64 as u128).wrapping_sub(1);
        let r1 = (d1 as u64 as u128).wrapping_sub(r0 >> 127);
        let r2 = (d2 as u64 as u128).wrapping_sub(r1 >> 127);
        let r3 = (d3 as u64).wrapping_add(S::P3_P1).wrapping_sub((r2 >> 127) as u64);
        Self::from_mont_limbs([
            ((r0 as u64) & mask) | ((d0 as u64) & !mask),
            ((r1 as u64) & mask) | ((d1 as u64) & !mask),
            ((r2 as u64) & mask) | ((d2 as u64) & !mask),
            (r3 & mask) | ((d3 as u64) & !mask),
        ])
    }

    /// Branchless negation exploiting `P = [u64::MAX, u64::MAX, u64::MAX, P[3]]`: ZERO borrows!
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn neg(self) -> Self {
        let nz = self.limbs[0] | self.limbs[1] | self.limbs[2] | self.limbs[3];
        let mask = core::hint::black_box(((nz | nz.wrapping_neg()) >> 63).wrapping_neg());
        Self::from_mont_limbs([
            (!self.limbs[0]) & mask,
            (!self.limbs[1]) & mask,
            (!self.limbs[2]) & mask,
            S::P[3].wrapping_sub(self.limbs[3]) & mask,
        ])
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn double(self) -> Self {
        Self::sub_p_if_ge_branchless(shl1_4(self.limbs))
    }

    #[inline]
    pub fn mul_u64(self, k: u64) -> Self {
        if k < (1u64 << 58) {
            self.mul_small_u64(k)
        } else {
            self.mul(Self::from_u64(k))
        }
    }

    #[inline]
    pub fn mul_i64(self, k: i64) -> Self {
        match k {
            0 => Self::ZERO,
            1 => self,
            -1 => self.neg(),
            2 => self.double(),
            -2 => self.double().neg(),
            3 => self.double().add(self),
            -3 => self.double().add(self).neg(),
            4 => self.double().double(),
            -4 => self.double().double().neg(),
            _ if k > 0 => self.mul_u64(k as u64),
            _ => self.mul_u64(k.unsigned_abs()).neg(),
        }
    }

    #[inline]
    pub fn pow_pp1d4(self) -> Self {
        S::pow_pp1d4(self)
    }

    #[inline]
    pub fn pow_pm3d4(self) -> Self {
        S::pow_pm3d4(self)
    }

    #[inline]
    pub fn inv(self) -> Self {
        S::inv_fp(self)
    }

    /// 4-bit fixed-window exponentiation for arbitrary 256-bit exponent (ZERO intermediate sub_p!).
    pub fn pow_limbs_w4(self, exp: [u64; 4]) -> Self {
        let mut tbl = [Self::ONE; 16];
        tbl[1] = self;
        for i in 2..16 {
            tbl[i] = tbl[i - 1].mul_raw(self);
        }
        let mut acc = Self::ONE;
        let mut started = false;
        let top_limb = if exp[3] != 0 {
            3
        } else if exp[2] != 0 {
            2
        } else if exp[1] != 0 {
            1
        } else {
            0
        };
        for limb_idx in (0..=top_limb).rev() {
            let w = exp[limb_idx];
            let start_nib = if limb_idx == top_limb {
                if w == 0 { 0 } else { (63 - w.leading_zeros() as usize) / 4 }
            } else {
                15
            };
            for nib in (0..=start_nib).rev() {
                if started {
                    acc = acc.sqr_raw().sqr_raw().sqr_raw().sqr_raw();
                }
                let d = ((w >> (nib * 4)) & 0xf) as usize;
                if d != 0 {
                    acc = if started { acc.mul_raw(tbl[d]) } else { tbl[d] };
                    started = true;
                }
            }
        }
        Self::sub_p_if_ge_branchless(acc.limbs)
    }
}

impl<S: Fp4Spec> Zeroize for Fp4<S> {
    fn zeroize(&mut self) {
        self.limbs.zeroize();
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp4_2<S: Fp4Spec> {
    pub c0: Fp4<S>,
    pub c1: Fp4<S>,
}

impl<S: Fp4Spec> Zeroize for Fp4_2<S> {
    fn zeroize(&mut self) {
        self.c0.zeroize();
        self.c1.zeroize();
    }
}

impl<S: Fp4Spec> Fp4_2<S> {
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn norm_fp(self) -> Fp4<S> {
        let p0 = sqr_wide_8(self.c0.limbs);
        let p1 = sqr_wide_8(self.c1.limbs);
        Fp4::mont_reduce_8(add_wide_8(p0, p1))
    }

    /// Granger-Scott cyclotomic squaring for norm-1 elements in G_{p+1} (c0^2 + c1^2 = 1):
    /// c0' = 2*c0^2 - 1, c1' = 2*c0*c1! (Only 1 sqr + 1 mul instead of 2 full muls; ZERO sub_p on 2*c0!)
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub(crate) fn sqr_cyclotomic(self) -> Self {
        let c0_sq = self.c0.sqr();
        let new_c0 = c0_sq.double().sub(Fp4::ONE);
        let new_c1 = Fp4::mont_reduce_8(mul_wide_8(shl1_4(self.c0.limbs), self.c1.limbs));
        Self { c0: new_c0, c1: new_c1 }
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn reduce_lazy(self) -> Self {
        Self {
            c0: Fp4::reduce_4limb(self.c0.limbs),
            c1: Fp4::reduce_4limb(self.c1.limbs),
        }
    }

    #[inline]
    pub fn sqrt_batch_2_impl(vals: [Self; 2]) -> Option<[Self; 2]> {
        if vals[0].c1.is_zero() || vals[1].c1.is_zero() {
            return Some([vals[0].sqrt()?, vals[1].sqrt()?]);
        }
        let norms = [vals[0].norm_fp(), vals[1].norm_fp()];
        let rs = S::pow_pp1d4_2(norms);
        let inv2 = Fp4::from_mont_limbs(S::INV2_M);
        let mut us = [Fp4::ZERO; 2];
        for i in 0..2 {
            if rs[i].sqr() != norms[i] {
                return None;
            }
            let mut u = vals[i].c0.add(rs[i]).mul(inv2);
            if u.is_zero() {
                u = vals[i].c0.sub(rs[i]).mul(inv2);
            }
            us[i] = u;
        }
        let vs = S::pow_pm3d4_2(us);
        let mut out = [Self::ZERO; 2];
        for i in 0..2 {
            let x = us[i].mul(vs[i]);
            if x.sqr() == us[i] {
                let y = vals[i].c1.mul(inv2).mul(vs[i]);
                out[i] = Self { c0: x, c1: y };
            } else {
                let x2 = vals[i].c1.neg().mul(inv2).mul(vs[i]);
                out[i] = Self { c0: x2, c1: x };
            }
        }
        Some(out)
    }

    #[inline]
    pub fn sqrt_batch_4_impl(vals: [Self; 4]) -> Option<[Self; 4]> {
        if vals[0].c1.is_zero()
            || vals[1].c1.is_zero()
            || vals[2].c1.is_zero()
            || vals[3].c1.is_zero()
        {
            return Some([
                vals[0].sqrt()?,
                vals[1].sqrt()?,
                vals[2].sqrt()?,
                vals[3].sqrt()?,
            ]);
        }
        let norms = [
            vals[0].norm_fp(),
            vals[1].norm_fp(),
            vals[2].norm_fp(),
            vals[3].norm_fp(),
        ];
        let rs = S::pow_pp1d4_4(norms);
        let inv2 = Fp4::from_mont_limbs(S::INV2_M);
        let mut us = [Fp4::ZERO; 4];
        for i in 0..4 {
            if rs[i].sqr() != norms[i] {
                return None;
            }
            let mut u = vals[i].c0.add(rs[i]).mul(inv2);
            if u.is_zero() {
                u = vals[i].c0.sub(rs[i]).mul(inv2);
            }
            us[i] = u;
        }
        let vs = S::pow_pm3d4_4(us);
        let mut out = [Self::ZERO; 4];
        for i in 0..4 {
            let x = us[i].mul(vs[i]);
            if x.sqr() == us[i] {
                let y = vals[i].c1.mul(inv2).mul(vs[i]);
                out[i] = Self { c0: x, c1: y };
            } else {
                let x2 = vals[i].c1.neg().mul(inv2).mul(vs[i]);
                out[i] = Self { c0: x2, c1: x };
            }
        }
        Some(out)
    }

    /// Fused 2-way sqrt + `(w0 * w1)^{-1}` using 3-way ILP `pow_pm3d4_3`:
    /// Eliminates an entire sequential `Fp::inv` chain in `solve_quartic_ferrari`!
    #[inline]
    pub fn sqrt_batch_2_with_prod_inv_impl(vals: [Self; 2]) -> Option<([Self; 2], Self)> {
        if vals[0].c1.is_zero() || vals[1].c1.is_zero() {
            let ws = [vals[0].sqrt()?, vals[1].sqrt()?];
            let prod = ws[0].mul(ws[1]);
            if prod.is_zero() {
                return None;
            }
            return Some((ws, prod.inv()));
        }
        let norms = [vals[0].norm_fp(), vals[1].norm_fp()];
        let rs = S::pow_pp1d4_2(norms);
        let inv2 = Fp4::from_mont_limbs(S::INV2_M);
        let mut us = [Fp4::ZERO; 2];
        for i in 0..2 {
            if rs[i].sqr() != norms[i] || rs[i].is_zero() {
                return None;
            }
            let u = vals[i].c0.add(rs[i]).mul(inv2);
            if u.is_zero() {
                // Degenerate c0 == -r impossible when c1 != 0, safe fallback
                let ws = Self::sqrt_batch_2_impl(vals)?;
                let prod = ws[0].mul(ws[1]);
                if prod.is_zero() {
                    return None;
                }
                return Some((ws, prod.inv()));
            }
            us[i] = u;
        }
        let r_prod = rs[0].mul(rs[1]);
        let vs = S::pow_pm3d4_3([us[0], us[1], r_prod]);
        let inv_r_prod = Fp4::sub_p_if_ge_branchless(
            vs[2].sqr_raw().sqr_raw().mul_raw(r_prod).limbs,
        );
        let mut out = [Self::ZERO; 2];
        let mut flip = false;
        for i in 0..2 {
            let x = us[i].mul(vs[i]);
            if x.sqr() == us[i] {
                let y = vals[i].c1.mul(inv2).mul(vs[i]);
                out[i] = Self { c0: x, c1: y };
            } else {
                let x2 = vals[i].c1.neg().mul(inv2).mul(vs[i]);
                out[i] = Self { c0: x2, c1: x };
                flip = !flip;
            }
        }
        let w_prod = out[0].mul(out[1]);
        let inv_norm = if flip { inv_r_prod.neg() } else { inv_r_prod };
        let inv_prod = Self {
            c0: w_prod.c0.mul(inv_norm),
            c1: w_prod.c1.neg().mul(inv_norm),
        };
        debug_assert_eq!(w_prod.mul(inv_prod), Self::ONE);
        Some((out, inv_prod))
    }

    /// Fused 4-way sqrt + `to_inv.inv()` using 5-way ILP `pow_pm3d4_5`:
    /// Eliminates 106/129 sequential `Fp::inv` chains in 4D-Kani Verify and 410/494 in Sign!
    #[inline]
    pub fn sqrt_batch_4_plus_inv_impl(vals: [Self; 4], to_inv: Self) -> Option<([Self; 4], Self)> {
        if to_inv.is_zero() {
            return None;
        }
        if vals[0].c1.is_zero()
            || vals[1].c1.is_zero()
            || vals[2].c1.is_zero()
            || vals[3].c1.is_zero()
        {
            let ws = Self::sqrt_batch_4_impl(vals)?;
            return Some((ws, to_inv.inv()));
        }
        let norms = [
            vals[0].norm_fp(),
            vals[1].norm_fp(),
            vals[2].norm_fp(),
            vals[3].norm_fp(),
        ];
        let rs = S::pow_pp1d4_4(norms);
        let inv2 = Fp4::from_mont_limbs(S::INV2_M);
        let mut us = [Fp4::ZERO; 4];
        for i in 0..4 {
            if rs[i].sqr() != norms[i] {
                return None;
            }
            let mut u = vals[i].c0.add(rs[i]).mul(inv2);
            if u.is_zero() {
                u = vals[i].c0.sub(rs[i]).mul(inv2);
            }
            us[i] = u;
        }
        let n_inv = to_inv.norm_fp();
        if n_inv.is_zero() {
            return None;
        }
        let vs = S::pow_pm3d4_5([us[0], us[1], us[2], us[3], n_inv]);
        let inv_n = Fp4::sub_p_if_ge_branchless(
            vs[4].sqr_raw().sqr_raw().mul_raw(n_inv).limbs,
        );
        let res_inv = Self {
            c0: to_inv.c0.mul(inv_n),
            c1: to_inv.c1.neg().mul(inv_n),
        };
        let mut out = [Self::ZERO; 4];
        for i in 0..4 {
            let x = us[i].mul(vs[i]);
            if x.sqr() == us[i] {
                let y = vals[i].c1.mul(inv2).mul(vs[i]);
                out[i] = Self { c0: x, c1: y };
            } else {
                let x2 = vals[i].c1.neg().mul(inv2).mul(vs[i]);
                out[i] = Self { c0: x2, c1: x };
            }
        }
        Some((out, res_inv))
    }
}

#[cfg_attr(not(target_arch = "wasm32"), inline(always))]
fn cmp_limbs4(a: [u64; 4], b: [u64; 4]) -> Ordering {
    (a[3], a[2], a[1], a[0]).cmp(&(b[3], b[2], b[1], b[0]))
}

impl<S: Fp4Spec> FieldExt2 for Fp4_2<S> {
    const ZERO: Self = Self { c0: Fp4::ZERO, c1: Fp4::ZERO };
    const ONE: Self = Self { c0: Fp4::ONE, c1: Fp4::ZERO };
    const NAME: &'static str = S::NAME;
    const PROFILE_ID: &'static str = S::PROFILE_ID;
    const NBYTES_FP: usize = S::NBYTES_FP;
    const BYTE_LEN: usize = 2 * S::NBYTES_FP;
    const PRIME_F: usize = S::PRIME_F;
    const PRIME_C: u64 = S::PRIME_C;
    const E_COM_1: usize = S::E_COM_1;
    const E_COM_2: usize = S::E_COM_2;
    const E_COM: usize = S::E_COM;
    const E_VER_BASE: usize = S::E_VER_BASE;
    const NU_RATIO_CAP: f64 = S::NU_RATIO_CAP;
    const PUSH_LAZY: bool = !S::LAZY_SQR_NEEDS_FULL_RED;
    const P_LIMBS: [u64; 4] = S::P;
    const P_DEC: &'static str = S::P_DEC;

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn from_u64(v: u64) -> Self {
        Self { c0: Fp4::from_u64(v), c1: Fp4::ZERO }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn from_u64_pair(c0: u64, c1: u64) -> Self {
        Self { c0: Fp4::from_u64(c0), c1: Fp4::from_u64(c1) }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn imag_unit() -> Self {
        Self { c0: Fp4::ZERO, c1: Fp4::ONE }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn mul_imag_unit(self) -> Self {
        Self { c0: self.c1.neg(), c1: self.c0 }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn neg27_i() -> Self {
        Self { c0: Fp4::ZERO, c1: Fp4::from_u64(27).neg() }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn is_zero(self) -> bool {
        self.c0.is_zero() && self.c1.is_zero()
    }
    #[inline(always)]
    fn ct_is_zero(self) -> u64 {
        ct_mask_barrier(self.c0.ct_is_zero() & self.c1.ct_is_zero())
    }
    #[inline(always)]
    fn ct_eq(self, rhs: Self) -> u64 {
        ct_mask_barrier(self.c0.ct_eq(rhs.c0) & self.c1.ct_eq(rhs.c1))
    }
    #[inline(always)]
    fn ct_cmov(mask: u64, dst: &mut Self, src: Self) {
        Fp4::ct_cmov(mask, &mut dst.c0, src.c0);
        Fp4::ct_cmov(mask, &mut dst.c1, src.c1);
    }
    #[inline(always)]
    fn ct_cswap(mask: u64, a: &mut Self, b: &mut Self) {
        Fp4::ct_cswap(mask, &mut a.c0, &mut b.c0);
        Fp4::ct_cswap(mask, &mut a.c1, &mut b.c1);
    }
    #[inline(always)]
    fn ct_select(mask: u64, if_true: Self, if_false: Self) -> Self {
        Self {
            c0: Fp4::ct_select(mask, if_true.c0, if_false.c0),
            c1: Fp4::ct_select(mask, if_true.c1, if_false.c1),
        }
    }
    /// Branchless constant-time square root in `F_{p^2}` (`p == 3 mod 4`).
    /// Handles `c1 == 0`, `c0 == c1 == 0`, `c0 + r == 0`, and general `c1 != 0` uniformly!
    #[inline]
    fn ct_sqrt(self) -> (Self, u64) {
        let norm = self.norm_fp();
        let r = norm.pow_pp1d4();
        let norm_is_sq = r.sqr().ct_eq(norm);
        let inv2 = Fp4::from_mont_limbs(S::INV2_M);
        let u_plus = self.c0.add(r).mul(inv2);
        let u_minus = self.c0.sub(r).mul(inv2);
        let u = Fp4::ct_select(u_plus.ct_is_zero(), u_minus, u_plus);
        let v = u.pow_pm3d4();
        let x = u.mul(v);
        let u_is_sq = x.sqr().ct_eq(u);
        let y_a = self.c1.mul(inv2).mul(v);
        let x_b = y_a.neg();
        let out_c0 = Fp4::ct_select(u_is_sq, x, x_b);
        let out_c1 = Fp4::ct_select(u_is_sq, y_a, x);
        let root = Self { c0: out_c0, c1: out_c1 };
        let ok = ct_mask_barrier(norm_is_sq & root.sqr().ct_eq(self));
        (Self::ct_select(ok, root, Self::ZERO), ok)
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn add(self, rhs: Self) -> Self {
        Self { c0: self.c0.add(rhs.c0), c1: self.c1.add(rhs.c1) }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn sub(self, rhs: Self) -> Self {
        Self { c0: self.c0.sub(rhs.c0), c1: self.c1.sub(rhs.c1) }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn neg(self) -> Self {
        Self { c0: self.c0.neg(), c1: self.c1.neg() }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn double(self) -> Self {
        Self { c0: self.c0.double(), c1: self.c1.double() }
    }

    /// Lazy-reduction Karatsuba F_{p^2} multiplication: ONLY 3 wide muls + 2 mont_reduce_8 (ZERO reduce_4limb)!
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        let a0 = self.c0.limbs;
        let a1 = self.c1.limbs;
        let b0 = rhs.c0.limbs;
        let b1 = rhs.c1.limbs;
        let sa = add4_unreduced(a0, a1); // < 2*P
        let sb = add4_unreduced(b0, b1); // < 2*P
        let p0 = mul_wide_8(a0, b0);     // < P^2
        let p1 = mul_wide_8(a1, b1);     // < P^2
        let p2 = mul_wide_8(sa, sb);     // < 4*P^2
        let d0 = sub_wide_8_cond_rp(p0, p1, S::P); // < 2^256 * P
        let d1 = sub_wide_8(sub_wide_8(p2, p0), p1); // < 2*P^2 < 2^256 * P
        Self {
            c0: Fp4::mont_reduce_8(d0),
            c1: Fp4::mont_reduce_8(d1),
        }
    }

    /// Lazy-reduction F_{p^2} squaring: ONLY 2 fused Mont muls!
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn sqr(self) -> Self {
        let a0 = self.c0.limbs;
        let a1 = self.c1.limbs;
        let t0 = add4_unreduced(a0, a1);   // < 2*P
        let t1 = sub4_biased(a0, a1, S::P); // < 2*P
        let a0x2 = shl1_4(a0);             // < 2*P
        Self {
            c0: Fp4::mont_reduce_8(mul_wide_8(t0, t1)),
            c1: Fp4::mont_reduce_8(mul_wide_8(a0x2, a1)),
        }
    }

    #[inline]
    fn mul_i64(self, k: i64) -> Self {
        Self { c0: self.c0.mul_i64(k), c1: self.c1.mul_i64(k) }
    }

    #[inline]
    fn inv(self) -> Self {
        let norm = self.norm_fp();
        let inorm = norm.inv();
        Self { c0: self.c0.mul(inorm), c1: self.c1.neg().mul(inorm) }
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn frob(self) -> Self {
        Self { c0: self.c0, c1: self.c1.neg() }
    }

    fn sqrt(self) -> Option<Self> {
        let (r, ok) = self.ct_sqrt();
        if ok == MASK_TRUE {
            Some(r)
        } else {
            None
        }
    }

    #[inline]
    fn sqrt_batch_2(vals: [Self; 2]) -> Option<[Self; 2]> {
        Self::sqrt_batch_2_impl(vals)
    }

    #[inline]
    fn sqrt_batch_2_with_prod_inv(vals: [Self; 2]) -> Option<([Self; 2], Self)> {
        Self::sqrt_batch_2_with_prod_inv_impl(vals)
    }

    #[inline]
    fn sqrt_batch_4(vals: [Self; 4]) -> Option<[Self; 4]> {
        Self::sqrt_batch_4_impl(vals)
    }

    #[inline]
    fn sqrt_batch_4_plus_inv(vals: [Self; 4], to_inv: Self) -> Option<([Self; 4], Self)> {
        Self::sqrt_batch_4_plus_inv_impl(vals, to_inv)
    }

    #[inline]
    fn cbrt(self) -> Option<Self> {
        S::cbrt_fp2(self)
    }

    #[inline]
    fn cbrt_with_inv(self) -> Option<(Self, Self)> {
        S::cbrt_with_inv_fp2(self)
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn sqr_cyc(self) -> Self {
        self.sqr_cyclotomic()
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn omega() -> Self {
        Self {
            c0: Fp4::from_mont_limbs(S::OM0_M),
            c1: Fp4::from_mont_limbs(S::OM1_M),
        }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn omega2() -> Self {
        Self {
            c0: Fp4::from_mont_limbs(S::OM2_0_M),
            c1: Fp4::from_mont_limbs(S::OM2_1_M),
        }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn inv2() -> Self {
        Self { c0: Fp4::from_mont_limbs(S::INV2_M), c1: Fp4::ZERO }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn inv3() -> Self {
        Self { c0: Fp4::from_mont_limbs(S::INV3_M), c1: Fp4::ZERO }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn inv4() -> Self {
        Self { c0: Fp4::from_mont_limbs(S::INV4_M), c1: Fp4::ZERO }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn inv27() -> Self {
        Self { c0: Fp4::from_mont_limbs(S::INV27_M), c1: Fp4::ZERO }
    }

    fn canonical_sqrt5_fp() -> Self {
        let mut s5 = Fp4::<S>::from_u64(5).pow_pp1d4();
        let ns5 = s5.neg();
        if cmp_limbs4(ns5.to_canonical(), s5.to_canonical()) == Ordering::Less {
            s5 = ns5;
        }
        Self { c0: s5, c1: Fp4::ZERO }
    }

    fn pow_cofactor(self) -> Self {
        S::pow_cofactor_fp2(self)
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn hadamard_16_lazy(mut x: [Self; 16]) -> [Self; 16] {
        #[inline(always)]
        fn bfly<S: Fp4Spec>(u: Fp4_2<S>, v: Fp4_2<S>, kp: [u64; 4]) -> (Fp4_2<S>, Fp4_2<S>) {
            (
                Fp4_2 {
                    c0: Fp4::from_mont_limbs(add4_unreduced(u.c0.limbs, v.c0.limbs)),
                    c1: Fp4::from_mont_limbs(add4_unreduced(u.c1.limbs, v.c1.limbs)),
                },
                Fp4_2 {
                    c0: Fp4::from_mont_limbs(sub4_biased(u.c0.limbs, v.c0.limbs, kp)),
                    c1: Fp4::from_mont_limbs(sub4_biased(u.c1.limbs, v.c1.limbs, kp)),
                },
            )
        }
        let mut i = 0;
        while i < 16 {
            let (a, b) = bfly(x[i], x[i + 1], S::P);
            x[i] = a;
            x[i + 1] = b;
            i += 2;
        }
        let mut i = 0;
        while i < 16 {
            for j in i..(i + 2) {
                let (a, b) = bfly(x[j], x[j + 2], S::P2);
                x[j] = a;
                x[j + 2] = b;
            }
            i += 4;
        }
        let mut i = 0;
        while i < 16 {
            for j in i..(i + 4) {
                let (a, b) = bfly(x[j], x[j + 4], S::P4);
                x[j] = a;
                x[j + 4] = b;
            }
            i += 8;
        }
        for j in 0..8 {
            let (a, b) = bfly(x[j], x[j + 8], S::P8);
            x[j] = a;
            x[j + 8] = b;
        }
        x
    }

    #[inline]
    fn hadamard_16_canon(x: [Self; 16]) -> [Self; 16] {
        let mut h = Self::hadamard_16_lazy(x);
        for i in 0..16 {
            h[i] = h[i].reduce_lazy();
        }
        h
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn sqr_lazy(self) -> Self {
        let a0 = self.c0.limbs;
        let a1 = self.c1.limbs;
        let t0 = add4_unreduced(a0, a1);     // < 32*P < 2^256
        let t1 = sub4_biased(a0, a1, S::P16); // < 32*P < 2^256
        let a0x2 = shl1_4(a0);               // < 32*P < 2^256
        if S::LAZY_SQR_NEEDS_FULL_RED {
            Self {
                c0: Fp4::mont_reduce_8_lazy(mul_wide_8(t0, t1)),
                c1: Fp4::mont_reduce_8_lazy(mul_wide_8(a0x2, a1)),
            }
        } else {
            Self {
                c0: Fp4::mont_reduce_8(mul_wide_8(t0, t1)),
                c1: Fp4::mont_reduce_8(mul_wide_8(a0x2, a1)),
            }
        }
    }

    #[inline(always)]
    fn mul_lazy_canon(self, rhs: Self) -> Self {
        self.mul(rhs)
    }

    #[inline]
    fn cmp_canonical(self, rhs: Self) -> Ordering {
        let ord0 = cmp_limbs4(self.c0.to_canonical(), rhs.c0.to_canonical());
        if ord0 != Ordering::Equal {
            return ord0;
        }
        cmp_limbs4(self.c1.to_canonical(), rhs.c1.to_canonical())
    }

    fn to_bytes_vec(self) -> Vec<u8> {
        let c0 = self.c0.to_canonical();
        let c1 = self.c1.to_canonical();
        let nb = S::NBYTES_FP;
        let mut out = Vec::with_capacity(2 * nb);
        for limbs in [c0, c1] {
            let mut tmp = [0u8; 32];
            tmp[0..8].copy_from_slice(&limbs[0].to_le_bytes());
            tmp[8..16].copy_from_slice(&limbs[1].to_le_bytes());
            tmp[16..24].copy_from_slice(&limbs[2].to_le_bytes());
            tmp[24..32].copy_from_slice(&limbs[3].to_le_bytes());
            out.extend_from_slice(&tmp[..nb]);
        }
        out
    }

    fn from_wire_bytes(b: &[u8]) -> Option<Self> {
        let nb = S::NBYTES_FP;
        if b.len() != 2 * nb {
            return None;
        }
        let read_fp = |s: &[u8]| -> Option<Fp4<S>> {
            let mut tmp = [0u8; 32];
            tmp[..nb].copy_from_slice(s);
            let limbs = [
                u64::from_le_bytes(tmp[0..8].try_into().ok()?),
                u64::from_le_bytes(tmp[8..16].try_into().ok()?),
                u64::from_le_bytes(tmp[16..24].try_into().ok()?),
                u64::from_le_bytes(tmp[24..32].try_into().ok()?),
            ];
            if cmp_limbs4(limbs, S::P) != Ordering::Less {
                return None;
            }
            Some(Fp4::from_raw(limbs))
        };
        Some(Self {
            c0: read_fp(&b[..nb])?,
            c1: read_fp(&b[nb..])?,
        })
    }

    fn from_raw_limbs_pair(c0: [u64; 4], c1: [u64; 4]) -> Option<Self> {
        if cmp_limbs4(c0, S::P) != Ordering::Less || cmp_limbs4(c1, S::P) != Ordering::Less {
            return None;
        }
        Some(Self {
            c0: Fp4::from_raw(c0),
            c1: Fp4::from_raw(c1),
        })
    }
}

// ============================================================================
// 4. Profile A: P208_C3 = 3 * 2^206 - 1 = 49152 * 2^192 - 1
//    (208b = exact 26 B/limb, c = 3 minimum odd cofactor, pk=104 B, sig=202-203 B,
//     pk+sig = 306-307 B < SQIsign-384's ~320 B, 0-table 0-loop cyclotomic cbrt!)
// ============================================================================

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct P208Spec;

pub type Fp208 = Fp4<P208Spec>;
#[allow(non_camel_case_types)]
pub type Fp208_2 = Fp4_2<P208Spec>;

#[inline]
fn p208_pow_2m1_204_raw(x1: Fp208) -> (Fp208, Fp208) {
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn sqr_n(mut v: Fp208, n: usize) -> Fp208 {
        for _ in 0..n {
            v = v.sqr_raw();
        }
        v
    }
    let x2 = x1.sqr_raw().mul_raw(x1);       // 2^2 - 1
    let x3 = x2.sqr_raw().mul_raw(x1);       // 2^3 - 1
    let x6 = sqr_n(x3, 3).mul_raw(x3);       // 2^6 - 1
    let x12 = sqr_n(x6, 6).mul_raw(x6);      // 2^12 - 1
    let x24 = sqr_n(x12, 12).mul_raw(x12);   // 2^24 - 1
    let x48 = sqr_n(x24, 24).mul_raw(x24);   // 2^48 - 1
    let x51 = sqr_n(x48, 3).mul_raw(x3);     // 2^51 - 1
    let x102 = sqr_n(x51, 51).mul_raw(x51);  // 2^102 - 1
    let x204 = sqr_n(x102, 102).mul_raw(x102); // 2^204 - 1
    (x204, x2)
}

#[inline]
fn p208_pow_pm2d3(x: Fp208) -> Fp208 {
    // (p - 2)/3 = 2^206 - 1: ONLY 205S + 10M!
    let (x204, x2) = p208_pow_2m1_204_raw(x);
    Fp208::sub_p_if_ge_branchless(x204.sqr_raw().sqr_raw().mul_raw(x2).limbs)
}

#[inline]
fn p208_pow_ew_cyc(w: Fp208_2) -> Fp208_2 {
    // E_w = (2 * 2^206 + 1)/3 = 0x2aaa followed by 12 chunks of 0xaaaa, then + 1
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn sqr_n_cyc(mut v: Fp208_2, n: usize) -> Fp208_2 {
        for _ in 0..n {
            v = v.sqr_cyclotomic();
        }
        v
    }
    let w2 = w.sqr_cyclotomic();          // 2
    let w4 = w2.sqr_cyclotomic();         // 4
    let w8 = w4.sqr_cyclotomic();         // 8
    let wa = w8.mul(w2);                  // 0xa
    let waa = sqr_n_cyc(wa, 4).mul(wa);   // 0xaa
    let wa3 = sqr_n_cyc(waa, 4).mul(wa);  // 0xaaa
    let wa4 = sqr_n_cyc(waa, 8).mul(waa); // 0xaaaa
    let mut acc = sqr_n_cyc(w2, 12).mul(wa3); // 0x2aaa
    for _ in 0..12 {
        acc = sqr_n_cyc(acc, 16).mul(wa4);
    }
    acc.mul(w)
}

#[inline]
fn p208_pow_pm3d4_n<const N: usize>(x1: [Fp208; N]) -> [Fp208; N] {
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn sqr_n<const M: usize>(mut v: [Fp208; M], n: usize) -> [Fp208; M] {
        for _ in 0..n {
            for i in 0..M {
                v[i] = v[i].sqr_raw();
            }
        }
        v
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn mul_n<const M: usize>(a: [Fp208; M], b: [Fp208; M]) -> [Fp208; M] {
        let mut out = [Fp208::ZERO; M];
        for i in 0..M {
            out[i] = a[i].mul_raw(b[i]);
        }
        out
    }
    let x2 = mul_n(sqr_n(x1, 1), x1);
    let x3 = mul_n(sqr_n(x2, 1), x1);
    let x6 = mul_n(sqr_n(x3, 3), x3);
    let x12 = mul_n(sqr_n(x6, 6), x6);
    let x24 = mul_n(sqr_n(x12, 12), x12);
    let x48 = mul_n(sqr_n(x24, 24), x24);
    let x51 = mul_n(sqr_n(x48, 3), x3);
    let x102 = mul_n(sqr_n(x51, 51), x51);
    let x204 = mul_n(sqr_n(x102, 102), x102);
    let y = mul_n(x204, x1);
    let y2 = sqr_n(y, 1);
    let r = mul_n(y2, x204);
    std::array::from_fn(|i| Fp208::sub_p_if_ge_branchless(r[i].limbs))
}

impl Fp4Spec for P208Spec {
    const NAME: &'static str = "P208_C3 v4-Z20 (3*2^206 - 1, 208b=26B, c=3, 2-step E_COM=268, ZK-NIST-64 e_ver=125, pk=104B, sig=215B)";
    const PROFILE_ID: &'static str = "P208_C3";
    const NBYTES_FP: usize = 26;
    const PRIME_F: usize = 206;
    const PRIME_C: u64 = 3;
    const E_COM_1: usize = 204;
    const E_COM_2: usize = 64;
    const E_COM: usize = 268;
    const E_VER_BASE: usize = 125;
    const NU_RATIO_CAP: f64 = f64::INFINITY;
    const P_DEC: &'static str = "308532104497726132904056721729503219684262974806296224377864191";

    const P: [u64; 4] = [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x000000000000bfff];
    const P2: [u64; 4] = [0xfffffffffffffffe, 0xffffffffffffffff, 0xffffffffffffffff, 0x0000000000017fff];
    const P4: [u64; 4] = [0xfffffffffffffffc, 0xffffffffffffffff, 0xffffffffffffffff, 0x000000000002ffff];
    const P8: [u64; 4] = [0xfffffffffffffff8, 0xffffffffffffffff, 0xffffffffffffffff, 0x000000000005ffff];
    const P16: [u64; 4] = [0xfffffffffffffff0, 0xffffffffffffffff, 0xffffffffffffffff, 0x00000000000bffff];
    const P3_P1: u64 = 0xc000; // 3 * 2^14 = 49152
    const LAZY_SQR_NEEDS_FULL_RED: bool = false;

    const R1: [u64; 4] = [0x0001555555555555, 0x0000000000000000, 0x0000000000000000, 0x0000000000004000];
    const R2: [u64; 4] = [0x71c71c71c71c71c7, 0x555555571c71c71c, 0x5555555555555555, 0x0000000000001555];
    const INV2_M: [u64; 4] = [0x0000aaaaaaaaaaaa, 0x0000000000000000, 0x0000000000000000, 0x0000000000008000];
    const INV3_M: [u64; 4] = [0x5555c71c71c71c71, 0x5555555555555555, 0x5555555555555555, 0x0000000000009555];
    const INV4_M: [u64; 4] = [0x0000555555555555, 0x0000000000000000, 0x0000000000000000, 0x0000000000004000];
    const INV27_M: [u64; 4] = [0x7b426b74f0329161, 0x425ed097b425ed09, 0x5ed097b425ed097b, 0x000000000000bb42];
    const OM0_M: [u64; 4] = [0xffff555555555555, 0xffffffffffffffff, 0xffffffffffffffff, 0x0000000000003fff];
    const OM1_M: [u64; 4] = [0x0000000000000000, 0x0000000000000000, 0x0000000001000000, 0x0000000000000000];
    const OM2_0_M: [u64; 4] = [0xffff555555555555, 0xffffffffffffffff, 0xffffffffffffffff, 0x0000000000003fff];
    const OM2_1_M: [u64; 4] = [0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffeffffff, 0x000000000000bfff];

    /// Branchless exact division of `s3` by `3 * 2^14` for ALL 64-bit u64 (ZERO division instructions!).
    #[inline(always)]
    fn reduce_top_limb(s3: u64) -> (u64, u64) {
        const M3: u128 = 0x5555_5555_5555_5556;
        let top = s3 >> 14; // < 2^50
        let q = (((top as u128) * M3) >> 64) as u64;
        let r_top = top.wrapping_sub(q.wrapping_mul(3));
        let r3 = (r_top << 14) | (s3 & 0x3fff);
        (q, r3)
    }

    /// Branchless exact division of `p3 < 0xC000 * 2^58` by `3 * 2^14` (ZERO division instructions!).
    #[inline(always)]
    fn reduce_top_u128(p3: u128) -> (u64, u64) {
        const M3: u128 = 0x5555_5555_5555_5556;
        let top = p3 >> 14; // < 3 * 2^58 < 2^60 < 2^63
        let q = ((top * M3) >> 64) as u64;
        let r_top = (top as u64).wrapping_sub(q.wrapping_mul(3));
        let r3 = (r_top << 14) | ((p3 as u64) & 0x3fff);
        (q, r3)
    }

    /// (p + 1)/4 = 3 * 2^204: ONLY 205S + 1M!!
    #[inline]
    fn pow_pp1d4(mut y: Fp208) -> Fp208 {
        for _ in 0..204 {
            y = y.sqr_raw();
        }
        let y2 = y.sqr_raw();
        Fp208::sub_p_if_ge_branchless(y2.mul_raw(y).limbs)
    }

    /// (p - 3)/4 = 3 * 2^204 - 1 = 2 * 2^204 + (2^204 - 1): ONLY 204S + 11M!
    #[inline]
    fn pow_pm3d4(x: Fp208) -> Fp208 {
        let (x204, _) = p208_pow_2m1_204_raw(x);
        let y = x204.mul_raw(x);
        let y2 = y.sqr_raw();
        Fp208::sub_p_if_ge_branchless(y2.mul_raw(x204).limbs)
    }

    #[inline]
    fn inv_fp(x: Fp208) -> Fp208 {
        let (x204, _) = p208_pow_2m1_204_raw(x);
        let y = x204.mul_raw(x);
        let pm3d4 = y.sqr_raw().mul_raw(x204);
        Fp208::sub_p_if_ge_branchless(pm3d4.sqr_raw().sqr_raw().mul_raw(x).limbs)
    }

    #[inline]
    fn pow_pp1d4_2(mut y: [Fp208; 2]) -> [Fp208; 2] {
        for _ in 0..204 {
            y[0] = y[0].sqr_raw();
            y[1] = y[1].sqr_raw();
        }
        let y2 = [y[0].sqr_raw(), y[1].sqr_raw()];
        [
            Fp208::sub_p_if_ge_branchless(y2[0].mul_raw(y[0]).limbs),
            Fp208::sub_p_if_ge_branchless(y2[1].mul_raw(y[1]).limbs),
        ]
    }

    #[inline]
    fn pow_pm3d4_2(x1: [Fp208; 2]) -> [Fp208; 2] {
        p208_pow_pm3d4_n(x1)
    }

    #[inline]
    fn pow_pm3d4_3(x1: [Fp208; 3]) -> [Fp208; 3] {
        p208_pow_pm3d4_n(x1)
    }

    #[inline]
    fn pow_pp1d4_4(mut y: [Fp208; 4]) -> [Fp208; 4] {
        for _ in 0..204 {
            y[0] = y[0].sqr_raw();
            y[1] = y[1].sqr_raw();
            y[2] = y[2].sqr_raw();
            y[3] = y[3].sqr_raw();
        }
        let y2 = [y[0].sqr_raw(), y[1].sqr_raw(), y[2].sqr_raw(), y[3].sqr_raw()];
        [
            Fp208::sub_p_if_ge_branchless(y2[0].mul_raw(y[0]).limbs),
            Fp208::sub_p_if_ge_branchless(y2[1].mul_raw(y[1]).limbs),
            Fp208::sub_p_if_ge_branchless(y2[2].mul_raw(y[2]).limbs),
            Fp208::sub_p_if_ge_branchless(y2[3].mul_raw(y[3]).limbs),
        ]
    }

    #[inline]
    fn pow_pm3d4_4(x1: [Fp208; 4]) -> [Fp208; 4] {
        p208_pow_pm3d4_n(x1)
    }

    #[inline]
    fn pow_pm3d4_5(x1: [Fp208; 5]) -> [Fp208; 5] {
        p208_pow_pm3d4_n(x1)
    }

    /// 0-table, 0-loop cyclotomic cbrt + inverse for P208_C3 (p == 2 mod 9, v_3(p+1) = 1):
    /// ZERO F_p inversion AND returns `r^{-1} = r.frob() * n_inv3` in ONLY 2 F_p muls!
    fn cbrt_with_inv_fp2(a: Fp208_2) -> Option<(Fp208_2, Fp208_2)> {
        if a.is_zero() {
            return None;
        }
        let na = a.norm_fp();
        if na.is_zero() {
            return None;
        }
        let n_inv3 = p208_pow_pm2d3(na);
        let n_inv = n_inv3.sqr().mul(n_inv3);
        let abar_sq = a.frob().sqr();
        let w = Fp208_2 {
            c0: abar_sq.c0.mul(n_inv),
            c1: abar_sq.c1.mul(n_inv),
        };
        let w_cbrt = p208_pow_ew_cyc(w);
        let aw = a.mul(w_cbrt);
        let r = Fp208_2 {
            c0: aw.c0.mul(n_inv3),
            c1: aw.c1.mul(n_inv3),
        };
        if r.sqr().mul(r) == a {
            let r_inv = Fp208_2 {
                c0: r.c0.mul(n_inv3),
                c1: r.c1.neg().mul(n_inv3),
            };
            Some((r, r_inv))
        } else {
            None
        }
    }

    fn pow_cofactor_fp2(x: Fp208_2) -> Fp208_2 {
        x.sqr().mul(x)
    }
}

// ============================================================================
// 5. Profile B: P251_C5 = 5 * 2^248 - 1 (EXACT SQIsign-NIST-R2 LEVEL-1 PRIME!)
// ============================================================================

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct P251Spec;

pub type Fp251 = Fp4<P251Spec>;
#[allow(non_camel_case_types)]
pub type Fp251_2 = Fp4_2<P251Spec>;

const P251_EXP_FP_CBRT_INV: [u64; 4] = [
    0xe5a99cf8a021b63f,
    0xc60ebfbc937d5dc2,
    0x8086d905447a34ac,
    0x04f5770b96a673e2,
];

const P251_CBRT_Z27_KEYS: [[u64; 4]; 27] = [
    [0x0000000000000033, 0x0000000000000000, 0x0000000000000000, 0x0100000000000000],
    [0x76120155ab2ebd20, 0xd0be0179dc784d01, 0x8ce0c941473b833b, 0x004c4172fde1d0b7],
    [0x802c0d996acb6d66, 0x4c89f2a94b60ba15, 0x312020d5cb73d636, 0x00550c15209639b7],
    [0x2deb2eb6a8756346, 0xc754b6b7195b2e01, 0x056bcd8b154128dc, 0x0491a730f2268f3f],
    [0x4874ce62e9574f71, 0x3cc2daf8284b33b6, 0x8008cbd04e9cecc4, 0x026848017a4f27ee],
    [0x96f369fc5dd53d5b, 0x677592e6efa24e66, 0x41e154481dc0ee27, 0x044f3c17213763a9],
    [0x2c7dfdeb379c3f9b, 0x32fbf82e866eb740, 0x827395175dc5b474, 0x0410f885e4a73318],
    [0x2b198faab18f4738, 0xdbbdc3966b543370, 0xe641440dae20d5e1, 0x02d1182bc0aea69a],
    [0x68f0843a1afb87a5, 0xe50d19244e92c514, 0x11eb3a31706b71ed, 0x019c30d82651a86f],
    [0xdb084aa0380598b7, 0xaccb474973a958a1, 0x14a9380e842f82d7, 0x01357501077ff49a],
    [0xe8717bf73eae05cc, 0x03790f2fec2e1d9d, 0xf93779d4dd2aadbb, 0x0339c5c9df95eaa4],
    [0x1a4f914953032995, 0x8e9622c8fdf51a3c, 0xa6775a85b309499f, 0x00577e8728ed3ce8],
    [0xf2c6b672d3467b5e, 0x787d76284bc1b269, 0x55d53c91f3e28720, 0x02d4371d0d2f513d],
    [0xe8bd8513b64884c4, 0xf788b21baafd3e1c, 0xcf98682543d6f5ef, 0x04ba04dc3010ac9a],
    [0x0f9858ec30d6af11, 0xc61ee08f74bf4d24, 0x5fddc7ac1a6b677e, 0x03a9051cf16c3392],
    [0xc235d5f7d930c101, 0xc40da8e11672c22a, 0x4477b8cee0e69ea9, 0x0485a1bcc5988592],
    [0x4b5aff5ee7eb0d3b, 0x754c47b5ee991d13, 0x29750f53b3b5b528, 0x00e71b2907dff6fa],
    [0x77fb0464b2eb93f9, 0xb2f4bacb60f99109, 0x9068b5d84a6845ac, 0x017cf8bfb39c4011],
    [0x24f7b55fc7fa6715, 0x5334b8b68c56a75e, 0xeb56c7f17bd07d28, 0x02ca8afef8800b65],
    [0xa17c82b316233d13, 0x2bc8ef5637599560, 0x79e7bce9db99cf09, 0x0179f8c3228844a3],
    [0x6584611d42316904, 0x24dfea8db6aa2bae, 0x286884a48182e02a, 0x04537563b67c8960],
    [0xdf4e1ad68444215a, 0xc02dd3209ae31f94, 0xa4bef5e2f6dc5002, 0x029a21b200aa1f83],
    [0xcecdac8960602bc9, 0xcbb472ec2cb78e2c, 0xb05ecc0a6d8c1d4b, 0x02ddb32255a02b76],
    [0x59743d1771541392, 0xd26b8c899b9e6475, 0x5e40e40bc7d3aa59, 0x0207becbed5c68c4],
    [0x114c2c1cef32ff62, 0x08f65ef0631e8695, 0x3914b219c153ace2, 0x016965bd55c04755],
    [0x898b70f66685ab8c, 0xaef5f4b3a612af7c, 0xf049ac9e9e2974f5, 0x0147ccab3771626a],
    [0x1f1477613218e461, 0x67fe2c105073a9e2, 0x5dac0ff6452c4865, 0x01e6d6682612177f],
];

const P251_CBRT_Z81_VALS: [[u64; 4]; 27] = [
    [0x0000000000000033, 0x0000000000000000, 0x0000000000000000, 0x0100000000000000],
    [0x59f31bbabc7b6fd4, 0x3e07b91c5e2dd5a2, 0x5aad94c410f2f0bf, 0x0112fafdaa66e504],
    [0x82eda829eb28ad10, 0xcb64da8b563c4ee4, 0x86be97c89e6f279c, 0x020677bf486682e3],
    [0x1f1477613218e461, 0x67fe2c105073a9e2, 0x5dac0ff6452c4865, 0x01e6d6682612177f],
    [0x24ca90df02aa8dea, 0x3fdcebdd84726599, 0x54862f9dd08b646f, 0x01093894fe9fcca5],
    [0x88ddbae7b1479cd4, 0x24a453b96a40166d, 0x1dbfa09a91c2ec54, 0x049e9a75e70c171a],
    [0x898b70f66685ab8c, 0xaef5f4b3a612af7c, 0xf049ac9e9e2974f5, 0x0147ccab3771626a],
    [0x09f36ad17c7c3093, 0xdf2967272aec9626, 0x15ca2a0ddc1c008e, 0x035bd2f120b45f76],
    [0x850471f69288617a, 0xc75b6be8968610bd, 0x332b01ad14c25e19, 0x00e5a33b916e0c1a],
    [0x114c2c1cef32ff62, 0x08f65ef0631e8695, 0x3914b219c153ace2, 0x016965bd55c04755],
    [0x5ce18ae0f152ba53, 0xd2c063a57fed0f84, 0x0dddc5a8a1deaf04, 0x03ba059b025e95e8],
    [0x8cb298278ebf3f88, 0x53e49ceffca50188, 0x25fe69a4c0b014f8, 0x04b5d72adf01cb4d],
    [0x59743d1771541392, 0xd26b8c899b9e6475, 0x5e40e40bc7d3aa59, 0x0207becbed5c68c4],
    [0x0a2effe16176ad2a, 0x5c89863ffc8536cb, 0xb25a202d95793933, 0x0359e89a091d7620],
    [0x316ca5ae8a2400f7, 0x157c1716e8befbf8, 0xd63f380a9f668ede, 0x04ee363b087e1aab],
    [0xcecdac8960602bc9, 0xcbb472ec2cb78e2c, 0xb05ecc0a6d8c1d4b, 0x02ddb32255a02b76],
    [0x7f3ef3087c55ec32, 0xc43786ed7c56bace, 0xf961ae7eb4842b5b, 0x010062d13aa6e5f1],
    [0xf48aa812a96b9112, 0x92a8801076402b09, 0xd2ff2e976675e783, 0x007ac451c128df65],
    [0xdf4e1ad68444215a, 0xc02dd3209ae31f94, 0xa4bef5e2f6dc5002, 0x029a21b200aa1f83],
    [0x368f07aeaab790c9, 0xa212959c206ac469, 0x43a9440dbb1b49d2, 0x0208ab276dd06d71],
    [0x9804bb094802fc05, 0xc698cf41afb963bd, 0xe1e9fb911b86ab62, 0x01f3befcc418f69a],
    [0x6584611d42316904, 0x24dfea8db6aa2bae, 0x286884a48182e02a, 0x04537563b67c8960],
    [0xf890c3eb3a0c7061, 0x1cddc610db7723ed, 0xe41f9abe3f7e8036, 0x00a0d7a7c2f30418],
    [0xb5a0f6686a2e7cef, 0xc5349d1034789538, 0xdc73333da2214c10, 0x013e417f5722b1e5],
    [0xa17c82b316233d13, 0x2bc8ef5637599560, 0x79e7bce9db99cf09, 0x0179f8c3228844a3],
    [0x3f3c48ed1f5228ca, 0xa7437534af85d9f6, 0x0616d9f3ca23fd35, 0x0257d32903ed341b],
    [0xac69c4dcd0941f6b, 0xbc3f68ff8d6bfab1, 0x36ec7b4e52b4afa8, 0x027dd56448f5741f],
];

#[inline]
fn p251_pow_2m1_246_raw(x1: Fp251) -> Fp251 {
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn sqr_n(mut v: Fp251, n: usize) -> Fp251 {
        for _ in 0..n {
            v = v.sqr_raw();
        }
        v
    }
    let x2 = x1.sqr_raw().mul_raw(x1);       // 2^2 - 1
    let x3 = x2.sqr_raw().mul_raw(x1);       // 2^3 - 1
    let x6 = sqr_n(x3, 3).mul_raw(x3);       // 2^6 - 1
    let x12 = sqr_n(x6, 6).mul_raw(x6);      // 2^12 - 1
    let x15 = sqr_n(x12, 3).mul_raw(x3);     // 2^15 - 1
    let x30 = sqr_n(x15, 15).mul_raw(x15);   // 2^30 - 1
    let x60 = sqr_n(x30, 30).mul_raw(x30);   // 2^60 - 1
    let x120 = sqr_n(x60, 60).mul_raw(x60);  // 2^120 - 1
    let x123 = sqr_n(x120, 3).mul_raw(x3);   // 2^123 - 1
    sqr_n(x123, 123).mul_raw(x123)           // 2^246 - 1
}

#[inline]
fn p251_pow_pp2d3_cyc(w: Fp251_2) -> Fp251_2 {
    // E_w = (p + 2)/3 = (5 * 2^248 + 1)/3 = 0x1aa followed by 15 chunks of 0xaaaa, then + 1
    // Since w in G_{p+1} (norm 1), every squaring uses Granger-Scott cyclotomic squaring!
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn sqr_n_cyc(mut v: Fp251_2, n: usize) -> Fp251_2 {
        for _ in 0..n {
            v = v.sqr_cyclotomic();
        }
        v
    }
    let s2 = w.sqr_cyclotomic();          // 2
    let s4 = s2.sqr_cyclotomic();         // 4
    let s8 = s4.sqr_cyclotomic();         // 8
    let aa = s8.mul(s2);                  // 0xa
    let a8 = sqr_n_cyc(aa, 4).mul(aa);    // 0xaa
    let a16 = sqr_n_cyc(a8, 8).mul(a8);   // 0xaaaa
    let mut acc = sqr_n_cyc(w, 8).mul(a8); // 0x1aa
    for _ in 0..15 {
        acc = sqr_n_cyc(acc, 16).mul(a16);
    }
    acc.mul(w)
}

#[inline]
fn p251_pow_pm3d4_n<const N: usize>(x1: [Fp251; N]) -> [Fp251; N] {
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn sqr_n<const M: usize>(mut v: [Fp251; M], n: usize) -> [Fp251; M] {
        for _ in 0..n {
            for i in 0..M {
                v[i] = v[i].sqr_raw();
            }
        }
        v
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn mul_n<const M: usize>(a: [Fp251; M], b: [Fp251; M]) -> [Fp251; M] {
        let mut out = [Fp251::ZERO; M];
        for i in 0..M {
            out[i] = a[i].mul_raw(b[i]);
        }
        out
    }
    let x2 = mul_n(sqr_n(x1, 1), x1);
    let x3 = mul_n(sqr_n(x2, 1), x1);
    let x6 = mul_n(sqr_n(x3, 3), x3);
    let x12 = mul_n(sqr_n(x6, 6), x6);
    let x15 = mul_n(sqr_n(x12, 3), x3);
    let x30 = mul_n(sqr_n(x15, 15), x15);
    let x60 = mul_n(sqr_n(x30, 30), x30);
    let x120 = mul_n(sqr_n(x60, 60), x60);
    let x123 = mul_n(sqr_n(x120, 3), x3);
    let x246 = mul_n(sqr_n(x123, 123), x123);
    let y = mul_n(x246, x1);
    let y4 = sqr_n(y, 2);
    let r = mul_n(y4, x246);
    std::array::from_fn(|i| Fp251::sub_p_if_ge_branchless(r[i].limbs))
}

impl Fp4Spec for P251Spec {
    const NAME: &'static str = "P251_C5 v4-Z20 (5*2^248 - 1, 251b=32B, c=5, 2-step E_COM=311, ZK-NIST-64 e_ver=147, pk=128B, sig=256B)";
    const PROFILE_ID: &'static str = "P251_C5";
    const NBYTES_FP: usize = 32;
    const PRIME_F: usize = 248;
    const PRIME_C: u64 = 5;
    const E_COM_1: usize = 247;
    const E_COM_2: usize = 64;
    const E_COM: usize = 311;
    const E_VER_BASE: usize = 147;
    const NU_RATIO_CAP: f64 = f64::INFINITY;
    const P_DEC: &'static str = "2261564242916331941866620800950935700259179388000792266395655937654553313279";

    const P: [u64; 4] = [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x04ffffffffffffff];
    const P2: [u64; 4] = [0xfffffffffffffffe, 0xffffffffffffffff, 0xffffffffffffffff, 0x09ffffffffffffff];
    const P4: [u64; 4] = [0xfffffffffffffffc, 0xffffffffffffffff, 0xffffffffffffffff, 0x13ffffffffffffff];
    const P8: [u64; 4] = [0xfffffffffffffff8, 0xffffffffffffffff, 0xffffffffffffffff, 0x27ffffffffffffff];
    const P16: [u64; 4] = [0xfffffffffffffff0, 0xffffffffffffffff, 0xffffffffffffffff, 0x4fffffffffffffff];
    const P3_P1: u64 = 0x0500_0000_0000_0000;
    const LAZY_SQR_NEEDS_FULL_RED: bool = true;

    const R1: [u64; 4] = [0x0000000000000033, 0x0000000000000000, 0x0000000000000000, 0x0100000000000000];
    const R2: [u64; 4] = [0x3333333333333d70, 0x3333333333333333, 0x3333333333333333, 0x0333333333333333];
    const INV2_M: [u64; 4] = [0x0000000000000019, 0x0000000000000000, 0x0000000000000000, 0x0300000000000000];
    const INV3_M: [u64; 4] = [0xaaaaaaaaaaaaaabb, 0xaaaaaaaaaaaaaaaa, 0xaaaaaaaaaaaaaaaa, 0x03aaaaaaaaaaaaaa];
    const INV4_M: [u64; 4] = [0x000000000000000c, 0x0000000000000000, 0x0000000000000000, 0x0400000000000000];
    const INV27_M: [u64; 4] = [0x4bda12f684bda131, 0xda12f684bda12f68, 0x12f684bda12f684b, 0x0184bda12f684bda];
    const OM0_M: [u64; 4] = [0xdb084aa0380598b7, 0xaccb474973a958a1, 0x14a9380e842f82d7, 0x01357501077ff49a];
    const OM1_M: [u64; 4] = [0, 0, 0, 0];
    const OM2_0_M: [u64; 4] = [0x24f7b55fc7fa6715, 0x5334b8b68c56a75e, 0xeb56c7f17bd07d28, 0x02ca8afef8800b65];
    const OM2_1_M: [u64; 4] = [0, 0, 0, 0];

    /// Branchless exact division of top byte `s3 >> 56` by 5 (ZERO division instructions!).
    #[inline(always)]
    fn reduce_top_limb(s3: u64) -> (u64, u64) {
        let top = s3 >> 56; // 0..=255
        let q = (top * 205) >> 10; // exact top / 5 for all top <= 255
        let r_top = top - 5 * q;
        let r3 = (r_top << 56) | (s3 & 0x00ff_ffff_ffff_ffff);
        (q, r3)
    }

    /// Branchless exact division of `p3 < (5 << 56) * 2^58` by `5 << 56` (ZERO division instructions!).
    #[inline(always)]
    fn reduce_top_u128(p3: u128) -> (u64, u64) {
        const M5: u128 = 0x3333_3333_3333_3334;
        let top = p3 >> 56; // < 5 * 2^58 < 2^61 < 2^62
        let q = ((top * M5) >> 64) as u64;
        let r_top = (top as u64).wrapping_sub(q.wrapping_mul(5));
        let r3 = (r_top << 56) | ((p3 as u64) & 0x00ff_ffff_ffff_ffff);
        (q, r3)
    }

    /// (p + 1)/4 = 5 * 2^246: ONLY 248S + 1M!!
    #[inline]
    fn pow_pp1d4(mut y: Fp251) -> Fp251 {
        for _ in 0..246 {
            y = y.sqr_raw();
        }
        let y4 = y.sqr_raw().sqr_raw();
        Fp251::sub_p_if_ge_branchless(y4.mul_raw(y).limbs)
    }

    /// (p - 3)/4 = 5 * 2^246 - 1 = 4 * 2^246 + (2^246 - 1): ONLY 247S + 12M!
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

    #[inline]
    fn pow_pp1d4_2(mut y: [Fp251; 2]) -> [Fp251; 2] {
        for _ in 0..246 {
            y[0] = y[0].sqr_raw();
            y[1] = y[1].sqr_raw();
        }
        let y2 = [y[0].sqr_raw(), y[1].sqr_raw()];
        let y4 = [y2[0].sqr_raw(), y2[1].sqr_raw()];
        [
            Fp251::sub_p_if_ge_branchless(y4[0].mul_raw(y[0]).limbs),
            Fp251::sub_p_if_ge_branchless(y4[1].mul_raw(y[1]).limbs),
        ]
    }

    #[inline]
    fn pow_pm3d4_2(x1: [Fp251; 2]) -> [Fp251; 2] {
        p251_pow_pm3d4_n(x1)
    }

    #[inline]
    fn pow_pm3d4_3(x1: [Fp251; 3]) -> [Fp251; 3] {
        p251_pow_pm3d4_n(x1)
    }

    #[inline]
    fn pow_pp1d4_4(mut y: [Fp251; 4]) -> [Fp251; 4] {
        for _ in 0..246 {
            y[0] = y[0].sqr_raw();
            y[1] = y[1].sqr_raw();
            y[2] = y[2].sqr_raw();
            y[3] = y[3].sqr_raw();
        }
        let y2 = [y[0].sqr_raw(), y[1].sqr_raw(), y[2].sqr_raw(), y[3].sqr_raw()];
        let y4 = [y2[0].sqr_raw(), y2[1].sqr_raw(), y2[2].sqr_raw(), y2[3].sqr_raw()];
        [
            Fp251::sub_p_if_ge_branchless(y4[0].mul_raw(y[0]).limbs),
            Fp251::sub_p_if_ge_branchless(y4[1].mul_raw(y[1]).limbs),
            Fp251::sub_p_if_ge_branchless(y4[2].mul_raw(y[2]).limbs),
            Fp251::sub_p_if_ge_branchless(y4[3].mul_raw(y[3]).limbs),
        ]
    }

    #[inline]
    fn pow_pm3d4_4(x1: [Fp251; 4]) -> [Fp251; 4] {
        p251_pow_pm3d4_n(x1)
    }

    #[inline]
    fn pow_pm3d4_5(x1: [Fp251; 5]) -> [Fp251; 5] {
        p251_pow_pm3d4_n(x1)
    }

    /// 0-loop cyclotomic norm-reduced cbrt + inverse for P251_C5 (p == 1 mod 9, v_3(p-1) = 4):
    /// Uses Granger-Scott `sqr_cyclotomic` in G_{p+1} AND returns `r^{-1} = r.frob() * u_cbrt` in 2 F_p muls!
    fn cbrt_with_inv_fp2(a: Fp251_2) -> Option<(Fp251_2, Fp251_2)> {
        if a.is_zero() {
            return None;
        }
        let na = a.norm_fp();
        if na.is_zero() {
            return None;
        }
        let r_fp = na.pow_limbs_w4(P251_EXP_FP_CBRT_INV);
        let err = r_fp.sqr().mul(r_fp).mul(na);
        let mut corr_opt: Option<Fp251> = None;
        for k in 0..27 {
            if err.limbs == P251_CBRT_Z27_KEYS[k] {
                corr_opt = Some(Fp251::from_mont_limbs(P251_CBRT_Z81_VALS[k]));
                break;
            }
        }
        let corr = corr_opt?;
        let u_cbrt = r_fp.mul(corr);
        let n_inv = u_cbrt.sqr().mul(u_cbrt); // u_cbrt^3 = na^{-1}
        let abar_sq = a.frob().sqr();
        let w = Fp251_2 {
            c0: abar_sq.c0.mul(n_inv),
            c1: abar_sq.c1.mul(n_inv),
        };
        let w_cbrt = p251_pow_pp2d3_cyc(w);
        let aw = a.mul(w_cbrt);
        let r = Fp251_2 {
            c0: aw.c0.mul(u_cbrt),
            c1: aw.c1.mul(u_cbrt),
        };
        if r.sqr().mul(r) == a {
            let r_inv = Fp251_2 {
                c0: r.c0.mul(u_cbrt),
                c1: r.c1.neg().mul(u_cbrt),
            };
            Some((r, r_inv))
        } else {
            None
        }
    }

    fn pow_cofactor_fp2(x: Fp251_2) -> Fp251_2 {
        x.sqr().sqr().mul(x)
    }
}
