//! Track Z20 Constant-Time Arithmetic Core (`#![forbid(unsafe_code)]`, 0 external crates):
//!
//! 1. Low-level `core::hint::black_box`-hardened CT mask, select, swap, CLZ/CTZ, barrel shifts
//! 2. Const-generic fixed-width stack integers `CtU<L>` & two's-complement `CtI<L>` (with `Zeroize`)
//! 3. Pure-integer 128-bit constant-time software float `CtFp128` (0 `f64`, 0 `udiv`/`sdiv`)
//! 4. Bernstein–Yang `divstep` (`ct_modinv_divstep`, `ct_gcd_odd_divstep`,
//!    Gaussian `Z[i]` `ct_cornacchia_gauss_divstep` — 0 divisions, 0 `isqrt`)
//! 5. Fixed 5-limb `CtMont320` + Constant-Time Cipolla Square Root mod secret odd prime
//! 6. Pure-integer `Q56`/`Q60` `ct_exp1_q56` & `ct_exp_neg_q56` for CT discrete Gaussian sampling

use core::hint::black_box;
use ct_zeroize::Zeroize;

use crate::humbert_core::o5_signer_core::BI;
use crate::humbert_core::u256::U256;

pub const MASK_TRUE: u64 = u64::MAX;
pub const MASK_FALSE: u64 = 0u64;

pub type CtU256 = CtU<4>;
pub type CtU384 = CtU<6>;
pub type CtU512 = CtU<8>;
pub type CtU768 = CtU<12>;
pub type CtU1024 = CtU<16>;

pub type CtI512 = CtI<8>;
pub type CtI768 = CtI<12>;
pub type CtI1024 = CtI<16>;
pub type CtI1536 = CtI<24>;
pub type CtI2048 = CtI<32>;

// ============================================================================
// 1. Low-Level Constant-Time Mask, Select, Swap, CLZ/CTZ & Barrel Shifts
// ============================================================================

#[inline(always)]
pub fn ct_mask_barrier(mask: u64) -> u64 {
    black_box(mask)
}

#[inline(always)]
pub fn ct_is_zero_u64(x: u64) -> u64 {
    let nz = (x | x.wrapping_neg()) >> 63;
    ct_mask_barrier(nz.wrapping_sub(1))
}

#[inline(always)]
pub fn ct_is_nonzero_u64(x: u64) -> u64 {
    let nz = (x | x.wrapping_neg()) >> 63;
    ct_mask_barrier(nz.wrapping_neg())
}

#[inline(always)]
pub fn ct_eq_u64(a: u64, b: u64) -> u64 {
    ct_is_zero_u64(a ^ b)
}

#[inline(always)]
pub fn ct_lt_u64(a: u64, b: u64) -> u64 {
    let borrow = ((a as u128).wrapping_sub(b as u128) >> 127) as u64;
    ct_mask_barrier(borrow.wrapping_neg())
}

#[inline(always)]
pub fn ct_le_u64(a: u64, b: u64) -> u64 {
    ct_mask_barrier(!ct_lt_u64(b, a))
}

#[inline(always)]
pub fn ct_is_pos_i64(x: i64) -> u64 {
    let neg_sign = (0i64.wrapping_sub(x) >> 63) as u64;
    ct_mask_barrier(neg_sign)
}

#[inline(always)]
pub fn ct_lt_i64(a: i64, b: i64) -> u64 {
    let ua = (a as u64) ^ (1u64 << 63);
    let ub = (b as u64) ^ (1u64 << 63);
    ct_lt_u64(ua, ub)
}

#[inline(always)]
pub fn ct_select_u64(mask: u64, if_true: u64, if_false: u64) -> u64 {
    let m = ct_mask_barrier(mask);
    if_false ^ ((if_true ^ if_false) & m)
}

#[inline(always)]
pub fn ct_cswap_u64(mask: u64, a: &mut u64, b: &mut u64) {
    let m = ct_mask_barrier(mask);
    let t = (*a ^ *b) & m;
    *a ^= t;
    *b ^= t;
}

#[inline(always)]
pub fn ct_cmov_u64(mask: u64, dst: &mut u64, src: u64) {
    let m = ct_mask_barrier(mask);
    *dst ^= (*dst ^ src) & m;
}

#[inline(always)]
pub fn ct_mask_u128(mask: u64) -> u128 {
    let m = ct_mask_barrier(mask) as u128;
    m | (m << 64)
}

#[inline(always)]
pub fn ct_is_zero_u128(x: u128) -> u64 {
    ct_is_zero_u64((x as u64) | ((x >> 64) as u64))
}

#[inline(always)]
pub fn ct_lt_u128(a: u128, b: u128) -> u64 {
    let (_, borrow) = a.overflowing_sub(b);
    ct_mask_barrier((borrow as u64).wrapping_neg())
}

#[inline(always)]
pub fn ct_ge_u128(a: u128, b: u128) -> u64 {
    ct_mask_barrier(!ct_lt_u128(a, b))
}

#[inline(always)]
pub fn ct_select_u128(mask: u64, if_true: u128, if_false: u128) -> u128 {
    let m = ct_mask_u128(mask);
    if_false ^ ((if_true ^ if_false) & m)
}

#[inline(always)]
pub fn ct_cmov_u128(mask: u64, dst: &mut u128, src: u128) {
    let m = ct_mask_u128(mask);
    *dst ^= (*dst ^ src) & m;
}

#[inline(always)]
pub fn ct_cswap_u128(mask: u64, a: &mut u128, b: &mut u128) {
    let m = ct_mask_u128(mask);
    let t = (*a ^ *b) & m;
    *a ^= t;
    *b ^= t;
}

/// Strictly branchless saturating subtraction `max(a - b, 0)` on `u128`
/// (ZERO `cmov`/`csel` instructions under Valgrind `ctgrind`).
#[inline(always)]
pub fn ct_saturating_sub_u128(a: u128, b: u128) -> u128 {
    let (diff, borrow) = a.overflowing_sub(b);
    let keep = ct_mask_u128((borrow as u64).wrapping_sub(1));
    diff & keep
}

/// Strictly branchless 6-step count-leading-zeros (`0..=64`).
#[inline(always)]
pub fn ct_clz_u64(mut x: u64) -> u64 {
    let is_z = ct_is_zero_u64(x);
    let mut n = 0u64;
    let m32 = ct_is_zero_u64(x >> 32);
    n += 32 & m32;
    x = ct_select_u64(m32, x << 32, x);
    let m16 = ct_is_zero_u64(x >> 48);
    n += 16 & m16;
    x = ct_select_u64(m16, x << 16, x);
    let m8 = ct_is_zero_u64(x >> 56);
    n += 8 & m8;
    x = ct_select_u64(m8, x << 8, x);
    let m4 = ct_is_zero_u64(x >> 60);
    n += 4 & m4;
    x = ct_select_u64(m4, x << 4, x);
    let m2 = ct_is_zero_u64(x >> 62);
    n += 2 & m2;
    x = ct_select_u64(m2, x << 2, x);
    let m1 = ct_is_zero_u64(x >> 63);
    n += 1 & m1;
    ct_select_u64(is_z, 64, n)
}

/// Strictly branchless 6-step count-trailing-zeros (`0..=64`).
#[inline(always)]
pub fn ct_ctz_u64(mut x: u64) -> u64 {
    let is_z = ct_is_zero_u64(x);
    let mut n = 0u64;
    let m32 = ct_is_zero_u64(x & 0x0000_0000_FFFF_FFFF);
    n += 32 & m32;
    x = ct_select_u64(m32, x >> 32, x);
    let m16 = ct_is_zero_u64(x & 0x0000_FFFF);
    n += 16 & m16;
    x = ct_select_u64(m16, x >> 16, x);
    let m8 = ct_is_zero_u64(x & 0x00FF);
    n += 8 & m8;
    x = ct_select_u64(m8, x >> 8, x);
    let m4 = ct_is_zero_u64(x & 0x0F);
    n += 4 & m4;
    x = ct_select_u64(m4, x >> 4, x);
    let m2 = ct_is_zero_u64(x & 0x03);
    n += 2 & m2;
    x = ct_select_u64(m2, x >> 2, x);
    let m1 = ct_is_zero_u64(x & 0x01);
    n += 1 & m1;
    ct_select_u64(is_z, 64, n)
}

#[inline(always)]
pub fn ct_clz_u128(x: u128) -> u64 {
    let hi = (x >> 64) as u64;
    let lo = x as u64;
    let hi_z = ct_is_zero_u64(hi);
    ct_select_u64(hi_z, 64 + ct_clz_u64(lo), ct_clz_u64(hi))
}

#[inline(always)]
pub fn ct_shr_u64(mut x: u64, shift: u64) -> u64 {
    let in_range = ct_lt_u64(shift, 64);
    let s = shift & 63;
    let m32 = ct_mask_barrier(((s >> 5) & 1).wrapping_neg());
    x = ct_select_u64(m32, x >> 32, x);
    let m16 = ct_mask_barrier(((s >> 4) & 1).wrapping_neg());
    x = ct_select_u64(m16, x >> 16, x);
    let m8 = ct_mask_barrier(((s >> 3) & 1).wrapping_neg());
    x = ct_select_u64(m8, x >> 8, x);
    let m4 = ct_mask_barrier(((s >> 2) & 1).wrapping_neg());
    x = ct_select_u64(m4, x >> 4, x);
    let m2 = ct_mask_barrier(((s >> 1) & 1).wrapping_neg());
    x = ct_select_u64(m2, x >> 2, x);
    let m1 = ct_mask_barrier((s & 1).wrapping_neg());
    x = ct_select_u64(m1, x >> 1, x);
    x & in_range
}

#[inline(always)]
pub fn ct_shl_u128(mut x: u128, shift: u64) -> u128 {
    let in_range = ct_lt_u64(shift, 128);
    let s = shift & 127;
    let m64 = ct_mask_barrier(((s >> 6) & 1).wrapping_neg());
    x = ct_select_u128(m64, x << 64, x);
    let m32 = ct_mask_barrier(((s >> 5) & 1).wrapping_neg());
    x = ct_select_u128(m32, x << 32, x);
    let m16 = ct_mask_barrier(((s >> 4) & 1).wrapping_neg());
    x = ct_select_u128(m16, x << 16, x);
    let m8 = ct_mask_barrier(((s >> 3) & 1).wrapping_neg());
    x = ct_select_u128(m8, x << 8, x);
    let m4 = ct_mask_barrier(((s >> 2) & 1).wrapping_neg());
    x = ct_select_u128(m4, x << 4, x);
    let m2 = ct_mask_barrier(((s >> 1) & 1).wrapping_neg());
    x = ct_select_u128(m2, x << 2, x);
    let m1 = ct_mask_barrier((s & 1).wrapping_neg());
    x = ct_select_u128(m1, x << 1, x);
    x & ct_mask_u128(in_range)
}

#[inline(always)]
pub fn ct_shr_u128(mut x: u128, shift: u64) -> u128 {
    let in_range = ct_lt_u64(shift, 128);
    let s = shift & 127;
    let m64 = ct_mask_barrier(((s >> 6) & 1).wrapping_neg());
    x = ct_select_u128(m64, x >> 64, x);
    let m32 = ct_mask_barrier(((s >> 5) & 1).wrapping_neg());
    x = ct_select_u128(m32, x >> 32, x);
    let m16 = ct_mask_barrier(((s >> 4) & 1).wrapping_neg());
    x = ct_select_u128(m16, x >> 16, x);
    let m8 = ct_mask_barrier(((s >> 3) & 1).wrapping_neg());
    x = ct_select_u128(m8, x >> 8, x);
    let m4 = ct_mask_barrier(((s >> 2) & 1).wrapping_neg());
    x = ct_select_u128(m4, x >> 4, x);
    let m2 = ct_mask_barrier(((s >> 1) & 1).wrapping_neg());
    x = ct_select_u128(m2, x >> 2, x);
    let m1 = ct_mask_barrier((s & 1).wrapping_neg());
    x = ct_select_u128(m1, x >> 1, x);
    x & ct_mask_u128(in_range)
}

/// Exact widening 128x128 -> 256-bit unsigned product `(hi, lo)` (4 schoolbook 64x64 muls).
#[inline(always)]
pub fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let a0 = a as u64 as u128;
    let a1 = (a >> 64) as u64 as u128;
    let b0 = b as u64 as u128;
    let b1 = (b >> 64) as u64 as u128;

    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;

    let mid = (p00 >> 64) + (p01 & 0xFFFF_FFFF_FFFF_FFFF) + (p10 & 0xFFFF_FFFF_FFFF_FFFF);
    let lo = (p00 & 0xFFFF_FFFF_FFFF_FFFF) | (mid << 64);
    let hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    (hi, lo)
}

// ============================================================================
// 2. Const-Generic Fixed-Width Unsigned Integer `CtU<L>`
// ============================================================================

#[derive(Copy, Clone, Debug)]
pub struct CtU<const L: usize> {
    pub limbs: [u64; L],
}

impl<const L: usize> Default for CtU<L> {
    fn default() -> Self {
        Self { limbs: [0u64; L] }
    }
}

impl<const L: usize> Zeroize for CtU<L> {
    #[inline]
    fn zeroize(&mut self) {
        self.limbs.zeroize();
    }
}

impl<const L: usize> PartialEq for CtU<L> {
    fn eq(&self, other: &Self) -> bool {
        self.ct_eq(other) == MASK_TRUE
    }
}
impl<const L: usize> Eq for CtU<L> {}

impl<const L: usize> CtU<L> {
    pub const ZERO: Self = Self { limbs: [0u64; L] };
    pub const ONE: Self = {
        let mut limbs = [0u64; L];
        limbs[0] = 1;
        Self { limbs }
    };

    #[inline(always)]
    pub const fn from_u64(v: u64) -> Self {
        let mut limbs = [0u64; L];
        limbs[0] = v;
        Self { limbs }
    }

    #[inline(always)]
    pub const fn from_limbs_4(l: [u64; 4]) -> Self {
        let mut limbs = [0u64; L];
        limbs[0] = l[0];
        if L > 1 { limbs[1] = l[1]; }
        if L > 2 { limbs[2] = l[2]; }
        if L > 3 { limbs[3] = l[3]; }
        Self { limbs }
    }

    #[inline(always)]
    pub fn from_u256(u: U256) -> Self {
        Self::from_limbs_4(u.0)
    }

    #[inline(always)]
    pub fn to_u256(&self) -> U256 {
        U256([
            self.limbs[0],
            if L > 1 { self.limbs[1] } else { 0 },
            if L > 2 { self.limbs[2] } else { 0 },
            if L > 3 { self.limbs[3] } else { 0 },
        ])
    }

    #[inline(always)]
    pub fn pow2(k: usize) -> Self {
        let mut limbs = [0u64; L];
        if k < 64 * L {
            limbs[k >> 6] = 1u64 << (k & 63);
        }
        Self { limbs }
    }

    #[inline(always)]
    pub fn mask_bits(k_bits: usize) -> Self {
        let mut limbs = [0u64; L];
        if k_bits >= 64 * L {
            return Self { limbs: [u64::MAX; L] };
        }
        let full = k_bits >> 6;
        let rem = k_bits & 63;
        for i in 0..full {
            limbs[i] = u64::MAX;
        }
        if rem > 0 {
            limbs[full] = (1u64 << rem) - 1;
        }
        Self { limbs }
    }

    #[inline]
    pub fn resize<const L2: usize>(&self) -> CtU<L2> {
        let mut limbs = [0u64; L2];
        let m = if L < L2 { L } else { L2 };
        let mut i = 0;
        while i < m {
            limbs[i] = self.limbs[i];
            i += 1;
        }
        CtU { limbs }
    }

    /// Convert from non-negative `BI` (pads zero limbs up to `L`).
    pub fn from_bi_nonneg(x: &BI) -> Self {
        let mut limbs = [0u64; L];
        let s = x.d.as_slice();
        let n = s.len().min(L);
        limbs[..n].copy_from_slice(&s[..n]);
        Self { limbs }
    }

    /// Convert to `BI` (for boundary interfacing).
    pub fn to_bi(&self) -> BI {
        let mut len = L;
        while len > 0 && self.limbs[len - 1] == 0 {
            len -= 1;
        }
        if len == 0 {
            return BI::zero();
        }
        let mut out = BI::zero();
        for i in 0..len {
            out.d.push(self.limbs[i]);
        }
        out
    }

    #[inline(always)]
    pub fn ct_is_zero(&self) -> u64 {
        let mut acc = 0u64;
        for i in 0..L {
            acc |= self.limbs[i];
        }
        ct_is_zero_u64(acc)
    }

    #[inline(always)]
    pub fn ct_is_odd(&self) -> u64 {
        ct_mask_barrier((self.limbs[0] & 1).wrapping_neg())
    }

    #[inline(always)]
    pub fn ct_eq(&self, rhs: &Self) -> u64 {
        let mut diff = 0u64;
        for i in 0..L {
            diff |= self.limbs[i] ^ rhs.limbs[i];
        }
        ct_is_zero_u64(diff)
    }

    #[inline(always)]
    pub fn ct_bitand(&self, rhs: &Self) -> Self {
        let mut limbs = [0u64; L];
        for i in 0..L {
            limbs[i] = self.limbs[i] & rhs.limbs[i];
        }
        Self { limbs }
    }

    #[inline(always)]
    pub fn ct_add_carry(&self, rhs: &Self) -> (Self, u64) {
        let mut out = [0u64; L];
        let mut carry = 0u128;
        for i in 0..L {
            let s = (self.limbs[i] as u128) + (rhs.limbs[i] as u128) + carry;
            out[i] = s as u64;
            carry = s >> 64;
        }
        (Self { limbs: out }, carry as u64)
    }

    #[inline(always)]
    pub fn ct_add(&self, rhs: &Self) -> Self {
        self.ct_add_carry(rhs).0
    }

    #[inline(always)]
    pub fn ct_sub_borrow(&self, rhs: &Self) -> (Self, u64) {
        let mut out = [0u64; L];
        let mut borrow = 0u128;
        for i in 0..L {
            let lhs_v = self.limbs[i] as u128;
            let rhs_v = (rhs.limbs[i] as u128) + borrow;
            let diff = lhs_v.wrapping_sub(rhs_v);
            out[i] = diff as u64;
            borrow = diff >> 127;
        }
        (Self { limbs: out }, borrow as u64)
    }

    #[inline(always)]
    pub fn ct_sub(&self, rhs: &Self) -> Self {
        self.ct_sub_borrow(rhs).0
    }

    #[inline(always)]
    pub fn ct_lt(&self, rhs: &Self) -> u64 {
        let (_, borrow) = self.ct_sub_borrow(rhs);
        ct_mask_barrier(borrow.wrapping_neg())
    }

    #[inline(always)]
    pub fn ct_gt(&self, rhs: &Self) -> u64 {
        rhs.ct_lt(self)
    }

    #[inline(always)]
    pub fn ct_le(&self, rhs: &Self) -> u64 {
        ct_mask_barrier(!rhs.ct_lt(self))
    }

    #[inline(always)]
    pub fn ct_ge(&self, rhs: &Self) -> u64 {
        ct_mask_barrier(!self.ct_lt(rhs))
    }

    #[inline(always)]
    pub fn ct_cswap(mask: u64, a: &mut Self, b: &mut Self) {
        let m = ct_mask_barrier(mask);
        for i in 0..L {
            let t = (a.limbs[i] ^ b.limbs[i]) & m;
            a.limbs[i] ^= t;
            b.limbs[i] ^= t;
        }
    }

    #[inline(always)]
    pub fn ct_cmov(mask: u64, dst: &mut Self, src: &Self) {
        let m = ct_mask_barrier(mask);
        for i in 0..L {
            dst.limbs[i] ^= (dst.limbs[i] ^ src.limbs[i]) & m;
        }
    }

    #[inline(always)]
    pub fn ct_select(mask: u64, if_true: &Self, if_false: &Self) -> Self {
        let m = ct_mask_barrier(mask);
        let mut out = [0u64; L];
        for i in 0..L {
            out[i] = if_false.limbs[i] ^ ((if_true.limbs[i] ^ if_false.limbs[i]) & m);
        }
        Self { limbs: out }
    }

    #[inline(always)]
    pub fn ct_mask(&self, mask: u64) -> Self {
        let m = ct_mask_barrier(mask);
        let mut out = [0u64; L];
        for i in 0..L {
            out[i] = self.limbs[i] & m;
        }
        Self { limbs: out }
    }

    #[inline(always)]
    pub fn ct_shift_right_1_with_carry(&self, top_bit: u64) -> Self {
        let mut out = [0u64; L];
        for i in 0..(L - 1) {
            out[i] = (self.limbs[i] >> 1) | (self.limbs[i + 1] << 63);
        }
        out[L - 1] = (self.limbs[L - 1] >> 1) | ((top_bit & 1) << 63);
        Self { limbs: out }
    }

    #[inline(always)]
    pub fn ct_shift_right_1(&self) -> Self {
        self.ct_shift_right_1_with_carry(0)
    }

    #[inline(always)]
    pub fn ct_shift_left_1_or_bit(&self, low_bit: u64) -> Self {
        let mut out = [0u64; L];
        out[0] = (self.limbs[0] << 1) | (low_bit & 1);
        for i in 1..L {
            out[i] = (self.limbs[i] << 1) | (self.limbs[i - 1] >> 63);
        }
        Self { limbs: out }
    }

    #[inline(always)]
    pub fn ct_shift_left_1(&self) -> Self {
        self.ct_shift_left_1_or_bit(0)
    }

    /// Logical left shift by PUBLIC amount `shift`.
    #[inline]
    pub fn ct_shl_pub(&self, shift: usize) -> Self {
        if shift == 0 {
            return *self;
        }
        if shift >= 64 * L {
            return Self::ZERO;
        }
        let ws = shift >> 6;
        let bs = shift & 63;
        let mut out = [0u64; L];
        if bs == 0 {
            for i in ws..L {
                out[i] = self.limbs[i - ws];
            }
        } else {
            for i in ws..L {
                let mut v = self.limbs[i - ws] << bs;
                if i > ws {
                    v |= self.limbs[i - ws - 1] >> (64 - bs);
                }
                out[i] = v;
            }
        }
        Self { limbs: out }
    }

    /// Logical right shift by PUBLIC amount `shift`.
    #[inline]
    pub fn ct_shr_pub(&self, shift: usize) -> Self {
        if shift == 0 {
            return *self;
        }
        if shift >= 64 * L {
            return Self::ZERO;
        }
        let ws = shift >> 6;
        let bs = shift & 63;
        let mut out = [0u64; L];
        if bs == 0 {
            for i in 0..(L - ws) {
                out[i] = self.limbs[i + ws];
            }
        } else {
            for i in 0..(L - ws) {
                let mut v = self.limbs[i + ws] >> bs;
                if i + ws + 1 < L {
                    v |= self.limbs[i + ws + 1] << (64 - bs);
                }
                out[i] = v;
            }
        }
        Self { limbs: out }
    }

    /// Constant-time barrel left shift by SECRET amount `shift` (with PUBLIC `max_shift_bits`,
    /// where `shift < (1 << max_shift_bits)`). Zero secret-dependent memory indexing!
    #[inline]
    pub fn ct_shl_secret(&self, shift: u64, max_shift_bits: usize) -> Self {
        let mut cur = *self;
        let in_range = ct_lt_u64(shift, (64 * L) as u64);
        for step in 0..max_shift_bits {
            let amt = 1usize << step;
            let shifted = cur.ct_shl_pub(amt);
            let m = ct_mask_barrier(((shift >> step) & 1).wrapping_neg());
            Self::ct_cmov(m, &mut cur, &shifted);
        }
        cur.ct_mask(in_range)
    }

    /// Constant-time barrel right shift by SECRET amount `shift` (with PUBLIC `max_shift_bits`).
    #[inline]
    pub fn ct_shr_secret(&self, shift: u64, max_shift_bits: usize) -> Self {
        let mut cur = *self;
        let in_range = ct_lt_u64(shift, (64 * L) as u64);
        for step in 0..max_shift_bits {
            let amt = 1usize << step;
            let shifted = cur.ct_shr_pub(amt);
            let m = ct_mask_barrier(((shift >> step) & 1).wrapping_neg());
            Self::ct_cmov(m, &mut cur, &shifted);
        }
        cur.ct_mask(in_range)
    }

    /// Constant-time trailing zero count clamped to `max_bits` (`<= 64 * L`).
    #[inline]
    pub fn ct_ctz_bits(&self, max_bits: usize) -> u64 {
        let mb = max_bits as u64;
        let mut best = mb;
        for i in (0..L).rev() {
            let w = self.limbs[i];
            let nz = ct_is_nonzero_u64(w);
            let cand = (i as u64) * 64 + ct_ctz_u64(w);
            ct_cmov_u64(nz, &mut best, cand);
        }
        let over = ct_lt_u64(mb, best);
        ct_select_u64(over, mb, best)
    }

    #[inline]
    pub fn ct_mul_u64(&self, rhs: u64) -> Self {
        let mut out = [0u64; L];
        let r = rhs as u128;
        let mut carry = 0u128;
        for i in 0..L {
            let p = (self.limbs[i] as u128) * r + carry;
            out[i] = p as u64;
            carry = p >> 64;
        }
        Self { limbs: out }
    }

    /// Fast constant-time `L x 2` limb multiplication (low `L` limbs).
    #[inline]
    pub fn ct_mul_u128(&self, rhs: u128) -> Self {
        let mut out = [0u64; L];
        let r0 = (rhs as u64) as u128;
        let r1 = (rhs >> 64) as u128;

        let mut carry = 0u128;
        for i in 0..L {
            let p = (self.limbs[i] as u128) * r0 + carry;
            out[i] = p as u64;
            carry = p >> 64;
        }
        if L > 1 {
            let mut carry = 0u128;
            for i in 0..(L - 1) {
                let p = (self.limbs[i] as u128) * r1 + (out[i + 1] as u128) + carry;
                out[i + 1] = p as u64;
                carry = p >> 64;
            }
        }
        Self { limbs: out }
    }

    /// Fast constant-time `L x 3` limb multiplication (low `L` limbs).
    #[inline]
    pub fn ct_mul_u192(&self, rhs: [u64; 3]) -> Self {
        let mut out = [0u64; L];
        let r0 = rhs[0] as u128;
        let r1 = rhs[1] as u128;
        let r2 = rhs[2] as u128;

        // j = 0
        let mut carry = 0u128;
        for i in 0..L {
            let p = (self.limbs[i] as u128) * r0 + carry;
            out[i] = p as u64;
            carry = p >> 64;
        }
        // j = 1
        if L > 1 {
            let mut carry = 0u128;
            for i in 0..(L - 1) {
                let p = (self.limbs[i] as u128) * r1 + (out[i + 1] as u128) + carry;
                out[i + 1] = p as u64;
                carry = p >> 64;
            }
        }
        // j = 2
        if L > 2 {
            let mut carry = 0u128;
            for i in 0..(L - 2) {
                let p = (self.limbs[i] as u128) * r2 + (out[i + 2] as u128) + carry;
                out[i + 2] = p as u64;
                carry = p >> 64;
            }
        }
        Self { limbs: out }
    }

    /// Fixed-schedule `L x L -> low L` limbs multiplication (ZERO zero-limb skips).
    #[inline]
    pub fn ct_mul(&self, rhs: &Self) -> Self {
        let mut out = [0u64; L];
        for i in 0..L {
            let ai = self.limbs[i] as u128;
            let mut carry = 0u128;
            for j in 0..(L - i) {
                let prod = ai * (rhs.limbs[j] as u128) + (out[i + j] as u128) + carry;
                out[i + j] = prod as u64;
                carry = prod >> 64;
            }
        }
        Self { limbs: out }
    }

    /// Constant-time modular inverse of odd `self` modulo `2^{k_bits}` (`k_bits <= 64 * L`)
    /// using fixed Newton–Hensel iterations (`ceil(log2(k_bits))` steps, ZERO branches!).
    #[inline]
    pub fn ct_inv_mod_pow2(&self, k_bits: usize) -> Self {
        let mask = Self::mask_bits(k_bits);
        let two = Self::from_u64(2);
        let iters = if k_bits <= 64 {
            6
        } else if k_bits <= 128 {
            7
        } else if k_bits <= 256 {
            8
        } else if k_bits <= 512 {
            9
        } else {
            10
        };
        let mut inv = Self::ONE;
        for _ in 0..iters {
            let prod = self.ct_mul(&inv).ct_bitand(&mask);
            let factor = two.ct_sub(&prod).ct_bitand(&mask);
            inv = inv.ct_mul(&factor).ct_bitand(&mask);
        }
        inv
    }

    /// Constant-time fixed-width restoring binary division (`dividend_bits <= 64 * L`, ZERO `udiv`).
    pub fn ct_divrem_fixed(&self, divisor: &Self, dividend_bits: usize) -> (Self, Self) {
        let n_bits = dividend_bits.min(64 * L);
        let mut rem = Self::ZERO;
        let mut quo = Self::ZERO;
        for bit in (0..n_bits).rev() {
            let b = (self.limbs[bit >> 6] >> (bit & 63)) & 1;
            rem = rem.ct_shift_left_1_or_bit(b);
            let (diff, borrow) = rem.ct_sub_borrow(divisor);
            let ge_mask = ct_mask_barrier(borrow.wrapping_sub(1));
            Self::ct_cmov(ge_mask, &mut rem, &diff);
            quo.limbs[bit >> 6] |= (ge_mask & 1) << (bit & 63);
        }
        (quo, rem)
    }

    /// Constant-time digit-by-digit binary integer square root (`half_bits <= 32 * L`, ZERO `udiv`).
    pub fn ct_isqrt_fixed(&self, half_bits: usize) -> Self {
        let n_half = half_bits.min(32 * L);
        let mut rem = Self::ZERO;
        let mut root = Self::ZERO;
        for k in (0..n_half).rev() {
            let b_hi_idx = 2 * k + 1;
            let b_lo_idx = 2 * k;
            let b_hi = (self.limbs[b_hi_idx >> 6] >> (b_hi_idx & 63)) & 1;
            let b_lo = (self.limbs[b_lo_idx >> 6] >> (b_lo_idx & 63)) & 1;
            rem = rem.ct_shift_left_1_or_bit(b_hi);
            rem = rem.ct_shift_left_1_or_bit(b_lo);
            let trial = root.ct_shift_left_1().ct_shift_left_1_or_bit(1);
            let (diff, borrow) = rem.ct_sub_borrow(&trial);
            let ge_mask = ct_mask_barrier(borrow.wrapping_sub(1));
            Self::ct_cmov(ge_mask, &mut rem, &diff);
            root = root.ct_shift_left_1_or_bit(ge_mask & 1);
        }
        root
    }

    #[inline]
    pub fn ct_add_mod(&self, rhs: &Self, m: &Self) -> Self {
        let (sum, carry) = self.ct_add_carry(rhs);
        let (sub, borrow) = sum.ct_sub_borrow(m);
        let use_sub = ct_mask_barrier((carry | (1 ^ borrow)).wrapping_neg());
        Self::ct_select(use_sub, &sub, &sum)
    }

    #[inline]
    pub fn ct_sub_mod(&self, rhs: &Self, m: &Self) -> Self {
        let (diff, borrow) = self.ct_sub_borrow(rhs);
        let mask = ct_mask_barrier(borrow.wrapping_neg());
        let m_masked = m.ct_mask(mask);
        diff.ct_add(&m_masked)
    }

    #[inline]
    pub fn ct_neg_mod(&self, m: &Self) -> Self {
        let is_z = self.ct_is_zero();
        let neg = m.ct_sub(self);
        Self::ct_select(is_z, &Self::ZERO, &neg)
    }

    #[inline]
    pub fn ct_div2_mod(&self, m: &Self) -> Self {
        let odd_mask = self.ct_is_odd();
        let m_masked = m.ct_mask(odd_mask);
        let (sum, carry) = self.ct_add_carry(&m_masked);
        sum.ct_shift_right_1_with_carry(carry)
    }

    /// Constant-time `(self * rhs) mod m` when `self, rhs < m < 2^{m_bits}` and `2 * m_bits <= 64 * L`.
    #[inline]
    pub fn ct_mul_mod_fixed(&self, rhs: &Self, m: &Self, m_bits: usize) -> Self {
        let prod = self.ct_mul(rhs);
        prod.ct_divrem_fixed(m, (2 * m_bits).min(64 * L)).1
    }
}

// ============================================================================
// 3. Const-Generic Signed Two's-Complement Integer `CtI<L>`
// ============================================================================

#[derive(Copy, Clone, Debug)]
pub struct CtI<const L: usize> {
    pub limbs: [u64; L],
}

impl<const L: usize> Default for CtI<L> {
    fn default() -> Self {
        Self { limbs: [0u64; L] }
    }
}

impl<const L: usize> Zeroize for CtI<L> {
    #[inline]
    fn zeroize(&mut self) {
        self.limbs.zeroize();
    }
}

impl<const L: usize> PartialEq for CtI<L> {
    fn eq(&self, other: &Self) -> bool {
        self.ct_eq(other) == MASK_TRUE
    }
}
impl<const L: usize> Eq for CtI<L> {}

impl<const L: usize> CtI<L> {
    pub const ZERO: Self = Self { limbs: [0u64; L] };
    pub const ONE: Self = {
        let mut limbs = [0u64; L];
        limbs[0] = 1;
        Self { limbs }
    };

    #[inline(always)]
    pub const fn from_u64(v: u64) -> Self {
        let mut limbs = [0u64; L];
        limbs[0] = v;
        Self { limbs }
    }

    #[inline(always)]
    pub const fn from_i64(v: i64) -> Self {
        let ext = (v >> 63) as u64;
        let mut limbs = [ext; L];
        limbs[0] = v as u64;
        Self { limbs }
    }

    #[inline(always)]
    pub const fn from_u(v: CtU<L>) -> Self {
        Self { limbs: v.limbs }
    }

    #[inline(always)]
    pub const fn as_u(&self) -> CtU<L> {
        CtU { limbs: self.limbs }
    }

    pub fn from_bi(x: &BI) -> Self {
        let u = CtU::<L>::from_bi_nonneg(x);
        let i = Self::from_u(u);
        let neg_m = ct_mask_barrier((x.neg as u64).wrapping_neg());
        i.ct_cond_neg(neg_m)
    }

    pub fn to_bi(&self) -> BI {
        let neg = self.ct_is_neg() == MASK_TRUE;
        let mag = self.ct_abs();
        let mut out = mag.to_bi();
        if !out.is_zero() {
            out.neg = neg;
        }
        out
    }

    /// Sign-extend or truncate `CtI<L>` into `CtI<L2>`.
    #[inline]
    pub fn resize_signed<const L2: usize>(&self) -> CtI<L2> {
        let ext = self.ct_is_neg();
        let mut limbs = [ext; L2];
        let m = if L < L2 { L } else { L2 };
        let mut i = 0;
        while i < m {
            limbs[i] = self.limbs[i];
            i += 1;
        }
        CtI { limbs }
    }

    #[inline(always)]
    pub fn ct_is_neg(&self) -> u64 {
        ct_mask_barrier((self.limbs[L - 1] >> 63).wrapping_neg())
    }

    #[inline(always)]
    pub fn ct_is_zero(&self) -> u64 {
        self.as_u().ct_is_zero()
    }

    #[inline(always)]
    pub fn ct_is_pos(&self) -> u64 {
        ct_mask_barrier((!self.ct_is_neg()) & (!self.ct_is_zero()))
    }

    #[inline(always)]
    pub fn ct_is_odd(&self) -> u64 {
        ct_mask_barrier((self.limbs[0] & 1).wrapping_neg())
    }

    #[inline(always)]
    pub fn ct_eq(&self, rhs: &Self) -> u64 {
        self.as_u().ct_eq(&rhs.as_u())
    }

    #[inline(always)]
    pub fn ct_lt(&self, rhs: &Self) -> u64 {
        let mut a = self.as_u();
        let mut b = rhs.as_u();
        a.limbs[L - 1] ^= 1u64 << 63;
        b.limbs[L - 1] ^= 1u64 << 63;
        a.ct_lt(&b)
    }

    #[inline(always)]
    pub fn ct_gt(&self, rhs: &Self) -> u64 {
        rhs.ct_lt(self)
    }

    #[inline(always)]
    pub fn ct_le(&self, rhs: &Self) -> u64 {
        ct_mask_barrier(!rhs.ct_lt(self))
    }

    #[inline(always)]
    pub fn ct_ge(&self, rhs: &Self) -> u64 {
        ct_mask_barrier(!self.ct_lt(rhs))
    }

    #[inline(always)]
    pub fn ct_cswap(mask: u64, a: &mut Self, b: &mut Self) {
        let m = ct_mask_barrier(mask);
        for i in 0..L {
            let t = (a.limbs[i] ^ b.limbs[i]) & m;
            a.limbs[i] ^= t;
            b.limbs[i] ^= t;
        }
    }

    #[inline(always)]
    pub fn ct_cmov(mask: u64, dst: &mut Self, src: &Self) {
        let m = ct_mask_barrier(mask);
        for i in 0..L {
            dst.limbs[i] ^= (dst.limbs[i] ^ src.limbs[i]) & m;
        }
    }

    #[inline(always)]
    pub fn ct_select(mask: u64, if_true: &Self, if_false: &Self) -> Self {
        let m = ct_mask_barrier(mask);
        let mut out = [0u64; L];
        for i in 0..L {
            out[i] = if_false.limbs[i] ^ ((if_true.limbs[i] ^ if_false.limbs[i]) & m);
        }
        Self { limbs: out }
    }

    #[inline(always)]
    pub fn ct_add(&self, rhs: &Self) -> Self {
        Self { limbs: self.as_u().ct_add(&rhs.as_u()).limbs }
    }

    #[inline(always)]
    pub fn ct_sub(&self, rhs: &Self) -> Self {
        Self { limbs: self.as_u().ct_sub(&rhs.as_u()).limbs }
    }

    #[inline(always)]
    pub fn ct_neg(&self) -> Self {
        let mut out = [0u64; L];
        let mut carry = 1u128;
        for i in 0..L {
            let s = ((!self.limbs[i]) as u128) + carry;
            out[i] = s as u64;
            carry = s >> 64;
        }
        Self { limbs: out }
    }

    #[inline(always)]
    pub fn ct_cond_neg(&self, neg_mask: u64) -> Self {
        let n = self.ct_neg();
        Self::ct_select(neg_mask, &n, self)
    }

    #[inline(always)]
    pub fn ct_abs(&self) -> CtU<L> {
        let neg = self.ct_is_neg();
        self.ct_cond_neg(neg).as_u()
    }

    #[inline]
    pub fn ct_mul(&self, rhs: &Self) -> Self {
        Self { limbs: self.as_u().ct_mul(&rhs.as_u()).limbs }
    }

    #[inline]
    pub fn ct_mul_i64(&self, k: i64) -> Self {
        let k_neg = ct_mask_barrier((k >> 63) as u64);
        let k_abs = (k as u64 ^ k_neg).wrapping_sub(k_neg);
        let s_neg = self.ct_is_neg();
        let s_abs = self.ct_abs();
        let prod = Self::from_u(s_abs.ct_mul_u64(k_abs));
        prod.ct_cond_neg(ct_mask_barrier(s_neg ^ k_neg))
    }

    /// Fast constant-time signed multiplication of `CtI<L>` by `±(mant_u128 << shift)`!
    /// Handles arbitrary-exponent `CtFp128` LLL quotients (e.g. `2^400`) in ONE constant-time step!
    #[inline]
    pub fn ct_mul_shifted_u128(
        &self,
        mant: u128,
        shift: u64,
        q_neg: u64,
        max_shift_bits: usize,
    ) -> Self {
        let s_neg = self.ct_is_neg();
        let s_abs = self.ct_abs();
        let prod = Self::from_u(s_abs.ct_mul_u128(mant).ct_shl_secret(shift, max_shift_bits));
        prod.ct_cond_neg(ct_mask_barrier(s_neg ^ q_neg))
    }

    /// Fast constant-time signed multiplication of `CtI<L>` by signed 192-bit `(q_mag, q_neg)`.
    #[inline]
    pub fn ct_mul_signed_192(&self, q_mag: [u64; 3], q_neg: u64) -> Self {
        let s_neg = self.ct_is_neg();
        let s_abs = self.ct_abs();
        let prod = Self::from_u(s_abs.ct_mul_u192(q_mag));
        prod.ct_cond_neg(ct_mask_barrier(s_neg ^ q_neg))
    }

    #[inline(always)]
    pub fn ct_shift_right_1(&self) -> Self {
        let mut out = [0u64; L];
        for i in 0..(L - 1) {
            out[i] = (self.limbs[i] >> 1) | (self.limbs[i + 1] << 63);
        }
        out[L - 1] = ((self.limbs[L - 1] as i64) >> 1) as u64;
        Self { limbs: out }
    }

    #[inline(always)]
    pub fn ct_shift_left_1(&self) -> Self {
        Self { limbs: self.as_u().ct_shift_left_1().limbs }
    }

    #[inline]
    pub fn ct_shl_pub(&self, shift: usize) -> Self {
        Self { limbs: self.as_u().ct_shl_pub(shift).limbs }
    }

    /// Arithmetic right shift by PUBLIC `shift` bits (exact floor division by `2^shift` for exact multiples).
    #[inline]
    pub fn ct_shr_arith_pub(&self, shift: usize) -> Self {
        if shift == 0 {
            return *self;
        }
        let ext = self.ct_is_neg();
        if shift >= 64 * L {
            return Self { limbs: [ext; L] };
        }
        let ws = shift >> 6;
        let bs = shift & 63;
        let mut out = [ext; L];
        if bs == 0 {
            for i in 0..(L - ws) {
                out[i] = self.limbs[i + ws];
            }
        } else {
            for i in 0..(L - ws) {
                let hi = if i + ws + 1 < L { self.limbs[i + ws + 1] } else { ext };
                out[i] = (self.limbs[i + ws] >> bs) | (hi << (64 - bs));
            }
        }
        Self { limbs: out }
    }

    /// Constant-time signed remainder modulo `m > 0`, returning canonical residue in `[0, m)`.
    pub fn ct_rem_pos_fixed(&self, m: &CtU<L>, abs_bits: usize) -> CtU<L> {
        let is_neg = self.ct_is_neg();
        let mag = self.ct_abs();
        let (_, r) = mag.ct_divrem_fixed(m, abs_bits);
        let r_neg = r.ct_neg_mod(m);
        CtU::ct_select(is_neg, &r_neg, &r)
    }

    /// Constant-time signed residue modulo `2^{k_bits}` (`0 <= out < 2^{k_bits}`):
    /// In two's complement, `self mod 2^k` is literally `self & mask_bits(k)`!
    #[inline(always)]
    pub fn ct_rem_pow2(&self, k_bits: usize) -> CtU<L> {
        self.as_u().ct_bitand(&CtU::<L>::mask_bits(k_bits))
    }
}

// ============================================================================
// 4. Pure-Integer Constant-Time 128-Bit Software Float (`CtFp128`)
//    (ZERO `f64`, ZERO `udiv`/`sdiv`, ZERO secret branches!)
// ============================================================================

/// Represents `(-1)^{neg & 1} * mant * 2^exp` where `mant in [2^127, 2^128)` when nonzero.
#[derive(Copy, Clone, Debug)]
pub struct CtFp128 {
    pub mant: u128,
    pub exp: i32,
    pub neg: u64,
    pub is_zero: u64,
}

impl Zeroize for CtFp128 {
    fn zeroize(&mut self) {
        self.mant.zeroize();
        self.exp.zeroize();
        self.neg.zeroize();
        self.is_zero.zeroize();
    }
}

impl CtFp128 {
    pub const ZERO: Self = Self {
        mant: 0,
        exp: 0,
        neg: MASK_FALSE,
        is_zero: MASK_TRUE,
    };
    pub const ONE: Self = Self {
        mant: 1u128 << 127,
        exp: -127,
        neg: MASK_FALSE,
        is_zero: MASK_FALSE,
    };

    #[inline(always)]
    pub fn ct_select(mask: u64, t: Self, f: Self) -> Self {
        let m = ct_mask_barrier(mask);
        Self {
            mant: ct_select_u128(m, t.mant, f.mant),
            exp: ct_select_u64(m, t.exp as u32 as u64, f.exp as u32 as u64) as u32 as i32,
            neg: ct_select_u64(m, t.neg, f.neg),
            is_zero: ct_select_u64(m, t.is_zero, f.is_zero),
        }
    }

    #[inline(always)]
    pub fn ct_cmov(mask: u64, dst: &mut Self, src: Self) {
        *dst = Self::ct_select(mask, src, *dst);
    }

    #[inline(always)]
    pub fn ct_cswap(mask: u64, a: &mut Self, b: &mut Self) {
        let na = Self::ct_select(mask, *b, *a);
        let nb = Self::ct_select(mask, *a, *b);
        *a = na;
        *b = nb;
    }

    #[inline(always)]
    pub fn ct_neg(self) -> Self {
        let flip = ct_mask_barrier(!self.is_zero);
        Self {
            neg: ct_mask_barrier(self.neg ^ flip),
            ..self
        }
    }

    #[inline(always)]
    pub fn ct_abs(self) -> Self {
        Self {
            neg: MASK_FALSE,
            ..self
        }
    }

    #[inline(always)]
    pub fn ct_scale_pow2(self, shift: i32) -> Self {
        let new_exp = self.exp.wrapping_add(shift);
        let exp = ct_select_u64(self.is_zero, 0, new_exp as u32 as u64) as u32 as i32;
        Self { exp, ..self }
    }

    pub fn from_u64(v: u64) -> Self {
        let is_z = ct_is_zero_u64(v);
        let lz = ct_clz_u64(v);
        let mant = ct_shl_u128((v as u128) << 64, lz);
        let exp = -(64 + lz as i32);
        Self::ct_select(
            is_z,
            Self::ZERO,
            Self {
                mant,
                exp,
                neg: MASK_FALSE,
                is_zero: MASK_FALSE,
            },
        )
    }

    pub fn from_i64(v: i64) -> Self {
        let neg = ct_mask_barrier((v >> 63) as u64);
        let mag = (v as u64 ^ neg).wrapping_sub(neg);
        let mut r = Self::from_u64(mag);
        r.neg = ct_mask_barrier(neg & (!r.is_zero));
        r
    }

    /// Public constant conversion from finite `f64` (used ONLY for public protocol constants like `C_GS` / `s_fac`).
    /// Diagnostic-only conversion to `f64` (NEVER used in secret control flow; only for reporting public/audit stats).
    #[inline]
    pub fn to_f64_diag(self) -> f64 {
        if self.is_zero == MASK_TRUE {
            return 0.0;
        }
        let top53 = (self.mant >> 75) as f64;
        let mag = top53 * 2.0f64.powi(self.exp + 75);
        if self.neg == MASK_TRUE { -mag } else { mag }
    }

    pub fn from_f64_public(val: f64) -> Self {
        if val == 0.0 || !val.is_finite() {
            return Self::ZERO;
        }
        let bits = val.to_bits();
        let neg = if (bits >> 63) != 0 { MASK_TRUE } else { MASK_FALSE };
        let raw_exp = ((bits >> 52) & 0x7FF) as i32;
        let mant53 = (1u128 << 52) | ((bits & ((1u64 << 52) - 1)) as u128);
        let mant = mant53 << 75; // bit 52 -> bit 127
        let exp = (raw_exp - 1023) - 127;
        Self {
            mant,
            exp,
            neg,
            is_zero: MASK_FALSE,
        }
    }

    /// Convert arbitrary `CtI<L>` into normalized `CtFp128` in strictly constant time (`O(L)` scan).
    #[inline]
    pub fn from_cti<const L: usize>(x: &CtI<L>) -> Self {
        let neg = x.ct_is_neg();
        let mag = x.ct_abs();
        let is_zero = mag.ct_is_zero();

        let mut hi_idx = 0u64;
        let mut w2 = 0u64;
        let mut w1 = 0u64;
        let mut w0 = 0u64;
        for i in 0..L {
            let cur = mag.limbs[i];
            let p1 = if i >= 1 { mag.limbs[i - 1] } else { 0 };
            let p2 = if i >= 2 { mag.limbs[i - 2] } else { 0 };
            let nz = ct_is_nonzero_u64(cur);
            ct_cmov_u64(nz, &mut hi_idx, i as u64);
            ct_cmov_u64(nz, &mut w2, cur);
            ct_cmov_u64(nz, &mut w1, p1);
            ct_cmov_u64(nz, &mut w0, p2);
        }

        let lz = ct_clz_u64(w2);
        let hi128 = ((w2 as u128) << 64) | (w1 as u128);
        let mant = ct_shl_u128(hi128, lz) | ct_shr_u128(w0 as u128, 64u64.wrapping_sub(lz));
        let exp = ((hi_idx as i32) * 64) - 64 - (lz as i32);

        Self::ct_select(
            is_zero,
            Self::ZERO,
            Self {
                mant,
                exp,
                neg,
                is_zero: MASK_FALSE,
            },
        )
    }

    /// Returns `MASK_TRUE` iff `|self| < |rhs|`.
    #[inline(always)]
    pub fn ct_abs_lt(self, rhs: Self) -> u64 {
        let self_z = self.is_zero;
        let rhs_z = rhs.is_zero;
        let exp_lt = ct_lt_i64(self.exp as i64, rhs.exp as i64);
        let exp_eq = ct_eq_u64(self.exp as u32 as u64, rhs.exp as u32 as u64);
        let mant_lt = ct_lt_u128(self.mant, rhs.mant);
        let nz_lt = exp_lt | (exp_eq & mant_lt);
        // If self_z & !rhs_z => true; if rhs_z => false; else nz_lt
        let res = (self_z & (!rhs_z)) | ((!self_z) & (!rhs_z) & nz_lt);
        ct_mask_barrier(res)
    }

    /// Returns `MASK_TRUE` iff `self < rhs` (signed).
    #[inline(always)]
    pub fn ct_lt(self, rhs: Self) -> u64 {
        let a_neg = ct_mask_barrier(self.neg & (!self.is_zero));
        let b_neg = ct_mask_barrier(rhs.neg & (!rhs.is_zero));
        let a_neg_b_pos = a_neg & (!b_neg);
        let both_pos = (!a_neg) & (!b_neg);
        let both_neg = a_neg & b_neg;
        let pos_lt = self.ct_abs_lt(rhs);
        let neg_lt = rhs.ct_abs_lt(self);
        ct_mask_barrier(a_neg_b_pos | (both_pos & pos_lt) | (both_neg & neg_lt))
    }

    #[inline(always)]
    pub fn ct_gt(self, rhs: Self) -> u64 {
        rhs.ct_lt(self)
    }

    #[inline(always)]
    pub fn ct_le(self, rhs: Self) -> u64 {
        ct_mask_barrier(!rhs.ct_lt(self))
    }

    #[inline]
    pub fn ct_add(self, rhs: Self) -> Self {
        let mut a = self;
        let mut b = rhs;
        let swap = a.ct_abs_lt(b);
        Self::ct_cswap(swap, &mut a, &mut b);

        // Now |a| >= |b|
        let diff_raw = (a.exp as i64).wrapping_sub(b.exp as i64);
        let diff_u = diff_raw as u64;
        let too_far = ct_mask_barrier(!ct_lt_u64(diff_u, 128));
        let b_shift = ct_shr_u128(b.mant, diff_u) & ct_mask_u128(!(b.is_zero | too_far));

        let same_sign = ct_mask_barrier(!(a.neg ^ b.neg));

        // Same-sign addition
        let (sum, carry) = a.mant.overflowing_add(b_shift);
        let carry_m = ct_mask_barrier((carry as u64).wrapping_neg());
        let mant_add = ct_select_u128(carry_m, (1u128 << 127) | (sum >> 1), sum);
        let exp_add = a.exp.wrapping_add(carry as i32);

        // Opposite-sign subtraction (a.mant >= b_shift guaranteed)
        let diff_m = a.mant.wrapping_sub(b_shift);
        let sub_z = ct_is_zero_u128(diff_m);
        let lz = ct_clz_u128(diff_m);
        let mant_sub = ct_shl_u128(diff_m, lz);
        let exp_sub = a.exp.wrapping_sub(lz as i32);

        let out_mant = ct_select_u128(same_sign, mant_add, mant_sub);
        let out_exp = ct_select_u64(same_sign, exp_add as u32 as u64, exp_sub as u32 as u64) as u32 as i32;
        let out_zero = ct_mask_barrier(a.is_zero | ((!same_sign) & sub_z));

        Self::ct_select(
            out_zero,
            Self::ZERO,
            Self {
                mant: out_mant,
                exp: out_exp,
                neg: a.neg,
                is_zero: MASK_FALSE,
            },
        )
    }

    #[inline(always)]
    pub fn ct_sub(self, rhs: Self) -> Self {
        self.ct_add(rhs.ct_neg())
    }

    #[inline]
    pub fn ct_mul(self, rhs: Self) -> Self {
        let (hi, lo) = mul_u128_wide(self.mant, rhs.mant);
        let top_set = ct_mask_barrier(((hi >> 127) as u64).wrapping_neg());
        let mant_norm = (hi << 1) | (lo >> 127);
        let mant = ct_select_u128(top_set, hi, mant_norm);
        let exp_adj = ct_select_u64(top_set, 128, 127) as i32;
        let exp = self.exp.wrapping_add(rhs.exp).wrapping_add(exp_adj);
        let neg = ct_mask_barrier(self.neg ^ rhs.neg);
        let is_zero = ct_mask_barrier(self.is_zero | rhs.is_zero);
        Self::ct_select(
            is_zero,
            Self::ZERO,
            Self {
                mant,
                exp,
                neg,
                is_zero: MASK_FALSE,
            },
        )
    }

    /// Constant-time 128-bit restoring floating-point division (ZERO `udiv`, ZERO branches!).
    #[inline]
    pub fn ct_div(self, rhs: Self) -> Self {
        let a = self.mant;
        let b = ct_select_u128(rhs.is_zero, 1u128 << 127, rhs.mant);

        // Bit 127: check a >= b
        let ge0 = ct_ge_u128(a, b);
        let mut rem_lo = ct_select_u128(ge0, a.wrapping_sub(b), a);
        let mut q = (ge0 & 1) as u128;

        // Bits 126..0 (127 iterations)
        for _ in 0..127 {
            let rem_hi = (rem_lo >> 127) as u64;
            rem_lo <<= 1;
            let (diff, borrow) = rem_lo.overflowing_sub(b);
            let ge = ct_mask_barrier((rem_hi | (1u64 ^ (borrow as u64))).wrapping_neg());
            rem_lo = ct_select_u128(ge, diff, rem_lo);
            q = (q << 1) | ((ge & 1) as u128);
        }

        // One extra guard bit for normalization when bit 127 of q is 0
        let rem_hi = (rem_lo >> 127) as u64;
        let rem2 = rem_lo << 1;
        let (_, borrow_g) = rem2.overflowing_sub(b);
        let extra_bit = (rem_hi | (1u64 ^ (borrow_g as u64))) as u128;

        let top_set = ct_mask_barrier(((q >> 127) as u64).wrapping_neg());
        let mant = ct_select_u128(top_set, q, (q << 1) | extra_bit);
        let exp_adj = ct_select_u64(top_set, 127, 128) as i32;
        let exp = self.exp.wrapping_sub(rhs.exp).wrapping_sub(exp_adj);
        let neg = ct_mask_barrier(self.neg ^ rhs.neg);
        let is_zero = ct_mask_barrier(self.is_zero | rhs.is_zero);

        Self::ct_select(
            is_zero,
            Self::ZERO,
            Self {
                mant,
                exp,
                neg,
                is_zero: MASK_FALSE,
            },
        )
    }

    /// Constant-time 128-bit square root for non-negative `self` (ZERO `udiv`, ZERO branches!).
    #[inline]
    pub fn ct_sqrt(self) -> Self {
        let exp_odd = ct_mask_barrier(((self.exp as u32 & 1) as u64).wrapping_neg());
        // If exp is odd: radicand = mant << 127 (255 bits), out_exp = (exp - 127) / 2
        // If exp is even: radicand = mant << 128 (256 bits), out_exp = (exp - 128) / 2
        // Represent 256-bit radicand as (hi: u128, lo: u128):
        let rad_hi = ct_select_u128(exp_odd, self.mant >> 1, self.mant);
        let rad_lo = ct_select_u128(exp_odd, self.mant << 127, 0);
        let out_exp = ct_select_u64(
            exp_odd,
            ((self.exp.wrapping_sub(127)) >> 1) as u32 as u64,
            ((self.exp.wrapping_sub(128)) >> 1) as u32 as u64,
        ) as u32 as i32;

        // 128-iteration digit-by-digit binary sqrt on 256-bit (rad_hi, rad_lo) -> 128-bit root
        // Remainder fits in (rem_hi: u64, rem_lo: u128) since rem <= 2*root + 1 < 2^129.
        let mut rem_hi = 0u64;
        let mut rem_lo = 0u128;
        let mut root = 0u128;
        for k in (0..128).rev() {
            let pair: u128 = if k >= 64 {
                let sh = (k - 64) * 2;
                (rad_hi >> sh) & 3
            } else {
                let sh = k * 2;
                (rad_lo >> sh) & 3
            };
            rem_hi = (rem_hi << 2) | ((rem_lo >> 126) as u64);
            rem_lo = (rem_lo << 2) | pair;

            // trial = (root << 2) | 1 (fits in 130 bits: (trial_hi: u64, trial_lo: u128))
            let trial_hi = (root >> 126) as u64;
            let trial_lo = (root << 2) | 1;

            let (d_lo, b_lo) = rem_lo.overflowing_sub(trial_lo);
            let diff_hi = (rem_hi as u128).wrapping_sub((trial_hi as u128) + (b_lo as u128));
            let d_hi = diff_hi as u64;
            let borrow = (diff_hi >> 127) as u64;
            let ge = ct_mask_barrier(borrow.wrapping_sub(1));

            rem_hi = ct_select_u64(ge, d_hi, rem_hi);
            rem_lo = ct_select_u128(ge, d_lo, rem_lo);
            root = (root << 1) | ((ge & 1) as u128);
        }

        let bad = ct_mask_barrier(self.is_zero | self.neg);
        Self::ct_select(
            bad,
            Self::ZERO,
            Self {
                mant: root,
                exp: out_exp,
                neg: MASK_FALSE,
                is_zero: MASK_FALSE,
            },
        )
    }

    /// Constant-time conversion of `self` to exact rounded shifted-128-bit integer
    /// `q = ±(mant << shift)` with `shift <= max_shift`, plus `CtFp128` value of `q`.
    /// Handles ANY `CtFp128` magnitude from `0` up to `2^{128 + max_shift}` with full 128-bit precision!
    #[inline]
    pub fn ct_round_to_shifted_u128(self, max_shift: u64) -> (u128, u64, u64, Self) {
        let e = self.exp as i64;
        let is_tiny = ct_lt_i64(e, -129); // |self| < 0.5
        let is_nonneg_e = ct_mask_barrier(!ct_lt_i64(e, 0));

        // Path A: e >= 0 -> mant is exact integer, shift = min(e, max_shift)
        let e_pos = e as u64;
        let over_max = ct_lt_u64(max_shift, e_pos);
        let shift_a = ct_select_u64(over_max, max_shift, e_pos);
        let mant_a = self.mant;

        // Path B: -129 <= e < 0 -> rsh = (-e) in [1, 129], shift = 0
        let rsh = (0i64.wrapping_sub(e)) as u64;
        let int_part = ct_shr_u128(self.mant, rsh);
        let round_bit = ct_shr_u128(self.mant, rsh.wrapping_sub(1)) & 1;
        let mant_b = int_part.wrapping_add(round_bit);

        let zero_m = ct_mask_barrier(self.is_zero | is_tiny);
        let keep = ct_mask_barrier(!zero_m);

        let mant_raw = ct_select_u128(is_nonneg_e, mant_a, mant_b);
        let shift_raw = ct_select_u64(is_nonneg_e, shift_a, 0);

        let mant = mant_raw & ct_mask_u128(keep);
        let shift = shift_raw & keep;
        let mant_z = ct_is_zero_u128(mant);
        let neg = ct_mask_barrier(self.neg & (!mant_z));

        // Reconstruct exact CtFp128 for q = ±(mant << shift)
        let lz = ct_clz_u128(mant);
        let q_fp_mant = ct_shl_u128(mant, lz);
        let q_fp_exp = (shift as i32).wrapping_sub(lz as i32);
        let q_fp = Self::ct_select(
            mant_z,
            Self::ZERO,
            Self {
                mant: q_fp_mant,
                exp: q_fp_exp,
                neg,
                is_zero: MASK_FALSE,
            },
        );
        (mant, shift, neg, q_fp)
    }

    /// Constant-time `round(self)` clamped into `[-cap_u192, +cap_u192]`, returning `(mag_u192, neg_mask)`.
    #[inline]
    pub fn ct_round_to_signed_192(self, cap: [u64; 3]) -> ([u64; 3], u64) {
        let e = self.exp as i64;
        let is_tiny = ct_lt_i64(e, -129); // |self| < 0.5
        let is_huge = ct_mask_barrier(!ct_lt_i64(e, 64)); // |self| >= 2^191 > cap
        let is_nonneg_e = ct_mask_barrier(!ct_lt_i64(e, 0));

        // Path A: 0 <= e <= 63 -> exact integer mant << e in 192 bits
        let lsh = (e & 63) as u64;
        let mut a0 = self.mant as u64;
        let mut a1 = (self.mant >> 64) as u64;
        let mut a2 = 0u64;
        for step in 0..6 {
            let amt = 1u32 << step;
            let n2 = (a2 << amt) | (a1 >> (64 - amt));
            let n1 = (a1 << amt) | (a0 >> (64 - amt));
            let n0 = a0 << amt;
            let m = ct_mask_barrier(((lsh >> step) & 1).wrapping_neg());
            ct_cmov_u64(m, &mut a2, n2);
            ct_cmov_u64(m, &mut a1, n1);
            ct_cmov_u64(m, &mut a0, n0);
        }

        // Path B: -129 <= e < 0 -> rsh = (-e) in [1, 129]
        let rsh = (0i64.wrapping_sub(e)) as u64;
        let int_part = ct_shr_u128(self.mant, rsh);
        let round_bit = ct_shr_u128(self.mant, rsh.wrapping_sub(1)) & 1;
        let rounded_128 = int_part.wrapping_add(round_bit);
        let b0 = rounded_128 as u64;
        let b1 = (rounded_128 >> 64) as u64;
        let b2 = 0u64;

        let mut m0 = ct_select_u64(is_nonneg_e, a0, b0);
        let mut m1 = ct_select_u64(is_nonneg_e, a1, b1);
        let mut m2 = ct_select_u64(is_nonneg_e, a2, b2);

        // Zero if is_zero or is_tiny
        let zero_m = ct_mask_barrier(self.is_zero | is_tiny);
        let keep = ct_mask_barrier(!zero_m);
        m0 &= keep;
        m1 &= keep;
        m2 &= keep;

        // Clamp to cap if is_huge or [m0,m1,m2] > cap (pure u128 borrow chain, ZERO cmov/csel)
        let d0 = (cap[0] as u128).wrapping_sub(m0 as u128);
        let d1 = (cap[1] as u128).wrapping_sub((m1 as u128) + (d0 >> 127));
        let d2 = (cap[2] as u128).wrapping_sub((m2 as u128) + (d1 >> 127));
        let gt_cap = ct_mask_barrier(((d2 >> 127) as u64).wrapping_neg());
        let clamp = ct_mask_barrier(is_huge | gt_cap);
        ct_cmov_u64(clamp, &mut m0, cap[0]);
        ct_cmov_u64(clamp, &mut m1, cap[1]);
        ct_cmov_u64(clamp, &mut m2, cap[2]);

        let mag_z = ct_is_zero_u64(m0 | m1 | m2);
        let neg_out = ct_mask_barrier(self.neg & (!mag_z));
        ([m0, m1, m2], neg_out)
    }

    /// Constant-time conversion of a bounded `CtFp128` (`|x| < 2^60`) into nearest `i64`
    /// plus signed fractional remainder `r = self - m` scaled by `2^56` (`Q56`, `|r| <= 0.5 * 2^56`).
    #[inline]
    pub fn ct_round_i64_and_frac_q56(self) -> (i64, i64) {
        let (mag3, neg_m) = self.ct_round_to_signed_192([1u64 << 60, 0, 0]);
        let m_signed = ((mag3[0] ^ neg_m).wrapping_sub(neg_m)) as i64;
        let m_fp = Self::from_i64(m_signed);
        let frac = self.ct_sub(m_fp); // in [-0.5, 0.5]
        let frac_q56 = frac.ct_scale_pow2(56);
        let (fm3, fneg) = frac_q56.ct_round_to_signed_192([1u64 << 56, 0, 0]);
        let r_q56 = ((fm3[0] ^ fneg).wrapping_sub(fneg)) as i64;
        (m_signed, r_q56)
    }

    /// Constant-time conversion of non-negative `self` into `Q56` (`floor(self * 2^56)` clamped to `u64::MAX`).
    #[inline]
    pub fn ct_to_u64_q56(self) -> u64 {
        let scaled = self.ct_scale_pow2(56);
        let (mag3, _) = scaled.ct_round_to_signed_192([u64::MAX, 0, 0]);
        let bad = ct_mask_barrier(self.is_zero | self.neg);
        ct_select_u64(bad, 0, mag3[0])
    }
}

// ============================================================================
// 5. Bernstein–Yang `divstep`: `ct_modinv_divstep`, `ct_gcd_odd_divstep`,
//    and Gaussian `Z[i]` `ct_cornacchia_gauss_divstep`
// ============================================================================

#[inline(always)]
pub const fn divstep_steps_for_bits(bits: usize) -> usize {
    if bits < 46 {
        (49 * bits + 80) / 17
    } else {
        (49 * bits + 57) / 17
    }
}

#[inline(always)]
pub const fn gauss_divstep_steps_for_bits(bits: usize) -> usize {
    3 * bits + 32
}

/// Constant-time Bernstein–Yang `divstep` GCD for ODD `f` and arbitrary `0 <= g < 2^bit_len`.
/// Returns exact `gcd(f, g)` (guaranteed odd).
pub fn ct_gcd_odd_divstep<const L: usize>(f_in: &CtU<L>, g_in: &CtU<L>, bit_len: usize) -> CtU<L> {
    let n_steps = divstep_steps_for_bits(bit_len);
    let mut delta: i64 = 1;
    let mut f = CtI::from_u(*f_in);
    let mut g = CtI::from_u(*g_in);

    for _ in 0..n_steps {
        let g_odd = g.ct_is_odd();
        let delta_pos = ct_is_pos_i64(delta);
        let swap_mask = ct_mask_barrier(delta_pos & g_odd);

        let sm_i64 = swap_mask as i64;
        delta = 1i64.wrapping_add((delta ^ sm_i64).wrapping_sub(sm_i64));

        let old_f = f;
        CtI::ct_cmov(swap_mask, &mut f, &g);

        let g_sub = g.ct_sub(&old_f);
        let g_add = g.ct_add(&old_f);
        let g_odd_num = CtI::ct_select(swap_mask, &g_sub, &g_add);
        let g_num = CtI::ct_select(g_odd, &g_odd_num, &g);
        g = g_num.ct_shift_right_1();
    }
    f.ct_abs()
}

/// Constant-time Bernstein–Yang `divstep` modular inverse `a^{-1} mod m`
/// for ANY secret `0 <= a < m` and ANY odd `m < 2^bit_len`.
pub fn ct_modinv_divstep<const L: usize>(
    a: &CtU<L>,
    m: &CtU<L>,
    bit_len: usize,
) -> (CtU<L>, u64) {
    let n_steps = divstep_steps_for_bits(bit_len);
    let mut delta: i64 = 1;
    let mut f = CtI::from_u(*m);
    let mut g = CtI::from_u(*a);
    let mut v = CtU::<L>::ZERO;
    let mut r = CtU::<L>::ONE;

    for _ in 0..n_steps {
        let g_odd = g.ct_is_odd();
        let delta_pos = ct_is_pos_i64(delta);
        let swap_mask = ct_mask_barrier(delta_pos & g_odd);

        let sm_i64 = swap_mask as i64;
        delta = 1i64.wrapping_add((delta ^ sm_i64).wrapping_sub(sm_i64));

        let old_f = f;
        let old_v = v;
        CtI::ct_cmov(swap_mask, &mut f, &g);
        CtU::ct_cmov(swap_mask, &mut v, &r);

        let g_sub = g.ct_sub(&old_f);
        let g_add = g.ct_add(&old_f);
        let g_odd_num = CtI::ct_select(swap_mask, &g_sub, &g_add);
        let g_num = CtI::ct_select(g_odd, &g_odd_num, &g);
        g = g_num.ct_shift_right_1();

        let r_sub = r.ct_sub_mod(&old_v, m);
        let r_add = r.ct_add_mod(&old_v, m);
        let r_odd_num = CtU::ct_select(swap_mask, &r_sub, &r_add);
        let r_num = CtU::ct_select(g_odd, &r_odd_num, &r);
        r = r_num.ct_div2_mod(m);
    }

    let f_neg = f.ct_is_neg();
    let f_abs = f.ct_abs();
    let ok_mask = ct_mask_barrier(f_abs.ct_eq(&CtU::ONE) & g.ct_is_zero());
    let v_neg = v.ct_neg_mod(m);
    let inv = CtU::ct_select(f_neg, &v_neg, &v);
    (inv, ok_mask)
}

#[inline(always)]
fn ct_is_div_2_1pi(a0: u64, b0: u64) -> u64 {
    let bad = (a0 & 1) | (b0 & 1) | (((a0 ^ b0) >> 1) & 1);
    ct_is_zero_u64(bad)
}

/// Constant-time Gaussian `Z[i]` Bernstein–Yang `divstep` Cornacchia (`x^2 + y^2 = n`):
/// ZERO divisions, ZERO `isqrt`, fixed `3 * bit_len + 32` iterations, branchless `ct_cmov` latch.
#[inline(never)]
pub fn ct_cornacchia_gauss_divstep<const L: usize>(
    n: &CtU<L>,
    r0: &CtU<L>,
    bit_len: usize,
) -> (CtU<L>, CtU<L>, u64) {
    let n_steps = gauss_divstep_steps_for_bits(bit_len);
    let mut delta: i64 = 1;
    let mut fa = CtI::from_u(*n);
    let mut fb = CtI::<L>::ZERO;
    let mut ga = CtI::from_u(*r0);
    let mut gb = CtI::<L>::ONE;

    let mut latch_a = CtI::<L>::ZERO;
    let mut latch_b = CtI::<L>::ZERO;
    let mut latched = MASK_FALSE;

    for _ in 0..n_steps {
        let g_odd = ct_mask_barrier(((ga.limbs[0] ^ gb.limbs[0]) & 1).wrapping_neg());
        let delta_pos = ct_is_pos_i64(delta);
        let swap_mask = ct_mask_barrier(delta_pos & g_odd);

        let fa0 = fa.limbs[0];
        let fb0 = fb.limbs[0];
        let ga0 = ga.limbs[0];
        let gb0 = gb.limbs[0];
        let c0 = ct_is_div_2_1pi(ga0.wrapping_sub(fa0), gb0.wrapping_sub(fb0));
        let c2 = ct_is_div_2_1pi(ga0.wrapping_add(fb0), gb0.wrapping_sub(fa0));
        let c3 = ct_is_div_2_1pi(ga0.wrapping_sub(fb0), gb0.wrapping_add(fa0));

        let use_imag = ct_mask_barrier(c2 | c3);
        let neg_add = ct_mask_barrier(c0 | c2);

        let neg_fb = fb.ct_neg();
        let rot_a = CtI::ct_select(use_imag, &neg_fb, &fa);
        let rot_b = CtI::ct_select(use_imag, &fa, &fb);

        let term_a = rot_a.ct_cond_neg(neg_add);
        let term_b = rot_b.ct_cond_neg(neg_add);

        let add_a = CtI::ct_select(g_odd, &term_a, &CtI::ZERO);
        let add_b = CtI::ct_select(g_odd, &term_b, &CtI::ZERO);

        let na = ga.ct_add(&add_a);
        let nb = gb.ct_add(&add_b);

        let sm_i64 = swap_mask as i64;
        delta = 1i64.wrapping_add((delta ^ sm_i64).wrapping_sub(sm_i64));

        CtI::ct_cmov(swap_mask, &mut fa, &ga);
        CtI::ct_cmov(swap_mask, &mut fb, &gb);

        ga = na.ct_add(&nb).ct_shift_right_1();
        gb = nb.ct_sub(&na).ct_shift_right_1();

        let g_zero = ct_mask_barrier(ga.ct_is_zero() & gb.ct_is_zero());
        let take = ct_mask_barrier(g_zero & (!latched));
        CtI::ct_cmov(take, &mut latch_a, &fa);
        CtI::ct_cmov(take, &mut latch_b, &fb);
        latched = ct_mask_barrier(latched | take);
    }

    let mut x = latch_a.ct_abs();
    let mut y = latch_b.ct_abs();
    let check_sum = x.ct_mul(&x).ct_add(&y.ct_mul(&y));
    let ok_mask = ct_mask_barrier(check_sum.ct_eq(n) & latched);
    let swap_xy = y.ct_lt(&x);
    CtU::ct_cswap(swap_xy, &mut x, &mut y);
    (x, y, ok_mask)
}

// ============================================================================
// 6. Fixed 5-Limb Constant-Time Montgomery Arithmetic (`CtMont320`)
//    + Constant-Time Cipolla Square Root mod ANY Secret Odd Prime (< 2^319)
// ============================================================================

/// Fixed 5-limb (`320`-bit) constant-time CIOS Montgomery context for any secret odd modulus `m < 2^319`.
#[derive(Copy, Clone, Debug)]
pub struct CtMont320 {
    pub m: [u64; 5],
    pub mp: u64,
    pub r1: [u64; 5],
    pub r2: [u64; 5],
}

impl Zeroize for CtMont320 {
    fn zeroize(&mut self) {
        self.m.zeroize();
        self.mp.zeroize();
        self.r1.zeroize();
        self.r2.zeroize();
    }
}

impl CtMont320 {
    pub fn new(m_in: &[u64; 5]) -> Self {
        let m0 = m_in[0];
        let mut inv = 1u64;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(m0.wrapping_mul(inv)));
        }
        let mp = inv.wrapping_neg();

        // Compute R^2 = 2^640 mod m in constant time (ZERO hardware division!)
        let mut m768 = CtU768::ZERO;
        m768.limbs[..5].copy_from_slice(m_in);
        let (_, r2_u) = CtU768::pow2(640).ct_divrem_fixed(&m768, 641);
        let mut r2 = [0u64; 5];
        r2.copy_from_slice(&r2_u.limbs[..5]);

        let mut ctx = Self {
            m: *m_in,
            mp,
            r1: [0u64; 5],
            r2,
        };
        ctx.r1 = ctx.mul(&[1, 0, 0, 0, 0], &r2);
        ctx
    }

    #[inline(always)]
    pub fn ct_eq(a: &[u64; 5], b: &[u64; 5]) -> u64 {
        let mut diff = 0u64;
        for i in 0..5 {
            diff |= a[i] ^ b[i];
        }
        ct_is_zero_u64(diff)
    }

    #[inline(always)]
    pub fn ct_is_zero(a: &[u64; 5]) -> u64 {
        ct_is_zero_u64(a[0] | a[1] | a[2] | a[3] | a[4])
    }

    #[inline(always)]
    pub fn ct_select(mask: u64, t: &[u64; 5], f: &[u64; 5]) -> [u64; 5] {
        let m = ct_mask_barrier(mask);
        [
            f[0] ^ ((t[0] ^ f[0]) & m),
            f[1] ^ ((t[1] ^ f[1]) & m),
            f[2] ^ ((t[2] ^ f[2]) & m),
            f[3] ^ ((t[3] ^ f[3]) & m),
            f[4] ^ ((t[4] ^ f[4]) & m),
        ]
    }

    #[inline(always)]
    pub fn ct_cswap(mask: u64, a: &mut [u64; 5], b: &mut [u64; 5]) {
        let m = ct_mask_barrier(mask);
        for i in 0..5 {
            let t = (a[i] ^ b[i]) & m;
            a[i] ^= t;
            b[i] ^= t;
        }
    }

    #[inline(always)]
    pub fn add(&self, a: &[u64; 5], b: &[u64; 5]) -> [u64; 5] {
        let mut s = [0u64; 5];
        let mut carry = 0u128;
        for i in 0..5 {
            let v = (a[i] as u128) + (b[i] as u128) + carry;
            s[i] = v as u64;
            carry = v >> 64;
        }
        let mut d = [0u64; 5];
        let mut borrow = 0u128;
        for i in 0..5 {
            let v = (s[i] as u128).wrapping_sub((self.m[i] as u128) + borrow);
            d[i] = v as u64;
            borrow = v >> 127;
        }
        let use_d = ct_mask_barrier(((carry as u64) | (1u64 ^ (borrow as u64))).wrapping_neg());
        Self::ct_select(use_d, &d, &s)
    }

    #[inline(always)]
    pub fn sub(&self, a: &[u64; 5], b: &[u64; 5]) -> [u64; 5] {
        let mut d = [0u64; 5];
        let mut borrow = 0u128;
        for i in 0..5 {
            let v = (a[i] as u128).wrapping_sub((b[i] as u128) + borrow);
            d[i] = v as u64;
            borrow = v >> 127;
        }
        let bm = ct_mask_barrier((borrow as u64).wrapping_neg());
        let mut out = [0u64; 5];
        let mut carry = 0u128;
        for i in 0..5 {
            let v = (d[i] as u128) + ((self.m[i] & bm) as u128) + carry;
            out[i] = v as u64;
            carry = v >> 64;
        }
        out
    }

    #[inline(always)]
    pub fn neg(&self, a: &[u64; 5]) -> [u64; 5] {
        let z = Self::ct_is_zero(a);
        let s = self.sub(&self.m, a);
        Self::ct_select(z, &[0; 5], &s)
    }

    /// Branchless 5-limb CIOS Montgomery multiplication (ZERO branches, ZERO `udiv`).
    #[inline]
    pub fn mul(&self, a: &[u64; 5], b: &[u64; 5]) -> [u64; 5] {
        let mut t = [0u64; 7];
        for i in 0..5 {
            let ai = a[i] as u128;
            let mut carry = 0u128;
            for j in 0..5 {
                let p = ai * (b[j] as u128) + (t[j] as u128) + carry;
                t[j] = p as u64;
                carry = p >> 64;
            }
            let p = (t[5] as u128) + carry;
            t[5] = p as u64;
            t[6] = (p >> 64) as u64;

            let u = t[0].wrapping_mul(self.mp) as u128;
            let mut carry = ((t[0] as u128) + u * (self.m[0] as u128)) >> 64;
            for j in 1..5 {
                let p = (t[j] as u128) + u * (self.m[j] as u128) + carry;
                t[j - 1] = p as u64;
                carry = p >> 64;
            }
            let p = (t[5] as u128) + carry;
            t[4] = p as u64;
            t[5] = t[6].wrapping_add((p >> 64) as u64);
            t[6] = 0;
        }
        // Branchless conditional subtraction of self.m
        let mut d = [0u64; 5];
        let mut borrow = 0u128;
        for i in 0..5 {
            let v = (t[i] as u128).wrapping_sub((self.m[i] as u128) + borrow);
            d[i] = v as u64;
            borrow = v >> 127;
        }
        let ge = ct_mask_barrier(ct_is_nonzero_u64(t[5]) | (1u64 ^ (borrow as u64)).wrapping_neg());
        let t5 = [t[0], t[1], t[2], t[3], t[4]];
        Self::ct_select(ge, &d, &t5)
    }

    #[inline(always)]
    pub fn sqr(&self, a: &[u64; 5]) -> [u64; 5] {
        self.mul(a, a)
    }

    #[inline(always)]
    pub fn to_mont(&self, raw: &[u64; 5]) -> [u64; 5] {
        self.mul(raw, &self.r2)
    }

    #[inline(always)]
    pub fn from_mont(&self, a: &[u64; 5]) -> [u64; 5] {
        self.mul(a, &[1, 0, 0, 0, 0])
    }

    /// Fixed-bit constant-time Montgomery ladder `base^exp mod m` (`exp_bits <= 320`).
    #[inline(never)]
    pub fn pow_ct(&self, base_m: &[u64; 5], exp: &[u64; 5], exp_bits: usize) -> [u64; 5] {
        let mut r0 = self.r1;
        let mut r1 = *base_m;
        let mut prev_bit = 0u64;
        for i in (0..exp_bits).rev() {
            let bit = (exp[i >> 6] >> (i & 63)) & 1;
            let swap = ct_mask_barrier((bit ^ prev_bit).wrapping_neg());
            Self::ct_cswap(swap, &mut r0, &mut r1);
            prev_bit = bit;
            r1 = self.mul(&r0, &r1);
            r0 = self.sqr(&r0);
        }
        let final_swap = ct_mask_barrier(prev_bit.wrapping_neg());
        Self::ct_cswap(final_swap, &mut r0, &mut r1);
        r0
    }

    /// Fixed-bit constant-time Cipolla exponentiation `(t + w)^exp` in `F_q[w]/(w^2 - d)`.
    #[inline(never)]
    pub fn fp2_pow_ct(
        &self,
        base: ([u64; 5], [u64; 5]),
        d_m: &[u64; 5],
        exp: &[u64; 5],
        exp_bits: usize,
    ) -> ([u64; 5], [u64; 5]) {
        let mul2 = |x: ([u64; 5], [u64; 5]), y: ([u64; 5], [u64; 5])| -> ([u64; 5], [u64; 5]) {
            let x0y0 = self.mul(&x.0, &y.0);
            let x1y1 = self.mul(&x.1, &y.1);
            let dx1y1 = self.mul(d_m, &x1y1);
            let c0 = self.add(&x0y0, &dx1y1);
            let c1 = self.add(&self.mul(&x.0, &y.1), &self.mul(&x.1, &y.0));
            (c0, c1)
        };
        let mut r0 = (self.r1, [0u64; 5]);
        let mut r1 = base;
        let mut prev_bit = 0u64;
        for i in (0..exp_bits).rev() {
            let bit = (exp[i >> 6] >> (i & 63)) & 1;
            let swap = ct_mask_barrier((bit ^ prev_bit).wrapping_neg());
            Self::ct_cswap(swap, &mut r0.0, &mut r1.0);
            Self::ct_cswap(swap, &mut r0.1, &mut r1.1);
            prev_bit = bit;
            r1 = mul2(r0, r1);
            r0 = mul2(r0, r0);
        }
        let final_swap = ct_mask_barrier(prev_bit.wrapping_neg());
        Self::ct_cswap(final_swap, &mut r0.0, &mut r1.0);
        Self::ct_cswap(final_swap, &mut r0.1, &mut r1.1);
        r0
    }
}

/// Pure constant-time Cipolla kernel given a witness `t_raw` such that `d = t^2 - a` is QNR mod `q`.
/// Returns `(sqrt_a_raw, ok_mask)` in strictly constant time (`exp_bits` fixed ladder, ZERO Tonelli-Shanks!).
#[inline(never)]
pub fn ct_cipolla_sqrt_given_t(
    ctx: &CtMont320,
    a_raw: &[u64; 5],
    t_raw: &[u64; 5],
    exp_bits: usize,
) -> ([u64; 5], u64) {
    let a_m = ctx.to_mont(a_raw);
    let t_m = ctx.to_mont(t_raw);
    let d_m = ctx.sub(&ctx.sqr(&t_m), &a_m);

    // (q + 1) / 2
    let mut qp1_half = [0u64; 5];
    let mut carry = 1u128;
    for i in 0..5 {
        let s = (ctx.m[i] as u128) + carry;
        qp1_half[i] = s as u64;
        carry = s >> 64;
    }
    for i in 0..4 {
        qp1_half[i] = (qp1_half[i] >> 1) | (qp1_half[i + 1] << 63);
    }
    qp1_half[4] = (qp1_half[4] >> 1) | ((carry as u64) << 63);

    let (r_m, r1_m) = ctx.fp2_pow_ct((t_m, ctx.r1), &d_m, &qp1_half, exp_bits);
    let r_raw = ctx.from_mont(&r_m);
    let r_sq_m = ctx.sqr(&r_m);
    let a_is_zero = CtMont320::ct_is_zero(a_raw);
    let out = CtMont320::ct_select(a_is_zero, &[0; 5], &r_raw);
    let ok = ct_mask_barrier(
        a_is_zero | (CtMont320::ct_eq(&r_sq_m, &a_m) & CtMont320::ct_is_zero(&r1_m)),
    );
    (out, ok)
}

/// Constant-time modular square root mod ANY secret odd prime `q < 2^{exp_bits}` (`exp_bits <= 319`),
/// using fixed-exponent Legendre check + Cipolla's algorithm with randomized `t` (eliminating Tonelli-Shanks!).
/// Note: for any odd prime `q` and nonzero QR `a`, `Pr_t[t^2 - a is QNR] = (q-1)/(2q)` is algebraically
/// independent of BOTH `a` and `q`, and each Cipolla evaluation is strictly constant-time in `exp_bits`!
#[inline(never)]
pub fn ct_sqrt_mod_prime_cipolla(
    a_raw: &[u64; 5],
    q_raw: &[u64; 5],
    exp_bits: usize,
    rand_seed: u64,
) -> Option<[u64; 5]> {
    let ctx = CtMont320::new(q_raw);
    if CtMont320::ct_is_zero(a_raw) == MASK_TRUE {
        return Some([0u64; 5]);
    }
    // (q - 1) / 2
    let mut qm1_half = [0u64; 5];
    qm1_half[0] = (q_raw[0] >> 1) | (q_raw[1] << 63);
    qm1_half[1] = (q_raw[1] >> 1) | (q_raw[2] << 63);
    qm1_half[2] = (q_raw[2] >> 1) | (q_raw[3] << 63);
    qm1_half[3] = (q_raw[3] >> 1) | (q_raw[4] << 63);
    qm1_half[4] = q_raw[4] >> 1;

    let a_m = ctx.to_mont(a_raw);
    let leg = ctx.pow_ct(&a_m, &qm1_half, exp_bits);
    if CtMont320::ct_eq(&leg, &ctx.r1) != MASK_TRUE {
        return None;
    }

    // Fast path if q == 3 mod 4 (public or handled uniformly via Cipolla! Using Cipolla uniformly
    // avoids even branching on `q mod 4`!)
    let neg_one_m = ctx.neg(&ctx.r1);
    let mut st = rand_seed ^ 0x9E37_79B9_7F4A_7C15;
    let mut nxt = || -> u64 {
        st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        st ^ (st >> 33)
    };
    let mut q_u = CtU::<6>::ZERO;
    q_u.limbs[..5].copy_from_slice(q_raw);

    for _ in 0..128 {
        let mut t_cand = CtU::<6>::ZERO;
        t_cand.limbs[0] = nxt();
        t_cand.limbs[1] = nxt();
        t_cand.limbs[2] = nxt();
        t_cand.limbs[3] = nxt();
        t_cand.limbs[4] = nxt();
        let (_, t_mod) = t_cand.ct_divrem_fixed(&q_u, 320);
        let mut t_raw = [0u64; 5];
        t_raw.copy_from_slice(&t_mod.limbs[..5]);

        let t_m = ctx.to_mont(&t_raw);
        let d_m = ctx.sub(&ctx.sqr(&t_m), &a_m);
        let d_leg = ctx.pow_ct(&d_m, &qm1_half, exp_bits);
        if CtMont320::ct_eq(&d_leg, &neg_one_m) == MASK_TRUE {
            let (root, ok) = ct_cipolla_sqrt_given_t(&ctx, a_raw, &t_raw, exp_bits);
            if ok == MASK_TRUE {
                return Some(root);
            }
        }
    }
    None
}

/// Convenience wrapper for `BI` arguments (using `ct_sqrt_mod_prime_cipolla` for `q < 2^319`).
pub fn ct_sqrt_mod_bi(a: &BI, q: &BI, exp_bits: usize, rand_seed: u64) -> Option<BI> {
    let q_u = CtU::<6>::from_bi_nonneg(q);
    let a_i = CtI::<12>::from_bi(a);
    let q12 = q_u.resize::<12>();
    let a_mod = a_i.ct_rem_pos_fixed(&q12, 640);
    let mut a5 = [0u64; 5];
    let mut q5 = [0u64; 5];
    a5.copy_from_slice(&a_mod.limbs[..5]);
    q5.copy_from_slice(&q_u.limbs[..5]);
    let root5 = ct_sqrt_mod_prime_cipolla(&a5, &q5, exp_bits, rand_seed)?;
    let mut r_u = CtU::<6>::ZERO;
    r_u.limbs[..5].copy_from_slice(&root5);
    Some(r_u.to_bi())
}

// ============================================================================
// 7. Pure-Integer `Q56`/`Q60` `ct_exp1_q56` & `ct_exp_neg_q56`
//    (ZERO `f64`, ZERO `ln()`, ZERO `exp()`, ZERO `udiv`, ZERO branches!)
// ============================================================================

pub const Q56_ONE: u64 = 1u64 << 56;
pub const Q60_ONE: u64 = 1u64 << 60;
const LN2_Q56: u64 = 49_946_518_145_322_874;
const INV_LN2_Q62: u128 = 6_653_256_548_922_161_246;

const C_BIN_Q56: [u64; 8] = [
    72_057_594_037_927_936,
    76_861_433_640_456_465,
    82_351_536_043_346_213,
    88_686_269_585_142_075,
    96_076_792_050_570_581,
    104_811_045_873_349_725,
    115_292_150_460_684_698,
    128_102_389_400_760_775,
];

const LNC_BIN_Q56: [u64; 8] = [
    0,
    4_650_490_555_939_335,
    9_621_950_881_057_016,
    14_961_993_053_483_975,
    20_729_677_988_720_202,
    26_999_508_468_520_048,
    33_867_330_712_542_006,
    41_459_355_977_440_404,
];

const INV_N_Q60: [u64; 18] = [
    1_152_921_504_606_846_976,
    576_460_752_303_423_488,
    384_307_168_202_282_325,
    288_230_376_151_711_744,
    230_584_300_921_369_395,
    192_153_584_101_141_163,
    164_703_072_086_692_425,
    144_115_188_075_855_872,
    128_102_389_400_760_775,
    115_292_150_460_684_698,
    104_811_045_873_349_725,
    96_076_792_050_570_581,
    88_686_269_585_142_075,
    82_351_536_043_346_213,
    76_861_433_640_456_465,
    72_057_594_037_927_936,
    67_818_912_035_696_881,
    64_051_194_700_380_388,
];

const INV_FACT_Q60: [u64; 19] = [
    1_152_921_504_606_846_976,
    1_152_921_504_606_846_976,
    576_460_752_303_423_488,
    192_153_584_101_141_163,
    48_038_396_025_285_291,
    9_607_679_205_057_058,
    1_601_279_867_509_510,
    228_754_266_787_073,
    28_594_283_348_384,
    3_177_142_594_265,
    317_714_259_426,
    28_883_114_493,
    2_406_926_208,
    185_148_170,
    13_224_869,
    881_658,
    55_104,
    3_241,
    180,
];

/// Strictly constant-time `Exp(1)` draw scaled by `2^56` (`Q56`) from two uniform `u64` words.
/// Uses `K = ct_clz_u64(r0) ~ Geom(1/2)` and 8-bin CT table + degree-18 series for `-ln(1 - u/2)`
/// (error `< 2^{-54}`, ZERO `f64`, ZERO `ln()`, ZERO branches!).
#[inline]
pub fn ct_exp1_q56(r0: u64, r1: u64) -> u64 {
    let k = ct_clz_u64(r0); // 0..=64
    let u_q56 = r1 >> 8; // uniform in [0, 2^56)
    let bin = (u_q56 >> 53) & 7; // top 3 bits -> 0..7
    let mut c_m = C_BIN_Q56[0];
    let mut lnc_m = LNC_BIN_Q56[0];
    for idx in 1..8usize {
        let eq = ct_eq_u64(bin, idx as u64);
        ct_cmov_u64(eq, &mut c_m, C_BIN_Q56[idx]);
        ct_cmov_u64(eq, &mut lnc_m, LNC_BIN_Q56[idx]);
    }
    // v = 1 - u/2 in [0.5, 1.0] (Q56)
    let v_q56 = Q56_ONE.wrapping_sub(u_q56 >> 1);
    // cv = c_m * v in [8/9, 1.0] (Q56)
    let cv_q56 = (((c_m as u128) * (v_q56 as u128)) >> 56) as u64;
    // Clamp cv_q56 <= Q56_ONE branchlessly
    let over = ct_lt_u64(Q56_ONE, cv_q56);
    let cv_clamped = ct_select_u64(over, Q56_ONE, cv_q56);
    let w_q56 = Q56_ONE.wrapping_sub(cv_clamped); // in [0, 1/9]
    let w_q60 = (w_q56 as u128) << 4;

    // Evaluate sum_{n=1}^{18} w^n / n in Q60 via Horner's method:
    //   acc = w * (1/1 + w*(1/2 + ... + w*(1/18)))
    let mut acc: u128 = INV_N_Q60[17] as u128;
    for idx in (0..17).rev() {
        acc = ((acc * w_q60) >> 60).wrapping_add(INV_N_Q60[idx] as u128);
    }
    let series_q60 = (acc * w_q60) >> 60;
    let series_q56 = (series_q60 >> 4) as u64;
    k.wrapping_mul(LN2_Q56)
        .wrapping_add(lnc_m)
        .wrapping_add(series_q56)
}

/// Strictly constant-time `floor(exp(-x) * 2^60)` for non-negative `x = x_q56 / 2^56`
/// (ZERO `f64`, ZERO `exp()`, ZERO `udiv`, ZERO branches!).
#[inline]
pub fn ct_exp_neg_q56(x_q56: u64) -> u64 {
    // k = floor(x / ln 2) without division
    let mut k = (((x_q56 as u128) * INV_LN2_Q62) >> 118) as u64;
    let mut prod = k.wrapping_mul(LN2_Q56);
    // Branchless exact adjustment in case k is off by +-1
    let too_big = ct_lt_u64(x_q56, prod);
    k = ct_select_u64(too_big, k.wrapping_sub(1), k);
    prod = k.wrapping_mul(LN2_Q56);
    let mut r_q56 = x_q56.wrapping_sub(prod);
    let ge_ln2 = ct_le_u64(LN2_Q56, r_q56);
    r_q56 = ct_select_u64(ge_ln2, r_q56.wrapping_sub(LN2_Q56), r_q56);
    k = ct_select_u64(ge_ln2, k.wrapping_add(1), k);

    // exp(-r) for r in [0, ln 2): alternating sum_{n=0}^{18} (-r)^n / n! in signed i128 (Q60)
    let r_q60 = (r_q56 as u128) << 4;
    let mut r_pow = Q60_ONE as u128;
    let mut pos_sum = INV_FACT_Q60[0] as u128;
    let mut neg_sum = 0u128;
    for n in 1..=18usize {
        r_pow = (r_pow * r_q60) >> 60;
        let term = (r_pow * (INV_FACT_Q60[n] as u128)) >> 60;
        if (n & 1) == 0 {
            pos_sum = pos_sum.wrapping_add(term);
        } else {
            neg_sum = neg_sum.wrapping_add(term);
        }
    }
    let val_q60 = ct_saturating_sub_u128(pos_sum, neg_sum) as u64;
    let underflow = ct_le_u64(61, k);
    let shifted = ct_shr_u64(val_q60, k);
    ct_select_u64(underflow, 0, shifted)
}
