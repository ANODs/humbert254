//! Module 1 — Fixed-Width Branchless `CtU768` / `CtI768` (`[u64; 12]`, zero heap allocation)
//! plus a variable-time `VtBigInt` baseline for before-vs-after `dudect` leakage verification.
//!
//! Design principles:
//! - Every secret-dependent mask is constructed purely from bitwise/arithmetic operations
//!   and passed through `core::hint::black_box` (`ct_mask_barrier`) to deter LLVM from
//!   re-introducing control-flow branches on secret predicates.
//! - `CtU768`: 12 little-endian `u64` limbs (768 bits unsigned), stack-allocated.
//! - `CtI768`: 12 little-endian `u64` limbs in two's complement (range `[-2^767, 2^767 - 1]`),
//!   eliminating sign-magnitude branching for add/sub/neg/mul/shift.
//! - ZERO hardware integer division (`/` or `%`) instructions on secret operands anywhere in
//!   `CtU768` / `CtI768`; division uses fixed-bit binary restoring division (`ct_divrem_fixed`).

use core::cmp::Ordering;
use core::hint::black_box;

pub const LIMBS_768: usize = 12;
pub const MASK_TRUE: u64 = u64::MAX;
pub const MASK_FALSE: u64 = 0u64;

// ============================================================================
// 1. Low-Level Constant-Time Mask & Selection Primitives (black_box hardened)
// ============================================================================

/// Optimization barrier preventing LLVM from analyzing a constant-time mask to
/// synthesize secret-dependent conditional branches.
#[inline(always)]
pub fn ct_mask_barrier(mask: u64) -> u64 {
    black_box(mask)
}

/// Returns `u64::MAX` if `x == 0`, else `0`.
#[inline(always)]
pub fn ct_is_zero_u64(x: u64) -> u64 {
    let nz = (x | x.wrapping_neg()) >> 63;
    ct_mask_barrier(nz.wrapping_sub(1))
}

/// Returns `u64::MAX` if `x != 0`, else `0`.
#[inline(always)]
pub fn ct_is_nonzero_u64(x: u64) -> u64 {
    let nz = (x | x.wrapping_neg()) >> 63;
    ct_mask_barrier(nz.wrapping_neg())
}

/// Returns `u64::MAX` if `a == b`, else `0`.
#[inline(always)]
pub fn ct_eq_u64(a: u64, b: u64) -> u64 {
    ct_is_zero_u64(a ^ b)
}

/// Returns `u64::MAX` if `a < b` (unsigned), else `0`.
#[inline(always)]
pub fn ct_lt_u64(a: u64, b: u64) -> u64 {
    let borrow = ((a as u128).wrapping_sub(b as u128) >> 127) as u64;
    ct_mask_barrier(borrow.wrapping_neg())
}

/// Returns `u64::MAX` if `x > 0` (signed `i64`, valid for `x != i64::MIN`), else `0`.
#[inline(always)]
pub fn ct_is_pos_i64(x: i64) -> u64 {
    let neg_sign = (0i64.wrapping_sub(x) >> 63) as u64;
    ct_mask_barrier(neg_sign)
}

/// Branchless select: returns `if_true` if `mask == u64::MAX`, else `if_false` (when `mask == 0`).
#[inline(always)]
pub fn ct_select_u64(mask: u64, if_true: u64, if_false: u64) -> u64 {
    let m = ct_mask_barrier(mask);
    if_false ^ ((if_true ^ if_false) & m)
}

/// Branchless conditional swap of two `u64` values.
#[inline(always)]
pub fn ct_cswap_u64(mask: u64, a: &mut u64, b: &mut u64) {
    let m = ct_mask_barrier(mask);
    let t = (*a ^ *b) & m;
    *a ^= t;
    *b ^= t;
}

/// Branchless conditional move: `*dst = src` if `mask == u64::MAX`, unchanged if `mask == 0`.
#[inline(always)]
pub fn ct_cmov_u64(mask: u64, dst: &mut u64, src: u64) {
    let m = ct_mask_barrier(mask);
    *dst ^= (*dst ^ src) & m;
}

// ============================================================================
// 2. Fixed-Width Constant-Time Unsigned 768-bit Integer: CtU768
// ============================================================================

#[derive(Copy, Clone, Debug, Default)]
pub struct CtU768 {
    pub limbs: [u64; LIMBS_768],
}

impl PartialEq for CtU768 {
    fn eq(&self, other: &Self) -> bool {
        self.ct_eq(other) == MASK_TRUE
    }
}
impl Eq for CtU768 {}

impl CtU768 {
    pub const ZERO: Self = Self { limbs: [0u64; LIMBS_768] };
    pub const ONE: Self = Self {
        limbs: [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    };

    #[inline(always)]
    pub const fn from_u64(v: u64) -> Self {
        Self {
            limbs: [v, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        }
    }

    #[inline(always)]
    pub const fn from_u128(v: u128) -> Self {
        Self {
            limbs: [v as u64, (v >> 64) as u64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        }
    }

    #[inline(always)]
    pub const fn from_limbs_4(l: [u64; 4]) -> Self {
        Self {
            limbs: [l[0], l[1], l[2], l[3], 0, 0, 0, 0, 0, 0, 0, 0],
        }
    }

    #[inline(always)]
    pub fn pow2(k: usize) -> Self {
        let mut limbs = [0u64; LIMBS_768];
        if k < 768 {
            limbs[k >> 6] = 1u64 << (k & 63);
        }
        Self { limbs }
    }

    /// Public-input decimal parser (for constants / test vectors).
    pub fn from_dec_str(s: &str) -> Self {
        let mut acc = Self::ZERO;
        let ten = 10u64;
        for b in s.trim().bytes() {
            if b.is_ascii_digit() {
                acc = acc.ct_mul_u64(ten).ct_add(&Self::from_u64((b - b'0') as u64));
            }
        }
        acc
    }

    /// Public-input hex string formatter (for diagnostics / test errors).
    pub fn to_hex_string(&self) -> String {
        let mut s = String::from("0x");
        let mut started = false;
        for i in (0..LIMBS_768).rev() {
            let w = self.limbs[i];
            if started {
                s.push_str(&format!("{:016x}", w));
            } else if w != 0 || i == 0 {
                s.push_str(&format!("{:x}", w));
                started = true;
            }
        }
        s
    }

    #[inline(always)]
    pub fn ct_is_zero(&self) -> u64 {
        let mut acc = 0u64;
        for i in 0..LIMBS_768 {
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
        for i in 0..LIMBS_768 {
            diff |= self.limbs[i] ^ rhs.limbs[i];
        }
        ct_is_zero_u64(diff)
    }

    #[inline(always)]
    pub fn ct_add_carry(&self, rhs: &Self) -> (Self, u64) {
        let mut out = [0u64; LIMBS_768];
        let mut carry = 0u128;
        for i in 0..LIMBS_768 {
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
        let mut out = [0u64; LIMBS_768];
        let mut borrow = 0u128;
        for i in 0..LIMBS_768 {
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

    /// Returns `u64::MAX` iff `self < rhs` (unsigned).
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
        for i in 0..LIMBS_768 {
            let t = (a.limbs[i] ^ b.limbs[i]) & m;
            a.limbs[i] ^= t;
            b.limbs[i] ^= t;
        }
    }

    #[inline(always)]
    pub fn ct_cmov(mask: u64, dst: &mut Self, src: &Self) {
        let m = ct_mask_barrier(mask);
        for i in 0..LIMBS_768 {
            dst.limbs[i] ^= (dst.limbs[i] ^ src.limbs[i]) & m;
        }
    }

    #[inline(always)]
    pub fn ct_select(mask: u64, if_true: &Self, if_false: &Self) -> Self {
        let m = ct_mask_barrier(mask);
        let mut out = [0u64; LIMBS_768];
        for i in 0..LIMBS_768 {
            out[i] = if_false.limbs[i] ^ ((if_true.limbs[i] ^ if_false.limbs[i]) & m);
        }
        Self { limbs: out }
    }

    #[inline(always)]
    pub fn ct_mask(&self, mask: u64) -> Self {
        let m = ct_mask_barrier(mask);
        let mut out = [0u64; LIMBS_768];
        for i in 0..LIMBS_768 {
            out[i] = self.limbs[i] & m;
        }
        Self { limbs: out }
    }

    /// Logical right shift by 1 bit (`self >> 1`).
    #[inline(always)]
    pub fn ct_shift_right_1(&self) -> Self {
        self.ct_shift_right_1_with_carry(0)
    }

    /// Logical right shift by 1 bit, shifting `top_bit & 1` into bit 767.
    #[inline(always)]
    pub fn ct_shift_right_1_with_carry(&self, top_bit: u64) -> Self {
        let mut out = [0u64; LIMBS_768];
        for i in 0..(LIMBS_768 - 1) {
            out[i] = (self.limbs[i] >> 1) | (self.limbs[i + 1] << 63);
        }
        out[LIMBS_768 - 1] = (self.limbs[LIMBS_768 - 1] >> 1) | ((top_bit & 1) << 63);
        Self { limbs: out }
    }

    /// Left shift by 1 bit, shifting `low_bit & 1` into bit 0.
    #[inline(always)]
    pub fn ct_shift_left_1_or_bit(&self, low_bit: u64) -> Self {
        let mut out = [0u64; LIMBS_768];
        out[0] = (self.limbs[0] << 1) | (low_bit & 1);
        for i in 1..LIMBS_768 {
            out[i] = (self.limbs[i] << 1) | (self.limbs[i - 1] >> 63);
        }
        Self { limbs: out }
    }

    #[inline(always)]
    pub fn ct_shift_left_1(&self) -> Self {
        self.ct_shift_left_1_or_bit(0)
    }

    /// Fixed-schedule 12x1 limb multiplication (low 768 bits).
    #[inline]
    pub fn ct_mul_u64(&self, rhs: u64) -> Self {
        let mut out = [0u64; LIMBS_768];
        let r = rhs as u128;
        let mut carry = 0u128;
        for i in 0..LIMBS_768 {
            let p = (self.limbs[i] as u128) * r + carry;
            out[i] = p as u64;
            carry = p >> 64;
        }
        Self { limbs: out }
    }

    /// Fixed-schedule 12x12 -> low 12 limbs multiplication (ZERO zero-limb skips!).
    #[inline]
    pub fn ct_mul(&self, rhs: &Self) -> Self {
        let mut out = [0u64; LIMBS_768];
        for i in 0..LIMBS_768 {
            let ai = self.limbs[i] as u128;
            let mut carry = 0u128;
            for j in 0..(LIMBS_768 - i) {
                let prod = ai * (rhs.limbs[j] as u128) + (out[i + j] as u128) + carry;
                out[i + j] = prod as u64;
                carry = prod >> 64;
            }
        }
        Self { limbs: out }
    }

    /// Full widening 768x768 -> 1536-bit multiplication (ZERO zero-limb skips!).
    #[inline]
    pub fn ct_mul_wide(&self, rhs: &Self) -> [u64; 24] {
        let mut out = [0u64; 24];
        for i in 0..LIMBS_768 {
            let ai = self.limbs[i] as u128;
            let mut carry = 0u128;
            for j in 0..LIMBS_768 {
                let prod = ai * (rhs.limbs[j] as u128) + (out[i + j] as u128) + carry;
                out[i + j] = prod as u64;
                carry = prod >> 64;
            }
            out[i + LIMBS_768] = carry as u64;
        }
        out
    }

    /// Constant-time fixed-width restoring binary division:
    /// Computes `(q, r)` such that `self = q * divisor + r` and `0 <= r < divisor`,
    /// executing **exactly `dividend_bits`** uniform iterations (dependent ONLY on the
    /// public parameter `dividend_bits`, NEVER on secret values of `self` or `divisor`).
    ///
    /// Precondition: `self < 2^dividend_bits`, `dividend_bits <= 768`, `divisor > 0`.
    pub fn ct_divrem_fixed(&self, divisor: &Self, dividend_bits: usize) -> (Self, Self) {
        let n_bits = dividend_bits.min(768);
        let mut rem = Self::ZERO;
        let mut quo = Self::ZERO;
        for bit in (0..n_bits).rev() {
            let b = (self.limbs[bit >> 6] >> (bit & 63)) & 1;
            rem = rem.ct_shift_left_1_or_bit(b);
            let (diff, borrow) = rem.ct_sub_borrow(divisor);
            // ge_mask = u64::MAX iff borrow == 0 (i.e. rem >= divisor)
            let ge_mask = ct_mask_barrier(borrow.wrapping_sub(1));
            Self::ct_cmov(ge_mask, &mut rem, &diff);
            quo.limbs[bit >> 6] |= (ge_mask & 1) << (bit & 63);
        }
        (quo, rem)
    }

    /// Constant-time shifted division: computes `floor((self << shift_bits) / divisor)`
    /// and remainder `r` without ever materializing `self << shift_bits` in 768 bits!
    /// Executes exactly `dividend_bits + shift_bits` uniform iterations.
    ///
    /// Precondition: `self < 2^dividend_bits`, `divisor > 0`, `divisor < 2^767`,
    /// and quotient `< 2^768`.
    pub fn ct_divrem_shifted_fixed(
        &self,
        shift_bits: usize,
        divisor: &Self,
        dividend_bits: usize,
    ) -> (Self, Self) {
        let n_bits = dividend_bits.min(768);
        let mut rem = Self::ZERO;
        let mut quo = Self::ZERO;
        // Phase 1: consume top `n_bits` of `self`
        for bit in (0..n_bits).rev() {
            let b = (self.limbs[bit >> 6] >> (bit & 63)) & 1;
            rem = rem.ct_shift_left_1_or_bit(b);
            let (diff, borrow) = rem.ct_sub_borrow(divisor);
            let ge_mask = ct_mask_barrier(borrow.wrapping_sub(1));
            Self::ct_cmov(ge_mask, &mut rem, &diff);
            quo = quo.ct_shift_left_1_or_bit(ge_mask & 1);
        }
        // Phase 2: consume `shift_bits` zero bits (fractional bits)
        for _ in 0..shift_bits {
            rem = rem.ct_shift_left_1_or_bit(0);
            let (diff, borrow) = rem.ct_sub_borrow(divisor);
            let ge_mask = ct_mask_barrier(borrow.wrapping_sub(1));
            Self::ct_cmov(ge_mask, &mut rem, &diff);
            quo = quo.ct_shift_left_1_or_bit(ge_mask & 1);
        }
        (quo, rem)
    }

    /// Constant-time digit-by-digit binary integer square root:
    /// Computes `floor(sqrt(self))` in **exactly `half_bits`** uniform iterations,
    /// ZERO divisions and ZERO secret-dependent branches!
    ///
    /// Precondition: `self < 2^(2 * half_bits)` and `half_bits <= 384`.
    pub fn ct_isqrt_fixed(&self, half_bits: usize) -> Self {
        let n_half = half_bits.min(384);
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

    /// Constant-time modular addition `(self + rhs) mod m` for `self, rhs < m`.
    #[inline]
    pub fn ct_add_mod(&self, rhs: &Self, m: &Self) -> Self {
        let (sum, carry) = self.ct_add_carry(rhs);
        let (sub, borrow) = sum.ct_sub_borrow(m);
        // Use `sub` iff `carry == 1 || borrow == 0`
        let use_sub = ct_mask_barrier((carry | (1 ^ borrow)).wrapping_neg());
        Self::ct_select(use_sub, &sub, &sum)
    }

    /// Constant-time modular subtraction `(self - rhs) mod m` for `self, rhs < m`.
    #[inline]
    pub fn ct_sub_mod(&self, rhs: &Self, m: &Self) -> Self {
        let (diff, borrow) = self.ct_sub_borrow(rhs);
        let mask = ct_mask_barrier(borrow.wrapping_neg());
        let m_masked = m.ct_mask(mask);
        diff.ct_add(&m_masked)
    }

    /// Constant-time modular negation `(-self) mod m` for `self < m`.
    #[inline]
    pub fn ct_neg_mod(&self, m: &Self) -> Self {
        let is_z = self.ct_is_zero();
        let neg = m.ct_sub(self);
        Self::ct_select(is_z, &Self::ZERO, &neg)
    }

    /// Constant-time halving `self * 2^{-1} mod m` for odd `m` and `self < m`.
    #[inline]
    pub fn ct_div2_mod(&self, m: &Self) -> Self {
        let odd_mask = self.ct_is_odd();
        let m_masked = m.ct_mask(odd_mask);
        let (sum, carry) = self.ct_add_carry(&m_masked);
        sum.ct_shift_right_1_with_carry(carry)
    }
}

// ============================================================================
// 3. Fixed-Width Constant-Time Signed 768-bit Two's Complement Integer: CtI768
// ============================================================================

#[derive(Copy, Clone, Debug, Default)]
pub struct CtI768 {
    pub limbs: [u64; LIMBS_768],
}

impl PartialEq for CtI768 {
    fn eq(&self, other: &Self) -> bool {
        self.ct_eq(other) == MASK_TRUE
    }
}
impl Eq for CtI768 {}

impl CtI768 {
    pub const ZERO: Self = Self { limbs: [0u64; LIMBS_768] };
    pub const ONE: Self = Self {
        limbs: [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    };

    #[inline(always)]
    pub const fn from_u64(v: u64) -> Self {
        Self {
            limbs: [v, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        }
    }

    #[inline(always)]
    pub const fn from_i64(v: i64) -> Self {
        let ext = (v >> 63) as u64;
        Self {
            limbs: [
                v as u64, ext, ext, ext, ext, ext, ext, ext, ext, ext, ext, ext,
            ],
        }
    }

    #[inline(always)]
    pub const fn from_u768(v: CtU768) -> Self {
        Self { limbs: v.limbs }
    }

    #[inline(always)]
    pub const fn as_u768(&self) -> CtU768 {
        CtU768 { limbs: self.limbs }
    }

    /// Returns `u64::MAX` if `self < 0`, else `0`.
    #[inline(always)]
    pub fn ct_is_neg(&self) -> u64 {
        ct_mask_barrier((self.limbs[LIMBS_768 - 1] >> 63).wrapping_neg())
    }

    /// Returns `u64::MAX` if `self == 0`, else `0`.
    #[inline(always)]
    pub fn ct_is_zero(&self) -> u64 {
        self.as_u768().ct_is_zero()
    }

    /// Returns `u64::MAX` if `self > 0`, else `0`.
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
        self.as_u768().ct_eq(&rhs.as_u768())
    }

    /// Signed `<` in two's complement: flip sign bit of top limb and compare unsigned!
    #[inline(always)]
    pub fn ct_lt(&self, rhs: &Self) -> u64 {
        let mut a = self.as_u768();
        let mut b = rhs.as_u768();
        a.limbs[LIMBS_768 - 1] ^= 1u64 << 63;
        b.limbs[LIMBS_768 - 1] ^= 1u64 << 63;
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
        for i in 0..LIMBS_768 {
            let t = (a.limbs[i] ^ b.limbs[i]) & m;
            a.limbs[i] ^= t;
            b.limbs[i] ^= t;
        }
    }

    #[inline(always)]
    pub fn ct_cmov(mask: u64, dst: &mut Self, src: &Self) {
        let m = ct_mask_barrier(mask);
        for i in 0..LIMBS_768 {
            dst.limbs[i] ^= (dst.limbs[i] ^ src.limbs[i]) & m;
        }
    }

    #[inline(always)]
    pub fn ct_select(mask: u64, if_true: &Self, if_false: &Self) -> Self {
        let m = ct_mask_barrier(mask);
        let mut out = [0u64; LIMBS_768];
        for i in 0..LIMBS_768 {
            out[i] = if_false.limbs[i] ^ ((if_true.limbs[i] ^ if_false.limbs[i]) & m);
        }
        Self { limbs: out }
    }

    #[inline(always)]
    pub fn ct_add(&self, rhs: &Self) -> Self {
        Self {
            limbs: self.as_u768().ct_add(&rhs.as_u768()).limbs,
        }
    }

    #[inline(always)]
    pub fn ct_sub(&self, rhs: &Self) -> Self {
        Self {
            limbs: self.as_u768().ct_sub(&rhs.as_u768()).limbs,
        }
    }

    /// Two's complement negation (`!self + 1`), completely branchless.
    #[inline(always)]
    pub fn ct_neg(&self) -> Self {
        let mut out = [0u64; LIMBS_768];
        let mut carry = 1u128;
        for i in 0..LIMBS_768 {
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
    pub fn ct_abs(&self) -> CtU768 {
        let neg = self.ct_is_neg();
        self.ct_cond_neg(neg).as_u768()
    }

    /// Two's complement wrapping multiplication (low 768 bits), exact whenever product fits in `[-2^767, 2^767 - 1]`.
    #[inline]
    pub fn ct_mul(&self, rhs: &Self) -> Self {
        Self {
            limbs: self.as_u768().ct_mul(&rhs.as_u768()).limbs,
        }
    }

    /// Fast constant-time signed multiplication by a 64-bit integer `k: i64`.
    #[inline]
    pub fn ct_mul_i64(&self, k: i64) -> Self {
        let k_neg = ct_mask_barrier((k >> 63) as u64);
        let k_abs = (k as u64 ^ k_neg).wrapping_sub(k_neg);
        let s_neg = self.ct_is_neg();
        let s_abs = self.ct_abs();
        let prod = Self::from_u768(s_abs.ct_mul_u64(k_abs));
        prod.ct_cond_neg(ct_mask_barrier(s_neg ^ k_neg))
    }

    /// Arithmetic right shift by 1 bit (sign-extending bit 767).
    #[inline(always)]
    pub fn ct_shift_right_1(&self) -> Self {
        let mut out = [0u64; LIMBS_768];
        for i in 0..(LIMBS_768 - 1) {
            out[i] = (self.limbs[i] >> 1) | (self.limbs[i + 1] << 63);
        }
        let top = self.limbs[LIMBS_768 - 1];
        out[LIMBS_768 - 1] = ((top as i64) >> 1) as u64;
        Self { limbs: out }
    }

    #[inline(always)]
    pub fn ct_shift_left_1(&self) -> Self {
        Self {
            limbs: self.as_u768().ct_shift_left_1().limbs,
        }
    }

    /// Left shift by 256 bits (4 limbs, zero bit-shifts!).
    #[inline(always)]
    pub fn ct_shift_left_256(&self) -> Self {
        let mut out = [0u64; LIMBS_768];
        for i in 4..LIMBS_768 {
            out[i] = self.limbs[i - 4];
        }
        Self { limbs: out }
    }

    /// Exact signed widening multiply followed by truncation right-shift by 256 bits:
    /// computes `sign(self * rhs) * ((|self| * |rhs|) >> 256)` using full 1536-bit product.
    /// Zero bit-shifts (limb-aligned at offset 4) and strictly constant-time!
    #[inline]
    pub fn ct_mul_trunc_shr_256(&self, rhs: &Self) -> Self {
        let neg = ct_mask_barrier(self.ct_is_neg() ^ rhs.ct_is_neg());
        let a = self.ct_abs();
        let b = rhs.ct_abs();
        let wide = a.ct_mul_wide(&b);
        let mut mag = [0u64; LIMBS_768];
        for i in 0..LIMBS_768 {
            mag[i] = wide[i + 4];
        }
        Self { limbs: mag }.ct_cond_neg(neg)
    }

    /// Constant-time nearest-integer rounding of `self / 2^256`:
    /// `sign(self) * ((|self| + 2^255) >> 256)`.
    #[inline]
    pub fn ct_round_shr_256(&self) -> Self {
        let neg = self.ct_is_neg();
        let a = self.ct_abs();
        let half = CtU768 {
            limbs: [0, 0, 0, 1u64 << 63, 0, 0, 0, 0, 0, 0, 0, 0],
        };
        let rounded = a.ct_add(&half);
        let mut out = [0u64; LIMBS_768];
        for i in 0..(LIMBS_768 - 4) {
            out[i] = rounded.limbs[i + 4];
        }
        Self { limbs: out }.ct_cond_neg(neg)
    }

    /// Clamp `self` branchlessly into `[-cap, +cap]` where `cap >= 0`.
    #[inline]
    pub fn ct_clamp(&self, cap: &CtU768) -> Self {
        let neg = self.ct_is_neg();
        let mag = self.ct_abs();
        let over = cap.ct_lt(&mag); // mag > cap
        let clamped_mag = CtU768::ct_select(over, cap, &mag);
        Self::from_u768(clamped_mag).ct_cond_neg(neg)
    }

    /// Clamp `self` branchlessly into `[-cap_i64, +cap_i64]` and return as `i64`.
    #[inline]
    pub fn ct_clamp_to_i64(&self, cap_u64: u64) -> i64 {
        let neg = self.ct_is_neg();
        let mag = self.ct_abs();
        let mut hi_or = 0u64;
        for i in 1..LIMBS_768 {
            hi_or |= mag.limbs[i];
        }
        let over = ct_mask_barrier(ct_is_nonzero_u64(hi_or) | ct_lt_u64(cap_u64, mag.limbs[0]));
        let val = ct_select_u64(over, cap_u64, mag.limbs[0]);
        let signed = (val ^ neg).wrapping_sub(neg);
        signed as i64
    }

    /// Constant-time nearest-integer shifted division:
    /// computes `round((self << 256) / divisor)` for positive `divisor > 0`,
    /// executing fixed `num_bits + 256` restoring division iterations.
    pub fn ct_div_round_shifted_256(&self, divisor: &Self, num_bits: usize) -> Self {
        let neg = self.ct_is_neg();
        let a = self.ct_abs();
        let d = divisor.ct_abs();
        let d_is_zero = d.ct_is_zero();
        let d_safe = CtU768::ct_select(d_is_zero, &CtU768::ONE, &d);
        let (mut q, r) = a.ct_divrem_shifted_fixed(256, &d_safe, num_bits);
        // Round to nearest: if 2 * r >= d_safe, q += 1
        let two_r = r.ct_shift_left_1();
        let round_up = two_r.ct_ge(&d_safe);
        let q_plus_1 = q.ct_add(&CtU768::ONE);
        CtU768::ct_cmov(round_up, &mut q, &q_plus_1);
        CtU768::ct_cmov(d_is_zero, &mut q, &CtU768::ZERO);
        Self::from_u768(q).ct_cond_neg(neg)
    }

    /// Constant-time exact division with remainder (truncating toward zero) for `self / divisor`.
    pub fn ct_divrem_fixed(&self, divisor: &Self, num_bits: usize) -> (Self, Self) {
        let s_neg = self.ct_is_neg();
        let d_neg = divisor.ct_is_neg();
        let a = self.ct_abs();
        let d = divisor.ct_abs();
        let d_zero = d.ct_is_zero();
        let d_safe = CtU768::ct_select(d_zero, &CtU768::ONE, &d);
        let (q, r) = a.ct_divrem_fixed(&d_safe, num_bits);
        let q_s = Self::from_u768(q).ct_cond_neg(ct_mask_barrier(s_neg ^ d_neg));
        let r_s = Self::from_u768(r).ct_cond_neg(s_neg);
        (q_s, r_s)
    }
}

// ============================================================================
// 4. Variable-Time BigInt Baseline (`VtBigInt`) — Matching Legacy `BI`
//    (Used ONLY as the unhardened "BEFORE" baseline for correctness & `dudect`!)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VtBigInt {
    pub neg: bool,
    pub d: Vec<u64>, // dynamic heap limbs, stripped of trailing zeros!
}

impl VtBigInt {
    pub fn zero() -> Self {
        Self { neg: false, d: Vec::new() }
    }
    pub fn one() -> Self {
        Self { neg: false, d: vec![1] }
    }
    pub fn from_u64(v: u64) -> Self {
        if v == 0 { Self::zero() } else { Self { neg: false, d: vec![v] } }
    }
    pub fn from_i64(v: i64) -> Self {
        if v == 0 {
            Self::zero()
        } else if v > 0 {
            Self { neg: false, d: vec![v as u64] }
        } else {
            Self { neg: true, d: vec![v.unsigned_abs()] }
        }
    }
    pub fn from_ct_u768(x: &CtU768) -> Self {
        let mut v = x.limbs.to_vec();
        while v.last() == Some(&0) {
            v.pop();
        }
        Self { neg: false, d: v }
    }
    pub fn from_ct_i768(x: &CtI768) -> Self {
        let neg = x.ct_is_neg() == MASK_TRUE;
        let mag = x.ct_abs();
        let mut r = Self::from_ct_u768(&mag);
        if !r.is_zero() {
            r.neg = neg;
        }
        r
    }
    pub fn to_ct_u768(&self) -> CtU768 {
        let mut limbs = [0u64; LIMBS_768];
        for (i, &w) in self.d.iter().take(LIMBS_768).enumerate() {
            limbs[i] = w;
        }
        CtU768 { limbs }
    }
    pub fn to_ct_i768(&self) -> CtI768 {
        let u = self.to_ct_u768();
        let i = CtI768::from_u768(u);
        if self.neg { i.ct_neg() } else { i }
    }
    pub fn pow2(k: usize) -> Self {
        let w = k / 64;
        let b = k % 64;
        let mut d = vec![0u64; w + 1];
        d[w] = 1u64 << b;
        Self { neg: false, d }
    }
    pub fn norm(&mut self) {
        while self.d.last() == Some(&0) {
            self.d.pop();
        }
        if self.d.is_empty() {
            self.neg = false;
        }
    }
    pub fn is_zero(&self) -> bool {
        self.d.is_empty()
    }
    pub fn bit_len(&self) -> usize {
        if self.d.is_empty() {
            0
        } else {
            (self.d.len() - 1) * 64 + (64 - self.d[self.d.len() - 1].leading_zeros() as usize)
        }
    }
    pub fn neg(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self { neg: !self.neg, d: self.d.clone() }
        }
    }
    pub fn abs(&self) -> Self {
        Self { neg: false, d: self.d.clone() }
    }
    pub fn cmp_mag(&self, rhs: &Self) -> Ordering {
        if self.d.len() != rhs.d.len() {
            return self.d.len().cmp(&rhs.d.len());
        }
        for i in (0..self.d.len()).rev() {
            if self.d[i] != rhs.d[i] {
                return self.d[i].cmp(&rhs.d[i]);
            }
        }
        Ordering::Equal
    }
    pub fn cmp_signed(&self, rhs: &Self) -> Ordering {
        match (self.neg, rhs.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => self.cmp_mag(rhs),
            (true, true) => rhs.cmp_mag(self),
        }
    }
    fn add_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u128;
        for i in 0..n {
            let av = if i < a.len() { a[i] as u128 } else { 0 };
            let bv = if i < b.len() { b[i] as u128 } else { 0 };
            let s = av + bv + carry;
            out.push(s as u64);
            carry = s >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        out
    }
    fn sub_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0u64;
        for i in 0..a.len() {
            let av = a[i];
            let bv = if i < b.len() { b[i] } else { 0 };
            let (d1, b1) = av.overflowing_sub(bv);
            let (d2, b2) = d1.overflowing_sub(borrow);
            out.push(d2);
            borrow = (b1 | b2) as u64;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }
    pub fn add(&self, rhs: &Self) -> Self {
        if self.neg == rhs.neg {
            let mut r = Self { neg: self.neg, d: Self::add_mag(&self.d, &rhs.d) };
            r.norm();
            r
        } else {
            match self.cmp_mag(rhs) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => {
                    let mut r = Self { neg: self.neg, d: Self::sub_mag(&self.d, &rhs.d) };
                    r.norm();
                    r
                }
                Ordering::Less => {
                    let mut r = Self { neg: rhs.neg, d: Self::sub_mag(&rhs.d, &self.d) };
                    r.norm();
                    r
                }
            }
        }
    }
    pub fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.neg())
    }
    pub fn shl(&self, bits: usize) -> Self {
        if self.is_zero() || bits == 0 {
            return self.clone();
        }
        let ws = bits / 64;
        let bs = bits % 64;
        let mut out = vec![0u64; self.d.len() + ws + 1];
        for i in 0..self.d.len() {
            out[i + ws] |= self.d[i] << bs;
            if bs > 0 {
                out[i + ws + 1] |= self.d[i] >> (64 - bs);
            }
        }
        let mut r = Self { neg: self.neg, d: out };
        r.norm();
        r
    }
    pub fn shr_mag(&self, bits: usize) -> Self {
        if self.is_zero() || bits == 0 {
            return self.clone();
        }
        let ws = bits / 64;
        if ws >= self.d.len() {
            return Self::zero();
        }
        let bs = bits % 64;
        let mut out = vec![0u64; self.d.len() - ws];
        for i in 0..out.len() {
            let mut v = self.d[i + ws] >> bs;
            if bs > 0 && i + ws + 1 < self.d.len() {
                v |= self.d[i + ws + 1] << (64 - bs);
            }
            out[i] = v;
        }
        let mut r = Self { neg: self.neg, d: out };
        r.norm();
        r
    }
    /// Variable-time schoolbook multiplication (loop bounds depend directly on secret limb count!).
    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u64; self.d.len() + rhs.d.len()];
        for i in 0..self.d.len() {
            let ai = self.d[i] as u128;
            if ai == 0 {
                continue;
            }
            let mut carry = 0u128;
            for j in 0..rhs.d.len() {
                let p = ai * (rhs.d[j] as u128) + (out[i + j] as u128) + carry;
                out[i + j] = p as u64;
                carry = p >> 64;
            }
            out[i + rhs.d.len()] = carry as u64;
        }
        let mut r = Self { neg: self.neg ^ rhs.neg, d: out };
        r.norm();
        r
    }
    pub fn sqr(&self) -> Self {
        self.mul(self)
    }
    /// Variable-time binary long division (iterates only `a.bit_len() - b.bit_len() + 1` times!).
    pub fn div_rem_mag(a: &Self, b: &Self) -> (Self, Self) {
        assert!(!b.is_zero(), "VtBigInt division by zero");
        match a.cmp_mag(b) {
            Ordering::Less => return (Self::zero(), a.abs()),
            Ordering::Equal => return (Self::one(), Self::zero()),
            Ordering::Greater => {}
        }
        let mut rem = a.abs();
        let shift = a.bit_len() - b.bit_len();
        let mut b_sh = b.abs().shl(shift);
        let mut q = vec![0u64; (shift / 64) + 1];
        for k in (0..=shift).rev() {
            if rem.cmp_mag(&b_sh) != Ordering::Less {
                rem = rem.sub(&b_sh);
                q[k / 64] |= 1u64 << (k % 64);
            }
            if k > 0 {
                b_sh = b_sh.shr_mag(1);
            }
        }
        let mut quo = Self { neg: false, d: q };
        quo.norm();
        (quo, rem)
    }
    pub fn div_rem_euclid(&self, rhs: &Self) -> (Self, Self) {
        assert!(!rhs.neg && !rhs.is_zero());
        let (q, r) = Self::div_rem_mag(self, rhs);
        if !self.neg {
            (q, r)
        } else if r.is_zero() {
            (q.neg(), Self::zero())
        } else {
            (q.add(&Self::one()).neg(), rhs.sub(&r))
        }
    }
    pub fn div_exact(&self, rhs: &Self) -> Option<Self> {
        let (q, r) = Self::div_rem_mag(self, rhs);
        if !r.is_zero() {
            return None;
        }
        if q.is_zero() {
            Some(Self::zero())
        } else {
            Some(Self { neg: self.neg ^ rhs.neg, d: q.d })
        }
    }
    pub fn div_round(&self, rhs: &Self) -> Self {
        assert!(!rhs.neg && !rhs.is_zero());
        let (mut q, r) = Self::div_rem_mag(self, rhs);
        if r.shl(1).cmp_mag(rhs) != Ordering::Less {
            q = q.add(&Self::one());
        }
        if q.is_zero() {
            Self::zero()
        } else {
            Self { neg: self.neg, d: q.d }
        }
    }
    pub fn rem_pos(&self, m: &Self) -> Self {
        self.div_rem_euclid(m).1
    }
    pub fn isqrt(&self) -> Self {
        if self.is_zero() {
            return Self::zero();
        }
        let mut x = Self::pow2((self.bit_len() + 1) / 2);
        loop {
            let (q, _) = Self::div_rem_mag(self, &x);
            let x1 = x.add(&q).shr_mag(1);
            if x1.cmp_mag(&x) != Ordering::Less {
                return x;
            }
            x = x1;
        }
    }
    pub fn to_f64(&self) -> f64 {
        let mut acc = 0.0f64;
        for &w in self.d.iter().rev() {
            acc = acc * 18446744073709551616.0 + (w as f64);
        }
        if self.neg { -acc } else { acc }
    }
}
