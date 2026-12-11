use std::cmp::Ordering;
use crate::field_trait::FieldExt2;

const MASK64: u128 = 0xffff_ffff_ffff_ffff;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp128<const C: u128>(pub u128);

impl<const C: u128> Fp128<C> {
    pub const P: u128 = u128::MAX - (C - 1);
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    #[inline(always)]
    pub const fn new(x: u128) -> Self {
        if x >= Self::P { Self(x - Self::P) } else { Self(x) }
    }

    #[inline(always)]
    pub fn is_zero(self) -> bool { self.0 == 0 }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        let (s, c) = self.0.overflowing_add(rhs.0);
        if c { Self(s.wrapping_add(C)) }
        else if s >= Self::P { Self(s - Self::P) }
        else { Self(s) }
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        let (d, b) = self.0.overflowing_sub(rhs.0);
        if b { Self(d.wrapping_sub(C)) } else { Self(d) }
    }

    #[inline(always)]
    pub fn neg(self) -> Self {
        if self.0 == 0 { Self(0) } else { Self(Self::P - self.0) }
    }

    #[inline(always)]
    pub fn double(self) -> Self { self.add(self) }

    #[inline(always)]
    fn reduce_wide(lo: u128, hi: u128) -> Self {
        let hi_lo = hi & MASK64;
        let hi_hi = hi >> 64;
        let t0 = hi_lo * C;
        let t1 = hi_hi * C;
        let mid_lo = t1 << 64;
        let mid_hi = t1 >> 64;
        let (s1, c1) = lo.overflowing_add(t0);
        let (s2, c2) = s1.overflowing_add(mid_lo);
        let carry = (c1 as u128) + (c2 as u128) + mid_hi;
        let (s3, c3) = s2.overflowing_add(carry * C);
        let mut r = if c3 { s3.wrapping_add(C) } else { s3 };
        if r >= Self::P { r -= Self::P; }
        Self(r)
    }

    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let a0 = self.0 & MASK64;
        let a1 = self.0 >> 64;
        let b0 = rhs.0 & MASK64;
        let b1 = rhs.0 >> 64;
        let p00 = a0 * b0;
        let p01 = a0 * b1;
        let p10 = a1 * b0;
        let p11 = a1 * b1;
        let (mid, c_mid) = p01.overflowing_add(p10);
        let (lo, c_lo) = p00.overflowing_add(mid << 64);
        let hi = p11 + (mid >> 64) + ((c_mid as u128) << 64) + (c_lo as u128);
        Self::reduce_wide(lo, hi)
    }

    #[inline(always)]
    pub fn sqr(self) -> Self {
        let a0 = self.0 & MASK64;
        let a1 = self.0 >> 64;
        let p00 = a0 * a0;
        let p01 = a0 * a1;
        let p11 = a1 * a1;
        let (mid, c_mid) = p01.overflowing_add(p01);
        let (lo, c_lo) = p00.overflowing_add(mid << 64);
        let hi = p11 + (mid >> 64) + ((c_mid as u128) << 64) + (c_lo as u128);
        Self::reduce_wide(lo, hi)
    }

    #[inline(always)]
    pub fn sqr_n(mut self, n: usize) -> Self {
        for _ in 0..n { self = self.sqr(); }
        self
    }

    #[inline(always)]
    pub fn mul_u64(self, k: u64) -> Self {
        let a0 = self.0 & MASK64;
        let a1 = self.0 >> 64;
        let ku = k as u128;
        let p0 = a0 * ku;
        let p1 = a1 * ku;
        let (lo, c) = p0.overflowing_add(p1 << 64);
        let hi = (p1 >> 64) + (c as u128);
        Self::reduce_wide(lo, hi)
    }
}

/// Optimal addition chains for P237 = 2^128 - 237 (120 leading 1-bits)
impl Fp128<237> {
    #[inline(always)]
    fn pow_ones_120(self) -> Self {
        let e2 = self.sqr().mul(self);         // 2^2 - 1
        let e3 = e2.sqr().mul(self);           // 2^3 - 1
        let e6 = e3.sqr_n(3).mul(e3);          // 2^6 - 1
        let e12 = e6.sqr_n(6).mul(e6);         // 2^12 - 1
        let e15 = e12.sqr_n(3).mul(e3);        // 2^15 - 1
        let e30 = e15.sqr_n(15).mul(e15);      // 2^30 - 1
        let e60 = e30.sqr_n(30).mul(e30);      // 2^60 - 1
        e60.sqr_n(60).mul(e60)                 // 2^120 - 1
    }

    /// Fermat inverse a^{P237 - 2} using 127S + 10M
    #[inline]
    pub fn inv(self) -> Self {
        debug_assert!(!self.is_zero(), "Zero inversion in Fp128<237>");
        let e120 = self.pow_ones_120();
        // tail (8 bits) = 0x11 = 0b00010001
        e120.sqr_n(4).mul(self).sqr_n(4).mul(self)
    }

    /// a^{(P237 - 3)/4} using 125S + 9M
    #[inline]
    pub fn pow_pm3_div4(self) -> Self {
        let e120 = self.pow_ones_120();
        // tail (6 bits) = 0x04 = 0b000100
        e120.sqr_n(4).mul(self).sqr_n(2)
    }

    /// a^{(P237 + 1)/4} using 125S + 10M
    #[inline]
    pub fn pow_pp1_div4(self) -> Self {
        self.pow_pm3_div4().mul(self)
    }
}

/// Optimal addition chains for P2477 = 2^128 - 2477 (116 leading 1-bits)
impl Fp128<2477> {
    #[inline(always)]
    fn pow_ones_116(self) -> Self {
        let e2 = self.sqr().mul(self);         // 2^2 - 1
        let e3 = e2.sqr().mul(self);           // 2^3 - 1
        let e4 = e2.sqr_n(2).mul(e2);          // 2^4 - 1
        let e7 = e4.sqr_n(3).mul(e3);          // 2^7 - 1
        let e14 = e7.sqr_n(7).mul(e7);         // 2^14 - 1
        let e28 = e14.sqr_n(14).mul(e14);      // 2^28 - 1
        let e29 = e28.sqr().mul(self);         // 2^29 - 1
        let e58 = e29.sqr_n(29).mul(e29);      // 2^58 - 1
        e58.sqr_n(58).mul(e58)                 // 2^116 - 1
    }

    /// Fermat inverse a^{P2477 - 2} using 127S + 14M
    #[inline]
    pub fn inv(self) -> Self {
        debug_assert!(!self.is_zero(), "Zero inversion in Fp128<2477>");
        let e116 = self.pow_ones_116();
        // tail (12 bits) = 0x651 = 0b0110_0101_0001
        let x2 = self.sqr();
        let x3 = x2.mul(self);
        let x5 = x3.mul(x2);
        // 0110 (4 bits: 3 << 1), 0101 (4 bits: 5), 0001 (4 bits: 1)
        e116.sqr_n(3).mul(x3).sqr_n(5).mul(x5).sqr_n(4).mul(self)
    }

    /// a^{(P2477 - 3)/4} using 125S + 13M
    #[inline]
    pub fn pow_pm3_div4(self) -> Self {
        let e116 = self.pow_ones_116();
        // tail (10 bits) = 0x194 = 0b01_1001_0100 = (011 << 7) | (0101 << 2)
        let x2 = self.sqr();
        let x3 = x2.mul(self);
        let x5 = x3.mul(x2);
        e116.sqr_n(3).mul(x3).sqr_n(5).mul(x5).sqr_n(2)
    }

    /// a^{(P2477 + 1)/4}
    #[inline]
    pub fn pow_pp1_div4(self) -> Self {
        self.pow_pm3_div4().mul(self)
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp2_128<const C: u128> {
    pub c0: Fp128<C>,
    pub c1: Fp128<C>,
}

impl<const C: u128> Fp2_128<C> {
    pub const ZERO: Self = Self { c0: Fp128::ZERO, c1: Fp128::ZERO };
    pub const ONE: Self = Self { c0: Fp128::ONE, c1: Fp128::ZERO };

    #[inline(always)]
    pub const fn new(c0: Fp128<C>, c1: Fp128<C>) -> Self { Self { c0, c1 } }

    #[inline(always)]
    pub const fn from_fp(c0: Fp128<C>) -> Self { Self { c0, c1: Fp128::ZERO } }

    #[inline(always)]
    pub fn is_zero(self) -> bool { self.c0.is_zero() && self.c1.is_zero() }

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

    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let a = self.c0.mul(rhs.c0);
        let b = self.c1.mul(rhs.c1);
        let c = self.c0.add(self.c1).mul(rhs.c0.add(rhs.c1));
        Self { c0: a.sub(b), c1: c.sub(a).sub(b) }
    }

    #[inline(always)]
    pub fn sqr(self) -> Self {
        let t0 = self.c0.add(self.c1);
        let t1 = self.c0.sub(self.c1);
        let t2 = self.c0.mul(self.c1).double();
        Self { c0: t0.mul(t1), c1: t2 }
    }

    #[inline(always)]
    pub fn sqr_n(mut self, n: usize) -> Self {
        for _ in 0..n { self = self.sqr(); }
        self
    }

    #[inline(always)]
    pub fn mul_fp(self, k: Fp128<C>) -> Self {
        Self { c0: self.c0.mul(k), c1: self.c1.mul(k) }
    }

    #[inline(always)]
    pub fn norm(self) -> Fp128<C> {
        self.c0.sqr().add(self.c1.sqr())
    }

    #[inline(always)]
    pub fn mul_i64(self, k: i64) -> Self {
        if k >= 0 {
            let ku = k as u64;
            Self { c0: self.c0.mul_u64(ku), c1: self.c1.mul_u64(ku) }
        } else {
            let ku = (-k) as u64;
            Self { c0: self.c0.mul_u64(ku).neg(), c1: self.c1.mul_u64(ku).neg() }
        }
    }
}

pub type Fp2_237 = Fp2_128<237>;
pub type Fp2_2477 = Fp2_128<2477>;

impl FieldExt2 for Fp2_237 {
    const ZERO: Self = Fp2_128::ZERO;
    const ONE: Self = Fp2_128::ONE;
    const NAME: &'static str = "P237 (p = 2^128 - 237, v3=2)";
    const BYTE_LEN: usize = 32;

    #[inline(always)] fn from_u64(v: u64) -> Self { Self::from_fp(Fp128::new(v as u128)) }
    #[inline(always)] fn is_zero(self) -> bool { self.is_zero() }
    #[inline(always)] fn add(self, rhs: Self) -> Self { self.add(rhs) }
    #[inline(always)] fn sub(self, rhs: Self) -> Self { self.sub(rhs) }
    #[inline(always)] fn neg(self) -> Self { self.neg() }
    #[inline(always)] fn double(self) -> Self { self.double() }
    #[inline(always)] fn mul(self, rhs: Self) -> Self { self.mul(rhs) }
    #[inline(always)] fn sqr(self) -> Self { self.sqr() }
    #[inline(always)] fn mul_i64(self, k: i64) -> Self { self.mul_i64(k) }

    #[inline]
    fn inv(self) -> Self {
        let inv_n = self.norm().inv();
        Self { c0: self.c0.mul(inv_n), c1: self.c1.mul(inv_n).neg() }
    }

    /// Zero-inversion F_{p^2} square root using 2 F_p exponentiations!
    #[inline]
    fn sqrt(self) -> Option<Self> {
        const INV2: Fp128<237> = Fp128(0x7fffffffffffffffffffffffffffff8a);
        if self.c1.is_zero() {
            if self.c0.is_zero() { return Some(Self::ZERO); }
            let r = self.c0.pow_pp1_div4();
            if r.sqr() == self.c0 {
                return Some(Self::new(r, Fp128::ZERO));
            } else {
                return Some(Self::new(Fp128::ZERO, r));
            }
        }
        let n = self.norm();
        let delta = n.pow_pp1_div4();
        if delta.sqr() != n { return None; }
        let t0 = self.c0.add(delta).mul(INV2);
        let u = t0.pow_pm3_div4();
        let x0 = t0.mul(u);
        let b2 = self.c1.mul(INV2);
        let y_cand = b2.mul(u);
        if x0.sqr() == t0 {
            Some(Self::new(x0, y_cand))
        } else {
            Some(Self::new(y_cand, x0.neg()))
        }
    }

    /// Single-Frobenius F_{p^2} cube root for P237 (v3(p^2-1) = 2, p == 10 mod 27):
    /// e0 = qp * p + 10 * qp + 4, so z^{e0} = N(u) * u^9 * z^4 where u = z^{qp},
    /// followed by checking {1, zeta9, zeta9^2} in F_p (ZERO Tonelli-Shanks loop!).
    #[inline]
    fn cbrt(self) -> Option<Self> {
        const Z9: Fp128<237> = Fp128(0xbd50f46e7a4c40a2eb3936a925b08252);
        const Z9_2: Fp128<237> = Fp128(0xd42d387f11f60cc0f27f47dcf511bec1);
        if self.is_zero() { return Some(Self::ZERO); }
        // Build b18 = 0b100101111011010000 (18 bits)
        let z2 = self.sqr();
        let z3 = z2.mul(self);
        let z4 = z2.sqr();
        let z5 = z4.mul(self);
        let z15 = z5.sqr_n(2).mul(z5); // wait: 5*4+5 = 25, not 15! Let's be exact:
        let _ = z15;
        // Exact 18-bit block 0b1001_01111_01101_0000:
        // bits: 1001 (9), 01111 (15), 01101 (13), 0000 (0)
        let z9p = z4.sqr().mul(self);            // 9 = 1001
        let z7 = z3.sqr().mul(self);             // 7 = 111
        let z15p = z7.sqr().mul(self);           // 15 = 1111
        let z13 = z3.sqr_n(2).mul(self);         // 13 = 1101
        let b18 = z9p.sqr_n(5).mul(z15p).sqr_n(5).mul(z13).sqr_n(4);
        // Repeat 6 times: r6 = 108 bits
        let r2 = b18.sqr_n(18).mul(b18);
        let r3 = r2.sqr_n(18).mul(b18);
        let r6 = r3.sqr_n(54).mul(r3);
        // Tail 16 bits = 0x97ab = 0b1001_01111_010_1011 (9, 15, 2, 11)
        let z11 = z5.sqr().mul(self);            // 11 = 1011
        let u = r6.sqr_n(4).mul(z9p).sqr_n(5).mul(z15p).sqr_n(2).mul(self).sqr_n(5).mul(z11);
        // cand = N(u) * u^9 * z^4
        let u2 = u.sqr();
        let u4 = u2.sqr();
        let u8 = u4.sqr();
        let u9 = u8.mul(u);
        let cand = u9.mul(z4).mul_fp(u.norm());
        // Check cand, cand*Z9, cand*Z9^2
        if cand.sqr().mul(cand) == self { return Some(cand); }
        let c1 = cand.mul_fp(Z9);
        if c1.sqr().mul(c1) == self { return Some(c1); }
        let c2 = cand.mul_fp(Z9_2);
        if c2.sqr().mul(c2) == self { return Some(c2); }
        None
    }

    #[inline(always)] fn omega() -> Self { Self::from_fp(Fp128(0x56b199d14a5946efaf1cc3a67f06595a)) }
    #[inline(always)] fn omega2() -> Self { Self::omega().sqr() }
    #[inline(always)] fn inv2() -> Self { Self::from_fp(Fp128(0x7fffffffffffffffffffffffffffff8a)) }
    #[inline(always)] fn inv3() -> Self { Self::from_fp(Fp128(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0d)) }
    #[inline(always)] fn inv4() -> Self { Self::from_fp(Fp128(0x3fffffffffffffffffffffffffffffc5)) }
    #[inline(always)] fn inv27() -> Self { Self::from_fp(Fp128(0x4bda12f684bda12f684bda12f684bd5b)) }

    #[inline(always)]
    fn cmp_canonical(self, rhs: Self) -> Ordering {
        self.c0.0.cmp(&rhs.c0.0).then_with(|| self.c1.0.cmp(&rhs.c1.0))
    }

    fn to_bytes_vec(self) -> Vec<u8> {
        let mut out = Vec::with_capacity(32);
        out.extend_from_slice(&self.c0.0.to_le_bytes());
        out.extend_from_slice(&self.c1.0.to_le_bytes());
        out
    }

    fn q_limbs() -> Vec<u64> {
        let q_hi: u128 = u128::MAX - 473;
        let q_lo: u128 = 237u128 * 237u128;
        vec![q_lo as u64, (q_lo >> 64) as u64, q_hi as u64, (q_hi >> 64) as u64]
    }

    fn qm1_half_limbs() -> Vec<u64> {
        let q_hi: u128 = u128::MAX - 473;
        let q_lo: u128 = 237u128 * 237u128;
        let lo = ((q_lo - 1) >> 1) | ((q_hi & 1) << 127);
        let hi = q_hi >> 1;
        vec![lo as u64, (lo >> 64) as u64, hi as u64, (hi >> 64) as u64]
    }

    fn from_seed(s0: u64, s1: u64) -> Self {
        Self::new(Fp128::new(s0 as u128), Fp128::new(s1 as u128))
    }
}

impl FieldExt2 for Fp2_2477 {
    const ZERO: Self = Fp2_128::ZERO;
    const ONE: Self = Fp2_128::ONE;
    const NAME: &'static str = "P2477 (p = 2^128 - 2477, v3=1, optimal)";
    const BYTE_LEN: usize = 32;

    #[inline(always)] fn from_u64(v: u64) -> Self { Self::from_fp(Fp128::new(v as u128)) }
    #[inline(always)] fn is_zero(self) -> bool { self.is_zero() }
    #[inline(always)] fn add(self, rhs: Self) -> Self { self.add(rhs) }
    #[inline(always)] fn sub(self, rhs: Self) -> Self { self.sub(rhs) }
    #[inline(always)] fn neg(self) -> Self { self.neg() }
    #[inline(always)] fn double(self) -> Self { self.double() }
    #[inline(always)] fn mul(self, rhs: Self) -> Self { self.mul(rhs) }
    #[inline(always)] fn sqr(self) -> Self { self.sqr() }
    #[inline(always)] fn mul_i64(self, k: i64) -> Self { self.mul_i64(k) }

    #[inline]
    fn inv(self) -> Self {
        let inv_n = self.norm().inv();
        Self { c0: self.c0.mul(inv_n), c1: self.c1.mul(inv_n).neg() }
    }

    /// Zero-inversion F_{p^2} square root using 2 F_p exponentiations!
    #[inline]
    fn sqrt(self) -> Option<Self> {
        const INV2: Fp128<2477> = Fp128(0x7ffffffffffffffffffffffffffffb2a);
        if self.c1.is_zero() {
            if self.c0.is_zero() { return Some(Self::ZERO); }
            let r = self.c0.pow_pp1_div4();
            if r.sqr() == self.c0 {
                return Some(Self::new(r, Fp128::ZERO));
            } else {
                return Some(Self::new(Fp128::ZERO, r));
            }
        }
        let n = self.norm();
        let delta = n.pow_pp1_div4();
        if delta.sqr() != n { return None; }
        let t0 = self.c0.add(delta).mul(INV2);
        let u = t0.pow_pm3_div4();
        let x0 = t0.mul(u);
        let b2 = self.c1.mul(INV2);
        let y_cand = b2.mul(u);
        if x0.sqr() == t0 {
            Some(Self::new(x0, y_cand))
        } else {
            Some(Self::new(y_cand, x0.neg()))
        }
    }

    /// Single-Frobenius constant-time F_{p^2} cube root for P2477 (v3(p^2-1) = 1, p == 2 mod 9):
    /// e0 = qp * p + 2 * qp + 1, so w = N(u) * u * z where u = z^{qp} (125S + 11M in F_{p^2})!
    #[inline]
    fn cbrt(self) -> Option<Self> {
        if self.is_zero() { return Some(Self::ZERO); }
        let z2 = self.sqr();
        let z3 = z2.mul(self);
        let z7 = z3.sqr().mul(self);        // 0b111
        let b1 = z7.sqr_n(3);               // 0b111000 (6 bits)
        let b2 = b1.sqr_n(6).mul(b1);       // 2 reps (12 bits)
        let b4 = b2.sqr_n(12).mul(b2);      // 4 reps (24 bits)
        let b8 = b4.sqr_n(24).mul(b4);      // 8 reps (48 bits)
        let b16 = b8.sqr_n(48).mul(b8);     // 16 reps (96 bits)
        let b18 = b16.sqr_n(12).mul(b2);    // 18 reps (108 bits)
        let b19 = b18.sqr_n(6).mul(b1);     // 19 reps (114 bits)
        // tail (12 bits) = 0xc12 = 0b1100_0001_0010 = (3 << 10) | (1 << 4) | (1 << 1)
        let u = b19.sqr_n(2).mul(z3).sqr_n(6).mul(self).sqr_n(3).mul(self).sqr();
        let w = u.mul(self).mul_fp(u.norm());
        if w.sqr().mul(w) == self { Some(w) } else { None }
    }

    #[inline(always)]
    fn omega() -> Self {
        Self::new(
            Fp128(0x7ffffffffffffffffffffffffffffb29),
            Fp128(0x8024fe5117bda10303401bf68fb07451),
        )
    }
    #[inline(always)]
    fn omega2() -> Self {
        let w = Self::omega();
        Self::new(w.c0, w.c1.neg())
    }
    #[inline(always)] fn inv2() -> Self { Self::from_fp(Fp128(0x7ffffffffffffffffffffffffffffb2a)) }
    #[inline(always)] fn inv3() -> Self { Self::from_fp(Fp128(0x5555555555555555555555555555521c)) }
    #[inline(always)] fn inv4() -> Self { Self::from_fp(Fp128(0x3ffffffffffffffffffffffffffffd95)) }
    #[inline(always)] fn inv27() -> Self { Self::from_fp(Fp128(0xd097b425ed097b425ed097b425ed0199)) }

    #[inline(always)]
    fn cmp_canonical(self, rhs: Self) -> Ordering {
        self.c0.0.cmp(&rhs.c0.0).then_with(|| self.c1.0.cmp(&rhs.c1.0))
    }

    fn to_bytes_vec(self) -> Vec<u8> {
        let mut out = Vec::with_capacity(32);
        out.extend_from_slice(&self.c0.0.to_le_bytes());
        out.extend_from_slice(&self.c1.0.to_le_bytes());
        out
    }

    fn q_limbs() -> Vec<u64> {
        let q_hi: u128 = u128::MAX - (2 * 2477 - 1);
        let q_lo: u128 = 2477u128 * 2477u128;
        vec![q_lo as u64, (q_lo >> 64) as u64, q_hi as u64, (q_hi >> 64) as u64]
    }

    fn qm1_half_limbs() -> Vec<u64> {
        let q_hi: u128 = u128::MAX - (2 * 2477 - 1);
        let q_lo: u128 = 2477u128 * 2477u128;
        let lo = ((q_lo - 1) >> 1) | ((q_hi & 1) << 127);
        let hi = q_hi >> 1;
        vec![lo as u64, (lo >> 64) as u64, hi as u64, (hi >> 64) as u64]
    }

    fn from_seed(s0: u64, s1: u64) -> Self {
        Self::new(Fp128::new(s0 as u128), Fp128::new(s1 as u128))
    }
}
