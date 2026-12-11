use std::cmp::Ordering;
use crate::field_trait::FieldExt2;

pub const C617: u64 = 617;
pub const P256_0: u64 = 0xfffffffffffffd97; // 2^64 - 617

/// 256-bit Crandall prime field F_p for p = 2^256 - 617
/// (p == 3 mod 4, p == 4 mod 5, p == 2 mod 9 => v3(p^2 - 1) = 1!).
/// Little-endian canonical representation in [0, p - 1].
#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp256(pub [u64; 4]);

impl Fp256 {
    pub const ZERO: Self = Self([0, 0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0, 0]);
    pub const P: [u64; 4] = [P256_0, u64::MAX, u64::MAX, u64::MAX];

    #[inline(always)]
    pub const fn from_u64(v: u64) -> Self {
        Self([v, 0, 0, 0])
    }

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    #[inline(always)]
    fn ge_p(r: [u64; 4]) -> bool {
        (r[3] & r[2] & r[1]) == u64::MAX && r[0] >= P256_0
    }

    #[inline(always)]
    fn sub_p_if_ge(mut r: [u64; 4]) -> Self {
        if Self::ge_p(r) {
            // r - (2^256 - 617) = [r[0] + 617 (wraps), 0, 0, 0]
            r = [r[0].wrapping_add(C617), 0, 0, 0];
        }
        Self(r)
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        let (s0, c0) = self.0[0].overflowing_add(rhs.0[0]);
        let (s1, c1a) = self.0[1].overflowing_add(rhs.0[1]);
        let (s1, c1b) = s1.overflowing_add(c0 as u64);
        let c1 = c1a | c1b;
        let (s2, c2a) = self.0[2].overflowing_add(rhs.0[2]);
        let (s2, c2b) = s2.overflowing_add(c1 as u64);
        let c2 = c2a | c2b;
        let (s3, c3a) = self.0[3].overflowing_add(rhs.0[3]);
        let (s3, c3b) = s3.overflowing_add(c2 as u64);
        let c3 = c3a | c3b;

        if c3 {
            // Fold 2^256 -> +617; sum < 2p - 1 < 2^257 - 1234, so after folding < p!
            let (r0, k0) = s0.overflowing_add(C617);
            let (r1, k1) = s1.overflowing_add(k0 as u64);
            let (r2, k2) = s2.overflowing_add(k1 as u64);
            let r3 = s3.wrapping_add(k2 as u64);
            Self::sub_p_if_ge([r0, r1, r2, r3])
        } else {
            Self::sub_p_if_ge([s0, s1, s2, s3])
        }
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        let (d0, b0) = self.0[0].overflowing_sub(rhs.0[0]);
        let (d1, b1a) = self.0[1].overflowing_sub(rhs.0[1]);
        let (d1, b1b) = d1.overflowing_sub(b0 as u64);
        let b1 = b1a | b1b;
        let (d2, b2a) = self.0[2].overflowing_sub(rhs.0[2]);
        let (d2, b2b) = d2.overflowing_sub(b1 as u64);
        let b2 = b2a | b2b;
        let (d3, b3a) = self.0[3].overflowing_sub(rhs.0[3]);
        let (d3, b3b) = d3.overflowing_sub(b2 as u64);
        let b3 = b3a | b3b;

        if b3 {
            // Add p = 2^256 - 617 <=> subtract 617 (borrowing from implicit 2^256)
            let (r0, k0) = d0.overflowing_sub(C617);
            let (r1, k1) = d1.overflowing_sub(k0 as u64);
            let (r2, k2) = d2.overflowing_sub(k1 as u64);
            let r3 = d3.wrapping_sub(k2 as u64);
            Self([r0, r1, r2, r3])
        } else {
            Self([d0, d1, d2, d3])
        }
    }

    #[inline(always)]
    pub fn neg(self) -> Self {
        if self.is_zero() {
            Self::ZERO
        } else {
            Self(Self::P).sub(self)
        }
    }

    #[inline(always)]
    pub fn double(self) -> Self {
        self.add(self)
    }

    #[inline(always)]
    fn reduce512(p: [u64; 8]) -> Self {
        let c = C617 as u128;
        let acc0 = (p[0] as u128) + (p[4] as u128) * c;
        let r0 = acc0 as u64;
        let acc1 = (p[1] as u128) + (p[5] as u128) * c + (acc0 >> 64);
        let r1 = acc1 as u64;
        let acc2 = (p[2] as u128) + (p[6] as u128) * c + (acc1 >> 64);
        let r2 = acc2 as u64;
        let acc3 = (p[3] as u128) + (p[7] as u128) * c + (acc2 >> 64);
        let r3 = acc3 as u64;
        let carry = acc3 >> 64; // <= 618

        let fold = carry * c; // <= 618 * 617 = 381,306 < 2^19
        let (s0, k0) = r0.overflowing_add(fold as u64);
        let (s1, k1) = r1.overflowing_add(k0 as u64);
        let (s2, k2) = r2.overflowing_add(k1 as u64);
        let (s3, k3) = r3.overflowing_add(k2 as u64);
        if k3 {
            // s0 < 2^19, s1 = s2 = s3 = 0, so s0 + 617 cannot overflow!
            Self([s0 + C617, s1, s2, s3])
        } else {
            Self::sub_p_if_ge([s0, s1, s2, s3])
        }
    }

    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;
        let mut p = [0u64; 8];

        // Row 0
        let t = (a[0] as u128) * (b[0] as u128);
        p[0] = t as u64;
        let t = (a[0] as u128) * (b[1] as u128) + (t >> 64);
        p[1] = t as u64;
        let t = (a[0] as u128) * (b[2] as u128) + (t >> 64);
        p[2] = t as u64;
        let t = (a[0] as u128) * (b[3] as u128) + (t >> 64);
        p[3] = t as u64;
        p[4] = (t >> 64) as u64;

        // Row 1
        let t = (a[1] as u128) * (b[0] as u128) + (p[1] as u128);
        p[1] = t as u64;
        let t = (a[1] as u128) * (b[1] as u128) + (p[2] as u128) + (t >> 64);
        p[2] = t as u64;
        let t = (a[1] as u128) * (b[2] as u128) + (p[3] as u128) + (t >> 64);
        p[3] = t as u64;
        let t = (a[1] as u128) * (b[3] as u128) + (p[4] as u128) + (t >> 64);
        p[4] = t as u64;
        p[5] = (t >> 64) as u64;

        // Row 2
        let t = (a[2] as u128) * (b[0] as u128) + (p[2] as u128);
        p[2] = t as u64;
        let t = (a[2] as u128) * (b[1] as u128) + (p[3] as u128) + (t >> 64);
        p[3] = t as u64;
        let t = (a[2] as u128) * (b[2] as u128) + (p[4] as u128) + (t >> 64);
        p[4] = t as u64;
        let t = (a[2] as u128) * (b[3] as u128) + (p[5] as u128) + (t >> 64);
        p[5] = t as u64;
        p[6] = (t >> 64) as u64;

        // Row 3
        let t = (a[3] as u128) * (b[0] as u128) + (p[3] as u128);
        p[3] = t as u64;
        let t = (a[3] as u128) * (b[1] as u128) + (p[4] as u128) + (t >> 64);
        p[4] = t as u64;
        let t = (a[3] as u128) * (b[2] as u128) + (p[5] as u128) + (t >> 64);
        p[5] = t as u64;
        let t = (a[3] as u128) * (b[3] as u128) + (p[6] as u128) + (t >> 64);
        p[6] = t as u64;
        p[7] = (t >> 64) as u64;

        Self::reduce512(p)
    }

    /// Dedicated 10-mul squaring in Fp256
    #[inline(always)]
    pub fn sqr(self) -> Self {
        let a = self.0;
        // Cross terms (6 muls)
        let t = (a[0] as u128) * (a[1] as u128);
        let r1 = t as u64;
        let t = (a[0] as u128) * (a[2] as u128) + (t >> 64);
        let r2 = t as u64;
        let t = (a[0] as u128) * (a[3] as u128) + (t >> 64);
        let r3 = t as u64;
        let r4 = (t >> 64) as u64;

        let t = (a[1] as u128) * (a[2] as u128) + (r3 as u128);
        let r3 = t as u64;
        let t = (a[1] as u128) * (a[3] as u128) + (r4 as u128) + (t >> 64);
        let r4 = t as u64;
        let r5 = (t >> 64) as u64;

        let t = (a[2] as u128) * (a[3] as u128) + (r5 as u128);
        let r5 = t as u64;
        let r6 = (t >> 64) as u64;

        // Double cross terms (shift left 1 bit)
        let p7 = r6 >> 63;
        let p6 = (r6 << 1) | (r5 >> 63);
        let p5 = (r5 << 1) | (r4 >> 63);
        let p4 = (r4 << 1) | (r3 >> 63);
        let p3 = (r3 << 1) | (r2 >> 63);
        let p2 = (r2 << 1) | (r1 >> 63);
        let p1 = r1 << 1;

        // Add diagonal squares (4 muls)
        let d0 = (a[0] as u128) * (a[0] as u128);
        let q0 = d0 as u64;
        let t = (p1 as u128) + (d0 >> 64);
        let q1 = t as u64;

        let d1 = (a[1] as u128) * (a[1] as u128);
        let t = (p2 as u128) + (d1 as u64 as u128) + (t >> 64);
        let q2 = t as u64;
        let t = (p3 as u128) + (d1 >> 64) + (t >> 64);
        let q3 = t as u64;

        let d2 = (a[2] as u128) * (a[2] as u128);
        let t = (p4 as u128) + (d2 as u64 as u128) + (t >> 64);
        let q4 = t as u64;
        let t = (p5 as u128) + (d2 >> 64) + (t >> 64);
        let q5 = t as u64;

        let d3 = (a[3] as u128) * (a[3] as u128);
        let t = (p6 as u128) + (d3 as u64 as u128) + (t >> 64);
        let q6 = t as u64;
        let q7 = p7 + ((d3 >> 64) as u64) + ((t >> 64) as u64);

        Self::reduce512([q0, q1, q2, q3, q4, q5, q6, q7])
    }

    #[inline(always)]
    pub fn sqr_n(mut self, n: usize) -> Self {
        for _ in 0..n { self = self.sqr(); }
        self
    }

    #[inline(always)]
    pub fn mul_u64(self, k: u64) -> Self {
        let ku = k as u128;
        let t0 = (self.0[0] as u128) * ku;
        let r0 = t0 as u64;
        let t1 = (self.0[1] as u128) * ku + (t0 >> 64);
        let r1 = t1 as u64;
        let t2 = (self.0[2] as u128) * ku + (t1 >> 64);
        let r2 = t2 as u64;
        let t3 = (self.0[3] as u128) * ku + (t2 >> 64);
        let r3 = t3 as u64;
        let hi = t3 >> 64; // < 2^64
        // Fold hi * 617 into r0..r3
        let f = hi * (C617 as u128);
        let u0 = (r0 as u128) + (f as u64 as u128);
        let s0 = u0 as u64;
        let u1 = (r1 as u128) + (f >> 64) + (u0 >> 64);
        let s1 = u1 as u64;
        let u2 = (r2 as u128) + (u1 >> 64);
        let s2 = u2 as u64;
        let u3 = (r3 as u128) + (u2 >> 64);
        let s3 = u3 as u64;
        let c4 = u3 >> 64; // 0 or 1
        if c4 != 0 {
            let (v0, k0) = s0.overflowing_add(C617);
            let (v1, k1) = s1.overflowing_add(k0 as u64);
            let (v2, k2) = s2.overflowing_add(k1 as u64);
            let v3 = s3.wrapping_add(k2 as u64);
            Self::sub_p_if_ge([v0, v1, v2, v3])
        } else {
            Self::sub_p_if_ge([s0, s1, s2, s3])
        }
    }

    /// Optimal addition chain for a^{2^246 - 1}: 245S + 10M
    #[inline(always)]
    fn pow_ones_246(self) -> Self {
        let e2 = self.sqr().mul(self);         // 2
        let e3 = e2.sqr().mul(self);           // 3
        let e6 = e3.sqr_n(3).mul(e3);          // 6
        let e12 = e6.sqr_n(6).mul(e6);         // 12
        let e15 = e12.sqr_n(3).mul(e3);        // 15
        let e30 = e15.sqr_n(15).mul(e15);      // 30
        let e60 = e30.sqr_n(30).mul(e30);      // 60
        let e120 = e60.sqr_n(60).mul(e60);     // 120
        let e123 = e120.sqr_n(3).mul(e3);      // 123
        e123.sqr_n(123).mul(e123)              // 246
    }

    /// Fermat inverse a^{p - 2}: 255S + 15M
    #[inline]
    pub fn inv(self) -> Self {
        debug_assert!(!self.is_zero(), "Zero inversion in Fp256");
        let e246 = self.pow_ones_246();
        // tail (10 bits) = 0x195 = 0b01_1001_0101 = (3 << 7) | (5 << 2) | 1
        let x2 = self.sqr();
        let x3 = x2.mul(self);
        let x5 = x3.mul(x2);
        e246.sqr_n(3).mul(x3).sqr_n(5).mul(x5).sqr_n(2).mul(self)
    }

    /// a^{(p - 3)/4}: 253S + 14M
    #[inline]
    pub fn pow_pm3_div4(self) -> Self {
        let e246 = self.pow_ones_246();
        // tail (8 bits) = 0x65 = 0b0110_0101 = (3 << 5) | 5
        let x2 = self.sqr();
        let x3 = x2.mul(self);
        let x5 = x3.mul(x2);
        e246.sqr_n(3).mul(x3).sqr_n(5).mul(x5)
    }

    /// a^{(p + 1)/4}
    #[inline]
    pub fn pow_pp1_div4(self) -> Self {
        self.pow_pm3_div4().mul(self)
    }

    #[inline(always)]
    pub fn cmp_u256(self, rhs: Self) -> Ordering {
        self.0[3].cmp(&rhs.0[3])
            .then_with(|| self.0[2].cmp(&rhs.0[2]))
            .then_with(|| self.0[1].cmp(&rhs.0[1]))
            .then_with(|| self.0[0].cmp(&rhs.0[0]))
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp2_256 {
    pub c0: Fp256,
    pub c1: Fp256,
}

impl Fp2_256 {
    pub const ZERO: Self = Self { c0: Fp256::ZERO, c1: Fp256::ZERO };
    pub const ONE: Self = Self { c0: Fp256::ONE, c1: Fp256::ZERO };

    #[inline(always)]
    pub const fn new(c0: Fp256, c1: Fp256) -> Self { Self { c0, c1 } }

    #[inline(always)]
    pub const fn from_fp(c0: Fp256) -> Self { Self { c0, c1: Fp256::ZERO } }

    #[inline(always)]
    pub fn norm(self) -> Fp256 { self.c0.sqr().add(self.c1.sqr()) }

    #[inline(always)]
    pub fn mul_fp(self, k: Fp256) -> Self { Self { c0: self.c0.mul(k), c1: self.c1.mul(k) } }

    #[inline(always)]
    pub fn sqr_n(mut self, n: usize) -> Self {
        for _ in 0..n { self = self.sqr(); }
        self
    }
}

impl FieldExt2 for Fp2_256 {
    const ZERO: Self = Fp2_256::ZERO;
    const ONE: Self = Fp2_256::ONE;
    const NAME: &'static str = "P256_617 (p = 2^256 - 617, v3=1, 128-bit quantum)";
    const BYTE_LEN: usize = 64;

    #[inline(always)] fn from_u64(v: u64) -> Self { Self::from_fp(Fp256::from_u64(v)) }
    #[inline(always)] fn is_zero(self) -> bool { self.c0.is_zero() && self.c1.is_zero() }
    #[inline(always)] fn add(self, rhs: Self) -> Self { Self { c0: self.c0.add(rhs.c0), c1: self.c1.add(rhs.c1) } }
    #[inline(always)] fn sub(self, rhs: Self) -> Self { Self { c0: self.c0.sub(rhs.c0), c1: self.c1.sub(rhs.c1) } }
    #[inline(always)] fn neg(self) -> Self { Self { c0: self.c0.neg(), c1: self.c1.neg() } }
    #[inline(always)] fn double(self) -> Self { Self { c0: self.c0.double(), c1: self.c1.double() } }

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let a = self.c0.mul(rhs.c0);
        let b = self.c1.mul(rhs.c1);
        let c = self.c0.add(self.c1).mul(rhs.c0.add(rhs.c1));
        Self { c0: a.sub(b), c1: c.sub(a).sub(b) }
    }

    #[inline(always)]
    fn sqr(self) -> Self {
        let t0 = self.c0.add(self.c1);
        let t1 = self.c0.sub(self.c1);
        let t2 = self.c0.mul(self.c1).double();
        Self { c0: t0.mul(t1), c1: t2 }
    }

    #[inline(always)]
    fn mul_i64(self, k: i64) -> Self {
        if k >= 0 {
            let ku = k as u64;
            Self { c0: self.c0.mul_u64(ku), c1: self.c1.mul_u64(ku) }
        } else {
            let ku = (-k) as u64;
            Self { c0: self.c0.mul_u64(ku).neg(), c1: self.c1.mul_u64(ku).neg() }
        }
    }

    #[inline]
    fn inv(self) -> Self {
        let inv_n = self.norm().inv();
        Self { c0: self.c0.mul(inv_n), c1: self.c1.mul(inv_n).neg() }
    }

    #[inline]
    fn sqrt(self) -> Option<Self> {
        const INV2: Fp256 = Fp256([0xfffffffffffffecc, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff]);
        if self.c1.is_zero() {
            if self.c0.is_zero() { return Some(Self::ZERO); }
            let r = self.c0.pow_pp1_div4();
            if r.sqr() == self.c0 {
                return Some(Self::new(r, Fp256::ZERO));
            } else {
                return Some(Self::new(Fp256::ZERO, r));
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

    /// Single-Frobenius constant-time F_{p^2} cube root for P256_617 (v3(p^2-1) = 1, p == 2 mod 9):
    /// e0 = qp * p + 2 * qp + 1, so w = N(u) * u * z where u = z^{qp} (253S + 13M in F_{p^2})!
    #[inline]
    fn cbrt(self) -> Option<Self> {
        if self.is_zero() { return Some(Self::ZERO); }
        let z2 = self.sqr();
        let z3 = z2.mul(self);
        let z5 = z3.mul(z2);
        let z7 = z3.sqr().mul(self);        // 0b111
        let b1 = z7.sqr_n(3);               // 0b111000 (6 bits)
        let b2 = b1.sqr_n(6).mul(b1);       // 2 reps (12 bits)
        let b4 = b2.sqr_n(12).mul(b2);      // 4 reps (24 bits)
        let b8 = b4.sqr_n(24).mul(b4);      // 8 reps (48 bits)
        let b16 = b8.sqr_n(48).mul(b8);     // 16 reps (96 bits)
        let b32 = b16.sqr_n(96).mul(b16);   // 32 reps (192 bits)
        let b40 = b32.sqr_n(48).mul(b8);    // 40 reps (240 bits)
        let b41 = b40.sqr_n(6).mul(b1);     // 41 reps (246 bits)
        // tail (8 bits) = 0x5a = 0b0101_1010 = (5 << 4) | (5 << 1)
        let u = b41.sqr_n(4).mul(z5).sqr_n(3).mul(z5).sqr();
        let w = u.mul(self).mul_fp(u.norm());
        if w.sqr().mul(w) == self { Some(w) } else { None }
    }

    #[inline(always)]
    fn omega() -> Self {
        Self::new(
            Fp256([0xfffffffffffffecb, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff]),
            Fp256([0x4c8f829e89feea9b, 0xb6a23c0ee2c16024, 0x2a533a6ef21981fe, 0x84c8b8beff43de9d]),
        )
    }

    #[inline(always)]
    fn omega2() -> Self {
        let w = Self::omega();
        Self::new(w.c0, w.c1.neg())
    }

    #[inline(always)] fn inv2() -> Self { Self::from_fp(Fp256([0xfffffffffffffecc, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff])) }
    #[inline(always)] fn inv3() -> Self { Self::from_fp(Fp256([0x5555555555555488, 0x5555555555555555, 0x5555555555555555, 0x5555555555555555])) }
    #[inline(always)] fn inv4() -> Self { Self::from_fp(Fp256([0xffffffffffffff66, 0xffffffffffffffff, 0xffffffffffffffff, 0x3fffffffffffffff])) }
    #[inline(always)] fn inv27() -> Self { Self::from_fp(Fp256([0xd097b425ed097ae7, 0x97b425ed097b425e, 0xb425ed097b425ed0, 0x25ed097b425ed097])) }

    #[inline(always)]
    fn cmp_canonical(self, rhs: Self) -> Ordering {
        self.c0.cmp_u256(rhs.c0).then_with(|| self.c1.cmp_u256(rhs.c1))
    }

    fn to_bytes_vec(self) -> Vec<u8> {
        let mut out = Vec::with_capacity(64);
        for &w in &self.c0.0 { out.extend_from_slice(&w.to_le_bytes()); }
        for &w in &self.c1.0 { out.extend_from_slice(&w.to_le_bytes()); }
        out
    }

    fn q_limbs() -> Vec<u64> {
        vec![
            0x000000000005cf11, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
            0xfffffffffffffb2e, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
        ]
    }

    fn qm1_half_limbs() -> Vec<u64> {
        vec![
            0x000000000002e788, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
            0xfffffffffffffd97, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff,
        ]
    }

    fn from_seed(s0: u64, s1: u64) -> Self {
        Self::new(Fp256::from_u64(s0), Fp256::from_u64(s1))
    }
}
