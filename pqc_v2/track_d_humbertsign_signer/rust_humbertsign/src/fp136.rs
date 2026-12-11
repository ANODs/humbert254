use std::cmp::Ordering;
use crate::field_trait::FieldExt2;

pub const C257: u64 = 257;
pub const P136_0: u64 = 0xffff_ffff_ffff_feff; // 2^64 - 257
pub const P136_1: u64 = 0xffff_ffff_ffff_ffff;
pub const P136_2: u64 = 0x0000_0000_0000_00ff;

/// 136-bit Crandall prime field F_p for P136_257 = 2^136 - 257
/// (p == 3 mod 4, p == 4 mod 5, p == 2 mod 9 => v3(p^2 - 1) = 1!).
/// SQIsign-I matched security (Cl-CS ~ 2^132.7, Q-Grover-CS ~ 2^66.3 iters).
/// Little-endian 3-limb canonical representation in [0, p - 1], with limb[2] <= 0xff.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp136(pub [u64; 3]);

impl Fp136 {
    pub const ZERO: Self = Self([0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0]);
    pub const P: [u64; 3] = [P136_0, P136_1, P136_2];

    #[inline(always)]
    pub const fn from_u64(v: u64) -> Self {
        Self([v, 0, 0])
    }

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2]) == 0
    }

    #[inline(always)]
    fn ge_p(r: [u64; 3]) -> bool {
        r[2] > P136_2 || (r[2] == P136_2 && r[1] == P136_1 && r[0] >= P136_0)
    }

    #[inline(always)]
    fn sub_p_if_ge(r: [u64; 3]) -> Self {
        if Self::ge_p(r) {
            // r in [p, 2p): subtract p = 2^136 - 257 <=> add 257 and drop bit 136
            let (s0, k0) = r[0].overflowing_add(C257);
            let (s1, k1) = r[1].overflowing_add(k0 as u64);
            let s2 = (r[2] + (k1 as u64)) & 0xff;
            Self([s0, s1, s2])
        } else {
            Self(r)
        }
    }

    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        let (s0, c0) = self.0[0].overflowing_add(rhs.0[0]);
        let (s1, c1a) = self.0[1].overflowing_add(rhs.0[1]);
        let (s1, c1b) = s1.overflowing_add(c0 as u64);
        let c1 = (c1a | c1b) as u64;
        let s2 = self.0[2] + rhs.0[2] + c1; // <= 0xff + 0xff + 1 = 0x1ff
        Self::sub_p_if_ge([s0, s1, s2])
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        let (d0, b0) = self.0[0].overflowing_sub(rhs.0[0]);
        let (d1, b1a) = self.0[1].overflowing_sub(rhs.0[1]);
        let (d1, b1b) = d1.overflowing_sub(b0 as u64);
        let b1 = (b1a | b1b) as u64;
        let (d2, b2) = self.0[2].overflowing_sub(rhs.0[2] + b1);
        if b2 {
            // Add p = 2^136 - 257 <=> subtract 257 with implicit +2^136
            let (r0, k0) = d0.overflowing_sub(C257);
            let (r1, k1) = d1.overflowing_sub(k0 as u64);
            let r2 = d2.wrapping_sub(k1 as u64) & 0xff;
            Self([r0, r1, r2])
        } else {
            Self([d0, d1, d2])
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
    fn reduce272(p: [u64; 5]) -> Self {
        // P < 2^272 => p[4] < 2^16.
        // Split P = P_lo (bits 0..136) + 2^136 * P_hi (bits 136..272)
        let h0 = (p[2] >> 8) | (p[3] << 56);
        let h1 = (p[3] >> 8) | (p[4] << 56);
        let h2 = p[4] >> 8; // < 256

        let c = C257 as u128;
        let acc0 = (p[0] as u128) + (h0 as u128) * c;
        let r0 = acc0 as u64;
        let acc1 = (p[1] as u128) + (h1 as u128) * c + (acc0 >> 64);
        let r1 = acc1 as u64;
        let acc2 = ((p[2] & 0xff) as u128) + (h2 as u128) * c + (acc1 >> 64); // < 2^17

        let top = acc2 >> 8; // <= 259
        let fold = (top * c) as u64; // <= 66,563
        let r2_lo = (acc2 & 0xff) as u64;

        let (s0, k0) = r0.overflowing_add(fold);
        let (s1, k1) = r1.overflowing_add(k0 as u64);
        let s2 = r2_lo + (k1 as u64);
        Self::sub_p_if_ge([s0, s1, s2])
    }

    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let a0 = self.0[0] as u128;
        let a1 = self.0[1] as u128;
        let a2 = self.0[2] as u128;
        let b0 = rhs.0[0] as u128;
        let b1 = rhs.0[1] as u128;
        let b2 = rhs.0[2] as u128;

        // Row 0
        let t = a0 * b0;
        let p0 = t as u64;
        let t = a0 * b1 + (t >> 64);
        let mut p1 = t as u64;
        let t = a0 * b2 + (t >> 64);
        let mut p2 = t as u64;
        let mut p3 = (t >> 64) as u64;

        // Row 1
        let t = a1 * b0 + (p1 as u128);
        p1 = t as u64;
        let t = a1 * b1 + (p2 as u128) + (t >> 64);
        p2 = t as u64;
        let t = a1 * b2 + (p3 as u128) + (t >> 64);
        p3 = t as u64;
        let mut p4 = (t >> 64) as u64;

        // Row 2 (a2 <= 0xff)
        let t = a2 * b0 + (p2 as u128);
        p2 = t as u64;
        let t = a2 * b1 + (p3 as u128) + (t >> 64);
        p3 = t as u64;
        let t = a2 * b2 + (p4 as u128) + (t >> 64);
        p4 = t as u64;

        Self::reduce272([p0, p1, p2, p3, p4])
    }

    #[inline(always)]
    pub fn sqr(self) -> Self {
        let a0 = self.0[0] as u128;
        let a1 = self.0[1] as u128;
        let a2 = self.0[2] as u128;

        // Off-diagonals
        let t01 = a0 * a1;
        let c1 = t01 as u64;
        let t02 = a0 * a2 + (t01 >> 64);
        let c2 = t02 as u64;
        let mut c3 = (t02 >> 64) as u64;

        let t12 = a1 * a2 + (c3 as u128);
        c3 = t12 as u64;
        let c4 = (t12 >> 64) as u64;

        // Double off-diagonals
        let p4_off = (c4 << 1) | (c3 >> 63);
        let p3_off = (c3 << 1) | (c2 >> 63);
        let p2_off = (c2 << 1) | (c1 >> 63);
        let p1_off = c1 << 1;

        // Add diagonals
        let d0 = a0 * a0;
        let p0 = d0 as u64;
        let t = (p1_off as u128) + (d0 >> 64);
        let p1 = t as u64;

        let d1 = a1 * a1;
        let t = (p2_off as u128) + (d1 as u64 as u128) + (t >> 64);
        let p2 = t as u64;
        let t = (p3_off as u128) + (d1 >> 64) + (t >> 64);
        let p3 = t as u64;

        let d2 = a2 * a2; // < 2^16
        let p4 = ((p4_off as u128) + d2 + (t >> 64)) as u64;

        Self::reduce272([p0, p1, p2, p3, p4])
    }

    #[inline(always)]
    pub fn mul_u64(self, k: u64) -> Self {
        let ku = k as u128;
        let t0 = (self.0[0] as u128) * ku;
        let r0 = t0 as u64;
        let t1 = (self.0[1] as u128) * ku + (t0 >> 64);
        let r1 = t1 as u64;
        let t2 = (self.0[2] as u128) * ku + (t1 >> 64); // < 2^72
        let r2_lo = (t2 & 0xff) as u64;
        let hi = t2 >> 8; // < 2^64
        let f = hi * (C257 as u128);
        let u0 = (r0 as u128) + (f as u64 as u128);
        let s0 = u0 as u64;
        let u1 = (r1 as u128) + (f >> 64) + (u0 >> 64);
        let s1 = u1 as u64;
        let u2 = (r2_lo as u128) + (u1 >> 64); // <= 257
        let s2 = u2 as u64;
        Self::sub_p_if_ge([s0, s1, s2])
    }

    #[inline(always)]
    fn sqr_n(mut self, n: usize) -> Self {
        for _ in 0..n {
            self = self.sqr();
        }
        self
    }

    /// Optimal addition chain returning (a^{2^6 - 1}, a^{2^127 - 1}): 126S + 11M
    #[inline(always)]
    fn pow_ones_6_and_127(self) -> (Self, Self) {
        let e2 = self.sqr().mul(self);         // 2
        let e3 = e2.sqr().mul(self);           // 3
        let e6 = e3.sqr_n(3).mul(e3);          // 6
        let e12 = e6.sqr_n(6).mul(e6);         // 12
        let e15 = e12.sqr_n(3).mul(e3);        // 15
        let e30 = e15.sqr_n(15).mul(e15);      // 30
        let e60 = e30.sqr_n(30).mul(e30);      // 60
        let e63 = e60.sqr_n(3).mul(e3);        // 63
        let e126 = e63.sqr_n(63).mul(e63);     // 126
        let e127 = e126.sqr().mul(self);       // 127
        (e6, e127)
    }

    /// a^{(p - 3)/4}: 133S + 11M (exact bits: 127 ones, '0', 6 ones!)
    #[inline]
    pub fn pow_pm3_div4(self) -> Self {
        let (e6, e127) = self.pow_ones_6_and_127();
        e127.sqr_n(7).mul(e6)
    }

    /// a^{(p + 1)/4}: 133S + 12M
    #[inline]
    pub fn pow_pp1_div4(self) -> Self {
        self.pow_pm3_div4().mul(self)
    }

    /// Fermat inverse a^{p - 2}: 135S + 12M (since p - 2 = 4*((p-3)/4) + 1!)
    #[inline]
    pub fn inv(self) -> Self {
        debug_assert!(!self.is_zero(), "Zero inversion in Fp136");
        self.pow_pm3_div4().sqr_n(2).mul(self)
    }

    #[inline(always)]
    pub fn cmp_u136(self, rhs: Self) -> Ordering {
        self.0[2]
            .cmp(&rhs.0[2])
            .then_with(|| self.0[1].cmp(&rhs.0[1]))
            .then_with(|| self.0[0].cmp(&rhs.0[0]))
    }

    /// Canonical 17-byte little-endian encoding (136 bits = 17 exact bytes!)
    pub fn to_bytes_17(self) -> [u8; 17] {
        let mut out = [0u8; 17];
        out[0..8].copy_from_slice(&self.0[0].to_le_bytes());
        out[8..16].copy_from_slice(&self.0[1].to_le_bytes());
        out[16] = self.0[2] as u8;
        out
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp2_136 {
    pub c0: Fp136,
    pub c1: Fp136,
}

impl Fp2_136 {
    pub const ZERO: Self = Self { c0: Fp136::ZERO, c1: Fp136::ZERO };
    pub const ONE: Self = Self { c0: Fp136::ONE, c1: Fp136::ZERO };

    #[inline(always)]
    pub const fn new(c0: Fp136, c1: Fp136) -> Self {
        Self { c0, c1 }
    }

    #[inline(always)]
    pub const fn from_fp(c0: Fp136) -> Self {
        Self { c0, c1: Fp136::ZERO }
    }

    #[inline(always)]
    pub fn norm(self) -> Fp136 {
        self.c0.sqr().add(self.c1.sqr())
    }

    #[inline(always)]
    pub fn mul_fp(self, k: Fp136) -> Self {
        Self { c0: self.c0.mul(k), c1: self.c1.mul(k) }
    }

    #[inline(always)]
    fn sqr_n(mut self, n: usize) -> Self {
        for _ in 0..n {
            self = self.sqr();
        }
        self
    }
}

impl FieldExt2 for Fp2_136 {
    const ZERO: Self = Fp2_136::ZERO;
    const ONE: Self = Fp2_136::ONE;
    const NAME: &'static str = "P136_257 (p = 2^136 - 257, v3=1, SQIsign-I matched)";
    const BYTE_LEN: usize = 34; // 2 * 17 bytes => pk = 68 B!
    const PRIME_BITS: usize = 136;

    #[inline(always)] fn from_u64(v: u64) -> Self { Self::from_fp(Fp136::from_u64(v)) }
    #[inline(always)] fn is_zero(self) -> bool { self.c0.is_zero() && self.c1.is_zero() }
    #[inline] fn add(self, rhs: Self) -> Self { Self { c0: self.c0.add(rhs.c0), c1: self.c1.add(rhs.c1) } }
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

    #[inline(never)]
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
        const INV2: Fp136 = Fp136([0xffffffffffffff80, 0xffffffffffffffff, 0x000000000000007f]);
        if self.c1.is_zero() {
            if self.c0.is_zero() {
                return Some(Self::ZERO);
            }
            let r = self.c0.pow_pp1_div4();
            if r.sqr() == self.c0 {
                return Some(Self::new(r, Fp136::ZERO));
            } else {
                return Some(Self::new(Fp136::ZERO, r));
            }
        }
        let n = self.norm();
        let delta = n.pow_pp1_div4();
        if delta.sqr() != n {
            return None;
        }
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

    /// 0-loop single-Frobenius constant-time F_{p^2} cube root for P136_257 (v3(p^2-1) = 1):
    /// qp = (2p - 4)/9 = 21 reps of 0b111000 (126 bits) + tail 0xaa (8 bits) => 133S + 11M!
    #[inline]
    fn cbrt(self) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        let z2 = self.sqr();
        let z3 = z2.mul(self);
        let z5 = z3.mul(z2);
        let z7 = z3.sqr().mul(self);      // 0b111
        let b1 = z7.sqr_n(3);             // 0b111000 (6 bits)
        let b2 = b1.sqr_n(6).mul(b1);     // 2 reps (12 bits)
        let b4 = b2.sqr_n(12).mul(b2);    // 4 reps (24 bits)
        let b5 = b4.sqr_n(6).mul(b1);     // 5 reps (30 bits)
        let b10 = b5.sqr_n(30).mul(b5);   // 10 reps (60 bits)
        let b20 = b10.sqr_n(60).mul(b10); // 20 reps (120 bits)
        let b21 = b20.sqr_n(6).mul(b1);   // 21 reps (126 bits)
        // tail (8 bits) = 0xaa = 0b1010_1010 = (5 << 5) | (5 << 1)
        let u = b21.sqr_n(3).mul(z5).sqr_n(4).mul(z5).sqr();
        let w = u.mul(self).mul_fp(u.norm());
        if w.sqr().mul(w) == self {
            Some(w)
        } else {
            None
        }
    }

    #[inline(always)]
    fn omega() -> Self {
        Self::new(
            Fp136([0xffffffffffffff7f, 0xffffffffffffffff, 0x000000000000007f]),
            Fp136([0x70173a936fed529c, 0xeffc5f8441bd1815, 0x0000000000000037]),
        )
    }

    #[inline(always)]
    fn omega2() -> Self {
        let w = Self::omega();
        Self::new(w.c0, w.c1.neg())
    }

    #[inline(always)] fn inv2() -> Self { Self::from_fp(Fp136([0xffffffffffffff80, 0xffffffffffffffff, 0x000000000000007f])) }
    #[inline(always)] fn inv3() -> Self { Self::from_fp(Fp136([0x5555555555555500, 0x5555555555555555, 0x0000000000000055])) }
    #[inline(always)] fn inv4() -> Self { Self::from_fp(Fp136([0xffffffffffffffc0, 0xffffffffffffffff, 0x000000000000003f])) }
    #[inline(always)] fn inv27() -> Self { Self::from_fp(Fp136([0xd097b425ed097a71, 0x97b425ed097b425e, 0x00000000000000d0])) }

    #[inline(always)]
    fn cmp_canonical(self, rhs: Self) -> Ordering {
        self.c0.cmp_u136(rhs.c0).then_with(|| self.c1.cmp_u136(rhs.c1))
    }

    fn to_bytes_vec(self) -> Vec<u8> {
        let mut out = Vec::with_capacity(34);
        out.extend_from_slice(&self.c0.to_bytes_17());
        out.extend_from_slice(&self.c1.to_bytes_17());
        out
    }

    fn from_seed(s0: u64, s1: u64) -> Self {
        Self::new(Fp136::from_u64(s0), Fp136::from_u64(s1))
    }
}
