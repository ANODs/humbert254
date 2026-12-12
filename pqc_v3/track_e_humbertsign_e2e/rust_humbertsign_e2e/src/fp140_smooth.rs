use std::cmp::Ordering;
use crate::field_trait::FieldExt2;

/// 3-limb Montgomery field F_p for certified 140-bit ultra-smooth-torsion prime:
///   P140_SMOOTH = 465 * 2^131 - 1 = 0xe87ffffffffffffffffffffffffffffffff
/// Properties (Lean 4.36 formally verified in HumbertSignE2E.lean):
///   - p == 3 (mod 4), p == 4 (mod 5), p == 2 (mod 9) (0-loop Frobenius cbrt!)
///   - v_2(p + 1) = 131 (full rational E_0[2^131](F_{p^2})!)
///   - Bottom 128 bits ALL ONES => -p^{-1} == +1 (mod 2^64) (zero-mul Montgomery quotient!)
///   - (p + 1) / 4 = 0x3a2 * 2^128 => sqrt exponent is 128 squarings + 10-bit exponent!
pub const P: [u64; 3] = [0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff, 0x0000_0000_0000_0e87];
pub const R1: [u64; 3] = [0x0011_9e01_19e0_119e, 0x0000_0000_0000_0000, 0x0000_0000_0000_0010];
pub const R2: [u64; 3] = [0x3cf8_eb35_6829_b41a, 0x119e_0250_3dbc_69b5, 0x0000_0000_0000_0010];
pub const PM3D4: [u64; 3] = [0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff, 0x0000_0000_0000_03a1];
pub const QP: [u64; 3] = [0xaaaa_aaaa_aaaa_aaaa, 0xaaaa_aaaa_aaaa_aaaa, 0x0000_0000_0000_033a];

const OM0_M: [u64; 3] = [0xfff7_30ff_730f_f730, 0xffff_ffff_ffff_ffff, 0x0000_0000_0000_0e7f];
const OM1_M: [u64; 3] = [0xd3c6_a8d7_cf35_8561, 0x3725_5fff_af06_c9cd, 0x0000_0000_0000_04cc];
const INV2_M: [u64; 3] = [0x0008_cf00_8cf0_08cf, 0x0000_0000_0000_0000, 0x0000_0000_0000_0008];
const INV3_M: [u64; 3] = [0x555b_34ab_08a0_05df, 0x5555_5555_5555_5555, 0x0000_0000_0000_04dd];
const INV4_M: [u64; 3] = [0x0004_6780_4678_0467, 0x0000_0000_0000_0000, 0x0000_0000_0000_0748];
const INV27_M: [u64; 3] = [0xed0a_224b_e483_8edf, 0x097b_425e_d097_b425, 0x0000_0000_0000_0d75];

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp140S(pub [u64; 3]);

impl Fp140S {
    pub const ZERO: Self = Self([0, 0, 0]);
    pub const ONE: Self = Self(R1);

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2]) == 0
    }

    #[inline(always)]
    fn ge_p(r: [u64; 3]) -> bool {
        r[2] > P[2] || (r[2] == P[2] && (r[1] > P[1] || (r[1] == P[1] && r[0] >= P[0])))
    }

    #[inline(always)]
    fn sub_p(r: [u64; 3]) -> [u64; 3] {
        let (d0, b0) = r[0].overflowing_sub(P[0]);
        let (d1, b1a) = r[1].overflowing_sub(P[1]);
        let (d1, b1b) = d1.overflowing_sub(b0 as u64);
        let d2 = r[2].wrapping_sub(P[2] + ((b1a | b1b) as u64));
        [d0, d1, d2]
    }

    #[inline(always)]
    fn add_p(r: [u64; 3]) -> [u64; 3] {
        let (s0, c0) = r[0].overflowing_add(P[0]);
        let (s1, c1a) = r[1].overflowing_add(P[1]);
        let (s1, c1b) = s1.overflowing_add(c0 as u64);
        let s2 = r[2].wrapping_add(P[2] + ((c1a | c1b) as u64));
        [s0, s1, s2]
    }

    #[inline(always)]
    fn sub_p_if_ge(r: [u64; 3]) -> Self {
        if Self::ge_p(r) { Self(Self::sub_p(r)) } else { Self(r) }
    }

    #[inline(always)]
    fn mont_reduce(mut t: [u64; 6]) -> Self {
        for i in 0..3 {
            let m = t[i] as u128; // q = t[i] * 1 (P_INV == 1!)
            let mut carry = (t[i] as u128) + m * (P[0] as u128);
            carry >>= 64;
            let u1 = (t[i + 1] as u128) + m * (P[1] as u128) + carry;
            t[i + 1] = u1 as u64;
            carry = u1 >> 64;
            let u2 = (t[i + 2] as u128) + m * (P[2] as u128) + carry;
            t[i + 2] = u2 as u64;
            carry = u2 >> 64;
            let mut k = i + 3;
            while carry != 0 && k < 6 {
                let s = (t[k] as u128) + carry;
                t[k] = s as u64;
                carry = s >> 64;
                k += 1;
            }
        }
        Self::sub_p_if_ge([t[3], t[4], t[5]])
    }

    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;
        let mut t = [0u64; 6];
        for i in 0..3 {
            let ai = a[i] as u128;
            let mut c = 0u128;
            for j in 0..3 {
                let prod = ai * (b[j] as u128) + (t[i + j] as u128) + c;
                t[i + j] = prod as u64;
                c = prod >> 64;
            }
            t[i + 3] = c as u64;
        }
        Self::mont_reduce(t)
    }

    #[inline(always)]
    pub fn sqr(self) -> Self {
        self.mul(self)
    }

    #[inline(always)]
    pub fn from_u64(v: u64) -> Self {
        Self([v, 0, 0]).mul(Self(R2))
    }

    #[inline(always)]
    pub fn from_raw(limbs: [u64; 3]) -> Self {
        Self(limbs).mul(Self(R2))
    }

    #[inline(always)]
    pub fn to_canonical(self) -> [u64; 3] {
        Self::mont_reduce([self.0[0], self.0[1], self.0[2], 0, 0, 0]).0
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        let (s0, c0) = self.0[0].overflowing_add(rhs.0[0]);
        let (s1, c1a) = self.0[1].overflowing_add(rhs.0[1]);
        let (s1, c1b) = s1.overflowing_add(c0 as u64);
        let s2 = self.0[2] + rhs.0[2] + ((c1a | c1b) as u64);
        Self::sub_p_if_ge([s0, s1, s2])
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        let (d0, b0) = self.0[0].overflowing_sub(rhs.0[0]);
        let (d1, b1a) = self.0[1].overflowing_sub(rhs.0[1]);
        let (d1, b1b) = d1.overflowing_sub(b0 as u64);
        let (d2, b2) = self.0[2].overflowing_sub(rhs.0[2] + ((b1a | b1b) as u64));
        if b2 {
            Self(Self::add_p([d0, d1, d2]))
        } else {
            Self([d0, d1, d2])
        }
    }

    #[inline(always)]
    pub fn neg(self) -> Self {
        if self.is_zero() {
            Self::ZERO
        } else {
            let (d0, b0) = P[0].overflowing_sub(self.0[0]);
            let (d1, b1a) = P[1].overflowing_sub(self.0[1]);
            let (d1, b1b) = d1.overflowing_sub(b0 as u64);
            let d2 = P[2] - self.0[2] - ((b1a | b1b) as u64);
            Self([d0, d1, d2])
        }
    }

    #[inline(always)]
    pub fn double(self) -> Self {
        self.add(self)
    }

    #[inline(never)]
    pub fn mul_i64(self, k: i64) -> Self {
        if k == 0 { return Self::ZERO; }
        if k == 1 { return self; }
        if k == -1 { return self.neg(); }
        if k == 2 { return self.double(); }
        if k == -2 { return self.double().neg(); }
        let neg = k < 0;
        let abs_k = if neg { (-k) as u64 } else { k as u64 };
        let res = self.mul(Self::from_u64(abs_k));
        if neg { res.neg() } else { res }
    }

    /// Ultra-fast (p + 1)/4 = 0x3a2 * 2^128 = 930 * 2^128 power (128 squarings + 10-bit exp)!
    #[inline]
    pub fn pow_pp1d4(self) -> Self {
        let mut x = self;
        for _ in 0..128 {
            x = x.sqr();
        }
        // Multiply chain for 0x3a2 = 0b1110100010 (930):
        let mut res = Self::ONE;
        let mut e = 0x3a2u64;
        while e > 0 {
            if (e & 1) != 0 {
                res = res.mul(x);
            }
            x = x.sqr();
            e >>= 1;
        }
        res
    }

    pub fn pow_limbs(self, exp: [u64; 3]) -> Self {
        let mut res = Self::ONE;
        let mut base = self;
        for limb_idx in 0..3 {
            let mut e = exp[limb_idx];
            let bits = if limb_idx < 2 { 64 } else { 64 - e.leading_zeros() };
            for _ in 0..bits {
                if (e & 1) != 0 {
                    res = res.mul(base);
                }
                base = base.sqr();
                e >>= 1;
            }
        }
        res
    }

    #[inline]
    pub fn inv(self) -> Self {
        self.pow_limbs([P[0] - 2, P[1], P[2]])
    }
}

#[allow(non_camel_case_types)]
#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp140S_2 {
    pub c0: Fp140S,
    pub c1: Fp140S,
}

impl Fp140S_2 {
    pub fn new_raw(c0: [u64; 3], c1: [u64; 3]) -> Self {
        Self { c0: Fp140S::from_raw(c0), c1: Fp140S::from_raw(c1) }
    }

    pub fn pow_limbs(self, exp: [u64; 3]) -> Self {
        let mut res = Self::ONE;
        let mut base = self;
        for limb_idx in 0..3 {
            let mut e = exp[limb_idx];
            let bits = if limb_idx < 2 { 64 } else { 64 - e.leading_zeros() };
            for _ in 0..bits {
                if (e & 1) != 0 {
                    res = res.mul(base);
                }
                base = base.sqr();
                e >>= 1;
            }
        }
        res
    }
}

impl FieldExt2 for Fp140S_2 {
    const ZERO: Self = Self { c0: Fp140S::ZERO, c1: Fp140S::ZERO };
    const ONE: Self = Self { c0: Fp140S::ONE, c1: Fp140S::ZERO };
    const NAME: &'static str = "P140_SMOOTH (465*2^131 - 1, v2=131, 0-loop cbrt)";
    const BYTE_LEN: usize = 36;

    #[inline(always)]
    fn from_u64(v: u64) -> Self {
        Self { c0: Fp140S::from_u64(v), c1: Fp140S::ZERO }
    }
    #[inline(always)]
    fn imag_unit() -> Self {
        Self { c0: Fp140S::ZERO, c1: Fp140S::ONE }
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        self.c0.is_zero() && self.c1.is_zero()
    }
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self { c0: self.c0.add(rhs.c0), c1: self.c1.add(rhs.c1) }
    }
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self { c0: self.c0.sub(rhs.c0), c1: self.c1.sub(rhs.c1) }
    }
    #[inline(always)]
    fn neg(self) -> Self {
        Self { c0: self.c0.neg(), c1: self.c1.neg() }
    }
    #[inline(always)]
    fn double(self) -> Self {
        Self { c0: self.c0.double(), c1: self.c1.double() }
    }
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let aa = self.c0.mul(rhs.c0);
        let bb = self.c1.mul(rhs.c1);
        let cc = self.c0.add(self.c1).mul(rhs.c0.add(rhs.c1));
        Self { c0: aa.sub(bb), c1: cc.sub(aa).sub(bb) }
    }
    #[inline(always)]
    fn sqr(self) -> Self {
        let t0 = self.c0.add(self.c1);
        let t1 = self.c0.sub(self.c1);
        Self { c0: t0.mul(t1), c1: self.c0.mul(self.c1).double() }
    }
    #[inline]
    fn mul_i64(self, k: i64) -> Self {
        Self { c0: self.c0.mul_i64(k), c1: self.c1.mul_i64(k) }
    }
    #[inline(always)]
    fn inv(self) -> Self {
        let norm = self.c0.sqr().add(self.c1.sqr());
        let inorm = norm.inv();
        Self { c0: self.c0.mul(inorm), c1: self.c1.neg().mul(inorm) }
    }
    #[inline(always)]
    fn frob(self) -> Self {
        Self { c0: self.c0, c1: self.c1.neg() }
    }

    fn sqrt(self) -> Option<Self> {
        if self.c1.is_zero() {
            if self.c0.is_zero() {
                return Some(Self::ZERO);
            }
            let x = self.c0.pow_pp1d4();
            if x.sqr() == self.c0 {
                return Some(Self { c0: x, c1: Fp140S::ZERO });
            } else {
                return Some(Self { c0: Fp140S::ZERO, c1: x });
            }
        }
        let norm = self.c0.sqr().add(self.c1.sqr());
        let r = norm.pow_pp1d4();
        if r.sqr() != norm {
            return None;
        }
        let inv2 = Fp140S(INV2_M);
        let mut u = self.c0.add(r).mul(inv2);
        if u.is_zero() {
            u = self.c0.sub(r).mul(inv2);
        }
        let v = u.pow_limbs(PM3D4);
        let x = u.mul(v);
        if x.sqr() == u {
            let y = self.c1.mul(inv2).mul(v);
            Some(Self { c0: x, c1: y })
        } else {
            let x2 = self.c1.neg().mul(inv2).mul(v);
            Some(Self { c0: x2, c1: x })
        }
    }

    fn cbrt(self) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        let base = self.frob().mul(self.sqr());
        let r = self.mul(base.pow_limbs(QP));
        if r.sqr().mul(r) == self {
            Some(r)
        } else {
            None
        }
    }

    fn omega() -> Self { Self { c0: Fp140S(OM0_M), c1: Fp140S(OM1_M) } }
    fn omega2() -> Self { Self { c0: Fp140S(OM0_M), c1: Fp140S(OM1_M).neg() } }
    fn inv2() -> Self { Self { c0: Fp140S(INV2_M), c1: Fp140S::ZERO } }
    fn inv3() -> Self { Self { c0: Fp140S(INV3_M), c1: Fp140S::ZERO } }
    fn inv4() -> Self { Self { c0: Fp140S(INV4_M), c1: Fp140S::ZERO } }
    fn inv27() -> Self { Self { c0: Fp140S(INV27_M), c1: Fp140S::ZERO } }

    #[inline(always)]
    fn cmp_canonical(self, rhs: Self) -> Ordering {
        let a0 = self.c0.to_canonical();
        let b0 = rhs.c0.to_canonical();
        let ord0 = a0[2].cmp(&b0[2]).then_with(|| a0[1].cmp(&b0[1])).then_with(|| a0[0].cmp(&b0[0]));
        if ord0 != Ordering::Equal {
            return ord0;
        }
        let a1 = self.c1.to_canonical();
        let b1 = rhs.c1.to_canonical();
        a1[2].cmp(&b1[2]).then_with(|| a1[1].cmp(&b1[1])).then_with(|| a1[0].cmp(&b1[0]))
    }

    fn to_bytes_vec(self) -> Vec<u8> {
        let a0 = self.c0.to_canonical();
        let a1 = self.c1.to_canonical();
        let mut out = Vec::with_capacity(36);
        out.extend_from_slice(&a0[0].to_le_bytes());
        out.extend_from_slice(&a0[1].to_le_bytes());
        out.extend_from_slice(&(a0[2] as u16).to_le_bytes());
        out.extend_from_slice(&a1[0].to_le_bytes());
        out.extend_from_slice(&a1[1].to_le_bytes());
        out.extend_from_slice(&(a1[2] as u16).to_le_bytes());
        out
    }
}
