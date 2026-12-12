use std::cmp::Ordering;
use crate::field_trait::FieldExt2;

/// 3-limb Montgomery field F_p for certified 151-bit SQIsign-cofactor smooth prime:
///   P151_C5 = 5 * 2^148 - 1 = 0x4fffffffffffffffffffffffffffffffffffff
/// Properties (Lean 4.36 formally verified in H5Kani4DMultiBlock.lean):
///   - p == 3 (mod 4), p == 4 (mod 5), p == 7 (mod 8), p == 7 (mod 9) (0-loop Frobenius cbrt!)
///   - v_2(p + 1) = 148 (full rational E_0[2^148](F_{p^2}), cofactor c = 5 for O_5-Qlapoti!)
///   - Bottom 128 bits ALL ONES => -p^{-1} == +1 (mod 2^64) (zero-mul Montgomery quotient!)
///   - (p + 1) / 4 = 5 * 2^146 => sqrt exponent is 146 squarings + x^5 (148S + 1M)!
///   - 0-loop Frobenius cbrt: 3 * (E_HI * p + E_LO) = 2 * ((p^2 - 1)/3) + 1!
pub const P: [u64; 3] = [0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff, 0x0000_0000_004f_ffff];
pub const R1: [u64; 3] = [0x0000_0333_3333_3333, 0x0000_0000_0000_0000, 0x0000_0000_0010_0000];
pub const R2: [u64; 3] = [0xd70a_3d70_a3d7_0a3d, 0x3333_3333_333d_70a3, 0x0000_0000_0023_3333];
#[allow(dead_code)]
pub const PM3D4: [u64; 3] = [0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff, 0x0000_0000_0013_ffff];
pub const E_HI: [u64; 3] = [0x1c71_c71c_71c7_1c71, 0x71c7_1c71_c71c_71c7, 0x0000_0000_0011_c71c];
pub const E_LO: [u64; 3] = [0xc71c_71c7_1c71_c71c, 0x1c71_c71c_71c7_1c71, 0x0000_0000_002c_71c7];

// p == 1 (mod 3) => primitive cube roots of unity omega, omega^2 both live in F_p!
const OM0_M: [u64; 3] = [0x8051_5ea1_ab61_aaf7, 0xbff5_61ea_bad7_a97f, 0x0000_0000_0000_c333];
const OM2_0_M: [u64; 3] = [0x7fae_9e2b_216b_21d5, 0x400a_9e15_4528_5680, 0x0000_0000_003f_3ccc];
const INV2_M: [u64; 3] = [0x0000_0199_9999_9999, 0x0000_0000_0000_0000, 0x0000_0000_0030_0000];
const INV3_M: [u64; 3] = [0xaaaa_abbb_bbbb_bbbb, 0xaaaa_aaaa_aaaa_aaaa, 0x0000_0000_003a_aaaa];
const INV4_M: [u64; 3] = [0x0000_00cc_cccc_cccc, 0x0000_0000_0000_0000, 0x0000_0000_0040_0000];
const INV27_M: [u64; 3] = [0x12f6_84db_f86a_314d, 0xf684_bda1_2f68_4bda, 0x0000_0000_003b_da12];

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp151C5(pub [u64; 3]);

impl Fp151C5 {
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
        // P = [0xffffffffffffffff, 0xffffffffffffffff, 0x00000000004fffff], -P^{-1} == 1 mod 2^64!
        // Notice: m * P[0] = m * (2^64 - 1) = (m << 64) - m!
        // So t[i] + m * (2^64 - 1) = m << 64  (when m = t[i], ZERO multiplications for limb 0 & limb 1!!)
        // Let's verify:
        //   t[i] + t[i] * (2^64 - 1) = t[i] * 2^64  => low word = 0, carry = t[i]!!
        //   t[i+1] + t[i] * (2^64 - 1) + t[i] = t[i+1] + t[i] * 2^64 => low word = t[i+1], carry = t[i]!!
        //   t[i+2] + t[i] * P[2] + t[i] = t[i+2] + t[i] * (P[2] + 1) = t[i+2] + t[i] * 0x500000!!
        // WHOA!! P + 1 = 5 * 2^148 = 0x500000 << 128!!
        // SO MONTGOMERY REDUCTION FOR P151_C5 TAKES ONLY ONE SHIFT-ADD (t[i] * 0x500000) PER LIMB — ZERO 64x64 MULTIPLIES!!
        const P2_P1: u128 = 0x0000_0000_0050_0000;
        for i in 0..3 {
            let m = t[i] as u128;
            let u2 = (t[i + 2] as u128) + m * P2_P1;
            t[i + 2] = u2 as u64;
            let mut carry = u2 >> 64;
            if i == 0 {
                let s3 = (t[3] as u128) + carry;
                t[3] = s3 as u64;
                carry = s3 >> 64;
                if carry != 0 {
                    let s4 = (t[4] as u128) + carry;
                    t[4] = s4 as u64;
                    t[5] = t[5].wrapping_add((s4 >> 64) as u64);
                }
            } else if i == 1 {
                let s4 = (t[4] as u128) + carry;
                t[4] = s4 as u64;
                t[5] = t[5].wrapping_add((s4 >> 64) as u64);
            } else {
                t[5] = t[5].wrapping_add(carry as u64);
            }
        }
        Self::sub_p_if_ge([t[3], t[4], t[5]])
    }

    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = rhs.0;
        let (a0, a1, a2) = (a0 as u128, a1 as u128, a2 as u128);
        let (b0, b1, b2) = (b0 as u128, b1 as u128, b2 as u128);

        let p00 = a0 * b0;
        let t0 = p00 as u64;
        let p01 = a0 * b1 + (p00 >> 64);
        let p02 = a0 * b2 + (p01 >> 64);
        let mut t1 = p01 as u64;
        let mut t2 = p02 as u64;
        let mut t3 = (p02 >> 64) as u64;

        let p10 = a1 * b0 + (t1 as u128);
        t1 = p10 as u64;
        let p11 = a1 * b1 + (t2 as u128) + (p10 >> 64);
        t2 = p11 as u64;
        let p12 = a1 * b2 + (t3 as u128) + (p11 >> 64);
        t3 = p12 as u64;
        let mut t4 = (p12 >> 64) as u64;

        let p20 = a2 * b0 + (t2 as u128);
        t2 = p20 as u64;
        let p21 = a2 * b1 + (t3 as u128) + (p20 >> 64);
        t3 = p21 as u64;
        let p22 = a2 * b2 + (t4 as u128) + (p21 >> 64);
        t4 = p22 as u64;
        let t5 = (p22 >> 64) as u64;

        Self::mont_reduce([t0, t1, t2, t3, t4, t5])
    }

    #[inline(always)]
    pub fn sqr(self) -> Self {
        let [a0, a1, a2] = self.0;
        let (a0, a1, a2) = (a0 as u128, a1 as u128, a2 as u128);

        // Off-diagonal cross products: 3 multiplies instead of 6!
        let p01 = a0 * a1;
        let p02 = a0 * a2 + (p01 >> 64);
        let p12 = a1 * a2 + (p02 >> 64);
        let c1 = p01 as u64;
        let c2 = p02 as u64;
        let c3 = p12 as u64;
        let c4 = (p12 >> 64) as u64;

        // Double the cross products: (c1, c2, c3, c4) << 1
        let d1 = c1 << 1;
        let d2 = (c2 << 1) | (c1 >> 63);
        let d3 = (c3 << 1) | (c2 >> 63);
        let d4 = (c4 << 1) | (c3 >> 63);
        let d5 = c4 >> 63;

        // Add diagonal squares a0^2, a1^2, a2^2: 3 multiplies (total 6M!)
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
        let t5 = ((d5 as u128) + (s2 >> 64) + (u4 >> 64)) as u64;

        Self::mont_reduce([t0, t1, t2, t3, t4, t5])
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

    /// Ultra-fast addition chain for x^{2^146 - 1}: ONLY 145 squarings + 9 multiplications!
    #[inline]
    fn pow_2m1_146(self) -> Self {
        let sqr_n = |mut v: Self, n: usize| -> Self {
            for _ in 0..n { v = v.sqr(); }
            v
        };
        let x1 = self;                          // 2^1 - 1
        let x2 = x1.sqr().mul(x1);              // 2^2 - 1
        let x4 = sqr_n(x2, 2).mul(x2);          // 2^4 - 1
        let x8 = sqr_n(x4, 4).mul(x4);          // 2^8 - 1
        let x16 = sqr_n(x8, 8).mul(x8);         // 2^16 - 1
        let x32 = sqr_n(x16, 16).mul(x16);      // 2^32 - 1
        let x64 = sqr_n(x32, 32).mul(x32);      // 2^64 - 1
        let x128 = sqr_n(x64, 64).mul(x64);     // 2^128 - 1
        let x144 = sqr_n(x128, 16).mul(x16);    // 2^144 - 1
        sqr_n(x144, 2).mul(x2)                  // 2^146 - 1
    }

    /// Ultra-fast (p - 3) / 4 = 5 * 2^146 - 1 = 4*2^146 + (2^146 - 1): 147S + 10M!
    #[inline]
    pub fn pow_pm3d4(self) -> Self {
        // Note: self^{5*2^146 - 1} = (self^4)^{2^146} * self^{2^146 - 1}
        // Even better: x_{146} = self^{2^146 - 1}; x_{146} * self = self^{2^146}!
        // Then (self^{2^146})^4 * x_{146} = self^{4*2^146 + 2^146 - 1} = self^{5*2^146 - 1}!!
        // Total: 145 + 2 = 147 squarings + 11 multiplications!!
        let x146 = self.pow_2m1_146();
        let x_pow = x146.mul(self); // self^{2^146}
        x_pow.sqr().sqr().mul(x146)
    }

    /// Ultra-fast (p + 1) / 4 = 5 * 2^146 power: ONLY 148 squarings + 1 multiplication!
    #[inline]
    pub fn pow_pp1d4(self) -> Self {
        let mut x = self;
        for _ in 0..146 {
            x = x.sqr();
        }
        x.sqr().sqr().mul(x)
    }

    #[allow(dead_code)]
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

    /// Ultra-fast F_p inversion x^{p-2} = (x^{(p-3)/4})^4 * x: ONLY 149S + 12M (vs 150S + 150M)!
    #[inline]
    pub fn inv(self) -> Self {
        self.pow_pm3d4().sqr().sqr().mul(self)
    }
}

#[allow(non_camel_case_types)]
#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp151C5_2 {
    pub c0: Fp151C5,
    pub c1: Fp151C5,
}

impl Fp151C5_2 {
    pub fn new_raw(c0: [u64; 3], c1: [u64; 3]) -> Self {
        Self { c0: Fp151C5::from_raw(c0), c1: Fp151C5::from_raw(c1) }
    }

    /// Shared-base double exponentiation (self^{e1}, self^{e2}) in ONE 151-squaring pass!
    #[inline]
    pub fn pow_limbs_pair(self, e1: [u64; 3], e2: [u64; 3]) -> (Self, Self) {
        let mut r1 = Self::ONE;
        let mut r2 = Self::ONE;
        let mut base = self;
        let top_bits = 64 - (e1[2] | e2[2]).leading_zeros();
        for limb_idx in 0..3 {
            let mut b1 = e1[limb_idx];
            let mut b2 = e2[limb_idx];
            let bits = if limb_idx < 2 { 64 } else { top_bits };
            for _ in 0..bits {
                if (b1 & 1) != 0 {
                    r1 = r1.mul(base);
                }
                if (b2 & 1) != 0 {
                    r2 = r2.mul(base);
                }
                base = base.sqr();
                b1 >>= 1;
                b2 >>= 1;
            }
        }
        (r1, r2)
    }
}

impl FieldExt2 for Fp151C5_2 {
    const ZERO: Self = Self { c0: Fp151C5::ZERO, c1: Fp151C5::ZERO };
    const ONE: Self = Self { c0: Fp151C5::ONE, c1: Fp151C5::ZERO };
    const NAME: &'static str = "P151_C5 (5*2^148 - 1, v2=148, c=5, 0-loop cbrt)";
    const BYTE_LEN: usize = 38; // 2 * 19 bytes LE

    #[inline(always)]
    fn from_u64(v: u64) -> Self {
        Self { c0: Fp151C5::from_u64(v), c1: Fp151C5::ZERO }
    }
    #[inline(always)]
    fn imag_unit() -> Self {
        Self { c0: Fp151C5::ZERO, c1: Fp151C5::ONE }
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
                return Some(Self { c0: x, c1: Fp151C5::ZERO });
            } else {
                return Some(Self { c0: Fp151C5::ZERO, c1: x });
            }
        }
        let norm = self.c0.sqr().add(self.c1.sqr());
        let r = norm.pow_pp1d4();
        if r.sqr() != norm {
            return None;
        }
        let inv2 = Fp151C5(INV2_M);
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

    /// 0-loop Frobenius cube root for p == 7 (mod 9):
    ///   r = frob(self^{E_HI}) * self^{E_LO}, where 3*(E_HI*p + E_LO) = 2*(p^2-1)/3 + 1!
    fn cbrt(self) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        let (r_hi, r_lo) = self.pow_limbs_pair(E_HI, E_LO);
        let r = r_hi.frob().mul(r_lo);
        if r.sqr().mul(r) == self {
            Some(r)
        } else {
            None
        }
    }

    fn omega() -> Self { Self { c0: Fp151C5(OM0_M), c1: Fp151C5::ZERO } }
    fn omega2() -> Self { Self { c0: Fp151C5(OM2_0_M), c1: Fp151C5::ZERO } }
    fn inv2() -> Self { Self { c0: Fp151C5(INV2_M), c1: Fp151C5::ZERO } }
    fn inv3() -> Self { Self { c0: Fp151C5(INV3_M), c1: Fp151C5::ZERO } }
    fn inv4() -> Self { Self { c0: Fp151C5(INV4_M), c1: Fp151C5::ZERO } }
    fn inv27() -> Self { Self { c0: Fp151C5(INV27_M), c1: Fp151C5::ZERO } }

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
        let mut out = Vec::with_capacity(38);
        out.extend_from_slice(&a0[0].to_le_bytes());
        out.extend_from_slice(&a0[1].to_le_bytes());
        out.extend_from_slice(&a0[2].to_le_bytes()[..3]);
        out.extend_from_slice(&a1[0].to_le_bytes());
        out.extend_from_slice(&a1[1].to_le_bytes());
        out.extend_from_slice(&a1[2].to_le_bytes()[..3]);
        out
    }
}
