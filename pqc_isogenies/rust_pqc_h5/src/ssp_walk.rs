/// Real 128-bit Superspecial 5-Regular (2,2)-Isogeny Walk on H_5^ssp(F_{p^2})
/// Prime: p = 2^128 - 237 (p == 4 mod 5, p == 3 mod 4 => F_{p^2} = F_p[i]/(i^2 + 1)).
/// Universal superspecial starting curve: (a_0, b_0) = (1, 3/2), isomorphic over Q to Y^2 = X^5 - 1!

pub const C237: u128 = 237;
pub const P237: u128 = u128::MAX - (C237 - 1);
const MASK64: u128 = 0xffff_ffff_ffff_ffff;

// Precomputed constants mod P237 = 2^128 - 237
const INV2_S: FpS = FpS(170141183460469231731687303715884105610);
const INV3_S: FpS = FpS(226854911280625642308916404954512140813);
const INV4_S: FpS = FpS(85070591730234615865843651857942052805);
const INV27_S: FpS = FpS(100824405013611396581740624424227618139);
// Primitive 9th root of unity eta in F_p, with omega = eta^3 (primitive 3rd root)
const ETA_S: FpS = FpS(251644432612922408563034445091108323922);
const ETA_INV_S: FpS = FpS(53180723472951405932713575420499440739);
const OMEGA_S: FpS = FpS(115235763971828573858567772964292811098);
const OMEGA2_S: FpS = FpS(225046602949109889604806834467475400120);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct FpS(pub u128);

impl FpS {
    pub const ZERO: FpS = FpS(0);
    pub const ONE: FpS = FpS(1);

    #[inline(always)]
    pub const fn new(x: u128) -> Self {
        if x >= P237 { FpS(x - P237) } else { FpS(x) }
    }
    #[inline(always)]
    pub fn is_zero(self) -> bool { self.0 == 0 }
    #[inline(always)]
    pub fn add(self, rhs: FpS) -> FpS {
        let (s, c) = self.0.overflowing_add(rhs.0);
        if c { FpS(s.wrapping_add(C237)) }
        else if s >= P237 { FpS(s - P237) }
        else { FpS(s) }
    }
    #[inline(always)]
    pub fn sub(self, rhs: FpS) -> FpS {
        let (d, b) = self.0.overflowing_sub(rhs.0);
        if b { FpS(d.wrapping_sub(C237)) } else { FpS(d) }
    }
    #[inline(always)]
    pub fn neg(self) -> FpS {
        if self.0 == 0 { FpS(0) } else { FpS(P237 - self.0) }
    }
    #[inline(always)]
    pub fn double(self) -> FpS { self.add(self) }

    #[inline(always)]
    fn reduce_wide(lo: u128, hi: u128) -> FpS {
        let hi_lo = hi & MASK64;
        let hi_hi = hi >> 64;
        let t0 = hi_lo * C237;
        let t1 = hi_hi * C237;
        let mid_lo = t1 << 64;
        let mid_hi = t1 >> 64;
        let (s1, c1) = lo.overflowing_add(t0);
        let (s2, c2) = s1.overflowing_add(mid_lo);
        let carry = (c1 as u128) + (c2 as u128) + mid_hi;
        let (s3, c3) = s2.overflowing_add(carry * C237);
        let mut r = if c3 { s3.wrapping_add(C237) } else { s3 };
        if r >= P237 { r -= P237; }
        FpS(r)
    }

    #[inline(always)]
    pub fn mul(self, rhs: FpS) -> FpS {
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
    pub fn sqr(self) -> FpS {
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
    pub fn mul_u64(self, k: u64) -> FpS {
        let a0 = self.0 & MASK64;
        let a1 = self.0 >> 64;
        let ku = k as u128;
        let p0 = a0 * ku;
        let p1 = a1 * ku;
        let (lo, c) = p0.overflowing_add(p1 << 64);
        let hi = (p1 >> 64) + (c as u128);
        Self::reduce_wide(lo, hi)
    }

    #[inline(always)]
    fn sqr_n(mut self, n: u32) -> FpS {
        for _ in 0..n { self = self.sqr(); }
        self
    }

    /// Compute self^(2^120 - 1) in 119S + 8M.
    #[inline(always)]
    fn pow_2p120_m1(self) -> FpS {
        let x2 = self.sqr().mul(self);         // 2^2 - 1
        let x3 = x2.sqr().mul(self);           // 2^3 - 1
        let x6 = x3.sqr_n(3).mul(x3);          // 2^6 - 1
        let x12 = x6.sqr_n(6).mul(x6);         // 2^12 - 1
        let x15 = x12.sqr_n(3).mul(x3);        // 2^15 - 1
        let x30 = x15.sqr_n(15).mul(x15);      // 2^30 - 1
        let x60 = x30.sqr_n(30).mul(x30);      // 2^60 - 1
        x60.sqr_n(60).mul(x60)                 // 2^120 - 1
    }

    /// Fast addition-chain inversion: a^{P237 - 2} = a^{(2^120-1)*2^8 + 0x11} (127S + 10M).
    #[inline]
    pub fn inv(self) -> FpS {
        assert!(!self.is_zero(), "Zero inversion in FpS");
        let x120 = self.pow_2p120_m1();
        x120.sqr_n(4).mul(self).sqr_n(4).mul(self)
    }

    /// Fast addition-chain a^{(P237 - 3) / 4} = a^{((2^120-1)*16 + 1)*4} (125S + 9M).
    #[inline]
    pub fn pow_pm3_div4(self) -> FpS {
        let x120 = self.pow_2p120_m1();
        x120.sqr_n(4).mul(self).sqr_n(2)
    }

    /// Fast addition-chain a^{(P237 - 10) / 27} in F_p, exploiting the 36-bit repeating block 0x097b425ed.
    #[inline]
    pub fn pow_d1(self) -> FpS {
        // Compute x^0x097b425ed (32 active bits, MSB at bit 31)
        let mut blk = FpS::ONE;
        let b_pat: u64 = 0x097b425ed;
        for bit in (0..32).rev() {
            blk = blk.sqr();
            if (b_pat >> bit) & 1 == 1 {
                blk = blk.mul(self);
            }
        }
        // Repeat 36-bit block three times: ((B << 36) + B) << 36 + B
        let mut r = blk.sqr_n(36).mul(blk).sqr_n(36).mul(blk);
        // Bottom 20 bits: 0x097ab
        let tail: u32 = 0x097ab;
        for bit in (0..20).rev() {
            r = r.sqr();
            if (tail >> bit) & 1 == 1 {
                r = r.mul(self);
            }
        }
        r
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp2S {
    pub c0: FpS,
    pub c1: FpS,
}

impl Fp2S {
    pub const ZERO: Fp2S = Fp2S { c0: FpS::ZERO, c1: FpS::ZERO };
    pub const ONE: Fp2S = Fp2S { c0: FpS::ONE, c1: FpS::ZERO };

    #[inline(always)]
    pub const fn new(c0: FpS, c1: FpS) -> Self { Fp2S { c0, c1 } }
    #[inline(always)]
    pub const fn from_fp(c0: FpS) -> Self { Fp2S { c0, c1: FpS::ZERO } }
    #[inline(always)]
    pub fn is_zero(self) -> bool { self.c0.is_zero() && self.c1.is_zero() }
    #[inline(always)]
    pub fn add(self, rhs: Fp2S) -> Fp2S { Fp2S { c0: self.c0.add(rhs.c0), c1: self.c1.add(rhs.c1) } }
    #[inline(always)]
    pub fn sub(self, rhs: Fp2S) -> Fp2S { Fp2S { c0: self.c0.sub(rhs.c0), c1: self.c1.sub(rhs.c1) } }
    #[inline(always)]
    pub fn neg(self) -> Fp2S { Fp2S { c0: self.c0.neg(), c1: self.c1.neg() } }
    #[inline(always)]
    pub fn double(self) -> Fp2S { Fp2S { c0: self.c0.double(), c1: self.c1.double() } }
    #[inline(always)]
    pub fn scale_fp(self, k: FpS) -> Fp2S { Fp2S { c0: self.c0.mul(k), c1: self.c1.mul(k) } }
    #[inline(always)]
    pub fn mul(self, rhs: Fp2S) -> Fp2S {
        let a = self.c0.mul(rhs.c0);
        let b = self.c1.mul(rhs.c1);
        let c = self.c0.add(self.c1).mul(rhs.c0.add(rhs.c1));
        Fp2S { c0: a.sub(b), c1: c.sub(a).sub(b) }
    }
    #[inline(always)]
    pub fn sqr(self) -> Fp2S {
        let t0 = self.c0.add(self.c1);
        let t1 = self.c0.sub(self.c1);
        let t2 = self.c0.mul(self.c1).double();
        Fp2S { c0: t0.mul(t1), c1: t2 }
    }
    #[inline(always)]
    fn sqr_n(mut self, n: u32) -> Fp2S {
        for _ in 0..n { self = self.sqr(); }
        self
    }
    #[inline(always)]
    pub fn mul_i64(self, k: i64) -> Fp2S {
        if k >= 0 {
            let ku = k as u64;
            Fp2S { c0: self.c0.mul_u64(ku), c1: self.c1.mul_u64(ku) }
        } else {
            let ku = (-k) as u64;
            Fp2S { c0: self.c0.mul_u64(ku).neg(), c1: self.c1.mul_u64(ku).neg() }
        }
    }
    #[inline]
    pub fn inv(self) -> Fp2S {
        let norm = self.c0.sqr().add(self.c1.sqr());
        let inv_norm = norm.inv();
        Fp2S { c0: self.c0.mul(inv_norm), c1: self.c1.mul(inv_norm).neg() }
    }

    /// Ultra-fast inversion-free square root in F_{p^2} = F_p[i]/(i^2 + 1) for p = 2^128 - 237 (p == 3 mod 4).
    /// Cost: exactly 2 F_p exponentiations (pow_pm3_div4), ZERO inversions!
    #[inline]
    pub fn sqrt(self) -> Option<Fp2S> {
        if self.c1.is_zero() {
            if self.c0.is_zero() {
                return Some(Fp2S::ZERO);
            }
            let x = self.c0.mul(self.c0.pow_pm3_div4());
            if x.sqr() == self.c0 {
                return Some(Fp2S::new(x, FpS::ZERO));
            } else {
                // x^2 == -c0 => (x*i)^2 == -x^2 == c0
                return Some(Fp2S::new(FpS::ZERO, x));
            }
        }
        let norm = self.c0.sqr().add(self.c1.sqr());
        let r = norm.mul(norm.pow_pm3_div4());
        if r.sqr() != norm {
            return None;
        }
        let mut u = self.c0.add(r).mul(INV2_S);
        if u.is_zero() {
            u = self.c0.sub(r).mul(INV2_S);
        }
        let v = u.pow_pm3_div4();
        let x = u.mul(v);
        if x.sqr() == u {
            let y = self.c1.mul(INV2_S).mul(v);
            Some(Fp2S::new(x, y))
        } else {
            // x^2 == -u and x*v == -1 => (-c1/2 * v + x*i)^2 = c0 + c1*i
            let x2 = self.c1.neg().mul(INV2_S).mul(v);
            Some(Fp2S::new(x2, x))
        }
    }

    /// Fast addition-chain z^{(P237 + 2) / 3} in F_{p^2}: 0x55555555555555555555555555555507 (126S + 10M in F_{p^2}).
    #[inline]
    fn pow_d2(self) -> Fp2S {
        let b2 = self.sqr_n(2).mul(self);     // 0x5
        let b3 = b2.sqr_n(2).mul(self);       // 0x15
        let b6 = b3.sqr_n(6).mul(b3);         // 12 bits of 0101...
        let b12 = b6.sqr_n(12).mul(b6);       // 24 bits
        let b15 = b12.sqr_n(6).mul(b3);       // 30 bits
        let b30 = b15.sqr_n(30).mul(b15);     // 60 bits
        let b60 = b30.sqr_n(60).mul(b30);     // 120 bits = 0x555...55
        b60.sqr_n(6).mul(self).sqr().mul(self).sqr().mul(self)
    }

    /// Ultra-fast inversion-free cube root in F_{p^2} for p = 2^128 - 237 (v_3(p-1)=2, v_3(p+1)=0).
    /// Uses Frobenius factorization: (p^2 + 8)/27 = d1*(p+1) + d2 with d1=(p-10)/27, d2=(p+2)/3,
    /// so z^{(p^2+8)/27} = N(z)^d1 * z^d2, followed by a 3-way mu_9 subset lookup in F_p!
    /// Cost: 1 F_p exp (d1) + 1 F_{p^2} exp (d2), ZERO inversions, ZERO loops!
    #[inline]
    pub fn cbrt(self) -> Option<Fp2S> {
        if self.is_zero() {
            return Some(Fp2S::ZERO);
        }
        let norm = self.c0.sqr().add(self.c1.sqr());
        let nd1 = norm.pow_d1();
        let nd1_3 = nd1.sqr().mul(nd1);
        let zeta = nd1_3.mul(norm); // N(z)^{(p-1)/9} = z^{(p^2-1)/9} in mu_9 subset F_p
        let r0 = self.pow_d2().scale_fp(nd1);
        if zeta == FpS::ONE {
            Some(r0)
        } else if zeta == OMEGA_S {
            Some(r0.scale_fp(ETA_INV_S))
        } else if zeta == OMEGA2_S {
            Some(r0.scale_fp(ETA_S))
        } else {
            None
        }
    }
}

/// Closed-form T_2 : (a, b, t) -> (a', b', t_back) over F_{p^2} (256-bit PQC extension field).
/// Computes BOTH the codomain curve (a', b') AND the exact dual backtracking root t_back of R_5(t'; a', b') = 0
/// with ZERO extra inversions (only 4 Horner muls + 2 muls overhead over t2_step_ssp!).
#[inline]
pub fn t2_step_with_backtrack_ssp(a: Fp2S, b: Fp2S, t: Fp2S) -> Option<(Fp2S, Fp2S, Fp2S)> {
    let a2 = a.sqr();
    let ab = a.mul(b);
    let b2 = b.sqr();
    let a3 = a2.mul(a);
    let a2b = a2.mul(b);
    let ab2 = a.mul(b2);
    let b3 = b2.mul(b);
    let a4 = a2.sqr();
    let a3b = a3.mul(b);
    let a2b2 = a2.mul(b2);

    let h1_4 = a2.mul_i64(-60).add(ab.mul_i64(96)).add(b.mul_i64(64));
    let h1_3 = a2.mul_i64(120).add(ab.mul_i64(-352)).add(b2.mul_i64(128)).add(b.mul_i64(-96));
    let h1_2 = a3.mul_i64(1200).add(a2b.mul_i64(-2880)).add(ab.mul_i64(-896)).add(b2.mul_i64(-1024));
    let h1_1 = a4.mul_i64(2400).add(a3b.mul_i64(-17280)).add(a3.mul_i64(960)).add(a2b.mul_i64(-11520))
        .add(ab2.mul_i64(5120)).add(ab.mul_i64(-768)).add(b2.mul_i64(12288));
    let h1_0 = a4.mul_i64(38400).add(a3b.mul_i64(-26880)).add(a2b2.mul_i64(-27648)).add(a2b.mul_i64(-82432))
        .add(ab2.mul_i64(34816)).add(b3.mul_i64(16384)).add(b2.mul_i64(40960));

    let h3_4 = a2.mul_i64(90).add(a.mul_i64(-80)).add(b.mul_i64(-160));
    let h3_3 = a2.mul_i64(620).add(ab.mul_i64(-640)).add(b.mul_i64(320));
    let h3_2 = a3.mul_i64(-3600).add(a2.mul_i64(1960)).add(ab.mul_i64(8480)).add(b2.mul_i64(-640)).add(b.mul_i64(-800));
    let h3_1 = a4.mul_i64(-28800).add(a3.mul_i64(29200)).add(a2b.mul_i64(68480)).add(a2.mul_i64(-3200))
        .add(ab.mul_i64(-34560)).add(b2.mul_i64(-20480)).add(b.mul_i64(2560));
    let h3_0 = a4.mul_i64(-115200).add(a3b.mul_i64(46080)).add(a3.mul_i64(62720)).add(a2b.mul_i64(179840))
        .add(ab2.mul_i64(-20480)).add(ab.mul_i64(-51200)).add(b2.mul_i64(-92160));

    let h5_4 = a.mul_i64(54).add(Fp2S::from_fp(FpS::new(16)));
    let h5_3 = a.mul_i64(-268).add(b.mul_i64(128));
    let h5_2 = a2.mul_i64(-3000).add(ab.mul_i64(672)).add(a.mul_i64(64)).add(b.mul_i64(-256));
    let h5_1 = a3.mul_i64(-17280).add(a2.mul_i64(240)).add(ab.mul_i64(6848)).add(b2.mul_i64(768)).add(b.mul_i64(3264));
    let h5_0 = a2b.mul_i64(-27648).add(a2.mul_i64(-17152)).add(ab.mul_i64(10624)).add(b2.mul_i64(16384)).add(b.mul_i64(13312));

    let h6_4 = Fp2S::from_fp(FpS::new(9)).sub(a.mul_i64(9));
    let h6_3 = a.mul_i64(8).add(b.mul_i64(8)).sub(Fp2S::from_fp(FpS::new(16)));
    let h6_2 = a2.mul_i64(360).add(a.mul_i64(-216)).add(b.mul_i64(-144));
    let h6_1 = a3.mul_i64(2880).add(a2.mul_i64(-800)).add(ab.mul_i64(-3680)).add(a.mul_i64(-128)).add(b.mul_i64(1728));
    let h6_0 = a3.mul_i64(11520).add(a2b.mul_i64(-4608)).add(a2.mul_i64(-6912)).add(ab.mul_i64(-4864)).add(b2.mul_i64(-256)).add(b.mul_i64(5120));

    // Exact dual backtracking numerator n_back(a, b, t) = N_back / 16 (19 terms, reusing a2..a2b!)
    let nb_4 = a.mul_i64(-4).sub(b);
    let nb_3 = nb_4.double().neg();
    let nb_2 = a2.mul_i64(80).add(ab.mul_i64(104)).sub(b.mul_i64(4));
    let nb_1 = a3.mul_i64(1140).add(a2b.mul_i64(432)).add(a2.mul_i64(-132)).add(ab.mul_i64(-888))
        .add(b2.mul_i64(-128)).add(b.mul_i64(16));
    let nb_0 = a3.mul_i64(960).add(a2b.mul_i64(1920)).add(a2.mul_i64(320)).add(ab.mul_i64(-1024))
        .add(b2.mul_i64(-1600)).add(b.mul_i64(-256));

    let h1 = h1_4.mul(t).add(h1_3).mul(t).add(h1_2).mul(t).add(h1_1).mul(t).add(h1_0);
    let h3 = h3_4.mul(t).add(h3_3).mul(t).add(h3_2).mul(t).add(h3_1).mul(t).add(h3_0);
    let h5 = h5_4.mul(t).add(h5_3).mul(t).add(h5_2).mul(t).add(h5_1).mul(t).add(h5_0);
    let h6 = h6_4.mul(t).add(h6_3).mul(t).add(h6_2).mul(t).add(h6_1).mul(t).add(h6_0);
    let nb = nb_4.mul(t).add(nb_3).mul(t).add(nb_2).mul(t).add(nb_1).mul(t).add(nb_0);

    if h5.is_zero() || h6.is_zero() { return None; }
    let inv_5h5 = h5.mul_i64(5).inv();
    let inv_h5 = inv_5h5.mul_i64(5);
    let r = h6.mul(inv_h5);
    let r2 = r.sqr();
    let r4 = r2.sqr();
    let a_prime = h3.mul(r2).mul(inv_5h5).mul_i64(-32);
    let b_prime = h1.mul(r4).mul(inv_h5).mul_i64(256);
    let t_back = r.mul(inv_h5).mul(nb).mul_i64(256);
    Some((a_prime, b_prime, t_back))
}

#[inline]
pub fn t2_step_ssp(a: Fp2S, b: Fp2S, t: Fp2S) -> Option<(Fp2S, Fp2S)> {
    t2_step_with_backtrack_ssp(a, b, t).map(|(ap, bp, _)| (ap, bp))
}

#[inline]
pub fn r5_eval_coeffs_ssp(c: &[Fp2S; 6], t: Fp2S) -> Fp2S {
    // c[5] = 1, c[4] = 0
    t.sqr().add(c[3]).mul(t).add(c[2]).mul(t).add(c[1]).mul(t).add(c[0])
}

/// Ferrari's closed-form quartic solver over F_{p^2} for monic Q_4(t) = t^4 + b3*t^3 + b2*t^2 + b1*t + b0 = 0
/// whose 4 roots all lie in F_{p^2}.
/// Handles biquadratic (Q = 0), p_c = 0, and Delta_3 = 0 edge cases cleanly!
#[inline]
pub fn ferrari_solve_quartic_ssp(b3: Fp2S, b2: Fp2S, b1: Fp2S, b0: Fp2S) -> Option<[Fp2S; 4]> {
    // 1. Depress: t = y - s, s = b3 / 4  =>  y^4 + P*y^2 + Q*y + R = 0
    let s = b3.scale_fp(INV4_S);
    let s2 = s.sqr();
    let p_q = b2.sub(s2.mul_i64(6));
    let q_q = b1.add(s.mul(s2.mul_i64(8).sub(b2.double())));
    let r_q = b0.add(s.mul(b1.neg().add(s.mul(b2.sub(s2.mul_i64(3))))));

    // 2. Biquadratic edge case: Q == 0 => y^4 + P*y^2 + R = 0
    if q_q.is_zero() {
        let disc = p_q.sqr().sub(r_q.mul_i64(4));
        let d = disc.sqrt()?;
        let w1 = p_q.neg().add(d).scale_fp(INV2_S);
        let w2 = p_q.neg().sub(d).scale_fp(INV2_S);
        let r1 = w1.sqrt()?;
        let r2 = w2.sqrt()?;
        return Some([
            r1.sub(s),
            r1.neg().sub(s),
            r2.sub(s),
            r2.neg().sub(s),
        ]);
    }

    // 3. Resolvent cubic: u^3 + 2P*u^2 + (P^2 - 4R)*u - Q^2 = 0
    //    Depress via u = z - (2/3)*P  =>  z^3 + p_c*z + q_c = 0:
    //      p_c = -(1/3)*P^2 - 4*R
    //      q_c = -(2/27)*P^3 + (8/3)*P*R - Q^2
    let p2 = p_q.sqr();
    let p3 = p2.mul(p_q);
    let p_c = p2.scale_fp(INV3_S).neg().sub(r_q.mul_i64(4));
    let q_c = p3.mul_i64(-2).scale_fp(INV27_S)
        .add(p_q.mul(r_q).mul_i64(8).scale_fp(INV3_S))
        .sub(q_q.sqr());

    let z_root = if p_c.is_zero() {
        q_c.neg().cbrt()?
    } else {
        // Cardano: Delta = (q_c/2)^2 + (p_c/3)^3
        let half_q = q_c.scale_fp(INV2_S);
        let third_p = p_c.scale_fp(INV3_S);
        let delta = half_q.sqr().add(third_p.sqr().mul(third_p));
        let sq_delta = delta.sqrt()?;
        let mut s_val = half_q.neg().add(sq_delta);
        if s_val.is_zero() {
            s_val = half_q.neg().sub(sq_delta);
        }
        let v = s_val.cbrt()?;
        let w = third_p.neg().mul(v.inv());
        v.add(w)
    };

    let u = z_root.sub(p_q.double().scale_fp(INV3_S));
    if u.is_zero() {
        return None;
    }

    // 4. Factor depressed quartic using alpha = sqrt(u):
    //    (y^2 + alpha*y + beta)(y^2 - alpha*y + gamma) = 0
    //    D1 = alpha^2 - 4*beta = -2P - u + 2*Q/alpha
    //    D2 = alpha^2 - 4*gamma = -2P - u - 2*Q/alpha
    let alpha = u.sqrt()?;
    let two_q_div_alpha = q_q.double().mul(alpha.inv());
    let base = p_q.double().neg().sub(u);
    let d1 = base.add(two_q_div_alpha).sqrt()?;
    let d2 = base.sub(two_q_div_alpha).sqrt()?;

    let y1 = alpha.neg().add(d1).scale_fp(INV2_S);
    let y2 = alpha.neg().sub(d1).scale_fp(INV2_S);
    let y3 = alpha.add(d2).scale_fp(INV2_S);
    let y4 = alpha.sub(d2).scale_fp(INV2_S);

    Some([y1.sub(s), y2.sub(s), y3.sub(s), y4.sub(s)])
}

/// Deflate R_5(t) = t^5 + c3*t^3 + c2*t^2 + c1*t + c0 by the known backtracking root t_back (4 muls!)
/// and solve the remaining quartic Q_4(t) = 0 in closed form via Ferrari's formula!
#[inline]
pub fn ferrari_quartic_roots_ssp(r5: &[Fp2S; 6], t_back: Fp2S) -> Option<[Fp2S; 4]> {
    let b3 = t_back;
    let b2 = r5[3].add(t_back.mul(b3));
    let b1 = r5[2].add(t_back.mul(b2));
    let b0 = r5[1].add(t_back.mul(b1));
    ferrari_solve_quartic_ssp(b3, b2, b1, b0)
}

/// Full 2-bit non-backtracking PQC superspecial hash step on G_2(H_5^ssp, p) over F_{p^2}:
///   (a, b, t_back, 2-bit branch) -> (a', b', t_back')
#[inline]
pub fn ferrari_hash_step_ssp(
    a: Fp2S,
    b: Fp2S,
    t_back: Fp2S,
    branch_2bit: usize,
) -> Option<(Fp2S, Fp2S, Fp2S)> {
    let r5 = r5_coeffs_ssp(a, b);
    let mut roots = ferrari_quartic_roots_ssp(&r5, t_back)?;
    // Canonical 4-element sorting network by (c0.0, c1.0)
    let key = |x: Fp2S| (x.c0.0, x.c1.0);
    if key(roots[0]) > key(roots[1]) { roots.swap(0, 1); }
    if key(roots[2]) > key(roots[3]) { roots.swap(2, 3); }
    if key(roots[0]) > key(roots[2]) { roots.swap(0, 2); }
    if key(roots[1]) > key(roots[3]) { roots.swap(1, 3); }
    if key(roots[1]) > key(roots[2]) { roots.swap(1, 2); }
    t2_step_with_backtrack_ssp(a, b, roots[branch_2bit & 3])
}

pub fn r5_coeffs_ssp(a: Fp2S, b: Fp2S) -> [Fp2S; 6] {
    let a2 = a.sqr();
    let ab = a.mul(b);
    let b2 = b.sqr();
    let c0 = a2.mul_i64(10).sub(ab.mul_i64(5)).add(b2.mul_i64(4)).sub(b.mul_i64(8)).mul_i64(-128);
    let c1 = a2.mul_i64(11).add(ab.mul_i64(4)).sub(b.mul_i64(12)).mul_i64(-80);
    let c2 = a2.double().sub(b).mul_i64(-160);
    let c3 = a.mul_i64(-40);
    [c0, c1, c2, c3, Fp2S::ZERO, Fp2S::ONE]
}

pub fn tau_mod_ssp(a: Fp2S, b: Fp2S) -> Option<(Fp2S, Fp2S)> {
    let f0 = a.sqr().mul_i64(5).sub(b.mul_i64(4));
    if b.is_zero() || f0.is_zero() { return None; }
    let ib = b.inv();
    let r = f0.mul(ib);
    let r2 = r.sqr();
    let r4 = r2.sqr();
    Some((a.mul(r2).mul(ib), r4.mul(ib)))
}

pub fn same_h5_ssp(a1: Fp2S, b1: Fp2S, a2: Fp2S, b2: Fp2S) -> bool {
    if a1 == a2 && b1 == b2 { return true; }
    if let Some((ta, tb)) = tau_mod_ssp(a2, b2) { return a1 == ta && b1 == tb; }
    false
}

fn poly_trim(p: &mut Vec<Fp2S>) {
    while let Some(last) = p.last() {
        if last.is_zero() { p.pop(); } else { break; }
    }
}
fn poly_mul(a: &[Fp2S], b: &[Fp2S]) -> Vec<Fp2S> {
    if a.is_empty() || b.is_empty() { return vec![]; }
    let mut out = vec![Fp2S::ZERO; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        if x.is_zero() { continue; }
        for (j, &y) in b.iter().enumerate() { out[i + j] = out[i + j].add(x.mul(y)); }
    }
    poly_trim(&mut out);
    out
}
fn poly_rem(a: &[Fp2S], b: &[Fp2S]) -> Vec<Fp2S> {
    let mut r = a.to_vec();
    poly_trim(&mut r);
    let db = b.len() - 1;
    let inv_b = b[db].inv();
    while r.len() > db {
        let sh = r.len() - 1 - db;
        let fac = r[sh + db].mul(inv_b);
        for i in 0..=db { r[sh + i] = r[sh + i].sub(fac.mul(b[i])); }
        poly_trim(&mut r);
    }
    r
}
fn poly_gcd(mut a: Vec<Fp2S>, mut b: Vec<Fp2S>) -> Vec<Fp2S> {
    poly_trim(&mut a); poly_trim(&mut b);
    while !b.is_empty() { let r = poly_rem(&a, &b); a = b; b = r; }
    if let Some(&lead) = a.last() {
        let inv = lead.inv();
        for x in &mut a { *x = x.mul(inv); }
    }
    a
}
fn poly_powmod_u256(base: &[Fp2S], exp_hi: u128, exp_lo: u128, modp: &[Fp2S]) -> Vec<Fp2S> {
    let mut res = vec![Fp2S::ONE];
    let mut b = poly_rem(base, modp);
    for &word in &[exp_lo, exp_hi] {
        for bit in 0..128 {
            if (word >> bit) & 1 == 1 { res = poly_rem(&poly_mul(&res, &b), modp); }
            b = poly_rem(&poly_mul(&b, &b), modp);
        }
    }
    res
}

pub fn find_roots_ssp(f: &[Fp2S]) -> Vec<Fp2S> {
    // q = (2^128 - 237)^2 = (2^128 - 474)*2^128 + 237^2
    let q_hi: u128 = u128::MAX - 473;
    let q_lo: u128 = 237u128 * 237u128;
    let qm1_half_lo: u128 = ((q_lo - 1) >> 1) | ((q_hi & 1) << 127);
    let qm1_half_hi: u128 = q_hi >> 1;

    let mut xq = poly_powmod_u256(&[Fp2S::ZERO, Fp2S::ONE], q_hi, q_lo, f);
    if xq.len() < 2 { xq.resize(2, Fp2S::ZERO); }
    xq[1] = xq[1].sub(Fp2S::ONE);
    let g = poly_gcd(f.to_vec(), xq);

    let mut roots = Vec::new();
    let mut stack = vec![g];
    let mut seed: u64 = 1;
    while let Some(h) = stack.pop() {
        let dh = h.len().saturating_sub(1);
        if dh == 0 { continue; }
        if dh == 1 { roots.push(h[0].neg().mul(h[1].inv())); continue; }
        loop {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let c = Fp2S::new(FpS::new(seed as u128), FpS::new((seed >> 32) as u128));
            let mut pw = poly_powmod_u256(&[c, Fp2S::ONE], qm1_half_hi, qm1_half_lo, &h);
            if pw.is_empty() { pw.push(Fp2S::ZERO); }
            pw[0] = pw[0].sub(Fp2S::ONE);
            let d = poly_gcd(h.clone(), pw);
            let dd = d.len().saturating_sub(1);
            if dd > 0 && dd < dh {
                let mut rem = h.clone();
                let mut quo = vec![Fp2S::ZERO; dh - dd + 1];
                let inv_d = d[dd].inv();
                for sh in (0..=(dh - dd)).rev() {
                    if rem.len() > sh + dd {
                        let fac = rem[sh + dd].mul(inv_d);
                        quo[sh] = fac;
                        for i in 0..=dd { rem[sh + i] = rem[sh + i].sub(fac.mul(d[i])); }
                        poly_trim(&mut rem);
                    }
                }
                poly_trim(&mut quo);
                stack.push(d);
                stack.push(quo);
                break;
            }
        }
    }
    roots
}
