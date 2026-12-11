/// Fast 128-bit prime field F_p (p = 2^128 - 237) and quadratic extension F_{p^2} = F_p[i]/(i^2 + 1)
/// with inversion-free sqrt, Frobenius-factored cbrt, and Ferrari's closed-form quartic solver.

pub const C237: u128 = 237;
pub const P237: u128 = u128::MAX - (C237 - 1);
const MASK64: u128 = 0xffff_ffff_ffff_ffff;

pub const INV2_S: FpS = FpS(170141183460469231731687303715884105610);
pub const INV3_S: FpS = FpS(226854911280625642308916404954512140813);
pub const INV4_S: FpS = FpS(85070591730234615865843651857942052805);
pub const INV27_S: FpS = FpS(100824405013611396581740624424227618139);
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

    #[inline(always)]
    fn pow_2p120_m1(self) -> FpS {
        let x2 = self.sqr().mul(self);
        let x3 = x2.sqr().mul(self);
        let x6 = x3.sqr_n(3).mul(x3);
        let x12 = x6.sqr_n(6).mul(x6);
        let x15 = x12.sqr_n(3).mul(x3);
        let x30 = x15.sqr_n(15).mul(x15);
        let x60 = x30.sqr_n(30).mul(x30);
        x60.sqr_n(60).mul(x60)
    }

    #[inline]
    pub fn inv(self) -> FpS {
        assert!(!self.is_zero(), "Zero inversion in FpS");
        let x120 = self.pow_2p120_m1();
        x120.sqr_n(4).mul(self).sqr_n(4).mul(self)
    }

    #[inline]
    pub fn pow_pm3_div4(self) -> FpS {
        let x120 = self.pow_2p120_m1();
        x120.sqr_n(4).mul(self).sqr_n(2)
    }

    #[inline]
    pub fn pow_d1(self) -> FpS {
        let mut blk = FpS::ONE;
        let b_pat: u64 = 0x097b425ed;
        for bit in (0..32).rev() {
            blk = blk.sqr();
            if (b_pat >> bit) & 1 == 1 {
                blk = blk.mul(self);
            }
        }
        let mut r = blk.sqr_n(36).mul(blk).sqr_n(36).mul(blk);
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
    pub const fn from_u64(x: u64) -> Self { Fp2S { c0: FpS(x as u128), c1: FpS::ZERO } }
    #[inline(always)]
    pub fn from_i64(x: i64) -> Self {
        if x >= 0 { Self::from_u64(x as u64) } else { Self::from_u64((-x) as u64).neg() }
    }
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
    pub fn mul4(self) -> Fp2S { self.double().double() }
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
    #[inline]
    pub fn sqrt(self) -> Option<Fp2S> {
        if self.c1.is_zero() {
            if self.c0.is_zero() { return Some(Fp2S::ZERO); }
            let x = self.c0.mul(self.c0.pow_pm3_div4());
            if x.sqr() == self.c0 { return Some(Fp2S::new(x, FpS::ZERO)); }
            else { return Some(Fp2S::new(FpS::ZERO, x)); }
        }
        let norm = self.c0.sqr().add(self.c1.sqr());
        let r = norm.mul(norm.pow_pm3_div4());
        if r.sqr() != norm { return None; }
        let mut u = self.c0.add(r).mul(INV2_S);
        if u.is_zero() { u = self.c0.sub(r).mul(INV2_S); }
        let v = u.pow_pm3_div4();
        let x = u.mul(v);
        if x.sqr() == u {
            let y = self.c1.mul(INV2_S).mul(v);
            Some(Fp2S::new(x, y))
        } else {
            let x2 = self.c1.neg().mul(INV2_S).mul(v);
            Some(Fp2S::new(x2, x))
        }
    }
    #[inline]
    fn pow_d2(self) -> Fp2S {
        let b2 = self.sqr_n(2).mul(self);
        let b3 = b2.sqr_n(2).mul(self);
        let b6 = b3.sqr_n(6).mul(b3);
        let b12 = b6.sqr_n(12).mul(b6);
        let b15 = b12.sqr_n(6).mul(b3);
        let b30 = b15.sqr_n(30).mul(b15);
        let b60 = b30.sqr_n(60).mul(b30);
        b60.sqr_n(6).mul(self).sqr().mul(self).sqr().mul(self)
    }
    #[inline]
    pub fn cbrt(self) -> Option<Fp2S> {
        if self.is_zero() { return Some(Fp2S::ZERO); }
        let norm = self.c0.sqr().add(self.c1.sqr());
        let nd1 = norm.pow_d1();
        let nd1_3 = nd1.sqr().mul(nd1);
        let zeta = nd1_3.mul(norm);
        let r0 = self.pow_d2().scale_fp(nd1);
        if zeta == FpS::ONE { Some(r0) }
        else if zeta == OMEGA_S { Some(r0.scale_fp(ETA_INV_S)) }
        else if zeta == OMEGA2_S { Some(r0.scale_fp(ETA_S)) }
        else { None }
    }
}

#[inline]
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

#[inline]
pub fn ferrari_solve_quartic_ssp(b3: Fp2S, b2: Fp2S, b1: Fp2S, b0: Fp2S) -> Option<[Fp2S; 4]> {
    let s = b3.scale_fp(INV4_S);
    let s2 = s.sqr();
    let p_q = b2.sub(s2.mul_i64(6));
    let q_q = b1.add(s.mul(s2.mul_i64(8).sub(b2.double())));
    let r_q = b0.add(s.mul(b1.neg().add(s.mul(b2.sub(s2.mul_i64(3))))));

    if q_q.is_zero() {
        let disc = p_q.sqr().sub(r_q.mul_i64(4));
        let d = disc.sqrt()?;
        let w1 = p_q.neg().add(d).scale_fp(INV2_S);
        let w2 = p_q.neg().sub(d).scale_fp(INV2_S);
        let r1 = w1.sqrt()?;
        let r2 = w2.sqrt()?;
        return Some([r1.sub(s), r1.neg().sub(s), r2.sub(s), r2.neg().sub(s)]);
    }

    let p2 = p_q.sqr();
    let p3 = p2.mul(p_q);
    let p_c = p2.scale_fp(INV3_S).neg().sub(r_q.mul_i64(4));
    let q_c = p3.mul_i64(-2).scale_fp(INV27_S)
        .add(p_q.mul(r_q).mul_i64(8).scale_fp(INV3_S))
        .sub(q_q.sqr());

    let z_root = if p_c.is_zero() {
        q_c.neg().cbrt()?
    } else {
        let half_q = q_c.scale_fp(INV2_S);
        let third_p = p_c.scale_fp(INV3_S);
        let delta = half_q.sqr().add(third_p.sqr().mul(third_p));
        let sq_delta = delta.sqrt()?;
        let mut s_val = half_q.neg().add(sq_delta);
        if s_val.is_zero() { s_val = half_q.neg().sub(sq_delta); }
        let v = s_val.cbrt()?;
        let w = third_p.neg().mul(v.inv());
        v.add(w)
    };

    let u = z_root.sub(p_q.double().scale_fp(INV3_S));
    if u.is_zero() { return None; }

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

#[inline]
pub fn ferrari_sorted_branches_ssp(a: Fp2S, b: Fp2S, t_back: Fp2S) -> Option<[Fp2S; 4]> {
    let r5 = r5_coeffs_ssp(a, b);
    let b3 = t_back;
    let b2 = r5[3].add(t_back.mul(b3));
    let b1 = r5[2].add(t_back.mul(b2));
    let b0 = r5[1].add(t_back.mul(b1));
    let mut roots = ferrari_solve_quartic_ssp(b3, b2, b1, b0)?;
    let key = |x: Fp2S| (x.c0.0, x.c1.0);
    if key(roots[0]) > key(roots[1]) { roots.swap(0, 1); }
    if key(roots[2]) > key(roots[3]) { roots.swap(2, 3); }
    if key(roots[0]) > key(roots[2]) { roots.swap(0, 2); }
    if key(roots[1]) > key(roots[3]) { roots.swap(1, 3); }
    if key(roots[1]) > key(roots[2]) { roots.swap(1, 2); }
    Some(roots)
}
