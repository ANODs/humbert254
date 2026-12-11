use crate::fp128::Fp;
use crate::kummer::{KPoint, KummerCurve, NormInv4};

/// Fast F_{p^2} = F_p[i] / (i^2 + 1) for Crandall prime p = 2^128 - 1305 (p == 3 mod 4).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp2 {
    pub c0: Fp,
    pub c1: Fp,
}

impl Fp2 {
    pub const ZERO: Fp2 = Fp2 { c0: Fp::ZERO, c1: Fp::ZERO };
    pub const ONE: Fp2 = Fp2 { c0: Fp::ONE, c1: Fp::ZERO };

    #[inline(always)]
    pub const fn new(c0: Fp, c1: Fp) -> Self {
        Fp2 { c0, c1 }
    }

    #[inline(always)]
    pub const fn from_fp(c0: Fp) -> Self {
        Fp2 { c0, c1: Fp::ZERO }
    }

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        self.c0.is_zero() && self.c1.is_zero()
    }

    #[inline(always)]
    pub fn add(self, rhs: Fp2) -> Fp2 {
        Fp2 { c0: self.c0.add(rhs.c0), c1: self.c1.add(rhs.c1) }
    }

    #[inline(always)]
    pub fn sub(self, rhs: Fp2) -> Fp2 {
        Fp2 { c0: self.c0.sub(rhs.c0), c1: self.c1.sub(rhs.c1) }
    }

    #[inline(always)]
    pub fn neg(self) -> Fp2 {
        Fp2 { c0: self.c0.neg(), c1: self.c1.neg() }
    }

    #[inline(always)]
    pub fn double(self) -> Fp2 {
        Fp2 { c0: self.c0.double(), c1: self.c1.double() }
    }

    /// Karatsuba multiplication in F_{p^2} (i^2 = -1): 3M!
    #[inline(always)]
    pub fn mul(self, rhs: Fp2) -> Fp2 {
        let a = self.c0.mul(rhs.c0);
        let b = self.c1.mul(rhs.c1);
        let c = self.c0.add(self.c1).mul(rhs.c0.add(rhs.c1));
        Fp2 {
            c0: a.sub(b),
            c1: c.sub(a).sub(b),
        }
    }

    /// Fast squaring in F_{p^2} (i^2 = -1): 2M!
    #[inline(always)]
    pub fn sqr(self) -> Fp2 {
        let t0 = self.c0.add(self.c1);
        let t1 = self.c0.sub(self.c1);
        let t2 = self.c0.mul(self.c1).double();
        Fp2 {
            c0: t0.mul(t1),
            c1: t2,
        }
    }

    #[inline(always)]
    pub fn mul_i64(self, k: i64) -> Fp2 {
        if k >= 0 {
            let ku = k as u64;
            Fp2 { c0: self.c0.mul_u64(ku), c1: self.c1.mul_u64(ku) }
        } else {
            let ku = (-k) as u64;
            Fp2 { c0: self.c0.mul_u64(ku).neg(), c1: self.c1.mul_u64(ku).neg() }
        }
    }

    #[inline(always)]
    pub fn scale_fp(self, k: Fp) -> Fp2 {
        Fp2 { c0: self.c0.mul(k), c1: self.c1.mul(k) }
    }

    #[inline]
    pub fn inv(self) -> Fp2 {
        let norm = self.c0.sqr().add(self.c1.sqr());
        let inv_norm = norm.inv();
        Fp2 {
            c0: self.c0.mul(inv_norm),
            c1: self.c1.mul(inv_norm).neg(),
        }
    }
}

/// ============================================================================
/// 1. Explicit (5,5)-Isogeny psi_5 = sqrt(5) = 2*phi + 1 on K_can / K_{E,T}
///    Factored evaluation: psi_5(P) = DADD(phi^{-1}(P), phi(P), P)
/// ============================================================================

/// Evaluate the (5,5)-isogeny psi_5(P) = sqrt(5)(P) on K_can given pre-normalized diff `p_inv`.
/// ZERO field inversions! Shares all monomials between phi(P) and phi^{-1}(P).
#[inline]
pub fn psi5_kcan_with_inv(curve: &KummerCurve, p_can: KPoint, p_inv: &NormInv4) -> KPoint {
    let p_cf = curve.can_to_cf(p_can);
    let (q_cf, r_cf) = curve.phi_and_inv_cf(p_cf);
    let q_can = curve.cf_to_can(q_cf);
    let r_can = curve.cf_to_can(r_cf);
    // R - Q = (phi + 1)P - phi(P) = P, so R + Q = (2*phi + 1)P = sqrt(5)(P) = psi_5(P)!
    curve.dadd(r_can, q_can, p_inv)
}

/// Standalone (5,5)-isogeny psi_5(P) = sqrt(5)(P) from an arbitrary projective point P on K_can.
#[inline]
pub fn psi5_kcan_standalone(curve: &KummerCurve, p_can: KPoint) -> KPoint {
    let p_inv = NormInv4::from_point(p_can);
    psi5_kcan_with_inv(curve, p_can, &p_inv)
}

/// ============================================================================
/// 2. Closed-Form 5-Regular Hilbert Hecke (2,2)-Isogeny T_2 : (a, b, t) -> (a', b')
///    on H_5 (valid for ALL curves X_{a,b}, even irreducible F_Z, NO sextic factoring!).
///    Exact cost: 29M + 5S + 1I (+ tiny-integer scalings).
/// ============================================================================

/// Evaluate the depressed 11-term quintic resolvent R_5(t; a, b) over F_p.
#[inline]
pub fn r5_eval_fp(a: Fp, b: Fp, t: Fp) -> Fp {
    let a2 = a.sqr();
    let ab = a.mul(b);
    let b2 = b.sqr();
    let c3 = a.mul_u64(40).neg();
    let c2 = a2.double().sub(b).mul_u64(160).neg();
    let c1 = a2.mul_u64(11).add(ab.mul4()).sub(b.mul_u64(12)).mul_u64(80).neg();
    let c0 = a2.mul_u64(10).sub(ab.mul_u64(5)).add(b2.mul4()).sub(b.mul_u64(8)).mul_u64(128).neg();
    // Horner: (((t^2 + c3)*t + c2)*t + c1)*t + c0
    let t2 = t.sqr();
    t2.add(c3).mul(t).add(c2).mul(t).add(c1).mul(t).add(c0)
}

/// Closed-form T_2 : (a, b, t) -> (a', b') over F_p (for R_5(t; a, b) = 0).
/// Uses (16/5) * H_j(t) (exact integer coefficients) to minimize small-constant sizes.
#[inline]
pub fn t2_step_fp(a: Fp, b: Fp, t: Fp) -> Option<(Fp, Fp)> {
    // 10 monomials in (a, b): 7M + 3S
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

    let sc = |x: Fp, k: i64| -> Fp {
        if k >= 0 { x.mul_u64(k as u64) } else { x.mul_u64((-k) as u64).neg() }
    };

    // h1 = (16/5) * H1(t)
    let h1_4 = sc(a2, -60).add(sc(ab, 96)).add(sc(b, 64));
    let h1_3 = sc(a2, 120).add(sc(ab, -352)).add(sc(b2, 128)).add(sc(b, -96));
    let h1_2 = sc(a3, 1200).add(sc(a2b, -2880)).add(sc(ab, -896)).add(sc(b2, -1024));
    let h1_1 = sc(a4, 2400).add(sc(a3b, -17280)).add(sc(a3, 960)).add(sc(a2b, -11520))
        .add(sc(ab2, 5120)).add(sc(ab, -768)).add(sc(b2, 12288));
    let h1_0 = sc(a4, 38400).add(sc(a3b, -26880)).add(sc(a2b2, -27648)).add(sc(a2b, -82432))
        .add(sc(ab2, 34816)).add(sc(b3, 16384)).add(sc(b2, 40960));

    // h3 = (16/5) * H3(t)
    let h3_4 = sc(a2, 90).add(sc(a, -80)).add(sc(b, -160));
    let h3_3 = sc(a2, 620).add(sc(ab, -640)).add(sc(b, 320));
    let h3_2 = sc(a3, -3600).add(sc(a2, 1960)).add(sc(ab, 8480)).add(sc(b2, -640)).add(sc(b, -800));
    let h3_1 = sc(a4, -28800).add(sc(a3, 29200)).add(sc(a2b, 68480)).add(sc(a2, -3200))
        .add(sc(ab, -34560)).add(sc(b2, -20480)).add(sc(b, 2560));
    let h3_0 = sc(a4, -115200).add(sc(a3b, 46080)).add(sc(a3, 62720)).add(sc(a2b, 179840))
        .add(sc(ab2, -20480)).add(sc(ab, -51200)).add(sc(b2, -92160));

    // h5 = (16/5) * H5(t)
    let h5_4 = sc(a, 54).add(Fp::new(16));
    let h5_3 = sc(a, -268).add(sc(b, 128));
    let h5_2 = sc(a2, -3000).add(sc(ab, 672)).add(sc(a, 64)).add(sc(b, -256));
    let h5_1 = sc(a3, -17280).add(sc(a2, 240)).add(sc(ab, 6848)).add(sc(b2, 768)).add(sc(b, 3264));
    let h5_0 = sc(a2b, -27648).add(sc(a2, -17152)).add(sc(ab, 10624)).add(sc(b2, 16384)).add(sc(b, 13312));

    // h6 = (16/5) * H6(t)
    let h6_4 = Fp::new(9).sub(sc(a, 9));
    let h6_3 = sc(a, 8).add(sc(b, 8)).sub(Fp::new(16));
    let h6_2 = sc(a2, 360).add(sc(a, -216)).add(sc(b, -144));
    let h6_1 = sc(a3, 2880).add(sc(a2, -800)).add(sc(ab, -3680)).add(sc(a, -128)).add(sc(b, 1728));
    let h6_0 = sc(a3, 11520).add(sc(a2b, -4608)).add(sc(a2, -6912)).add(sc(ab, -4864)).add(sc(b2, -256)).add(sc(b, 5120));

    // 4 Horner evaluations in t: 16M
    let h1 = h1_4.mul(t).add(h1_3).mul(t).add(h1_2).mul(t).add(h1_1).mul(t).add(h1_0);
    let h3 = h3_4.mul(t).add(h3_3).mul(t).add(h3_2).mul(t).add(h3_1).mul(t).add(h3_0);
    let h5 = h5_4.mul(t).add(h5_3).mul(t).add(h5_2).mul(t).add(h5_1).mul(t).add(h5_0);
    let h6 = h6_4.mul(t).add(h6_3).mul(t).add(h6_2).mul(t).add(h6_1).mul(t).add(h6_0);

    if h5.is_zero() || h6.is_zero() {
        return None;
    }
    // a' = -32 * h3 * h6^2 / (5 * h5^3), b' = 256 * h1 * h6^4 / h5^5
    // Notice (16/5) common scale cancels completely since num/den have equal homogeneous degree!
    let inv_5h5 = h5.mul_u64(5).inv();
    let inv_h5 = inv_5h5.mul_u64(5);
    let r = h6.mul(inv_h5);           // h6 / h5
    let r2 = r.sqr();                 // h6^2 / h5^2
    let r4 = r2.sqr();                // h6^4 / h5^4
    let a_prime = h3.mul(r2).mul(inv_5h5).mul_u64(32).neg();
    let b_prime = h1.mul(r4).mul(inv_h5).mul_u64(256);
    Some((a_prime, b_prime))
}

/// Closed-form T_2 : (a, b, t) -> (a', b') over F_{p^2} (256-bit PQC extension field!).
#[inline]
pub fn t2_step_fp2(a: Fp2, b: Fp2, t: Fp2) -> Option<(Fp2, Fp2)> {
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

    let h5_4 = a.mul_i64(54).add(Fp2::from_fp(Fp::new(16)));
    let h5_3 = a.mul_i64(-268).add(b.mul_i64(128));
    let h5_2 = a2.mul_i64(-3000).add(ab.mul_i64(672)).add(a.mul_i64(64)).add(b.mul_i64(-256));
    let h5_1 = a3.mul_i64(-17280).add(a2.mul_i64(240)).add(ab.mul_i64(6848)).add(b2.mul_i64(768)).add(b.mul_i64(3264));
    let h5_0 = a2b.mul_i64(-27648).add(a2.mul_i64(-17152)).add(ab.mul_i64(10624)).add(b2.mul_i64(16384)).add(b.mul_i64(13312));

    let h6_4 = Fp2::from_fp(Fp::new(9)).sub(a.mul_i64(9));
    let h6_3 = a.mul_i64(8).add(b.mul_i64(8)).sub(Fp2::from_fp(Fp::new(16)));
    let h6_2 = a2.mul_i64(360).add(a.mul_i64(-216)).add(b.mul_i64(-144));
    let h6_1 = a3.mul_i64(2880).add(a2.mul_i64(-800)).add(ab.mul_i64(-3680)).add(a.mul_i64(-128)).add(b.mul_i64(1728));
    let h6_0 = a3.mul_i64(11520).add(a2b.mul_i64(-4608)).add(a2.mul_i64(-6912)).add(ab.mul_i64(-4864)).add(b2.mul_i64(-256)).add(b.mul_i64(5120));

    let h1 = h1_4.mul(t).add(h1_3).mul(t).add(h1_2).mul(t).add(h1_1).mul(t).add(h1_0);
    let h3 = h3_4.mul(t).add(h3_3).mul(t).add(h3_2).mul(t).add(h3_1).mul(t).add(h3_0);
    let h5 = h5_4.mul(t).add(h5_3).mul(t).add(h5_2).mul(t).add(h5_1).mul(t).add(h5_0);
    let h6 = h6_4.mul(t).add(h6_3).mul(t).add(h6_2).mul(t).add(h6_1).mul(t).add(h6_0);

    if h5.is_zero() || h6.is_zero() {
        return None;
    }
    let inv_5h5 = h5.mul_i64(5).inv();
    let inv_h5 = inv_5h5.mul_i64(5);
    let r = h6.mul(inv_h5);
    let r2 = r.sqr();
    let r4 = r2.sqr();
    let a_prime = h3.mul(r2).mul(inv_5h5).mul_i64(-32);
    let b_prime = h1.mul(r4).mul(inv_h5).mul_i64(256);
    Some((a_prime, b_prime))
}

/// Evaluate R_5(t; a, b) coefficients [c0..c5] over F_{p^2}.
pub fn r5_coeffs_fp2(a: Fp2, b: Fp2) -> [Fp2; 6] {
    let a2 = a.sqr();
    let ab = a.mul(b);
    let b2 = b.sqr();
    let c0 = a2.mul_i64(10).sub(ab.mul_i64(5)).add(b2.mul_i64(4)).sub(b.mul_i64(8)).mul_i64(-128);
    let c1 = a2.mul_i64(11).add(ab.mul_i64(4)).sub(b.mul_i64(12)).mul_i64(-80);
    let c2 = a2.double().sub(b).mul_i64(-160);
    let c3 = a.mul_i64(-40);
    [c0, c1, c2, c3, Fp2::ZERO, Fp2::ONE]
}

/// Moduli involution tau_mod(a, b) = (a * f0^2 / b^3, f0^4 / b^5), f0 = 5a^2 - 4b.
pub fn tau_mod_fp2(a: Fp2, b: Fp2) -> Option<(Fp2, Fp2)> {
    let f0 = a.sqr().mul_i64(5).sub(b.mul_i64(4));
    if b.is_zero() || f0.is_zero() {
        return None;
    }
    let ib = b.inv();
    let r = f0.mul(ib);
    let r2 = r.sqr();
    let r4 = r2.sqr();
    Some((a.mul(r2).mul(ib), r4.mul(ib)))
}

// ---------------- Minimal polynomial arithmetic over F_{p^2} for R_5 root finding ----------------
fn poly_trim(p: &mut Vec<Fp2>) {
    while let Some(last) = p.last() {
        if last.is_zero() { p.pop(); } else { break; }
    }
}

fn poly_mul(a: &[Fp2], b: &[Fp2]) -> Vec<Fp2> {
    if a.is_empty() || b.is_empty() { return vec![]; }
    let mut out = vec![Fp2::ZERO; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        if x.is_zero() { continue; }
        for (j, &y) in b.iter().enumerate() {
            out[i + j] = out[i + j].add(x.mul(y));
        }
    }
    poly_trim(&mut out);
    out
}

fn poly_rem(a: &[Fp2], b: &[Fp2]) -> Vec<Fp2> {
    let mut r = a.to_vec();
    poly_trim(&mut r);
    let db = b.len() - 1;
    let inv_b = b[db].inv();
    while r.len() > db {
        let sh = r.len() - 1 - db;
        let fac = r[sh + db].mul(inv_b);
        for i in 0..=db {
            r[sh + i] = r[sh + i].sub(fac.mul(b[i]));
        }
        poly_trim(&mut r);
    }
    r
}

fn poly_gcd(mut a: Vec<Fp2>, mut b: Vec<Fp2>) -> Vec<Fp2> {
    poly_trim(&mut a);
    poly_trim(&mut b);
    while !b.is_empty() {
        let r = poly_rem(&a, &b);
        a = b;
        b = r;
    }
    if let Some(&lead) = a.last() {
        let inv = lead.inv();
        for x in &mut a { *x = x.mul(inv); }
    }
    a
}

fn poly_powmod_u256(base: &[Fp2], exp_hi: u128, exp_lo: u128, modp: &[Fp2]) -> Vec<Fp2> {
    let mut res = vec![Fp2::ONE];
    let mut b = poly_rem(base, modp);
    let bits: [u128; 2] = [exp_lo, exp_hi];
    for &word in &bits {
        for bit in 0..128 {
            if (word >> bit) & 1 == 1 {
                res = poly_rem(&poly_mul(&res, &b), modp);
            }
            b = poly_rem(&poly_mul(&b, &b), modp);
        }
    }
    res
}

/// Find all F_{p^2}-roots of a monic polynomial f over F_{p^2} (p = 2^128 - 1305).
pub fn find_roots_fp2(f: &[Fp2]) -> Vec<Fp2> {
    // q = p^2 = (2^128 - 1305)^2 = 2^256 - 2610*2^128 + 1305^2
    // Wait: compute q = p^2 as (hi, lo) in 256-bit!
    // p = 2^128 - 1305 -> p^2 = (2^128 - 2610)*2^128 + 1305^2
    let q_hi: u128 = u128::MAX - 2609; // 2^128 - 2610
    let q_lo: u128 = 1305u128 * 1305u128;
    let qm1_half_lo: u128 = ((q_lo - 1) >> 1) | ((q_hi & 1) << 127);
    let qm1_half_hi: u128 = q_hi >> 1;

    let mut xq = poly_powmod_u256(&[Fp2::ZERO, Fp2::ONE], q_hi, q_lo, f);
    if xq.len() < 2 { xq.resize(2, Fp2::ZERO); }
    xq[1] = xq[1].sub(Fp2::ONE);
    let g = poly_gcd(f.to_vec(), xq);

    let mut roots = Vec::new();
    let mut stack = vec![g];
    let mut seed: u64 = 1;
    while let Some(h) = stack.pop() {
        let dh = h.len().saturating_sub(1);
        if dh == 0 { continue; }
        if dh == 1 {
            roots.push(h[0].neg().mul(h[1].inv()));
            continue;
        }
        loop {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let c = Fp2::new(Fp::new(seed as u128), Fp::new((seed >> 32) as u128));
            let mut pw = poly_powmod_u256(&[c, Fp2::ONE], qm1_half_hi, qm1_half_lo, &h);
            if pw.is_empty() { pw.push(Fp2::ZERO); }
            pw[0] = pw[0].sub(Fp2::ONE);
            let d = poly_gcd(h.clone(), pw);
            let dd = d.len().saturating_sub(1);
            if dd > 0 && dd < dh {
                // Exact division h / d
                let mut rem = h.clone();
                let mut quo = vec![Fp2::ZERO; dh - dd + 1];
                let inv_d = d[dd].inv();
                for sh in (0..=(dh - dd)).rev() {
                    if rem.len() > sh + dd {
                        let fac = rem[sh + dd].mul(inv_d);
                        quo[sh] = fac;
                        for i in 0..=dd {
                            rem[sh + i] = rem[sh + i].sub(fac.mul(d[i]));
                        }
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
