// h5_jac_weil.rs
// Exact Genus-2 H_5 Jacobian Cantor Arithmetic, DoS-Safe Cantor-Zassenhaus,
// Explicit Cubic RM phi_{a,b}, Genus-2 Weil Pairing, Canonical O_5-Symplectic Basis,
// Thomae Rosenhain <-> Level-2 Theta, and Exact Clebsch / Igusa (j_1, j_2, j_3) Invariants.
//
// 100% Zero-Dependency, Bit-Exact Match with `humbertsign_2d_p151.py` on P151_C5!

use std::cmp::Ordering;
use crate::humbert_core::field_trait::FieldExt2;
use crate::humbert_core::u256::{o5_inv_mod_2k, U256};

pub type F2 = super::F2;

/// Small fixed-capacity stack polynomial over F_{p^2} (degree <= 11; zero heap allocs!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Poly {
    pub c: [F2; 12],
    pub len: usize, // >= 1; degree = len - 1
}

impl Poly {
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn zero() -> Self {
        Self { c: [F2::ZERO; 12], len: 1 }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn one() -> Self {
        let mut c = [F2::ZERO; 12];
        c[0] = F2::ONE;
        Self { c, len: 1 }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn from_slice(s: &[F2]) -> Self {
        let mut p = Self::zero();
        let n = s.len().min(12);
        for i in 0..n {
            p.c[i] = s[i];
        }
        p.len = n.max(1);
        p.trim();
        p
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn trim(&mut self) {
        while self.len > 1 && self.c[self.len - 1].is_zero() {
            self.len -= 1;
        }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn deg(&self) -> usize {
        self.len - 1
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn is_zero(&self) -> bool {
        self.len == 1 && self.c[0].is_zero()
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn lead(&self) -> F2 {
        self.c[self.len - 1]
    }
    #[inline]
    pub fn make_monic(&self) -> Self {
        if self.is_zero() {
            return Self::zero();
        }
        let inv_l = self.lead().inv();
        let mut r = self.clone();
        for i in 0..r.len {
            r.c[i] = r.c[i].mul(inv_l);
        }
        r
    }
    #[inline]
    pub fn add(&self, rhs: &Self) -> Self {
        let mut r = Self::zero();
        let n = self.len.max(rhs.len);
        for i in 0..n {
            let a = if i < self.len { self.c[i] } else { F2::ZERO };
            let b = if i < rhs.len { rhs.c[i] } else { F2::ZERO };
            r.c[i] = a.add(b);
        }
        r.len = n;
        r.trim();
        r
    }
    #[inline]
    pub fn sub(&self, rhs: &Self) -> Self {
        let mut r = Self::zero();
        let n = self.len.max(rhs.len);
        for i in 0..n {
            let a = if i < self.len { self.c[i] } else { F2::ZERO };
            let b = if i < rhs.len { rhs.c[i] } else { F2::ZERO };
            r.c[i] = a.sub(b);
        }
        r.len = n;
        r.trim();
        r
    }
    #[inline]
    pub fn neg(&self) -> Self {
        let mut r = self.clone();
        for i in 0..r.len {
            r.c[i] = r.c[i].neg();
        }
        r.trim();
        r
    }
    #[inline]
    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let mut r = Self::zero();
        r.len = self.len + rhs.len - 1;
        for i in 0..self.len {
            if self.c[i].is_zero() {
                continue;
            }
            for j in 0..rhs.len {
                r.c[i + j] = r.c[i + j].add(self.c[i].mul(rhs.c[j]));
            }
        }
        r.trim();
        r
    }
    #[inline]
    pub fn divmod(&self, b: &Self) -> (Self, Self) {
        let mut a = self.clone();
        a.trim();
        let mut bb = b.clone();
        bb.trim();
        if a.len < bb.len {
            return (Self::zero(), a);
        }
        let mut q = Self::zero();
        q.len = a.len - bb.len + 1;
        let lead = bb.lead();
        if lead == F2::ONE {
            for i in (0..=(a.len - bb.len)).rev() {
                let coeff = a.c[i + bb.len - 1];
                q.c[i] = coeff;
                if !coeff.is_zero() {
                    for j in 0..bb.len {
                        a.c[i + j] = a.c[i + j].sub(coeff.mul(bb.c[j]));
                    }
                }
            }
        } else {
            let inv_l = lead.inv();
            for i in (0..=(a.len - bb.len)).rev() {
                let coeff = a.c[i + bb.len - 1].mul(inv_l);
                q.c[i] = coeff;
                if !coeff.is_zero() {
                    for j in 0..bb.len {
                        a.c[i + j] = a.c[i + j].sub(coeff.mul(bb.c[j]));
                    }
                }
            }
        }
        q.trim();
        a.trim();
        (q, a)
    }
    #[inline]
    pub fn xgcd(&self, b: &Self) -> (Self, Self, Self) {
        let mut r0 = self.clone();
        let mut r1 = b.clone();
        r0.trim();
        r1.trim();
        let mut s0 = Self::one();
        let mut s1 = Self::zero();
        let mut t0 = Self::zero();
        let mut t1 = Self::one();
        while !r1.is_zero() {
            let (q, r2) = r0.divmod(&r1);
            let s2 = s0.sub(&q.mul(&s1));
            let t2 = t0.sub(&q.mul(&t1));
            r0 = r1;
            r1 = r2;
            s0 = s1;
            s1 = s2;
            t0 = t1;
            t1 = t2;
        }
        let inv_l = r0.lead().inv();
        for i in 0..r0.len { r0.c[i] = r0.c[i].mul(inv_l); }
        for i in 0..s0.len { s0.c[i] = s0.c[i].mul(inv_l); }
        for i in 0..t0.len { t0.c[i] = t0.c[i].mul(inv_l); }
        r0.trim();
        s0.trim();
        t0.trim();
        (r0, s0, t0)
    }
    #[inline]
    pub fn gcd(&self, b: &Self) -> Self {
        let mut a = self.clone();
        let mut bb = b.clone();
        a.trim();
        bb.trim();
        while !bb.is_zero() {
            let (_, r) = a.divmod(&bb);
            a = bb;
            bb = r;
        }
        a.make_monic()
    }
    #[inline]
    pub fn eval(&self, x: F2) -> F2 {
        let mut acc = F2::ZERO;
        for i in (0..self.len).rev() {
            acc = acc.mul(x).add(self.c[i]);
        }
        acc
    }
}

/// Fast power x^exp in F_{p^2}.
pub fn fp2_pow_u64(mut base: F2, mut exp: u64) -> F2 {
    let mut r = F2::ONE;
    while exp > 0 {
        if (exp & 1) != 0 {
            r = r.mul(base);
        }
        base = base.sqr();
        exp >>= 1;
    }
    r
}

/// Exact resultant Res(P, Q) over F_{p^2}.
pub fn poly_res(p_in: &Poly, q_in: &Poly) -> F2 {
    let mut p = p_in.clone();
    let mut q = q_in.clone();
    p.trim();
    q.trim();
    if p.is_zero() || q.is_zero() {
        return F2::ZERO;
    }
    let mut res = F2::ONE;
    while q.len > 1 {
        let mut deg_p = p.deg();
        let mut deg_q = q.deg();
        if deg_p < deg_q {
            std::mem::swap(&mut p, &mut q);
            if ((deg_p & 1) != 0) && ((deg_q & 1) != 0) {
                res = res.neg();
            }
            std::mem::swap(&mut deg_p, &mut deg_q);
        }
        let (_, r) = p.divmod(&q);
        if r.is_zero() {
            return F2::ZERO;
        }
        let deg_r = r.deg();
        res = res.mul(fp2_pow_u64(q.lead(), (deg_p - deg_r) as u64));
        if ((deg_p & 1) != 0) && ((deg_q & 1) != 0) {
            res = res.neg();
        }
        p = q;
        q = r;
    }
    res.mul(fp2_pow_u64(q.c[0], p.deg() as u64))
}

/// Fast monic polynomial reduction mod M (deg M = d <= 6) in-place on `buf[0..2*d-1]`.
/// Includes specialized unrolled fast-path for H_5 sextic `x^6 - 4*x^5 + 10a*x^3 - 4b*x + f0`
/// (skips m[2]=m[4]=0 and uses shift `mul4()` for m[5]=-4, saving ~2,060 F2::mul per curve!).
#[cfg_attr(not(target_arch = "wasm32"), inline(always))]
fn poly_reduce_monic_inplace(buf: &mut [F2; 12], len: usize, m: &[F2; 7], d: usize) -> [F2; 7] {
    if d == 6 && m[2].is_zero() && m[4].is_zero() && m[5] == F2::ONE.mul4().neg() {
        let m0 = m[0];
        let m1 = m[1];
        let m3 = m[3];
        for i in (6..len).rev() {
            let c = buf[i];
            if !c.is_zero() {
                let base = i - 6;
                buf[base] = buf[base].sub(c.mul(m0));
                buf[base + 1] = buf[base + 1].sub(c.mul(m1));
                buf[base + 3] = buf[base + 3].sub(c.mul(m3));
                buf[base + 5] = buf[base + 5].add(c.mul4());
            }
        }
        return [buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], F2::ZERO];
    }
    for i in (d..len).rev() {
        let c = buf[i];
        if !c.is_zero() {
            for j in 0..d {
                if !m[j].is_zero() {
                    buf[i - d + j] = buf[i - d + j].sub(c.mul(m[j]));
                }
            }
        }
    }
    let mut out = [F2::ZERO; 7];
    for j in 0..d {
        out[j] = buf[j];
    }
    out
}

/// Fast symmetric squaring `a^2 mod M` for monic `M` of degree `d <= 6` (only d*(d+1)/2 muls/sqrs!).
#[inline]
fn poly_sqr_mod_monic(a: &[F2; 7], m: &[F2; 7], d: usize) -> [F2; 7] {
    let mut buf = [F2::ZERO; 12];
    for i in 0..d {
        let ai = a[i];
        if !ai.is_zero() {
            buf[2 * i] = buf[2 * i].add(ai.sqr());
            let ai2 = ai.double();
            for j in (i + 1)..d {
                buf[i + j] = buf[i + j].add(ai2.mul(a[j]));
            }
        }
    }
    poly_reduce_monic_inplace(&mut buf, 2 * d - 1, m, d)
}

/// Fast multiplication `a * b mod M` for monic `M` of degree `d <= 6`.
#[inline]
fn poly_mul_mod_monic(a: &[F2; 7], b: &[F2; 7], m: &[F2; 7], d: usize) -> [F2; 7] {
    let mut buf = [F2::ZERO; 12];
    for i in 0..d {
        let ai = a[i];
        if !ai.is_zero() {
            for j in 0..d {
                buf[i + j] = buf[i + j].add(ai.mul(b[j]));
            }
        }
    }
    poly_reduce_monic_inplace(&mut buf, 2 * d - 1, m, d)
}

fn poly_pow_u64_mod_monic(base: &[F2; 7], mut exp: u64, m: &[F2; 7], d: usize) -> [F2; 7] {
    let mut res = [F2::ZERO; 7];
    res[0] = F2::ONE;
    let mut b = *base;
    while exp > 0 {
        if (exp & 1) != 0 {
            res = poly_mul_mod_monic(&res, &b, m, d);
        }
        exp >>= 1;
        if exp > 0 {
            b = poly_sqr_mod_monic(&b, m, d);
        }
    }
    res
}

/// Compute `x^p mod M(x)` ONCE for monic `M(x)` (deg `d <= 6`, `M(0) != 0`):
/// Since `p + 1 = c * 2^f`, compute `x^{p+1} = (x^{2^f})^c mod M`,
/// then multiply by `x^{-1} mod M = -m_0^{-1} * (M(x) - m_0)/x`!
fn poly_x_pow_p_mod_monic(m: &[F2; 7], d: usize) -> [F2; 7] {
    let mut z = [F2::ZERO; 7];
    z[1] = F2::ONE;
    for _ in 0..F2::PRIME_F {
        z = poly_sqr_mod_monic(&z, m, d);
    }
    let x_pp1 = poly_pow_u64_mod_monic(&z, F2::PRIME_C, m, d);
    // Multiply by x^{-1} mod M: if f(x) = f_0 + x*g(x), then f(x)*x^{-1} = g(x) - f_0 * m_0^{-1} * (M(x)-m_0)/x!
    let fac = x_pp1[0].mul(m[0].inv()).neg();
    let mut xp = [F2::ZERO; 7];
    for j in 0..(d - 1) {
        xp[j] = x_pp1[j + 1].add(fac.mul(m[j + 1]));
    }
    xp[d - 1] = fac; // m[d] == 1 since M is monic!
    xp
}

/// Pure-squaring cyclotomic CZ trial using precomputed `xp = x^p mod M`:
///   1. `q(x) = (xp + c0^p) / (x + c0) mod M = (x + c0)^{p - 1} mod M` (1 synthetic division, 0 sqrs!).
///   2. `u(x) = q(x)^c mod M` lies in mu_{2^f} on every F_{p^2}-root of M!
///   3. `f - 2` PURE squarings -> `u_prev = u^{2^{f-2}}` (values in {±1, ±i}), then 1 sqr -> `u_last = u^{2^{f-1}}` (values in {±1})!
/// Eliminates all 12 deg-6 `poly_mul_mod_monic` calls from the exponentiation AND returns `u_prev`
/// so 5+1 splits and all-+1 retries resolve with ZERO extra squarings!
fn poly_cz_cyc_trial_with_xp(c0: F2, xp: &[F2; 7], m: &[F2; 7], d: usize) -> Result<([F2; 7], [F2; 7]), F2> {
    let neg_c0 = c0.neg();
    let mut b = *xp;
    b[0] = b[0].add(c0.frob());
    // Evaluate M(-c0) and b(-c0) via Horner
    let mut r_m = F2::ONE; // M is monic of deg d
    for j in (0..d).rev() {
        r_m = r_m.mul(neg_c0).add(m[j]);
    }
    if r_m.is_zero() {
        return Err(neg_c0); // Direct hit on a root of M!
    }
    let mut r_b = b[d - 1];
    for j in (0..(d - 1)).rev() {
        r_b = r_b.mul(neg_c0).add(b[j]);
    }
    let fac = r_b.mul(r_m.inv());
    // Synthetic division of (b(x) - fac * M(x)) by (x + c0)
    let mut q = [F2::ZERO; 7];
    q[d - 1] = fac.neg();
    for j in (0..(d - 1)).rev() {
        q[j] = b[j + 1].sub(fac.mul(m[j + 1])).sub(c0.mul(q[j + 1]));
    }
    let mut u = poly_pow_u64_mod_monic(&q, F2::PRIME_C, m, d);
    for _ in 0..(F2::PRIME_F - 2) {
        u = poly_sqr_mod_monic(&u, m, d);
    }
    let u_prev = u;
    let u_last = poly_sqr_mod_monic(&u_prev, m, d);
    Ok((u_last, u_prev))
}

#[inline]
fn poly_sub_const(a: &[F2; 7], d: usize, c: F2) -> Poly {
    let mut p = Poly::from_slice(&a[..d]);
    p.c[0] = p.c[0].sub(c);
    p.trim();
    p
}

/// Closed-form Cardano cubic solver for monic `x^3 + a2*x^2 + a1*x + a0 = 0` over F_{p^2}
/// (uses 0-loop Fp136_2::cbrt + Fp136_2::sqrt, ZERO Cantor-Zassenhaus!).
fn solve_cubic_cardano(a0: F2, a1: F2, a2: F2) -> Option<[F2; 3]> {
    let inv2 = F2::inv2();
    let inv3 = F2::inv3();
    let inv27 = F2::inv27();
    let shift = a2.mul(inv3);
    let a2_sq = a2.sqr();
    let p_c = a1.sub(a2_sq.mul(inv3));
    let q_c = a2_sq.mul(a2).double().mul(inv27).sub(a2.mul(a1).mul(inv3)).add(a0);
    let ys = if p_c.is_zero() {
        if q_c.is_zero() {
            [F2::ZERO, F2::ZERO, F2::ZERO]
        } else {
            let big_a = q_c.neg().cbrt()?;
            [big_a, F2::omega().mul(big_a), F2::omega2().mul(big_a)]
        }
    } else {
        let half_q = q_c.mul(inv2);
        let third_p = p_c.mul(inv3);
        let disc = half_q.sqr().add(third_p.sqr().mul(third_p));
        let sd = disc.sqrt()?;
        let mut s_plus = half_q.neg().add(sd);
        if s_plus.is_zero() {
            s_plus = half_q.neg().sub(sd);
        }
        let (big_a, big_a_inv) = s_plus.cbrt_with_inv()?;
        let big_b = third_p.neg().mul(big_a_inv);
        let om = F2::omega();
        let om2 = F2::omega2();
        [
            big_a.add(big_b),
            om.mul(big_a).add(om2.mul(big_b)),
            om2.mul(big_a).add(om.mul(big_b)),
        ]
    };
    let xs = [ys[0].sub(shift), ys[1].sub(shift), ys[2].sub(shift)];
    for &x in &xs {
        let v = x.add(a2).mul(x).add(a1).mul(x).add(a0);
        if !v.is_zero() {
            return None;
        }
    }
    Some(xs)
}

#[inline]
fn poly_to_arr7(p: &Poly) -> [F2; 7] {
    let mut out = [F2::ZERO; 7];
    for i in 0..p.len.min(7) {
        out[i] = p.c[i];
    }
    out
}

/// Fast 1-root Cantor-Zassenhaus with `X_p = x^p mod M` + Cardano cubic fast path!
pub fn find_one_root_fp2_safe(poly_in: &Poly, max_iters: usize) -> Option<F2> {
    let mut cur = poly_in.clone();
    cur.trim();
    if cur.deg() == 0 || cur.lead().is_zero() {
        return None;
    }
    cur = cur.make_monic();
    if cur.c[0].is_zero() {
        return Some(F2::ZERO);
    }
    let mut rng_state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next_u64 = || -> u64 {
        rng_state = rng_state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = rng_state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };
    let mut xp_poly: Option<Poly> = if cur.deg() >= 4 && cur.deg() <= 6 {
        let m = poly_to_arr7(&cur);
        let xp = poly_x_pow_p_mod_monic(&m, cur.deg());
        Some(Poly::from_slice(&xp[..cur.deg()]))
    } else {
        None
    };
    while cur.deg() > 2 {
        if cur.deg() == 3 {
            if let Some(r3) = solve_cubic_cardano(cur.c[0], cur.c[1], cur.c[2]) {
                return Some(r3[0]);
            }
        }
        let d = cur.deg();
        let m = poly_to_arr7(&cur);
        let xp = if let Some(ref xpp) = xp_poly {
            let rem = xpp.divmod(&cur).1;
            poly_to_arr7(&rem)
        } else {
            poly_x_pow_p_mod_monic(&m, d)
        };
        let mut split = false;
        for _ in 0..max_iters {
            let c0 = F2::from_u64_pair(next_u64(), next_u64());
            let (u_last, u_prev) = match poly_cz_cyc_trial_with_xp(c0, &xp, &m, d) {
                Ok(pair) => pair,
                Err(root) => return Some(root),
            };
            for cand in [
                poly_sub_const(&u_last, d, F2::ONE),
                poly_sub_const(&u_prev, d, F2::ONE),
                poly_sub_const(&u_prev, d, F2::imag_unit()),
            ] {
                let g = cur.gcd(&cand);
                if g.deg() >= 1 && g.deg() < d {
                    let (q, rem) = cur.divmod(&g);
                    if !rem.is_zero() {
                        return None;
                    }
                    cur = if g.deg() <= q.deg() { g } else { q };
                    if let Some(ref xpp) = xp_poly {
                        xp_poly = Some(xpp.divmod(&cur).1);
                    }
                    split = true;
                    break;
                }
            }
            if split {
                break;
            }
        }
        if !split {
            return None;
        }
    }
    if cur.deg() == 1 {
        return Some(cur.c[0].neg());
    }
    let disc = cur.c[1].sqr().sub(cur.c[0].mul4());
    let sd = disc.sqrt()?;
    Some(cur.c[1].neg().sub(sd).mul(F2::inv2()))
}

/// Fast Ferrari+Cardano+Frobenius `X_p` DoS-safe Cantor-Zassenhaus root finder over F_{p^2}:
/// computes `x^p mod f` ONCE, then handles deg 1, 2, 3 (Cardano!), and 4 (Ferrari!) in closed form!
pub fn find_all_roots_fp2_safe(poly_in: &Poly, max_iters: usize) -> Option<Vec<F2>> {
    use crate::humbert_core::t2_ferrari::solve_quartic_ferrari;
    let mut p = poly_in.clone();
    p.trim();
    let target_deg = p.deg();
    if target_deg == 0 || p.lead().is_zero() {
        return None;
    }
    p = p.make_monic();
    let mut roots = Vec::with_capacity(target_deg);
    if p.c[0].is_zero() {
        roots.push(F2::ZERO);
        let mut shifted = Poly::zero();
        shifted.len = p.len - 1;
        for i in 0..shifted.len {
            shifted.c[i] = p.c[i + 1];
        }
        p = shifted;
    }
    let xp_root: Option<Poly> = if p.deg() >= 5 && p.deg() <= 6 {
        let m = poly_to_arr7(&p);
        let xp = poly_x_pow_p_mod_monic(&m, p.deg());
        Some(Poly::from_slice(&xp[..p.deg()]))
    } else {
        None
    };
    let mut stack = vec![p];
    let mut rng_state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next_u64 = || -> u64 {
        rng_state = rng_state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = rng_state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };
    while let Some(cur) = stack.pop() {
        let deg = cur.deg();
        if deg == 0 {
            continue;
        }
        if deg == 1 {
            roots.push(cur.c[0].neg());
            continue;
        }
        if deg == 2 {
            let disc = cur.c[1].sqr().sub(cur.c[0].mul4());
            let sd = disc.sqrt()?;
            let inv2 = F2::inv2();
            roots.push(cur.c[1].neg().sub(sd).mul(inv2));
            roots.push(cur.c[1].neg().add(sd).mul(inv2));
            continue;
        }
        if deg == 3 {
            if let Some(r3) = solve_cubic_cardano(cur.c[0], cur.c[1], cur.c[2]) {
                roots.extend_from_slice(&r3);
                continue;
            }
        }
        if deg == 4 {
            let r4 = solve_quartic_ferrari([cur.c[0], cur.c[1], cur.c[2], cur.c[3]])?;
            roots.extend_from_slice(&r4);
            continue;
        }
        let m = poly_to_arr7(&cur);
        let xp = if let Some(ref xpr) = xp_root {
            let rem = xpr.divmod(&cur).1;
            poly_to_arr7(&rem)
        } else {
            poly_x_pow_p_mod_monic(&m, deg)
        };
        let mut split_ok = false;
        for _ in 0..max_iters {
            let c0 = F2::from_u64_pair(next_u64(), next_u64());
            let (u_last, u_prev) = match poly_cz_cyc_trial_with_xp(c0, &xp, &m, deg) {
                Ok(pair) => pair,
                Err(root) => {
                    let lin = Poly::from_slice(&[root.neg(), F2::ONE]);
                    let (q, rem) = cur.divmod(&lin);
                    if !rem.is_zero() {
                        return None;
                    }
                    roots.push(root);
                    stack.push(q);
                    split_ok = true;
                    break;
                }
            };
            let cands = [
                poly_sub_const(&u_last, deg, F2::ONE),
                poly_sub_const(&u_prev, deg, F2::ONE),
                poly_sub_const(&u_prev, deg, F2::imag_unit()),
            ];
            for (ci, cand) in cands.iter().enumerate() {
                let g = cur.gcd(cand);
                if g.deg() >= 1 && g.deg() < deg {
                    let (q, rem) = cur.divmod(&g);
                    if !rem.is_zero() {
                        return None;
                    }
                    // If ci == 0 gave a 5+1 split, immediately split the deg-5 factor using `u_prev`
                    // (ZERO extra 205-squaring CZ round!!)!
                    let mut pushed = false;
                    if ci == 0 && (g.deg() == 5 || q.deg() == 5) {
                        let (big5, small1) = if g.deg() == 5 { (g.clone(), q.clone()) } else { (q.clone(), g.clone()) };
                        for c2 in &cands[1..] {
                            let g2 = big5.gcd(c2);
                            if g2.deg() >= 1 && g2.deg() < 5 {
                                let (q2, rem2) = big5.divmod(&g2);
                                if rem2.is_zero() {
                                    stack.push(small1);
                                    stack.push(g2);
                                    stack.push(q2);
                                    pushed = true;
                                    break;
                                }
                            }
                        }
                    }
                    if !pushed {
                        stack.push(g);
                        stack.push(q);
                    }
                    split_ok = true;
                    break;
                }
            }
            if split_ok {
                break;
            }
        }
        if !split_ok {
            return None;
        }
    }
    if roots.len() != target_deg {
        return None;
    }
    roots.sort_by(|a, b| a.cmp_canonical(*b));
    Some(roots)
}

/// Sextic coefficients [f0, f1, f2, f3, f4, f5, f6] of X_{a,b}:
///   y^2 = x^6 - 4 x^5 + 10 a x^3 - 4 b x + (5 a^2 - 4 b).
pub fn h5_sextic_coeffs(a: F2, b: F2) -> Poly {
    let f0 = a.sqr().mul_i64(5).sub(b.mul4());
    let f1 = b.mul4().neg();
    let f3 = a.mul_i64(10);
    let f5 = F2::from_i64(-4);
    Poly::from_slice(&[f0, f1, F2::ZERO, f3, F2::ZERO, f5, F2::ONE])
}

/// Degree-5 Rosenhain polynomial x(x-1)(x-lam)(x-mu)(x-nu).
pub fn poly_from_rosenhain(lam: F2, mu: F2, nu: F2) -> Poly {
    let mut p = Poly::from_slice(&[F2::ZERO, F2::ONE]);
    for r in [F2::ONE, lam, mu, nu] {
        p = p.mul(&Poly::from_slice(&[r.neg(), F2::ONE]));
    }
    p
}

/// Exact Mestre/Clebsch (A, B, C, D) matching `clebsch_and_igusa_from_poly` bit-for-bit!
pub fn clebsch_abcd_from_poly(poly: &Poly) -> Option<[F2; 4]> {
    let mut c = [F2::ZERO; 7];
    for i in 0..poly.len.min(7) {
        c[i] = poly.c[i];
    }
    let (c0, c1, c2, c3, c4, c5, c6) = (c[0], c[1], c[2], c[3], c[4], c[5], c[6]);

    let inv2 = F2::inv2();
    let inv3 = F2::inv3();
    let inv4 = F2::inv4();
    let inv6 = inv2.mul(inv3);
    let inv8 = inv4.mul(inv2);
    let inv5 = F2::from_u64(5).inv();
    let inv15 = inv3.mul(inv5);
    let inv20 = inv4.mul(inv5);
    let inv25 = inv5.sqr();
    let inv75 = inv25.mul(inv3);

    let a_inv = c0.mul(c6).double()
        .add(c2.mul(c4).double().mul(inv15))
        .sub(c1.mul(c5).mul(inv3).add(c3.sqr().mul(inv20)));

    let p0 = c0.mul(c4).double().mul(inv15)
        .sub(c1.mul(c3).mul(inv15))
        .add(c2.sqr().double().mul(inv75));
    let p1 = c0.mul(c5).double().mul(inv3)
        .sub(c1.mul(c4).double().mul(inv15))
        .add(c2.mul(c3).double().mul(inv75));
    let p2 = c0.mul(c6).double()
        .sub(c2.mul(c4).double().mul(inv25))
        .add(c3.sqr().mul(inv25));
    let p3 = c1.mul(c6).double().mul(inv3)
        .sub(c2.mul(c5).double().mul(inv15))
        .add(c3.mul(c4).double().mul(inv75));
    let p4 = c2.mul(c6).double().mul(inv15)
        .sub(c3.mul(c5).mul(inv15))
        .add(c4.sqr().double().mul(inv75));

    let b_inv = p0.mul(p4).double()
        .sub(p1.mul(p3).mul(inv2))
        .add(p2.sqr().mul(inv6));

    let q0 = p0.mul(p2).mul(inv3).sub(p1.sqr().mul(inv8));
    let q1 = p0.mul(p3).sub(p1.mul(p2).mul(inv6));
    let q2 = p0.mul(p4).double().add(p1.mul(p3).mul(inv4)).sub(p2.sqr().mul(inv6));
    let q3 = p1.mul(p4).sub(p2.mul(p3).mul(inv6));
    let q4 = p2.mul(p4).mul(inv3).sub(p3.sqr().mul(inv8));

    let c_inv = p0.mul(q4).add(p4.mul(q0))
        .add(p2.mul(q2).mul(inv6).sub(p1.mul(q3).add(p3.mul(q1)).mul(inv4)));

    let mut p_poly = Poly::from_slice(&c);
    p_poly.trim();
    let deg = p_poly.deg();
    let mut dp = Poly::zero();
    dp.len = deg;
    for k in 1..=deg {
        dp.c[k - 1] = p_poly.c[k].mul_i64(k as i64);
    }
    dp.trim();
    let res_pp = poly_res(&p_poly, &dp);
    let d_inv = if deg == 6 {
        res_pp.mul(c6.inv()).neg()
    } else if deg == 5 {
        c5.sqr().mul(res_pp.mul(c5.inv()))
    } else {
        return None;
    };
    if d_inv.is_zero() || a_inv.is_zero() {
        return None;
    }
    Some([a_inv, b_inv, c_inv, d_inv])
}

/// Exact finite-field Clebsch-Gundlach inversion on H_5(F_{p^2}), canonically sorted
/// to match Python `sorted(invert_clebsch_to_ab_candidates(F, A, B, C, D))` bit-for-bit!
pub fn invert_clebsch_to_ab_candidates(abcd: [F2; 4]) -> Vec<(F2, F2)> {
    let [a_inv, b_inv, c_inv, d_inv] = abcd;
    if a_inv.is_zero() {
        return Vec::new();
    }
    let inv_a = a_inv.inv();
    let inv_a2 = inv_a.sqr();
    let inv_a3 = inv_a2.mul(inv_a);
    let inv_a5 = inv_a3.mul(inv_a2);
    let r1 = b_inv.mul(inv_a2);
    let r2 = c_inv.mul(inv_a3);
    let r3 = d_inv.mul(inv_a5);

    let q2 = F2::from_i64(224).sub(r1.mul_i64(1600));
    let q1 = F2::from_i64(-368).add(r1.mul_i64(1200));
    let q0 = F2::from_i64(294).sub(r1.mul_i64(225));
    let Some(disc_q) = q1.sqr().sub(q2.mul(q0).mul4()).sqrt() else {
        return Vec::new();
    };
    if q2.is_zero() {
        return Vec::new();
    }
    let inv_2q2 = q2.double().inv();
    let ws = [
        q1.neg().add(disc_q).mul(inv_2q2),
        q1.neg().sub(disc_q).mul(inv_2q2),
    ];

    let inv2 = F2::inv2();
    let inv3 = F2::inv3();
    let inv_m6 = inv2.mul(inv3).neg();
    let c_12800000 = F2::from_u64(12_800_000);
    let mut out: Vec<(F2, F2)> = Vec::with_capacity(2);

    for w in ws {
        if w.is_zero() {
            continue;
        }
        let w2 = w.sqr();
        let w3 = w2.mul(w);
        let t3m8w = F2::from_u64(3).sub(w.mul_i64(8));
        if t3m8w.is_zero() {
            continue;
        }
        let lhs = r2.mul_i64(125).mul(t3m8w.sqr().mul(t3m8w)).mul(inv_m6);
        let base = F2::from_u64(343)
            .sub(w.mul_i64(1316))
            .add(w2.mul_i64(976))
            .sub(w3.mul_i64(192));
        let inv_w3 = w3.inv();
        let s = lhs.sub(base).mul(inv_w3).mul(F2::from_u64(32).inv());
        let prod_a = F2::from_u64(5).sub(w.mul4()).sqr().mul(inv_w3);
        let Some(da) = s.sqr().sub(prod_a.mul4()).sqrt() else {
            continue;
        };
        for a_cand in [s.add(da).mul(inv2), s.sub(da).mul(inv2)] {
            let a2 = a_cand.sqr();
            let b_cand = w.mul(a2);
            let a_chk = a2.mul_i64(3).sub(b_cand.mul_i64(8)).mul_i64(5).mul(inv3);
            if a_chk.is_zero() {
                continue;
            }
            let a3 = a2.mul(a_cand);
            let a4 = a2.sqr();
            let a5 = a4.mul(a_cand);
            let b2 = b_cand.sqr();
            let b3 = b2.mul(b_cand);
            let delta_e = a5.mul_i64(27).sub(a4.mul_i64(25))
                .add(a2.mul(b_cand).mul_i64(40).sub(a3.mul(b_cand).mul_i64(45)))
                .add(a_cand.mul(b2).mul_i64(20))
                .sub(b3.add(b2.mul_i64(16)));
            let d_chk = c_12800000.mul(delta_e.sqr());
            let a_chk5 = a_chk.sqr().sqr().mul(a_chk);
            if d_chk == r3.mul(a_chk5) && !out.contains(&(a_cand, b_cand)) {
                out.push((a_cand, b_cand));
            }
        }
    }
    out.sort_by(|x, y| {
        let o0 = x.0.cmp_canonical(y.0);
        if o0 != Ordering::Equal { o0 } else { x.1.cmp_canonical(y.1) }
    });
    out
}

#[allow(dead_code)]
pub fn igusa_j123_from_poly(poly: &Poly) -> Option<[F2; 3]> {
    let [a_inv, b_inv, c_inv, d_inv] = clebsch_abcd_from_poly(poly)?;
    let i2 = a_inv.mul_i64(-60);
    let i2_2 = i2.sqr();
    let i2_3 = i2_2.mul(i2);
    let i2_5 = i2_3.mul(i2_2);
    let inv_d = d_inv.inv();
    let j1 = i2_5.mul(inv_d);
    let j2 = i2_3.mul(b_inv.mul_i64(225)).mul(inv_d);
    let j3 = i2_2.mul(c_inv.mul_i64(3375)).mul(inv_d);
    Some([j1, j2, j3])
}

// ============================================================================
// Exact Explicit Cubic RM Endomorphism phi_{a,b} on K_{a,b}
// ============================================================================

pub fn phi_cf_fp2(a: F2, b: F2, ph: F2, k: [F2; 4]) -> [F2; 4] {
    let (k1v, k2v, k3v, k4v) = (k[0], k[1], k[2], k[3]);
    let k1_2 = k1v.sqr();
    let k2_2 = k2v.sqr();
    let k3_2 = k3v.sqr();
    let k4_2 = k4v.sqr();
    let k1k3 = k1v.mul(k3v);
    let k2k3 = k2v.mul(k3v);
    let k2k4 = k2v.mul(k4v);
    let k3k4 = k3v.mul(k4v);
    let ph_p1 = ph.add(F2::ONE);
    let ph_m1 = ph.sub(F2::ONE);
    let ph_m2 = ph.sub(F2::from_u64(2));
    let ph_p2 = ph.add(F2::from_u64(2));
    let ph_p3 = ph.add(F2::from_u64(3));
    let two_ph_p1 = ph.double().add(F2::ONE);

    let m0 = k1_2.mul(k4v.add(a.mul(k2v).mul_i64(10)))
        .add(k2v.mul(k1k3.sub(k2_2).sub(k2k3)).mul4());

    let t1 = b.mul(k1_2).mul4().neg();
    let t2 = a.mul(ph_p3).mul(k1k3).mul4().neg();
    let t3 = a.mul(ph.mul_i64(3).sub(F2::ONE)).mul(k2_2).double();
    let t4 = ph_m1.mul(k2k4);
    let t5 = ph_p2.mul(k3_2).mul4().neg();
    let m1 = k1v.mul(t1.add(t2).add(t3).add(t4).add(t5))
        .add(ph_p1.mul(k2k3).mul(k2v.add(k3v)).mul4());

    let u1 = b.mul(ph_p1).mul(k1_2).mul4().neg();
    let u2 = a.mul(ph_m2).mul(k1k3.add(k2_2)).double().neg();
    let u3 = ph.mul(k2k4).neg();
    let u4 = ph_p1.mul(k3_2).mul4().neg();
    let m2 = k2v.mul(u1.add(u2).add(u3).add(u4))
        .add(ph_p2.mul(k1k3).mul(k4v));

    let a2 = a.sqr();
    let ab = a.mul(b);
    let w1 = ab.mul(two_ph_p1).mul(k1_2).mul_i64(8);
    let w2 = a2.mul(ph_p1).mul_i64(5).add(b.mul(ph).double()).mul(k1k3).mul_i64(8);
    let w3 = a2.mul(ph).mul_i64(5).sub(b.double()).mul(k2_2).mul_i64(8).neg();
    let w4 = b.mul(k2k3).mul_i64(16);
    let w5 = a.mul(ph_m1).mul(k2k4).mul_i64(10).neg();
    let w6 = a.mul(ph.mul_i64(7).add(F2::from_u64(6))).mul(k3_2).mul_i64(8);
    let w7 = F2::ONE.sub(ph).mul(k4_2);
    let part_a = k1v.mul(w1.add(w2).add(w3).add(w4).add(w5).add(w6).add(w7));

    let z1 = a.mul(ph.mul_i64(3).add(F2::from_u64(4))).mul(k2_2).mul_i64(8).neg();
    let z2 = a.mul(two_ph_p1).mul(k2k3).mul_i64(16).neg();
    let z3 = k2k4.mul4().neg();
    let z4 = ph_p1.mul(k3_2).mul_i64(16);
    let z5 = ph_p1.mul(k3k4).mul4().neg();
    let part_b = k3v.mul(z1.add(z2).add(z3).add(z4).add(z5));
    let m3 = part_a.add(part_b);
    [m0, m1, m2, m3]
}

#[inline]
pub fn proj_eq4(u: [F2; 4], v: [F2; 4]) -> bool {
    let idx = (0..4).find(|&i| !u[i].is_zero());
    let Some(i0) = idx else { return false };
    if v[i0].is_zero() {
        return false;
    }
    (0..4).all(|j| u[j].mul(v[i0]) == v[j].mul(u[i0]))
}

// ============================================================================
// Exact Genus-2 H_5 Jacobian (Odd-Degree Model + Cassels-Flynn Bridge + Miller)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Div {
    pub u: Poly,
    pub v: Poly,
}

pub struct H5Jac {
    pub a: F2,
    pub b: F2,
    pub twist_delta: Option<F2>,
    pub f6: Poly,
    pub roots6: [F2; 6],
    pub r0: F2,
    pub lead: F2,
    pub u_scale: F2,
    pub inv_d_lead_sq: F2,
    pub g5: Poly,
    pub id: Div,
}

impl H5Jac {
    pub fn new(a: F2, b: F2, twist_delta: Option<F2>, precomp_roots: Option<[F2; 6]>) -> Option<Self> {
        let f6 = h5_sextic_coeffs(a, b);
        let roots6: [F2; 6] = if let Some(r) = precomp_roots {
            r
        } else {
            let rv = find_all_roots_fp2_safe(&f6, 40)?;
            if rv.len() != 6 {
                return None;
            }
            for i in 0..5 {
                if rv[i] == rv[i + 1] {
                    return None;
                }
            }
            [rv[0], rv[1], rv[2], rv[3], rv[4], rv[5]]
        };
        let r0 = roots6[0];
        let mut diffs = [F2::ZERO; 5];
        let mut lead = F2::ONE;
        for i in 1..6 {
            let d_neg = r0.sub(roots6[i]);
            lead = lead.mul(d_neg);
            diffs[i - 1] = d_neg.neg();
        }
        let d_scale = twist_delta.unwrap_or(F2::ONE);
        let u_scale = lead.mul(d_scale);
        let d_lead_sq = d_scale.mul(lead.sqr());
        // Batch-invert [diffs[0..5], d_lead_sq] in ONE F_{p^2} inversion (saves 5 invs/curve!).
        let vals6 = [diffs[0], diffs[1], diffs[2], diffs[3], diffs[4], d_lead_sq];
        let mut pref = [F2::ONE; 6];
        let mut acc = F2::ONE;
        for i in 0..6 {
            if vals6[i].is_zero() {
                return None;
            }
            pref[i] = acc;
            acc = acc.mul(vals6[i]);
        }
        let mut inv_acc = acc.inv();
        let mut invs6 = [F2::ZERO; 6];
        for i in (0..6).rev() {
            invs6[i] = inv_acc.mul(pref[i]);
            inv_acc = inv_acc.mul(vals6[i]);
        }
        let inv_d_lead_sq = invs6[5];
        let mut g5 = Poly::one();
        for i in 0..5 {
            let ri = u_scale.mul(invs6[i]);
            g5 = g5.mul(&Poly::from_slice(&[ri.neg(), F2::ONE]));
        }
        let id = Div { u: Poly::one(), v: Poly::zero() };
        Some(Self { a, b, twist_delta, f6, roots6, r0, lead, u_scale, inv_d_lead_sq, g5, id })
    }

    pub fn neg(&self, d: &Div) -> Div {
        Div { u: d.u.clone(), v: d.v.neg() }
    }

    pub fn add(&self, d1: &Div, d2: &Div) -> Div {
        if d1.u.len == 3 && d2.u.len == 3 {
            if d1 == d2 {
                if let Some((res, _)) = self.dbl_fast_deg2(d1) {
                    return res;
                }
            } else if let Some(res) = self.add_fast_deg2(d1, d2) {
                return res;
            }
        }
        let (res, _, _) = self.add_with_fn(d1, d2, false);
        res
    }

    pub fn sub(&self, d1: &Div, d2: &Div) -> Div {
        self.add(d1, &self.neg(d2))
    }

    pub fn dbl(&self, d: &Div) -> Div {
        if d.u.len == 3 {
            if let Some((res, _)) = self.dbl_fast_deg2(d) {
                return res;
            }
        }
        let (res, _, _) = self.add_with_fn(d, d, false);
        res
    }

    /// Exact Harley-Lange explicit degree-2 addition (22M + 3S + 1I, ZERO xgcd/divmod!).
    #[inline]
    fn add_fast_deg2(&self, d1: &Div, d2: &Div) -> Option<Div> {
        let u10 = d1.u.c[0];
        let u11 = d1.u.c[1];
        let u20 = d2.u.c[0];
        let u21 = d2.u.c[1];
        let v10 = d1.v.c[0];
        let v11 = if d1.v.len > 1 { d1.v.c[1] } else { F2::ZERO };
        let v20 = d2.v.c[0];
        let v21 = if d2.v.len > 1 { d2.v.c[1] } else { F2::ZERO };

        let z1 = u11.sub(u21);
        let z2 = u20.sub(u10);
        let z3 = u11.mul(z1).add(z2);
        let r = z2.mul(z3).add(z1.sqr().mul(u10));
        if r.is_zero() {
            return None;
        }
        let w0 = v10.sub(v20);
        let w1_v = v11.sub(v21);
        let w2_v = z3.mul(w0);
        let w3_v = z1.mul(w1_v);
        let sp1 = z1.add(z3).mul(w0.add(w1_v)).sub(w2_v).sub(w3_v).sub(u11.mul(w3_v));
        let sp0 = w2_v.sub(u10.mul(w3_v));
        if sp1.is_zero() {
            return None;
        }
        let w1 = r.mul(sp1).inv(); // ONLY 1 inversion!
        let w2 = r.mul(w1);        // 1 / sp1
        let s1 = sp1.sqr().mul(w1);
        let w4 = r.mul(w2);        // 1 / s1
        let w5 = w4.sqr();         // 1 / s1^2
        let s00 = sp0.mul(w2);

        let f4 = self.g5.c[4];
        let up1 = s00.double().sub(u11).add(u21).sub(w5);
        let up0 = s00.sqr()
            .add(s00.mul(u21.sub(u11)).double())
            .sub(u10)
            .add(u11.mul(u11.sub(u21)))
            .add(u20)
            .add(w4.mul(v21).double())
            .add(w5.mul(u11.add(u21).sub(f4)));

        let l2 = u21.add(s00);
        let l1 = u20.add(s00.mul(u21));
        let l0 = s00.mul(u20);
        let t = l2.sub(up1);
        let vp1 = s1.mul(l1.sub(up0).sub(up1.mul(t))).add(v21).neg();
        let vp0 = s1.mul(l0.sub(up0.mul(t))).add(v20).neg();

        Some(Div {
            u: Poly::from_slice(&[up0, up1, F2::ONE]),
            v: Poly::from_slice(&[vp0, vp1]),
        })
    }

    /// Exact Harley-Lange explicit degree-2 doubling (22M + 5S + 1I, ZERO xgcd/divmod!).
    /// Also returns exact Miller cubic `vk = s_1 * l(x) + v(x)` so Miller loop uses Harley-Lange too!
    #[inline]
    fn dbl_fast_deg2(&self, d: &Div) -> Option<(Div, [F2; 4])> {
        let u0 = d.u.c[0];
        let u1 = d.u.c[1];
        let v0 = d.v.c[0];
        let v1 = if d.v.len > 1 { d.v.c[1] } else { F2::ZERO };

        let tv0 = v0.double();
        let tv1 = v1.double();
        let inv1 = tv1.neg();
        let inv0 = tv0.sub(tv1.mul(u1));
        let r = tv0.mul(inv0).add(tv1.sqr().mul(u0));
        if r.is_zero() {
            return None;
        }
        let f4 = self.g5.c[4];
        let f3 = self.g5.c[3];
        let f2 = self.g5.c[2];
        let k2 = f4.sub(u1);
        let k1 = f3.sub(u0).sub(u1.mul(k2));
        let k0 = f2.sub(v1.sqr()).sub(u0.mul(k2)).sub(u1.mul(k1));
        let u1_sq = u1.sqr();
        let kp1 = k1.sub(u1.mul(k2)).add(u1_sq.sub(u0));
        let kp0 = k0.sub(u0.mul(k2)).add(u1.mul(u0));

        let w2_v = inv0.mul(kp0);
        let w3_v = inv1.mul(kp1);
        let sp1 = inv0.add(inv1).mul(kp0.add(kp1)).sub(w2_v).sub(w3_v).sub(u1.mul(w3_v));
        let sp0 = w2_v.sub(u0.mul(w3_v));
        if sp1.is_zero() {
            return None;
        }
        let w1 = r.mul(sp1).inv(); // ONLY 1 inversion!
        let w2 = r.mul(w1);        // 1 / sp1
        let s1 = sp1.sqr().mul(w1);
        let w4 = r.mul(w2);        // 1 / s1
        let w5 = w4.sqr();         // 1 / s1^2
        let s00 = sp0.mul(w2);

        let up1 = s00.double().sub(w5);
        let up0 = s00.sqr()
            .add(w4.mul(v1).double())
            .add(w5.mul(u1.double().sub(f4)));

        let l2 = u1.add(s00);
        let l1 = u0.add(s00.mul(u1));
        let l0 = s00.mul(u0);
        let t = l2.sub(up1);
        let vp1 = s1.mul(l1.sub(up0).sub(up1.mul(t))).add(v1).neg();
        let vp0 = s1.mul(l0.sub(up0.mul(t))).add(v0).neg();

        // Exact Miller cubic v_comp(x) = s1*(x^3 + l2*x^2 + l1*x + l0) + (v1*x + v0)
        let vk = [
            s1.mul(l0).add(v0),
            s1.mul(l1).add(v1),
            s1.mul(l2),
            s1,
        ];
        let res = Div {
            u: Poly::from_slice(&[up0, up1, F2::ONE]),
            v: Poly::from_slice(&[vp0, vp1]),
        };
        Some((res, vk))
    }

    /// 2-way Shamir simultaneous multi-scalar mul: a*P + b*Q in ONE projective doubling+add chain (ONLY 1 inv!).
    pub fn multi_mul_2(&self, a: U256, p: &Div, b: U256, q: &Div) -> Div {
        let bits = a.bit_len().max(b.bit_len());
        if bits == 0 {
            return self.id.clone();
        }
        let pq = self.add(p, q);
        let to_aff = |d: &Div| -> Option<[F2; 4]> {
            if d.u.len == 3 {
                Some([d.u.c[0], d.u.c[1], d.v.c[0], if d.v.len > 1 { d.v.c[1] } else { F2::ZERO }])
            } else {
                None
            }
        };
        let tbl_div = [p, q, &pq];
        let tbl_aff = [to_aff(p), to_aff(q), to_aff(&pq)];
        let mut r_proj: Option<[F2; 5]> = None;
        let mut r_aff = self.id.clone();

        for bit in (0..bits).rev() {
            if let Some(rp) = r_proj {
                if let Some(nxt) = self.dbl_proj_step(rp) {
                    r_proj = Some(nxt);
                } else {
                    r_aff = self.proj_to_div(rp);
                    r_aff = self.dbl(&r_aff);
                    r_proj = to_aff(&r_aff).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
                }
            } else {
                r_aff = self.dbl(&r_aff);
                r_proj = to_aff(&r_aff).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
            }
            let mask = (a.get_bit(bit) as usize) | ((b.get_bit(bit) as usize) << 1);
            if mask != 0 {
                let idx = mask - 1;
                if let (Some(rp), Some(qa)) = (r_proj, tbl_aff[idx]) {
                    if let Some(nxt) = self.add_proj_affine(rp, qa) {
                        r_proj = Some(nxt);
                    } else {
                        r_aff = self.add(&self.proj_to_div(rp), tbl_div[idx]);
                        r_proj = to_aff(&r_aff).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
                    }
                } else {
                    if let Some(rp) = r_proj.take() {
                        r_aff = self.proj_to_div(rp);
                    }
                    r_aff = self.add(&r_aff, tbl_div[idx]);
                    r_proj = to_aff(&r_aff).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
                }
            }
        }
        if let Some(rp) = r_proj {
            self.proj_to_div(rp)
        } else {
            r_aff
        }
    }

    /// Precompute 16-entry Shamir LUT once for repeated 4-way MSMs on the same basis!
    pub fn build_lut_4(&self, pts: &[Div; 4]) -> Vec<Div> {
        let mut lut: Vec<Div> = vec![self.id.clone(); 16];
        for mask in 1usize..16 {
            let lsb = mask & mask.wrapping_neg();
            let j = lsb.trailing_zeros() as usize;
            lut[mask] = self.add(&lut[mask ^ lsb], &pts[j]);
        }
        lut
    }

    /// 4-way Shamir simultaneous multi-scalar mul using precomputed LUT in projective coords (ONLY 1 inv!).
    pub fn multi_mul_4_lut(&self, c: [U256; 4], lut: &[Div]) -> Div {
        let bits = c[0]
            .bit_len()
            .max(c[1].bit_len())
            .max(c[2].bit_len())
            .max(c[3].bit_len());
        if bits == 0 {
            return self.id.clone();
        }
        let to_aff = |d: &Div| -> Option<[F2; 4]> {
            if d.u.len == 3 {
                Some([d.u.c[0], d.u.c[1], d.v.c[0], if d.v.len > 1 { d.v.c[1] } else { F2::ZERO }])
            } else {
                None
            }
        };
        let lut_aff: [Option<[F2; 4]>; 16] = std::array::from_fn(|i| to_aff(&lut[i]));
        let mut r_proj: Option<[F2; 5]> = None;
        let mut r_aff = self.id.clone();
        for bit in (0..bits).rev() {
            if let Some(rp) = r_proj {
                if let Some(nxt) = self.dbl_proj_step(rp) {
                    r_proj = Some(nxt);
                } else {
                    r_aff = self.dbl(&self.proj_to_div(rp));
                    r_proj = to_aff(&r_aff).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
                }
            } else {
                r_aff = self.dbl(&r_aff);
                r_proj = to_aff(&r_aff).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
            }
            let mask = (c[0].get_bit(bit) as usize)
                | ((c[1].get_bit(bit) as usize) << 1)
                | ((c[2].get_bit(bit) as usize) << 2)
                | ((c[3].get_bit(bit) as usize) << 3);
            if mask != 0 {
                if let (Some(rp), Some(qa)) = (r_proj, lut_aff[mask]) {
                    if let Some(nxt) = self.add_proj_affine(rp, qa) {
                        r_proj = Some(nxt);
                    } else {
                        r_aff = self.add(&self.proj_to_div(rp), &lut[mask]);
                        r_proj = to_aff(&r_aff).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
                    }
                } else {
                    if let Some(rp) = r_proj.take() {
                        r_aff = self.proj_to_div(rp);
                    }
                    r_aff = self.add(&r_aff, &lut[mask]);
                    r_proj = to_aff(&r_aff).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
                }
            }
        }
        if let Some(rp) = r_proj {
            self.proj_to_div(rp)
        } else {
            r_aff
        }
    }

    #[allow(dead_code)]
    pub fn multi_mul_4(&self, c: [U256; 4], pts: &[Div; 4]) -> Div {
        let lut = self.build_lut_4(pts);
        self.multi_mul_4_lut(c, &lut)
    }

    #[allow(dead_code)]
    pub fn mul_u64(&self, mut n: u64, d: &Div) -> Div {
        if n == 0 {
            return self.id.clone();
        }
        let mut r = self.id.clone();
        let mut base = d.clone();
        while n > 0 {
            if (n & 1) != 0 {
                r = self.add(&r, &base);
            }
            n >>= 1;
            if n > 0 {
                base = self.dbl(&base);
            }
        }
        r
    }

    /// Inversion-free homogenized projective degree-2 doubling `[U0, U1, V0, V1, Z]`:
    /// Exact match with `dbl_fast_deg2` (`u0=U0/Z, u1=U1/Z, v0=V0/Z, v1=V1/Z`), ZERO inversions,
    /// ZERO `Poly` struct overhead! Returns None on degenerate `R == 0` or `SP1 == 0`.
    #[inline]
    fn dbl_proj_step(&self, p: [F2; 5]) -> Option<[F2; 5]> {
        let [u0, u1, v0, v1, z] = p;
        let f4 = self.g5.c[4];
        let f3 = self.g5.c[3];
        let f2 = self.g5.c[2];
        let z2 = z.sqr();
        let tv0 = v0.double();
        let tv1 = v1.double();
        let inv1 = tv1.neg();
        let inv0 = tv0.mul(z).sub(tv1.mul(u1));
        let r = tv0.mul(inv0).add(tv1.sqr().mul(u0));
        if r.is_zero() {
            return None;
        }
        let k2 = f4.mul(z).sub(u1);
        let u0z = u0.mul(z);
        let k1 = f3.mul(z).sub(u0).mul(z).sub(u1.mul(k2));
        let u0k2 = u0.mul(k2);
        let k0 = f2.mul(z2).sub(v1.sqr()).sub(u0k2).mul(z).sub(u1.mul(k1));
        let kp1 = k1.sub(u1.mul(k2)).add(u1.sqr()).sub(u0z);
        let kp0 = k0.add(u1.mul(u0).sub(u0k2).mul(z));

        let w2v = inv0.mul(kp0);
        let w3v = inv1.mul(kp1);
        let a = inv0.mul(kp1).add(inv1.mul(kp0)).sub(u1.mul(w3v));
        if a.is_zero() {
            return None;
        }
        let sp0 = w2v.sub(u0z.mul(w3v));
        let m = a.mul(z);
        let m2 = m.sqr();
        let g = r.mul(z);
        let g2z = g.sqr().mul(z);
        let g2z2 = g2z.mul(z);
        let up1_n = sp0.mul(m).double().sub(g2z2);
        let up0_n = sp0.sqr()
            .add(g.mul(v1).mul(m).double())
            .add(g2z.mul(u1.double().sub(f4.mul(z))));
        let t = u1.mul(a).sub(sp0).mul(m).add(g2z2);
        let l1 = u0.mul(m).add(sp0.mul(u1)).mul(a);
        let l0 = sp0.mul(u0).mul(a);

        let gm = g.mul(m);
        let gmz = gm.mul(z);
        let gm3 = gm.mul(m2);
        let z_new = gm3.mul(z);
        if z_new.is_zero() {
            return None;
        }
        let u1_new = up1_n.mul(gmz);
        let u0_new = up0_n.mul(gmz);
        let v1_new = l1.sub(up0_n).mul(m2).sub(up1_n.mul(t)).add(v1.mul(gm3)).neg();
        let v0_new = l0.mul(m2).sub(up0_n.mul(t)).add(v0.mul(gm3)).neg();
        Some([u0_new, u1_new, v0_new, v1_new, z_new])
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn proj_to_div(&self, p: [F2; 5]) -> Div {
        let iz = p[4].inv();
        Div {
            u: Poly::from_slice(&[p[0].mul(iz), p[1].mul(iz), F2::ONE]),
            v: Poly::from_slice(&[p[2].mul(iz), p[3].mul(iz)]),
        }
    }

    /// Inversion-free mixed projective + affine degree-2 Harley-Lange addition:
    /// `p = [U10, U11, V10, V11, Z]` + affine `q = [u20, u21, v20, v21]` -> `[U0', U1', V0', V1', Z']`!
    /// Exact match with `add_fast_deg2`, ZERO inversions (~2x faster than affine!).
    #[inline]
    pub(crate) fn add_proj_affine(&self, p: [F2; 5], q: [F2; 4]) -> Option<[F2; 5]> {
        let [u10, u11, v10, v11, z] = p;
        let [u20, u21, v20, v21] = q;
        let f4 = self.g5.c[4];

        let z1 = u11.sub(u21.mul(z));
        let z2 = u20.mul(z).sub(u10);
        let z3 = u11.mul(z1).add(z2.mul(z));
        let r = z2.mul(z3).add(z1.sqr().mul(u10));
        if r.is_zero() {
            return None;
        }
        let w0 = v10.sub(v20.mul(z));
        let w1 = v11.sub(v21.mul(z));
        let w2 = z3.mul(w0);
        let w3 = z1.mul(w1);
        let sp1 = z1.mul(w0).mul(z).add(z3.mul(w1)).sub(u11.mul(w3));
        if sp1.is_zero() {
            return None;
        }
        let sp0 = w2.sub(u10.mul(w3));

        let m = sp1;
        let m2 = m.sqr();
        let mz = m.mul(z);
        let mz2 = mz.sqr();
        let mz3 = mz2.mul(mz);
        let r2 = r.sqr();
        let r2z = r2.mul(z);

        let up1_n = sp0.mul(mz).double().sub(r2z).sub(z1.mul(m2));
        let z2_sq = z.sqr();
        let up0_n = sp0.sqr().mul(z2_sq)
            .sub(sp0.mul(mz).mul(z1).double())
            .add(z2.mul(m2).mul(z))
            .add(u11.mul(z1).mul(m2))
            .add(r.mul(mz).mul(v21).mul(z).double())
            .add(r2z.mul(u11.add(u21.sub(f4).mul(z))));

        let l2 = u21.mul(m).add(sp0);
        let l1 = u20.mul(m).add(sp0.mul(u21));
        let l0 = sp0.mul(u20);
        let t = l2.mul(mz).sub(up1_n);

        let r_mz = r.mul(mz);
        let z_new = r.mul(mz3);
        if z_new.is_zero() {
            return None;
        }
        let u1_new = up1_n.mul(r_mz.mul(z));
        let u0_new = up0_n.mul(r_mz);
        let v1_new = l1.mul(mz3)
            .sub(up0_n.mul(m.mul(mz)))
            .sub(up1_n.mul(t.mul(z)))
            .add(v21.mul(z_new))
            .neg();
        let v0_new = l0.mul(mz3)
            .sub(up0_n.mul(t))
            .add(v20.mul(z_new))
            .neg();
        Some([u0_new, u1_new, v0_new, v1_new, z_new])
    }

    /// 2-way projective Shamir 4-way MSM: ZERO inversions inside the loop, ONE batched inv at the end!
    pub fn multi_mul_4_lut_pair(&self, ca: [U256; 4], cb: [U256; 4], lut: &[Div]) -> (Div, Div) {
        let bits = ca[0]
            .bit_len()
            .max(ca[1].bit_len())
            .max(ca[2].bit_len())
            .max(ca[3].bit_len())
            .max(cb[0].bit_len())
            .max(cb[1].bit_len())
            .max(cb[2].bit_len())
            .max(cb[3].bit_len());
        if bits == 0 {
            return (self.id.clone(), self.id.clone());
        }
        let to_aff = |d: &Div| -> Option<[F2; 4]> {
            if d.u.len == 3 {
                Some([d.u.c[0], d.u.c[1], d.v.c[0], if d.v.len > 1 { d.v.c[1] } else { F2::ZERO }])
            } else {
                None
            }
        };
        let lut_aff: [Option<[F2; 4]>; 16] = std::array::from_fn(|i| to_aff(&lut[i]));
        let mut pa: Option<[F2; 5]> = None;
        let mut pb: Option<[F2; 5]> = None;
        let mut ra = self.id.clone();
        let mut rb = self.id.clone();

        for bit in (0..bits).rev() {
            if let Some(p) = pa {
                if let Some(nxt) = self.dbl_proj_step(p) {
                    pa = Some(nxt);
                } else {
                    ra = self.dbl(&self.proj_to_div(p));
                    pa = to_aff(&ra).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
                }
            } else {
                ra = self.dbl(&ra);
                pa = to_aff(&ra).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
            }
            if let Some(p) = pb {
                if let Some(nxt) = self.dbl_proj_step(p) {
                    pb = Some(nxt);
                } else {
                    rb = self.dbl(&self.proj_to_div(p));
                    pb = to_aff(&rb).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
                }
            } else {
                rb = self.dbl(&rb);
                pb = to_aff(&rb).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
            }

            let ma = (ca[0].get_bit(bit) as usize)
                | ((ca[1].get_bit(bit) as usize) << 1)
                | ((ca[2].get_bit(bit) as usize) << 2)
                | ((ca[3].get_bit(bit) as usize) << 3);
            let mb = (cb[0].get_bit(bit) as usize)
                | ((cb[1].get_bit(bit) as usize) << 1)
                | ((cb[2].get_bit(bit) as usize) << 2)
                | ((cb[3].get_bit(bit) as usize) << 3);

            if ma != 0 {
                if let (Some(p), Some(qa)) = (pa, lut_aff[ma]) {
                    if let Some(nxt) = self.add_proj_affine(p, qa) {
                        pa = Some(nxt);
                    } else {
                        ra = self.add(&self.proj_to_div(p), &lut[ma]);
                        pa = to_aff(&ra).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
                    }
                } else {
                    if let Some(p) = pa.take() {
                        ra = self.proj_to_div(p);
                    }
                    ra = self.add(&ra, &lut[ma]);
                    pa = to_aff(&ra).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
                }
            }
            if mb != 0 {
                if let (Some(p), Some(qb)) = (pb, lut_aff[mb]) {
                    if let Some(nxt) = self.add_proj_affine(p, qb) {
                        pb = Some(nxt);
                    } else {
                        rb = self.add(&self.proj_to_div(p), &lut[mb]);
                        pb = to_aff(&rb).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
                    }
                } else {
                    if let Some(p) = pb.take() {
                        rb = self.proj_to_div(p);
                    }
                    rb = self.add(&rb, &lut[mb]);
                    pb = to_aff(&rb).map(|t| [t[0], t[1], t[2], t[3], F2::ONE]);
                }
            }
        }
        match (pa, pb) {
            (Some(a), Some(b)) => {
                let inv_ab = a[4].mul(b[4]).inv();
                let iza = inv_ab.mul(b[4]);
                let izb = inv_ab.mul(a[4]);
                (
                    Div {
                        u: Poly::from_slice(&[a[0].mul(iza), a[1].mul(iza), F2::ONE]),
                        v: Poly::from_slice(&[a[2].mul(iza), a[3].mul(iza)]),
                    },
                    Div {
                        u: Poly::from_slice(&[b[0].mul(izb), b[1].mul(izb), F2::ONE]),
                        v: Poly::from_slice(&[b[2].mul(izb), b[3].mul(izb)]),
                    },
                )
            }
            (Some(a), None) => (self.proj_to_div(a), rb),
            (None, Some(b)) => (ra, self.proj_to_div(b)),
            (None, None) => (ra, rb),
        }
    }

    pub fn mul_pow2(&self, k: usize, d: &Div) -> Div {
        if k == 0 {
            return d.clone();
        }
        if d.u.len == 3 {
            let mut cur = [
                d.u.c[0],
                d.u.c[1],
                d.v.c[0],
                if d.v.len > 1 { d.v.c[1] } else { F2::ZERO },
                F2::ONE,
            ];
            let mut done = 0usize;
            while done < k {
                if let Some(nxt) = self.dbl_proj_step(cur) {
                    cur = nxt;
                    done += 1;
                } else {
                    break;
                }
            }
            let iz = cur[4].inv();
            let mut r = Div {
                u: Poly::from_slice(&[cur[0].mul(iz), cur[1].mul(iz), F2::ONE]),
                v: Poly::from_slice(&[cur[2].mul(iz), cur[3].mul(iz)]),
            };
            for _ in done..k {
                r = self.dbl(&r);
            }
            return r;
        }
        let mut r = d.clone();
        for _ in 0..k {
            r = self.dbl(&r);
        }
        r
    }

    /// Multiply by prime cofactor c (e.g., 45 for P199_C45, 5 for P251_C5).
    #[inline]
    fn mul_c(&self, d: &Div) -> Div {
        self.mul_u64(F2::PRIME_C, d)
    }

    /// Multiply by p + 1 = c * 2^f.
    #[allow(dead_code)]
    pub fn mul_p_plus_1(&self, d: &Div) -> Div {
        let dc = self.mul_c(d);
        self.mul_pow2(F2::PRIME_F, &dc)
    }

    /// Multiply by cofactor (p + 1) / 2^k = c * 2^{f - k}.
    pub fn mul_cofactor(&self, k: usize, d: &Div) -> Div {
        let dc = self.mul_c(d);
        self.mul_pow2(F2::PRIME_F - k, &dc)
    }

    /// Cantor addition optionally collecting Miller rational function factors.
    pub fn add_with_fn(
        &self,
        d1: &Div,
        d2: &Div,
        record_fn: bool,
    ) -> (Div, Option<Poly>, Vec<(Poly, Poly)>) {
        let (d1g, e1, e2_) = d1.u.xgcd(&d2.u);
        let (d, c1, c2) = d1g.xgcd(&d1.v.add(&d2.v));
        let s1 = c1.mul(&e1);
        let s2 = c1.mul(&e2_);
        let s3 = c2;
        let mut u = d1.u.mul(&d2.u).divmod(&d.mul(&d)).0;
        let v_num = s1.mul(&d1.u).mul(&d2.v)
            .add(&s2.mul(&d2.u).mul(&d1.v))
            .add(&s3.mul(&d1.v.mul(&d2.v).add(&self.g5)));
        let mut v = v_num.divmod(&d).0.divmod(&u).1;

        let d_poly = if record_fn && d.deg() >= 1 { Some(d) } else { None };
        let mut fn_pairs = Vec::new();
        while u.deg() > 2 {
            let u_new = self.g5.sub(&v.mul(&v)).divmod(&u).0.make_monic();
            if record_fn {
                fn_pairs.push((v.clone(), u_new.clone()));
            }
            v = v.neg().divmod(&u_new).1;
            u = u_new;
        }
        u = u.make_monic();
        (Div { u, v }, d_poly, fn_pairs)
    }

    pub fn mumford_to_kummer_cf(&self, d: &Div) -> [F2; 4] {
        let deg = d.u.deg();
        if deg == 0 {
            return [F2::ZERO, F2::ZERO, F2::ZERO, F2::ONE];
        }
        let (s_val, p_val, y1y2) = if deg == 1 {
            let u1 = d.u.c[0].neg();
            let x1 = self.r0.add(self.u_scale.mul(u1.inv()));
            let x2 = self.r0;
            (x1.add(x2), x1.mul(x2), F2::ZERO)
        } else {
            let u0 = d.u.c[0];
            let u1_c = d.u.c[1];
            let v0 = d.v.c[0];
            let v1 = if d.v.len > 1 { d.v.c[1] } else { F2::ZERO };
            let inv_u0 = u0.inv();
            let s_w = u1_c.mul(self.u_scale).mul(inv_u0).neg();
            let p_w = self.u_scale.sqr().mul(inv_u0);
            let s_val = s_w.add(self.r0.double());
            let p_val = p_w.add(self.r0.mul(s_w)).add(self.r0.sqr());
            let yy_big = v1.sqr().mul(u0).sub(v1.mul(v0).mul(u1_c)).add(v0.sqr());
            let d_fac = self.twist_delta.unwrap_or(F2::ONE);
            let y1y2 = d_fac.mul(self.lead.sqr()).mul(yy_big).mul(inv_u0.sqr().mul(inv_u0));
            (s_val, p_val, y1y2)
        };
        let f0 = self.f6.c[0];
        let f1 = self.f6.c[1];
        let f3 = self.f6.c[3];
        let f5 = self.f6.c[5];
        let p2 = p_val.sqr();
        let big_f0 = f0.double()
            .add(f1.mul(s_val))
            .add(f3.mul(s_val.mul(p_val)))
            .add(f5.mul(s_val.mul(p2)))
            .add(p2.mul(p_val).double());
        let disc_u = s_val.sqr().sub(p_val.mul4());
        [disc_u, s_val.mul(disc_u), p_val.mul(disc_u), big_f0.sub(y1y2.double())]
    }

    pub fn kummer_cf_to_mumford(&self, k: [F2; 4]) -> Option<Div> {
        let (k1, k2, k3, k4) = (k[0], k[1], k[2], k[3]);
        if k1.is_zero() && k2.is_zero() && k3.is_zero() {
            return Some(self.id.clone());
        }
        if k1.is_zero() {
            return None;
        }
        // val_r0 = r0^2 - (k2/k1)*r0 + k3/k1 = num_vr / k1 -> batch inv_k1 and inv_vr = k1 / num_vr in ONE inv!
        let num_vr = k1.mul(self.r0.sqr()).sub(k2.mul(self.r0)).add(k3);
        if num_vr.is_zero() {
            return None;
        }
        let inv_prod = k1.mul(num_vr).inv();
        let inv_k1 = inv_prod.mul(num_vr);
        let inv_vr = k1.sqr().mul(inv_prod);
        let s_val = k2.mul(inv_k1);
        let p_val = k3.mul(inv_k1);
        let u1_c = self.r0.double().sub(s_val).mul(self.u_scale).mul(inv_vr);
        let u0_c = self.u_scale.sqr().mul(inv_vr);
        let u_poly = Poly::from_slice(&[u0_c, u1_c, F2::ONE]);

        let f0 = self.f6.c[0];
        let f1 = self.f6.c[1];
        let f3 = self.f6.c[3];
        let f5 = self.f6.c[5];
        let p2 = p_val.sqr();
        let big_f0 = f0.double()
            .add(f1.mul(s_val))
            .add(f3.mul(s_val.mul(p_val)))
            .add(f5.mul(s_val.mul(p2)))
            .add(p2.mul(p_val).double());
        let disc_u = s_val.sqr().sub(p_val.mul4());
        let y1y2 = big_f0.sub(disc_u.mul(k4.mul(inv_k1))).mul(F2::inv2());
        let target_yy = y1y2.mul(u0_c.sqr().mul(u0_c)).mul(self.inv_d_lead_sq);

        let (_, rem) = self.g5.divmod(&u_poly);
        let g0 = rem.c[0];
        let g1 = if rem.len > 1 { rem.c[1] } else { F2::ZERO };
        let denom = u0_c.mul4().sub(u1_c.sqr());
        let numer = target_yy.sub(g0).double().add(u1_c.mul(g1));
        if denom.is_zero() {
            return None;
        }
        let (v0, v1) = if numer.is_zero() {
            (g0.sqrt()?, F2::ZERO)
        } else {
            // Batch (denom, numer) into ONE inv: 1/(2*v1) = v1 * denom / (2 * numer)!
            let inv_dn = denom.mul(numer).inv();
            let inv_denom = inv_dn.mul(numer);
            let inv_numer = inv_dn.mul(denom);
            let v1_sq = numer.mul(inv_denom);
            let v1 = v1_sq.sqrt()?;
            let inv_2v1 = v1.mul(denom).mul(inv_numer).mul(F2::inv2());
            let v0 = g1.add(u1_c.mul(v1_sq)).mul(inv_2v1);
            (v0, v1)
        };
        let v_poly = Poly::from_slice(&[v0, v1]);
        Some(Div { u: u_poly, v: v_poly })
    }

    pub fn phi_on_jac(&self, ph: F2, ph_bar: F2, d: &Div) -> Option<Div> {
        if *d == self.id {
            return Some(self.id.clone());
        }
        let k_d = self.mumford_to_kummer_cf(d);
        let k_phi = phi_cf_fp2(self.a, self.b, ph, k_d);
        let k_invphi = phi_cf_fp2(self.a, self.b, ph_bar, k_d);
        let p_cand = self.kummer_cf_to_mumford(k_phi)?;
        if proj_eq4(self.mumford_to_kummer_cf(&self.add(&p_cand, d)), k_invphi) {
            return Some(p_cand);
        }
        let p_neg = self.neg(&p_cand);
        if proj_eq4(self.mumford_to_kummer_cf(&self.add(&p_neg, d)), k_invphi) {
            return Some(p_neg);
        }
        None
    }

    /// Shared Miller loop for 2^k-torsion point P evaluated at multiple divisors (Harley-Lange fast path!).
    pub fn miller_2pow_multi(&self, p: &Div, k_exp: usize, eval_divs: &[&Div]) -> Option<Vec<F2>> {
        // Fast resultant Res(x^2 + u1*x + u0, c3*x^3 + c2*x^2 + c1*x + c0) with ZERO inversions!
        // Note: mod (x^2 + u1*x + u0): x^2 = -u1*x - u0, x^3 = (u1^2 - u0)*x + u1*u0
        // => cubic reduces to A*x + B; Res(x^2 + u1*x + u0, A*x + B) = B^2 - u1*A*B + u0*A^2!
        let res_quad_cubic = |u0: F2, u1: F2, c0: F2, c1: F2, c2: F2, c3: F2| -> F2 {
            let a_lin = c1.sub(c2.mul(u1)).add(c3.mul(u1.sqr().sub(u0)));
            let b_lin = c0.sub(c2.mul(u0)).add(c3.mul(u1.mul(u0)));
            b_lin.sqr().sub(u1.mul(a_lin).mul(b_lin)).add(u0.mul(a_lin.sqr()))
        };
        let res_quad_quad = |u0: F2, u1: F2, w0: F2, w1: F2| -> F2 {
            // Res(x^2 + u1*x + u0, x^2 + w1*x + w0) = Res(u, (w1-u1)*x + (w0-u0))
            let a_lin = w1.sub(u1);
            let b_lin = w0.sub(u0);
            b_lin.sqr().sub(u1.mul(a_lin).mul(b_lin)).add(u0.mul(a_lin.sqr()))
        };

        let m = eval_divs.len();
        let mut nums = vec![F2::ONE; m];
        let mut dens = vec![F2::ONE; m];
        let mut t = p.clone();
        for _ in 0..k_exp {
            for j in 0..m {
                nums[j] = nums[j].sqr();
                dens[j] = dens[j].sqr();
            }
            if t.u.len == 3 {
                if let Some((t_next, vk)) = self.dbl_fast_deg2(&t) {
                    let uk0 = t_next.u.c[0];
                    let uk1 = t_next.u.c[1];
                    let lead_inf = vk[3].neg();
                    let lead_inf_sq = lead_inf.sqr();
                    for (j, q_eval) in eval_divs.iter().enumerate() {
                        if q_eval.u.len == 3 {
                            let uq0 = q_eval.u.c[0];
                            let uq1 = q_eval.u.c[1];
                            let vq0 = q_eval.v.c[0];
                            let vq1 = if q_eval.v.len > 1 { q_eval.v.c[1] } else { F2::ZERO };
                            // diff_v = (vq1*x + vq0) - (vk3*x^3 + vk2*x^2 + vk1*x + vk0)
                            let nv = res_quad_cubic(uq0, uq1, vq0.sub(vk[0]), vq1.sub(vk[1]), vk[2].neg(), vk[3].neg());
                            let dv = res_quad_quad(uq0, uq1, uk0, uk1);
                            nums[j] = nums[j].mul(nv);
                            dens[j] = dens[j].mul(dv).mul(lead_inf_sq);
                        } else {
                            let vk_p = Poly::from_slice(&vk);
                            let diff_v = q_eval.v.sub(&vk_p);
                            nums[j] = nums[j].mul(poly_res(&q_eval.u, &diff_v));
                            dens[j] = dens[j].mul(poly_res(&q_eval.u, &t_next.u));
                            for _ in 0..q_eval.u.deg() {
                                dens[j] = dens[j].mul(lead_inf);
                            }
                        }
                    }
                    t = t_next;
                    continue;
                }
            }
            let (t_next, d_poly, fn_pairs) = self.add_with_fn(&t, &t, true);
            t = t_next;
            for (j, q_eval) in eval_divs.iter().enumerate() {
                let deg_q = q_eval.u.deg();
                if let Some(ref dp) = d_poly {
                    nums[j] = nums[j].mul(poly_res(&q_eval.u, dp));
                }
                for (vk, uk) in &fn_pairs {
                    let diff_v = q_eval.v.sub(vk);
                    nums[j] = nums[j].mul(poly_res(&q_eval.u, &diff_v));
                    dens[j] = dens[j].mul(poly_res(&q_eval.u, uk));
                    if vk.deg() == 3 {
                        let lead_inf = vk.c[3].neg();
                        for _ in 0..deg_q {
                            dens[j] = dens[j].mul(lead_inf);
                        }
                    }
                }
            }
        }
        if t != self.id {
            return None;
        }
        let mut out = Vec::with_capacity(m);
        for j in 0..m {
            if dens[j].is_zero() {
                return None;
            }
            out.push(nums[j].mul(dens[j].inv()));
        }
        Some(out)
    }

    /// 3-way lockstep Miller loop for `weil_p_with_q_and_phiq`:
    /// Runs all 3 independent `k_exp`-step Miller loops (`p`, `q`, `phi_q`) in lockstep,
    /// batching all 3 doubling inversions into ONE `F2::inv` per step (eliminates 144 F_{p^2} invs/curve!)
    /// and operating directly on `[F2; 4]` affine tuples (ZERO 1.2KB `Poly` copies inside the loop!).
    pub fn weil_p_with_q_and_phiq(&self, p: &Div, q: &Div, phi_q: &Div, k_exp: usize) -> Option<(F2, F2)> {
        if p.u.len == 3 && q.u.len == 3 && phi_q.u.len == 3 && k_exp >= 2 {
            let to_tup = |d: &Div| -> [F2; 4] {
                [d.u.c[0], d.u.c[1], d.v.c[0], if d.v.len > 1 { d.v.c[1] } else { F2::ZERO }]
            };
            let res_quad_cubic = |u0: F2, u1: F2, c0: F2, c1: F2, c2: F2, c3: F2| -> F2 {
                let a_lin = c1.sub(c2.mul(u1)).add(c3.mul(u1.sqr().sub(u0)));
                let b_lin = c0.sub(c2.mul(u0)).add(c3.mul(u1.mul(u0)));
                b_lin.sqr().sub(u1.mul(a_lin).mul(b_lin)).add(u0.mul(a_lin.sqr()))
            };
            let res_quad_quad = |u0: F2, u1: F2, w0: F2, w1: F2| -> F2 {
                let a_lin = w1.sub(u1);
                let b_lin = w0.sub(u0);
                b_lin.sqr().sub(u1.mul(a_lin).mul(b_lin)).add(u0.mul(a_lin.sqr()))
            };

            let tp = to_tup(p);
            let tq = to_tup(q);
            let tphiq = to_tup(phi_q);
            let mut cur = [tp, tq, tphiq];
            // 4 (num, den) accumulators: [fp(q), fp(phi_q), fq(p), fphiq(p)]
            let mut nums = [F2::ONE; 4];
            let mut dens = [F2::ONE; 4];
            let f4 = self.g5.c[4];
            let f3 = self.g5.c[3];
            let f2 = self.g5.c[2];

            let mut done = 0usize;
            while done + 1 < k_exp {
                let mut prep = [(F2::ZERO, F2::ZERO, F2::ZERO, F2::ZERO); 3];
                let mut step_ok = true;
                for lane in 0..3 {
                    let [u0, u1, v0, v1] = cur[lane];
                    let tv0 = v0.double();
                    let tv1 = v1.double();
                    let inv1 = tv1.neg();
                    let inv0 = tv0.sub(tv1.mul(u1));
                    let r = tv0.mul(inv0).add(tv1.sqr().mul(u0));
                    if r.is_zero() {
                        step_ok = false;
                        break;
                    }
                    let k2 = f4.sub(u1);
                    let k1 = f3.sub(u0).sub(u1.mul(k2));
                    let k0 = f2.sub(v1.sqr()).sub(u0.mul(k2)).sub(u1.mul(k1));
                    let kp1 = k1.sub(u1.mul(k2)).add(u1.sqr().sub(u0));
                    let kp0 = k0.sub(u0.mul(k2)).add(u1.mul(u0));
                    let w2_v = inv0.mul(kp0);
                    let w3_v = inv1.mul(kp1);
                    let sp1 = inv0.add(inv1).mul(kp0.add(kp1)).sub(w2_v).sub(w3_v).sub(u1.mul(w3_v));
                    let sp0 = w2_v.sub(u0.mul(w3_v));
                    if sp1.is_zero() {
                        step_ok = false;
                        break;
                    }
                    prep[lane] = (r, sp1, sp0, r.mul(sp1));
                }
                if !step_ok {
                    break;
                }
                // Single 3-way Montgomery batch inverse for all 3 Miller loops!
                let p01 = prep[0].3.mul(prep[1].3);
                let inv_012 = p01.mul(prep[2].3).inv();
                let inv_01 = inv_012.mul(prep[2].3);
                let w1s = [inv_01.mul(prep[1].3), inv_01.mul(prep[0].3), inv_012.mul(p01)];

                for k in 0..4 {
                    nums[k] = nums[k].sqr();
                    dens[k] = dens[k].sqr();
                }

                let mut vks = [[F2::ZERO; 4]; 3];
                for lane in 0..3 {
                    let [u0, u1, v0, v1] = cur[lane];
                    let (r, sp1, sp0, _) = prep[lane];
                    let w1 = w1s[lane];
                    let w2 = r.mul(w1);
                    let s1 = sp1.sqr().mul(w1);
                    let w4 = r.mul(w2);
                    let w5 = w4.sqr();
                    let s00 = sp0.mul(w2);
                    let up1 = s00.double().sub(w5);
                    let up0 = s00.sqr().add(w4.mul(v1).double()).add(w5.mul(u1.double().sub(f4)));
                    let l2 = u1.add(s00);
                    let l1 = u0.add(s00.mul(u1));
                    let l0 = s00.mul(u0);
                    let t = l2.sub(up1);
                    let vp1 = s1.mul(l1.sub(up0).sub(up1.mul(t))).add(v1).neg();
                    let vp0 = s1.mul(l0.sub(up0.mul(t))).add(v0).neg();
                    vks[lane] = [s1.mul(l0).add(v0), s1.mul(l1).add(v1), s1.mul(l2), s1];
                    cur[lane] = [up0, up1, vp0, vp1];
                }
                // Update lane 0 (p evaluated at q and phi_q)
                let li0 = vks[0][3].neg().sqr();
                let uk0 = cur[0];
                nums[0] = nums[0].mul(res_quad_cubic(tq[0], tq[1], tq[2].sub(vks[0][0]), tq[3].sub(vks[0][1]), vks[0][2].neg(), vks[0][3].neg()));
                dens[0] = dens[0].mul(res_quad_quad(tq[0], tq[1], uk0[0], uk0[1])).mul(li0);
                nums[1] = nums[1].mul(res_quad_cubic(tphiq[0], tphiq[1], tphiq[2].sub(vks[0][0]), tphiq[3].sub(vks[0][1]), vks[0][2].neg(), vks[0][3].neg()));
                dens[1] = dens[1].mul(res_quad_quad(tphiq[0], tphiq[1], uk0[0], uk0[1])).mul(li0);
                // Update lane 1 (q evaluated at p)
                let li1 = vks[1][3].neg().sqr();
                let uk1 = cur[1];
                nums[2] = nums[2].mul(res_quad_cubic(tp[0], tp[1], tp[2].sub(vks[1][0]), tp[3].sub(vks[1][1]), vks[1][2].neg(), vks[1][3].neg()));
                dens[2] = dens[2].mul(res_quad_quad(tp[0], tp[1], uk1[0], uk1[1])).mul(li1);
                // Update lane 2 (phi_q evaluated at p)
                let li2 = vks[2][3].neg().sqr();
                let uk2 = cur[2];
                nums[3] = nums[3].mul(res_quad_cubic(tp[0], tp[1], tp[2].sub(vks[2][0]), tp[3].sub(vks[2][1]), vks[2][2].neg(), vks[2][3].neg()));
                dens[3] = dens[3].mul(res_quad_quad(tp[0], tp[1], uk2[0], uk2[1])).mul(li2);

                done += 1;
            }
            // Finish any remaining steps (typically just the last 1-2 steps!) via exact `add_with_fn`
            // without discarding the `done` fast lockstep steps!
            let from_tup = |t: [F2; 4]| Div {
                u: Poly::from_slice(&[t[0], t[1], F2::ONE]),
                v: Poly::from_slice(&[t[2], t[3]]),
            };
            let mut d_lanes = [from_tup(cur[0]), from_tup(cur[1]), from_tup(cur[2])];
            let rem_steps = k_exp - done;
            let finish_lane = |t_cur: &mut Div, evals: &[(&Div, usize)], nums: &mut [F2; 4], dens: &mut [F2; 4]| -> bool {
                for _ in 0..rem_steps {
                    for &(_, idx) in evals {
                        nums[idx] = nums[idx].sqr();
                        dens[idx] = dens[idx].sqr();
                    }
                    let (t_next, d_poly, fn_pairs) = self.add_with_fn(t_cur, t_cur, true);
                    *t_cur = t_next;
                    for &(q_eval, idx) in evals {
                        let deg_q = q_eval.u.deg();
                        if let Some(ref dp) = d_poly {
                            nums[idx] = nums[idx].mul(poly_res(&q_eval.u, dp));
                        }
                        for (vk, uk) in &fn_pairs {
                            let diff_v = q_eval.v.sub(vk);
                            nums[idx] = nums[idx].mul(poly_res(&q_eval.u, &diff_v));
                            dens[idx] = dens[idx].mul(poly_res(&q_eval.u, uk));
                            if vk.deg() == 3 {
                                let lead_inf = vk.c[3].neg();
                                for _ in 0..deg_q {
                                    dens[idx] = dens[idx].mul(lead_inf);
                                }
                            }
                        }
                    }
                }
                *t_cur == self.id
            };
            if finish_lane(&mut d_lanes[0], &[(q, 0), (phi_q, 1)], &mut nums, &mut dens)
                && finish_lane(&mut d_lanes[1], &[(p, 2)], &mut nums, &mut dens)
                && finish_lane(&mut d_lanes[2], &[(p, 3)], &mut nums, &mut dens)
            {
                let d_w1 = dens[0].mul(nums[2]);
                let d_w2 = dens[1].mul(nums[3]);
                if !d_w1.is_zero() && !d_w2.is_zero() {
                    let inv12 = d_w1.mul(d_w2).inv();
                    let w1 = nums[0].mul(dens[2]).mul(inv12.mul(d_w2));
                    let w2 = nums[1].mul(dens[3]).mul(inv12.mul(d_w1));
                    return Some((w1, w2));
                }
            }
        }
        // Fallback to general path
        let fp = self.miller_2pow_multi(p, k_exp, &[q, phi_q])?;
        let fq = self.miller_2pow_multi(q, k_exp, &[p])?[0];
        let fphiq = self.miller_2pow_multi(phi_q, k_exp, &[p])?[0];
        if fq.is_zero() || fphiq.is_zero() {
            return None;
        }
        Some((fp[0].mul(fq.inv()), fp[1].mul(fphiq.inv())))
    }
}

/// Recursive divide-and-conquer Pohlig-Hellman discrete log in mu_{2^k} subset G_{p+1} (up to k <= 256):
/// Exploits norm-1 cyclotomic subgroup: `base_zeta^{-1} == base_zeta.frob()` (ZERO inv!) and `sqr_cyc()`!
pub fn dlog_2pow_fp2_pair(base_zeta: F2, val1: F2, val2: F2, k_exp: usize) -> Option<(U256, U256)> {
    let mut inv_pows = [F2::ONE; 256];
    inv_pows[0] = base_zeta.frob();
    for i in 1..k_exp {
        inv_pows[i] = inv_pows[i - 1].sqr_cyc();
    }
    let neg_one = F2::ONE.neg();

    fn rec(rem: F2, k: usize, off: usize, inv_pows: &[F2; 256], neg_one: F2) -> Option<U256> {
        if k == 0 {
            return if rem == F2::ONE { Some(U256::ZERO) } else { None };
        }
        if k == 1 {
            if rem == F2::ONE {
                return Some(U256::ZERO);
            } else if rem == neg_one {
                return Some(U256::ONE);
            } else {
                return None;
            }
        }
        let half = k / 2;
        let hi_bits = k - half;
        let mut lo_val = rem;
        for _ in 0..hi_bits {
            lo_val = lo_val.sqr_cyc();
        }
        let lo = rec(lo_val, half, off + hi_bits, inv_pows, neg_one)?;
        let mut rem_hi = rem;
        for b in 0..half {
            if lo.get_bit(b) {
                rem_hi = rem_hi.mul(inv_pows[off + b]);
            }
        }
        let hi = rec(rem_hi, hi_bits, off + half, inv_pows, neg_one)?;
        Some(lo.wrapping_add(hi.shl(half)))
    }

    let r1 = rec(val1, k_exp, 0, &inv_pows, neg_one)?;
    let r2 = rec(val2, k_exp, 0, &inv_pows, neg_one)?;
    Some((r1, r2))
}

#[allow(dead_code)]
pub fn dlog_2pow_fp2(base_zeta: F2, val: F2, k_exp: usize) -> Option<U256> {
    dlog_2pow_fp2_pair(base_zeta, val, F2::ONE, k_exp).map(|(r, _)| r)
}

// ============================================================================
// Thomae Rosenhain <-> Level-2 Theta & 16-Point L_{CF -> Th} Matrix
// ============================================================================

pub const G2_ODDS: [(usize, usize); 6] = [(1, 1), (1, 3), (2, 2), (2, 3), (3, 1), (3, 2)];

#[cfg_attr(not(target_arch = "wasm32"), inline(always))]
fn parity4(x: usize) -> bool {
    (x.count_ones() & 1) != 0
}

#[cfg_attr(not(target_arch = "wasm32"), inline(always))]
fn chi3(a: usize, b: usize, c: usize) -> (usize, usize) {
    (
        G2_ODDS[a].0 ^ G2_ODDS[b].0 ^ G2_ODDS[c].0,
        G2_ODDS[a].1 ^ G2_ODDS[b].1 ^ G2_ODDS[c].1,
    )
}

/// Zero-inversion verification that `th4` yields exact Rosenhain `(lam, mu, nu)`.
/// Eliminates up to ~160 F_{p^2} inversions inside `rosenhain_to_g2_theta`!
fn g2_theta_matches_rosenhain(th4: [F2; 4], lam: F2, mu: F2, nu: F2) -> bool {
    let mut u_map = [[F2::ZERO; 4]; 4];
    for a in 0..4 {
        for b in 0..4 {
            if parity4(a & b) {
                continue;
            }
            let mut s = F2::ZERO;
            for u in 0..4 {
                let term = th4[u].mul(th4[u ^ a]);
                s = if parity4(b & u) { s.sub(term) } else { s.add(term) };
            }
            if s.is_zero() {
                return false;
            }
            u_map[a][b] = s;
        }
    }
    let get_u = |p: (usize, usize)| u_map[p.0][p.1];
    let target = [lam, mu, nu];
    for (idx, &x) in [2usize, 3, 4].iter().enumerate() {
        let mut mn = [0usize; 2];
        let mut k = 0;
        for y in [2usize, 3, 4] {
            if y != x {
                mn[k] = y;
                k += 1;
            }
        }
        let (m, n) = (mn[0], mn[1]);
        let den = get_u(chi3(0, 1, m)).mul(get_u(chi3(0, 1, n)));
        let num_e = get_u(chi3(0, x, m)).mul(get_u(chi3(0, x, n)));
        let num_1me = get_u(chi3(1, x, m)).mul(get_u(chi3(1, x, n)));
        let r = target[idx];
        let r_den = r.mul(den);
        if num_e != r_den && num_e != r_den.neg() {
            return false;
        }
        // Check (1 - r)^2 * den^2 == num_1me^2
        if F2::ONE.sub(r).mul(den).sqr() != num_1me.sqr() {
            return false;
        }
    }
    let t_num = get_u(chi3(2, 3, 1)).mul(get_u(chi3(2, 3, 4)));
    let t_den = get_u(chi3(2, 0, 1)).mul(get_u(chi3(2, 0, 4)));
    lam.sub(mu).mul(t_den).sqr() == lam.mul(t_num).sqr()
}

pub fn g2_theta_to_rosenhain(th4: [F2; 4]) -> Option<(F2, F2, F2)> {
    let mut u_map = [[F2::ZERO; 4]; 4];
    for a in 0..4 {
        for b in 0..4 {
            if parity4(a & b) {
                continue;
            }
            let mut s = F2::ZERO;
            for u in 0..4 {
                let term = th4[u].mul(th4[u ^ a]);
                s = if parity4(b & u) { s.sub(term) } else { s.add(term) };
            }
            if s.is_zero() {
                return None;
            }
            u_map[a][b] = s;
        }
    }
    let get_u = |p: (usize, usize)| u_map[p.0][p.1];
    let mut dens = [F2::ZERO; 3];
    let mut nums_e = [F2::ZERO; 3];
    let mut nums_1me = [F2::ZERO; 3];
    for (idx, &x) in [2usize, 3, 4].iter().enumerate() {
        let mut mn = [0usize; 2];
        let mut k = 0;
        for y in [2usize, 3, 4] {
            if y != x {
                mn[k] = y;
                k += 1;
            }
        }
        let (m, n) = (mn[0], mn[1]);
        dens[idx] = get_u(chi3(0, 1, m)).mul(get_u(chi3(0, 1, n)));
        nums_e[idx] = get_u(chi3(0, x, m)).mul(get_u(chi3(0, x, n)));
        nums_1me[idx] = get_u(chi3(1, x, m)).mul(get_u(chi3(1, x, n)));
    }
    // Single 3-way batch inversion instead of 5 separate inversions!
    let p01 = dens[0].mul(dens[1]);
    let inv_all = p01.mul(dens[2]).inv();
    let inv_01 = inv_all.mul(dens[2]);
    let inv_dens = [
        inv_01.mul(dens[1]),
        inv_01.mul(dens[0]),
        inv_all.mul(p01),
    ];
    let mut roots = [F2::ZERO; 3];
    for idx in 0..3 {
        let cand = nums_e[idx].mul(inv_dens[idx]);
        let rhs_sq = nums_1me[idx].mul(inv_dens[idx]).sqr();
        if F2::ONE.sub(cand).sqr() == rhs_sq {
            roots[idx] = cand;
        } else if F2::ONE.add(cand).sqr() == rhs_sq {
            roots[idx] = cand.neg();
        } else {
            return None;
        }
    }
    let (lam, mu, nu) = (roots[0], roots[1], roots[2]);
    let t_num = get_u(chi3(2, 3, 1)).mul(get_u(chi3(2, 3, 4)));
    let t_den = get_u(chi3(2, 0, 1)).mul(get_u(chi3(2, 0, 4)));
    if lam.sub(mu).mul(t_den).sqr() != lam.mul(t_num).sqr() {
        return None;
    }
    Some((lam, mu, nu))
}

pub fn rosenhain_to_g2_theta(lam: F2, mu: F2, nu: F2) -> Option<[F2; 4]> {
    let one_m_lam = F2::ONE.sub(lam);
    let one_m_mu = F2::ONE.sub(mu);
    let one_m_nu = F2::ONE.sub(nu);
    let lam_m_nu = lam.sub(nu);
    let mu_m_nu = mu.sub(nu);
    let a2 = [
        mu.neg().mul(one_m_lam).mul(one_m_nu.mul(lam_m_nu)),
        lam.neg().mul(one_m_mu).mul(one_m_nu.mul(mu_m_nu)),
        lam.mul(nu).mul(lam_m_nu.mul(one_m_mu)),
        mu.mul(nu).mul(mu_m_nu.mul(one_m_lam)),
    ];
    if a2.iter().any(|x| x.is_zero()) {
        return None;
    }
    let inv0 = a2[0].inv();
    let [r1, r2, r3, _] = F2::sqrt_batch_4([
        a2[1].mul(inv0),
        a2[2].mul(inv0),
        a2[3].mul(inv0),
        F2::ONE,
    ])?;
    let a_base = [F2::ONE, r1, r2, r3];
    for sm in 0..8 {
        let a = [
            a_base[0],
            if (sm & 1) != 0 { a_base[1].neg() } else { a_base[1] },
            if (sm & 2) != 0 { a_base[2].neg() } else { a_base[2] },
            if (sm & 4) != 0 { a_base[3].neg() } else { a_base[3] },
        ];
        let t2 = [
            a[0].add(a[1]).add(a[2].add(a[3])),
            a[0].sub(a[1]).add(a[2].sub(a[3])),
            a[0].add(a[1]).sub(a[2].add(a[3])),
            a[0].sub(a[1]).sub(a[2].sub(a[3])),
        ];
        if t2.iter().any(|v| v.is_zero()) {
            continue;
        }
        let it0 = t2[0].inv();
        let Some([s1, s2, s3, _]) = F2::sqrt_batch_4([
            t2[1].mul(it0),
            t2[2].mul(it0),
            t2[3].mul(it0),
            F2::ONE,
        ]) else {
            continue;
        };
        for tm in 0..8 {
            let th = [
                F2::ONE,
                if (tm & 1) != 0 { s1.neg() } else { s1 },
                if (tm & 2) != 0 { s2.neg() } else { s2 },
                if (tm & 4) != 0 { s3.neg() } else { s3 },
            ];
            if g2_theta_matches_rosenhain(th, lam, mu, nu) {
                return Some(th);
            }
        }
    }
    None
}

pub fn mat4_inv(m: [[F2; 4]; 4]) -> Option<[[F2; 4]; 4]> {
    let mut aug = [[F2::ZERO; 8]; 4];
    for r in 0..4 {
        for c in 0..4 {
            aug[r][c] = m[r][c];
        }
        aug[r][4 + r] = F2::ONE;
    }
    for col in 0..4 {
        let piv = (col..4).find(|&r| !aug[r][col].is_zero())?;
        aug.swap(col, piv);
        let inv_p = aug[col][col].inv();
        for j in 0..8 {
            aug[col][j] = aug[col][j].mul(inv_p);
        }
        for r in 0..4 {
            if r != col && !aug[r][col].is_zero() {
                let fac = aug[r][col];
                for j in 0..8 {
                    aug[r][j] = aug[r][j].sub(fac.mul(aug[col][j]));
                }
            }
        }
    }
    let mut out = [[F2::ZERO; 4]; 4];
    for r in 0..4 {
        for c in 0..4 {
            out[r][c] = aug[r][4 + c];
        }
    }
    Some(out)
}

#[inline]
pub fn mat4_vec(m: &[[F2; 4]; 4], v: [F2; 4]) -> [F2; 4] {
    let mut out = [F2::ZERO; 4];
    for r in 0..4 {
        out[r] = m[r][0].mul(v[0]).add(m[r][1].mul(v[1]))
            .add(m[r][2].mul(v[2])).add(m[r][3].mul(v[3]));
    }
    out
}

pub(crate) fn mat4_mul(a: &[[F2; 4]; 4], b: &[[F2; 4]; 4]) -> [[F2; 4]; 4] {
    let mut out = [[F2::ZERO; 4]; 4];
    for r in 0..4 {
        for c in 0..4 {
            out[r][c] = a[r][0].mul(b[0][c]).add(a[r][1].mul(b[1][c]))
                .add(a[r][2].mul(b[2][c])).add(a[r][3].mul(b[3][c]));
        }
    }
    out
}

pub(crate) fn heis2(a_bits: usize, b_bits: usize, v: [F2; 4]) -> [F2; 4] {
    let mut out = [F2::ZERO; 4];
    for u in 0..4 {
        let val = v[u ^ a_bits];
        out[u] = if parity4(b_bits & u) { val.neg() } else { val };
    }
    out
}

/// Build 16-point-certified L_{Th -> CF} from an arbitrary genus-2 theta null `th4_null` and target H_5 curve `(a, b)`!
pub fn build_theta_to_kummer_cf_matrix(th4_null: [F2; 4], a: F2, b: F2, precomp_roots6: Option<[F2; 6]>) -> Option<[[F2; 4]; 4]> {
    let (lam, mu, nu) = g2_theta_to_rosenhain(th4_null)?;
    let f6 = h5_sextic_coeffs(a, b);
    let roots_h5: [F2; 6] = if let Some(r) = precomp_roots6 {
        r
    } else {
        let rv = find_all_roots_fp2_safe(&f6, 40)?;
        if rv.len() != 6 {
            return None;
        }
        [rv[0], rv[1], rv[2], rv[3], rv[4], rv[5]]
    };

    // Match (0, 1, lam, mu, nu, inf) -> ordered 6-tuple (r0, r1, r2, r3, r4, r5) via cross-ratio!
    let mut ordered_roots: Option<[F2; 6]> = None;
    'match_loop: for i0 in 0..6 {
        for i1 in 0..6 {
            if i1 == i0 {
                continue;
            }
            for i5 in 0..6 {
                if i5 == i0 || i5 == i1 {
                    continue;
                }
                let (r0, r1, r5) = (roots_h5[i0], roots_h5[i1], roots_h5[i5]);
                let num_c = r1.sub(r5);
                let den_c = r1.sub(r0);
                if den_c.is_zero() {
                    continue;
                }
                let mut m_lam = None;
                let mut m_mu = None;
                let mut m_nu = None;
                let mut ok = true;
                for k in 0..6 {
                    if k == i0 || k == i1 || k == i5 {
                        continue;
                    }
                    let zk = roots_h5[k];
                    let denom = zk.sub(r5).mul(den_c);
                    if denom.is_zero() {
                        ok = false;
                        break;
                    }
                    // Cross-multiply instead of denom.inv(): ZERO inversions inside the 120-way loop!
                    let lhs = zk.sub(r0).mul(num_c);
                    if lhs == lam.mul(denom) && m_lam.is_none() {
                        m_lam = Some(zk);
                    } else if lhs == mu.mul(denom) && m_mu.is_none() {
                        m_mu = Some(zk);
                    } else if lhs == nu.mul(denom) && m_nu.is_none() {
                        m_nu = Some(zk);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    if let (Some(rl), Some(rm), Some(rn)) = (m_lam, m_mu, m_nu) {
                        ordered_roots = Some([r0, r1, rl, rm, rn, r5]);
                        break 'match_loop;
                    }
                }
            }
        }
    }
    let rr = ordered_roots?;

    let mut pairs: [([F2; 4], [F2; 4]); 16] = [([F2::ZERO; 4], [F2::ZERO; 4]); 16];
    pairs[0] = (th4_null, [F2::ZERO, F2::ZERO, F2::ZERO, F2::ONE]);
    let mut idx = 1usize;
    let f0 = f6.c[0];
    let f1 = f6.c[1];
    let f3 = f6.c[3];
    let f5 = f6.c[5];
    for m in 0..6 {
        for n in (m + 1)..6 {
            let ca = G2_ODDS[m].0 ^ G2_ODDS[n].0;
            let cb = G2_ODDS[m].1 ^ G2_ODDS[n].1;
            let ri = rr[m];
            let rj = rr[n];
            let s = ri.add(rj);
            let p_ = ri.mul(rj);
            let p2 = p_.sqr();
            let big_f0 = f0.double()
                .add(f1.mul(s))
                .add(f3.mul(s.mul(p_)))
                .add(f5.mul(s.mul(p2)))
                .add(p2.mul(p_).double());
            let disc = s.sqr().sub(p_.mul4());
            let cf_pt = [disc, s.mul(disc), p_.mul(disc), big_f0];
            pairs[idx] = (heis2(ca, cb, th4_null), cf_pt);
            idx += 1;
        }
    }

    // Provably general-position 5-tuple {O, (0,1), (1,2), (3,4), (2,3)} = [0, 1, 6, 13, 10]
    // succeeds on the FIRST try (eliminates 4-6 wasted singular mat4_inv calls per curve!).
    let solve_for_5 = |idxs4: [usize; 4], i4: usize| -> Option<[[F2; 4]; 4]> {
        let mut m_th = [[F2::ZERO; 4]; 4];
        let mut m_cf = [[F2::ZERO; 4]; 4];
        for r in 0..4 {
            for c in 0..4 {
                m_th[r][c] = pairs[idxs4[c]].0[r];
                m_cf[r][c] = pairs[idxs4[c]].1[r];
            }
        }
        let inv_th = mat4_inv(m_th)?;
        let inv_cf = mat4_inv(m_cf)?;
        let c_th = mat4_vec(&inv_th, pairs[i4].0);
        let c_cf = mat4_vec(&inv_cf, pairs[i4].1);
        if c_th.iter().any(|x| x.is_zero()) || c_cf.iter().any(|x| x.is_zero()) {
            return None;
        }
        let p01 = c_th[0].mul(c_th[1]);
        let p23 = c_th[2].mul(c_th[3]);
        let inv_all = p01.mul(p23).inv();
        let inv01 = inv_all.mul(p23);
        let inv23 = inv_all.mul(p01);
        let inv_cth = [
            inv01.mul(c_th[1]),
            inv01.mul(c_th[0]),
            inv23.mul(c_th[3]),
            inv23.mul(c_th[2]),
        ];
        let mut m_scaled = [[F2::ZERO; 4]; 4];
        for c in 0..4 {
            let d_c = c_cf[c].mul(inv_cth[c]);
            for r in 0..4 {
                m_scaled[r][c] = m_cf[r][c].mul(d_c);
            }
        }
        let cand = mat4_mul(&m_scaled, &inv_th);
        if pairs.iter().all(|(thp, cfp)| proj_eq4(mat4_vec(&cand, *thp), *cfp)) {
            Some(cand)
        } else {
            None
        }
    };

    if let Some(cand) = solve_for_5([0, 1, 6, 13], 10) {
        return Some(cand);
    }
    for i1 in 1..16 {
        for i2 in (i1 + 1)..16 {
            for i3 in (i2 + 1)..16 {
                for i4 in 1..16 {
                    if i4 == i1 || i4 == i2 || i4 == i3 {
                        continue;
                    }
                    if let Some(cand) = solve_for_5([0, i1, i2, i3], i4) {
                        return Some(cand);
                    }
                }
            }
        }
    }
    None
}

/// Build 16-point-certified L_{CF -> Th} directly from (th4, a, b, ordered_roots6)!
pub fn build_h5_theta_and_l_cf2th(a: F2, b: F2, roots6_sorted: [F2; 6]) -> Option<([F2; 4], [[F2; 4]; 4])> {
    let f6 = h5_sextic_coeffs(a, b);
    let perms: [[usize; 6]; 4] = [
        [0, 1, 2, 3, 4, 5],
        [0, 1, 2, 3, 5, 4],
        [0, 1, 2, 4, 3, 5],
        [0, 1, 3, 2, 4, 5],
    ];
    for perm in perms {
        let rr = [
            roots6_sorted[perm[0]],
            roots6_sorted[perm[1]],
            roots6_sorted[perm[2]],
            roots6_sorted[perm[3]],
            roots6_sorted[perm[4]],
            roots6_sorted[perm[5]],
        ];
        // Batch-invert all 3 mob denominators + (rr[1] - rr[0]) in ONE F_{p^2} inv!
        let d0 = rr[1].sub(rr[0]);
        let d2 = rr[2].sub(rr[5]);
        let d3 = rr[3].sub(rr[5]);
        let d4 = rr[4].sub(rr[5]);
        let p02 = d0.mul(d2);
        let p34 = d3.mul(d4);
        let prod4 = p02.mul(p34);
        if prod4.is_zero() {
            continue;
        }
        let inv4 = prod4.inv();
        let inv02 = inv4.mul(p34);
        let inv34 = inv4.mul(p02);
        let scale = rr[1].sub(rr[5]).mul(inv02.mul(d2));
        let lam = rr[2].sub(rr[0]).mul(scale).mul(inv02.mul(d0));
        let mu = rr[3].sub(rr[0]).mul(scale).mul(inv34.mul(d4));
        let nu = rr[4].sub(rr[0]).mul(scale).mul(inv34.mul(d3));
        let Some(th4) = rosenhain_to_g2_theta(lam, mu, nu) else { continue };

        // Build all 16 matching 2-torsion pairs (th_pt, cf_pt) on X_{a,b}!
        let mut pairs: [([F2; 4], [F2; 4]); 16] = [([F2::ZERO; 4], [F2::ZERO; 4]); 16];
        pairs[0] = (th4, [F2::ZERO, F2::ZERO, F2::ZERO, F2::ONE]);
        let mut idx = 1usize;
        let f0 = f6.c[0];
        let f1 = f6.c[1];
        let f3 = f6.c[3];
        let f5 = f6.c[5];
        for m in 0..6 {
            for n in (m + 1)..6 {
                let ca = G2_ODDS[m].0 ^ G2_ODDS[n].0;
                let cb = G2_ODDS[m].1 ^ G2_ODDS[n].1;
                let ri = rr[m];
                let rj = rr[n];
                let s = ri.add(rj);
                let p_ = ri.mul(rj);
                let p2 = p_.sqr();
                let big_f0 = f0.double()
                    .add(f1.mul(s))
                    .add(f3.mul(s.mul(p_)))
                    .add(f5.mul(s.mul(p2)))
                    .add(p2.mul(p_).double());
                let disc = s.sqr().sub(p_.mul4());
                let cf_pt = [disc, s.mul(disc), p_.mul(disc), big_f0];
                pairs[idx] = (heis2(ca, cb, th4), cf_pt);
                idx += 1;
            }
        }
        // Solve unique PGL_4 projective matrix L_{Th -> CF} from 5 points in general position, verify all 16!
        // Provably general-position [0, 1, 6, 13] + 10 succeeds on the FIRST try!
        let solve_for_5 = |idxs4: [usize; 4], i4: usize| -> Option<[[F2; 4]; 4]> {
            let mut m_th = [[F2::ZERO; 4]; 4];
            let mut m_cf = [[F2::ZERO; 4]; 4];
            for r in 0..4 {
                for c in 0..4 {
                    m_th[r][c] = pairs[idxs4[c]].0[r];
                    m_cf[r][c] = pairs[idxs4[c]].1[r];
                }
            }
            let inv_th = mat4_inv(m_th)?;
            let inv_cf = mat4_inv(m_cf)?;
            let c_th = mat4_vec(&inv_th, pairs[i4].0);
            let c_cf = mat4_vec(&inv_cf, pairs[i4].1);
            if c_th.iter().any(|x| x.is_zero()) || c_cf.iter().any(|x| x.is_zero()) {
                return None;
            }
            let p01 = c_th[0].mul(c_th[1]);
            let p23 = c_th[2].mul(c_th[3]);
            let inv_all = p01.mul(p23).inv();
            let inv01 = inv_all.mul(p23);
            let inv23 = inv_all.mul(p01);
            let inv_cth = [
                inv01.mul(c_th[1]),
                inv01.mul(c_th[0]),
                inv23.mul(c_th[3]),
                inv23.mul(c_th[2]),
            ];
            let mut m_scaled = [[F2::ZERO; 4]; 4];
            for c in 0..4 {
                let d_c = c_cf[c].mul(inv_cth[c]);
                for r in 0..4 {
                    m_scaled[r][c] = m_cf[r][c].mul(d_c);
                }
            }
            let cand = mat4_mul(&m_scaled, &inv_th);
            if pairs.iter().all(|(thp, cfp)| proj_eq4(mat4_vec(&cand, *thp), *cfp)) {
                Some(cand)
            } else {
                None
            }
        };
        let mut l_th2cf: Option<[[F2; 4]; 4]> = solve_for_5([0, 1, 6, 13], 10);
        if l_th2cf.is_none() {
            'outer: for i1 in 1..16 {
                for i2 in (i1 + 1)..16 {
                    for i3 in (i2 + 1)..16 {
                        for i4 in 1..16 {
                            if i4 == i1 || i4 == i2 || i4 == i3 {
                                continue;
                            }
                            if let Some(cand) = solve_for_5([0, i1, i2, i3], i4) {
                                l_th2cf = Some(cand);
                                break 'outer;
                            }
                        }
                    }
                }
            }
        }
        if let Some(l_t2c) = l_th2cf {
            let l_c2t = mat4_inv(l_t2c)?;
            return Some((th4, l_c2t));
        }
    }
    None
}

// ============================================================================
// Canonical System Parameters & Canonical O_5-Symplectic Basis Builder
// ============================================================================

pub struct CanonicalParams {
    pub ph: F2,
    pub ph_bar: F2,
    pub zeta_f: F2,
    pub delta_tw: F2,
}

impl CanonicalParams {
    /// Compute canonical (ph, ph_bar, zeta_f, delta_tw) for the active prime profile!
    pub fn new() -> Self {
        let s5 = F2::canonical_sqrt5_fp();
        let ph = s5.sub(F2::ONE).mul(F2::inv2());
        let ph_bar = F2::ONE.neg().sub(ph);

        // (p^2 - 1) / 2^f = c * (p - 1); x^{p-1} = frob(x) * x^{-1}, then raise to c!
        let mut zeta_f = F2::ZERO;
        for c0 in 1u64..1000 {
            let cand = F2::from_u64_pair(c0, 1);
            let z = cand.frob().mul(cand.inv()).pow_cofactor();
            let mut chk = z;
            for _ in 0..(F2::PRIME_F - 1) {
                chk = chk.sqr();
            }
            if chk != F2::ONE {
                zeta_f = z;
                break;
            }
        }
        assert!(!zeta_f.is_zero());

        let mut delta_tw = F2::ZERO;
        'tw: for c1 in 1u64..100 {
            for c0 in 1u64..100 {
                let cand = F2::from_u64_pair(c0, c1);
                if cand.sqrt().is_none() {
                    delta_tw = cand;
                    break 'tw;
                }
            }
        }
        assert!(!delta_tw.is_zero());
        Self { ph, ph_bar, zeta_f, delta_tw }
    }
}

pub struct CanonicalBasis {
    pub jac: H5Jac,
    pub basis4: [Div; 4], // [P, Phi(P), Q_norm, Phi(Q_norm)]
    pub ord4: [Div; 4],   // 2^{e_ver - 1} * basis4 (order-4 points for ZERO-doubling Step 0/1!)
    pub th4_null: [F2; 4],
    pub l_cf2th: [[F2; 4]; 4],
}

fn sample_canonical_div(jac: &H5Jac, ctr: u64) -> Option<Div> {
    let x1 = F2::from_u64_pair(ctr, 3 * ctr + 7);
    let val = jac.g5.eval(x1);
    let mut y1 = val.sqrt()?;
    if y1.is_zero() {
        return None;
    }
    let ny1 = y1.neg();
    if ny1.cmp_canonical(y1) == Ordering::Less {
        y1 = ny1;
    }
    Some(Div {
        u: Poly::from_slice(&[x1.neg(), F2::ONE]),
        v: Poly::from_slice(&[y1]),
    })
}

pub fn build_canonical_o5_basis(
    a: F2,
    b: F2,
    e_ver: usize,
    params: &CanonicalParams,
) -> Option<CanonicalBasis> {
    let k_exp = e_ver + 1;
    let mut zeta_k = params.zeta_f;
    for _ in 0..(F2::PRIME_F - k_exp) {
        zeta_k = zeta_k.sqr();
    }

    // Combined twist-detection + first canonical P sampling (saves 148 Cantor doublings per curve!).
    let mut jac = H5Jac::new(a, b, None, None)?;
    let roots6 = jac.roots6;
    let mut first_cand: Option<(u64, Div, Div, Div)> = None;
    for ctr in 1u64..200 {
        if let Some(d0) = sample_canonical_div(&jac, ctr) {
            let cand = jac.mul_cofactor(k_exp, &d0);
            let r4 = jac.mul_pow2(e_ver - 1, &cand);
            let t2 = jac.dbl(&r4);
            let chk = jac.dbl(&t2);
            if chk == jac.id {
                first_cand = Some((ctr, cand, r4, t2));
            } else {
                jac = H5Jac::new(a, b, Some(params.delta_tw), Some(roots6))?;
                let mut chk_ok = false;
                for c2 in 1u64..200 {
                    if let Some(dc) = sample_canonical_div(&jac, c2) {
                        let cand2 = jac.mul_cofactor(k_exp, &dc);
                        let r4_2 = jac.mul_pow2(e_ver - 1, &cand2);
                        let t2_2 = jac.dbl(&r4_2);
                        let chk2 = jac.dbl(&t2_2);
                        if chk2 == jac.id {
                            chk_ok = true;
                            first_cand = Some((c2, cand2, r4_2, t2_2));
                        }
                        break;
                    }
                }
                if !chk_ok {
                    return None;
                }
            }
            break;
        }
    }

    let mut p_opt: Option<(Div, Div, Div, Div, Div, Div, Div, u64)> = None;
    let mut start_ctr = 1u64;
    if let Some((c1, cand, r4_p, t2)) = first_cand {
        if t2 != jac.id && cand.u.len == 3 && !cand.u.c[0].is_zero() {
            let phi_p = jac.phi_on_jac(params.ph, params.ph_bar, &cand)?;
            // Fast endomorphism shortcut: 2^{e-1}*Phi(P) == Phi(2^{e-1}*P) (saves 70 doublings!)
            let r4_phip = if r4_p.u.len == 3 && !r4_p.u.c[0].is_zero() {
                jac.phi_on_jac(params.ph, params.ph_bar, &r4_p)
                    .unwrap_or_else(|| jac.mul_pow2(e_ver - 1, &phi_p))
            } else {
                jac.mul_pow2(e_ver - 1, &phi_p)
            };
            let t_phip = jac.dbl(&r4_phip);
            let t_sum = jac.add(&t2, &t_phip);
            p_opt = Some((cand, phi_p, r4_p, r4_phip, t2, t_phip, t_sum, c1 + 1));
        } else {
            start_ctr = c1 + 1;
        }
    }
    if p_opt.is_none() {
        for ctr in start_ctr..500 {
            let Some(d_raw) = sample_canonical_div(&jac, ctr) else { continue };
            let cand = jac.mul_cofactor(k_exp, &d_raw);
            let r4_p = jac.mul_pow2(e_ver - 1, &cand);
            let t2 = jac.dbl(&r4_p);
            if t2 == jac.id {
                continue;
            }
            if cand.u.len != 3 || cand.u.c[0].is_zero() {
                continue;
            }
            let phi_p = jac.phi_on_jac(params.ph, params.ph_bar, &cand)?;
            let r4_phip = if r4_p.u.len == 3 && !r4_p.u.c[0].is_zero() {
                jac.phi_on_jac(params.ph, params.ph_bar, &r4_p)
                    .unwrap_or_else(|| jac.mul_pow2(e_ver - 1, &phi_p))
            } else {
                jac.mul_pow2(e_ver - 1, &phi_p)
            };
            let t_phip = jac.dbl(&r4_phip);
            let t_sum = jac.add(&t2, &t_phip);
            p_opt = Some((cand, phi_p, r4_p, r4_phip, t2, t_phip, t_sum, ctr + 1));
            break;
        }
    }
    let (p_pt, phi_p, r4_p, r4_phip, t_p, t_phip, t_sum, next_ctr) = p_opt?;

    let mut q_opt: Option<(Div, Div, Div)> = None;
    for ctr in next_ctr..1000 {
        let Some(d_raw) = sample_canonical_div(&jac, ctr) else { continue };
        let cand = jac.mul_cofactor(k_exp, &d_raw);
        let r4_q = jac.mul_pow2(e_ver - 1, &cand);
        let t2 = jac.dbl(&r4_q);
        if t2 == jac.id || t2 == t_p || t2 == t_phip || t2 == t_sum {
            continue;
        }
        if cand.u.len != 3 || cand.u.c[0].is_zero() {
            continue;
        }
        let phi_q = jac.phi_on_jac(params.ph, params.ph_bar, &cand)?;
        q_opt = Some((cand, phi_q, r4_q));
        break;
    }
    let (q_raw, phi_q_raw, r4_q_raw) = q_opt?;

    // Weil pairing normalization!
    let (w1, w2) = jac.weil_p_with_q_and_phiq(&p_pt, &q_raw, &phi_q_raw, k_exp)?;
    let (a_log, b_log) = dlog_2pow_fp2_pair(zeta_k, w1, w2, k_exp)?;
    let (u_norm, v_norm) = o5_inv_mod_2k((a_log, b_log), k_exp)?;
    let mask = U256::mask_bits(k_exp);
    let mask3 = U256::from_u64(3);
    // 2-way Shamir for Q_norm, then ONE cubic phi_on_jac for Phi(Q_norm)!
    let q_norm = jac.multi_mul_2(u_norm, &q_raw, v_norm, &phi_q_raw);
    let phi_q_norm = if q_norm.u.len == 3 && !q_norm.u.c[0].is_zero() {
        jac.phi_on_jac(params.ph, params.ph_bar, &q_norm)
            .unwrap_or_else(|| jac.multi_mul_2(v_norm, &q_raw, u_norm.wrapping_sub(v_norm).bitand(mask), &phi_q_raw))
    } else {
        jac.multi_mul_2(v_norm, &q_raw, u_norm.wrapping_sub(v_norm).bitand(mask), &phi_q_raw)
    };

    // Order-4 images of Q_norm and Phi(Q_norm) with ZERO extra doubling chains!
    let r4_phiq_raw = if r4_q_raw.u.len == 3 && !r4_q_raw.u.c[0].is_zero() {
        jac.phi_on_jac(params.ph, params.ph_bar, &r4_q_raw)
            .unwrap_or_else(|| jac.mul_pow2(e_ver - 1, &phi_q_raw))
    } else {
        jac.mul_pow2(e_ver - 1, &phi_q_raw)
    };
    let r4_q = jac.multi_mul_2(u_norm.bitand(mask3), &r4_q_raw, v_norm.bitand(mask3), &r4_phiq_raw);
    let r4_phiq = jac.multi_mul_2(
        v_norm.bitand(mask3),
        &r4_q_raw,
        u_norm.wrapping_sub(v_norm).bitand(mask3),
        &r4_phiq_raw,
    );

    let (th4_null, l_cf2th) = build_h5_theta_and_l_cf2th(a, b, roots6)?;
    Some(CanonicalBasis {
        jac,
        basis4: [p_pt, phi_p, q_norm, phi_q_norm],
        ord4: [r4_p, r4_phip, r4_q, r4_phiq],
        th4_null,
        l_cf2th,
    })
}
