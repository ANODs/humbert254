//! Fast `#![forbid(unsafe_code)]` degree-64 polynomial arithmetic over `F_{p^2}`:
//!   - 2-level Karatsuba (`64 -> 32 -> 16`) squaring & multiplication with lazy-reduced `WideFp2Acc`
//!   - Precomputed Barrett reciprocal `h = rev(f)^{-1} mod X^{63}` with lazy-reduced low-half convolutions
//!   - Exact Brent-Kung Frobenius composition `X^{p^2} mod f_64(X)`
//!   - Exact `gcd(X^{p^2} - X, f_64)` + Cantor-Zassenhaus `F_{p^2}`-rational root finder.

use libh7::field::{FieldExt2, Fp2Mont, PrimeSpec};

use crate::wide_fp2::{PreFp2, WideFp2Acc};

/// Lazy-reduced `16 x 16 -> 31` polynomial product using `PreFp2` Karatsuba triples.
#[inline]
fn poly_mul16<S: PrimeSpec<N>, const N: usize>(
    a: &[Fp2Mont<S, N>],
    b: &[Fp2Mont<S, N>],
    out: &mut [Fp2Mont<S, N>],
) {
    let mut pa = [PreFp2::<S, N>::default(); 16];
    let mut pb = [PreFp2::<S, N>::default(); 16];
    for i in 0..16 {
        pa[i] = PreFp2::from_fp2(a[i]);
        pb[i] = PreFp2::from_fp2(b[i]);
    }
    for k in 0..31usize {
        let i_lo = k.saturating_sub(15);
        let i_hi = k.min(15);
        let mut acc = WideFp2Acc::<N>::zero();
        for i in i_lo..=i_hi {
            let j = k - i;
            acc.mac_precomp(pa[i].val, pa[i].sum, pb[j].val, pb[j].sum);
        }
        out[k] = acc.finish::<S>();
    }
}

/// Lazy-reduced `16 -> 31` polynomial squaring using symmetry (`136` MACs instead of `256`!).
#[inline]
fn poly_sqr16<S: PrimeSpec<N>, const N: usize>(a: &[Fp2Mont<S, N>], out: &mut [Fp2Mont<S, N>]) {
    let mut pa = [PreFp2::<S, N>::default(); 16];
    for i in 0..16 {
        pa[i] = PreFp2::from_fp2(a[i]);
    }
    for k in 0..31usize {
        let i_lo = k.saturating_sub(15);
        let i_hi = k.min(15);
        let mut acc_pair = WideFp2Acc::<N>::zero();
        let mut i = i_lo;
        let mut has_pair = false;
        while i * 2 < k {
            let j = k - i;
            acc_pair.mac_precomp(pa[i].val, pa[i].sum, pa[j].val, pa[j].sum);
            has_pair = true;
            i += 1;
        }
        let mut res = if has_pair { acc_pair.finish::<S>().double() } else { Fp2Mont::ZERO };
        if (k & 1) == 0 && (k / 2) <= i_hi {
            let mid = k / 2;
            res = res.add(a[mid].sqr());
        }
        out[k] = res;
    }
}

/// Karatsuba `32 x 32 -> 63` polynomial product (`3` calls to `poly_mul16`).
fn poly_mul32<S: PrimeSpec<N>, const N: usize>(
    a: &[Fp2Mont<S, N>],
    b: &[Fp2Mont<S, N>],
    out: &mut [Fp2Mont<S, N>],
) {
    let mut z0 = [Fp2Mont::<S, N>::ZERO; 31];
    let mut z2 = [Fp2Mont::<S, N>::ZERO; 31];
    let mut z1 = [Fp2Mont::<S, N>::ZERO; 31];
    let mut as_ = [Fp2Mont::<S, N>::ZERO; 16];
    let mut bs_ = [Fp2Mont::<S, N>::ZERO; 16];
    for i in 0..16 {
        as_[i] = a[i].add(a[16 + i]);
        bs_[i] = b[i].add(b[16 + i]);
    }
    poly_mul16(&a[0..16], &b[0..16], &mut z0);
    poly_mul16(&a[16..32], &b[16..32], &mut z2);
    poly_mul16(&as_, &bs_, &mut z1);
    for x in out.iter_mut().take(63) {
        *x = Fp2Mont::ZERO;
    }
    for i in 0..31 {
        out[i] = out[i].add(z0[i]);
        out[16 + i] = out[16 + i].add(z1[i].sub(z0[i]).sub(z2[i]));
        out[32 + i] = out[32 + i].add(z2[i]);
    }
}

/// Karatsuba `32 -> 63` polynomial squaring (`3` calls to `poly_sqr16`).
fn poly_sqr32<S: PrimeSpec<N>, const N: usize>(a: &[Fp2Mont<S, N>], out: &mut [Fp2Mont<S, N>]) {
    let mut z0 = [Fp2Mont::<S, N>::ZERO; 31];
    let mut z2 = [Fp2Mont::<S, N>::ZERO; 31];
    let mut z1 = [Fp2Mont::<S, N>::ZERO; 31];
    let mut as_ = [Fp2Mont::<S, N>::ZERO; 16];
    for i in 0..16 {
        as_[i] = a[i].add(a[16 + i]);
    }
    poly_sqr16(&a[0..16], &mut z0);
    poly_sqr16(&a[16..32], &mut z2);
    poly_sqr16(&as_, &mut z1);
    for x in out.iter_mut().take(63) {
        *x = Fp2Mont::ZERO;
    }
    for i in 0..31 {
        out[i] = out[i].add(z0[i]);
        out[16 + i] = out[16 + i].add(z1[i].sub(z0[i]).sub(z2[i]));
        out[32 + i] = out[32 + i].add(z2[i]);
    }
}

/// 2-level Karatsuba `64 x 64 -> 127` product (`9` calls to `poly_mul16`).
fn poly_mul64_full<S: PrimeSpec<N>, const N: usize>(
    a: &[Fp2Mont<S, N>; 64],
    b: &[Fp2Mont<S, N>; 64],
) -> [Fp2Mont<S, N>; 127] {
    let mut z0 = [Fp2Mont::<S, N>::ZERO; 63];
    let mut z2 = [Fp2Mont::<S, N>::ZERO; 63];
    let mut z1 = [Fp2Mont::<S, N>::ZERO; 63];
    let mut as_ = [Fp2Mont::<S, N>::ZERO; 32];
    let mut bs_ = [Fp2Mont::<S, N>::ZERO; 32];
    for i in 0..32 {
        as_[i] = a[i].add(a[32 + i]);
        bs_[i] = b[i].add(b[32 + i]);
    }
    poly_mul32(&a[0..32], &b[0..32], &mut z0);
    poly_mul32(&a[32..64], &b[32..64], &mut z2);
    poly_mul32(&as_, &bs_, &mut z1);
    let mut out = [Fp2Mont::<S, N>::ZERO; 127];
    for i in 0..63 {
        out[i] = out[i].add(z0[i]);
        out[32 + i] = out[32 + i].add(z1[i].sub(z0[i]).sub(z2[i]));
        out[64 + i] = out[64 + i].add(z2[i]);
    }
    out
}

/// 2-level Karatsuba `64 -> 127` squaring (`9` calls to `poly_sqr16` = `1,224` lazy MACs!).
fn poly_sqr64_full<S: PrimeSpec<N>, const N: usize>(
    a: &[Fp2Mont<S, N>; 64],
) -> [Fp2Mont<S, N>; 127] {
    let mut z0 = [Fp2Mont::<S, N>::ZERO; 63];
    let mut z2 = [Fp2Mont::<S, N>::ZERO; 63];
    let mut z1 = [Fp2Mont::<S, N>::ZERO; 63];
    let mut as_ = [Fp2Mont::<S, N>::ZERO; 32];
    for i in 0..32 {
        as_[i] = a[i].add(a[32 + i]);
    }
    poly_sqr32(&a[0..32], &mut z0);
    poly_sqr32(&a[32..64], &mut z2);
    poly_sqr32(&as_, &mut z1);
    let mut out = [Fp2Mont::<S, N>::ZERO; 127];
    for i in 0..63 {
        out[i] = out[i].add(z0[i]);
        out[32 + i] = out[32 + i].add(z1[i].sub(z0[i]).sub(z2[i]));
        out[64 + i] = out[64 + i].add(z2[i]);
    }
    out
}

/// Precomputed Barrett modulus context for monic degree-64 polynomial `f(X) = X^64 + sum f_lo[j] X^j`.
pub struct BarrettMod64<S: PrimeSpec<N>, const N: usize> {
    pub f_lo: [Fp2Mont<S, N>; 64],
    f_lo_pre: [PreFp2<S, N>; 64],
    /// `h = rev(f)^{-1} mod X^{63}`, precomputed as `PreFp2` triples!
    h_pre: [PreFp2<S, N>; 63],
}

impl<S: PrimeSpec<N>, const N: usize> BarrettMod64<S, N> {
    pub fn new(f_lo: [Fp2Mont<S, N>; 64]) -> Self {
        let mut f_lo_pre = [PreFp2::<S, N>::default(); 64];
        for i in 0..64 {
            f_lo_pre[i] = PreFp2::from_fp2(f_lo[i]);
        }
        // Compute h[0..63] = rev(f)^{-1} mod X^{63}:
        // rev(f)[0] = 1, rev(f)[j] = f_lo[64 - j] for j = 1..=62.
        let mut h = [Fp2Mont::<S, N>::ZERO; 63];
        let mut h_pre = [PreFp2::<S, N>::default(); 63];
        h[0] = Fp2Mont::ONE;
        h_pre[0] = PreFp2::from_fp2(h[0]);
        for k in 1..63 {
            let mut acc = WideFp2Acc::<N>::zero();
            for j in 1..=k {
                let rf = f_lo_pre[64 - j];
                let hj = h_pre[k - j];
                acc.mac_precomp(rf.val, rf.sum, hj.val, hj.sum);
            }
            h[k] = acc.finish::<S>().neg();
            h_pre[k] = PreFp2::from_fp2(h[k]);
        }
        Self { f_lo, f_lo_pre, h_pre }
    }

    /// Lazy-reduced Barrett reduction of a 127-term polynomial `prod` mod `f_64(X)`.
    #[inline]
    pub fn reduce(&self, prod: &[Fp2Mont<S, N>; 127]) -> [Fp2Mont<S, N>; 64] {
        // u[k] = prod[126 - k] for k = 0..63
        let mut u_pre = [PreFp2::<S, N>::default(); 63];
        for k in 0..63 {
            u_pre[k] = PreFp2::from_fp2(prod[126 - k]);
        }
        // v = (u * h) mod X^{63}; q[62 - k] = v[k]
        let mut q_pre = [PreFp2::<S, N>::default(); 63];
        for k in 0..63 {
            let mut acc = WideFp2Acc::<N>::zero();
            for i in 0..=k {
                let ui = u_pre[i];
                let hj = self.h_pre[k - i];
                acc.mac_precomp(ui.val, ui.sum, hj.val, hj.sum);
            }
            q_pre[62 - k] = PreFp2::from_fp2(acc.finish::<S>());
        }
        // rem[k] = prod[k] - (q * f_lo)[k] for k = 0..64
        let mut rem = [Fp2Mont::<S, N>::ZERO; 64];
        for k in 0..64 {
            let mut acc = WideFp2Acc::<N>::zero();
            let i_hi = k.min(62);
            for i in 0..=i_hi {
                let qi = q_pre[i];
                let fj = self.f_lo_pre[k - i];
                acc.mac_precomp(qi.val, qi.sum, fj.val, fj.sum);
            }
            rem[k] = prod[k].sub(acc.finish::<S>());
        }
        rem
    }

    #[inline]
    pub fn sqr_mod(&self, a: &[Fp2Mont<S, N>; 64]) -> [Fp2Mont<S, N>; 64] {
        let prod = poly_sqr64_full(a);
        self.reduce(&prod)
    }

    #[inline]
    pub fn mul_mod(
        &self,
        a: &[Fp2Mont<S, N>; 64],
        b: &[Fp2Mont<S, N>; 64],
    ) -> [Fp2Mont<S, N>; 64] {
        let prod = poly_mul64_full(a, b);
        self.reduce(&prod)
    }

    #[inline]
    pub fn mul_x_mod(&self, a: &[Fp2Mont<S, N>; 64]) -> [Fp2Mont<S, N>; 64] {
        let top = a[63];
        let mut out = [Fp2Mont::<S, N>::ZERO; 64];
        out[0] = top.mul(self.f_lo[0]).neg();
        for j in 1..64 {
            out[j] = a[j - 1].sub(top.mul(self.f_lo[j]));
        }
        out
    }

    /// Compute `X^(p^2) mod f_64(X)` via MSB-first `g(X) = X^p mod f_64` followed by
    /// Brent-Kung Frobenius composition `g^sigma(g(X)) mod f_64` with lazy-reduced giant steps!
    pub fn frobenius_p2(&self) -> [Fp2Mont<S, N>; 64] {
        let mut g = [Fp2Mont::<S, N>::ZERO; 64];
        g[0] = Fp2Mont::ONE;
        let mut started = false;
        for limb_idx in (0..N).rev() {
            let e = S::P[limb_idx];
            if !started && e == 0 {
                continue;
            }
            let top_bit = if started { 63 } else { 63 - e.leading_zeros() as usize };
            for bit in (0..=top_bit).rev() {
                if started {
                    g = self.sqr_mod(&g);
                }
                if ((e >> bit) & 1) != 0 {
                    if started {
                        g = self.mul_x_mod(&g);
                    } else {
                        g = [Fp2Mont::ZERO; 64];
                        g[1] = Fp2Mont::ONE;
                        started = true;
                    }
                }
            }
        }

        // Baby steps: pows[k] = g^k mod f for k = 0..=8
        let mut pows = [[Fp2Mont::<S, N>::ZERO; 64]; 9];
        pows[0][0] = Fp2Mont::ONE;
        pows[1] = g;
        pows[2] = self.sqr_mod(&g);
        pows[3] = self.mul_mod(&pows[2], &g);
        pows[4] = self.sqr_mod(&pows[2]);
        pows[5] = self.mul_mod(&pows[4], &g);
        pows[6] = self.sqr_mod(&pows[3]);
        pows[7] = self.mul_mod(&pows[6], &g);
        pows[8] = self.sqr_mod(&pows[4]);

        // Precompute Karatsuba triples for pows[0..8] for lazy-reduced giant steps
        let mut pows_pre = [[PreFp2::<S, N>::default(); 64]; 8];
        for j in 0..8 {
            for t in 0..64 {
                pows_pre[j][t] = PreFp2::from_fp2(pows[j][t]);
            }
        }

        // Giant steps: Horner evaluation of g^sigma(g(X)) mod f_64
        let mut acc = [Fp2Mont::<S, N>::ZERO; 64];
        for b in (0..8).rev() {
            if b < 7 {
                acc = self.mul_mod(&acc, &pows[8]);
            }
            let mut c_pre = [PreFp2::<S, N>::default(); 8];
            for j in 0..8 {
                let c_orig = g[8 * b + j];
                let c_conj = Fp2Mont::new(c_orig.re, c_orig.im.neg());
                c_pre[j] = PreFp2::from_fp2(c_conj);
            }
            for t in 0..64 {
                let mut w = WideFp2Acc::<N>::zero();
                for j in 0..8 {
                    let cj = c_pre[j];
                    let pj = pows_pre[j][t];
                    w.mac_precomp(cj.val, cj.sum, pj.val, pj.sum);
                }
                acc[t] = acc[t].add(w.finish::<S>());
            }
        }
        acc
    }
}

// ============================================================================
// Variable-degree exact polynomial arithmetic (used ONLY for small-deg GCD & CZ!)
// ============================================================================
fn poly_trim<F: FieldExt2>(mut a: Vec<F>) -> Vec<F> {
    while a.len() > 1 && a.last().unwrap().is_zero() {
        a.pop();
    }
    if a.is_empty() {
        a.push(F::ZERO);
    }
    a
}

fn poly_mul_var<F: FieldExt2>(a: &[F], b: &[F]) -> Vec<F> {
    let mut out = vec![F::ZERO; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        if x.is_zero() {
            continue;
        }
        for (j, &y) in b.iter().enumerate() {
            if !y.is_zero() {
                out[i + j] = out[i + j].add(x.mul(y));
            }
        }
    }
    poly_trim(out)
}

fn poly_rem_var<F: FieldExt2>(a_in: &[F], b_in: &[F]) -> Vec<F> {
    let mut a = poly_trim(a_in.to_vec());
    let b = poly_trim(b_in.to_vec());
    let db = b.len() - 1;
    let inv_lb = b[db].inv();
    while a.len() - 1 >= db && !(a.len() == 1 && a[0].is_zero()) {
        let fac = a[a.len() - 1].mul(inv_lb);
        let off = a.len() - b.len();
        for j in 0..b.len() {
            a[off + j] = a[off + j].sub(fac.mul(b[j]));
        }
        a = poly_trim(a);
    }
    a
}

fn poly_div_exact_var<F: FieldExt2>(a_in: &[F], b_in: &[F]) -> Vec<F> {
    let mut rem = poly_trim(a_in.to_vec());
    let b = poly_trim(b_in.to_vec());
    let inv_lb = b[b.len() - 1].inv();
    let mut quo = vec![F::ZERO; rem.len().saturating_sub(b.len()) + 1];
    while rem.len() >= b.len() && !(rem.len() == 1 && rem[0].is_zero()) {
        let fac = rem[rem.len() - 1].mul(inv_lb);
        let off = rem.len() - b.len();
        quo[off] = fac;
        for j in 0..b.len() {
            rem[off + j] = rem[off + j].sub(fac.mul(b[j]));
        }
        rem = poly_trim(rem);
    }
    poly_trim(quo)
}

fn poly_gcd_var<F: FieldExt2>(a_in: &[F], b_in: &[F]) -> Vec<F> {
    let mut a = poly_trim(a_in.to_vec());
    let mut b = poly_trim(b_in.to_vec());
    while !(b.len() == 1 && b[0].is_zero()) {
        let r = poly_rem_var(&a, &b);
        a = b;
        b = r;
    }
    let inv_l = a[a.len() - 1].inv();
    for x in a.iter_mut() {
        *x = x.mul(inv_l);
    }
    a
}

/// Compute `base^((p^2 - 1) / 2) mod poly` for small-degree `poly` (typically deg <= 6!)
/// using the exact identity `(p^2 - 1)/2 = ((p - 1)/2) * (p + 1)` -> `u = base^((p-1)/2) mod poly`,
/// then `u * u^p mod poly` (where `u^p` uses Frobenius on coefficients + `X^p mod poly`)!
/// Actually, for deg <= 6, direct binary powering by `p` (just `<= 194` tiny deg-2..6 muls!)
/// takes `< 0.05 ms`!
fn poly_pow_exp_limbs<F: FieldExt2, const N: usize>(
    base: &[F],
    exp: &[u64; N],
    modp: &[F],
) -> Vec<F> {
    let mut res = vec![F::ONE];
    let b = poly_rem_var(base, modp);
    let mut started = false;
    for limb_idx in (0..N).rev() {
        let e = exp[limb_idx];
        if !started && e == 0 {
            continue;
        }
        let top_bit = if started { 63 } else { 63 - e.leading_zeros() as usize };
        for bit in (0..=top_bit).rev() {
            if started {
                res = poly_rem_var(&poly_mul_var(&res, &res), modp);
            }
            if ((e >> bit) & 1) != 0 {
                if started {
                    res = poly_rem_var(&poly_mul_var(&res, &b), modp);
                } else {
                    res = b.clone();
                    started = true;
                }
            }
        }
    }
    res
}

fn poly_pow_p2_minus_1_half<S: PrimeSpec<N>, const N: usize>(
    base: &[Fp2Mont<S, N>],
    modp: &[Fp2Mont<S, N>],
) -> Vec<Fp2Mont<S, N>> {
    // (p^2 - 1) / 2 = ((p - 1) / 2) * (p + 1) = HALF * p + HALF!
    // Step 1: u = base^HALF mod modp
    let u = poly_pow_exp_limbs(base, &S::HALF, modp);
    // Step 2: u_p = u^p mod modp
    let u_p = poly_pow_exp_limbs(&u, &S::P, modp);
    // Step 3: u * u_p mod modp = base^(HALF * (p + 1)) = base^((p^2 - 1)/2) mod modp!
    poly_rem_var(&poly_mul_var(&u, &u_p), modp)
}

/// Find ALL `F_{p^2}`-rational roots of monic degree-64 polynomial `f_64(X) = X^64 + sum f_lo[j] X^j`!
pub fn poly_roots_fp2_deg64<S: PrimeSpec<N>, const N: usize>(
    f_lo: &[Fp2Mont<S, N>; 64],
) -> Vec<Fp2Mont<S, N>> {
    let bm = BarrettMod64::<S, N>::new(*f_lo);
    let mut xp2 = bm.frobenius_p2();
    xp2[1] = xp2[1].sub(Fp2Mont::ONE);
    let mut f_full = Vec::with_capacity(65);
    f_full.extend_from_slice(f_lo);
    f_full.push(Fp2Mont::ONE);

    let g_rat = poly_gcd_var(&xp2, &f_full);

    fn split<S: PrimeSpec<N>, const N: usize>(
        poly: Vec<Fp2Mont<S, N>>,
        seed: &mut u64,
        out: &mut Vec<Fp2Mont<S, N>>,
    ) {
        let d = poly.len() - 1;
        if d == 0 {
            return;
        }
        if d == 1 {
            out.push(poly[0].mul(poly[1].inv()).neg());
            return;
        }
        if d == 2 {
            // Direct quadratic formula! Zero CZ powering needed for degree-2 factors (common case!)
            let inv_a = poly[2].inv();
            let b = poly[1].mul(inv_a);
            let c = poly[0].mul(inv_a);
            let disc = b.sqr().sub(c.double().double());
            if let Some(sq) = disc.sqrt() {
                let inv2 = Fp2Mont::<S, N>::inv2();
                let r1 = b.neg().add(sq).mul(inv2);
                let r2 = b.neg().sub(sq).mul(inv2);
                out.push(r1);
                if r2 != r1 {
                    out.push(r2);
                }
                return;
            }
        }
        loop {
            *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let a0 = *seed;
            *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let a1 = *seed;
            let shift = Fp2Mont::<S, N>::from_u64_pair(a0, a1);
            let mut h = poly_pow_p2_minus_1_half(&[shift, Fp2Mont::ONE], &poly);
            h[0] = h[0].sub(Fp2Mont::ONE);
            let g = poly_gcd_var(&h, &poly);
            let dg = g.len() - 1;
            if dg > 0 && dg < d {
                let q = poly_div_exact_var(&poly, &g);
                split(g, seed, out);
                split(q, seed, out);
                return;
            }
        }
    }

    let mut roots = Vec::new();
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    split(g_rat, &mut seed, &mut roots);
    roots.sort_by(|a, b| a.cmp_canonical(*b));
    roots
}

/// Self-test verifying `BarrettMod64::sqr_mod`, `mul_mod`, and `poly_roots_fp2_deg64` bit-exact!
pub fn verify_poly64<S: PrimeSpec<N>, const N: usize>() {
    type F<S, const N: usize> = Fp2Mont<S, N>;
    let r1 = F::<S, N>::from_u64_pair(17, 29);
    let r2 = F::<S, N>::from_u64_pair(43, 61);
    let mut h = vec![F::<S, N>::ZERO; 63];
    for j in 0..62 {
        h[j] = F::<S, N>::from_u64_pair((j as u64) * 13 + 3, (j as u64) * 7 + 11);
    }
    h[62] = F::<S, N>::ONE;
    let mul_lin = |p: &[F<S, N>], r: F<S, N>| -> Vec<F<S, N>> {
        let mut out = vec![F::<S, N>::ZERO; p.len() + 1];
        for (i, &c) in p.iter().enumerate() {
            out[i] = out[i].sub(c.mul(r));
            out[i + 1] = out[i + 1].add(c);
        }
        out
    };
    let f_full = mul_lin(&mul_lin(&h, r1), r2);
    let mut f_lo = [F::<S, N>::ZERO; 64];
    f_lo.copy_from_slice(&f_full[..64]);

    let bm = BarrettMod64::<S, N>::new(f_lo);
    // Test sqr_mod and mul_mod against naive schoolbook remainder!
    let mut a = [F::<S, N>::ZERO; 64];
    let mut b = [F::<S, N>::ZERO; 64];
    for j in 0..64 {
        a[j] = F::<S, N>::from_u64_pair((j as u64) * 19 + 5, (j as u64) * 31 + 7);
        b[j] = F::<S, N>::from_u64_pair((j as u64) * 23 + 11, (j as u64) * 17 + 3);
    }
    let got_sqr = bm.sqr_mod(&a);
    let ref_sqr = poly_rem_var(&poly_mul_var(&a, &a), &f_full);
    for j in 0..64 {
        let exp = if j < ref_sqr.len() { ref_sqr[j] } else { F::ZERO };
        assert_eq!(got_sqr[j], exp, "sqr_mod mismatch at j={j}");
    }
    let got_mul = bm.mul_mod(&a, &b);
    let ref_mul = poly_rem_var(&poly_mul_var(&a, &b), &f_full);
    for j in 0..64 {
        let exp = if j < ref_mul.len() { ref_mul[j] } else { F::ZERO };
        assert_eq!(got_mul[j], exp, "mul_mod mismatch at j={j}");
    }

    // Test root finding recovers r1 and r2!
    let roots = poly_roots_fp2_deg64(&f_lo);
    assert!(roots.contains(&r1), "poly_roots_fp2_deg64 missed r1!");
    assert!(roots.contains(&r2), "poly_roots_fp2_deg64 missed r2!");
}
