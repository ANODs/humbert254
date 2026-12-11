use crate::field_trait::FieldExt2;

/// Compute next H_5 vertex (a', b') AND exact backtracking root t_back(a, b, t)
/// in a SINGLE pass with ONLY 1 inversion (and ONLY +6 multiplications for t_back!).
///
/// Exact proven formulas:
///   a'     = -32  * H_3 * H_6^2 / (5 * H_5^3)
///   b'     =  256 * H_1 * H_6^4 / H_5^5
///   t_back =  256 * Q_tilde * H_6 / H_5^2
/// where Q_tilde has 19 integer terms and shares all monomials + inv_h5 + r = H_6/H_5.
#[inline]
pub fn t2_step_with_back<F: FieldExt2>(a: F, b: F, t: F) -> Option<(F, F, F)> {
    // Shared (a, b)-monomials: 7M + 3S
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

    // H_1_scaled
    let h1_4 = a2.mul_i64(-60).add(ab.mul_i64(96)).add(b.mul_i64(64));
    let h1_3 = a2.mul_i64(120).add(ab.mul_i64(-352)).add(b2.mul_i64(128)).add(b.mul_i64(-96));
    let h1_2 = a3.mul_i64(1200).add(a2b.mul_i64(-2880)).add(ab.mul_i64(-896)).add(b2.mul_i64(-1024));
    let h1_1 = a4.mul_i64(2400).add(a3b.mul_i64(-17280)).add(a3.mul_i64(960)).add(a2b.mul_i64(-11520))
        .add(ab2.mul_i64(5120)).add(ab.mul_i64(-768)).add(b2.mul_i64(12288));
    let h1_0 = a4.mul_i64(38400).add(a3b.mul_i64(-26880)).add(a2b2.mul_i64(-27648)).add(a2b.mul_i64(-82432))
        .add(ab2.mul_i64(34816)).add(b3.mul_i64(16384)).add(b2.mul_i64(40960));

    // H_3_scaled
    let h3_4 = a2.mul_i64(90).add(a.mul_i64(-80)).add(b.mul_i64(-160));
    let h3_3 = a2.mul_i64(620).add(ab.mul_i64(-640)).add(b.mul_i64(320));
    let h3_2 = a3.mul_i64(-3600).add(a2.mul_i64(1960)).add(ab.mul_i64(8480)).add(b2.mul_i64(-640)).add(b.mul_i64(-800));
    let h3_1 = a4.mul_i64(-28800).add(a3.mul_i64(29200)).add(a2b.mul_i64(68480)).add(a2.mul_i64(-3200))
        .add(ab.mul_i64(-34560)).add(b2.mul_i64(-20480)).add(b.mul_i64(2560));
    let h3_0 = a4.mul_i64(-115200).add(a3b.mul_i64(46080)).add(a3.mul_i64(62720)).add(a2b.mul_i64(179840))
        .add(ab2.mul_i64(-20480)).add(ab.mul_i64(-51200)).add(b2.mul_i64(-92160));

    // H_5_scaled
    let h5_4 = a.mul_i64(54).add(F::from_u64(16));
    let h5_3 = a.mul_i64(-268).add(b.mul_i64(128));
    let h5_2 = a2.mul_i64(-3000).add(ab.mul_i64(672)).add(a.mul_i64(64)).add(b.mul_i64(-256));
    let h5_1 = a3.mul_i64(-17280).add(a2.mul_i64(240)).add(ab.mul_i64(6848)).add(b2.mul_i64(768)).add(b.mul_i64(3264));
    let h5_0 = a2b.mul_i64(-27648).add(a2.mul_i64(-17152)).add(ab.mul_i64(10624)).add(b2.mul_i64(16384)).add(b.mul_i64(13312));

    // H_6_scaled
    let h6_4 = F::from_u64(9).sub(a.mul_i64(9));
    let h6_3 = a.mul_i64(8).add(b.mul_i64(8)).sub(F::from_u64(16));
    let h6_2 = a2.mul_i64(360).add(a.mul_i64(-216)).add(b.mul_i64(-144));
    let h6_1 = a3.mul_i64(2880).add(a2.mul_i64(-800)).add(ab.mul_i64(-3680)).add(a.mul_i64(-128)).add(b.mul_i64(1728));
    let h6_0 = a3.mul_i64(11520).add(a2b.mul_i64(-4608)).add(a2.mul_i64(-6912)).add(ab.mul_i64(-4864)).add(b2.mul_i64(-256)).add(b.mul_i64(5120));

    // Q_tilde (19 terms, ZERO new monomials! Notice q3 = -2 * q4!)
    let q_4 = a.mul_i64(-4).sub(b);
    let q_3 = q_4.double().neg();
    let q_2 = a2.mul_i64(80).add(ab.mul_i64(104)).add(b.mul_i64(-4));
    let q_1 = a3.mul_i64(1140).add(a2b.mul_i64(432)).add(a2.mul_i64(-132))
        .add(ab.mul_i64(-888)).add(b2.mul_i64(-128)).add(b.mul_i64(16));
    let q_0 = a3.mul_i64(960).add(a2b.mul_i64(1920)).add(a2.mul_i64(320))
        .add(ab.mul_i64(-1024)).add(b2.mul_i64(-1600)).add(b.mul_i64(-256));

    // Horner evaluations in t: 5 * 4 = 20M
    let h1 = h1_4.mul(t).add(h1_3).mul(t).add(h1_2).mul(t).add(h1_1).mul(t).add(h1_0);
    let h3 = h3_4.mul(t).add(h3_3).mul(t).add(h3_2).mul(t).add(h3_1).mul(t).add(h3_0);
    let h5 = h5_4.mul(t).add(h5_3).mul(t).add(h5_2).mul(t).add(h5_1).mul(t).add(h5_0);
    let h6 = h6_4.mul(t).add(h6_3).mul(t).add(h6_2).mul(t).add(h6_1).mul(t).add(h6_0);
    let qt = q_4.mul(t).add(q_3).mul(t).add(q_2).mul(t).add(q_1).mul(t).add(q_0);

    if h5.is_zero() || h6.is_zero() {
        return None;
    }

    // Shared inversion + final assembly: 7M + 2S + 1I
    let inv_5h5 = h5.mul_i64(5).inv();
    let inv_h5 = inv_5h5.mul_i64(5);
    let r = h6.mul(inv_h5);
    let r2 = r.sqr();
    let r4 = r2.sqr();

    let a_next = h3.mul(r2).mul(inv_5h5).mul_i64(-32);
    let b_next = h1.mul(r4).mul(inv_h5).mul_i64(256);
    let t_back = qt.mul(r).mul(inv_h5).mul_i64(256);

    Some((a_next, b_next, t_back))
}

/// Depressed quintic resolvent R_5(t; a, b) = t^5 + r3*t^3 + r2*t^2 + r1*t + r0
#[inline]
pub fn r5_coeffs<F: FieldExt2>(a: F, b: F) -> [F; 6] {
    let a2 = a.sqr();
    let ab = a.mul(b);
    let b2 = b.sqr();
    let r0 = a2.mul_i64(10).sub(ab.mul_i64(5)).add(b2.mul_i64(4)).sub(b.mul_i64(8)).mul_i64(-128);
    let r1 = a2.mul_i64(11).add(ab.mul_i64(4)).sub(b.mul_i64(12)).mul_i64(-80);
    let r2 = a2.double().sub(b).mul_i64(-160);
    let r3 = a.mul_i64(-40);
    [r0, r1, r2, r3, F::ZERO, F::ONE]
}

#[inline]
pub fn eval_r5<F: FieldExt2>(r5: &[F; 6], t: F) -> F {
    // Horner: (((((t + 0)*t + r3)*t + r2)*t + r1)*t + r0)
    t.sqr().add(r5[3]).mul(t).add(r5[2]).mul(t).add(r5[1]).mul(t).add(r5[0])
}

/// Synthetic division of monic depressed quintic R_5(t) by (t - t_back).
/// Returns ([c0, c1, c2, c3], remainder) for Q_4(t) = t^4 + c3*t^3 + c2*t^2 + c1*t + c0.
/// Cost: 3M + 1S (plus 1M if checking remainder).
#[inline(always)]
pub fn deflate_quintic<F: FieldExt2>(r5: &[F; 6], t_back: F) -> ([F; 4], F) {
    let c3 = t_back;
    let c2 = t_back.sqr().add(r5[3]);
    let c1 = t_back.mul(c2).add(r5[2]);
    let c0 = t_back.mul(c1).add(r5[1]);
    let rem = t_back.mul(c0).add(r5[0]);
    ([c0, c1, c2, c3], rem)
}

/// Exact closed-form Euler-Ferrari quartic solver over F_{p^2}:
/// Given Q_4(t) = t^4 + c3*t^3 + c2*t^2 + c1*t + c0 with all 4 roots in F_{p^2},
/// finds all 4 roots using ONLY 1 cbrt + 3 sqrt + 2 inv in F_{p^2},
/// and returns them sorted in ascending canonical order!
#[inline]
pub fn solve_quartic_ferrari<F: FieldExt2>(c: [F; 4]) -> Option<[F; 4]> {
    let [c0, c1, c2, c3] = c;
    let inv2 = F::inv2();
    let inv3 = F::inv3();
    let inv4 = F::inv4();

    // 1. Depress quartic: t = y - s, s = c3 / 4 => y^4 + p*y^2 + q*y + r = 0
    let s = c3.mul(inv4);
    let s2 = s.sqr();
    let s3 = s2.mul(s);
    let s4 = s2.sqr();

    let p = c2.sub(s2.mul_i64(6));
    let q = c1.sub(c2.mul(s).double()).add(s3.mul_i64(8));
    let r = c0.sub(c1.mul(s)).add(c2.mul(s2)).sub(s4.mul_i64(3));

    let mut roots = if q.is_zero() {
        // Degenerate biquadratic: y^4 + p*y^2 + r = 0 (3 sqrt, 0 cbrt, 0 inv)
        let disc = p.sqr().sub(r.mul_i64(4));
        let d = disc.sqrt()?;
        let neg_p = p.neg();
        let z1 = neg_p.add(d).mul(inv2);
        let z2 = neg_p.sub(d).mul(inv2);
        let u1 = z1.sqrt()?;
        let u2 = z2.sqrt()?;
        [u1.sub(s), u1.neg().sub(s), u2.sub(s), u2.neg().sub(s)]
    } else {
        // Generic Euler-Ferrari (1 cbrt + 3 sqrt + 2 inv)
        // Resolvent cubic: u^3 + 2*p*u^2 + (p^2 - 4*r)*u - q^2 = 0
        // Depressed u = v - 2*p/3 => v^3 + p_c*v + q_c = 0
        let p2 = p.sqr();
        let pr = p.mul(r);
        let p_c = p2.add(r.mul_i64(12)).mul(inv3).neg();
        let q_c = p.mul(p2).double()
            .sub(pr.mul_i64(72))
            .add(q.sqr().mul_i64(27))
            .mul(F::inv27())
            .neg();
        let shift_u = p.double().mul(inv3).neg();

        let (u1, u2) = if p_c.is_zero() {
            if q_c.is_zero() {
                (shift_u, shift_u)
            } else {
                let big_a = q_c.neg().cbrt()?;
                (big_a.add(shift_u), F::omega().mul(big_a).add(shift_u))
            }
        } else {
            let half_qc = q_c.mul(inv2);
            let third_pc = p_c.mul(inv3);
            let d_c = half_qc.sqr().add(third_pc.sqr().mul(third_pc));
            let sd = d_c.sqrt()?;                                 // sqrt #1
            let s_plus = half_qc.neg().add(sd);
            let big_a = s_plus.cbrt()?;                           // cbrt #1
            let big_b = third_pc.neg().mul(big_a.inv());          // inv #1
            let u1 = big_a.add(big_b).add(shift_u);
            let u2 = F::omega().mul(big_a).add(F::omega2().mul(big_b)).add(shift_u);
            (u1, u2)
        };

        // Euler's 3-square-root trick: w1 = sqrt(u1), w2 = sqrt(u2), w3 = -q / (w1 * w2)
        let w1 = u1.sqrt()?;                                      // sqrt #2
        let w2 = u2.sqrt()?;                                      // sqrt #3
        let w3 = q.neg().mul(w1.mul(w2).inv());                   // inv #2

        let y1 = w1.add(w2).add(w3).mul(inv2);
        let y2 = w1.sub(w2).sub(w3).mul(inv2);
        let y3 = w2.sub(w1).sub(w3).mul(inv2);
        let y4 = w3.sub(w1).sub(w2).mul(inv2);

        [y1.sub(s), y2.sub(s), y3.sub(s), y4.sub(s)]
    };

    // 4-element canonical sorting network (5 comparisons, branchless-friendly, zero allocation!)
    sort4_canonical(&mut roots);
    Some(roots)
}

#[inline(always)]
pub fn sort4_canonical<F: FieldExt2>(a: &mut [F; 4]) {
    if a[0].cmp_canonical(a[1]).is_gt() { a.swap(0, 1); }
    if a[2].cmp_canonical(a[3]).is_gt() { a.swap(2, 3); }
    if a[0].cmp_canonical(a[2]).is_gt() { a.swap(0, 2); }
    if a[1].cmp_canonical(a[3]).is_gt() { a.swap(1, 3); }
    if a[1].cmp_canonical(a[2]).is_gt() { a.swap(1, 2); }
}

/// Hilbert modular involution tau_mod(a, b) = (a * f0^2 / b^3, f0^4 / b^5) where f0 = 5a^2 - 4b
#[inline]
pub fn tau_mod<F: FieldExt2>(a: F, b: F) -> Option<(F, F)> {
    let f0 = a.sqr().mul_i64(5).sub(b.mul_i64(4));
    if b.is_zero() || f0.is_zero() { return None; }
    let ib = b.inv();
    let r = f0.mul(ib);
    let r2 = r.sqr();
    let r4 = r2.sqr();
    Some((a.mul(r2).mul(ib), r4.mul(ib)))
}

/// Canonical representative of a vertex {(a, b), tau_mod(a, b)} on H_5^ssp(F_{p^2})
#[inline]
pub fn canonical_h5_vertex<F: FieldExt2>(a: F, b: F) -> (F, F) {
    if let Some((ta, tb)) = tau_mod(a, b) {
        let ord = a.cmp_canonical(ta).then_with(|| b.cmp_canonical(tb));
        if ord.is_gt() { return (ta, tb); }
    }
    (a, b)
}

/// Universal superspecial seed curve on H_5 for p == 2, 3, 4 mod 5:
/// (a_0, b_0) = (1, 3/2) isomorphic to Y^2 = X^5 - 1, with self-loop root t_prev = -4.
/// NOTE: For production PQC deployment, replace (a_0, b_0, t_prev) with a trusted-setup
/// oblivious superspecial curve to prevent Hilbert-KLPT endomorphism-ring attacks!
#[inline]
pub fn seed_curve<F: FieldExt2>() -> (F, F, F) {
    let a0 = F::ONE;
    let b0 = F::from_u64(3).mul(F::inv2());
    let t_prev = F::from_i64(-4);
    (a0, b0, t_prev)
}

/// Full deterministic PQC isogeny hash function on the 5-regular superspecial Ramanujan graph H_5^ssp(F_{p^2}):
/// Absorbs arbitrary-length message (2 bits per Richelot step, with unambiguous 0x80 + 64-bit length padding)
/// and returns the canonical serialized bytes of the final vertex (a, b) in H_5^ssp(F_{p^2}).
pub fn h5_pqc_hash_raw<F: FieldExt2>(msg: &[u8]) -> Vec<u8> {
    let (mut a, mut b, mut t_back) = seed_curve::<F>();

    // Unambiguous padding: msg || 0x80 || (msg.len() * 8 as u64 LE)
    let mut padded = Vec::with_capacity(msg.len() + 9);
    padded.extend_from_slice(msg);
    padded.push(0x80);
    padded.extend_from_slice(&((msg.len() as u64).wrapping_mul(8)).to_le_bytes());

    for &byte in &padded {
        // 4 steps of 2 bits per byte (MSB-first)
        for shift in [6u8, 4, 2, 0] {
            let branch = ((byte >> shift) & 0x03) as usize;
            let r5 = r5_coeffs(a, b);
            let (q4, _rem) = deflate_quintic(&r5, t_back);
            let roots = solve_quartic_ferrari(q4)
                .expect("Superspecial H_5 quartic must split completely over F_{p^2}");
            let t_chosen = roots[branch];
            let (a_next, b_next, tb_next) = t2_step_with_back(a, b, t_chosen)
                .expect("Non-degenerate superspecial step on H_5");
            a = a_next;
            b = b_next;
            t_back = tb_next;
        }
    }

    let (ac, bc) = canonical_h5_vertex(a, b);
    let mut out = Vec::with_capacity(2 * F::BYTE_LEN);
    out.extend_from_slice(&ac.to_bytes_vec());
    out.extend_from_slice(&bc.to_bytes_vec());
    out
}

/// Compact 32-byte digest from raw H_5 curve invariant (XOR-folding 64/128-byte invariant)
pub fn h5_pqc_hash_32<F: FieldExt2>(msg: &[u8]) -> [u8; 32] {
    let raw = h5_pqc_hash_raw::<F>(msg);
    let mut out = [0u8; 32];
    for (i, &byte) in raw.iter().enumerate() {
        out[i & 31] ^= byte;
    }
    out
}

// ============================================================================
// Cantor-Zassenhaus reference solver (for 50-step cross-verification & baseline timing)
// ============================================================================

fn poly_trim<F: FieldExt2>(p: &mut Vec<F>) {
    while let Some(&last) = p.last() {
        if last.is_zero() { p.pop(); } else { break; }
    }
}

fn poly_mul<F: FieldExt2>(a: &[F], b: &[F]) -> Vec<F> {
    if a.is_empty() || b.is_empty() { return vec![]; }
    let mut out = vec![F::ZERO; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        if x.is_zero() { continue; }
        for (j, &y) in b.iter().enumerate() {
            out[i + j] = out[i + j].add(x.mul(y));
        }
    }
    poly_trim(&mut out);
    out
}

fn poly_rem<F: FieldExt2>(a: &[F], b: &[F]) -> Vec<F> {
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

fn poly_gcd<F: FieldExt2>(mut a: Vec<F>, mut b: Vec<F>) -> Vec<F> {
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

fn poly_powmod<F: FieldExt2>(base: &[F], exp_limbs: &[u64], modp: &[F]) -> Vec<F> {
    let mut res = vec![F::ONE];
    let mut b = poly_rem(base, modp);
    for &word in exp_limbs {
        for bit in 0..64 {
            if (word >> bit) & 1 == 1 {
                res = poly_rem(&poly_mul(&res, &b), modp);
            }
            b = poly_rem(&poly_mul(&b, &b), modp);
        }
    }
    res
}

pub fn cantor_zassenhaus_roots<F: FieldExt2>(f: &[F]) -> Vec<F> {
    let q_limbs = F::q_limbs();
    let qm1h = F::qm1_half_limbs();

    let mut xq = poly_powmod(&[F::ZERO, F::ONE], &q_limbs, f);
    if xq.len() < 2 { xq.resize(2, F::ZERO); }
    xq[1] = xq[1].sub(F::ONE);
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
            let c = F::from_seed(seed, seed.rotate_left(29));
            let mut pw = poly_powmod(&[c, F::ONE], &qm1h, &h);
            if pw.is_empty() { pw.push(F::ZERO); }
            pw[0] = pw[0].sub(F::ONE);
            let d = poly_gcd(h.clone(), pw);
            let dd = d.len().saturating_sub(1);
            if dd > 0 && dd < dh {
                let mut rem = h.clone();
                let mut quo = vec![F::ZERO; dh - dd + 1];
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
    roots.sort_by(|x, y| x.cmp_canonical(*y));
    roots
}
