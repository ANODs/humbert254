use crate::field_trait::FieldExt2;

pub type KPoint2<F> = [F; 4];

/// Compute next H_5 vertex (a', b') AND exact backtracking root t_back(a, b, t)
/// in a SINGLE pass with ONLY 1 F_{p^2} inversion.
#[inline(never)]
pub fn t2_step_with_back<F: FieldExt2>(a: F, b: F, t: F) -> Option<(F, F, F)> {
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

    let h5_4 = a.mul_i64(54).add(F::from_u64(16));
    let h5_3 = a.mul_i64(-268).add(b.mul_i64(128));
    let h5_2 = a2.mul_i64(-3000).add(ab.mul_i64(672)).add(a.mul_i64(64)).add(b.mul_i64(-256));
    let h5_1 = a3.mul_i64(-17280).add(a2.mul_i64(240)).add(ab.mul_i64(6848)).add(b2.mul_i64(768)).add(b.mul_i64(3264));
    let h5_0 = a2b.mul_i64(-27648).add(a2.mul_i64(-17152)).add(ab.mul_i64(10624)).add(b2.mul_i64(16384)).add(b.mul_i64(13312));

    let h6_4 = F::from_u64(9).sub(a.mul_i64(9));
    let h6_3 = a.mul_i64(8).add(b.mul_i64(8)).sub(F::from_u64(16));
    let h6_2 = a2.mul_i64(360).add(a.mul_i64(-216)).add(b.mul_i64(-144));
    let h6_1 = a3.mul_i64(2880).add(a2.mul_i64(-800)).add(ab.mul_i64(-3680)).add(a.mul_i64(-128)).add(b.mul_i64(1728));
    let h6_0 = a3.mul_i64(11520).add(a2b.mul_i64(-4608)).add(a2.mul_i64(-6912)).add(ab.mul_i64(-4864)).add(b2.mul_i64(-256)).add(b.mul_i64(5120));

    let q_4 = a.mul_i64(-4).sub(b);
    let q_3 = q_4.double().neg();
    let q_2 = a2.mul_i64(80).add(ab.mul_i64(104)).add(b.mul_i64(-4));
    let q_1 = a3.mul_i64(1140).add(a2b.mul_i64(432)).add(a2.mul_i64(-132))
        .add(ab.mul_i64(-888)).add(b2.mul_i64(-128)).add(b.mul_i64(16));
    let q_0 = a3.mul_i64(960).add(a2b.mul_i64(1920)).add(a2.mul_i64(320))
        .add(ab.mul_i64(-1024)).add(b2.mul_i64(-1600)).add(b.mul_i64(-256));

    let h1 = h1_4.mul(t).add(h1_3).mul(t).add(h1_2).mul(t).add(h1_1).mul(t).add(h1_0);
    let h3 = h3_4.mul(t).add(h3_3).mul(t).add(h3_2).mul(t).add(h3_1).mul(t).add(h3_0);
    let h5 = h5_4.mul(t).add(h5_3).mul(t).add(h5_2).mul(t).add(h5_1).mul(t).add(h5_0);
    let h6 = h6_4.mul(t).add(h6_3).mul(t).add(h6_2).mul(t).add(h6_1).mul(t).add(h6_0);
    let qt = q_4.mul(t).add(q_3).mul(t).add(q_2).mul(t).add(q_1).mul(t).add(q_0);

    if h5.is_zero() || h6.is_zero() {
        return None;
    }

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
    t.sqr().add(r5[3]).mul(t).add(r5[2]).mul(t).add(r5[1]).mul(t).add(r5[0])
}

#[inline(always)]
pub fn deflate_quintic<F: FieldExt2>(r5: &[F; 6], t_back: F) -> ([F; 4], F) {
    let c3 = t_back;
    let c2 = t_back.sqr().add(r5[3]);
    let c1 = t_back.mul(c2).add(r5[2]);
    let c0 = t_back.mul(c1).add(r5[1]);
    let rem = t_back.mul(c0).add(r5[0]);
    ([c0, c1, c2, c3], rem)
}

#[inline(always)]
pub fn sort4_canonical<F: FieldExt2>(a: &mut [F; 4]) {
    if a[0].cmp_canonical(a[1]).is_gt() { a.swap(0, 1); }
    if a[2].cmp_canonical(a[3]).is_gt() { a.swap(2, 3); }
    if a[0].cmp_canonical(a[2]).is_gt() { a.swap(0, 2); }
    if a[1].cmp_canonical(a[3]).is_gt() { a.swap(1, 3); }
    if a[1].cmp_canonical(a[2]).is_gt() { a.swap(1, 2); }
}

/// Insert a 5th root into an already-sorted 4-element array -> sorted 5-element array.
#[inline(always)]
pub fn insert_sorted5<F: FieldExt2>(r4: [F; 4], extra: F) -> [F; 5] {
    let mut out = [r4[0], r4[1], r4[2], r4[3], extra];
    let mut i = 4;
    while i > 0 && out[i - 1].cmp_canonical(out[i]).is_gt() {
        out.swap(i - 1, i);
        i -= 1;
    }
    out
}

/// Exact closed-form Euler-Ferrari quartic solver over F_{p^2}: 1 cbrt + 3 sqrt + 2 inv.
#[inline]
pub fn solve_quartic_ferrari<F: FieldExt2>(c: [F; 4]) -> Option<[F; 4]> {
    let [c0, c1, c2, c3] = c;
    let inv2 = F::inv2();
    let inv3 = F::inv3();
    let inv4 = F::inv4();

    let s = c3.mul(inv4);
    let s2 = s.sqr();
    let s3 = s2.mul(s);
    let s4 = s2.sqr();

    let p = c2.sub(s2.mul_i64(6));
    let q = c1.sub(c2.mul(s).double()).add(s3.mul_i64(8));
    let r = c0.sub(c1.mul(s)).add(c2.mul(s2)).sub(s4.mul_i64(3));

    let mut roots = if q.is_zero() {
        let disc = p.sqr().sub(r.mul_i64(4));
        let d = disc.sqrt()?;
        let neg_p = p.neg();
        let z1 = neg_p.add(d).mul(inv2);
        let z2 = neg_p.sub(d).mul(inv2);
        let u1 = z1.sqrt()?;
        let u2 = z2.sqrt()?;
        [u1.sub(s), u1.neg().sub(s), u2.sub(s), u2.neg().sub(s)]
    } else {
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
            let sd = d_c.sqrt()?;
            let s_plus = half_qc.neg().add(sd);
            let big_a = s_plus.cbrt()?;
            let big_b = third_pc.neg().mul(big_a.inv());
            let u1 = big_a.add(big_b).add(shift_u);
            let u2 = F::omega().mul(big_a).add(F::omega2().mul(big_b)).add(shift_u);
            (u1, u2)
        };

        let w1 = u1.sqrt()?;
        let w2 = u2.sqrt()?;
        let w3 = q.neg().mul(w1.mul(w2).inv());

        let y1 = w1.add(w2).add(w3).mul(inv2);
        let y2 = w1.sub(w2).sub(w3).mul(inv2);
        let y3 = w2.sub(w1).sub(w3).mul(inv2);
        let y4 = w3.sub(w1).sub(w2).mul(inv2);

        [y1.sub(s), y2.sub(s), y3.sub(s), y4.sub(s)]
    };

    sort4_canonical(&mut roots);
    Some(roots)
}

#[inline]
pub fn ferrari_sorted_branches<F: FieldExt2>(a: F, b: F, t_back: F) -> Option<[F; 4]> {
    let r5 = r5_coeffs(a, b);
    let (q4, rem) = deflate_quintic(&r5, t_back);
    if !rem.is_zero() {
        return None;
    }
    solve_quartic_ferrari(q4)
}

#[inline]
pub fn seed_curve<F: FieldExt2>() -> (F, F, F) {
    let a0 = F::ONE;
    let b0 = F::from_u64(3).mul(F::inv2());
    let t_prev = F::from_i64(-4);
    (a0, b0, t_prev)
}

/// Generic single-step (2,2)-isogeny Kummer pushforward PhiStep<F> : K_{a,b} -> K_{a',b'}
/// in Cassels-Flynn coordinates (k1 : k2 : k3 : k4) over F_{p^2} (exact cost: 3S + 39M + 0I per point!).
#[derive(Copy, Clone, Debug)]
pub struct PhiStep<F: FieldExt2> {
    pub c: [F; 20],
    pub s1: F,
    pub s2: F,
    pub s3: F,
}

impl<F: FieldExt2> PhiStep<F> {
    #[inline(never)]
    pub fn from_step(a: F, b: F, t: F) -> Option<(F, F, F, Self)> {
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
        let ab3 = a.mul(b3);
        let a5 = a4.mul(a);
        let a4b = a4.mul(b);
        let a3b2 = a3.mul(b2);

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

        let h5_4 = a.mul_i64(54).add(F::from_u64(16));
        let h5_3 = a.mul_i64(-268).add(b.mul_i64(128));
        let h5_2 = a2.mul_i64(-3000).add(ab.mul_i64(672)).add(a.mul_i64(64)).add(b.mul_i64(-256));
        let h5_1 = a3.mul_i64(-17280).add(a2.mul_i64(240)).add(ab.mul_i64(6848)).add(b2.mul_i64(768)).add(b.mul_i64(3264));
        let h5_0 = a2b.mul_i64(-27648).add(a2.mul_i64(-17152)).add(ab.mul_i64(10624)).add(b2.mul_i64(16384)).add(b.mul_i64(13312));

        let h6_4 = F::from_u64(9).sub(a.mul_i64(9));
        let h6_3 = a.mul_i64(8).add(b.mul_i64(8)).sub(F::from_u64(16));
        let h6_2 = a2.mul_i64(360).add(a.mul_i64(-216)).add(b.mul_i64(-144));
        let h6_1 = a3.mul_i64(2880).add(a2.mul_i64(-800)).add(ab.mul_i64(-3680)).add(a.mul_i64(-128)).add(b.mul_i64(1728));
        let h6_0 = a3.mul_i64(11520).add(a2b.mul_i64(-4608)).add(a2.mul_i64(-6912)).add(ab.mul_i64(-4864)).add(b2.mul_i64(-256)).add(b.mul_i64(5120));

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
        let t_back = r.mul(inv_h5).mul(nb).mul_i64(256);

        let c00 = a2.mul_i64(-42).add(b.mul_i64(-8)).mul(t)
            .add(a2.mul_i64(84).add(b.mul_i64(16))).mul(t)
            .add(a3.mul_i64(840).add(a2b.mul_i64(672)).add(ab.mul_i64(160)).add(b2.mul_i64(128))).mul(t)
            .add(a4.mul_i64(13440).add(a3.mul_i64(-1680)).add(a2b.mul_i64(-8704)).add(ab2.mul_i64(2560)).add(ab.mul_i64(320)).add(b2.mul_i64(-1536))).mul(t)
            .add(a4.mul_i64(7680).add(a3b.mul_i64(15360)).add(a3.mul_i64(3840)).add(a2b.mul_i64(-3712)).add(ab2.mul_i64(-14848)).add(b3.mul_i64(2048)).add(ab.mul_i64(-3072)).add(b2.mul_i64(-4096)));
        let c01 = a2.mul_i64(54).add(a.mul_i64(-12)).add(b.mul_i64(-32)).mul(t)
            .add(a2.mul_i64(12).add(ab.mul_i64(-96)).add(b.mul_i64(64))).mul(t)
            .add(a3.mul_i64(-2160).add(a2.mul_i64(456)).add(ab.mul_i64(1632)).add(b2.mul_i64(-128)).add(b.mul_i64(-160))).mul(t)
            .add(a4.mul_i64(-17280).add(a3.mul_i64(6800)).add(a2b.mul_i64(19968)).add(a2.mul_i64(-640)).add(ab.mul_i64(-6144)).add(b2.mul_i64(-4096)).add(b.mul_i64(512))).mul(t)
            .add(a4.mul_i64(-34560).add(a3.mul_i64(7680)).add(a2b.mul_i64(47744)).add(ab2.mul_i64(3072)).add(ab.mul_i64(-6144)).add(b2.mul_i64(-18432)));
        let c02 = a.mul_i64(-24).add(b.mul_i64(-16)).mul(t)
            .add(a.mul_i64(48).add(b.mul_i64(32))).mul(t)
            .add(a2.mul_i64(480).add(ab.mul_i64(1024)).add(b.mul_i64(-64))).mul(t)
            .add(a3.mul_i64(8800).add(a2b.mul_i64(4224)).add(a2.mul_i64(-1184)).add(ab.mul_i64(-5888)).add(b2.mul_i64(-2560)).add(b.mul_i64(128))).mul(t)
            .add(a3.mul_i64(2560).add(a2b.mul_i64(24320)).add(ab2.mul_i64(-3072)).add(a2.mul_i64(2560)).add(ab.mul_i64(-4352)).add(b2.mul_i64(-17408)).add(b.mul_i64(-2048)));
        let c03 = a.mul_i64(9).add(F::ONE).mul(t)
            .add(a.mul_i64(-28).add(b.mul_i64(8))).mul(t)
            .add(a2.mul_i64(-360).add(a.mul_i64(16)).add(b.mul_i64(-16))).mul(t)
            .add(a3.mul_i64(-2880).add(a2.mul_i64(240)).add(ab.mul_i64(1568)).add(b.mul_i64(192))).mul(t)
            .add(a3.mul_i64(-2880).add(a2b.mul_i64(-2304)).add(a2.mul_i64(-1216)).add(ab.mul_i64(2944)).add(b2.mul_i64(1792)).add(b.mul_i64(1024)));
        let c04 = a.mul_i64(-4).add(b.mul_i64(4)).mul(t)
            .add(a.mul_i64(8).add(b.mul_i64(-8))).mul(t)
            .add(a2.mul_i64(80).add(ab.mul_i64(-96)).add(b.mul_i64(16))).mul(t)
            .add(a3.mul_i64(160).add(a2b.mul_i64(-384)).add(a2.mul_i64(64)).add(ab.mul_i64(-608)).add(b2.mul_i64(768))).mul(t)
            .add(a3.mul_i64(2560).add(a2b.mul_i64(-4480)).add(ab2.mul_i64(1536)).add(ab.mul_i64(-1920)).add(b2.mul_i64(2304)));
        let c05 = a.mul_i64(6).add(F::from_u64(4)).mul(t)
            .add(a.mul_i64(-52).add(b.mul_i64(32))).mul(t)
            .add(a2.mul_i64(-520).add(ab.mul_i64(224)).add(b.mul_i64(-64))).mul(t)
            .add(a3.mul_i64(-1920).add(a2.mul_i64(-240)).add(ab.mul_i64(192)).add(b2.mul_i64(256)).add(b.mul_i64(832))).mul(t)
            .add(a3.mul_i64(3840).add(a2b.mul_i64(-6144)).add(a2.mul_i64(-4096)).add(ab.mul_i64(-384)).add(b2.mul_i64(3072)).add(b.mul_i64(3072)));
        let c06 = F::from_u64(10).mul(t)
            .add(a.mul_i64(-20).add(b.mul_i64(16)).sub(F::from_u64(16))).mul(t)
            .add(a.mul_i64(-200).add(b.mul_i64(-160))).mul(t)
            .add(a2.mul_i64(-560).add(ab.mul_i64(-2112)).add(a.mul_i64(-128)).add(b.mul_i64(1920))).mul(t)
            .add(a3.mul_i64(8640).add(a2b.mul_i64(-6912)).add(a2.mul_i64(-8128)).add(ab.mul_i64(-1920)).add(b2.mul_i64(1536)).add(b.mul_i64(6144)));
        let c07 = a2.mul_i64(20).add(ab.mul_i64(-20)).add(b.mul_i64(-20)).mul(t)
            .add(a2.mul_i64(-40).add(ab.mul_i64(80)).add(b2.mul_i64(-32)).add(b.mul_i64(32))).mul(t)
            .add(a3.mul_i64(-400).add(a2b.mul_i64(480)).add(ab.mul_i64(320)).add(b2.mul_i64(320))).mul(t)
            .add(a4.mul_i64(-800).add(a3b.mul_i64(1920)).add(a3.mul_i64(-320)).add(a2b.mul_i64(4160)).add(ab2.mul_i64(384)).add(ab.mul_i64(256)).add(b2.mul_i64(-3840))).mul(t)
            .add(a4.mul_i64(-12800).add(a3b.mul_i64(5120)).add(a2b2.mul_i64(6144)).add(a2b.mul_i64(25856)).add(ab2.mul_i64(-7680)).add(b3.mul_i64(-3072)).add(b2.mul_i64(-12288)));
        let c08 = a2.mul_i64(-36).add(a.mul_i64(6)).mul(t)
            .add(a2.mul_i64(12).add(ab.mul_i64(48))).mul(t)
            .add(a3.mul_i64(1440).add(a2.mul_i64(-264)).add(ab.mul_i64(-256)).add(b2.mul_i64(128)).add(b.mul_i64(32))).mul(t)
            .add(a4.mul_i64(11520).add(a3.mul_i64(-5360)).add(a2b.mul_i64(-5312)).add(a2.mul_i64(640)).add(ab.mul_i64(3712)).add(b2.mul_i64(-2048)).add(b.mul_i64(-512))).mul(t)
            .add(a4.mul_i64(-5760).add(a3b.mul_i64(23040)).add(a3.mul_i64(1920)).add(a2b.mul_i64(1664)).add(ab2.mul_i64(-17920)).add(ab.mul_i64(-1024)));
        let c09 = a2.mul_i64(18).add(a.mul_i64(4)).add(b.mul_i64(8)).mul(t)
            .add(a2.mul_i64(-76).add(ab.mul_i64(32)).add(b.mul_i64(-16))).mul(t)
            .add(a3.mul_i64(-720).add(a2.mul_i64(-8)).add(ab.mul_i64(-384)).add(b.mul_i64(32))).mul(t)
            .add(a4.mul_i64(-5760).add(a3.mul_i64(240)).add(a2b.mul_i64(256)).add(ab.mul_i64(1088)).add(b2.mul_i64(1536))).mul(t)
            .add(a4.mul_i64(2880).add(a3b.mul_i64(-11520)).add(a3.mul_i64(-5440)).add(a2b.mul_i64(-4992)).add(ab2.mul_i64(8192)).add(ab.mul_i64(4352)).add(b2.mul_i64(4608)));
        let c10 = a.mul_i64(-40).mul(t)
            .add(a.mul_i64(80)).mul(t)
            .add(a2.mul_i64(800).add(ab.mul_i64(640))).mul(t)
            .add(a3.mul_i64(9440).add(a2b.mul_i64(2688)).add(a2.mul_i64(-928)).add(ab.mul_i64(-8320)).add(b2.mul_i64(512)).add(b.mul_i64(128))).mul(t)
            .add(a3.mul_i64(12800).add(a2b.mul_i64(6400)).add(ab2.mul_i64(3072)).add(a2.mul_i64(2560)).add(ab.mul_i64(-12032)).add(b2.mul_i64(-8192)).add(b.mul_i64(-2048)));
        let c11 = a2.mul_i64(10).add(ab.mul_i64(28)).add(b.mul_i64(-8)).mul(t)
            .add(a3.mul_i64(-100).add(a2b.mul_i64(80)).add(ab.mul_i64(24)).add(b2.mul_i64(-64))).mul(t)
            .add(a3.mul_i64(-200).add(a2b.mul_i64(-720)).add(ab2.mul_i64(-448)).add(ab.mul_i64(160)).add(b2.mul_i64(128))).mul(t)
            .add(a4.mul_i64(-1200).add(a3b.mul_i64(-10560)).add(a2b.mul_i64(4000)).add(ab2.mul_i64(7296)).add(b3.mul_i64(-512)).add(b2.mul_i64(-1664))).mul(t)
            .add(a5.mul_i64(43200).add(a4b.mul_i64(-34560)).add(a4.mul_i64(-15040)).add(a3b.mul_i64(-62080)).add(a2b2.mul_i64(35328)).add(a2b.mul_i64(19712)).add(ab2.mul_i64(23808)).add(b3.mul_i64(-6144)).add(b2.mul_i64(-6144)));
        let c12 = a2.mul_i64(-66).add(b.mul_i64(56)).mul(t)
            .add(a2.mul_i64(132).add(b.mul_i64(-112))).mul(t)
            .add(a3.mul_i64(2920).add(a2b.mul_i64(-224)).add(a2.mul_i64(-320)).add(ab.mul_i64(-2400)).add(b2.mul_i64(128)).add(b.mul_i64(256))).mul(t)
            .add(a4.mul_i64(21120).add(a3.mul_i64(-2640)).add(a2b.mul_i64(-32512)).add(ab2.mul_i64(1536)).add(ab.mul_i64(2624)).add(b2.mul_i64(10752))).mul(t)
            .add(a4.mul_i64(61440).add(a3b.mul_i64(-15360)).add(a3.mul_i64(-3840)).add(a2b.mul_i64(-89216)).add(ab2.mul_i64(9728)).add(b3.mul_i64(2048)).add(ab.mul_i64(3072)).add(b2.mul_i64(32768)));
        let c13 = a2.mul_i64(6).add(b.mul_i64(-16)).mul(t)
            .add(a2.mul_i64(-12).add(b.mul_i64(32))).mul(t)
            .add(a3.mul_i64(-520).add(a2b.mul_i64(224)).add(a2.mul_i64(80)).add(ab.mul_i64(640)).add(b.mul_i64(-64))).mul(t)
            .add(a4.mul_i64(-1920).add(a3.mul_i64(240)).add(a2b.mul_i64(5952)).add(ab2.mul_i64(256)).add(ab.mul_i64(-576)).add(b2.mul_i64(-3072))).mul(t)
            .add(a4.mul_i64(-13440).add(a3b.mul_i64(7680)).add(a3.mul_i64(1920)).add(a2b.mul_i64(21376)).add(ab2.mul_i64(-6144)).add(ab.mul_i64(-1536)).add(b2.mul_i64(-9216)));
        let c14 = a3.mul_i64(-800).add(a2b.mul_i64(104)).add(ab.mul_i64(792)).add(b2.mul_i64(64)).mul(t)
            .add(a3.mul_i64(1600).add(a2b.mul_i64(-1728)).add(ab2.mul_i64(1216)).add(ab.mul_i64(-1280)).add(b2.mul_i64(-128))).mul(t)
            .add(a4.mul_i64(16000).add(a3b.mul_i64(8640)).add(a2b.mul_i64(-15424)).add(ab2.mul_i64(-17792)).add(b3.mul_i64(2048)).add(b2.mul_i64(768))).mul(t)
            .add(a5.mul_i64(94400).add(a4b.mul_i64(96000)).add(a4.mul_i64(320)).add(a3b.mul_i64(-236800)).add(a2b2.mul_i64(-133376)).add(a2b.mul_i64(-1536)).add(ab2.mul_i64(149504)).add(b3.mul_i64(16384)).add(b2.mul_i64(1024))).mul(t)
            .add(a5.mul_i64(128000).add(a4b.mul_i64(202240)).add(a3b2.mul_i64(30720)).add(a4.mul_i64(76800)).add(a3b.mul_i64(-345600)).add(a2b2.mul_i64(-382976)).add(ab3.mul_i64(-71680)).add(a2b.mul_i64(-122880)).add(ab2.mul_i64(192512)).add(b3.mul_i64(233472)).add(b2.mul_i64(49152)));
        let c15 = a3.mul_i64(-480).add(a2.mul_i64(80)).add(ab.mul_i64(672)).add(b2.mul_i64(-128)).add(b.mul_i64(-64)).mul(t)
            .add(a3.mul_i64(160).add(a2b.mul_i64(640)).add(ab.mul_i64(-704)).add(b2.mul_i64(-256))).mul(t)
            .add(a4.mul_i64(27200).add(a3b.mul_i64(-6400)).add(a3.mul_i64(-5120)).add(a2b.mul_i64(-28800)).add(ab2.mul_i64(5632)).add(ab.mul_i64(4096)).add(b2.mul_i64(512))).mul(t)
            .add(a5.mul_i64(153600).add(a4.mul_i64(-28800)).add(a3b.mul_i64(-275840)).add(a2b2.mul_i64(5632)).add(a2b.mul_i64(41088)).add(ab2.mul_i64(116224)).add(b3.mul_i64(-10240)).add(b2.mul_i64(-8704))).mul(t)
            .add(a5.mul_i64(384000).add(a4b.mul_i64(-61440)).add(a4.mul_i64(-66560)).add(a3b.mul_i64(-691200)).add(a2b2.mul_i64(84992)).add(ab3.mul_i64(-12288)).add(a2b.mul_i64(83968)).add(ab2.mul_i64(322560)).add(b3.mul_i64(-24576)).add(b2.mul_i64(-24576)));
        let c16 = a3.mul_i64(-1080).add(a2.mul_i64(452)).add(ab.mul_i64(1088)).add(b.mul_i64(-240)).mul(t)
            .add(a3.mul_i64(2440).add(a2b.mul_i64(-224)).add(a2.mul_i64(-960)).add(ab.mul_i64(-3616)).add(b2.mul_i64(1152)).add(b.mul_i64(768))).mul(t)
            .add(a4.mul_i64(43200).add(a3.mul_i64(-13360)).add(a2b.mul_i64(-50752)).add(ab.mul_i64(9152)).add(b2.mul_i64(3840))).mul(t)
            .add(a5.mul_i64(345600).add(a4.mul_i64(-193440)).add(a3b.mul_i64(-551040)).add(a3.mul_i64(19200)).add(a2b.mul_i64(235904)).add(ab2.mul_i64(193536)).add(b3.mul_i64(-6144)).add(ab.mul_i64(-15360)).add(b2.mul_i64(-47616))).mul(t)
            .add(a5.mul_i64(691200).add(a4.mul_i64(-289280)).add(a3b.mul_i64(-1153280)).add(a2b2.mul_i64(-132096)).add(a2b.mul_i64(380928)).add(ab2.mul_i64(549888)).add(b3.mul_i64(61440)).add(b2.mul_i64(-122880)));
        let c17 = a2.mul_i64(-128).add(ab.mul_i64(-96)).add(b.mul_i64(144)).mul(t)
            .add(a3.mul_i64(-320).add(a2b.mul_i64(256)).add(a2.mul_i64(320)).add(ab.mul_i64(32)).add(b2.mul_i64(128)).add(b.mul_i64(-256))).mul(t)
            .add(a3.mul_i64(2560).add(a2b.mul_i64(3648)).add(ab2.mul_i64(1792)).add(ab.mul_i64(-2816)).add(b2.mul_i64(-2304))).mul(t)
            .add(a4.mul_i64(2560).add(a3b.mul_i64(61440)).add(a3.mul_i64(2560)).add(a2b.mul_i64(-35456)).add(ab2.mul_i64(-52224)).add(b3.mul_i64(2048)).add(ab.mul_i64(-2048)).add(b2.mul_i64(28160))).mul(t)
            .add(a5.mul_i64(-172800).add(a4b.mul_i64(138240)).add(a4.mul_i64(116480)).add(a3b.mul_i64(230400)).add(a2b2.mul_i64(-135168)).add(a2b.mul_i64(-199680)).add(ab2.mul_i64(-70656)).add(b3.mul_i64(12288)).add(b2.mul_i64(86016)));
        let c18 = a2.mul_i64(-88).add(ab.mul_i64(-176)).add(b.mul_i64(304)).mul(t)
            .add(a2.mul_i64(176).add(ab.mul_i64(192)).add(b2.mul_i64(128)).add(b.mul_i64(-576))).mul(t)
            .add(a3.mul_i64(14560).add(a2b.mul_i64(-1792)).add(a2.mul_i64(-2560)).add(ab.mul_i64(-17024)).add(b2.mul_i64(3328)).add(b.mul_i64(2048))).mul(t)
            .add(a4.mul_i64(60160).add(a3b.mul_i64(30720)).add(a3.mul_i64(-9920)).add(a2b.mul_i64(-120576)).add(ab2.mul_i64(-34304)).add(ab.mul_i64(12032)).add(b2.mul_i64(58368))).mul(t)
            .add(a4.mul_i64(133120).add(a3b.mul_i64(66560)).add(a2b2.mul_i64(-12288)).add(a3.mul_i64(-15360)).add(a2b.mul_i64(-309760)).add(ab2.mul_i64(-36864)).add(b3.mul_i64(-12288)).add(ab.mul_i64(12288)).add(b2.mul_i64(172032)));
        let c19 = a2.mul_i64(-300).add(a.mul_i64(152)).add(b.mul_i64(208)).mul(t)
            .add(a2.mul_i64(-920).add(ab.mul_i64(1216)).add(b.mul_i64(-416))).mul(t)
            .add(a3.mul_i64(3920).add(a2b.mul_i64(6464)).add(a2.mul_i64(-2624)).add(ab.mul_i64(-10432)).add(b2.mul_i64(-256)).add(b.mul_i64(768))).mul(t)
            .add(a4.mul_i64(96000).add(a3.mul_i64(-81440)).add(a2b.mul_i64(-120320)).add(ab2.mul_i64(10240)).add(a2.mul_i64(10240)).add(ab.mul_i64(81024)).add(b2.mul_i64(7168)).add(b.mul_i64(-8192))).mul(t)
            .add(a4.mul_i64(153600).add(a3b.mul_i64(30720)).add(a3.mul_i64(-89600)).add(a2b.mul_i64(-216320)).add(ab2.mul_i64(-87040)).add(b3.mul_i64(12288)).add(ab.mul_i64(69632)).add(b2.mul_i64(122880)));

        let s1 = r.mul4().neg();
        let s2 = r2.mul_i64(16);
        let s3 = r.mul(r2).mul(c03).mul(inv_h5).mul_i64(-256);

        Some((
            a_prime,
            b_prime,
            t_back,
            PhiStep {
                c: [
                    c00, c01, c02, c03, c04, c05, c06, c07, c08, c09,
                    c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
                ],
                s1,
                s2,
                s3,
            },
        ))
    }

    #[inline(always)]
    pub fn eval_cf(&self, k: KPoint2<F>) -> KPoint2<F> {
        let [k1, k2, k3, k4] = k;
        let c = &self.c;
        let m11 = k1.sqr();
        let m22 = k2.sqr();
        let m33 = k3.sqr();
        let m12 = k1.mul(k2);
        let m13 = k1.mul(k3);
        let m23 = k2.mul(k3);

        let d_k4 = c[3].mul(k4);
        let k1_t4 = d_k4.mul(k1);
        let k2_t4 = d_k4.mul(k2);
        let k3_t4 = d_k4.mul(k3);
        let k4_t4 = d_k4.mul(k4);
        let l4_k4 = c[0].mul(k1).add(c[1].mul(k2)).add(c[10].mul(k3)).mul(k4);

        let raw1 = c[0].mul(m11).add(c[1].mul(m12)).add(c[2].mul(m13))
            .add(c[4].mul(m22)).add(c[5].mul(m23)).add(c[6].mul(m33)).add(k1_t4);
        let raw2 = c[7].mul(m11).add(c[0].mul(m12)).add(c[8].mul(m13))
            .add(c[9].mul(m22)).add(c[10].mul(m23)).sub(c[5].mul(m33)).add(k2_t4);
        let raw3 = c[11].mul(m11).sub(c[7].mul(m12)).add(c[12].mul(m13))
            .add(c[13].mul(m22)).add(c[1].mul(m23)).add(c[10].mul(m33)).add(k3_t4);
        let raw4 = c[14].mul(m11).add(c[15].mul(m12)).add(c[16].mul(m13))
            .add(c[17].mul(m22)).add(c[18].mul(m23)).add(c[19].mul(m33))
            .add(l4_k4).add(k4_t4);

        [raw1, raw2.mul(self.s1), raw3.mul(self.s2), raw4.mul(self.s3)]
    }
}

/// Verify Cassels-Flynn Kummer quartic K_{a,b}(k1, k2, k3, k4) == 0 over F_{p^2}.
pub fn on_kummer_cf<F: FieldExt2>(a: F, b: F, k: KPoint2<F>) -> bool {
    let [k1, k2, k3, k4] = k;
    if k1.is_zero() && k2.is_zero() && k3.is_zero() && k4.is_zero() {
        return false;
    }
    let f6 = F::ONE;
    let f5 = F::from_i64(-4);
    let f3 = a.mul_i64(10);
    let f1 = b.mul_i64(-4);
    let f0 = a.sqr().mul_i64(5).sub(b.mul_i64(4));

    let k1_2 = k1.sqr();
    let k2_2 = k2.sqr();
    let k3_2 = k3.sqr();
    let k1_3 = k1_2.mul(k1);
    let k2_3 = k2_2.mul(k2);
    let k3_3 = k3_2.mul(k3);
    let k1_4 = k1_2.sqr();
    let k2_4 = k2_2.sqr();
    let k3_4 = k3_2.sqr();

    let k2_c = k2_2.sub(k1.mul(k3).mul4());
    let k1_c = f0.double().mul(k1_3)
        .add(f1.mul(k1_2).mul(k2))
        .add(f3.mul(k1).mul(k2).mul(k3))
        .add(f5.mul(k2).mul(k3_2))
        .add(f6.double().mul(k3_3))
        .double()
        .neg();

    let k0_c = f1.sqr().mul(k1_4)
        .sub(f0.mul(f3).mul4().mul(k1_3).mul(k2))
        .sub(f1.mul(f3).double().mul(k1_3).mul(k3))
        .add(f0.mul(f5).mul4().mul(k1_2).mul(k2).mul(k3))
        .add(f3.sqr().add(f1.mul(f5).double()).sub(f0.mul(f6).mul4()).mul(k1_2).mul(k3_2))
        .sub(f0.mul(f5).mul4().mul(k1).mul(k2_3))
        .add(f0.mul(f6).mul_i64(8).sub(f1.mul(f5).mul4()).mul(k1).mul(k2_2).mul(k3))
        .add(f1.mul(f6).mul4().mul(k1).mul(k2).mul(k3_2))
        .sub(f3.mul(f5).double().mul(k1).mul(k3_3))
        .sub(f0.mul(f6).mul4().mul(k2_4))
        .sub(f1.mul(f6).mul4().mul(k2_3).mul(k3))
        .sub(f3.mul(f6).mul4().mul(k2).mul(k3_3))
        .add(f5.sqr().mul(k3_4));

    k2_c.mul(k4.sqr()).add(k1_c.mul(k4)).add(k0_c).is_zero()
}

pub fn proj_eq<F: FieldExt2>(p1: KPoint2<F>, p2: KPoint2<F>) -> bool {
    if p1.iter().all(|x| x.is_zero()) || p2.iter().all(|x| x.is_zero()) {
        return false;
    }
    for i in 0..4 {
        for j in (i + 1)..4 {
            if !p1[i].mul(p2[j]).sub(p1[j].mul(p2[i])).is_zero() {
                return false;
            }
        }
    }
    true
}

/// Construct a deterministic valid non-origin Kummer point on K_{a,b}(F_{p^2})
/// from a curve point (Z, Y) on X_{a,b}: Y^2 = F(Z) via (k1:k2:k3:k4) = (0:1:Z:...) or
/// generic divisor P + Q on X_{a,b}!
/// For a single curve point (z, y) + Weierstrass/infinity point: k = (0, 1, z, y) -> wait:
/// check on_kummer_cf for k1=0, k2=1, k3=z:
///   k2_c = 1, k1_c = -2*(f5*z^2 + 2*f6*z^3), k0_c = -4*f0*f6 - 4*f1*f6*z - 4*f3*f6*z^3 + f5^2*z^4!
///   Wait: for (k1, k2, k3) = (1, s, p_z), k2_c = s^2 - 4*p_z; pick k1=1, k2=0, k3=1 -> solve quadratic for k4!
pub fn sample_kummer_point<F: FieldExt2>(a: F, b: F, seed: u64) -> KPoint2<F> {
    let f6 = F::ONE;
    let f5 = F::from_i64(-4);
    let f3 = a.mul_i64(10);
    let f1 = b.mul_i64(-4);
    let f0 = a.sqr().mul_i64(5).sub(b.mul_i64(4));
    for tries in 0..200u64 {
        let k1 = F::ONE;
        let k2 = F::from_seed(seed.wrapping_add(tries * 17 + 3), seed.wrapping_add(tries * 31 + 7));
        let k3 = F::from_seed(seed.wrapping_add(tries * 13 + 11), seed.wrapping_add(tries * 29 + 5));
        let k1_2 = k1.sqr(); let k2_2 = k2.sqr(); let k3_2 = k3.sqr();
        let k1_3 = k1_2.mul(k1); let k2_3 = k2_2.mul(k2); let k3_3 = k3_2.mul(k3);
        let k1_4 = k1_2.sqr(); let k2_4 = k2_2.sqr(); let k3_4 = k3_2.sqr();
        let a_q = k2_2.sub(k1.mul(k3).mul4());
        if a_q.is_zero() { continue; }
        let b_q = f0.double().mul(k1_3).add(f1.mul(k1_2).mul(k2))
            .add(f3.mul(k1).mul(k2).mul(k3)).add(f5.mul(k2).mul(k3_2))
            .add(f6.double().mul(k3_3)).double().neg();
        let c_q = f1.sqr().mul(k1_4)
            .sub(f0.mul(f3).mul4().mul(k1_3).mul(k2))
            .sub(f1.mul(f3).double().mul(k1_3).mul(k3))
            .add(f0.mul(f5).mul4().mul(k1_2).mul(k2).mul(k3))
            .add(f3.sqr().add(f1.mul(f5).double()).sub(f0.mul(f6).mul4()).mul(k1_2).mul(k3_2))
            .sub(f0.mul(f5).mul4().mul(k1).mul(k2_3))
            .add(f0.mul(f6).mul_i64(8).sub(f1.mul(f5).mul4()).mul(k1).mul(k2_2).mul(k3))
            .add(f1.mul(f6).mul4().mul(k1).mul(k2).mul(k3_2))
            .sub(f3.mul(f5).double().mul(k1).mul(k3_3))
            .sub(f0.mul(f6).mul4().mul(k2_4))
            .sub(f1.mul(f6).mul4().mul(k2_3).mul(k3))
            .sub(f3.mul(f6).mul4().mul(k2).mul(k3_3))
            .add(f5.sqr().mul(k3_4));
        let disc = b_q.sqr().sub(a_q.mul(c_q).mul4());
        if let Some(sd) = disc.sqrt() {
            let k4 = b_q.neg().add(sd).mul(a_q.double().inv());
            let pt = [k1, k2, k3, k4];
            if on_kummer_cf(a, b, pt) {
                return pt;
            }
        }
    }
    panic!("Failed to sample Kummer point on K_{{a,b}}");
}
