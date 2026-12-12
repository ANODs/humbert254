use crate::field_trait::FieldExt2;
use crate::t2_ferrari::{
    ferrari_sorted_branches, is_origin, on_kummer_cf, KPoint2, PhiStep,
};

/// Exact affine point on E_0: y^2 = x^3 + x over F_{p^2} (None = point at infinity O).
pub type E0Point<F> = Option<(F, F)>;

#[inline]
pub fn e0_i<F: FieldExt2>(p: E0Point<F>) -> E0Point<F> {
    p.map(|(x, y)| (x.neg(), F::imag_unit().mul(y)))
}

// ============================================================================
// Exact Polynomial Arithmetic over F_{p^2} for Mumford Addition on C & Gluing
// ============================================================================
fn p_trim<F: FieldExt2>(v: &mut Vec<F>) {
    while v.len() > 1 && v.last().unwrap().is_zero() {
        v.pop();
    }
}

fn p_add<F: FieldExt2>(a: &[F], b: &[F]) -> Vec<F> {
    let n = a.len().max(b.len());
    let mut out = vec![F::ZERO; n];
    for (i, &x) in a.iter().enumerate() { out[i] = out[i].add(x); }
    for (i, &x) in b.iter().enumerate() { out[i] = out[i].add(x); }
    p_trim(&mut out);
    out
}

fn p_sub<F: FieldExt2>(a: &[F], b: &[F]) -> Vec<F> {
    let neg_b: Vec<F> = b.iter().map(|x| x.neg()).collect();
    p_add(a, &neg_b)
}

fn p_mul<F: FieldExt2>(a: &[F], b: &[F]) -> Vec<F> {
    let mut out = vec![F::ZERO; a.len() + b.len() - 1];
    for (i, &ai) in a.iter().enumerate() {
        for (j, &bj) in b.iter().enumerate() {
            out[i + j] = out[i + j].add(ai.mul(bj));
        }
    }
    p_trim(&mut out);
    out
}

fn p_scale<F: FieldExt2>(s: F, a: &[F]) -> Vec<F> {
    let mut out: Vec<F> = a.iter().map(|&x| s.mul(x)).collect();
    p_trim(&mut out);
    out
}

fn p_divmod<F: FieldExt2>(a_in: &[F], b_in: &[F]) -> (Vec<F>, Vec<F>) {
    let mut a = a_in.to_vec();
    let mut b = b_in.to_vec();
    p_trim(&mut a);
    p_trim(&mut b);
    if a.len() < b.len() {
        return (vec![F::ZERO], a);
    }
    let mut q = vec![F::ZERO; a.len() - b.len() + 1];
    let inv_lb = b.last().unwrap().inv();
    for i in (0..=(a.len() - b.len())).rev() {
        let c = a[i + b.len() - 1].mul(inv_lb);
        q[i] = c;
        for j in 0..b.len() {
            a[i + j] = a[i + j].sub(c.mul(b[j]));
        }
    }
    p_trim(&mut q);
    p_trim(&mut a);
    (q, a)
}

fn p_xgcd<F: FieldExt2>(a: &[F], b: &[F]) -> (Vec<F>, Vec<F>, Vec<F>) {
    let (mut r0, mut r1) = (a.to_vec(), b.to_vec());
    let (mut s0, mut s1) = (vec![F::ONE], vec![F::ZERO]);
    let (mut t0, mut t1) = (vec![F::ZERO], vec![F::ONE]);
    while !(r1.len() == 1 && r1[0].is_zero()) {
        let (q, r2) = p_divmod(&r0, &r1);
        let s2 = p_sub(&s0, &p_mul(&q, &s1));
        let t2 = p_sub(&t0, &p_mul(&q, &t1));
        r0 = r1; r1 = r2;
        s0 = s1; s1 = s2;
        t0 = t1; t1 = t2;
    }
    let inv_l = r0.last().unwrap().inv();
    (p_scale(inv_l, &r0), p_scale(inv_l, &s0), p_scale(inv_l, &t0))
}

fn cantor_add_c<F: FieldExt2>(d1: (&[F], &[F]), d2: (&[F], &[F]), f_c: &[F]) -> (Vec<F>, Vec<F>) {
    let (u1, v1) = d1;
    let (u2, v2) = d2;
    let (d_1, e1, e2) = p_xgcd(u1, u2);
    let (d, c1, c2) = p_xgcd(&d_1, &p_add(v1, v2));
    let s1 = p_mul(&c1, &e1);
    let s2 = p_mul(&c1, &e2);
    let s3 = c2;
    let mut u = p_divmod(&p_mul(u1, u2), &p_mul(&d, &d)).0;
    let v_num = p_add(
        &p_add(&p_mul(&p_mul(&s1, u1), v2), &p_mul(&p_mul(&s2, u2), v1)),
        &p_mul(&s3, &p_add(&p_mul(v1, v2), f_c)),
    );
    let mut v = p_divmod(&p_divmod(&v_num, &d).0, &u).1;
    while u.len() - 1 > 2 {
        let u_new_raw = p_divmod(&p_sub(f_c, &p_mul(&v, &v)), &u).0;
        let inv_l = u_new_raw.last().unwrap().inv();
        let u_new = p_scale(inv_l, &u_new_raw);
        let neg_v: Vec<F> = v.iter().map(|x| x.neg()).collect();
        let v_new = p_divmod(&neg_v, &u_new).1;
        u = u_new;
        v = v_new;
    }
    let inv_l = u.last().unwrap().inv();
    u = p_scale(inv_l, &u);
    (u, v)
}

/// Precomputed constants for the exact O_5-linear gluing map:
///   Psi_glue : (E_0 x E_0, Phi) --(2,2)--> (K_{-7744/9261, 234256/194481}, phi_{a1, b1})
pub struct GlueContext<F: FieldExt2> {
    pub a1: F,
    pub b1: F,
    pub t_split: F,
    u_m: F,
    lam_m: F,
    v_m: F,
    inv_slead: F,
    alpha1: F,
    alpha2: F,
    f_c: [F; 7],
}

impl<F: FieldExt2> GlueContext<F> {
    pub fn new() -> Self {
        let a1 = F::from_frac_i64(-7744, 9261);
        let b1 = F::from_frac_i64(234256, 194481);
        let t_split = F::from_frac_i64(176, 147);

        let s5 = F::from_u64(5).sqrt().expect("sqrt(5)");
        let s2 = F::from_u64(2).sqrt().expect("sqrt(2)");
        let varphi = F::ONE.add(s5).mul(F::inv2());
        let c22_21 = F::from_frac_i64(22, 21);

        let u_m = F::imag_unit().mul(s2).mul(varphi);
        let lam_m = c22_21.mul(varphi);
        let v_m = F::imag_unit().mul(s2).mul(c22_21).neg();
        let lead = F::from_i64(-44).mul(F::from_u64(2).add(s5));
        let slead = lead.sqrt().expect("sqrt(lead)");
        let inv_slead = slead.inv();

        let neg27i = F::imag_unit().mul_i64(-27);
        let alpha1 = neg27i.sqrt().expect("alpha1");
        let alpha2 = neg27i.mul(F::from_u64(8).inv()).sqrt().expect("alpha2");
        let f_c = [
            F::from_u64(8), F::ZERO, F::from_i64(-6), F::ZERO, F::from_i64(-3), F::ZERO, F::ONE,
        ];

        Self { a1, b1, t_split, u_m, lam_m, v_m, inv_slead, alpha1, alpha2, f_c }
    }

    /// Exact closed-form Psi_glue : E_0 x E_0 -> K_{a1, b1} in Cassels-Flynn coordinates!
    pub fn psi_glue(&self, p: E0Point<F>, q: E0Point<F>) -> KPoint2<F> {
        let d1: (Vec<F>, Vec<F>) = match p {
            None => (vec![F::ONE], vec![F::ZERO]),
            Some((x0, y0)) => {
                let x1 = F::imag_unit().mul_i64(3).mul(x0).add(F::ONE);
                let y1 = self.alpha1.mul(y0);
                (vec![x1.neg(), F::ZERO, F::ONE], vec![y1])
            }
        };
        let d2: (Vec<F>, Vec<F>) = match q {
            None => (vec![F::ONE], vec![F::ZERO]),
            Some(_) => {
                let (x0, y0) = e0_i(q).unwrap();
                let x2 = F::imag_unit().mul_i64(3).mul(F::inv4()).mul(x0).add(F::inv4());
                let y2 = self.alpha2.mul(y0);
                let inv_x2 = x2.inv();
                (vec![inv_x2.neg(), F::ZERO, F::ONE], vec![F::ZERO, y2.mul(inv_x2)])
            }
        };
        let (u, v) = cantor_add_c((&d1.0, &d1.1), (&d2.0, &d2.1), &self.f_c);
        if u.len() == 1 {
            return [F::ZERO, F::ZERO, F::ZERO, F::ONE];
        }
        assert_eq!(u.len(), 3, "Expected degree-2 divisor in Psi_glue");

        let num_z = [self.v_m, self.u_m];
        let den_z = [self.lam_m, F::ONE];
        let d2p = p_mul(&den_z, &den_z);
        let ndp = p_mul(&num_z, &den_z);
        let n2p = p_mul(&num_z, &num_z);
        let mut big_u = p_add(
            &p_add(&p_scale(u[0], &d2p), &p_scale(u[1], &ndp)),
            &p_scale(u[2], &n2p),
        );
        let inv_l = big_u.last().unwrap().inv();
        big_u = p_scale(inv_l, &big_u);
        let s_val = big_u[1].neg();
        let p_val = big_u[0];

        let d3p = p_mul(&d2p, &den_z);
        let v0 = if !v.is_empty() { v[0] } else { F::ZERO };
        let v1 = if v.len() > 1 { v[1] } else { F::ZERO };
        let v_num = p_add(&p_scale(v0, &d3p), &p_scale(v1, &p_mul(&num_z, &d2p)));
        let big_v = p_divmod(&p_scale(self.inv_slead, &v_num), &big_u).1;
        let vv0 = if !big_v.is_empty() { big_v[0] } else { F::ZERO };
        let vv1 = if big_v.len() > 1 { big_v[1] } else { F::ZERO };

        let f0 = self.a1.sqr().mul_i64(5).sub(self.b1.mul_i64(4));
        let f1 = self.b1.mul_i64(-4);
        let f3 = self.a1.mul_i64(10);
        let f5 = F::from_i64(-4);
        let p2 = p_val.sqr();
        let big_f0 = f0.double()
            .add(f1.mul(s_val))
            .add(f3.mul(s_val).mul(p_val))
            .add(f5.mul(s_val).mul(p2))
            .add(p2.mul(p_val).double());
        let y1y2 = vv1.sqr().mul(p_val).add(vv1.mul(vv0).mul(s_val)).add(vv0.sqr());
        let disc_u = s_val.sqr().sub(p_val.mul4());
        let k = [disc_u, s_val.mul(disc_u), p_val.mul(disc_u), big_f0.sub(y1y2.double())];
        assert!(on_kummer_cf(self.a1, self.b1, k), "Psi_glue output not on K_{{a1,b1}}!");
        k
    }

    /// Balanced-tree O(N log N) O_5-IdealToIsogeny evaluation from an order-2^e kernel point
    /// T = (P, Q) in E_0[2^e]^2 (with 2^{e-1} T in K_4):
    ///   - Glues T -> k^(1) in K_{a1, b1}
    ///   - Walks (e - 1) non-backtracking (2,2)-Richelot steps using PhiStep (3S+39M+0I)
    ///     and [2]_K = Phi_{t_back} o Phi_t
    ///   - Returns (a_end, b_end, t_back_end, branches_u8)!
    pub fn ideal_to_isogeny_from_point(&self, p: E0Point<F>, q: E0Point<F>, e: usize) -> (F, F, F, Vec<u8>) {
        let k_start = self.psi_glue(p, q);
        let steps = e - 1;
        let mut a = self.a1;
        let mut b = self.b1;
        let mut tb = self.t_split;
        let mut branches = Vec::with_capacity(steps);

        // Stack of (kummer_pt, remaining_order_log2)
        let mut stack: Vec<(KPoint2<F>, usize)> = Vec::with_capacity(32);
        stack.push((k_start, steps));

        for _s_idx in 0..steps {
            let cands = ferrari_sorted_branches(a, b, tb).expect("Ferrari in IdealToIsogeny");
            let (mut cur_k, mut cur_log) = *stack.last().unwrap();
            if cur_log > 1 {
                // Build [2]_K = Phi_{tb'} o Phi_t doubler (step >= 1 uses tb directly; step 0 fallback uses 2 smooth cands)
                let single_doubler: Option<(PhiStep<F>, PhiStep<F>)> =
                    PhiStep::from_step(a, b, tb).and_then(|(a2, b2, tb2, phi1)| {
                        PhiStep::from_step(a2, b2, tb2).map(|(_, _, _, phi2)| (phi1, phi2))
                    });
                let fallback_doublers: Vec<(PhiStep<F>, PhiStep<F>)> = if single_doubler.is_none() {
                    cands[..2].iter().filter_map(|&cr| {
                        PhiStep::from_step(a, b, cr).and_then(|(a2, b2, tb2, phi1)| {
                            PhiStep::from_step(a2, b2, tb2).map(|(_, _, _, phi2)| (phi1, phi2))
                        })
                    }).collect()
                } else {
                    Vec::new()
                };

                while cur_log > 1 {
                    let half = cur_log / 2;
                    let mut nxt_k = cur_k;
                    for _ in 0..half {
                        nxt_k = if let Some((ref p1, ref p2)) = single_doubler {
                            p2.eval_cf(p1.eval_cf(nxt_k))
                        } else {
                            let mut out = nxt_k;
                            for (p1, p2) in &fallback_doublers {
                                let mid = p1.eval_cf(nxt_k);
                                if !is_origin(mid) {
                                    out = p2.eval_cf(mid);
                                    break;
                                }
                            }
                            out
                        };
                    }
                    cur_k = nxt_k;
                    cur_log -= half;
                    stack.push((cur_k, cur_log));
                }
            }

            let (k2, ord2) = stack.pop().unwrap();
            assert_eq!(ord2, 1);
            assert!(!is_origin(k2), "Kernel point collapsed!");

            let mut chosen = None;
            for (br_idx, &t_cand) in cands.iter().enumerate() {
                if let Some((ap, bp, tb_next, phi_step)) = PhiStep::from_step(a, b, t_cand) {
                    let img2 = phi_step.eval_cf(k2);
                    if is_origin(img2) {
                        chosen = Some((br_idx as u8, ap, bp, tb_next, phi_step));
                        break;
                    }
                }
            }
            let (br_idx, ap, bp, tb_next, phi_step) = chosen.expect("No Richelot root killed k2!");
            branches.push(br_idx);

            for (pt, lg) in stack.iter_mut() {
                *pt = phi_step.eval_cf(*pt);
                *lg -= 1;
            }
            a = ap;
            b = bp;
            tb = tb_next;
        }
        (a, b, tb, branches)
    }
}
