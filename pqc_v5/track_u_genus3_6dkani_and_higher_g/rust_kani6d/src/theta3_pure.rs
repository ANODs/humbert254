use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use crate::field_trait::FieldExt2;

#[inline(always)]
pub fn wht8<F: FieldExt2>(v: [F; 8]) -> [F; 8] {
    let mut a = v;
    for s in [1usize, 2, 4] {
        for i in (0..8).step_by(2 * s) {
            for j in 0..s {
                let x = a[i + j];
                let y = a[i + j + s];
                a[i + j] = x.add(y);
                a[i + j + s] = x.sub(y);
            }
        }
    }
    a
}

#[inline(always)]
pub fn norm_p8<F: FieldExt2>(pt: [F; 8]) -> [F; 8] {
    let lead = (0..8).find(|&i| !pt[i].is_zero()).expect("Zero P^7 point");
    if pt[lead] == F::ONE {
        return pt;
    }
    let inv_l = pt[lead].inv();
    let mut out = [F::ZERO; 8];
    for i in lead..8 {
        out[i] = pt[i].mul(inv_l);
    }
    out[lead] = F::ONE;
    out
}

#[inline]
pub fn cmp_pt8<F: FieldExt2>(a: &[F; 8], b: &[F; 8]) -> Ordering {
    for i in 0..8 {
        let ord = a[i].cmp_canonical(b[i]);
        if ord != Ordering::Equal {
            return ord;
        }
    }
    Ordering::Equal
}

pub struct BasisCtxP7<F: FieldExt2> {
    pub u: [F; 8],
    pub a_null: [F; 8],
    pub inv_u: [F; 8],
    pub inv_a: [F; 8],
    pub a_eps: [[F; 8]; 8],
    pub inv_a_eps: [[Option<F>; 8]; 8],
    pub lvl_sums: Vec<[[F; 8]; 64]>,
    pub lvl_has_zero: Vec<bool>,
    pub t2_lookup: HashMap<[F; 8], u8>,
    pub k_exp: usize,
    inv_sums_cache: RefCell<HashMap<usize, [Option<[F; 8]>; 64]>>,
}

#[inline(always)]
pub fn theta3_dbl_raw<F: FieldExt2>(inv_u: &[F; 8], inv_a: &[F; 8], pt: [F; 8]) -> [F; 8] {
    let mut sq = [F::ZERO; 8];
    for i in 0..8 {
        sq[i] = pt[i].sqr();
    }
    let y = wht8(sq);
    let mut t = [F::ZERO; 8];
    for i in 0..8 {
        t[i] = y[i].sqr().mul(inv_a[i]);
    }
    let h = wht8(t);
    let mut r = [F::ZERO; 8];
    for i in 0..8 {
        r[i] = h[i].mul(inv_u[i]);
    }
    r
}

#[inline]
pub fn theta3_dbl<F: FieldExt2>(inv_u: &[F; 8], inv_a: &[F; 8], pt: [F; 8]) -> [F; 8] {
    norm_p8(theta3_dbl_raw(inv_u, inv_a, pt))
}

#[inline(always)]
pub fn theta3_dadd_inv_raw<F: FieldExt2>(
    inv_a: &[F; 8],
    th_p: [F; 8],
    th_q: [F; 8],
    inv_pmq: &[F; 8],
) -> [F; 8] {
    let mut sqp = [F::ZERO; 8];
    let mut sqq = [F::ZERO; 8];
    for i in 0..8 {
        sqp[i] = th_p[i].sqr();
        sqq[i] = th_q[i].sqr();
    }
    let hq2 = wht8(sqp);
    let hr2 = wht8(sqq);
    let mut p = [F::ZERO; 8];
    for i in 0..8 {
        p[i] = hq2[i].mul(hr2[i]).mul(inv_a[i]);
    }
    let pp_pm = wht8(p);
    let mut r = [F::ZERO; 8];
    for i in 0..8 {
        r[i] = pp_pm[i].mul(inv_pmq[i]);
    }
    r
}

pub fn theta3_add_pm<F: FieldExt2>(inv_a_eps: &[[Option<F>; 8]; 8], th_p: [F; 8], th_q: [F; 8]) -> ([F; 8], [F; 8]) {
    let mut w_mat = [[F::ZERO; 8]; 8];
    for eps in 0..8 {
        let mut xp = [F::ZERO; 8];
        let mut yp = [F::ZERO; 8];
        for x in 0..8 {
            xp[x] = th_p[x ^ eps].mul(th_p[x]);
            yp[x] = th_q[x ^ eps].mul(th_q[x]);
        }
        let x_e = wht8(xp);
        let y_e = wht8(yp);
        let mut q_arr = [F::ZERO; 8];
        for chi in 0..8 {
            if let Some(ia) = inv_a_eps[eps][chi] {
                q_arr[chi] = x_e[chi].mul(y_e[chi]).mul(ia);
            }
        }
        let v_e = wht8(q_arr);
        for c in 0..8 {
            w_mat[c ^ eps][c] = v_e[c];
        }
    }

    if let Some(i0) = (0..8).find(|&i| !w_mat[i][i].is_zero()) {
        let mut j0 = None;
        let mut d2 = F::ZERO;
        for j in 0..8 {
            if j == i0 {
                continue;
            }
            let val = w_mat[i0][j].sqr().sub(w_mat[i0][i0].mul(w_mat[j][j]));
            if !val.is_zero() {
                d2 = val;
                j0 = Some(j);
                break;
            }
        }
        if j0.is_none() {
            let mut s_vec = [F::ZERO; 8];
            for c in 0..8 {
                s_vec[c] = w_mat[i0][c];
            }
            let sn = norm_p8(s_vec);
            return (sn, sn);
        }
        let j0 = j0.unwrap();
        let delta = d2.sqrt().expect("sqrt(d2) in theta3_add_pm");
        let inv2 = F::inv2();
        let mut s_out = [F::ZERO; 8];
        let mut d_out = [F::ZERO; 8];
        s_out[i0] = F::ONE;
        d_out[i0] = w_mat[i0][i0].mul(inv2);
        d_out[j0] = w_mat[i0][j0].add(delta).mul(inv2);
        s_out[j0] = w_mat[i0][j0].sub(delta).mul(inv2).mul(d_out[i0].inv());
        let inv_det = delta.inv();
        for c in 0..8 {
            if c == i0 || c == j0 {
                continue;
            }
            d_out[c] = d_out[j0].mul(w_mat[i0][c]).sub(d_out[i0].mul(w_mat[j0][c])).mul(inv_det);
            s_out[c] = s_out[i0].mul(w_mat[j0][c]).sub(s_out[j0].mul(w_mat[i0][c])).mul(inv_det);
        }
        (norm_p8(s_out), norm_p8(d_out))
    } else {
        let mut pair = None;
        'outer: for i in 0..8 {
            for j in (i + 1)..8 {
                if !w_mat[i][j].is_zero() {
                    pair = Some((i, j));
                    break 'outer;
                }
            }
        }
        let (i0, j0) = pair.expect("nonzero rank-2 W matrix");
        let mut s_out = [F::ZERO; 8];
        let mut d_out = [F::ZERO; 8];
        s_out[i0] = F::ONE;
        d_out[j0] = w_mat[i0][j0];
        let inv_dj = d_out[j0].inv();
        for c in 0..8 {
            if c == i0 || c == j0 {
                continue;
            }
            s_out[c] = w_mat[j0][c].mul(inv_dj);
            d_out[c] = w_mat[i0][c];
        }
        (norm_p8(s_out), norm_p8(d_out))
    }
}

pub fn theta3_halve_one<F: FieldExt2>(
    u: &[F; 8],
    a_null: &[F; 8],
    a_eps: &[[F; 8]; 8],
    pt_2q: [F; 8],
) -> [F; 8] {
    let mut prod = [F::ZERO; 8];
    for i in 0..8 {
        prod[i] = u[i].mul(pt_2q[i]);
    }
    let hu = wht8(prod);
    let mut ah = [F::ZERO; 8];
    for i in 0..8 {
        ah[i] = a_null[i].mul(hu[i]);
    }
    let lead_r = (0..8).find(|&i| !ah[i].is_zero()).expect("nonzero ah");
    let inv_r0 = ah[lead_r].inv();
    let mut roots = [F::ZERO; 8];
    let mut nz_r = Vec::with_capacity(8);
    for i in 0..8 {
        roots[i] = ah[i].mul(inv_r0).sqrt().expect("2-divisible sqrt");
        if !roots[i].is_zero() {
            nz_r.push(i);
        }
    }

    let mut num_eps = [[F::ZERO; 8]; 8];
    for eps in 1..8 {
        let mut arr = [F::ZERO; 8];
        for x in 0..8 {
            arr[x] = pt_2q[x ^ eps].mul(u[x]);
        }
        let rhs_r = wht8(arr);
        for chi in 0..8 {
            num_eps[eps][chi] = rhs_r[chi].mul(a_eps[eps][chi]);
        }
    }

    let n_free = nz_r.len() - 1;
    let mut seen_sq: HashSet<[F; 8]> = HashSet::new();
    let mut cands: Vec<[F; 8]> = Vec::new();

    for mask in 0..(1usize << n_free) {
        let mut ym = roots;
        for (bit, &r_idx) in nz_r[1..].iter().enumerate() {
            if (mask >> bit) & 1 != 0 {
                ym[r_idx] = ym[r_idx].neg();
            }
        }
        let hy = wht8(ym);
        let Some(lead) = (0..8).find(|&x| !hy[x].is_zero()) else { continue; };
        let inv_hl = hy[lead].inv();
        let mut norm_hy = [F::ZERO; 8];
        for x in 0..8 {
            norm_hy[x] = hy[x].mul(inv_hl);
        }
        if !seen_sq.insert(norm_hy) {
            continue;
        }
        let mut r_cands = [F::ZERO; 8];
        let mut ok = true;
        for x in 0..8 {
            if let Some(rt) = norm_hy[x].sqrt() {
                r_cands[x] = rt;
            } else {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        let mut basis_rows: Vec<(usize, u8)> = Vec::new();
        let mut free_sign_x: Vec<usize> = Vec::new();
        for x in 0..8 {
            if r_cands[x].is_zero() {
                continue;
            }
            let mut cur_v: u8 = 1 | (((x as u8) & 1) << 1) | (((x as u8) & 2) << 1) | (((x as u8) & 4) << 1);
            for &(p_col, br) in &basis_rows {
                if (cur_v >> p_col) & 1 != 0 {
                    cur_v ^= br;
                }
            }
            if cur_v != 0 {
                let p_col = cur_v.trailing_zeros() as usize;
                basis_rows.push((p_col, cur_v));
            } else {
                free_sign_x.push(x);
            }
        }

        for s in 0..(1usize << free_sign_x.len()) {
            let mut cand = r_cands;
            for (bit, &idx) in free_sign_x.iter().enumerate() {
                if (s >> bit) & 1 != 0 {
                    cand[idx] = cand[idx].neg();
                }
            }
            let mut ok_r = true;
            for eps in 1..8 {
                let mut prod_c = [F::ZERO; 8];
                for x in 0..8 {
                    prod_c[x] = cand[x ^ eps].mul(cand[x]);
                }
                let hq = wht8(prod_c);
                let mut hq_sq = [F::ZERO; 8];
                for chi in 0..8 {
                    hq_sq[chi] = hq[chi].sqr();
                }
                let mut ref_num = F::ZERO;
                let mut ref_den = F::ZERO;
                let mut has_ref = false;
                for chi in 0..8 {
                    let num = num_eps[eps][chi];
                    let den = hq_sq[chi];
                    if den.is_zero() {
                        if !num.is_zero() {
                            ok_r = false;
                            break;
                        }
                    } else {
                        if num.is_zero() {
                            ok_r = false;
                            break;
                        }
                        if !has_ref {
                            ref_num = num;
                            ref_den = den;
                            has_ref = true;
                        } else if num.mul(ref_den) != ref_num.mul(den) {
                            ok_r = false;
                            break;
                        }
                    }
                }
                if !ok_r {
                    break;
                }
            }
            if ok_r {
                cands.push(norm_p8(cand));
            }
        }
    }
    *cands.iter().min_by(|a, b| cmp_pt8(a, b)).expect("halving candidate")
}

pub fn build_det_basis_full_p7<F: FieldExt2>(u_in: [F; 8], k_exp: usize) -> BasisCtxP7<F> {
    let u = norm_p8(u_in);
    let mut u_sq = [F::ZERO; 8];
    for i in 0..8 {
        u_sq[i] = u[i].sqr();
    }
    let a_null = wht8(u_sq);
    let inv_u_v = F::batch_inv(&u);
    let inv_a_v = F::batch_inv(&a_null);
    let mut inv_u = [F::ZERO; 8];
    let mut inv_a = [F::ZERO; 8];
    inv_u.copy_from_slice(&inv_u_v);
    inv_a.copy_from_slice(&inv_a_v);

    let mut a_eps = [[F::ZERO; 8]; 8];
    let mut inv_a_eps = [[None; 8]; 8];
    for eps in 0..8 {
        let mut prod = [F::ZERO; 8];
        for x in 0..8 {
            prod[x] = u[x ^ eps].mul(u[x]);
        }
        a_eps[eps] = wht8(prod);
        let nz_vals: Vec<F> = a_eps[eps].iter().copied().filter(|x| !x.is_zero()).collect();
        let nz_invs = F::batch_inv(&nz_vals);
        let mut it = nz_invs.into_iter();
        for chi in 0..8 {
            if !a_eps[eps][chi].is_zero() {
                inv_a_eps[eps][chi] = it.next();
            }
        }
    }

    let t2_masks = [8u8, 16, 32, 1, 2, 4];
    let mut sums1 = [[F::ZERO; 8]; 64];
    let mut t2_lookup: HashMap<[F; 8], u8> = HashMap::with_capacity(64);
    for m in 0..64u8 {
        let mut ab = 0u8;
        for c in 0..6 {
            if (m >> c) & 1 != 0 {
                ab ^= t2_masks[c];
            }
        }
        let a_b = (ab >> 3) as usize;
        let b_b = (ab & 7) as usize;
        let mut pt = [F::ZERO; 8];
        for c in 0..8 {
            let val = u[c ^ b_b];
            pt[c] = if ((c & a_b).count_ones() & 1) != 0 { val.neg() } else { val };
        }
        let pn = norm_p8(pt);
        sums1[m as usize] = pn;
        t2_lookup.insert(pn, m);
    }

    let mut lvl_sums = vec![sums1];
    let has_z0 = sums1.iter().any(|pt| pt.iter().any(|x| x.is_zero()));
    let mut lvl_has_zero = vec![has_z0];

    if k_exp >= 2 {
        let mut p2 = [[F::ZERO; 8]; 6];
        for c in 0..6 {
            p2[c] = theta3_halve_one(&u, &a_null, &a_eps, sums1[1usize << c]);
        }
        let mut s2_0j = [[F::ZERO; 8]; 6];
        let mut d2_0j = [[F::ZERO; 8]; 6];
        for j in 1..6 {
            let (x1, x2) = theta3_add_pm(&inv_a_eps, p2[0], p2[j]);
            if cmp_pt8(&x1, &x2) != Ordering::Greater {
                s2_0j[j] = x1;
                d2_0j[j] = x2;
            } else {
                s2_0j[j] = x2;
                d2_0j[j] = x1;
            }
        }
        let mut sums2 = [[F::ZERO; 8]; 64];
        sums2[0] = u;
        for c in 0..6 {
            sums2[1usize << c] = p2[c];
        }
        for j in 1..6 {
            sums2[1 | (1usize << j)] = s2_0j[j];
        }
        for i in 1..6 {
            for j in (i + 1)..6 {
                let (a1, a2) = theta3_add_pm(&inv_a_eps, p2[i], p2[j]);
                let (c1, c2) = theta3_add_pm(&inv_a_eps, s2_0j[i], d2_0j[j]);
                sums2[(1usize << i) | (1usize << j)] = if a1 == c1 || a1 == c2 { a1 } else { a2 };
            }
        }
        for w in 3..=6 {
            for m in 0..64usize {
                if m.count_ones() as usize != w {
                    continue;
                }
                let mut bits = [0usize; 6];
                let mut nb = 0;
                for c in 0..6 {
                    if (m >> c) & 1 != 0 {
                        bits[nb] = c;
                        nb += 1;
                    }
                }
                let (c0, c1) = (bits[0], bits[1]);
                let rest = m ^ (1usize << c0) ^ (1usize << c1);
                let pair = sums2[(1usize << c0) | (1usize << c1)];
                let (s1a, s1b) = theta3_add_pm(&inv_a_eps, sums2[m ^ (1usize << c1)], p2[c1]);
                let (s2a, s2b) = theta3_add_pm(&inv_a_eps, sums2[rest], pair);
                let m1a = s1a == s2a || s1a == s2b;
                let m1b = s1b == s2a || s1b == s2b;
                if m1a ^ m1b {
                    sums2[m] = if m1a { s1a } else { s1b };
                } else {
                    let mut picked = None;
                    for &cb in &bits[2..nb] {
                        let pair_b = sums2[(1usize << c0) | (1usize << cb)];
                        let (sba, sbb) = theta3_add_pm(&inv_a_eps, sums2[m ^ (1usize << c0) ^ (1usize << cb)], pair_b);
                        let ma = s1a == sba || s1a == sbb;
                        let mb = s1b == sba || s1b == sbb;
                        if ma ^ mb {
                            picked = Some(if ma { s1a } else { s1b });
                            break;
                        }
                    }
                    sums2[m] = picked.expect("unique sums2");
                }
            }
        }
        lvl_has_zero.push(sums2.iter().any(|pt| pt.iter().any(|x| x.is_zero())));
        lvl_sums.push(sums2);
    }

    for _lvl in 3..=k_exp {
        let p_prev = lvl_sums.last().unwrap().clone();
        let mut p_cur = [[F::ZERO; 8]; 6];
        for c in 0..6 {
            p_cur[c] = theta3_halve_one(&u, &a_null, &a_eps, p_prev[1usize << c]);
        }
        let mut sums_cur = [[F::ZERO; 8]; 64];
        sums_cur[0] = u;
        for c in 0..6 {
            sums_cur[1usize << c] = p_cur[c];
        }
        for w in 2..=6 {
            for m in 0..64usize {
                if m.count_ones() as usize != w {
                    continue;
                }
                let c = m.trailing_zeros() as usize;
                let prev = m ^ (1usize << c);
                let (x1, x2) = theta3_add_pm(&inv_a_eps, sums_cur[prev], p_cur[c]);
                let d1 = theta3_dbl(&inv_u, &inv_a, x1);
                if d1 == p_prev[m] {
                    sums_cur[m] = x1;
                } else {
                    sums_cur[m] = x2;
                }
            }
        }
        lvl_has_zero.push(sums_cur.iter().any(|pt| pt.iter().any(|x| x.is_zero())));
        lvl_sums.push(sums_cur);
    }

    BasisCtxP7 {
        u,
        a_null,
        inv_u,
        inv_a,
        a_eps,
        inv_a_eps,
        lvl_sums,
        lvl_has_zero,
        t2_lookup,
        k_exp,
        inv_sums_cache: RefCell::new(HashMap::new()),
    }
}

fn get_inv_sums_lvl<F: FieldExt2>(ctx: &BasisCtxP7<F>, lvl_idx: usize) -> [Option<[F; 8]>; 64] {
    if let Some(&cached) = ctx.inv_sums_cache.borrow().get(&lvl_idx) {
        return cached;
    }
    let sums_b = &ctx.lvl_sums[lvl_idx];
    let mut flat = Vec::with_capacity(63 * 8);
    let mut pos_map = [None; 64];
    for (m, pt) in sums_b.iter().enumerate() {
        if m != 0 && !pt.iter().any(|x| x.is_zero()) {
            pos_map[m] = Some(flat.len());
            flat.extend_from_slice(pt);
        }
    }
    let invs = F::batch_inv(&flat);
    let mut res = [None; 64];
    for m in 1..64 {
        if let Some(p0) = pos_map[m] {
            let mut arr = [F::ZERO; 8];
            arr.copy_from_slice(&invs[p0..p0 + 8]);
            res[m] = Some(arr);
        }
    }
    ctx.inv_sums_cache.borrow_mut().insert(lvl_idx, res);
    res
}

pub fn eval_6d_ladder_ctx<F: FieldExt2>(ctx: &BasisCtxP7<F>, mut b_bits: usize, w_vec: &[u128; 6]) -> [F; 8] {
    let mut w = [0u128; 6];
    let mask = if b_bits == 128 { u128::MAX } else { (1u128 << b_bits) - 1 };
    let mut tz = b_bits as u32;
    let mut any_nz = false;
    for c in 0..6 {
        w[c] = w_vec[c] & mask;
        if w[c] != 0 {
            any_nz = true;
            tz = tz.min(w[c].trailing_zeros());
        }
    }
    if !any_nz {
        return ctx.u;
    }
    let nz_count = w.iter().filter(|&&x| x != 0).count();
    if nz_count == 1 {
        if let Some(j) = (0..6).find(|&c| w[c] == 1) {
            return ctx.lvl_sums[b_bits - 1][1usize << j];
        }
    }
    let mut tz = tz as usize;
    if b_bits - tz == 1 {
        let mut msk = 0usize;
        for c in 0..6 {
            if ((w[c] >> tz) & 1) != 0 {
                msk |= 1usize << c;
            }
        }
        return ctx.lvl_sums[0][msk];
    }
    if b_bits - tz == 2 {
        let t2_masks = [8usize, 16, 32, 1, 2, 4];
        let mut mlo = 0usize;
        let mut mhi = 0usize;
        for c in 0..6 {
            let ws = w[c] >> tz;
            if (ws & 1) != 0 {
                mlo |= 1usize << c;
            }
            if (ws & 2) != 0 {
                mhi |= 1usize << c;
            }
        }
        let q_lo = ctx.lvl_sums[1][mlo];
        let mut ab = 0usize;
        for c in 0..6 {
            if ((mhi >> c) & 1) != 0 {
                ab ^= t2_masks[c];
            }
        }
        let a_b = ab >> 3;
        let b_b = ab & 7;
        let mut out = [F::ZERO; 8];
        for c in 0..8 {
            let val = q_lo[c ^ b_b];
            out[c] = if ((c & a_b).count_ones() & 1) != 0 { val.neg() } else { val };
        }
        return norm_p8(out);
    }
    while tz > 0 && ctx.lvl_has_zero[b_bits - tz - 1] {
        tz -= 1;
    }
    if tz > 0 {
        b_bits -= tz;
        for c in 0..6 {
            w[c] >>= tz;
        }
    }
    let lvl_idx = b_bits - 1;
    let sums_b = &ctx.lvl_sums[lvl_idx];
    let inv_sums_b = get_inv_sums_lvl(ctx, lvl_idx);
    let mut state = *sums_b;
    for bit_idx in (0..b_bits).rev() {
        let mut eps = 0usize;
        for c in 0..6 {
            if ((w[c] >> bit_idx) & 1) != 0 {
                eps |= 1usize << c;
            }
        }
        if bit_idx == 0 {
            if eps == 0 {
                return norm_p8(theta3_dbl_raw(&ctx.inv_u, &ctx.inv_a, state[0]));
            }
            let out = if let Some(ref inv_d) = inv_sums_b[eps] {
                theta3_dadd_inv_raw(&ctx.inv_a, state[eps], state[0], inv_d)
            } else {
                theta3_add_pm(&ctx.inv_a_eps, state[eps], state[0]).0
            };
            return norm_p8(out);
        }
        let mut nxt = [[F::ZERO; 8]; 64];
        for m in 0..64 {
            let r_idx = eps | m;
            let s_idx = eps & m;
            let diff_idx = r_idx ^ s_idx;
            if diff_idx == 0 {
                nxt[m] = theta3_dbl_raw(&ctx.inv_u, &ctx.inv_a, state[r_idx]);
            } else if let Some(ref inv_d) = inv_sums_b[diff_idx] {
                nxt[m] = theta3_dadd_inv_raw(&ctx.inv_a, state[r_idx], state[s_idx], inv_d);
            } else {
                nxt[m] = theta3_add_pm(&ctx.inv_a_eps, state[r_idx], state[s_idx]).0;
            }
        }
        state = nxt;
    }
    norm_p8(state[0])
}
