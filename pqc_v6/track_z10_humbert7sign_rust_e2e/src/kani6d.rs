//! Clean WHT-64 6D-Kani (`P^63`) doubling, generic `(2^6)`-isogeny step, WHT-4096 splitting
//! detection (`784 / 2080` vanishing even theta-nulls), product factor extraction, and full
//! pure-`P^7` 6D-Kani verification diamond (`#![forbid(unsafe_code)]`, zero external crates).
//!
//! Ported cleanly from Track U (`rust_kani6d`) onto `libh7::field::FieldExt2` and `libh7::theta_h7`.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::time::Instant;

use crate::field::FieldExt2;
use crate::theta_h7::{check_full10, norm_p8, proj_eq8, wht8};

// ============================================================================
// 1. WHT-64, P^63 Primitives, and 6D Doubling
// ============================================================================

/// 64-point Walsh-Hadamard transform `H_64` (`H_64^2 = 64 I_64`).
#[inline(always)]
pub fn wht64<F: FieldExt2>(mut a: [F; 64]) -> [F; 64] {
    let mut step = 1usize;
    while step < 64 {
        let blk = step * 2;
        for i in (0..64).step_by(blk) {
            for j in 0..step {
                let x = a[i + j];
                let y = a[i + j + step];
                a[i + j] = x.add(y);
                a[i + j + step] = x.sub(y);
            }
        }
        step <<= 1;
    }
    a
}

#[inline(always)]
fn wht64_partial<F: FieldExt2>(mut a: [F; 64], mask: u8) -> [F; 64] {
    for k in 0..6 {
        if ((mask >> k) & 1) != 0 {
            let step = 1usize << k;
            let blk = step * 2;
            for i in (0..64).step_by(blk) {
                for j in 0..step {
                    let x = a[i + j];
                    let y = a[i + j + step];
                    a[i + j] = x.add(y);
                    a[i + j + step] = x.sub(y);
                }
            }
        }
    }
    a
}

/// Componentwise squaring in `P^63`.
#[inline(always)]
pub fn sqr64<F: FieldExt2>(v: &[F; 64]) -> [F; 64] {
    let mut out = [F::ZERO; 64];
    for i in 0..64 {
        out[i] = v[i].sqr();
    }
    out
}

/// Componentwise multiplication in `P^63`.
#[inline(always)]
pub fn mul64<F: FieldExt2>(a: &[F; 64], b: &[F; 64]) -> [F; 64] {
    let mut out = [F::ZERO; 64];
    for i in 0..64 {
        out[i] = a[i].mul(b[i]);
    }
    out
}

/// Non-panicking projective normalization of a `P^63` point.
#[inline]
pub fn norm_proj64_checked<F: FieldExt2>(v: [F; 64]) -> Option<[F; 64]> {
    let lead = (0..64).find(|&i| !v[i].is_zero())?;
    if v[lead] == F::ONE {
        return Some(v);
    }
    let inv_l = v[lead].inv();
    let mut out = [F::ZERO; 64];
    for i in lead..64 {
        out[i] = v[i].mul(inv_l);
    }
    out[lead] = F::ONE;
    Some(out)
}

/// Projective normalization of a `P^63` point (first nonzero coordinate scaled to `1`).
#[inline]
pub fn norm_proj64<F: FieldExt2>(v: [F; 64]) -> [F; 64] {
    norm_proj64_checked(v).expect("Zero P^63 point")
}

/// Tensor product `u_1 (x) u_2 in P^63` of two genus-3 level-(2,4) theta points in `P^7`.
#[inline]
pub fn tensor_product_p63<F: FieldExt2>(a: &[F; 8], b: &[F; 8]) -> [F; 64] {
    let mut out = [F::ZERO; 64];
    for u2 in 0..8 {
        for u1 in 0..8 {
            out[u1 + 8 * u2] = a[u1].mul(b[u2]);
        }
    }
    out
}

/// Fast 6D Lubicz-Robert theta doubling step in `P^63` (`2 * WHT-64 + 128 sqrs + 128 muls`).
#[inline(always)]
pub fn theta6_double_fast<F: FieldExt2>(inv_null: &[F; 64], inv_a: &[F; 64], pt: &[F; 64]) -> [F; 64] {
    let y = wht64(sqr64(pt));
    let mut y2_div_a = [F::ZERO; 64];
    for i in 0..64 {
        y2_div_a[i] = y[i].sqr().mul(inv_a[i]);
    }
    let h = wht64(y2_div_a);
    let mut out = [F::ZERO; 64];
    for i in 0..64 {
        out[i] = h[i].mul(inv_null[i]);
    }
    out
}

/// Output of a single generic 6D-Kani `(2^6)`-isogeny step in `P^63`.
#[derive(Clone, Debug)]
pub struct Kani6dStepOut<F: FieldExt2> {
    pub codomain_null: [F; 64],
    pub inv_tilde: [F; 64],
    pub u_phases: Option<[u8; 64]>,
}

/// Single generic 6D-Kani `(2^6)`-isogeny step in `P^63` from `null_c` and 6 order-2 kernel
/// points `r_cur[0..6]`, using exact 192-bit `F_2` Gaussian elimination for the sign/phase lift.
/// Returns the codomain theta-null `codomain_null` and pushforward tables `(inv_tilde, u_phases)`.
pub fn kani6d_generic_step<F: FieldExt2>(
    null_c: &[F; 64],
    r_cur: &[[F; 64]; 6],
    is_last: bool,
) -> Option<Kani6dStepOut<F>> {
    let a_cur = wht64(sqr64(null_c));
    let inv_a_vec = F::batch_inv(&a_cur);
    let mut inv_a_cur = [F::ZERO; 64];
    inv_a_cur.copy_from_slice(&inv_a_vec);

    let mut u_arr_g = [[F::ZERO; 64]; 6];
    for j in 0..6 {
        u_arr_g[j] = wht64(sqr64(&r_cur[j]));
    }
    let mut s_root_g = [F::ZERO; 64];
    let mut inv_s_root_g = [F::ZERO; 64];
    s_root_g[0] = F::ONE;
    inv_s_root_g[0] = F::ONE;
    let a0 = a_cur[0];
    let inv_a0 = inv_a_cur[0];
    let mut u0s = [F::ZERO; 6];
    for j in 0..6 {
        let bit = 1usize << j;
        let sr = a_cur[bit].mul(inv_a0).sqrt()?;
        s_root_g[bit] = sr;
        inv_s_root_g[bit] = sr.mul(a0).mul(inv_a_cur[bit]);
        u0s[j] = u_arr_g[j][0];
    }
    let inv_u0s = F::batch_inv(&u0s);
    let mut inv_cj = [F::ZERO; 6];
    for j in 0..6 {
        inv_cj[j] = s_root_g[1usize << j].mul(inv_u0s[j]);
    }
    let mut by_pop: Vec<Vec<usize>> = vec![Vec::new(); 7];
    for i in 0..64usize {
        by_pop[i.count_ones() as usize].push(i);
    }
    for w in 2..=6 {
        for &i in &by_pop[w] {
            let j = i.trailing_zeros() as usize;
            let prev = i ^ (1usize << j);
            let sr = u_arr_g[j][prev].mul(inv_cj[j]).mul(inv_s_root_g[prev]);
            s_root_g[i] = sr;
            inv_s_root_g[i] = sr.mul(a0).mul(inv_a_cur[i]);
        }
    }

    let sym_pairs: Vec<(usize, usize)> = (0..6)
        .flat_map(|r| (r..6).map(move |s| (r, s)))
        .collect();
    let n_b_g = if is_last { 36 } else { 21 };
    let n_vars_g = 64 + n_b_g + 6;
    let mut eq_g: Vec<([u64; 3], u8)> = Vec::with_capacity(6 * 64);
    for j in 0..6usize {
        let uj = &u_arr_g[j];
        let bit = 1usize << j;
        let mut c_j: Option<F> = None;
        for i in 0..64usize {
            let t = i ^ bit;
            if i > t {
                continue;
            }
            let inv_pair = inv_s_root_g[i].mul(inv_s_root_g[t]);
            for idx in [i, t] {
                let r_val = uj[idx].mul(inv_pair);
                let sig = if let Some(cj) = c_j {
                    if r_val == cj { 0 } else { 1 }
                } else {
                    c_j = Some(r_val);
                    0
                };
                let mut row = [0u64; 3];
                bit_xor_192(&mut row, i);
                bit_xor_192(&mut row, t);
                if is_last {
                    for r in 0..6 {
                        if ((idx >> r) & 1) != 0 {
                            bit_xor_192(&mut row, 64 + r * 6 + j);
                        }
                    }
                } else {
                    for (b_idx, &(r, ss)) in sym_pairs.iter().enumerate() {
                        let cond = if r == ss {
                            r == j && ((idx >> r) & 1) != 0
                        } else {
                            (ss == j && ((idx >> r) & 1) != 0) ^ (r == j && ((idx >> ss) & 1) != 0)
                        };
                        if cond {
                            bit_xor_192(&mut row, 64 + b_idx);
                        }
                    }
                }
                bit_xor_192(&mut row, 64 + n_b_g + j);
                eq_g.push((row, sig));
            }
        }
    }

    let sol_g = solve_f2_192(&eq_g, n_vars_g)?;
    let mut tilde_orig = [F::ZERO; 64];
    let mut inv_tilde_g = [F::ZERO; 64];
    for i in 0..64 {
        if bit_get_192(&sol_g, i) {
            tilde_orig[i] = s_root_g[i].neg();
            inv_tilde_g[i] = inv_s_root_g[i].neg();
        } else {
            tilde_orig[i] = s_root_g[i];
            inv_tilde_g[i] = inv_s_root_g[i];
        }
    }
    if is_last {
        let codomain_null = norm_proj64(wht64(tilde_orig));
        return Some(Kani6dStepOut { codomain_null, inv_tilde: inv_tilde_g, u_phases: None });
    }
    let mut b_mat_g = [[0u8; 6]; 6];
    for (b_idx, &(r, ss)) in sym_pairs.iter().enumerate() {
        let bit = if bit_get_192(&sol_g, 64 + b_idx) { 1 } else { 0 };
        b_mat_g[r][ss] = bit;
        b_mat_g[ss][r] = bit;
    }
    let u_ph_g = precompute_u_phases_6d(&b_mat_g);
    let codomain_null = norm_proj64(wht64(apply_u_phases_6d(&u_ph_g, &tilde_orig)));
    Some(Kani6dStepOut {
        codomain_null,
        inv_tilde: inv_tilde_g,
        u_phases: Some(u_ph_g),
    })
}

/// Push a `P^63` point through a generic 6D-Kani step returned by [`kani6d_generic_step`].
#[inline]
pub fn kani6d_push_point<F: FieldExt2>(step: &Kani6dStepOut<F>, pt: &[F; 64]) -> [F; 64] {
    let hp = wht64(sqr64(pt));
    let mut t_o = [F::ZERO; 64];
    for i in 0..64 {
        t_o[i] = hp[i].mul(step.inv_tilde[i]);
    }
    if let Some(ref ph) = step.u_phases {
        norm_proj64(wht64(apply_u_phases_6d(ph, &t_o)))
    } else {
        norm_proj64(wht64(t_o))
    }
}

// ============================================================================
// 2. Pure-P^7 Genus-3 Arithmetic (Doubling, dAdd, Add+/-, Halving, 6D Ladder)
// ============================================================================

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

/// Pure-`P^7` genus-3 Lubicz-Robert doubling (unnormalized).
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

/// Pure-`P^7` genus-3 normalized doubling.
#[inline]
pub fn theta3_dbl<F: FieldExt2>(inv_u: &[F; 8], inv_a: &[F; 8], pt: [F; 8]) -> [F; 8] {
    norm_p8(theta3_dbl_raw(inv_u, inv_a, pt))
}

/// Pure-`P^7` differential addition `P + Q` given pre-inverted `P - Q`.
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

/// Pure-`P^7` unordered `{P + Q, P - Q}` addition via rank-2 Riemann bilinear matrix.
pub fn theta3_add_pm<F: FieldExt2>(
    inv_a_eps: &[[Option<F>; 8]; 8],
    th_p: [F; 8],
    th_q: [F; 8],
) -> ([F; 8], [F; 8]) {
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
        let Some(j0) = j0 else {
            let mut s_vec = [F::ZERO; 8];
            s_vec.copy_from_slice(&w_mat[i0]);
            let sn = norm_p8(s_vec);
            return (sn, sn);
        };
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
            d_out[c] = d_out[j0]
                .mul(w_mat[i0][c])
                .sub(d_out[i0].mul(w_mat[j0][c]))
                .mul(inv_det);
            s_out[c] = s_out[i0]
                .mul(w_mat[j0][c])
                .sub(s_out[j0].mul(w_mat[i0][c]))
                .mul(inv_det);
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

/// Deterministic canonical halving of a `P^7` point.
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
        let Some(lead) = (0..8).find(|&x| !hy[x].is_zero()) else { continue };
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
            let mut cur_v: u8 =
                1 | (((x as u8) & 1) << 1) | (((x as u8) & 2) << 1) | (((x as u8) & 4) << 1);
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

/// Deterministic `2^k`-torsion basis context in pure `P^7` theta coordinates.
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
    pub t2_ab6: [usize; 6],
    pub k_exp: usize,
    inv_sums_cache: RefCell<HashMap<usize, [Option<[F; 8]>; 64]>>,
}

impl<F: FieldExt2> BasisCtxP7<F> {
    /// Construct a `BasisCtxP7` from precomputed level sums `lvl_sums[0..k_exp]`, automatically
    /// populating `t2_lookup`, `t2_ab6`, and `lvl_has_zero`.
    pub fn from_parts(
        u: [F; 8],
        a_null: [F; 8],
        inv_u: [F; 8],
        inv_a: [F; 8],
        a_eps: [[F; 8]; 8],
        inv_a_eps: [[Option<F>; 8]; 8],
        lvl_sums: Vec<[[F; 8]; 64]>,
        k_exp: usize,
    ) -> Option<Self> {
        let mut t2_lookup = HashMap::with_capacity(64);
        for m in 0..64u8 {
            t2_lookup.insert(lvl_sums[0][m as usize], m);
        }
        let mut t2_ab6 = [0usize; 6];
        for c in 0..6 {
            let bits = g3_2tor_bits(&u, &lvl_sums[0][1usize << c])?;
            t2_ab6[c] = ((bits[0] as usize) << 3)
                | ((bits[1] as usize) << 4)
                | ((bits[2] as usize) << 5)
                | (bits[3] as usize)
                | ((bits[4] as usize) << 1)
                | ((bits[5] as usize) << 2);
        }
        let lvl_has_zero: Vec<bool> = lvl_sums
            .iter()
            .map(|sums| sums.iter().any(|pt| pt.iter().any(|x| x.is_zero())))
            .collect();
        Some(Self {
            u,
            a_null,
            inv_u,
            inv_a,
            a_eps,
            inv_a_eps,
            lvl_sums,
            lvl_has_zero,
            t2_lookup,
            t2_ab6,
            k_exp,
            inv_sums_cache: RefCell::new(HashMap::new()),
        })
    }
}

/// Translate `pt` by the 2-torsion mask `msk` (6 bits in `ctx`'s basis).
#[inline]
pub fn translate_by_2tor_ctx<F: FieldExt2>(ctx: &BasisCtxP7<F>, pt: [F; 8], msk: usize) -> [F; 8] {
    let mut ab = 0usize;
    for c in 0..6 {
        if ((msk >> c) & 1) != 0 {
            ab ^= ctx.t2_ab6[c];
        }
    }
    let a_b = ab >> 3;
    let b_b = ab & 7;
    let mut out = [F::ZERO; 8];
    for c in 0..8 {
        let val = pt[c ^ b_b];
        out[c] = if ((c & a_b).count_ones() & 1) != 0 { val.neg() } else { val };
    }
    norm_p8(out)
}

/// Build a canonical `2^{k_exp}`-torsion basis context purely in `P^7` theta coordinates.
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
                        let (sba, sbb) = theta3_add_pm(
                            &inv_a_eps,
                            sums2[m ^ (1usize << c0) ^ (1usize << cb)],
                            pair_b,
                        );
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
        let p_prev = *lvl_sums.last().unwrap();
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
                sums_cur[m] = if d1 == p_prev[m] { x1 } else { x2 };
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
        t2_ab6: [8, 16, 32, 1, 2, 4],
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

/// Evaluate any linear combination `sum_{c=0}^5 w_vec[c] * P_c` on `A[2^{b_bits}]` via 6D differential ladder.
pub fn eval_6d_ladder_ctx<F: FieldExt2>(
    ctx: &BasisCtxP7<F>,
    b_bits: usize,
    w_vec: &[u128; 6],
) -> [F; 8] {
    if !crate::ladder_plan::enabled() {
        return eval_6d_ladder_ctx_original(ctx, b_bits, w_vec);
    }
    let result = eval_6d_ladder_ctx_pruned(ctx, b_bits, w_vec);
    #[cfg(feature = "ladder-check")]
    assert_eq!(result, eval_6d_ladder_ctx_original(ctx, b_bits, w_vec), "ladder differential check");
    result
}

fn eval_6d_ladder_ctx_original<F: FieldExt2>(
    ctx: &BasisCtxP7<F>,
    mut b_bits: usize,
    w_vec: &[u128; 6],
) -> [F; 8] {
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
        return translate_by_2tor_ctx(ctx, ctx.lvl_sums[1][mlo], mhi);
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

    // Active-coordinate subset reduction (`2^d` states instead of `64` when `d < 6`)
    // plus per-bit `h_sq[i] = wht8(sqr(state[i]))` precomputation (2x fewer squarings & WHT-8s).
    let mut act_cols = [0usize; 6];
    let mut d = 0usize;
    for c in 0..6 {
        if w[c] != 0 {
            act_cols[d] = c;
            d += 1;
        }
    }
    let n_sub = 1usize << d;
    let mut full_mask = [0usize; 64];
    let mut state = [[F::ZERO; 8]; 64];
    for sub in 0..n_sub {
        let mut fm = 0usize;
        for k in 0..d {
            if ((sub >> k) & 1) != 0 {
                fm |= 1usize << act_cols[k];
            }
        }
        full_mask[sub] = fm;
        state[sub] = sums_b[fm];
    }

    let mut h_sq = [[F::ZERO; 8]; 64];
    let mut nxt = [[F::ZERO; 8]; 64];
    for bit_idx in (0..b_bits).rev() {
        let mut eps_sub = 0usize;
        for k in 0..d {
            if ((w[act_cols[k]] >> bit_idx) & 1) != 0 {
                eps_sub |= 1usize << k;
            }
        }
        if bit_idx == 0 {
            if eps_sub == 0 {
                return norm_p8(theta3_dbl_raw(&ctx.inv_u, &ctx.inv_a, state[0]));
            }
            let diff_full = full_mask[eps_sub];
            let out = if let Some(ref inv_d) = inv_sums_b[diff_full] {
                theta3_dadd_inv_raw(&ctx.inv_a, state[eps_sub], state[0], inv_d)
            } else {
                theta3_add_pm(&ctx.inv_a_eps, state[eps_sub], state[0]).0
            };
            return norm_p8(out);
        }
        for sub in 0..n_sub {
            let mut sq = [F::ZERO; 8];
            for i in 0..8 {
                sq[i] = state[sub][i].sqr();
            }
            h_sq[sub] = wht8(sq);
        }
        for sub in 0..n_sub {
            let r_sub = eps_sub | sub;
            let s_sub = eps_sub & sub;
            let diff_sub = r_sub ^ s_sub;
            if diff_sub == 0 {
                let hr = &h_sq[r_sub];
                let mut t = [F::ZERO; 8];
                for i in 0..8 {
                    t[i] = hr[i].sqr().mul(ctx.inv_a[i]);
                }
                let h = wht8(t);
                let mut out = [F::ZERO; 8];
                for i in 0..8 {
                    out[i] = h[i].mul(ctx.inv_u[i]);
                }
                nxt[sub] = out;
            } else if let Some(ref inv_d) = inv_sums_b[full_mask[diff_sub]] {
                let hr = &h_sq[r_sub];
                let hs = &h_sq[s_sub];
                let mut p = [F::ZERO; 8];
                for i in 0..8 {
                    p[i] = hr[i].mul(hs[i]).mul(ctx.inv_a[i]);
                }
                let pp = wht8(p);
                let mut out = [F::ZERO; 8];
                for i in 0..8 {
                    out[i] = pp[i].mul(inv_d[i]);
                }
                nxt[sub] = out;
            } else {
                nxt[sub] = theta3_add_pm(&ctx.inv_a_eps, state[r_sub], state[s_sub]).0;
            }
        }
        state[..n_sub].copy_from_slice(&nxt[..n_sub]);
    }
    norm_p8(state[0])
}

fn eval_6d_ladder_ctx_pruned<F: FieldExt2>(
    ctx: &BasisCtxP7<F>,
    mut b_bits: usize,
    w_vec: &[u128; 6],
) -> [F; 8] {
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
        return translate_by_2tor_ctx(ctx, ctx.lvl_sums[1][mlo], mhi);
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

    // Active-coordinate subset reduction (`2^d` states instead of `64` when `d < 6`)
    // plus per-bit `h_sq[i] = wht8(sqr(state[i]))` precomputation (2x fewer squarings & WHT-8s).
    let mut act_cols = [0usize; 6];
    let mut d = 0usize;
    for c in 0..6 {
        if w[c] != 0 {
            act_cols[d] = c;
            d += 1;
        }
    }
    let n_sub = 1usize << d;
    let mut full_mask = [0usize; 64];
    let mut state = &mut [[F::ZERO; 8]; 64];
    for sub in 0..n_sub {
        let mut fm = 0usize;
        for k in 0..d {
            if ((sub >> k) & 1) != 0 {
                fm |= 1usize << act_cols[k];
            }
        }
        full_mask[sub] = fm;
        state[sub] = sums_b[fm];
    }

    let mut h_sq = [[F::ZERO; 8]; 64];
    let mut nxt = &mut [[F::ZERO; 8]; 64];
    let mut masks = [0usize; 128];
    for bit_idx in 0..b_bits {
        let mut eps_sub = 0usize;
        for k in 0..d {
            if ((w[act_cols[k]] >> bit_idx) & 1) != 0 {
                eps_sub |= 1usize << k;
            }
        }
        masks[bit_idx] = eps_sub;
    }
    let live = crate::ladder_plan::plan(&masks[..b_bits], d);
    for bit_idx in (0..b_bits).rev() {
        let eps_sub = masks[bit_idx];
        if bit_idx == 0 {
            if eps_sub == 0 {
                return norm_p8(theta3_dbl_raw(&ctx.inv_u, &ctx.inv_a, state[0]));
            }
            let diff_full = full_mask[eps_sub];
            let out = if let Some(ref inv_d) = inv_sums_b[diff_full] {
                theta3_dadd_inv_raw(&ctx.inv_a, state[eps_sub], state[0], inv_d)
            } else {
                theta3_add_pm(&ctx.inv_a_eps, state[eps_sub], state[0]).0
            };
            return norm_p8(out);
        }
        let mut todo = live[bit_idx + 1];
        while todo != 0 {
            let sub = todo.trailing_zeros() as usize;
            todo &= todo - 1;
            let mut sq = [F::ZERO; 8];
            for i in 0..8 {
                sq[i] = state[sub][i].sqr();
            }
            h_sq[sub] = wht8(sq);
        }
        let mut todo = live[bit_idx];
        while todo != 0 {
            let sub = todo.trailing_zeros() as usize;
            todo &= todo - 1;
            let r_sub = eps_sub | sub;
            let s_sub = eps_sub & sub;
            let diff_sub = r_sub ^ s_sub;
            if diff_sub == 0 {
                let hr = &h_sq[r_sub];
                let mut t = [F::ZERO; 8];
                for i in 0..8 {
                    t[i] = hr[i].sqr().mul(ctx.inv_a[i]);
                }
                let h = wht8(t);
                let mut out = [F::ZERO; 8];
                for i in 0..8 {
                    out[i] = h[i].mul(ctx.inv_u[i]);
                }
                nxt[sub] = out;
            } else if let Some(ref inv_d) = inv_sums_b[full_mask[diff_sub]] {
                let hr = &h_sq[r_sub];
                let hs = &h_sq[s_sub];
                let mut p = [F::ZERO; 8];
                for i in 0..8 {
                    p[i] = hr[i].mul(hs[i]).mul(ctx.inv_a[i]);
                }
                let pp = wht8(p);
                let mut out = [F::ZERO; 8];
                for i in 0..8 {
                    out[i] = pp[i].mul(inv_d[i]);
                }
                nxt[sub] = out;
            } else {
                nxt[sub] = theta3_add_pm(&ctx.inv_a_eps, state[r_sub], state[s_sub]).0;
            }
        }
        std::mem::swap(&mut state, &mut nxt);
    }
    norm_p8(state[0])
}

// ============================================================================
// 3. Symplectic Sp_6(F_2) / Sp_12(F_2) Weil Operators & WHT-4096 Splitting
// ============================================================================

#[inline]
fn symp_dot_f2(u: &[u8], v: &[u8], g: usize) -> u8 {
    let mut s = 0u8;
    for i in 0..g {
        s ^= (u[i] & v[g + i]) ^ (u[g + i] & v[i]);
    }
    s & 1
}

fn mat3_inv_f2(m: &[[u8; 3]; 3]) -> Option<[[u8; 3]; 3]> {
    let mut a = [[0u8; 6]; 3];
    for r in 0..3 {
        for c in 0..3 {
            a[r][c] = m[r][c] & 1;
        }
        a[r][3 + r] = 1;
    }
    for col in 0..3 {
        let piv = (col..3).find(|&r| a[r][col] == 1)?;
        a.swap(col, piv);
        for r in 0..3 {
            if r != col && a[r][col] == 1 {
                for c in 0..6 {
                    a[r][c] ^= a[col][c];
                }
            }
        }
    }
    let mut out = [[0u8; 3]; 3];
    for r in 0..3 {
        for c in 0..3 {
            out[r][c] = a[r][3 + c];
        }
    }
    Some(out)
}

fn mat3_mul_f2(a: &[[u8; 3]; 3], b: &[[u8; 3]; 3]) -> [[u8; 3]; 3] {
    let mut out = [[0u8; 3]; 3];
    for r in 0..3 {
        for c in 0..3 {
            let mut s = 0u8;
            for k in 0..3 {
                s ^= a[r][k] & b[k][c];
            }
            out[r][c] = s;
        }
    }
    out
}

pub fn mat6_inv_f2(m: &[[u8; 6]; 6]) -> Option<[[u8; 6]; 6]> {
    let mut a = [[0u8; 12]; 6];
    for r in 0..6 {
        for c in 0..6 {
            a[r][c] = m[r][c] & 1;
        }
        a[r][6 + r] = 1;
    }
    for col in 0..6 {
        let piv = (col..6).find(|&r| a[r][col] == 1)?;
        a.swap(col, piv);
        for r in 0..6 {
            if r != col && a[r][col] == 1 {
                for c in 0..12 {
                    a[r][c] ^= a[col][c];
                }
            }
        }
    }
    let mut out = [[0u8; 6]; 6];
    for r in 0..6 {
        for c in 0..6 {
            out[r][c] = a[r][6 + c];
        }
    }
    Some(out)
}

fn mat6_mul_f2(a: &[[u8; 6]; 6], b: &[[u8; 6]; 6]) -> [[u8; 6]; 6] {
    let mut out = [[0u8; 6]; 6];
    for r in 0..6 {
        for c in 0..6 {
            let mut s = 0u8;
            for k in 0..6 {
                s ^= a[r][k] & b[k][c];
            }
            out[r][c] = s;
        }
    }
    out
}

pub fn g3_2tor_bits<F: FieldExt2>(u_null: &[F; 8], v_pt: &[F; 8]) -> Option<[u8; 6]> {
    for a_sign in 0..8usize {
        for b_shift in 0..8usize {
            let mut vec = [F::ZERO; 8];
            for c in 0..8usize {
                let x = u_null[c ^ b_shift];
                vec[c] = if ((c & a_sign).count_ones() & 1) != 0 { x.neg() } else { x };
            }
            if proj_eq8(&vec, v_pt) {
                return Some([
                    (a_sign & 1) as u8,
                    ((a_sign >> 1) & 1) as u8,
                    ((a_sign >> 2) & 1) as u8,
                    (b_shift & 1) as u8,
                    ((b_shift >> 1) & 1) as u8,
                    ((b_shift >> 2) & 1) as u8,
                ]);
            }
        }
    }
    None
}

#[derive(Clone)]
enum WeilOp3 {
    HS(u8),
    A([[u8; 3]; 3]),
    U([[u8; 3]; 3]),
    L([[u8; 3]; 3]),
}

fn decompose_sp6_f2(m_in: &[[u8; 6]; 6]) -> Vec<WeilOp3> {
    let mut cur = *m_in;
    let mut ops_left: Vec<WeilOp3> = Vec::new();
    let mut found_s: Option<u8> = None;
    for s_mask in 0..8u8 {
        let mut blk = [[0u8; 3]; 3];
        for r in 0..3 {
            let src = if ((s_mask >> r) & 1) != 0 { 3 + r } else { r };
            for c in 0..3 {
                blk[r][c] = cur[src][c];
            }
        }
        if mat3_inv_f2(&blk).is_some() {
            found_s = Some(s_mask);
            break;
        }
    }
    if found_s.is_none() {
        'outer: for i in 0..3 {
            for j in i..3 {
                let mut sym = [[0u8; 3]; 3];
                sym[i][j] = 1;
                sym[j][i] = 1;
                let mut cand = cur;
                for r in 0..3 {
                    for c in 0..6 {
                        let mut s = 0u8;
                        for k in 0..3 {
                            s ^= sym[r][k] & cur[3 + k][c];
                        }
                        cand[r][c] ^= s;
                    }
                }
                for s_mask in 0..8u8 {
                    let mut blk = [[0u8; 3]; 3];
                    for r in 0..3 {
                        let src = if ((s_mask >> r) & 1) != 0 { 3 + r } else { r };
                        for c in 0..3 {
                            blk[r][c] = cand[src][c];
                        }
                    }
                    if mat3_inv_f2(&blk).is_some() {
                        ops_left.push(WeilOp3::U(sym));
                        if s_mask != 0 {
                            ops_left.push(WeilOp3::HS(s_mask));
                            let mut cand2 = cand;
                            for r in 0..3 {
                                if ((s_mask >> r) & 1) != 0 {
                                    cand2[r] = cand[3 + r];
                                    cand2[3 + r] = cand[r];
                                }
                            }
                            cand = cand2;
                        }
                        cur = cand;
                        break 'outer;
                    }
                }
            }
        }
    } else if let Some(s_mask) = found_s {
        if s_mask != 0 {
            ops_left.push(WeilOp3::HS(s_mask));
            let mut nxt = cur;
            for r in 0..3 {
                if ((s_mask >> r) & 1) != 0 {
                    nxt[r] = cur[3 + r];
                    nxt[3 + r] = cur[r];
                }
            }
            cur = nxt;
        }
    }
    let mut a_blk = [[0u8; 3]; 3];
    let mut b_blk = [[0u8; 3]; 3];
    let mut c_blk = [[0u8; 3]; 3];
    for r in 0..3 {
        for c in 0..3 {
            a_blk[r][c] = cur[r][c];
            b_blk[r][c] = cur[r][3 + c];
            c_blk[r][c] = cur[3 + r][c];
        }
    }
    let a_inv = mat3_inv_f2(&a_blk).expect("A invertible");
    let s1 = mat3_mul_f2(&c_blk, &a_inv);
    let s2 = mat3_mul_f2(&a_inv, &b_blk);
    let mut ops: Vec<WeilOp3> = ops_left.into_iter().rev().collect();
    if s1.iter().any(|r| r.iter().any(|&v| v != 0)) {
        ops.push(WeilOp3::L(s1));
    }
    let is_id = (0..3).all(|r| (0..3).all(|c| a_blk[r][c] == if r == c { 1 } else { 0 }));
    if !is_id {
        ops.push(WeilOp3::A(a_blk));
    }
    if s2.iter().any(|r| r.iter().any(|&v| v != 0)) {
        ops.push(WeilOp3::U(s2));
    }
    ops
}

fn apply_weil_op_3d<F: FieldExt2>(op: &WeilOp3, vec: [F; 8]) -> [F; 8] {
    match op {
        WeilOp3::HS(mask) => {
            let mut a = vec;
            for k in 0..3 {
                if ((mask >> k) & 1) != 0 {
                    let step = 1usize << k;
                    for i in (0..8).step_by(2 * step) {
                        for j in i..(i + step) {
                            let u = a[j];
                            let v = a[j + step];
                            a[j] = u.add(v);
                            a[j + step] = u.sub(v);
                        }
                    }
                }
            }
            a
        }
        WeilOp3::A(data) => {
            let mut out = [F::ZERO; 8];
            for y in 0..8 {
                let mut x = 0usize;
                for r in 0..3 {
                    let mut bit = 0u8;
                    for c in 0..3 {
                        if data[c][r] != 0 && ((y >> c) & 1) != 0 {
                            bit ^= 1;
                        }
                    }
                    x |= (bit as usize) << r;
                }
                out[y] = vec[x];
            }
            out
        }
        WeilOp3::U(data) => {
            let mut out = [F::ZERO; 8];
            for x in 0..8 {
                let mut quad = 0u8;
                for r in 0..3 {
                    if ((x >> r) & 1) != 0 && data[r][r] != 0 {
                        quad += 1;
                    }
                    for c in (r + 1)..3 {
                        if ((x >> r) & 1) != 0 && ((x >> c) & 1) != 0 && data[r][c] != 0 {
                            quad += 2;
                        }
                    }
                }
                out[x] = vec[x].mul_phase(quad);
            }
            out
        }
        WeilOp3::L(data) => {
            let w1 = wht8(vec);
            let w2 = apply_weil_op_3d(&WeilOp3::U(*data), w1);
            wht8(w2)
        }
    }
}

fn apply_weil_sp6<F: FieldExt2>(ops: &[WeilOp3], vec: [F; 8]) -> [F; 8] {
    let mut cur = vec;
    for op in ops.iter().rev() {
        cur = apply_weil_op_3d(op, cur);
    }
    cur
}

fn std_h7_bflat_e0() -> [[u8; 6]; 6] {
    [
        [1, 1, 0, 1, 0, 0],
        [1, 0, 1, 0, 1, 0],
        [0, 1, 0, 0, 0, 1],
        [0, 0, 0, 1, 0, 0],
        [0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 1],
    ]
}

/// Align an unnormalized genus-3 codomain theta-null onto the canonical `H_7` frame via 6 pushed
/// 2-torsion points and exact `Sp_6(F_2)` Weil operators.
pub fn align_h7_from_pushed_6<F: FieldExt2>(th_raw: &[F; 8], p_raw: &[[F; 8]; 6]) -> Option<[F; 8]> {
    let b_flat = std_h7_bflat_e0();
    let mut c_flat = [[0u8; 6]; 6];
    for i in 0..6 {
        c_flat[i] = g3_2tor_bits(th_raw, &p_raw[i])?;
    }
    let mut c_mat = [[0u8; 6]; 6];
    for r in 0..6 {
        for c in 0..6 {
            c_mat[r][c] = c_flat[c][r];
        }
    }
    let c_inv = mat6_inv_f2(&c_mat)?;
    let mul_phi_f8 = |c3: (u8, u8, u8)| -> (u8, u8, u8) { (c3.2, c3.0, c3.1 ^ c3.2) };
    let eval_c3 = |c3: (u8, u8, u8), v0: &[u8; 6], v1: &[u8; 6], v2: &[u8; 6]| -> [u8; 6] {
        let mut out = [0u8; 6];
        for r in 0..6 {
            out[r] = (c3.0 & v0[r]) ^ (c3.1 & v1[r]) ^ (c3.2 & v2[r]);
        }
        out
    };
    let (g0, g1, g2) = (&b_flat[0], &b_flat[1], &b_flat[2]);
    let (h0, h1, h2) = (&b_flat[3], &b_flat[4], &b_flat[5]);

    for s_mask in 1..8u8 {
        let c0 = (s_mask & 1, (s_mask >> 1) & 1, (s_mask >> 2) & 1);
        let c1 = mul_phi_f8(c0);
        let c2 = mul_phi_f8(c1);
        let b_s = [
            eval_c3(c0, g0, g1, g2),
            eval_c3(c1, g0, g1, g2),
            eval_c3(c2, g0, g1, g2),
            eval_c3(c0, h0, h1, h2),
            eval_c3(c1, h0, h1, h2),
            eval_c3(c2, h0, h1, h2),
        ];
        let mut b_mat = [[0u8; 6]; 6];
        for r in 0..6 {
            for c in 0..6 {
                b_mat[r][c] = b_s[c][r];
            }
        }
        let m_al = mat6_mul_f2(&b_mat, &c_inv);
        let ops = decompose_sp6_f2(&m_al);
        let aligned = norm_p8(apply_weil_sp6(&ops, *th_raw));
        if check_full10(&aligned) {
            return Some(aligned);
        }
    }
    None
}

#[inline(always)]
fn optimal_tree_split_6d(rem: usize) -> usize {
    if rem <= 1 {
        rem
    } else if rem == 2 {
        1
    } else {
        (rem * 2 + 2) / 5
    }
}

/// Exact `F_2` Gaussian elimination over up to `192` variables (`[u64; 3]` bitset).
fn solve_f2_192(eqs: &[([u64; 3], u8)], n_vars: usize) -> Option<[u64; 3]> {
    debug_assert!(n_vars <= 192);
    let mut pivots: Vec<Option<([u64; 3], u8)>> = vec![None; n_vars];
    for &(mut row, mut rhs) in eqs {
        for col in 0..n_vars {
            let word = col >> 6;
            let bit = 1u64 << (col & 63);
            if (row[word] & bit) != 0 {
                if let Some((prow, prhs)) = pivots[col] {
                    row[0] ^= prow[0];
                    row[1] ^= prow[1];
                    row[2] ^= prow[2];
                    rhs ^= prhs;
                } else {
                    pivots[col] = Some((row, rhs));
                    break;
                }
            }
        }
        if (row[0] | row[1] | row[2]) == 0 && (rhs & 1) != 0 {
            return None;
        }
    }
    let mut x = [0u64; 3];
    for col in (0..n_vars).rev() {
        let Some((row, rhs)) = pivots[col] else { continue };
        let word = col >> 6;
        let bit = 1u64 << (col & 63);
        let mut r = row;
        r[word] &= !bit;
        let parity = ((r[0] & x[0]).count_ones()
            + (r[1] & x[1]).count_ones()
            + (r[2] & x[2]).count_ones())
            & 1;
        if ((rhs as u32) ^ parity) & 1 != 0 {
            x[word] |= bit;
        }
    }
    Some(x)
}

#[inline(always)]
fn bit_get_192(x: &[u64; 3], idx: usize) -> bool {
    ((x[idx >> 6] >> (idx & 63)) & 1) != 0
}

#[inline(always)]
fn bit_xor_192(x: &mut [u64; 3], idx: usize) {
    x[idx >> 6] ^= 1u64 << (idx & 63);
}

fn solve_f2_12(rows: &[Vec<u8>], rhs: &[u8], n_vars: usize) -> Option<[u8; 12]> {
    let mut eqs: Vec<([u64; 3], u8)> = Vec::with_capacity(rows.len());
    for (r, &b) in rows.iter().zip(rhs.iter()) {
        let mut w = [0u64; 3];
        for c in 0..n_vars {
            if r[c] != 0 {
                w[0] |= 1u64 << c;
            }
        }
        eqs.push((w, b & 1));
    }
    let sol = solve_f2_192(&eqs, n_vars)?;
    let mut out = [0u8; 12];
    for c in 0..n_vars {
        out[c] = if bit_get_192(&sol, c) { 1 } else { 0 };
    }
    Some(out)
}

fn build_symp_matrix_for_kernel_6d_checked(k_vecs: &[[u8; 12]; 6]) -> Option<[[u8; 12]; 12]> {
    for i in 0..6 {
        for j in (i + 1)..6 {
            if symp_dot_f2(&k_vecs[i], &k_vecs[j], 6) != 0 {
                return None;
            }
        }
    }
    let mut w_vecs: Vec<[u8; 12]> = Vec::with_capacity(6);
    for i in 0..6 {
        let mut rows: Vec<Vec<u8>> = Vec::with_capacity(6 + i);
        let mut rhs: Vec<u8> = Vec::with_capacity(6 + i);
        for j in 0..6 {
            let mut row = vec![0u8; 12];
            for r in 0..6 {
                row[r] = k_vecs[j][6 + r];
                row[6 + r] = k_vecs[j][r];
            }
            rows.push(row);
            rhs.push(if j == i { 1 } else { 0 });
        }
        for j in 0..i {
            let mut row = vec![0u8; 12];
            for r in 0..6 {
                row[r] = w_vecs[j][6 + r];
                row[6 + r] = w_vecs[j][r];
            }
            rows.push(row);
            rhs.push(0);
        }
        w_vecs.push(solve_f2_12(&rows, &rhs, 12)?);
    }
    let mut q_mat = [[0u8; 12]; 12];
    for c in 0..6 {
        for r in 0..12 {
            q_mat[r][c] = k_vecs[c][r];
            q_mat[r][6 + c] = w_vecs[c][r];
        }
    }
    let mut m = [[0u8; 12]; 12];
    for r in 0..6 {
        for c in 0..6 {
            m[r][c] = q_mat[6 + c][6 + r];
            m[r][6 + c] = q_mat[c][6 + r];
            m[6 + r][c] = q_mat[6 + c][r];
            m[6 + r][6 + c] = q_mat[c][r];
        }
    }
    Some(m)
}

/// Elementary `Sp_12(F_2)` Weil operator acting on `P^63`.
#[derive(Clone, Debug)]
pub enum WeilOp6 {
    HS(u8),
    A([[u8; 6]; 6]),
    U([[u8; 6]; 6]),
    L([[u8; 6]; 6]),
}

/// Bruhat-style decomposition of any `M in Sp_12(F_2)` into elementary Weil operators on `P^63`.
pub fn decompose_sp12_f2(m_in: &[[u8; 12]; 12]) -> Vec<WeilOp6> {
    let mut cur = *m_in;
    let mut ops_left: Vec<WeilOp6> = Vec::new();
    let mut found_s: Option<u8> = None;
    for s_mask in 0..64u8 {
        let mut blk = [[0u8; 6]; 6];
        for r in 0..6 {
            let src = if ((s_mask >> r) & 1) != 0 { 6 + r } else { r };
            for c in 0..6 {
                blk[r][c] = cur[src][c];
            }
        }
        if mat6_inv_f2(&blk).is_some() {
            found_s = Some(s_mask);
            break;
        }
    }
    if found_s.is_none() {
        'outer: for i in 0..6 {
            for j in i..6 {
                let mut sym = [[0u8; 6]; 6];
                sym[i][j] = 1;
                sym[j][i] = 1;
                let mut cand = cur;
                for r in 0..6 {
                    for c in 0..12 {
                        let mut s = 0u8;
                        for k in 0..6 {
                            s ^= sym[r][k] & cur[6 + k][c];
                        }
                        cand[r][c] ^= s;
                    }
                }
                for s_mask in 0..64u8 {
                    let mut blk = [[0u8; 6]; 6];
                    for r in 0..6 {
                        let src = if ((s_mask >> r) & 1) != 0 { 6 + r } else { r };
                        for c in 0..6 {
                            blk[r][c] = cand[src][c];
                        }
                    }
                    if mat6_inv_f2(&blk).is_some() {
                        ops_left.push(WeilOp6::U(sym));
                        if s_mask != 0 {
                            ops_left.push(WeilOp6::HS(s_mask));
                            let mut cand2 = cand;
                            for r in 0..6 {
                                if ((s_mask >> r) & 1) != 0 {
                                    cand2[r] = cand[6 + r];
                                    cand2[6 + r] = cand[r];
                                }
                            }
                            cand = cand2;
                        }
                        cur = cand;
                        break 'outer;
                    }
                }
            }
        }
    } else if let Some(s_mask) = found_s {
        if s_mask != 0 {
            ops_left.push(WeilOp6::HS(s_mask));
            let mut nxt = cur;
            for r in 0..6 {
                if ((s_mask >> r) & 1) != 0 {
                    nxt[r] = cur[6 + r];
                    nxt[6 + r] = cur[r];
                }
            }
            cur = nxt;
        }
    }

    let mut a_blk = [[0u8; 6]; 6];
    let mut b_blk = [[0u8; 6]; 6];
    let mut c_blk = [[0u8; 6]; 6];
    for r in 0..6 {
        for c in 0..6 {
            a_blk[r][c] = cur[r][c];
            b_blk[r][c] = cur[r][6 + c];
            c_blk[r][c] = cur[6 + r][c];
        }
    }
    let a_inv = mat6_inv_f2(&a_blk).expect("A invertible in Sp_12");
    let s1 = mat6_mul_f2(&c_blk, &a_inv);
    let s2 = mat6_mul_f2(&a_inv, &b_blk);
    let mut ops: Vec<WeilOp6> = ops_left.into_iter().rev().collect();
    if s1.iter().any(|r| r.iter().any(|&v| v != 0)) {
        ops.push(WeilOp6::L(s1));
    }
    let is_id = (0..6).all(|r| (0..6).all(|c| a_blk[r][c] == if r == c { 1 } else { 0 }));
    if !is_id {
        ops.push(WeilOp6::A(a_blk));
    }
    if s2.iter().any(|r| r.iter().any(|&v| v != 0)) {
        ops.push(WeilOp6::U(s2));
    }
    ops
}

fn precompute_u_phases_6d(b_mat: &[[u8; 6]; 6]) -> [u8; 64] {
    let mut ph = [0u8; 64];
    for x in 0..64usize {
        let mut quad = 0u8;
        for r in 0..6 {
            if ((x >> r) & 1) != 0 && b_mat[r][r] != 0 {
                quad += 1;
            }
            for c in (r + 1)..6 {
                if ((x >> r) & 1) != 0 && ((x >> c) & 1) != 0 && b_mat[r][c] != 0 {
                    quad += 2;
                }
            }
        }
        ph[x] = quad & 3;
    }
    ph
}

#[inline(always)]
fn apply_u_phases_6d<F: FieldExt2>(ph: &[u8; 64], vec: &[F; 64]) -> [F; 64] {
    let mut out = [F::ZERO; 64];
    for x in 0..64 {
        out[x] = vec[x].mul_phase(ph[x]);
    }
    out
}

fn apply_weil_op_6d<F: FieldExt2>(op: &WeilOp6, vec: [F; 64]) -> [F; 64] {
    match op {
        WeilOp6::HS(mask) => wht64_partial(vec, *mask),
        WeilOp6::A(data) => {
            let mut out = [F::ZERO; 64];
            for y in 0..64 {
                let mut x = 0usize;
                for r in 0..6 {
                    let mut bit = 0u8;
                    for c in 0..6 {
                        if data[c][r] != 0 && ((y >> c) & 1) != 0 {
                            bit ^= 1;
                        }
                    }
                    x |= (bit as usize) << r;
                }
                out[y] = vec[x];
            }
            out
        }
        WeilOp6::U(data) => apply_u_phases_6d(&precompute_u_phases_6d(data), &vec),
        WeilOp6::L(data) => {
            let w1 = wht64(vec);
            let w2 = apply_weil_op_6d(&WeilOp6::U(*data), w1);
            wht64(w2)
        }
    }
}

/// Apply a sequence of `Sp_12(F_2)` Weil operators to a `P^63` theta point.
pub fn apply_weil_sp12<F: FieldExt2>(ops: &[WeilOp6], vec: [F; 64]) -> [F; 64] {
    let mut cur = vec;
    for op in ops.iter().rev() {
        cur = apply_weil_op_6d(op, cur);
    }
    cur
}

fn wht_int_4096(v: &mut [i64; 4096]) {
    let mut step = 1usize;
    while step < 4096 {
        let blk = step * 2;
        for i in (0..4096).step_by(blk) {
            for j in 0..step {
                let x = v[i + j];
                let y = v[i + j + step];
                v[i + j] = x + y;
                v[i + j + step] = x - y;
            }
        }
        step <<= 1;
    }
}

/// Count vanishing even theta nulls `n_van` of a 6D level-2 theta-null (`Sp_12(F_2)`-invariant).
/// Track Z19 Lemma 1.1: a 6D abelian variety splits as a `(3+3)` product iff `n_van >= 784`.
pub fn count_vanishing_even_theta_nulls_6d<F: FieldExt2>(null_pt: &[F; 64]) -> usize {
    let mut n_van = 0usize;
    for a in 0..64usize {
        let mut prod = [F::ZERO; 64];
        for u in 0..64usize {
            prod[u] = null_pt[u].mul(null_pt[u ^ a]);
        }
        let vals = wht64(prod);
        for b in 0..64usize {
            if ((a & b).count_ones() & 1) == 0 && vals[b].is_zero() {
                n_van += 1;
            }
        }
    }
    n_van
}

/// Detect `(3+3)` product splitting of a `P^63` theta-null via WHT-4096 autocorrelation
/// (`n_van == 784` vanishing even theta-nulls out of `2080`), returning the exact
/// splitting matrix `M in Sp_12(F_2)` and `n_van`.
pub fn find_splitting_sp12<F: FieldExt2>(null_final: &[F; 64]) -> (Option<[[u8; 12]; 12]>, usize) {
    let mut z_ind = [0i64; 4096];
    let mut n_van = 0usize;
    for a in 0..64usize {
        let mut prod = [F::ZERO; 64];
        for u in 0..64usize {
            prod[u] = null_final[u].mul(null_final[u ^ a]);
        }
        let vals = wht64(prod);
        for b in 0..64usize {
            if ((a & b).count_ones() & 1) != 0 {
                continue;
            }
            if vals[b].is_zero() {
                z_ind[(a << 6) | b] = 1;
                n_van += 1;
            }
        }
    }
    if n_van != 784 {
        return (None, n_van);
    }
    wht_int_4096(&mut z_ind);
    for x in z_ind.iter_mut() {
        *x *= *x;
    }
    wht_int_4096(&mut z_ind);

    let mut special: Vec<usize> = Vec::with_capacity(126);
    let mut is_spec = [false; 4096];
    for v in 1..4096usize {
        if (z_ind[v] >> 12) == 336 {
            special.push(v);
            is_spec[v] = true;
        }
    }
    if special.len() != 126 {
        return (None, n_van);
    }
    let v0 = special[0];
    let mut v1_list = vec![v0];
    let mut v2_list = Vec::with_capacity(63);
    for &w in &special[1..] {
        if is_spec[v0 ^ w] {
            v1_list.push(w);
        } else {
            v2_list.push(w);
        }
    }
    if v1_list.len() != 63 || v2_list.len() != 63 {
        return (None, n_van);
    }
    let to_bits12 = |v: usize| -> [u8; 12] {
        let mut b = [0u8; 12];
        for k in 0..12 {
            b[k] = ((v >> k) & 1) as u8;
        }
        b
    };
    let find_symp_basis_6d = |sub: &[usize]| -> Option<[[u8; 12]; 6]> {
        let vecs: Vec<[u8; 12]> = sub.iter().map(|&v| to_bits12(v)).collect();
        let e1 = vecs[0];
        let f1 = *vecs.iter().find(|w| symp_dot_f2(&e1, *w, 6) == 1)?;
        let perp1: Vec<[u8; 12]> = vecs
            .iter()
            .copied()
            .filter(|w| symp_dot_f2(&e1, w, 6) == 0 && symp_dot_f2(&f1, w, 6) == 0)
            .collect();
        let e2 = perp1[0];
        let f2 = *perp1.iter().find(|w| symp_dot_f2(&e2, *w, 6) == 1)?;
        let perp2: Vec<[u8; 12]> = perp1
            .iter()
            .copied()
            .filter(|w| symp_dot_f2(&e2, w, 6) == 0 && symp_dot_f2(&f2, w, 6) == 0)
            .collect();
        let e3 = perp2[0];
        let f3 = *perp2.iter().find(|w| symp_dot_f2(&e3, *w, 6) == 1)?;
        Some([e1, e2, e3, f1, f2, f3])
    };
    let (Some(b1), Some(b2)) = (find_symp_basis_6d(&v1_list), find_symp_basis_6d(&v2_list)) else {
        return (None, n_van);
    };
    let cols = [
        b1[0], b1[1], b1[2], b2[0], b2[1], b2[2], b1[3], b1[4], b1[5], b2[3], b2[4], b2[5],
    ];
    let mut q_mat = [[0u8; 12]; 12];
    for r in 0..12 {
        for c in 0..12 {
            q_mat[r][c] = cols[c][r];
        }
    }
    let mut m = [[0u8; 12]; 12];
    for r in 0..6 {
        for c in 0..6 {
            m[r][c] = q_mat[6 + c][6 + r];
            m[r][6 + c] = q_mat[c][6 + r];
            m[6 + r][c] = q_mat[6 + c][r];
            m[6 + r][6 + c] = q_mat[c][r];
        }
    }
    (Some(m), n_van)
}

/// Extract rank-1 product factors `(theta_A, theta_B) in P^7 x P^7` from a split `P^63` vector.
pub fn extract_product_factors_6d<F: FieldExt2>(null_split: &[F; 64]) -> Option<([F; 8], [F; 8])> {
    let idx0 = (0..64).find(|&i| !null_split[i].is_zero())?;
    let u1_0 = idx0 & 7;
    let u2_0 = idx0 >> 3;
    let mut th1 = [F::ZERO; 8];
    let mut th2 = [F::ZERO; 8];
    for u1 in 0..8 {
        th1[u1] = null_split[u1 + 8 * u2_0];
    }
    for u2 in 0..8 {
        th2[u2] = null_split[u1_0 + 8 * u2];
    }
    let anchor = null_split[idx0];
    for u1 in 0..8 {
        for u2 in 0..8 {
            if null_split[u1 + 8 * u2].mul(anchor) != th1[u1].mul(th2[u2]) {
                return None;
            }
        }
    }
    Some((norm_p8(th1), norm_p8(th2)))
}

// ============================================================================
// 4. Full Pure-P^7 6D-Kani Verification Diamond Engine
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq, Hash)]
struct PtPair {
    a: [u128; 6],
    b: [u128; 6],
}

enum PushNode<F: FieldExt2> {
    Base(Vec<WeilOp6>),
    Glue {
        nonzero_indices: Vec<usize>,
        zero_indices: Vec<usize>,
        nz_pos: [Option<usize>; 64],
        tilde_a_orig: [F; 64],
        inv_tilde_nz: [F; 64],
        b_mat: [[u8; 6]; 6],
        u_phases: [u8; 64],
        r_combos: [PtPair; 64],
        cache: HashMap<PtPair, [F; 64]>,
    },
}

/// Full output of a pure-`P^7` 6D-Kani `2^{e_ver}`-isogeny diamond evaluation.
pub struct Kani6dResult<F: FieldExt2> {
    pub null_final: [F; 64],
    pub n_van: usize,
    pub th_c1: [F; 8],
    pub th_c2: [F; 8],
    pub p_c1: Vec<[F; 8]>,
    pub p_c2: Vec<[F; 8]>,
    pub u_ch_aligned: Option<[F; 8]>,
    pub glue_steps: usize,
    pub prof_ms: [f64; 6],
}

/// Error variants returned by non-panicking [`run_generic_6d_kani_p7_checked`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KaniError {
    InvalidKernel2Torsion,
    KernelNotIsotropic,
    GluingSqrtFailed,
    GluingF2Unsolvable,
    GluingZeroFillFailed,
    GenericStepFailed { step: usize },
    SplittingFailed { n_van: usize },
    FactorExtractionFailed,
    ZeroProjectiveVector,
}

fn pt_pair_order_gt_4(pt: &PtPair, b_bits: usize) -> bool {
    if b_bits <= 2 {
        return false;
    }
    let mask = if b_bits == 128 { u128::MAX } else { (1u128 << b_bits) - 1 };
    let low_mask = (1u128 << (b_bits - 2)) - 1;
    for c in 0..6 {
        if ((pt.a[c] & mask) & low_mask) != 0 || ((pt.b[c] & mask) & low_mask) != 0 {
            return true;
        }
    }
    false
}

fn eval_push_node_checked<F: FieldExt2>(
    nodes: &mut [PushNode<F>],
    idx: usize,
    ctx_a: &BasisCtxP7<F>,
    ctx_b: &BasisCtxP7<F>,
    b_bits: usize,
    pt: PtPair,
    base_cache: &mut HashMap<PtPair, [F; 64]>,
    base_ab_cache: &mut HashMap<PtPair, ([F; 8], [F; 8])>,
) -> Result<[F; 64], KaniError> {
    if idx == 0 {
        if let Some(&v) = base_cache.get(&pt) {
            return Ok(v);
        }
        let ops_glue = match &nodes[0] {
            PushNode::Base(ops) => ops,
            _ => unreachable!(),
        };
        let ta = eval_6d_ladder_ctx(ctx_a, b_bits, &pt.a);
        let tb = eval_6d_ladder_ctx(ctx_b, b_bits, &pt.b);
        let prod = tensor_product_p63(&ta, &tb);
        let res = apply_weil_sp12(ops_glue, prod);
        base_cache.insert(pt, res);
        base_ab_cache.insert(pt, (ta, tb));
        return Ok(res);
    }

    if let PushNode::Glue { cache, .. } = &nodes[idx] {
        if let Some(&v) = cache.get(&pt) {
            return Ok(v);
        }
    }

    let th_p = eval_push_node_checked(
        nodes,
        idx - 1,
        ctx_a,
        ctx_b,
        b_bits,
        pt,
        base_cache,
        base_ab_cache,
    )?;
    let h_p = wht64(sqr64(&th_p));

    let (nonzero_indices, zero_indices, nz_pos, tilde_a_orig, inv_tilde_nz, b_mat, u_phases, r_combos) =
        match &nodes[idx] {
            PushNode::Glue {
                nonzero_indices,
                zero_indices,
                nz_pos,
                tilde_a_orig,
                inv_tilde_nz,
                b_mat,
                u_phases,
                r_combos,
                ..
            } => (
                nonzero_indices.clone(),
                zero_indices.clone(),
                *nz_pos,
                *tilde_a_orig,
                *inv_tilde_nz,
                *b_mat,
                *u_phases,
                *r_combos,
            ),
            _ => unreachable!(),
        };

    let mut t_orig = [F::ZERO; 64];
    for &i in &nonzero_indices {
        t_orig[i] = h_p[i].mul(inv_tilde_nz[i]);
    }
    let mod_m = if b_bits == 128 { 0u128 } else { 1u128 << b_bits };
    let add_pt = |p1: PtPair, p2: PtPair| -> PtPair {
        let mut a = [0u128; 6];
        let mut b = [0u128; 6];
        for c in 0..6 {
            let va = p1.a[c].wrapping_add(p2.a[c]);
            let vb = p1.b[c].wrapping_add(p2.b[c]);
            a[c] = if mod_m == 0 { va } else { va % mod_m };
            b[c] = if mod_m == 0 { vb } else { vb % mod_m };
        }
        PtPair { a, b }
    };
    let sub_pt = |p1: PtPair, p2: PtPair| -> PtPair {
        let mut a = [0u128; 6];
        let mut b = [0u128; 6];
        for c in 0..6 {
            a[c] = if mod_m == 0 {
                p1.a[c].wrapping_sub(p2.a[c])
            } else {
                (p1.a[c] + mod_m - (p2.a[c] % mod_m)) % mod_m
            };
            b[c] = if mod_m == 0 {
                p1.b[c].wrapping_sub(p2.b[c])
            } else {
                (p1.b[c] + mod_m - (p2.b[c] % mod_m)) % mod_m
            };
        }
        PtPair { a, b }
    };
    let bm_dot_i = |m: usize, i: usize| -> bool {
        let mut s_bit = 0u8;
        for r in 0..6 {
            if ((i >> r) & 1) != 0 {
                let mut bm_r = 0u8;
                for c in 0..6 {
                    if b_mat[r][c] != 0 && ((m >> c) & 1) != 0 {
                        bm_r ^= 1;
                    }
                }
                s_bit ^= bm_r;
            }
        }
        s_bit != 0
    };

    // Greedy covering selection of shift `m` to minimize distinct 6D-ladder evaluations.
    let mut rem_zeros = zero_indices;
    while !rem_zeros.is_empty() {
        let mut best_m = None;
        let mut best_i0 = 0usize;
        let mut best_cnt = 0usize;
        for m in 1..64usize {
            let Some(&i0) = nonzero_indices
                .iter()
                .find(|&&ii| nz_pos[ii ^ m].is_some() && !t_orig[ii].is_zero())
            else {
                continue;
            };
            let cnt = rem_zeros.iter().filter(|&&z| nz_pos[z ^ m].is_some()).count();
            if cnt > best_cnt {
                best_cnt = cnt;
                best_m = Some(m);
                best_i0 = i0;
                if cnt == rem_zeros.len() {
                    break;
                }
            }
        }
        let m = best_m.ok_or(KaniError::GluingZeroFillFailed)?;
        let i0 = best_i0;
        let d0 = if bm_dot_i(m, i0) { tilde_a_orig[i0 ^ m].neg() } else { tilde_a_orig[i0 ^ m] };
        let denom_mu = t_orig[i0].mul(d0);
        if denom_mu.is_zero() {
            return Err(KaniError::GluingZeroFillFailed);
        }

        // Fast exact Riemann-pairing shortcut at glue depth 1 for high-order points `pt`:
        // instead of 4 full `b_bits`-bit 6D ladders for `pt ± r_m`, compute `{ta ± ra}` and
        // `{tb ± rb}` via `theta3_add_pm` (~0.1 ms) and disambiguate the <=2 relative pairings
        // against ALL `>= 16` independent nonzero-index Riemann proportionality equations!
        let mut fast_h_pm: Option<[F; 64]> = None;
        if idx == 1 && pt_pair_order_gt_4(&pt, b_bits) && !pt_pair_order_gt_4(&r_combos[m], b_bits) {
            if let (Some(&(ta, tb)), PushNode::Base(ops_glue)) =
                (base_ab_cache.get(&pt), &nodes[0])
            {
                let ra = eval_6d_ladder_ctx(ctx_a, b_bits, &r_combos[m].a);
                let rb = eval_6d_ladder_ctx(ctx_b, b_bits, &r_combos[m].b);
                if ta != ra && tb != rb {
                    let (a1, a2) = if ra == ctx_a.u {
                        (ta, ta)
                    } else {
                        theta3_add_pm(&ctx_a.inv_a_eps, ta, ra)
                    };
                    let (b1, b2) = if rb == ctx_b.u {
                        (tb, tb)
                    } else {
                        theta3_add_pm(&ctx_b.inv_a_eps, tb, rb)
                    };
                    let check_pairing = |p_a: &[F; 8], p_b: &[F; 8], q_a: &[F; 8], q_b: &[F; 8]| -> Option<[F; 64]> {
                        let th1 = apply_weil_sp12(ops_glue, tensor_product_p63(p_a, p_b));
                        let th2 = apply_weil_sp12(ops_glue, tensor_product_p63(q_a, q_b));
                        let h_cand = wht64(mul64(&th1, &th2));
                        if h_cand[i0].is_zero() {
                            return None;
                        }
                        let mut n_eq = 0usize;
                        for &ii in &nonzero_indices {
                            if nz_pos[ii ^ m].is_none() || t_orig[ii].is_zero() {
                                continue;
                            }
                            let di = if bm_dot_i(m, ii) {
                                tilde_a_orig[ii ^ m].neg()
                            } else {
                                tilde_a_orig[ii ^ m]
                            };
                            let den_i = t_orig[ii].mul(di);
                            if h_cand[ii].mul(denom_mu) != h_cand[i0].mul(den_i) {
                                return None;
                            }
                            n_eq += 1;
                        }
                        if n_eq >= 2 { Some(h_cand) } else { None }
                    };
                    let c0 = check_pairing(&a1, &b1, &a2, &b2);
                    let c1 = if a1 != a2 && b1 != b2 {
                        check_pairing(&a1, &b2, &a2, &b1)
                    } else {
                        None
                    };
                    match (c0, c1) {
                        (Some(h), None) | (None, Some(h)) => fast_h_pm = Some(h),
                        _ => {}
                    }
                }
            }
        }

        let h_pm = if let Some(h) = fast_h_pm {
            h
        } else {
            let pm = add_pt(pt, r_combos[m]);
            let mm = sub_pt(pt, r_combos[m]);
            let th_pm = eval_push_node_checked(
                nodes,
                idx - 1,
                ctx_a,
                ctx_b,
                b_bits,
                pm,
                base_cache,
                base_ab_cache,
            )?;
            let th_mm = eval_push_node_checked(
                nodes,
                idx - 1,
                ctx_a,
                ctx_b,
                b_bits,
                mm,
                base_cache,
                base_ab_cache,
            )?;
            wht64(mul64(&th_pm, &th_mm))
        };
        let mu = h_pm[i0].mul(denom_mu.inv());
        if mu.is_zero() {
            return Err(KaniError::GluingZeroFillFailed);
        }
        let inv_mu = mu.inv();
        let mut next_rem = Vec::new();
        for z_idx in rem_zeros {
            if nz_pos[z_idx ^ m].is_some() {
                let dz = if bm_dot_i(m, z_idx) {
                    tilde_a_orig[z_idx ^ m].neg()
                } else {
                    tilde_a_orig[z_idx ^ m]
                };
                if dz.is_zero() {
                    return Err(KaniError::GluingZeroFillFailed);
                }
                t_orig[z_idx] = h_pm[z_idx].mul(inv_mu).mul(dz.inv());
            } else {
                next_rem.push(z_idx);
            }
        }
        rem_zeros = next_rem;
    }

    let res = norm_proj64_checked(wht64(apply_u_phases_6d(&u_phases, &t_orig)))
        .ok_or(KaniError::ZeroProjectiveVector)?;
    if let PushNode::Glue { cache, .. } = &mut nodes[idx] {
        cache.insert(pt, res);
    }
    Ok(res)
}

/// Non-panicking complete pure-`P^7` 6D-Kani `2^{e_ver}`-isogeny diamond `(A x B) -> (C_1 x C_2)`.
pub fn run_generic_6d_kani_p7_checked<F: FieldExt2>(
    ctx_a: &BasisCtxP7<F>,
    ctx_b: &BasisCtxP7<F>,
    m_mat: &[[u128; 6]; 6],
    e_ver: usize,
    ch_factor: usize,
) -> Result<Kani6dResult<F>, KaniError> {
    let b_bits = e_ver + 1;
    let mod_m = if b_bits == 128 { 0u128 } else { 1u128 << b_bits };

    let t_k1 = Instant::now();
    let mut k1_vecs = [[0u8; 12]; 6];
    for c in 0..6 {
        let mut e_vec = [0u128; 6];
        e_vec[c] = 1u128 << e_ver;
        let mut vb2 = [0u128; 6];
        for r in 0..6 {
            vb2[r] = if mod_m == 0 { m_mat[r][c] << e_ver } else { (m_mat[r][c] << e_ver) % mod_m };
        }
        let t2_a = eval_6d_ladder_ctx(ctx_a, b_bits, &e_vec);
        let t2_b = eval_6d_ladder_ctx(ctx_b, b_bits, &vb2);
        let ba = g3_2tor_bits(&ctx_a.u, &t2_a).ok_or(KaniError::InvalidKernel2Torsion)?;
        let bb = g3_2tor_bits(&ctx_b.u, &t2_b).ok_or(KaniError::InvalidKernel2Torsion)?;
        for r in 0..3 {
            k1_vecs[c][r] = ba[r];
            k1_vecs[c][3 + r] = bb[r];
            k1_vecs[c][6 + r] = ba[3 + r];
            k1_vecs[c][9 + r] = bb[3 + r];
        }
    }

    let mut push_extra: Vec<PtPair> = Vec::with_capacity(6);
    for row in std_h7_bflat_e0() {
        let a_b = (row[0] + 2 * row[1] + 4 * row[2]) as usize;
        let b_b = (row[3] + 2 * row[4] + 4 * row[5]) as usize;
        let mut pt2 = [F::ZERO; 8];
        for c in 0..8 {
            let val = ctx_a.u[c ^ b_b];
            pt2[c] = if ((c & a_b).count_ones() & 1) != 0 { val.neg() } else { val };
        }
        let pn = norm_p8(pt2);
        let &m6 = ctx_a.t2_lookup.get(&pn).ok_or(KaniError::InvalidKernel2Torsion)?;
        let mut pa = [0u128; 6];
        for c in 0..6 {
            if ((m6 >> c) & 1) != 0 {
                pa[c] = 1u128 << e_ver;
            }
        }
        push_extra.push(PtPair { a: pa, b: [0u128; 6] });
    }

    let mut k_lift = [PtPair { a: [0u128; 6], b: [0u128; 6] }; 6];
    for c in 0..6 {
        k_lift[c].a[c] = 1;
        for r in 0..6 {
            k_lift[c].b[r] = if mod_m == 0 { m_mat[r][c] } else { m_mat[r][c] % mod_m };
        }
    }

    let sym_pairs: Vec<(usize, usize)> = (0..6)
        .flat_map(|r| (r..6).map(move |s| (r, s)))
        .collect();
    let n_b = sym_pairs.len();
    let zero_pt = PtPair { a: [0u128; 6], b: [0u128; 6] };

    let m_glue = build_symp_matrix_for_kernel_6d_checked(&k1_vecs)
        .ok_or(KaniError::KernelNotIsotropic)?;
    let ops_glue = decompose_sp12_f2(&m_glue);
    let ms_k1 = t_k1.elapsed().as_secs_f64() * 1000.0;
    let t_glue = Instant::now();
    let mut nodes: Vec<PushNode<F>> = vec![PushNode::Base(ops_glue)];
    let mut base_cache: HashMap<PtPair, [F; 64]> = HashMap::new();
    let mut base_ab_cache: HashMap<PtPair, ([F; 8], [F; 8])> = HashMap::new();

    let mut glue_step = 0usize;
    let mut null_c = [F::ZERO; 64];

    while glue_step < e_ver - 1 {
        glue_step += 1;
        let mul_sh = e_ver - glue_step;
        let mut r_step = [zero_pt; 6];
        for j in 0..6 {
            for c in 0..6 {
                r_step[j].a[c] = if mod_m == 0 { k_lift[j].a[c] << mul_sh } else { (k_lift[j].a[c] << mul_sh) % mod_m };
                r_step[j].b[c] = if mod_m == 0 { k_lift[j].b[c] << mul_sh } else { (k_lift[j].b[c] << mul_sh) % mod_m };
            }
        }

        let prev_idx = nodes.len() - 1;
        let th0 = eval_push_node_checked(
            &mut nodes,
            prev_idx,
            ctx_a,
            ctx_b,
            b_bits,
            zero_pt,
            &mut base_cache,
            &mut base_ab_cache,
        )?;
        let a_dual = wht64(sqr64(&th0));
        let mut zero_indices = Vec::new();
        let mut nonzero_indices = Vec::new();
        let mut nz_pos = [None; 64];
        for i in 0..64 {
            if a_dual[i].is_zero() {
                zero_indices.push(i);
            } else {
                nz_pos[i] = Some(nonzero_indices.len());
                nonzero_indices.push(i);
            }
        }
        let n_nz = nonzero_indices.len();
        if n_nz == 0 {
            return Err(KaniError::ZeroProjectiveVector);
        }

        let mut r_combos = [zero_pt; 64];
        let mut u_arr = [[F::ZERO; 64]; 64];
        for m in 1..64usize {
            let j = m.trailing_zeros() as usize;
            let prev_m = m ^ (1usize << j);
            for c in 0..6 {
                let va = r_combos[prev_m].a[c].wrapping_add(r_step[j].a[c]);
                let vb = r_combos[prev_m].b[c].wrapping_add(r_step[j].b[c]);
                r_combos[m].a[c] = if mod_m == 0 { va } else { va % mod_m };
                r_combos[m].b[c] = if mod_m == 0 { vb } else { vb % mod_m };
            }
            let th_rm = eval_push_node_checked(
                &mut nodes,
                prev_idx,
                ctx_a,
                ctx_b,
                b_bits,
                r_combos[m],
                &mut base_cache,
                &mut base_ab_cache,
            )?;
            u_arr[m] = wht64(sqr64(&th_rm));
        }

        let mut s_root_nz = Vec::with_capacity(n_nz);
        for &idx in &nonzero_indices {
            s_root_nz.push(a_dual[idx].sqrt().ok_or(KaniError::GluingSqrtFailed)?);
        }
        let inv_s_nz = F::batch_inv(&s_root_nz);
        let mut s_root = [F::ZERO; 64];
        let mut inv_s_root = [F::ZERO; 64];
        for (pos, &idx) in nonzero_indices.iter().enumerate() {
            s_root[idx] = s_root_nz[pos];
            inv_s_root[idx] = inv_s_nz[pos];
        }

        let n_vars = n_nz + n_b + 63;
        let mut eq_rows: Vec<([u64; 3], u8)> = Vec::new();
        for m in 1..64usize {
            let mut c_m: Option<F> = None;
            for &i in &nonzero_indices {
                let t = i ^ m;
                if nz_pos[t].is_none() {
                    continue;
                }
                let pos_i = nz_pos[i].unwrap();
                let pos_t = nz_pos[t].unwrap();
                let r_val = u_arr[m][i].mul(inv_s_root[i].mul(inv_s_root[t]));
                let sig = if let Some(cm) = c_m {
                    if r_val == cm { 0 } else { 1 }
                } else {
                    c_m = Some(r_val);
                    0
                };
                let mut row = [0u64; 3];
                bit_xor_192(&mut row, pos_i);
                bit_xor_192(&mut row, pos_t);
                for (b_idx, &(r, s)) in sym_pairs.iter().enumerate() {
                    let cond = if r == s {
                        ((m >> r) & 1) != 0 && ((i >> r) & 1) != 0
                    } else {
                        (((m >> s) & 1) != 0 && ((i >> r) & 1) != 0)
                            ^ (((m >> r) & 1) != 0 && ((i >> s) & 1) != 0)
                    };
                    if cond {
                        bit_xor_192(&mut row, n_nz + b_idx);
                    }
                }
                bit_xor_192(&mut row, n_nz + n_b + (m - 1));
                eq_rows.push((row, sig));
            }
        }
        let sol = solve_f2_192(&eq_rows, n_vars).ok_or(KaniError::GluingF2Unsolvable)?;
        let mut b_mat = [[0u8; 6]; 6];
        for (b_idx, &(r, s)) in sym_pairs.iter().enumerate() {
            let bit = if bit_get_192(&sol, n_nz + b_idx) { 1 } else { 0 };
            b_mat[r][s] = bit;
            b_mat[s][r] = bit;
        }
        let u_phases = precompute_u_phases_6d(&b_mat);
        let mut tilde_a_orig = [F::ZERO; 64];
        let mut inv_tilde_nz = [F::ZERO; 64];
        for (pos, &idx) in nonzero_indices.iter().enumerate() {
            if bit_get_192(&sol, pos) {
                tilde_a_orig[idx] = s_root[idx].neg();
                inv_tilde_nz[idx] = inv_s_root[idx].neg();
            } else {
                tilde_a_orig[idx] = s_root[idx];
                inv_tilde_nz[idx] = inv_s_root[idx];
            }
        }
        null_c = norm_proj64_checked(wht64(apply_u_phases_6d(&u_phases, &tilde_a_orig)))
            .ok_or(KaniError::ZeroProjectiveVector)?;
        nodes.push(PushNode::Glue {
            nonzero_indices,
            zero_indices,
            nz_pos,
            tilde_a_orig,
            inv_tilde_nz,
            b_mat,
            u_phases,
            r_combos,
            cache: HashMap::new(),
        });

        let a_check = wht64(sqr64(&null_c));
        if a_check.iter().all(|x| !x.is_zero()) {
            break;
        }
    }

    let ms_glue = t_glue.elapsed().as_secs_f64() * 1000.0;
    let t_init = Instant::now();
    let last_idx = nodes.len() - 1;
    let mut t_c = Vec::with_capacity(6);
    for j in 0..6 {
        t_c.push(eval_push_node_checked(
            &mut nodes,
            last_idx,
            ctx_a,
            ctx_b,
            b_bits,
            k_lift[j],
            &mut base_cache,
            &mut base_ab_cache,
        )?);
    }
    let mut p_c = Vec::with_capacity(push_extra.len());
    for &pe in &push_extra {
        p_c.push(eval_push_node_checked(
            &mut nodes,
            last_idx,
            ctx_a,
            ctx_b,
            b_bits,
            pe,
            &mut base_cache,
            &mut base_ab_cache,
        )?);
    }
    let ms_init = t_init.elapsed().as_secs_f64() * 1000.0;
    let t_tree = Instant::now();

    let mut stack: Vec<(Vec<[F; 64]>, usize)> = vec![(t_c, e_ver - (glue_step + 1))];
    for s in (glue_step + 1)..=e_ver {
        let a_cur = wht64(sqr64(&null_c));
        if a_cur.iter().any(|x| x.is_zero()) {
            return Err(KaniError::GenericStepFailed { step: s });
        }
        let cur_dbls = stack.last().unwrap().1;
        if cur_dbls > 0 {
            if null_c.iter().any(|x| x.is_zero()) {
                return Err(KaniError::GenericStepFailed { step: s });
            }
            let mut both = [F::ZERO; 128];
            both[..64].copy_from_slice(&a_cur);
            both[64..].copy_from_slice(&null_c);
            let inv128 = F::batch_inv(&both);
            let mut ia = [F::ZERO; 64];
            let mut inull = [F::ZERO; 64];
            ia.copy_from_slice(&inv128[..64]);
            inull.copy_from_slice(&inv128[64..]);
            let mut cur_t = stack.last().unwrap().0.clone();
            let mut rem = cur_dbls;
            while rem > 0 {
                let k_dbl = optimal_tree_split_6d(rem);
                for _ in 0..k_dbl {
                    for pt in cur_t.iter_mut() {
                        *pt = theta6_double_fast(&inull, &ia, pt);
                    }
                }
                for pt in cur_t.iter_mut() {
                    *pt = norm_proj64_checked(*pt).ok_or(KaniError::ZeroProjectiveVector)?;
                }
                rem -= k_dbl;
                stack.push((cur_t.clone(), rem));
            }
        }

        let (r_cur_v, rem_d) = stack.pop().unwrap();
        if rem_d != 0 {
            return Err(KaniError::GenericStepFailed { step: s });
        }
        let r_cur: [[F; 64]; 6] = r_cur_v.try_into().map_err(|_| KaniError::GenericStepFailed { step: s })?;
        let is_last = s == e_ver;
        // Track Z19 Lemma 1.1 — Mandatory Penultimate Irreducibility Guard (0 extra wire bytes, ~0.46 ms):
        // Right BEFORE executing final step `s == e_ver`, verify codomain `B_{e_ver - 1}` (`null_c`)
        // does not already split as a `(3+3)` product (`n_van >= 784`), enforcing `2 \nmid deg_{O_7^+}(psi')`
        // and ruling out zero-secret-key even-degree Kani forgeries.
        if is_last {
            let n_pen = count_vanishing_even_theta_nulls_6d(&null_c);
            if n_pen >= 784 {
                return Err(KaniError::SplittingFailed { n_van: n_pen });
            }
        }
        let step_out = kani6d_generic_step(&null_c, &r_cur, is_last)
            .ok_or(KaniError::GenericStepFailed { step: s })?;
        null_c = step_out.codomain_null;

        if is_last {
            for pt in p_c.iter_mut() {
                *pt = kani6d_push_point(&step_out, pt);
            }
            break;
        }
        for (pts6, rem_old) in stack.iter_mut() {
            for pt in pts6.iter_mut() {
                *pt = kani6d_push_point(&step_out, pt);
            }
            *rem_old -= 1;
        }
        for pt in p_c.iter_mut() {
            *pt = kani6d_push_point(&step_out, pt);
        }
    }

    let ms_tree = t_tree.elapsed().as_secs_f64() * 1000.0;
    let t_split = Instant::now();
    let (m_split_opt, n_van) = find_splitting_sp12(&null_c);
    let m_split = m_split_opt.ok_or(KaniError::SplittingFailed { n_van })?;
    let ops_sp = decompose_sp12_f2(&m_split);
    let null_sp = norm_proj64_checked(apply_weil_sp12(&ops_sp, null_c))
        .ok_or(KaniError::ZeroProjectiveVector)?;
    let (th_c1, th_c2) = extract_product_factors_6d(&null_sp)
        .ok_or(KaniError::FactorExtractionFailed)?;
    let mut p_c1 = Vec::with_capacity(p_c.len());
    let mut p_c2 = Vec::with_capacity(p_c.len());
    for pt in p_c {
        let pt_sp = norm_proj64_checked(apply_weil_sp12(&ops_sp, pt))
            .ok_or(KaniError::ZeroProjectiveVector)?;
        let (q1, q2) = extract_product_factors_6d(&pt_sp)
            .ok_or(KaniError::FactorExtractionFailed)?;
        p_c1.push(q1);
        p_c2.push(q2);
    }
    let ms_split = t_split.elapsed().as_secs_f64() * 1000.0;
    let t_align = Instant::now();
    let ch_raw = if ch_factor == 0 { &th_c1 } else { &th_c2 };
    let src_p = if ch_factor == 0 { &p_c1 } else { &p_c2 };
    let mut p_raw = [[F::ZERO; 8]; 6];
    for i in 0..6 {
        p_raw[i] = src_p[i];
    }
    let u_ch_aligned = align_h7_from_pushed_6(ch_raw, &p_raw);
    let ms_align = t_align.elapsed().as_secs_f64() * 1000.0;

    Ok(Kani6dResult {
        null_final: null_c,
        n_van,
        th_c1,
        th_c2,
        p_c1,
        p_c2,
        u_ch_aligned,
        glue_steps: glue_step,
        prof_ms: [ms_k1, ms_glue, ms_init, ms_tree, ms_split, ms_align],
    })
}

/// Evaluate a complete pure-`P^7` 6D-Kani `2^{e_ver}`-isogeny diamond `(A x B) -> (C_1 x C_2)`.
pub fn run_generic_6d_kani_p7_pure<F: FieldExt2>(
    ctx_a: &BasisCtxP7<F>,
    ctx_b: &BasisCtxP7<F>,
    m_mat: &[[u128; 6]; 6],
    e_ver: usize,
    ch_factor: usize,
) -> Kani6dResult<F> {
    run_generic_6d_kani_p7_checked(ctx_a, ctx_b, m_mat, e_ver, ch_factor)
        .expect("6D-Kani verification failed")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{Fp2P83, P83_RSEED_MONT};
    use crate::theta_h7::{step_h7, superspecial_smooth_seed_from_rseed};

    #[test]
    fn test_wht64_and_product_doubling_compatibility() {
        let u_a = superspecial_smooth_seed_from_rseed(P83_RSEED_MONT);
        let u_b = step_h7(&u_a, 1, false).expect("neighbor B");
        let prod_null = norm_proj64(tensor_product_p63(&u_a, &u_b));

        // WHT-64 involution: H_64(H_64(v)) == 64 * v
        let hh = wht64(wht64(prod_null));
        for i in 0..64 {
            assert_eq!(hh[i], prod_null[i].mul_i64(64));
        }

        // Doubling on product A x B equals tensor product of 3D doublings!
        let a_null = wht8(u_a.map(|x| x.sqr()));
        let b_null = wht8(u_b.map(|x| x.sqr()));
        let inv_ua: [Fp2P83; 8] = Fp2P83::batch_inv(&u_a).try_into().unwrap();
        let inv_aa: [Fp2P83; 8] = Fp2P83::batch_inv(&a_null).try_into().unwrap();
        let inv_ub: [Fp2P83; 8] = Fp2P83::batch_inv(&u_b).try_into().unwrap();
        let inv_ab: [Fp2P83; 8] = Fp2P83::batch_inv(&b_null).try_into().unwrap();

        let p_a = norm_p8(u_a.map(|x| x.add(Fp2P83::ONE)));
        let p_b = norm_p8(u_b.map(|x| x.sub(Fp2P83::imag_unit())));
        let dbl_a = theta3_dbl(&inv_ua, &inv_aa, p_a);
        let dbl_b = theta3_dbl(&inv_ub, &inv_ab, p_b);
        let expected_6d = norm_proj64(tensor_product_p63(&dbl_a, &dbl_b));

        let a6 = wht64(sqr64(&prod_null));
        let inv_n6: [Fp2P83; 64] = Fp2P83::batch_inv(&prod_null).try_into().unwrap();
        let inv_a6: [Fp2P83; 64] = Fp2P83::batch_inv(&a6).try_into().unwrap();
        let pt6 = norm_proj64(tensor_product_p63(&p_a, &p_b));
        let got_6d = norm_proj64(theta6_double_fast(&inv_n6, &inv_a6, &pt6));
        assert_eq!(got_6d, expected_6d);
    }

    #[test]
    fn test_wht4096_splitting_and_product_extraction() {
        let u_a = superspecial_smooth_seed_from_rseed(P83_RSEED_MONT);
        let u_b = step_h7(&u_a, 5, false).expect("neighbor B");
        let prod_null = norm_proj64(tensor_product_p63(&u_a, &u_b));

        // Direct product has exact n_van = 784 vanishing even theta-nulls
        let (m_opt, n_van) = find_splitting_sp12(&prod_null);
        assert_eq!(n_van, 784);
        assert!(m_opt.is_some());
        let (f1, f2) = extract_product_factors_6d(&prod_null).expect("direct factor extraction");
        assert_eq!(f1, norm_p8(u_a));
        assert_eq!(f2, norm_p8(u_b));

        // Scramble with a nontrivial Sp_12(F_2) Weil operator mixing factors A and B!
        let mut sym = [[0u8; 6]; 6];
        sym[0][3] = 1;
        sym[3][0] = 1;
        sym[1][4] = 1;
        sym[4][1] = 1;
        sym[2][5] = 1;
        sym[5][2] = 1;
        let scramble = vec![WeilOp6::HS(0b001_101), WeilOp6::U(sym), WeilOp6::L(sym)];
        let scrambled = norm_proj64(apply_weil_sp12(&scramble, prod_null));
        assert!(extract_product_factors_6d(&scrambled).is_none());

        // WHT-4096 detector recovers exact Sp_12(F_2) splitting matrix!
        let (m_rec, n_van_s) = find_splitting_sp12(&scrambled);
        assert_eq!(n_van_s, 784);
        let ops_rec = decompose_sp12_f2(&m_rec.expect("must recover splitting matrix"));
        let unscrambled = norm_proj64(apply_weil_sp12(&ops_rec, scrambled));
        let (r1, r2) = extract_product_factors_6d(&unscrambled).expect("must split cleanly");
        assert_eq!(r1.len(), 8);
        assert_eq!(r2.len(), 8);
    }
}
