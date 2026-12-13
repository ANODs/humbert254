use std::collections::HashMap;
use crate::field_trait::FieldExt2;
use crate::h7_frame::{
    align_h7_from_pushed_6, g3_2tor_bits, mat6_inv_f2, mat6_mul_f2, std_h7_bflat_e0, symp_dot_f2,
};
use crate::theta3_pure::{eval_6d_ladder_ctx, norm_p8, BasisCtxP7};

#[inline(always)]
pub fn wht64<F: FieldExt2>(v: [F; 64]) -> [F; 64] {
    let mut a = v;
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
fn wht64_partial<F: FieldExt2>(v: [F; 64], mask: u8) -> [F; 64] {
    let mut a = v;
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

#[inline(always)]
pub fn sqr64<F: FieldExt2>(v: &[F; 64]) -> [F; 64] {
    let mut out = [F::ZERO; 64];
    for i in 0..64 {
        out[i] = v[i].sqr();
    }
    out
}

#[inline(always)]
pub fn mul64<F: FieldExt2>(a: &[F; 64], b: &[F; 64]) -> [F; 64] {
    let mut out = [F::ZERO; 64];
    for i in 0..64 {
        out[i] = a[i].mul(b[i]);
    }
    out
}

#[inline]
pub fn norm_proj64<F: FieldExt2>(v: [F; 64]) -> [F; 64] {
    let lead = (0..64).find(|&i| !v[i].is_zero()).expect("Zero P^63 point");
    if v[lead] == F::ONE {
        return v;
    }
    let inv_l = v[lead].inv();
    let mut out = [F::ZERO; 64];
    for i in lead..64 {
        out[i] = v[i].mul(inv_l);
    }
    out[lead] = F::ONE;
    out
}

#[inline(always)]
fn mul_phase_u<F: FieldExt2>(v: F, q: u8) -> F {
    match q & 3 {
        0 => v,
        1 => v.mul_imag(),
        2 => v.neg(),
        _ => v.mul_neg_imag(),
    }
}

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

/// Exact F_2 Gaussian elimination over up to 192 variables ([u64; 3] bitset).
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
        let Some((row, rhs)) = pivots[col] else { continue; };
        let word = col >> 6;
        let bit = 1u64 << (col & 63);
        let mut r = row;
        r[word] &= !bit;
        let parity = (
            (r[0] & x[0]).count_ones() + (r[1] & x[1]).count_ones() + (r[2] & x[2]).count_ones()
        ) & 1;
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

fn build_symp_matrix_for_kernel_6d(k_vecs: &[[u8; 12]; 6]) -> [[u8; 12]; 12] {
    for i in 0..6 {
        for j in (i + 1)..6 {
            assert_eq!(symp_dot_f2(&k_vecs[i], &k_vecs[j], 6), 0, "6D kernel NOT isotropic!");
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
        w_vecs.push(solve_f2_12(&rows, &rhs, 12).expect("symplectic basis completion"));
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
    m
}

#[derive(Clone)]
enum WeilOp6 {
    HS(u8),
    A([[u8; 6]; 6]),
    U([[u8; 6]; 6]),
    L([[u8; 6]; 6]),
}

fn decompose_sp12_f2(m_in: &[[u8; 12]; 12]) -> Vec<WeilOp6> {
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
        out[x] = mul_phase_u(vec[x], ph[x]);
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

fn apply_weil_sp12<F: FieldExt2>(ops: &[WeilOp6], vec: [F; 64]) -> [F; 64] {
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
                let idx = (a << 6) | b;
                z_ind[idx] = 1;
                n_van += 1;
            }
        }
    }
    if n_van != 784 {
        return (None, n_van);
    }
    wht_int_4096(&mut z_ind);
    for x in z_ind.iter_mut() {
        *x = *x * *x;
    }
    wht_int_4096(&mut z_ind);

    let mut special: Vec<usize> = Vec::with_capacity(126);
    let mut is_spec = [false; 4096];
    for v in 1..4096usize {
        let cnt = z_ind[v] >> 12;
        if cnt == 336 {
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

    let b1 = find_symp_basis_6d(&v1_list);
    let b2 = find_symp_basis_6d(&v2_list);
    if b1.is_none() || b2.is_none() {
        return (None, n_van);
    }
    let (b1, b2) = (b1.unwrap(), b2.unwrap());
    let cols = [b1[0], b1[1], b1[2], b2[0], b2[1], b2[2], b1[3], b1[4], b1[5], b2[3], b2[4], b2[5]];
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

#[derive(Copy, Clone, PartialEq, Eq, Hash)]
struct PtPair {
    a: [u128; 6],
    b: [u128; 6],
}

enum PushNode<F: FieldExt2> {
    Base(Vec<WeilOp6>, [[u128; 6]; 6]),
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

pub struct Kani6dResult<F: FieldExt2> {
    pub null_final: [F; 64],
    pub n_van: usize,
    pub th_c1: [F; 8],
    pub th_c2: [F; 8],
    pub p_c1: Vec<[F; 8]>,
    pub p_c2: Vec<[F; 8]>,
    pub u_ch_aligned: Option<[F; 8]>,
    pub glue_steps: usize,
    pub prof_ms: [f64; 6], // [k1, glue, init_push, tree, split, align]
}

fn eval_push_node<F: FieldExt2>(
    nodes: &mut [PushNode<F>],
    idx: usize,
    ctx_a: &BasisCtxP7<F>,
    ctx_b: &BasisCtxP7<F>,
    b_bits: usize,
    pt: PtPair,
    base_cache: &mut HashMap<PtPair, [F; 64]>,
) -> [F; 64] {
    if idx == 0 {
        if let Some(&v) = base_cache.get(&pt) {
            return v;
        }
        let ops_glue = match &nodes[0] {
            PushNode::Base(ops, _) => ops,
            _ => unreachable!(),
        };
        let ta = eval_6d_ladder_ctx(ctx_a, b_bits, &pt.a);
        let tb = eval_6d_ladder_ctx(ctx_b, b_bits, &pt.b);
        let mut prod = [F::ZERO; 64];
        for u2 in 0..8 {
            for u1 in 0..8 {
                prod[u1 + 8 * u2] = ta[u1].mul(tb[u2]);
            }
        }
        let res = apply_weil_sp12(ops_glue, prod);
        base_cache.insert(pt, res);
        return res;
    }

    if let PushNode::Glue { cache, .. } = &nodes[idx] {
        if let Some(&v) = cache.get(&pt) {
            return v;
        }
    }

    let th_p = eval_push_node(nodes, idx - 1, ctx_a, ctx_b, b_bits, pt, base_cache);
    let h_p = wht64(sqr64(&th_p));

    // Extract needed fields for zero filling without aliasing nodes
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

    for &z_idx in &zero_indices {
        let mut filled = false;
        for m in 1..64usize {
            if nz_pos[z_idx ^ m].is_none() {
                continue;
            }
            let Some(&i0) = nonzero_indices
                .iter()
                .find(|&&ii| nz_pos[ii ^ m].is_some() && !t_orig[ii].is_zero())
            else {
                continue;
            };
            let pm = add_pt(pt, r_combos[m]);
            let mm = sub_pt(pt, r_combos[m]);
            let th_pm = eval_push_node(nodes, idx - 1, ctx_a, ctx_b, b_bits, pm, base_cache);
            let th_mm = eval_push_node(nodes, idx - 1, ctx_a, ctx_b, b_bits, mm, base_cache);
            let h_pm = wht64(mul64(&th_pm, &th_mm));
            let d0 = if bm_dot_i(m, i0) { tilde_a_orig[i0 ^ m].neg() } else { tilde_a_orig[i0 ^ m] };
            let dz = if bm_dot_i(m, z_idx) { tilde_a_orig[z_idx ^ m].neg() } else { tilde_a_orig[z_idx ^ m] };
            let mu = h_pm[i0].mul(t_orig[i0].mul(d0).inv());
            t_orig[z_idx] = h_pm[z_idx].mul(mu.mul(dz).inv());
            filled = true;
            break;
        }
        assert!(filled, "Failed to fill zero index in 6D gluing!");
    }

    let res = norm_proj64(wht64(apply_u_phases_6d(&u_phases, &t_orig)));
    if let PushNode::Glue { cache, .. } = &mut nodes[idx] {
        cache.insert(pt, res);
    }
    res
}

pub fn run_generic_6d_kani_p7_pure<F: FieldExt2>(
    ctx_a: &BasisCtxP7<F>,
    ctx_b: &BasisCtxP7<F>,
    m_mat: &[[u128; 6]; 6],
    e_ver: usize,
    ch_factor: usize,
) -> Kani6dResult<F> {
    let b_bits = e_ver + 1;
    let mod_m = if b_bits == 128 { 0u128 } else { 1u128 << b_bits };

    let t_k1 = std::time::Instant::now();
    // 1. Order-2 kernel vectors in A[2] x B[2]
    let mut k1_vecs = [[0u8; 12]; 6];
    for c in 0..6 {
        let mut e_vec = [0u128; 6];
        e_vec[c] = 1u128 << e_ver;
        let mut vb2 = [0u128; 6];
        for r in 0..6 {
            vb2[r] = (m_mat[r][c] << e_ver) % mod_m;
        }
        let t2_a = eval_6d_ladder_ctx(ctx_a, b_bits, &e_vec);
        let t2_b = eval_6d_ladder_ctx(ctx_b, b_bits, &vb2);
        let ba = g3_2tor_bits(&ctx_a.u, &t2_a).expect("k1 on A");
        let bb = g3_2tor_bits(&ctx_b.u, &t2_b).expect("k1 on B");
        for r in 0..3 {
            k1_vecs[c][r] = ba[r];
            k1_vecs[c][3 + r] = bb[r];
            k1_vecs[c][6 + r] = ba[3 + r];
            k1_vecs[c][9 + r] = bb[3 + r];
        }
    }

    // 2. Push extra = 6 standard H_7[2] points (B_std_e0[j], 0)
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
        let m6 = ctx_a.t2_lookup[&pn];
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
    let n_b = sym_pairs.len(); // 21
    let zero_pt = PtPair { a: [0u128; 6], b: [0u128; 6] };

    let m_glue = build_symp_matrix_for_kernel_6d(&k1_vecs);
    let ops_glue = decompose_sp12_f2(&m_glue);
    let ms_k1 = t_k1.elapsed().as_secs_f64() * 1000.0;
    let t_glue = std::time::Instant::now();
    let mut nodes: Vec<PushNode<F>> = vec![PushNode::Base(ops_glue, m_mat.map(|row| row))];
    let mut base_cache: HashMap<PtPair, [F; 64]> = HashMap::new();

    let mut glue_step = 0usize;
    let mut null_c = [F::ZERO; 64];

    while glue_step < e_ver - 1 {
        glue_step += 1;
        let mul_sh = e_ver - glue_step;
        let mut r_step = [zero_pt; 6];
        for j in 0..6 {
            for c in 0..6 {
                r_step[j].a[c] = (k_lift[j].a[c] << mul_sh) % mod_m;
                r_step[j].b[c] = (k_lift[j].b[c] << mul_sh) % mod_m;
            }
        }

        let prev_idx = nodes.len() - 1;
        let th0 = eval_push_node(&mut nodes, prev_idx, ctx_a, ctx_b, b_bits, zero_pt, &mut base_cache);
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

        let mut r_combos = [zero_pt; 64];
        let mut u_arr = [[F::ZERO; 64]; 64];
        for m in 1..64usize {
            let j = m.trailing_zeros() as usize;
            let prev_m = m ^ (1usize << j);
            for c in 0..6 {
                r_combos[m].a[c] = (r_combos[prev_m].a[c] + r_step[j].a[c]) % mod_m;
                r_combos[m].b[c] = (r_combos[prev_m].b[c] + r_step[j].b[c]) % mod_m;
            }
            let th_rm = eval_push_node(&mut nodes, prev_idx, ctx_a, ctx_b, b_bits, r_combos[m], &mut base_cache);
            u_arr[m] = wht64(sqr64(&th_rm));
        }

        let mut s_root_nz = Vec::with_capacity(n_nz);
        for &idx in &nonzero_indices {
            s_root_nz.push(a_dual[idx].sqrt().expect("gluing dual sqrt"));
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
                let Some(pos_t) = nz_pos[t] else { continue; };
                let pos_i = nz_pos[i].unwrap();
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
        let sol = solve_f2_192(&eq_rows, n_vars).expect("gluing F_2 solve");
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
        null_c = norm_proj64(wht64(apply_u_phases_6d(&u_phases, &tilde_a_orig)));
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
    let t_init = std::time::Instant::now();
    let last_idx = nodes.len() - 1;
    let mut t_c = Vec::with_capacity(6);
    for j in 0..6 {
        t_c.push(eval_push_node(&mut nodes, last_idx, ctx_a, ctx_b, b_bits, k_lift[j], &mut base_cache));
    }
    let mut p_c = Vec::with_capacity(push_extra.len());
    for &pe in &push_extra {
        p_c.push(eval_push_node(&mut nodes, last_idx, ctx_a, ctx_b, b_bits, pe, &mut base_cache));
    }

    let ms_init = t_init.elapsed().as_secs_f64() * 1000.0;
    let t_tree = std::time::Instant::now();
    // Balanced-tree generic loop for steps (glue_step + 1)..=e_ver
    let mut stack: Vec<(Vec<[F; 64]>, usize)> = vec![(t_c, e_ver - (glue_step + 1))];
    let mut by_pop: Vec<Vec<usize>> = vec![Vec::new(); 7];
    for i in 0..64usize {
        by_pop[i.count_ones() as usize].push(i);
    }

    for s in (glue_step + 1)..=e_ver {
        let a_cur = wht64(sqr64(&null_c));
        let cur_dbls = stack.last().unwrap().1;
        let inv_a_cur: [F; 64] = if cur_dbls > 0 {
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
                    *pt = norm_proj64(*pt);
                }
                rem -= k_dbl;
                stack.push((cur_t.clone(), rem));
            }
            ia
        } else {
            let inv64 = F::batch_inv(&a_cur);
            let mut ia = [F::ZERO; 64];
            ia.copy_from_slice(&inv64);
            ia
        };

        let (r_cur, rem_d) = stack.pop().unwrap();
        assert_eq!(rem_d, 0);
        let is_last = s == e_ver;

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
            let sr = a_cur[bit].mul(inv_a0).sqrt().expect("generic sqrt");
            s_root_g[bit] = sr;
            inv_s_root_g[bit] = sr.mul(a0).mul(inv_a_cur[bit]);
            u0s[j] = u_arr_g[j][0];
        }
        let inv_u0s = F::batch_inv(&u0s);
        let mut inv_cj = [F::ZERO; 6];
        for j in 0..6 {
            inv_cj[j] = s_root_g[1usize << j].mul(inv_u0s[j]);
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

        let sol_g = solve_f2_192(&eq_g, n_vars_g).expect("generic F_2 solve");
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
            null_c = norm_proj64(wht64(tilde_orig));
            for pt in p_c.iter_mut() {
                let hp = wht64(sqr64(pt));
                let mut t_o = [F::ZERO; 64];
                for i in 0..64 {
                    t_o[i] = hp[i].mul(inv_tilde_g[i]);
                }
                *pt = norm_proj64(wht64(t_o));
            }
            break;
        }

        let mut b_mat_g = [[0u8; 6]; 6];
        for (b_idx, &(r, ss)) in sym_pairs.iter().enumerate() {
            let bit = if bit_get_192(&sol_g, 64 + b_idx) { 1 } else { 0 };
            b_mat_g[r][ss] = bit;
            b_mat_g[ss][r] = bit;
        }
        let u_ph_g = precompute_u_phases_6d(&b_mat_g);
        null_c = norm_proj64(wht64(apply_u_phases_6d(&u_ph_g, &tilde_orig)));

        for (pts6, rem_old) in stack.iter_mut() {
            for pt in pts6.iter_mut() {
                let hp = wht64(sqr64(pt));
                let mut t_o = [F::ZERO; 64];
                for i in 0..64 {
                    t_o[i] = hp[i].mul(inv_tilde_g[i]);
                }
                *pt = norm_proj64(wht64(apply_u_phases_6d(&u_ph_g, &t_o)));
            }
            *rem_old -= 1;
        }
        for pt in p_c.iter_mut() {
            let hp = wht64(sqr64(pt));
            let mut t_o = [F::ZERO; 64];
            for i in 0..64 {
                t_o[i] = hp[i].mul(inv_tilde_g[i]);
            }
            *pt = norm_proj64(wht64(apply_u_phases_6d(&u_ph_g, &t_o)));
        }
    }

    let ms_tree = t_tree.elapsed().as_secs_f64() * 1000.0;
    let t_split = std::time::Instant::now();
    let (m_split_opt, n_van) = find_splitting_sp12(&null_c);
    let m_split = m_split_opt.expect("6D-Kani failed to split!");
    let ops_sp = decompose_sp12_f2(&m_split);
    let null_sp = norm_proj64(apply_weil_sp12(&ops_sp, null_c));
    let (th_c1, th_c2) = extract_product_factors_6d(&null_sp).expect("factor extract");
    let mut p_c1 = Vec::with_capacity(p_c.len());
    let mut p_c2 = Vec::with_capacity(p_c.len());
    for pt in p_c {
        let pt_sp = norm_proj64(apply_weil_sp12(&ops_sp, pt));
        let (q1, q2) = extract_product_factors_6d(&pt_sp).expect("pt factor extract");
        p_c1.push(q1);
        p_c2.push(q2);
    }
    let ms_split = t_split.elapsed().as_secs_f64() * 1000.0;
    let t_align = std::time::Instant::now();
    let ch_raw = if ch_factor == 0 { &th_c1 } else { &th_c2 };
    let mut p_raw = [[F::ZERO; 8]; 6];
    let src_p = if ch_factor == 0 { &p_c1 } else { &p_c2 };
    for i in 0..6 {
        p_raw[i] = src_p[i];
    }
    let u_ch_aligned = align_h7_from_pushed_6(ch_raw, &p_raw);
    let ms_align = t_align.elapsed().as_secs_f64() * 1000.0;

    Kani6dResult {
        null_final: null_c,
        n_van,
        th_c1,
        th_c2,
        p_c1,
        p_c2,
        u_ch_aligned,
        glue_steps: glue_step,
        prof_ms: [ms_k1, ms_glue, ms_init, ms_tree, ms_split, ms_align],
    }
}
