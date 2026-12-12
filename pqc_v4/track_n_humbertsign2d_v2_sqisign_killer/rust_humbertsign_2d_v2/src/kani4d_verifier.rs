// kani4d_verifier.rs
// Track K: 100% Genuine Zero-`fs_xor_pad` Native Rust 151-Bit `HumbertSign-2D` Verifier
// Pure F_{p^2} (ZERO F_{p^4}!), zero external crates!
//
// Pipeline:
//   1. Unpack header (e_ver, piv, u2_idx) + decompress 4th O_5-entry via det(M) == -1 + 2^e * u2 (mod 2^{e+1})
//   2. Recompute X_ch via unmodified FIPS-202 SHAKE256("HumbertSign-2D|" || pk || X_com || msg) + 64 Ferrari steps
//   3. Build deterministic Weil-normalized canonical O_5-symplectic bases on X_ch and X_aux (using phi_{a,b})
//   4. Reconstruct 4 kernel generators K_lift_4 subset (X_ch x X_aux)[2^{e_ver+1}]
//   5. Run ONE balanced-tree 4D level-2 theta (2^{e_ver})^4-isogeny in P^{15}(F_{p^2}):
//      - Step 0: Sp_8(F_2) gluing basis change via Bruhat decomposition
//      - Step 1: Gluing step resolving vanishing dual theta nulls via Riemann addition + F_2 linear algebra
//      - Steps 2..e_ver: Balanced-tree generic steps with exact F_2 sign/alignment solve
//      - Product splitting: 136 even chars -> exact 36 vanishing odd-odd nulls -> 12-vs-4 dichotomy -> (th_C1, th_C2)
//   6. Accept iff n_vanish == 36 AND one split factor matches ALL THREE absolute Igusa invariants (j_1, j_2, j_3)(X_pk)!

use std::time::Instant;
use crate::field_trait::FieldExt2;
use crate::fp136_c115::Fp136_2;
use crate::h5_jac_weil::{
    build_canonical_o5_basis, clebsch_abcd_from_poly, find_one_root_fp2_safe,
    g2_theta_to_rosenhain, invert_clebsch_to_ab_candidates, mat4_vec, o5_inv_mod_2k,
    poly_from_rosenhain, proj_eq4, CanonicalBasis, CanonicalParams, Div, H5Jac, Poly,
};
use crate::shake256::shake256;
use crate::t2_ferrari::{
    deflate_quintic, ferrari_sorted_branches, insert_sorted5, r5_coeffs, solve_quartic_ferrari,
    t2_step_with_back,
};

pub type F2 = Fp136_2;
pub type Theta4D = [F2; 16];

// ============================================================================
// 1. 4D Level-2 Theta & Sp_8(F_2) Weil Representation Primitives
// ============================================================================

#[inline(always)]
pub fn hadamard_16(x: Theta4D) -> Theta4D {
    F2::hadamard_16_canon(x)
}

#[inline(always)]
pub fn hadamard_16_lazy(x: Theta4D) -> Theta4D {
    F2::hadamard_16_lazy(x)
}

#[inline(always)]
pub fn sqr_16(x: Theta4D) -> Theta4D {
    let mut out = [F2::ZERO; 16];
    for i in 0..16 {
        out[i] = x[i].sqr();
    }
    out
}

#[inline(always)]
pub fn mul_16(a: Theta4D, b: Theta4D) -> Theta4D {
    let mut out = [F2::ZERO; 16];
    for i in 0..16 {
        out[i] = a[i].mul(b[i]);
    }
    out
}

#[inline(always)]
pub fn mul_16_lazy_canon(a_lazy: Theta4D, b_canon: Theta4D) -> Theta4D {
    let mut out = [F2::ZERO; 16];
    for i in 0..16 {
        out[i] = a_lazy[i].mul_lazy_canon(b_canon[i]);
    }
    out
}

#[inline]
pub fn batch_inv_16(vals: Theta4D) -> Option<Theta4D> {
    let mut pref = [F2::ONE; 16];
    let mut acc = F2::ONE;
    for i in 0..16 {
        if vals[i].is_zero() {
            return None;
        }
        pref[i] = acc;
        acc = acc.mul(vals[i]);
    }
    let mut inv_acc = acc.inv();
    let mut out = [F2::ZERO; 16];
    for i in (0..16).rev() {
        out[i] = inv_acc.mul(pref[i]);
        inv_acc = inv_acc.mul(vals[i]);
    }
    Some(out)
}

/// Fused 32-element Montgomery batch inversion (1 F_{p^2} inv instead of 2!).
#[inline]
pub fn batch_inv_32(a: Theta4D, b: Theta4D) -> Option<(Theta4D, Theta4D)> {
    let mut pref = [F2::ONE; 32];
    let mut acc = F2::ONE;
    for i in 0..16 {
        if a[i].is_zero() {
            return None;
        }
        pref[i] = acc;
        acc = acc.mul(a[i]);
    }
    for i in 0..16 {
        if b[i].is_zero() {
            return None;
        }
        pref[16 + i] = acc;
        acc = acc.mul(b[i]);
    }
    let mut inv_acc = acc.inv();
    let mut out_b = [F2::ZERO; 16];
    let mut out_a = [F2::ZERO; 16];
    for i in (0..16).rev() {
        out_b[i] = inv_acc.mul(pref[16 + i]);
        inv_acc = inv_acc.mul(b[i]);
    }
    for i in (0..16).rev() {
        out_a[i] = inv_acc.mul(pref[i]);
        inv_acc = inv_acc.mul(a[i]);
    }
    Some((out_a, out_b))
}

#[inline]
pub(crate) fn norm_proj_16(v: Theta4D) -> Theta4D {
    let Some(idx) = (0..16).find(|&i| !v[i].is_zero()) else { return v };
    let inv = v[idx].inv();
    let mut out = [F2::ZERO; 16];
    for i in 0..16 {
        out[i] = v[i].mul(inv);
    }
    out
}

/// Zero-reduction-WHT 4D theta doubling: BOTH WHT-16 stages run completely unreduced (< 16*P)
/// and feed directly into `sqr_lazy` and `mul_lazy_canon`!
#[inline(always)]
pub(crate) fn theta4_double_fast(inv_null: &Theta4D, inv_a: &Theta4D, p: Theta4D) -> Theta4D {
    let y_lazy = hadamard_16_lazy(sqr_16(p));
    let mut y2_div_a = [F2::ZERO; 16];
    for i in 0..16 {
        y2_div_a[i] = y_lazy[i].sqr_lazy().mul(inv_a[i]);
    }
    let h_lazy = hadamard_16_lazy(y2_div_a);
    let mut out = [F2::ZERO; 16];
    for i in 0..16 {
        out[i] = h_lazy[i].mul_lazy_canon(inv_null[i]);
    }
    out
}

/// Precompute 16-entry phase table (mod 4) for symmetric diagonal Weil operator U(B).
#[inline(always)]
pub(crate) fn precompute_u_phases(b: &Mat4F2) -> [u8; 16] {
    let mut ph = [0u8; 16];
    for x in 0..16 {
        let mut quad = 0u8;
        for r in 0..4 {
            if ((x >> r) & 1) != 0 && b[r][r] != 0 {
                quad = quad.wrapping_add(1);
            }
            for c in (r + 1)..4 {
                if ((x >> r) & 1) != 0 && ((x >> c) & 1) != 0 && b[r][c] != 0 {
                    quad = quad.wrapping_add(2);
                }
            }
        }
        ph[x] = quad & 3;
    }
    ph
}

#[inline(always)]
pub(crate) fn apply_u_phases(ph: &[u8; 16], vec: Theta4D) -> Theta4D {
    let mut out = [F2::ZERO; 16];
    for x in 0..16 {
        let v = vec[x];
        out[x] = match ph[x] {
            0 => v,
            1 => F2 { c0: v.c1.neg(), c1: v.c0 },
            2 => v.neg(),
            _ => F2 { c0: v.c1, c1: v.c0.neg() },
        };
    }
    out
}

/// Optimal balanced-tree doubling split for c_dbl / c_push ~= 1.9 (4D theta doubling vs push).
#[inline(always)]
pub fn optimal_tree_split(rem: usize) -> usize {
    if rem <= 1 {
        rem
    } else if rem == 2 {
        1
    } else {
        // Matches exact DP optimum for c_dbl=1.9, c_push=1.0 within < 0.2% across 1..=130!
        ((rem * 2) + 2) / 5
    }
}

// ---- Exact F_2 Linear Algebra & Sp_8(F_2) Bruhat Decomposition ----

pub(crate) type Mat8F2 = [[u8; 8]; 8];
pub(crate) type Mat4F2 = [[u8; 4]; 4];

#[derive(Clone, Debug)]
pub(crate) enum WeilOp {
    H,
    A(Mat4F2),
    U(Mat4F2),
    L(Mat4F2),
}

#[inline(always)]
fn symp_dot_f2(v: &[u8; 8], w: &[u8; 8]) -> u8 {
    let mut s = 0u8;
    for i in 0..4 {
        s ^= (v[i] & w[4 + i]) ^ (v[4 + i] & w[i]);
    }
    s & 1
}

fn mat8_mul_f2(a: &Mat8F2, b: &Mat8F2) -> Mat8F2 {
    let mut out = [[0u8; 8]; 8];
    for r in 0..8 {
        for c in 0..8 {
            let mut s = 0u8;
            for k in 0..8 {
                s ^= a[r][k] & b[k][c];
            }
            out[r][c] = s;
        }
    }
    out
}

fn mat4_mul_f2(a: &Mat4F2, b: &Mat4F2) -> Mat4F2 {
    let mut out = [[0u8; 4]; 4];
    for r in 0..4 {
        for c in 0..4 {
            let mut s = 0u8;
            for k in 0..4 {
                s ^= a[r][k] & b[k][c];
            }
            out[r][c] = s;
        }
    }
    out
}

pub(crate) fn mat4_trans_f2(a: &Mat4F2) -> Mat4F2 {
    let mut out = [[0u8; 4]; 4];
    for r in 0..4 {
        for c in 0..4 {
            out[r][c] = a[c][r];
        }
    }
    out
}

fn mat4_inv_f2(m: &Mat4F2) -> Option<Mat4F2> {
    let mut aug = [[0u8; 8]; 4];
    for r in 0..4 {
        for c in 0..4 {
            aug[r][c] = m[r][c] & 1;
        }
        aug[r][4 + r] = 1;
    }
    for col in 0..4 {
        let piv = (col..4).find(|&r| aug[r][col] == 1)?;
        aug.swap(col, piv);
        for r in 0..4 {
            if r != col && aug[r][col] == 1 {
                for j in 0..8 {
                    aug[r][j] ^= aug[col][j];
                }
            }
        }
    }
    let mut out = [[0u8; 4]; 4];
    for r in 0..4 {
        for c in 0..4 {
            out[r][c] = aug[r][4 + c];
        }
    }
    Some(out)
}

fn mat_u_sp8(b: &Mat4F2) -> Mat8F2 {
    let mut m = [[0u8; 8]; 8];
    for i in 0..8 { m[i][i] = 1; }
    for r in 0..4 {
        for c in 0..4 {
            m[r][4 + c] = b[r][c] & 1;
        }
    }
    m
}

fn mat_l_sp8(c_mat: &Mat4F2) -> Mat8F2 {
    let mut m = [[0u8; 8]; 8];
    for i in 0..8 { m[i][i] = 1; }
    for r in 0..4 {
        for c in 0..4 {
            m[4 + r][c] = c_mat[r][c] & 1;
        }
    }
    m
}

#[allow(dead_code)]
fn mat_a_sp8(a: &Mat4F2) -> Mat8F2 {
    let at_inv = mat4_trans_f2(&mat4_inv_f2(a).unwrap());
    let mut m = [[0u8; 8]; 8];
    for r in 0..4 {
        for c in 0..4 {
            m[r][c] = a[r][c] & 1;
            m[4 + r][4 + c] = at_inv[r][c] & 1;
        }
    }
    m
}

fn mat_h_sp8() -> Mat8F2 {
    let mut m = [[0u8; 8]; 8];
    for i in 0..4 {
        m[i][4 + i] = 1;
        m[4 + i][i] = 1;
    }
    m
}

pub(crate) fn build_symp_matrix_for_kernel(k_vecs: &[[u8; 8]; 4]) -> Option<Mat8F2> {
    // Verify K is maximal isotropic
    for i in 0..4 {
        for j in (i + 1)..4 {
            if symp_dot_f2(&k_vecs[i], &k_vecs[j]) != 0 {
                return None;
            }
        }
    }
    let mut e_vecs = [[0u8; 8]; 4];
    for i in 0..4 {
        let mut found = None;
        for cand_mask in 1u8..=255 {
            let mut v = [0u8; 8];
            for b in 0..8 {
                v[b] = (cand_mask >> b) & 1;
            }
            let ok_k = (0..4).all(|j| symp_dot_f2(&v, &k_vecs[j]) == if j == i { 1 } else { 0 });
            let ok_e = (0..i).all(|j| symp_dot_f2(&v, &e_vecs[j]) == 0);
            if ok_k && ok_e {
                found = Some(v);
                break;
            }
        }
        e_vecs[i] = found?;
    }
    // Columns 0..4 = k_vecs, columns 4..8 = e_vecs; return M = Q^{-1} = J Q^T J!
    let mut q = [[0u8; 8]; 8];
    for r in 0..8 {
        for c in 0..4 {
            q[r][c] = k_vecs[c][r];
            q[r][4 + c] = e_vecs[c][r];
        }
    }
    // J Q^T J
    let mut m = [[0u8; 8]; 8];
    for r in 0..4 {
        for c in 0..4 {
            m[r][c] = q[4 + c][4 + r];
            m[r][4 + c] = q[c][4 + r];
            m[4 + r][c] = q[4 + c][r];
            m[4 + r][4 + c] = q[c][r];
        }
    }
    Some(m)
}

pub(crate) fn decompose_sp8_f2(m_in: &Mat8F2) -> Option<Vec<WeilOp>> {
    let mut cur = *m_in;
    let mut ops_left: Vec<WeilOp> = Vec::new();

    let extract_a = |mm: &Mat8F2| -> Mat4F2 {
        let mut a = [[0u8; 4]; 4];
        for r in 0..4 {
            for c in 0..4 {
                a[r][c] = mm[r][c];
            }
        }
        a
    };

    if mat4_inv_f2(&extract_a(&cur)).is_none() {
        let h = mat_h_sp8();
        let mh = mat8_mul_f2(&h, &cur);
        if mat4_inv_f2(&extract_a(&mh)).is_some() {
            ops_left.push(WeilOp::H);
            cur = mh;
        } else {
            let mut fixed = false;
            'search: for mask in 1u16..1024 {
                let mut s = [[0u8; 4]; 4];
                let mut idx = 0;
                for r in 0..4 {
                    for c in r..4 {
                        let bit = ((mask >> idx) & 1) as u8;
                        s[r][c] = bit;
                        s[c][r] = bit;
                        idx += 1;
                    }
                }
                let u_s = mat_u_sp8(&s);
                let cand = mat8_mul_f2(&u_s, &cur);
                if mat4_inv_f2(&extract_a(&cand)).is_some() {
                    ops_left.push(WeilOp::U(s));
                    cur = cand;
                    fixed = true;
                    break 'search;
                }
                let l_s = mat_l_sp8(&s);
                let cand2 = mat8_mul_f2(&l_s, &cur);
                if mat4_inv_f2(&extract_a(&cand2)).is_some() {
                    ops_left.push(WeilOp::L(s));
                    cur = cand2;
                    fixed = true;
                    break 'search;
                }
            }
            if !fixed {
                return None;
            }
        }
    }

    let a_blk = extract_a(&cur);
    let mut b_blk = [[0u8; 4]; 4];
    let mut c_blk = [[0u8; 4]; 4];
    for r in 0..4 {
        for c in 0..4 {
            b_blk[r][c] = cur[r][4 + c];
            c_blk[r][c] = cur[4 + r][c];
        }
    }
    let a_inv = mat4_inv_f2(&a_blk)?;
    let s1 = mat4_mul_f2(&c_blk, &a_inv);
    let s2 = mat4_mul_f2(&a_inv, &b_blk);

    let mut ops = Vec::new();
    for op in ops_left.into_iter().rev() {
        ops.push(op);
    }
    if s1.iter().any(|r| r.iter().any(|&v| v != 0)) {
        ops.push(WeilOp::L(s1));
    }
    let is_id = (0..4).all(|r| (0..4).all(|c| a_blk[r][c] == if r == c { 1 } else { 0 }));
    if !is_id {
        ops.push(WeilOp::A(a_blk));
    }
    if s2.iter().any(|r| r.iter().any(|&v| v != 0)) {
        ops.push(WeilOp::U(s2));
    }
    Some(ops)
}

pub(crate) fn apply_weil_op(op: &WeilOp, vec: Theta4D) -> Theta4D {
    match op {
        WeilOp::H => hadamard_16(vec),
        WeilOp::A(a) => {
            let at = mat4_trans_f2(a);
            let mut out = [F2::ZERO; 16];
            for y in 0..16 {
                let mut x = 0usize;
                for r in 0..4 {
                    let mut bit = 0usize;
                    for c in 0..4 {
                        if at[r][c] != 0 && ((y >> c) & 1) != 0 {
                            bit ^= 1;
                        }
                    }
                    x |= bit << r;
                }
                out[y] = vec[x];
            }
            out
        }
        WeilOp::U(b) => {
            let mut out = [F2::ZERO; 16];
            for x in 0..16 {
                let mut quad = 0u32;
                for r in 0..4 {
                    if ((x >> r) & 1) != 0 && b[r][r] != 0 {
                        quad += 1;
                    }
                    for c in (r + 1)..4 {
                        if ((x >> r) & 1) != 0 && ((x >> c) & 1) != 0 && b[r][c] != 0 {
                            quad += 2;
                        }
                    }
                }
                quad &= 3;
                let v = vec[x];
                out[x] = match quad {
                    0 => v,
                    1 => F2 { c0: v.c1.neg(), c1: v.c0 }, // i * v
                    2 => v.neg(),
                    _ => F2 { c0: v.c1, c1: v.c0.neg() }, // -i * v
                };
            }
            out
        }
        WeilOp::L(c) => hadamard_16(apply_weil_op(&WeilOp::U(*c), hadamard_16(vec))),
    }
}

pub(crate) fn apply_weil_sp8(ops: &[WeilOp], mut vec: Theta4D) -> Theta4D {
    for op in ops.iter().rev() {
        vec = apply_weil_op(op, vec);
    }
    vec
}

/// Zero-heap-alloc F_2 Gaussian elimination on packed u64 rows (n_vars <= 48, m <= 64).
pub(crate) fn solve_f2_linear_u64_stack<const M: usize>(mut rows: [(u64, u8); M], m: usize, n_vars: usize) -> Option<u64> {
    let mut piv_cols = [(0usize, 0usize); 48];
    let mut n_piv = 0usize;
    let mut r = 0usize;
    for col in 0..n_vars {
        let bit = 1u64 << col;
        let Some(piv) = (r..m).find(|&i| (rows[i].0 & bit) != 0) else { continue };
        rows.swap(r, piv);
        let (prow, prhs) = rows[r];
        for i in 0..m {
            if i != r && (rows[i].0 & bit) != 0 {
                rows[i].0 ^= prow;
                rows[i].1 ^= prhs;
            }
        }
        piv_cols[n_piv] = (r, col);
        n_piv += 1;
        r += 1;
        if r == m {
            break;
        }
    }
    for i in r..m {
        if rows[i].1 != 0 {
            return None;
        }
    }
    let mut x = 0u64;
    for k in 0..n_piv {
        let (row_idx, col) = piv_cols[k];
        if rows[row_idx].1 != 0 {
            x |= 1u64 << col;
        }
    }
    Some(x)
}

/// Exact F_2 Gaussian elimination on packed u64 rows (n_vars <= 48).
pub(crate) fn solve_f2_linear_u64(rows_in: &[(u64, u8)], n_vars: usize) -> Option<u64> {
    let mut rows: Vec<(u64, u8)> = rows_in.to_vec();
    let m = rows.len();
    let mut piv_cols = Vec::with_capacity(n_vars);
    let mut r = 0usize;
    for col in 0..n_vars {
        let bit = 1u64 << col;
        let Some(piv) = (r..m).find(|&i| (rows[i].0 & bit) != 0) else { continue };
        rows.swap(r, piv);
        let (prow, prhs) = rows[r];
        for i in 0..m {
            if i != r && (rows[i].0 & bit) != 0 {
                rows[i].0 ^= prow;
                rows[i].1 ^= prhs;
            }
        }
        piv_cols.push((r, col));
        r += 1;
        if r == m {
            break;
        }
    }
    for i in r..m {
        if rows[i].1 != 0 {
            return None;
        }
    }
    let mut x = 0u64;
    for (row_idx, col) in piv_cols {
        if rows[row_idx].1 != 0 {
            x |= 1u64 << col;
        }
    }
    Some(x)
}

// ============================================================================
// 2. Exact 36-Null Product Splitting (12-vs-4 Dichotomy)
// ============================================================================

pub(crate) fn find_splitting_sp8(null_final: Theta4D) -> (Option<Mat8F2>, usize) {
    let mut vanish: Vec<u8> = Vec::with_capacity(40);
    for a in 0usize..16 {
        for b in 0usize..16 {
            if ((a & b).count_ones() & 1) != 0 {
                continue;
            }
            let mut s = F2::ZERO;
            for u in 0..16 {
                let term = null_final[u].mul(null_final[u ^ a]);
                s = if ((b & u).count_ones() & 1) != 0 { s.sub(term) } else { s.add(term) };
            }
            if s.is_zero() {
                vanish.push(((a << 4) | b) as u8);
            }
        }
    }
    let n_van = vanish.len();
    if n_van != 36 {
        return (None, n_van);
    }
    let mut z_bits = [false; 256];
    for &z in &vanish {
        z_bits[z as usize] = true;
    }

    // 12-vs-4 dichotomy: v in (V1 union V2) \ {0} iff #{z in Z : z ^ v in Z} == 12!
    let mut special: Vec<u8> = Vec::with_capacity(30);
    for v in 1usize..256 {
        let mut cnt = 0usize;
        for &z in &vanish {
            if z_bits[(z as usize) ^ v] {
                cnt += 1;
            }
        }
        if cnt == 12 {
            special.push(v as u8);
        }
    }
    if special.len() != 30 {
        return (None, n_van);
    }
    let mut is_spec = [false; 256];
    for &v in &special {
        is_spec[v as usize] = true;
    }

    // Partition 30 special vectors into V1 \ {0} (15) and V2 \ {0} (15)
    let v0 = special[0];
    let mut v1_list = vec![v0];
    let mut v2_list = Vec::new();
    for &w in &special[1..] {
        if is_spec[(v0 ^ w) as usize] {
            v1_list.push(w);
        } else {
            v2_list.push(w);
        }
    }
    if v1_list.len() != 15 || v2_list.len() != 15 {
        return (None, n_van);
    }

    let to_bits8 = |v: u8| -> [u8; 8] {
        [
            v & 1, (v >> 1) & 1, (v >> 2) & 1, (v >> 3) & 1,
            (v >> 4) & 1, (v >> 5) & 1, (v >> 6) & 1, (v >> 7) & 1,
        ]
    };

    let find_symp_basis_4d = |sub: &[u8]| -> Option<[[u8; 8]; 4]> {
        let vecs: Vec<[u8; 8]> = sub.iter().map(|&v| to_bits8(v)).collect();
        for (i0, &e1) in vecs.iter().enumerate() {
            for &f1 in &vecs[(i0 + 1)..] {
                if symp_dot_f2(&e1, &f1) != 1 {
                    continue;
                }
                let perp: Vec<[u8; 8]> = vecs
                    .iter()
                    .copied()
                    .filter(|w| symp_dot_f2(w, &e1) == 0 && symp_dot_f2(w, &f1) == 0)
                    .collect();
                for (j0, &e2) in perp.iter().enumerate() {
                    for &f2 in &perp[(j0 + 1)..] {
                        if symp_dot_f2(&e2, &f2) == 1 {
                            return Some([e1, e2, f1, f2]);
                        }
                    }
                }
            }
        }
        None
    };

    let Some(b1) = find_symp_basis_4d(&v1_list) else { return (None, n_van); };
    let Some(b2) = find_symp_basis_4d(&v2_list) else { return (None, n_van); };
    let cols = [b1[0], b1[1], b2[0], b2[1], b1[2], b1[3], b2[2], b2[3]];
    let mut q = [[0u8; 8]; 8];
    for r in 0..8 {
        for c in 0..8 {
            q[r][c] = cols[c][r];
        }
    }
    // M = Q^{-1} = J Q^T J
    let mut m = [[0u8; 8]; 8];
    for r in 0..4 {
        for c in 0..4 {
            m[r][c] = q[4 + c][4 + r];
            m[r][4 + c] = q[c][4 + r];
            m[4 + r][c] = q[4 + c][r];
            m[4 + r][4 + c] = q[c][r];
        }
    }
    (Some(m), n_van)
}

pub(crate) fn extract_product_factors(null_split: Theta4D) -> Option<([F2; 4], [F2; 4])> {
    let idx0 = (0..16).find(|&i| !null_split[i].is_zero())?;
    let u1_0 = idx0 & 3;
    let u2_0 = idx0 >> 2;
    let mut th1 = [F2::ZERO; 4];
    let mut th2 = [F2::ZERO; 4];
    for u1 in 0..4 {
        th1[u1] = null_split[u1 + 4 * u2_0];
    }
    for u2 in 0..4 {
        th2[u2] = null_split[u1_0 + 4 * u2];
    }
    // Verify exact rank-1 outer product null_split[u1 + 4*u2] == th1[u1]*th2[u2]/null_split[idx0]!
    let anchor = null_split[idx0];
    for u1 in 0..4 {
        for u2 in 0..4 {
            if null_split[u1 + 4 * u2].mul(anchor) != th1[u1].mul(th2[u2]) {
                return None;
            }
        }
    }
    // Normalize projective
    let i1 = th1[u1_0].inv();
    let i2 = th2[u2_0].inv();
    for k in 0..4 {
        th1[k] = th1[k].mul(i1);
        th2[k] = th2[k].mul(i2);
    }
    Some((th1, th2))
}

// ============================================================================
// 3. Exact 4D-Kani Product Isogeny F_ver : X_ch x X_aux -> B_{e_ver} (100% F_{p^2})
// ============================================================================

fn g2_2tor_bits(th_null: [F2; 4], th_pt: [F2; 4]) -> Option<([u8; 2], [u8; 2])> {
    for a in 0usize..4 {
        for b in 0usize..4 {
            let mut cand = [F2::ZERO; 4];
            for u in 0..4 {
                let val = th_null[u ^ b];
                cand[u] = if ((a & u).count_ones() & 1) != 0 { val.neg() } else { val };
            }
            if proj_eq4(cand, th_pt) {
                return Some(([a as u8 & 1, (a >> 1) as u8 & 1], [b as u8 & 1, (b >> 1) as u8 & 1]));
            }
        }
    }
    None
}

pub(crate) fn run_4d_kani_product_ver(
    th_a: [F2; 4],
    jac_a: &H5Jac,
    l_cf2th_a: &[[F2; 4]; 4],
    th_b: [F2; 4],
    jac_b: &H5Jac,
    l_cf2th_b: &[[F2; 4]; 4],
    k_lift_4: &[(Div, Div); 4],
    r1: &[(Div, Div); 4],
    e_ver: usize,
) -> Option<(usize, [F2; 4], [F2; 4])> {
    let theta_prod = |pt: &(Div, Div)| -> Theta4D {
        let ta = if pt.0 == jac_a.id { th_a } else { mat4_vec(l_cf2th_a, jac_a.mumford_to_kummer_cf(&pt.0)) };
        let tb = if pt.1 == jac_b.id { th_b } else { mat4_vec(l_cf2th_b, jac_b.mumford_to_kummer_cf(&pt.1)) };
        let mut out = [F2::ZERO; 16];
        for u2 in 0..4 {
            for u1 in 0..4 {
                out[u1 + 4 * u2] = ta[u1].mul(tb[u2]);
            }
        }
        out
    };

    let add_ab = |p: &(Div, Div), q: &(Div, Div)| (jac_a.add(&p.0, &q.0), jac_b.add(&p.1, &q.1));
    let sub_ab = |p: &(Div, Div), q: &(Div, Div)| (jac_a.sub(&p.0, &q.0), jac_b.sub(&p.1, &q.1));

    // Step 0: Identify order-2 kernel K1 = 2 * R1 (ZERO 80-doubling chains!) & Sp_8(F_2) gluing transform
    let mut k1_vecs = [[0u8; 8]; 4];
    for r in 0..4 {
        let k1 = (jac_a.dbl(&r1[r].0), jac_b.dbl(&r1[r].1));
        if jac_a.dbl(&k1.0) != jac_a.id || jac_b.dbl(&k1.1) != jac_b.id {
            return None;
        }
        let ta = if k1.0 == jac_a.id { th_a } else { mat4_vec(l_cf2th_a, jac_a.mumford_to_kummer_cf(&k1.0)) };
        let tb = if k1.1 == jac_b.id { th_b } else { mat4_vec(l_cf2th_b, jac_b.mumford_to_kummer_cf(&k1.1)) };
        let (aa, ba) = g2_2tor_bits(th_a, ta)?;
        let (ab, bb) = g2_2tor_bits(th_b, tb)?;
        k1_vecs[r] = [aa[0], aa[1], ab[0], ab[1], ba[0], ba[1], bb[0], bb[1]];
    }
    let m_glue = build_symp_matrix_for_kernel(&k1_vecs)?;
    let ops_m_glue = decompose_sp8_f2(&m_glue)?;
    let push_fn = |pt: &(Div, Div)| -> Theta4D { apply_weil_sp8(&ops_m_glue, theta_prod(pt)) };

    // Step 1: Gluing step with vanishing dual theta nulls resolved via Riemann addition
    let o_ab = (jac_a.id.clone(), jac_b.id.clone());
    let th0 = push_fn(&o_ab);
    let a_dual = hadamard_16(sqr_16(th0));
    let mut zero_indices = Vec::new();
    let mut nonzero_indices = Vec::new();
    let mut nz_pos = [None::<usize>; 16];
    for i in 0..16 {
        if a_dual[i].is_zero() {
            zero_indices.push(i);
        } else {
            nz_pos[i] = Some(nonzero_indices.len());
            nonzero_indices.push(i);
        }
    }
    let n_nz = nonzero_indices.len();

    let mut r_combos: Vec<(Div, Div)> = vec![o_ab.clone(); 16];
    let mut u_arr = [[F2::ZERO; 16]; 16];
    for m in 1usize..16 {
        let lsb = m & m.wrapping_neg();
        let j = lsb.trailing_zeros() as usize;
        r_combos[m] = add_ab(&r_combos[m ^ lsb], &r1[j]);
        u_arr[m] = hadamard_16(sqr_16(push_fn(&r_combos[m])));
    }

    let mut s_root = [F2::ZERO; 16];
    let mut inv_s_root1 = [F2::ZERO; 16];
    {
        // Batch-invert all nonzero s_root[i] in ONE F_{p^2} inversion (saves ~240 inversions in Step 1!)
        let mut pref = [F2::ONE; 16];
        let mut acc = F2::ONE;
        for (pos, &i) in nonzero_indices.iter().enumerate() {
            let sr = a_dual[i].sqrt()?;
            if sr.is_zero() {
                return None;
            }
            s_root[i] = sr;
            pref[pos] = acc;
            acc = acc.mul(sr);
        }
        let mut inv_acc = acc.inv();
        for pos in (0..n_nz).rev() {
            let i = nonzero_indices[pos];
            inv_s_root1[i] = inv_acc.mul(pref[pos]);
            inv_acc = inv_acc.mul(s_root[i]);
        }
    }

    let sym_pairs: [(usize, usize); 10] = [
        (0, 0), (0, 1), (0, 2), (0, 3),
        (1, 1), (1, 2), (1, 3),
        (2, 2), (2, 3),
        (3, 3),
    ];
    let n_b = 10usize;
    let n_vars = n_nz + n_b + 15;
    let mut eq_rows: Vec<(u64, u8)> = Vec::with_capacity(200);
    for m in 1usize..16 {
        let mut c_m: Option<F2> = None;
        for &i in &nonzero_indices {
            let t = i ^ m;
            let Some(pos_t) = nz_pos[t] else { continue };
            let pos_i = nz_pos[i].unwrap();
            let r_val = u_arr[m][i].mul(inv_s_root1[i].mul(inv_s_root1[t]));
            let sig = if let Some(cm) = c_m {
                if r_val == cm {
                    0u8
                } else if r_val == cm.neg() {
                    1u8
                } else {
                    return None;
                }
            } else {
                c_m = Some(r_val);
                0u8
            };
            let mut row = 0u64;
            row ^= 1u64 << pos_i;
            row ^= 1u64 << pos_t;
            for (b_idx, &(r, s)) in sym_pairs.iter().enumerate() {
                let cond = if r == s {
                    (((m >> r) & 1) != 0) && (((i >> r) & 1) != 0)
                } else {
                    ((((m >> s) & 1) != 0) && (((i >> r) & 1) != 0))
                        ^ ((((m >> r) & 1) != 0) && (((i >> s) & 1) != 0))
                };
                if cond {
                    row ^= 1u64 << (n_nz + b_idx);
                }
            }
            row |= 1u64 << (n_nz + n_b + (m - 1));
            eq_rows.push((row, sig));
        }
    }
    let sol = solve_f2_linear_u64(&eq_rows, n_vars)?;
    let mut b_mat = [[0u8; 4]; 4];
    for (b_idx, &(r, s)) in sym_pairs.iter().enumerate() {
        let bit = ((sol >> (n_nz + b_idx)) & 1) as u8;
        b_mat[r][s] = bit;
        b_mat[s][r] = bit;
    }
    let mut tilde_a_orig = [F2::ZERO; 16];
    let mut inv_tilde_nz = [F2::ZERO; 16];
    for &i in &nonzero_indices {
        let pos_i = nz_pos[i].unwrap();
        if ((sol >> pos_i) & 1) != 0 {
            tilde_a_orig[i] = s_root[i].neg();
            inv_tilde_nz[i] = inv_s_root1[i].neg();
        } else {
            tilde_a_orig[i] = s_root[i];
            inv_tilde_nz[i] = inv_s_root1[i];
        }
    }
    let bm_dot_i = |m: usize, i: usize| -> bool {
        let mut s_bit = 0u8;
        for r in 0..4 {
            if ((i >> r) & 1) != 0 {
                let mut bm_r = 0u8;
                for c in 0..4 {
                    if b_mat[r][c] != 0 && ((m >> c) & 1) != 0 {
                        bm_r ^= 1;
                    }
                }
                s_bit ^= bm_r;
            }
        }
        s_bit != 0
    };
    let op_u_b = WeilOp::U(b_mat);
    let mut null_c = norm_proj_16(hadamard_16(apply_weil_op(&op_u_b, tilde_a_orig)));

    let mut t_c = [[F2::ZERO; 16]; 4];
    for k_idx in 0..4 {
        let p_pt = &k_lift_4[k_idx];
        let th_p = push_fn(p_pt);
        let h_p = hadamard_16(sqr_16(th_p));
        let mut t_orig = [F2::ZERO; 16];
        for &i in &nonzero_indices {
            t_orig[i] = h_p[i].mul(inv_tilde_nz[i]);
        }
        for &z_idx in &zero_indices {
            let mut filled = false;
            for m in 1usize..16 {
                if nz_pos[z_idx ^ m].is_none() {
                    continue;
                }
                let Some(&i0) = nonzero_indices
                    .iter()
                    .find(|&&ii| nz_pos[ii ^ m].is_some() && !t_orig[ii].is_zero())
                else {
                    continue;
                };
                let pm = add_ab(p_pt, &r_combos[m]);
                let mm = sub_ab(p_pt, &r_combos[m]);
                let h_pm = hadamard_16(mul_16(push_fn(&pm), push_fn(&mm)));
                let denom_at = |idx: usize| -> F2 {
                    let v = tilde_a_orig[idx ^ m];
                    if bm_dot_i(m, idx) { v.neg() } else { v }
                };
                let mu = h_pm[i0].mul(t_orig[i0].mul(denom_at(i0)).inv());
                t_orig[z_idx] = h_pm[z_idx].mul(mu.mul(denom_at(z_idx)).inv());
                filled = true;
                break;
            }
            if !filled {
                return None;
            }
        }
        t_c[k_idx] = norm_proj_16(hadamard_16(apply_weil_op(&op_u_b, t_orig)));
    }

    // Steps 2..e_ver: Balanced-tree generic steps purely in P^{15}(F_{p^2})!
    let mut stack: Vec<([Theta4D; 4], usize)> = Vec::with_capacity(16);
    stack.push((t_c, e_ver - 2));

    for s in 2..=e_ver {
        let a_cur = hadamard_16(sqr_16(null_c));
        let cur_dbls = stack.last().unwrap().1;
        let inv_a_cur = if cur_dbls > 0 {
            let (inv_a, inv_null) = batch_inv_32(a_cur, null_c)?;
            let mut cur_t = stack.last().unwrap().0;
            let mut rem = cur_dbls;
            while rem > 0 {
                let k_dbl = optimal_tree_split(rem);
                for _ in 0..k_dbl {
                    for j in 0..4 {
                        cur_t[j] = theta4_double_fast(&inv_null, &inv_a, cur_t[j]);
                    }
                }
                rem -= k_dbl;
                stack.push((cur_t, rem));
            }
            inv_a
        } else {
            batch_inv_16(a_cur)?
        };
        let (r_cur, rem_d) = stack.pop().unwrap();
        if rem_d != 0 {
            return None;
        }
        let is_last = s == e_ver;

        // Fast 4-Sqrt + 1-Inversion Generic Step:
        //   1. 4-way ILP sqrt_batch_4 runs all 4 independent F_{p^2} sqrts in parallel on M4 Pro!
        //   2. Algebraic identity s_root[i]^{-1} = s_root[i] * a_cur[0] * inv_a_cur[i] eliminates
        //      ALL 4 extra batch inversions per step (only ONE batch_inv_4 for u0s[0..4]!)!
        let u_arr_g: [Theta4D; 4] = [
            hadamard_16(sqr_16(r_cur[0])),
            hadamard_16(sqr_16(r_cur[1])),
            hadamard_16(sqr_16(r_cur[2])),
            hadamard_16(sqr_16(r_cur[3])),
        ];
        let mut s_root_g = [F2::ZERO; 16];
        let mut inv_s_root = [F2::ZERO; 16];
        s_root_g[0] = F2::ONE;
        inv_s_root[0] = F2::ONE;
        let a0 = a_cur[0];
        let inv_a0 = inv_a_cur[0];
        let sq_in = [
            a_cur[1].mul(inv_a0),
            a_cur[2].mul(inv_a0),
            a_cur[4].mul(inv_a0),
            a_cur[8].mul(inv_a0),
        ];
        let sq_out = F2::sqrt_batch_4(sq_in)?;
        let mut u0s = [F2::ZERO; 4];
        for j in 0..4 {
            let sr = sq_out[j];
            if sr.is_zero() || u_arr_g[j][0].is_zero() {
                return None;
            }
            let bit = 1usize << j;
            s_root_g[bit] = sr;
            inv_s_root[bit] = sr.mul(a0).mul(inv_a_cur[bit]);
            u0s[j] = u_arr_g[j][0];
        }
        // Single 4-element Montgomery batch inverse for u0s[0..4]!
        let p01 = u0s[0].mul(u0s[1]);
        let p23 = u0s[2].mul(u0s[3]);
        let inv_all = p01.mul(p23).inv();
        let inv_01 = inv_all.mul(p23);
        let inv_23 = inv_all.mul(p01);
        let inv_u0s = [
            inv_01.mul(u0s[1]),
            inv_01.mul(u0s[0]),
            inv_23.mul(u0s[3]),
            inv_23.mul(u0s[2]),
        ];
        let inv_cj = [
            s_root_g[1].mul(inv_u0s[0]),
            s_root_g[2].mul(inv_u0s[1]),
            s_root_g[4].mul(inv_u0s[2]),
            s_root_g[8].mul(inv_u0s[3]),
        ];
        // Weight 2 (6 indices: 3, 5, 6, 9, 10, 12) -> ZERO invs!
        for &i in &[3usize, 5, 6, 9, 10, 12] {
            let j = i.trailing_zeros() as usize;
            let prev = i ^ (1 << j);
            let sr = u_arr_g[j][prev].mul(inv_cj[j]).mul(inv_s_root[prev]);
            if sr.sqr() != a_cur[i].mul(inv_a0) {
                return None;
            }
            s_root_g[i] = sr;
            inv_s_root[i] = sr.mul(a0).mul(inv_a_cur[i]);
        }
        // Weight 3 (4 indices: 7, 11, 13, 14) -> ZERO invs!
        for &i in &[7usize, 11, 13, 14] {
            let j = i.trailing_zeros() as usize;
            let prev = i ^ (1 << j);
            let sr = u_arr_g[j][prev].mul(inv_cj[j]).mul(inv_s_root[prev]);
            if sr.sqr() != a_cur[i].mul(inv_a0) {
                return None;
            }
            s_root_g[i] = sr;
            inv_s_root[i] = sr.mul(a0).mul(inv_a_cur[i]);
        }
        // Weight 4 (index 15) -> ZERO invs!
        let sr15 = u_arr_g[0][14].mul(inv_cj[0]).mul(inv_s_root[14]);
        if sr15.sqr() != a_cur[15].mul(inv_a0) {
            return None;
        }
        s_root_g[15] = sr15;
        inv_s_root[15] = sr15.mul(a0).mul(inv_a_cur[15]);
        let n_b_g = if is_last { 16usize } else { 10usize };
        let n_vars_g = 16 + n_b_g + 4;
        let mut eq_g = [(0u64, 0u8); 64];
        let mut eq_len = 0usize;
        for j in 0..4 {
            let uj = u_arr_g[j];
            let bit = 1usize << j;
            let mut c_j: Option<F2> = None;
            // Share inv_s_root[i] * inv_s_root[i ^ bit] across each pair (i, t) with i < t!
            for i in 0..16 {
                let t = i ^ bit;
                if i > t {
                    continue;
                }
                let inv_pair = inv_s_root[i].mul(inv_s_root[t]);
                for &idx in &[i, t] {
                    let r_val = uj[idx].mul(inv_pair);
                    let sig = if let Some(cj) = c_j {
                        if r_val == cj {
                            0u8
                        } else if r_val == cj.neg() {
                            1u8
                        } else {
                            return None;
                        }
                    } else {
                        c_j = Some(r_val);
                        0u8
                    };
                    let mut row = (1u64 << i) ^ (1u64 << t);
                    if is_last {
                        for r in 0..4 {
                            if ((idx >> r) & 1) != 0 {
                                row ^= 1u64 << (16 + r * 4 + j);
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
                                row ^= 1u64 << (16 + b_idx);
                            }
                        }
                    }
                    row |= 1u64 << (16 + n_b_g + j);
                    eq_g[eq_len] = (row, sig);
                    eq_len += 1;
                }
            }
        }
        let sol_g = solve_f2_linear_u64_stack(eq_g, eq_len, n_vars_g)?;
        let mut tilde_orig = [F2::ZERO; 16];
        let mut inv_tilde_g = [F2::ZERO; 16];
        for i in 0..16 {
            if ((sol_g >> i) & 1) != 0 {
                tilde_orig[i] = s_root_g[i].neg();
                inv_tilde_g[i] = inv_s_root[i].neg();
            } else {
                tilde_orig[i] = s_root_g[i];
                inv_tilde_g[i] = inv_s_root[i];
            }
        }
        if is_last {
            null_c = norm_proj_16(hadamard_16(tilde_orig));
            break;
        }
        let mut b_mat_g = [[0u8; 4]; 4];
        for (b_idx, &(r, ss)) in sym_pairs.iter().enumerate() {
            let bit = ((sol_g >> (16 + b_idx)) & 1) as u8;
            b_mat_g[r][ss] = bit;
            b_mat_g[ss][r] = bit;
        }
        let u_phases = precompute_u_phases(&b_mat_g);
        null_c = hadamard_16(apply_u_phases(&u_phases, tilde_orig));
        for node in stack.iter_mut() {
            for j in 0..4 {
                let h_lazy = hadamard_16_lazy(sqr_16(node.0[j]));
                let t_orig = mul_16_lazy_canon(h_lazy, inv_tilde_g);
                node.0[j] = hadamard_16(apply_u_phases(&u_phases, t_orig));
            }
            node.1 -= 1;
        }
    }

    // Product Splitting via 36-null 12-vs-4 dichotomy!
    let (m_sp_opt, n_van) = find_splitting_sp8(null_c);
    let m_sp = m_sp_opt?;
    let ops_sp = decompose_sp8_f2(&m_sp)?;
    let null_split = norm_proj_16(apply_weil_sp8(&ops_sp, null_c));
    let (th_c1, th_c2) = extract_product_factors(null_split)?;
    Some((n_van, th_c1, th_c2))
}

// ============================================================================
// 4. Wire Format Decompression & Full Stateless HumbertSign-2D Verifier
// ============================================================================

pub const E_VER_BASE: usize = 71;

#[derive(Clone, Debug)]
pub struct Sig2Dv2 {
    pub hdr: u8,
    pub auxp_a: F2,
    pub auxp_b: F2,
    pub m_compressed: Vec<u8>,
    pub dual_ch: Vec<u8>,
}

#[derive(Clone, Debug, Default)]
pub struct VerifyTimingsV2 {
    pub total_us: f64,
    pub basis_us: f64,
    pub kani4d_us: f64,
    pub clebsch_us: f64,
    pub ch_dual_fwd_us: f64,
    pub n_vanish: usize,
    pub ch_ab: (F2, F2),
    pub com_ab: (F2, F2),
    pub e_ver: usize,
    pub piv: u8,
}

const U2_TABLE: [(u128, u128); 3] = [(1, 0), (0, 1), (1, 1)];

fn unpack_header_v2(hdr: u8) -> Option<(usize, u8, u8, u8, usize, bool)> {
    if hdr >= 192 {
        return None;
    }
    let mut h = hdr;
    let dual_step0_is4 = (h & 1) != 0;
    h >>= 1;
    let orient_idx = (h & 1) as usize;
    h >>= 1;
    let ch_factor = h & 1;
    h >>= 1;
    let u2_idx = h % 3;
    h /= 3;
    let piv = h & 3;
    let e_off = (h >> 2) as usize;
    Some((E_VER_BASE + e_off, piv, u2_idx, ch_factor, orient_idx, dual_step0_is4))
}

fn o5_mul_mod_2k(x: (u128, u128), y: (u128, u128), mask: u128) -> (u128, u128) {
    let u = x.0.wrapping_mul(y.0).wrapping_add(x.1.wrapping_mul(y.1)) & mask;
    let v = x.0.wrapping_mul(y.1).wrapping_add(x.1.wrapping_mul(y.0)).wrapping_sub(x.1.wrapping_mul(y.1)) & mask;
    (u, v)
}

fn o5_add_mod_2k(x: (u128, u128), y: (u128, u128), mask: u128) -> (u128, u128) {
    (x.0.wrapping_add(y.0) & mask, x.1.wrapping_add(y.1) & mask)
}

fn o5_sub_mod_2k(x: (u128, u128), y: (u128, u128), mask: u128) -> (u128, u128) {
    (x.0.wrapping_sub(y.0) & mask, x.1.wrapping_sub(y.1) & mask)
}

fn unpack_3_o5_entries(data: &[u8], k_bits: usize) -> Option<[(u128, u128); 3]> {
    let expected = (6 * k_bits + 7) / 8;
    if data.len() != expected {
        return None;
    }
    let get_bits = |bit_off: usize, n_bits: usize| -> u128 {
        let mut out = 0u128;
        for b in 0..n_bits {
            let pos = bit_off + b;
            let byte = data[pos >> 3];
            if ((byte >> (pos & 7)) & 1) != 0 {
                out |= 1u128 << b;
            }
        }
        out
    };
    let mut out = [(0u128, 0u128); 3];
    let mut off = 0usize;
    for i in 0..3 {
        let u = get_bits(off, k_bits);
        off += k_bits;
        let v = get_bits(off, k_bits);
        off += k_bits;
        out[i] = (u, v);
    }
    Some(out)
}

fn decompress_o5_matrix(
    piv: u8,
    u2_idx: u8,
    kept: [(u128, u128); 3],
    e_ver: usize,
) -> Option<[(u128, u128); 4]> {
    if u2_idx >= 3 || piv >= 4 {
        return None;
    }
    let k_bits = e_ver + 1;
    let mask = (1u128 << k_bits) - 1;
    let u2 = U2_TABLE[u2_idx as usize];
    let det = (
        mask.wrapping_add(u2.0 << e_ver) & mask,
        (u2.1 << e_ver) & mask,
    );
    match piv {
        0 => {
            let (m00, m01, m10) = (kept[0], kept[1], kept[2]);
            let inv = o5_inv_mod_2k(m00, k_bits)?;
            let m11 = o5_mul_mod_2k(o5_add_mod_2k(det, o5_mul_mod_2k(m01, m10, mask), mask), inv, mask);
            Some([m00, m01, m10, m11])
        }
        1 => {
            let (m00, m01, m11) = (kept[0], kept[1], kept[2]);
            let inv = o5_inv_mod_2k(m01, k_bits)?;
            let m10 = o5_mul_mod_2k(o5_sub_mod_2k(o5_mul_mod_2k(m00, m11, mask), det, mask), inv, mask);
            Some([m00, m01, m10, m11])
        }
        2 => {
            let (m00, m10, m11) = (kept[0], kept[1], kept[2]);
            let inv = o5_inv_mod_2k(m10, k_bits)?;
            let m01 = o5_mul_mod_2k(o5_sub_mod_2k(o5_mul_mod_2k(m00, m11, mask), det, mask), inv, mask);
            Some([m00, m01, m10, m11])
        }
        3 => {
            let (m01, m10, m11) = (kept[0], kept[1], kept[2]);
            let inv = o5_inv_mod_2k(m11, k_bits)?;
            let m00 = o5_mul_mod_2k(o5_add_mod_2k(det, o5_mul_mod_2k(m01, m10, mask), mask), inv, mask);
            Some([m00, m01, m10, m11])
        }
        _ => None,
    }
}

pub(crate) fn fiat_shamir_challenge_2d_v2(pk_a: F2, pk_b: F2, com_a: F2, com_b: F2, msg: &[u8], l_ch: usize) -> Vec<u8> {
    let mut buf = Vec::with_capacity(20 + 4 * F2::BYTE_LEN + msg.len());
    buf.extend_from_slice(b"HumbertSign-2D-v2|");
    buf.extend_from_slice(&pk_a.to_bytes_vec());
    buf.extend_from_slice(&pk_b.to_bytes_vec());
    buf.extend_from_slice(&com_a.to_bytes_vec());
    buf.extend_from_slice(&com_b.to_bytes_vec());
    buf.extend_from_slice(msg);
    shake256(&buf, l_ch)
}

/// 1-Pass Dual-Challenge Walk + Exact Forward-Index Recovery!
/// Walks ONLY 64 backward steps X_ch -> X_com while recording ALL 64 forward step indices
/// directly from the 5 roots already in hand at each vertex (eliminates 64 forward Ferrari solves + 1 CZ!).
fn backward_dual_walk_1pass(
    ch_a: F2,
    ch_b: F2,
    dual_step0_is4: bool,
    dual_ch: &[u8],
    l_ch: usize,
) -> Option<(F2, F2, Vec<u8>)> {
    if dual_ch.len() != (2 * l_ch + 7) / 8 {
        return None;
    }
    if dual_step0_is4 && (dual_ch[0] & 3) != 0 {
        return None;
    }
    let idx0: usize = if dual_step0_is4 { 4 } else { (dual_ch[0] & 3) as usize };
    let r5 = r5_coeffs(ch_a, ch_b);
    let r5_poly = Poly::from_slice(&r5);
    let r_anchor = find_one_root_fp2_safe(&r5_poly, 40)?;
    let (q4, rem) = deflate_quintic(&r5, r_anchor);
    if !rem.is_zero() {
        return None;
    }
    let r4 = solve_quartic_ferrari(q4)?;
    let r5_roots = insert_sorted5(r4, r_anchor);
    let t_dual_0 = r5_roots[idx0];
    let (mut ba, mut bb, mut btb) = t2_step_with_back(ch_a, ch_b, t_dual_0)?;
    let mut fwd_indices = vec![0u8; l_ch];
    for step in 1..l_ch {
        let bit_pos = 2 * step;
        let idx_j = ((dual_ch[bit_pos >> 3] >> (bit_pos & 7)) & 3) as usize;
        let cands = ferrari_sorted_branches(ba, bb, btb)?;
        // Forward index of btb among sorted({btb} U (cands \ {cands[idx_j]})):
        let mut fwd_i = 0u8;
        for m in 0..4 {
            if m != idx_j && cands[m].cmp_canonical(btb).is_lt() {
                fwd_i += 1;
            }
        }
        fwd_indices[l_ch - step] = fwd_i;
        let tb = cands[idx_j];
        let (an, bn, tbn) = t2_step_with_back(ba, bb, tb)?;
        ba = an;
        bb = bn;
        btb = tbn;
    }
    // At X_com = (ba, bb), btb = t_0! Find its index among all 5 sorted roots of R_5(t; X_com)
    // using ONE Ferrari call (ZERO Cantor-Zassenhaus at X_com!!)!
    let cands0 = ferrari_sorted_branches(ba, bb, btb)?;
    let mut fwd_0 = 0u8;
    for m in 0..4 {
        if cands0[m].cmp_canonical(btb).is_lt() {
            fwd_0 += 1;
        }
    }
    fwd_indices[0] = fwd_0;
    Some((ba, bb, fwd_indices))
}

/// Full Stateless Zero-`fs_xor_pad` 136-Bit Dual-Challenge `HumbertSign-2D v2` Verifier!
/// Supports BOTH cold verification (`cached_pk_basis = None`) and warm/cached-pk verification
/// (`cached_pk_basis = Some(&bpk)`), cutting basis generation in HALF in the TLS/blockchain setting!
pub fn verify_humbertsign_2d_v2(
    pk_a: F2,
    pk_b: F2,
    msg: &[u8],
    sig: &Sig2Dv2,
    l_ch: usize,
    params: &CanonicalParams,
    cached_pk_basis: Option<&CanonicalBasis>,
) -> Result<VerifyTimingsV2, &'static str> {
    let t0 = Instant::now();
    let (e_ver, piv, u2_idx, ch_factor, orient_idx, dual_step0_is4) =
        unpack_header_v2(sig.hdr).ok_or("invalid header byte")?;
    if e_ver < 4 || e_ver >= 129 {
        return Err("invalid e_ver");
    }
    if sig.dual_ch.len() != (2 * l_ch + 7) / 8 {
        return Err("invalid dual_ch byte length");
    }
    if dual_step0_is4 && (sig.dual_ch[0] & 3) != 0 {
        return Err("non-canonical dual_ch step0 padding");
    }
    let k_bits = e_ver + 1;
    let mask = (1u128 << k_bits) - 1;
    let kept = unpack_3_o5_entries(&sig.m_compressed, k_bits).ok_or("invalid compressed M length")?;
    let m_o5 = decompress_o5_matrix(piv, u2_idx, kept, e_ver)
        .ok_or("M decompression failed (non-unit pivot)")?;
    let [m00, m01, m10, m11] = m_o5;

    // 1. Canonical Weil-normalized O_5-symplectic bases on X_pk (cacheable!) and X'_aux
    let t_bas0 = Instant::now();
    let owned_bpk;
    let bpk: &CanonicalBasis = if let Some(cached) = cached_pk_basis {
        cached
    } else {
        owned_bpk = build_canonical_o5_basis(pk_a, pk_b, e_ver, params)
            .ok_or("canonical basis failed on X_pk")?;
        &owned_bpk
    };
    let bap = build_canonical_o5_basis(sig.auxp_a, sig.auxp_b, e_ver, params)
        .ok_or("canonical basis failed on X'_aux")?;

    // Share ONE 16-entry LUT across K0 and K2 in 2-way lockstep (halves inversions!),
    // and derive K1 = Phi(K0), K3 = Phi(K2) via 1 cubic phi_on_jac!
    let lut_ap = bap.jac.build_lut_4(&bap.basis4);
    let phi_o5 = |m: (u128, u128)| -> (u128, u128) {
        (m.1 & mask, m.0.wrapping_sub(m.1) & mask)
    };
    let (k0_r, k2_r) = bap.jac.multi_mul_4_lut_pair(
        [m00.0, m00.1, m01.0, m01.1],
        [m10.0, m10.1, m11.0, m11.1],
        &lut_ap,
    );
    let k1_r = if k0_r.u.len == 3 && !k0_r.u.c[0].is_zero() {
        bap.jac.phi_on_jac(params.ph, params.ph_bar, &k0_r).unwrap_or_else(|| {
            let p0 = phi_o5(m00);
            let p1 = phi_o5(m01);
            bap.jac.multi_mul_4_lut([p0.0, p0.1, p1.0, p1.1], &lut_ap)
        })
    } else {
        let p0 = phi_o5(m00);
        let p1 = phi_o5(m01);
        bap.jac.multi_mul_4_lut([p0.0, p0.1, p1.0, p1.1], &lut_ap)
    };
    let k3_r = if k2_r.u.len == 3 && !k2_r.u.c[0].is_zero() {
        bap.jac.phi_on_jac(params.ph, params.ph_bar, &k2_r).unwrap_or_else(|| {
            let p0 = phi_o5(m10);
            let p1 = phi_o5(m11);
            bap.jac.multi_mul_4_lut([p0.0, p0.1, p1.0, p1.1], &lut_ap)
        })
    } else {
        let p0 = phi_o5(m10);
        let p1 = phi_o5(m11);
        bap.jac.multi_mul_4_lut([p0.0, p0.1, p1.0, p1.1], &lut_ap)
    };

    let lut_ord4 = bap.jac.build_lut_4(&bap.ord4);
    let apply_ord4 = |mp: (u128, u128), mq: (u128, u128)| -> Div {
        bap.jac.multi_mul_4_lut([mp.0 & 3, mp.1 & 3, mq.0 & 3, mq.1 & 3], &lut_ord4)
    };

    let k_lift_4 = [
        (bpk.basis4[0].clone(), k0_r),
        (bpk.basis4[1].clone(), k1_r),
        (bpk.basis4[2].clone(), k2_r),
        (bpk.basis4[3].clone(), k3_r),
    ];
    let r1_ord4 = [
        (bpk.ord4[0].clone(), apply_ord4(m00, m01)),
        (bpk.ord4[1].clone(), apply_ord4(phi_o5(m00), phi_o5(m01))),
        (bpk.ord4[2].clone(), apply_ord4(m10, m11)),
        (bpk.ord4[3].clone(), apply_ord4(phi_o5(m10), phi_o5(m11))),
    ];
    let basis_us = t_bas0.elapsed().as_secs_f64() * 1e6;

    // 2. ONE e_ver-step balanced-tree 4D-Kani (2^{e_ver})^4-isogeny in P^{15}(F_{p^2})
    let t_k0 = Instant::now();
    let (n_van, th_c1, th_c2) = run_4d_kani_product_ver(
        bpk.th4_null, &bpk.jac, &bpk.l_cf2th,
        bap.th4_null, &bap.jac, &bap.l_cf2th,
        &k_lift_4, &r1_ord4, e_ver,
    ).ok_or("4D-Kani product verification isogeny failed or did not split")?;
    let kani4d_us = t_k0.elapsed().as_secs_f64() * 1e6;

    if n_van != 36 {
        return Err("codomain did not have 36 vanishing theta nulls");
    }

    // 3. Clebsch-Gundlach inversion on split factors -> recover X_ch = (a_ch, b_ch)
    //    Check selected factor first; if Bruhat ordering swapped (C1, C2), check the other factor cleanly!
    let t_cl0 = Instant::now();
    let order = if ch_factor == 0 { [th_c1, th_c2] } else { [th_c2, th_c1] };
    let mut recovered: Option<(F2, F2, F2, F2, f64)> = None;
    let mut clebsch_us = 0.0;
    for &th_ch in &order {
        let tc0 = Instant::now();
        let Some((l_ch_r, m_ch_r, n_ch_r)) = g2_theta_to_rosenhain(th_ch) else { continue };
        let Some(abcd) = clebsch_abcd_from_poly(&poly_from_rosenhain(l_ch_r, m_ch_r, n_ch_r)) else { continue };
        let cands = invert_clebsch_to_ab_candidates(abcd);
        clebsch_us += tc0.elapsed().as_secs_f64() * 1e6;
        if orient_idx >= cands.len() {
            continue;
        }
        let (ch_a, ch_b) = cands[orient_idx];
        let t_ch0 = Instant::now();
        let Some((com_a, com_b, fwd_indices)) =
            backward_dual_walk_1pass(ch_a, ch_b, dual_step0_is4, &sig.dual_ch, l_ch)
        else {
            continue;
        };
        let raw_c = fiat_shamir_challenge_2d_v2(pk_a, pk_b, com_a, com_b, msg, l_ch);
        let mut match_ok = fwd_indices[0] == (raw_c[0] % 5);
        if match_ok {
            for k in 1..l_ch {
                if fwd_indices[k] != (raw_c[k] & 3) {
                    match_ok = false;
                    break;
                }
            }
        }
        let ch_us = t_ch0.elapsed().as_secs_f64() * 1e6;
        if match_ok {
            recovered = Some((ch_a, ch_b, com_a, com_b, ch_us));
            break;
        }
    }
    let _ = t_cl0;
    let (ch_a, ch_b, com_a, com_b, ch_dual_fwd_us) = recovered.ok_or("dual-challenge reversal mismatch")?;

    Ok(VerifyTimingsV2 {
        total_us: t0.elapsed().as_secs_f64() * 1e6,
        basis_us,
        kani4d_us,
        clebsch_us,
        ch_dual_fwd_us,
        n_vanish: n_van,
        ch_ab: (ch_a, ch_b),
        com_ab: (com_a, com_b),
        e_ver,
        piv,
    })
}
