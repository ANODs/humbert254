//! Track Z9 Fast Safe-Rust Tier-3 Decompressor (`#![forbid(unsafe_code)]`, 0 external crates).
//!
//! Uses our exact-Z `133 x 197` ODD `cap <= 7` formulation (`132` deg-13 equations + `1`
//! C_3-invariant deg-14 equation `P_14^{(u_4^7)}` with `max|c| = 30`, ZERO Stage-1!):
//!   - Stage 1: Lazy integer-scaled evaluation of `133 x 197` from `(c_1, c_2, c_3)`
//!   - Stage 2: Cache-transposed Blocked LU (`BLOCK = 32` with 2-way/4-way register tiling)
//!              + optional 2-level Strassen `64 x 64` Schur complement (`~1.19M` exact Fp2 muls
//!              vs `1.37M` schoolbook LU and `15.77M` Track Z7!)
//!   - Stage 3: Unit-column-aware Krylov minimal polynomial `f_64(X)`
//!   - Stage 4: Lazy-reduced 2-level Karatsuba + Barrett deg-64 Frobenius `X^(p^2) mod f_64` + GCD + CZ
//!   - Stage 5: Fast Blocked-LU left eigenvector -> direct `[u_4 : u_5 : u_6 : u_7]` + 1 sqrt + `check_full10`.

use std::cmp::Ordering;
use std::time::Instant;

use libh7::field::{FieldExt2, Fp2Mont, PrimeSpec};
use libh7::theta_h7::check_full10;

use crate::poly64::poly_roots_fp2_deg64;
use crate::wide_fp2::{mac_u64_limbs, reduce_n1_limbs, PreFp2, WideFp2Acc};

const RAW_TABLE_BYTES: &[u8] = include_bytes!("../../output/z9_133x197_table.bin");

#[derive(Clone)]
pub struct SparseColTerms {
    pub col: u16,
    pub terms: Vec<(u16, i32)>,
}

#[derive(Clone)]
pub struct Z9Table {
    pub fmons: Vec<[u8; 3]>,
    pub mx_targets: [u16; 64],
    /// Rows `0..132` are `I_13` (cols in `0..196`); row `132` is `P_14` (cols in `0..=196`, where `196 = u_4^7`).
    pub rows: Vec<Vec<SparseColTerms>>,
}

impl Z9Table {
    pub fn load_embedded() -> Self {
        let b = RAW_TABLE_BYTES;
        let mut pos = 0usize;
        let read_u16 = |p: &mut usize| -> u16 {
            let v = u16::from_le_bytes([b[*p], b[*p + 1]]);
            *p += 2;
            v
        };
        let read_i32 = |p: &mut usize| -> i32 {
            let v = i32::from_le_bytes([b[*p], b[*p + 1], b[*p + 2], b[*p + 3]]);
            *p += 4;
            v
        };
        let n_fmons = read_u16(&mut pos) as usize;
        let n_rows13 = read_u16(&mut pos) as usize;
        let n_cols196 = read_u16(&mut pos) as usize;
        assert_eq!(n_rows13, 132);
        assert_eq!(n_cols196, 196);

        let mut fmons = Vec::with_capacity(n_fmons);
        for _ in 0..n_fmons {
            fmons.push([b[pos], b[pos + 1], b[pos + 2]]);
            pos += 3;
        }
        let mut mx_targets = [0u16; 64];
        for t in mx_targets.iter_mut() {
            *t = read_u16(&mut pos);
        }
        let mut rows = Vec::with_capacity(133);
        for _ in 0..133 {
            let n_cols = read_u16(&mut pos) as usize;
            let mut rcols = Vec::with_capacity(n_cols);
            for _ in 0..n_cols {
                let col = read_u16(&mut pos);
                let n_terms = read_u16(&mut pos) as usize;
                let mut terms = Vec::with_capacity(n_terms);
                for _ in 0..n_terms {
                    let fmi = read_u16(&mut pos);
                    let cf = read_i32(&mut pos);
                    terms.push((fmi, cf));
                }
                rcols.push(SparseColTerms { col, terms });
            }
            rows.push(rcols);
        }
        assert_eq!(pos, b.len(), "Trailing bytes in z9_133x197_table.bin");
        Self { fmons, mx_targets, rows }
    }
}

#[derive(Debug, Clone, Default)]
pub struct DecompTimings {
    pub ms_build: f64,
    pub ms_elim: f64,
    pub ms_krylov: f64,
    pub ms_roots: f64,
    pub ms_recover: f64,
    pub ms_total: f64,
    pub n_rat_roots: usize,
    pub n_valid_h7: usize,
    pub elim_fp2_muls: u64,
    pub elim_fp2_invs: u64,
}

fn build_system<S: PrimeSpec<N>, const N: usize>(
    table: &Z9Table,
    coords3: [Fp2Mont<S, N>; 3],
) -> (Vec<Fp2Mont<S, N>>, Fp2Mont<S, N>) {
    type F<S, const N: usize> = Fp2Mont<S, N>;
    let mut pws = [[F::<S, N>::ONE; 14]; 3];
    for k in 0..3 {
        for e in 1..14 {
            pws[k][e] = pws[k][e - 1].mul(coords3[k]);
        }
    }
    let mut fm_vals = Vec::with_capacity(table.fmons.len());
    for &[a, b, c] in &table.fmons {
        let v = pws[0][a as usize].mul(pws[1][b as usize]).mul(pws[2][c as usize]);
        fm_vals.push(v);
    }

    let mut mat = vec![F::<S, N>::ZERO; 133 * 196];
    let mut c47 = F::<S, N>::ZERO;

    for (r_idx, rcols) in table.rows.iter().enumerate() {
        let row_off = r_idx * 196;
        for sc in rcols {
            let mut pos_re = [0u64; 5];
            let mut neg_re = [0u64; 5];
            let mut pos_im = [0u64; 5];
            let mut neg_im = [0u64; 5];
            for &(fmi, cf) in &sc.terms {
                let v = fm_vals[fmi as usize];
                if cf > 0 {
                    let s = cf as u64;
                    mac_u64_limbs::<N>(&mut pos_re, &v.re.v, s);
                    mac_u64_limbs::<N>(&mut pos_im, &v.im.v, s);
                } else {
                    let s = (-cf) as u64;
                    mac_u64_limbs::<N>(&mut neg_re, &v.re.v, s);
                    mac_u64_limbs::<N>(&mut neg_im, &v.im.v, s);
                }
            }
            let val = F::<S, N>::new(
                reduce_n1_limbs::<S, N>(pos_re).sub(reduce_n1_limbs::<S, N>(neg_re)),
                reduce_n1_limbs::<S, N>(pos_im).sub(reduce_n1_limbs::<S, N>(neg_im)),
            );
            if sc.col == 196 {
                c47 = val;
            } else {
                mat[row_off + sc.col as usize] = val;
            }
        }
    }
    (mat, c47)
}

/// Register-tiled 2-row x 2-col lazy-reduced Karatsuba GEMM kernel:
/// `C[r][j] -= sum_{p=0..b} L[r][p] * U_T[j][p]` (exact `Fp2` mul count = `rem_rows * rem_cols * b`).
#[inline]
fn gemm_sub_tiled_rows<S: PrimeSpec<N>, const N: usize>(
    mat_chunk: &mut [Fp2Mont<S, N>],
    cols_stride: usize,
    k_end: usize,
    rem_cols: usize,
    b: usize,
    l_ref: &[PreFp2<S, N>],
    u_ref: &[PreFp2<S, N>],
    r_start: usize,
    r_cnt: usize,
) {
    let mut local_r = 0usize;
    while local_r + 1 < r_cnt {
        let (s0, s1) = mat_chunk[local_r * cols_stride..(local_r + 2) * cols_stride]
            .split_at_mut(cols_stride);
        let row0 = &mut s0[k_end..k_end + rem_cols];
        let row1 = &mut s1[k_end..k_end + rem_cols];
        let l0 = &l_ref[(r_start + local_r) * b..(r_start + local_r + 1) * b];
        let l1 = &l_ref[(r_start + local_r + 1) * b..(r_start + local_r + 2) * b];
        let mut j = 0usize;
        while j + 1 < rem_cols {
            let u0 = &u_ref[j * b..(j + 1) * b];
            let u1 = &u_ref[(j + 1) * b..(j + 2) * b];
            let mut a00 = WideFp2Acc::<N>::zero();
            let mut a01 = WideFp2Acc::<N>::zero();
            let mut a10 = WideFp2Acc::<N>::zero();
            let mut a11 = WideFp2Acc::<N>::zero();
            for p in 0..b {
                let lp0 = l0[p];
                let lp1 = l1[p];
                let up0 = u0[p];
                let up1 = u1[p];
                a00.mac_precomp(lp0.val, lp0.sum, up0.val, up0.sum);
                a01.mac_precomp(lp0.val, lp0.sum, up1.val, up1.sum);
                a10.mac_precomp(lp1.val, lp1.sum, up0.val, up0.sum);
                a11.mac_precomp(lp1.val, lp1.sum, up1.val, up1.sum);
            }
            row0[j] = row0[j].sub(a00.finish::<S>());
            row0[j + 1] = row0[j + 1].sub(a01.finish::<S>());
            row1[j] = row1[j].sub(a10.finish::<S>());
            row1[j + 1] = row1[j + 1].sub(a11.finish::<S>());
            j += 2;
        }
        if j < rem_cols {
            let u0 = &u_ref[j * b..(j + 1) * b];
            let mut a00 = WideFp2Acc::<N>::zero();
            let mut a10 = WideFp2Acc::<N>::zero();
            for p in 0..b {
                let up0 = u0[p];
                a00.mac_precomp(l0[p].val, l0[p].sum, up0.val, up0.sum);
                a10.mac_precomp(l1[p].val, l1[p].sum, up0.val, up0.sum);
            }
            row0[j] = row0[j].sub(a00.finish::<S>());
            row1[j] = row1[j].sub(a10.finish::<S>());
        }
        local_r += 2;
    }
    if local_r < r_cnt {
        let row0 = &mut mat_chunk[local_r * cols_stride + k_end..local_r * cols_stride + k_end + rem_cols];
        let l0 = &l_ref[(r_start + local_r) * b..(r_start + local_r + 1) * b];
        for j in 0..rem_cols {
            let u0 = &u_ref[j * b..(j + 1) * b];
            let mut a00 = WideFp2Acc::<N>::zero();
            for p in 0..b {
                a00.mac_precomp(l0[p].val, l0[p].sum, u0[p].val, u0[p].sum);
            }
            row0[j] = row0[j].sub(a00.finish::<S>());
        }
    }
}

/// Square `n x n` matrix multiply `C = A * B` using exact Strassen recursion down to leaf size `<= 16`!
/// Exact `Fp2` mul count: for `n = 64` (2-level Strassen -> `49` `16x16` leaves) = `49 * 4096 = 200,704`
/// (vs `262,144` schoolbook = `23.4%` fewer `Fp2` multiplications!).
fn matmul_strassen_sq<S: PrimeSpec<N>, const N: usize>(
    a: &[Fp2Mont<S, N>],
    b: &[Fp2Mont<S, N>],
    n: usize,
    muls: &mut u64,
) -> Vec<Fp2Mont<S, N>> {
    type F<S, const N: usize> = Fp2Mont<S, N>;
    if n <= 16 {
        let mut a_pre = vec![PreFp2::<S, N>::default(); n * n];
        let mut b_t = vec![PreFp2::<S, N>::default(); n * n];
        for i in 0..n {
            for k in 0..n {
                a_pre[i * n + k] = PreFp2::from_fp2(a[i * n + k]);
                b_t[k * n + i] = PreFp2::from_fp2(b[i * n + k]);
            }
        }
        let mut c = vec![F::<S, N>::ZERO; n * n];
        for i in 0..n {
            let ai = &a_pre[i * n..(i + 1) * n];
            for j in 0..n {
                let bj = &b_t[j * n..(j + 1) * n];
                let mut acc = WideFp2Acc::<N>::zero();
                for k in 0..n {
                    acc.mac_precomp(ai[k].val, ai[k].sum, bj[k].val, bj[k].sum);
                }
                c[i * n + j] = acc.finish::<S>();
            }
        }
        *muls += (n * n * n) as u64;
        return c;
    }
    debug_assert_eq!(n % 2, 0);
    let h = n / 2;
    let sz = h * h;
    let extract = |m: &[F<S, N>], r0: usize, c0: usize| -> Vec<F<S, N>> {
        let mut out = Vec::with_capacity(sz);
        for i in 0..h {
            let off = (r0 + i) * n + c0;
            out.extend_from_slice(&m[off..off + h]);
        }
        out
    };
    let add_m = |x: &[F<S, N>], y: &[F<S, N>]| -> Vec<F<S, N>> {
        x.iter().zip(y.iter()).map(|(&u, &v)| u.add(v)).collect()
    };
    let sub_m = |x: &[F<S, N>], y: &[F<S, N>]| -> Vec<F<S, N>> {
        x.iter().zip(y.iter()).map(|(&u, &v)| u.sub(v)).collect()
    };

    let a11 = extract(a, 0, 0);
    let a12 = extract(a, 0, h);
    let a21 = extract(a, h, 0);
    let a22 = extract(a, h, h);
    let b11 = extract(b, 0, 0);
    let b12 = extract(b, 0, h);
    let b21 = extract(b, h, 0);
    let b22 = extract(b, h, h);

    let m1 = matmul_strassen_sq(&add_m(&a11, &a22), &add_m(&b11, &b22), h, muls);
    let m2 = matmul_strassen_sq(&add_m(&a21, &a22), &b11, h, muls);
    let m3 = matmul_strassen_sq(&a11, &sub_m(&b12, &b22), h, muls);
    let m4 = matmul_strassen_sq(&a22, &sub_m(&b21, &b11), h, muls);
    let m5 = matmul_strassen_sq(&add_m(&a11, &a12), &b22, h, muls);
    let m6 = matmul_strassen_sq(&sub_m(&a21, &a11), &add_m(&b11, &b12), h, muls);
    let m7 = matmul_strassen_sq(&sub_m(&a12, &a22), &add_m(&b21, &b22), h, muls);

    let mut c = vec![F::<S, N>::ZERO; n * n];
    for i in 0..h {
        for j in 0..h {
            let idx = i * h + j;
            c[i * n + j] = m1[idx].add(m4[idx]).sub(m5[idx]).add(m7[idx]);
            c[i * n + h + j] = m3[idx].add(m5[idx]);
            c[(h + i) * n + j] = m2[idx].add(m4[idx]);
            c[(h + i) * n + h + j] = m1[idx].sub(m2[idx]).add(m3[idx]).add(m6[idx]);
        }
    }
    c
}

/// Cache-transposed Blocked Right-Looking LU (`BLOCK = 32` with 2x2 register tiling, OR
/// `use_strassen = true` using a `64`-column first panel + 2-level Strassen on the big
/// `64 x 64 x 128` Schur complement!) + selective 39-pivot lazy-reduced back-substitution.
fn blocked_lu_and_backsub<S: PrimeSpec<N> + Send + Sync, const N: usize>(
    mat: &mut [Fp2Mont<S, N>],
    n_threads: usize,
    use_strassen: bool,
) -> Option<(u64, u64)> {
    type F<S, const N: usize> = Fp2Mont<S, N>;
    const ROWS: usize = 133;
    const PIV_ROWS: usize = 132;
    const COLS: usize = 196;

    let mut n_muls = 0u64;
    let mut n_invs = 0u64;

    let block_sizes: &[usize] = if use_strassen {
        &[64, 32, 32, 4]
    } else {
        &[32, 32, 32, 32, 4]
    };

    let mut inv_p = [F::<S, N>::ZERO; 64];
    let mut u_t: Vec<PreFp2<S, N>> = vec![PreFp2::default(); COLS * 64];
    let mut l_pre: Vec<PreFp2<S, N>> = vec![PreFp2::default(); ROWS * 64];

    let mut k0 = 0usize;
    for &b in block_sizes {
        let k_end = k0 + b;

        // 1. Panel factorization: cols k0..k_end, pivoting in rows col..132, eliminating rows col+1..133
        for p in 0..b {
            let col = k0 + p;
            let piv = (col..PIV_ROWS).find(|&r| !mat[r * COLS + col].is_zero())?;
            if piv != col {
                let r1 = col * COLS;
                let r2 = piv * COLS;
                for j in k0..COLS {
                    mat.swap(r1 + j, r2 + j);
                }
            }
            let iv = mat[col * COLS + col].inv();
            n_invs += 1;
            inv_p[p] = iv;
            mat[col * COLS + col] = F::ONE;
            for j in (col + 1)..k_end {
                mat[col * COLS + j] = mat[col * COLS + j].mul(iv);
            }
            n_muls += (k_end - col - 1) as u64;
            for r in (col + 1)..ROWS {
                let fac = mat[r * COLS + col];
                if !fac.is_zero() {
                    let r_off = r * COLS;
                    let c_off = col * COLS;
                    for j in (col + 1)..k_end {
                        mat[r_off + j] = mat[r_off + j].sub(fac.mul(mat[c_off + j]));
                    }
                    n_muls += (k_end - col - 1) as u64;
                }
            }
        }

        let rem_cols = COLS - k_end;
        if rem_cols == 0 {
            break;
        }

        // 2. Update top block U_right = mat[k0..k_end][k_end..COLS] via lazy-reduced TRSM
        for p in 0..b {
            let r_off = (k0 + p) * COLS;
            let iv = inv_p[p];
            if p == 0 {
                for j_off in 0..rem_cols {
                    let val = mat[r_off + k_end + j_off].mul(iv);
                    mat[r_off + k_end + j_off] = val;
                    u_t[j_off * b] = PreFp2::from_fp2(val);
                }
                n_muls += rem_cols as u64;
            } else {
                let mut l_top = [PreFp2::<S, N>::default(); 64];
                for q in 0..p {
                    l_top[q] = PreFp2::from_fp2(mat[r_off + k0 + q]);
                }
                for j_off in 0..rem_cols {
                    let mut acc = WideFp2Acc::<N>::zero();
                    let u_base = j_off * b;
                    for q in 0..p {
                        let lq = l_top[q];
                        let uq = u_t[u_base + q];
                        acc.mac_precomp(lq.val, lq.sum, uq.val, uq.sum);
                    }
                    let val = mat[r_off + k_end + j_off].sub(acc.finish::<S>()).mul(iv);
                    mat[r_off + k_end + j_off] = val;
                    u_t[u_base + p] = PreFp2::from_fp2(val);
                }
                n_muls += ((p + 1) * rem_cols) as u64;
            }
        }

        // 3. Trailing Schur complement GEMM: mat[k_end..ROWS][k_end..COLS] -= L * U_right
        let rem_rows = ROWS - k_end;
        if use_strassen && b == 64 && rem_rows >= 64 && rem_cols >= 128 {
            // Split 69 x 64 x 132 into TWO 64x64x64 Strassen blocks + tiny border (5 rows, 4 cols)!
            let mut l64 = vec![F::<S, N>::ZERO; 64 * 64];
            for i in 0..64 {
                let off = (k_end + i) * COLS + k0;
                l64[i * 64..(i + 1) * 64].copy_from_slice(&mat[off..off + 64]);
            }
            for blk_c in 0..2 {
                let c_start = k_end + blk_c * 64;
                let mut u64 = vec![F::<S, N>::ZERO; 64 * 64];
                for p in 0..64 {
                    let off = (k0 + p) * COLS + c_start;
                    u64[p * 64..(p + 1) * 64].copy_from_slice(&mat[off..off + 64]);
                }
                let prod = matmul_strassen_sq::<S, N>(&l64, &u64, 64, &mut n_muls);
                for i in 0..64 {
                    let dst = (k_end + i) * COLS + c_start;
                    let src = i * 64;
                    for j in 0..64 {
                        mat[dst + j] = mat[dst + j].sub(prod[src + j]);
                    }
                }
            }
            // Border cols (128..rem_cols = 4 cols) for rows 0..64, plus border rows (64..rem_rows = 5 rows) for all 132 cols!
            for r_i in 0..rem_rows {
                let r = k_end + r_i;
                let m_base = r * COLS + k0;
                for p in 0..64 {
                    l_pre[r_i * 64 + p] = PreFp2::from_fp2(mat[m_base + p]);
                }
            }
            // Border cols for first 64 rows
            for r_i in 0..64 {
                let r = k_end + r_i;
                let l_row = &l_pre[r_i * 64..(r_i + 1) * 64];
                for j_off in 128..rem_cols {
                    let u_col = &u_t[j_off * 64..(j_off + 1) * 64];
                    let mut acc = WideFp2Acc::<N>::zero();
                    for p in 0..64 {
                        acc.mac_precomp(l_row[p].val, l_row[p].sum, u_col[p].val, u_col[p].sum);
                    }
                    mat[r * COLS + k_end + j_off] = mat[r * COLS + k_end + j_off].sub(acc.finish::<S>());
                }
            }
            n_muls += (64 * (rem_cols - 128) * 64) as u64;
            // Border rows (64..rem_rows) for all rem_cols
            for r_i in 64..rem_rows {
                let r = k_end + r_i;
                let l_row = &l_pre[r_i * 64..(r_i + 1) * 64];
                for j_off in 0..rem_cols {
                    let u_col = &u_t[j_off * 64..(j_off + 1) * 64];
                    let mut acc = WideFp2Acc::<N>::zero();
                    for p in 0..64 {
                        acc.mac_precomp(l_row[p].val, l_row[p].sum, u_col[p].val, u_col[p].sum);
                    }
                    mat[r * COLS + k_end + j_off] = mat[r * COLS + k_end + j_off].sub(acc.finish::<S>());
                }
            }
            n_muls += ((rem_rows - 64) * rem_cols * 64) as u64;
        } else {
            for r_off_idx in 0..rem_rows {
                let r = k_end + r_off_idx;
                let m_base = r * COLS + k0;
                let l_base = r_off_idx * b;
                for p in 0..b {
                    l_pre[l_base + p] = PreFp2::from_fp2(mat[m_base + p]);
                }
            }
            n_muls += (rem_rows * rem_cols * b) as u64;

            if n_threads <= 1 || rem_rows < 16 {
                gemm_sub_tiled_rows::<S, N>(
                    &mut mat[k_end * COLS..ROWS * COLS],
                    COLS,
                    k_end,
                    rem_cols,
                    b,
                    &l_pre[..rem_rows * b],
                    &u_t[..rem_cols * b],
                    0,
                    rem_rows,
                );
            } else {
                let u_ref = &u_t[..rem_cols * b];
                let l_ref = &l_pre[..rem_rows * b];
                let mat_tail = &mut mat[k_end * COLS..ROWS * COLS];
                let chunk_rows = (rem_rows + n_threads - 1) / n_threads;
                std::thread::scope(|s| {
                    for (t_idx, chunk) in mat_tail.chunks_mut(chunk_rows * COLS).enumerate() {
                        let r_start = t_idx * chunk_rows;
                        let r_cnt = chunk.len() / COLS;
                        s.spawn(move || {
                            gemm_sub_tiled_rows::<S, N>(
                                chunk, COLS, k_end, rem_cols, b, l_ref, u_ref, r_start, r_cnt,
                            );
                        });
                    }
                });
            }
        }

        k0 = k_end;
    }

    // 4. Selective lazy-reduced back-substitution ONLY for the 39 needed pivots (rows 93..132)
    //    into the 64 basis columns (132..196)!
    let mut rhs_t = vec![PreFp2::<S, N>::default(); 64 * 39];
    let mut u_row_pre = [PreFp2::<S, N>::default(); 39];
    for r in (93..132).rev() {
        let r_idx = r - 93;
        let len = 131 - r;
        for k in 0..len {
            u_row_pre[k] = PreFp2::from_fp2(mat[r * COLS + (r + 1 + k)]);
        }
        let r_base = r * COLS + 132;
        for j in 0..64 {
            let val = if len == 0 {
                mat[r_base + j]
            } else {
                let mut acc = WideFp2Acc::<N>::zero();
                let rhs_col = &rhs_t[j * 39..j * 39 + 39];
                for k in 0..len {
                    let uk = u_row_pre[k];
                    let rk = rhs_col[r_idx + 1 + k];
                    acc.mac_precomp(uk.val, uk.sum, rk.val, rk.sum);
                }
                let nv = mat[r_base + j].sub(acc.finish::<S>());
                mat[r_base + j] = nv;
                nv
            };
            rhs_t[j * 39 + r_idx] = PreFp2::from_fp2(val);
        }
        n_muls += (len * 64) as u64;
    }

    Some((n_muls, n_invs))
}

fn solve_64x65<S: PrimeSpec<N>, const N: usize>(
    a: &mut [Fp2Mont<S, N>; 64 * 65],
) -> Option<[Fp2Mont<S, N>; 64]> {
    type F<S, const N: usize> = Fp2Mont<S, N>;
    const M: usize = 64;
    const W: usize = 65;
    const B: usize = 16;

    let mut inv_p = [F::<S, N>::ZERO; B];
    let mut u_t = [PreFp2::<S, N>::default(); W * B];
    let mut l_pre = [PreFp2::<S, N>::default(); M * B];

    for k0 in (0..M).step_by(B) {
        let k_end = k0 + B;
        for p in 0..B {
            let col = k0 + p;
            let piv = (col..M).find(|&r| !a[r * W + col].is_zero())?;
            if piv != col {
                for j in k0..W {
                    a.swap(col * W + j, piv * W + j);
                }
            }
            let iv = a[col * W + col].inv();
            inv_p[p] = iv;
            a[col * W + col] = F::ONE;
            for j in (col + 1)..k_end {
                a[col * W + j] = a[col * W + j].mul(iv);
            }
            for r in (col + 1)..M {
                let fac = a[r * W + col];
                if !fac.is_zero() {
                    for j in (col + 1)..k_end {
                        a[r * W + j] = a[r * W + j].sub(fac.mul(a[col * W + j]));
                    }
                }
            }
        }
        let rem_cols = W - k_end;
        for p in 0..B {
            let r_off = (k0 + p) * W;
            let iv = inv_p[p];
            if p == 0 {
                for j_off in 0..rem_cols {
                    let val = a[r_off + k_end + j_off].mul(iv);
                    a[r_off + k_end + j_off] = val;
                    u_t[j_off * B] = PreFp2::from_fp2(val);
                }
            } else {
                let mut l_top = [PreFp2::<S, N>::default(); B];
                for q in 0..p {
                    l_top[q] = PreFp2::from_fp2(a[r_off + k0 + q]);
                }
                for j_off in 0..rem_cols {
                    let mut acc = WideFp2Acc::<N>::zero();
                    let u_base = j_off * B;
                    for q in 0..p {
                        acc.mac_precomp(l_top[q].val, l_top[q].sum, u_t[u_base + q].val, u_t[u_base + q].sum);
                    }
                    let val = a[r_off + k_end + j_off].sub(acc.finish::<S>()).mul(iv);
                    a[r_off + k_end + j_off] = val;
                    u_t[u_base + p] = PreFp2::from_fp2(val);
                }
            }
        }
        let rem_rows = M - k_end;
        if rem_rows > 0 {
            for r_i in 0..rem_rows {
                let r = k_end + r_i;
                for p in 0..B {
                    l_pre[r_i * B + p] = PreFp2::from_fp2(a[r * W + k0 + p]);
                }
            }
            gemm_sub_tiled_rows::<S, N>(
                &mut a[k_end * W..M * W],
                W,
                k_end,
                rem_cols,
                B,
                &l_pre[..rem_rows * B],
                &u_t[..rem_cols * B],
                0,
                rem_rows,
            );
        }
    }

    let mut x = [F::<S, N>::ZERO; M];
    for r in (0..M).rev() {
        let mut acc = WideFp2Acc::<N>::zero();
        for c in (r + 1)..M {
            acc.mac(a[r * W + c], x[c]);
        }
        x[r] = a[r * W + 64].sub(acc.finish::<S>());
    }
    Some(x)
}

fn left_eigenvector_64<S: PrimeSpec<N>, const N: usize>(
    mx: &[Fp2Mont<S, N>; 64 * 64],
    rt: Fp2Mont<S, N>,
) -> Option<[Fp2Mont<S, N>; 64]> {
    type F<S, const N: usize> = Fp2Mont<S, N>;
    const M: usize = 64;
    let mut a = [F::<S, N>::ZERO; M * M];
    for i in 0..M {
        for j in 0..M {
            a[i * M + j] = mx[j * M + i];
        }
        a[i * M + i] = a[i * M + i].sub(rt);
    }
    let mut pcols = Vec::with_capacity(M);
    let mut free_col = None;
    let mut row = 0usize;
    let mut col = 0usize;
    while row < M && col < M {
        let piv = (row..M).find(|&r| !a[r * M + col].is_zero());
        if let Some(p) = piv {
            if col == row && row + 16 <= 63 {
                const B: usize = 16;
                let k0 = row;
                let k_end = k0 + B;
                let mut inv_p = [F::<S, N>::ZERO; B];
                let mut ok_block = true;
                for p_i in 0..B {
                    let c_i = k0 + p_i;
                    let pv = match (c_i..M).find(|&r| !a[r * M + c_i].is_zero()) {
                        Some(r) => r,
                        None => {
                            ok_block = false;
                            break;
                        }
                    };
                    if pv != c_i {
                        for j in k0..M {
                            a.swap(c_i * M + j, pv * M + j);
                        }
                    }
                    let iv = a[c_i * M + c_i].inv();
                    inv_p[p_i] = iv;
                    a[c_i * M + c_i] = F::ONE;
                    for j in (c_i + 1)..k_end {
                        a[c_i * M + j] = a[c_i * M + j].mul(iv);
                    }
                    for r in (c_i + 1)..M {
                        let fac = a[r * M + c_i];
                        if !fac.is_zero() {
                            for j in (c_i + 1)..k_end {
                                a[r * M + j] = a[r * M + j].sub(fac.mul(a[c_i * M + j]));
                            }
                        }
                    }
                }
                if ok_block {
                    let rem_cols = M - k_end;
                    let mut u_t = [PreFp2::<S, N>::default(); M * B];
                    for p_i in 0..B {
                        let r_off = (k0 + p_i) * M;
                        let iv = inv_p[p_i];
                        if p_i == 0 {
                            for j_off in 0..rem_cols {
                                let val = a[r_off + k_end + j_off].mul(iv);
                                a[r_off + k_end + j_off] = val;
                                u_t[j_off * B] = PreFp2::from_fp2(val);
                            }
                        } else {
                            let mut l_top = [PreFp2::<S, N>::default(); B];
                            for q in 0..p_i {
                                l_top[q] = PreFp2::from_fp2(a[r_off + k0 + q]);
                            }
                            for j_off in 0..rem_cols {
                                let mut acc = WideFp2Acc::<N>::zero();
                                let ub = j_off * B;
                                for q in 0..p_i {
                                    acc.mac_precomp(l_top[q].val, l_top[q].sum, u_t[ub + q].val, u_t[ub + q].sum);
                                }
                                let val = a[r_off + k_end + j_off].sub(acc.finish::<S>()).mul(iv);
                                a[r_off + k_end + j_off] = val;
                                u_t[ub + p_i] = PreFp2::from_fp2(val);
                            }
                        }
                    }
                    let rem_rows = M - k_end;
                    let mut l_pre = [PreFp2::<S, N>::default(); M * B];
                    for ri in 0..rem_rows {
                        let r = k_end + ri;
                        for p_i in 0..B {
                            l_pre[ri * B + p_i] = PreFp2::from_fp2(a[r * M + k0 + p_i]);
                        }
                    }
                    gemm_sub_tiled_rows::<S, N>(
                        &mut a[k_end * M..M * M],
                        M,
                        k_end,
                        rem_cols,
                        B,
                        &l_pre[..rem_rows * B],
                        &u_t[..rem_cols * B],
                        0,
                        rem_rows,
                    );
                    for p_i in 0..B {
                        pcols.push(k0 + p_i);
                    }
                    row += B;
                    col += B;
                    continue;
                }
            }
            if p != row {
                for j in col..M {
                    a.swap(row * M + j, p * M + j);
                }
            }
            let iv = a[row * M + col].inv();
            a[row * M + col] = F::ONE;
            for j in (col + 1)..M {
                a[row * M + j] = a[row * M + j].mul(iv);
            }
            for r in (row + 1)..M {
                let fac = a[r * M + col];
                if !fac.is_zero() {
                    a[r * M + col] = F::ZERO;
                    for j in (col + 1)..M {
                        a[r * M + j] = a[r * M + j].sub(fac.mul(a[row * M + j]));
                    }
                }
            }
            pcols.push(col);
            row += 1;
            col += 1;
        } else {
            if free_col.is_some() {
                return None;
            }
            free_col = Some(col);
            col += 1;
        }
    }
    if pcols.len() != 63 {
        return None;
    }
    let fc = free_col.unwrap_or(63);
    let mut v = [F::<S, N>::ZERO; M];
    v[fc] = F::ONE;
    for ri in (0..63).rev() {
        let pc = pcols[ri];
        let mut acc = WideFp2Acc::<N>::zero();
        for c in (pc + 1)..M {
            if !v[c].is_zero() {
                acc.mac(a[ri * M + c], v[c]);
            }
        }
        v[pc] = acc.finish::<S>().neg();
    }
    Some(v)
}

pub fn decompress_3coord<S: PrimeSpec<N> + Send + Sync, const N: usize>(
    table: &Z9Table,
    coords3: [Fp2Mont<S, N>; 3],
    n_threads: usize,
    use_strassen: bool,
) -> (Vec<[Fp2Mont<S, N>; 8]>, DecompTimings) {
    type F<S, const N: usize> = Fp2Mont<S, N>;
    let t_all = Instant::now();
    let mut tm = DecompTimings::default();

    let t1 = Instant::now();
    let (mut mat, c47) = build_system(table, coords3);
    tm.ms_build = t1.elapsed().as_secs_f64() * 1000.0;
    if c47.is_zero() {
        return (Vec::new(), tm);
    }

    let t2 = Instant::now();
    let (muls, invs) = match blocked_lu_and_backsub::<S, N>(&mut mat, n_threads, use_strassen) {
        Some(x) => x,
        None => return (Vec::new(), tm),
    };
    let inv_c47 = c47.inv();
    let mut nf_u47 = [F::<S, N>::ZERO; 64];
    for k in 0..64 {
        nf_u47[k] = mat[132 * 196 + 132 + k].mul(inv_c47).neg();
    }
    tm.elim_fp2_muls = muls + 64;
    tm.elim_fp2_invs = invs + 1;

    let mut mx = [F::<S, N>::ZERO; 64 * 64];
    let mut dense_cols = Vec::with_capacity(40);
    let mut unit_cols: Vec<(usize, usize)> = Vec::with_capacity(24);
    for j in 0..64 {
        let tc = table.mx_targets[j] as usize;
        if tc == 196 {
            for i in 0..64 {
                mx[i * 64 + j] = nf_u47[i];
            }
            dense_cols.push(j);
        } else if tc >= 132 {
            let row_i = tc - 132;
            mx[row_i * 64 + j] = F::ONE;
            unit_cols.push((j, row_i));
        } else {
            debug_assert!((93..132).contains(&tc));
            for i in 0..64 {
                mx[i * 64 + j] = mat[tc * 196 + 132 + i].neg();
            }
            dense_cols.push(j);
        }
    }
    tm.ms_elim = t2.elapsed().as_secs_f64() * 1000.0;

    let t3 = Instant::now();
    let n_dense = dense_cols.len();
    let mut mx_dense_pre = vec![PreFp2::<S, N>::default(); 64 * n_dense];
    for i in 0..64 {
        for (dk, &j) in dense_cols.iter().enumerate() {
            mx_dense_pre[i * n_dense + dk] = PreFp2::from_fp2(mx[i * 64 + j]);
        }
    }
    let mut k_vecs = [[F::<S, N>::ZERO; 64]; 65];
    k_vecs[0][0] = F::ONE;
    let mut v_dense_pre = vec![PreFp2::<S, N>::default(); n_dense];
    for step in 0..64 {
        let cur = &k_vecs[step];
        for (dk, &j) in dense_cols.iter().enumerate() {
            v_dense_pre[dk] = PreFp2::from_fp2(cur[j]);
        }
        let mut nxt = [F::<S, N>::ZERO; 64];
        for i in 0..64 {
            let mut acc = WideFp2Acc::<N>::zero();
            let row_p = &mx_dense_pre[i * n_dense..i * n_dense + n_dense];
            for dk in 0..n_dense {
                let m_e = row_p[dk];
                let v_e = v_dense_pre[dk];
                acc.mac_precomp(m_e.val, m_e.sum, v_e.val, v_e.sum);
            }
            nxt[i] = acc.finish::<S>();
        }
        for &(j, row_i) in &unit_cols {
            let cj = cur[j];
            if !cj.is_zero() {
                nxt[row_i] = nxt[row_i].add(cj);
            }
        }
        k_vecs[step + 1] = nxt;
    }
    let mut k_sys = [F::<S, N>::ZERO; 64 * 65];
    for i in 0..64 {
        for j in 0..64 {
            k_sys[i * 65 + j] = k_vecs[j][i];
        }
        k_sys[i * 65 + 64] = k_vecs[64][i].neg();
    }
    let f_lo = match solve_64x65(&mut k_sys) {
        Some(v) => v,
        None => return (Vec::new(), tm),
    };
    tm.ms_krylov = t3.elapsed().as_secs_f64() * 1000.0;

    let t4 = Instant::now();
    let rat_roots = poly_roots_fp2_deg64(&f_lo);
    tm.ms_roots = t4.elapsed().as_secs_f64() * 1000.0;
    tm.n_rat_roots = rat_roots.len();

    let t5 = Instant::now();
    let mut valid_pts: Vec<[F<S, N>; 8]> = Vec::new();
    for rt in rat_roots {
        let ve = match left_eigenvector_64(&mx, rt) {
            Some(v) => v,
            None => continue,
        };
        if ve[0].is_zero() {
            continue;
        }
        let u4_rt = match rt.sqrt() {
            Some(r) if !r.is_zero() => r,
            _ => continue,
        };
        let inv_v0 = ve[0].inv();
        let r5 = ve[1].mul(inv_v0);
        let r6 = ve[2].mul(inv_v0);
        let r7 = ve[3].mul(inv_v0);
        for sgn in 0..2 {
            let u4 = if sgn == 0 { u4_rt } else { u4_rt.neg() };
            let cand = [
                F::ONE,
                coords3[0],
                coords3[1],
                coords3[2],
                u4,
                u4.mul(r5),
                u4.mul(r6),
                u4.mul(r7),
            ];
            if check_full10(&cand) {
                valid_pts.push(cand);
            }
        }
    }
    valid_pts.sort_by(|a, b| {
        for k in 0..8 {
            let ord = a[k].cmp_canonical(b[k]);
            if ord != Ordering::Equal {
                return ord;
            }
        }
        Ordering::Equal
    });
    tm.ms_recover = t5.elapsed().as_secs_f64() * 1000.0;
    tm.ms_total = t_all.elapsed().as_secs_f64() * 1000.0;
    tm.n_valid_h7 = valid_pts.len();
    (valid_pts, tm)
}
