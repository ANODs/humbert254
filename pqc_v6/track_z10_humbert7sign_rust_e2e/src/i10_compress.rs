//! Pure-Rust zero-oracle algebraic point compression & decompression on `H_7 subset P^7(F_{p^2})`:
//!
//! 1. **Exact 72 Pure-Integer Defining Polynomials of `I_10(H_7)`** (built deterministically from
//!    the 7 `C_7`-seeds of `P_0` and `S_0 = P_G H_8`; `98..180` terms/poly, `11,648` total terms,
//!    all coefficients in `[-12, 12]`, `40` even + `32` odd in `(u_4..u_7)`).
//! 2. **Tier-4 Linear Decompressor (Track Z3):** sends `4` `F_{p^2}` ratios `(u_1..u_4)` (`0` tag bits),
//!    recovers `(u_5, u_6, u_7)` uniquely via `288 x 268` Macaulay `D=11` linear elimination
//!    (`rank = 267`, `1.21M` muls + `267` invs) while immediately rejecting non-`H_7` inputs (`rank = 268`).
//! 3. **Tier-3 Degree-128 Fiber Decompressor (Track Z7 Avenue A / Track Z8):** sends `3` `F_{p^2}`
//!    ratios `(u_1, u_2, u_3)` + `7`-bit canonical index `tag`, recovers the full `F_{p^2}`-rational
//!    fiber via `908`-row `T_2`-even Two-Stage Markowitz sparse elimination (`677` hi + `231` lo pivots,
//!    `15.77M` muls + `908` invs), `64 x 64` Stickelberger matrix `M_{u_4^2}`, Krylov degree-64
//!    minimal polynomial `f_64(X)`, Brent–Kung Frobenius `X^(p^2) mod f_64`, deterministic
//!    Cantor–Zassenhaus root extraction, left-eigenvector recovery, and `check_full10` filtering.

use std::collections::{BTreeMap, HashMap};
use std::sync::OnceLock;

use crate::field::{FieldExt2, Fp2P131};
use crate::kani6d::cmp_pt8;
use crate::theta_h7::{
    check_4eq, check_full10, eval_p012, gamma_curve, norm_p8, step_h7, PERM_ALPHA, PERM_G,
    PERM_GAL, PHASE_TABLE,
};
use crate::wire::BigUint;

// ============================================================================
// 1. Exact 72 Pure-Integer Polynomials of I_10(H_7) (Cached Once via OnceLock)
// ============================================================================

/// Exact integer polynomial in `Z[u_0..u_7]` of homogeneous degree 10.
pub type Poly10 = Vec<([u8; 8], i8)>;

const P0_SEEDS: [(i64, [usize; 10]); 7] = [
    (1, [0, 0, 1, 1, 1, 1, 5, 5, 5, 5]),
    (2, [0, 0, 0, 1, 1, 1, 4, 5, 6, 6]),
    (2, [0, 0, 1, 1, 1, 3, 4, 4, 5, 7]),
    (-2, [0, 1, 1, 1, 1, 1, 4, 5, 7, 7]),
    (-2, [0, 1, 1, 1, 1, 2, 4, 5, 5, 6]),
    (2, [0, 1, 1, 1, 2, 2, 4, 4, 4, 5]),
    (6, [1, 1, 1, 3, 4, 5, 5, 6, 7, 7]),
];

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn build_i10_72_basis() -> Vec<Poly10> {
    // S_INT = P_G @ H_8 where H_8[a][b] = (-1)^popcnt(a & b)
    let mut s_int = [[0i64; 8]; 8];
    for i in 0..8 {
        let pg = PERM_G[i];
        for j in 0..8 {
            s_int[i][j] = if ((pg & j).count_ones() & 1) != 0 { -1 } else { 1 };
        }
    }

    let conj_perm = |perm: &[usize; 8]| -> [usize; 8] {
        // Compute (S_INT @ P @ S_INT) / 8 permutation
        let mut out = [0usize; 8];
        for i in 0..8 {
            for k in 0..8 {
                let mut sum = 0i64;
                for r in 0..8 {
                    sum += s_int[i][r] * s_int[perm[r]][k];
                }
                if sum == 8 {
                    out[i] = k;
                    break;
                }
            }
        }
        out
    };
    let perm_sa = conj_perm(&PERM_ALPHA);
    let perm_sg = conj_perm(&PERM_GAL);

    let mul_by_lin = |poly: &HashMap<[u8; 8], i64>, lin_idx: usize| -> HashMap<[u8; 8], i64> {
        let row = s_int[lin_idx];
        let mut out: HashMap<[u8; 8], i64> = HashMap::with_capacity(poly.len() * 4);
        for (&m, &c) in poly {
            for j in 0..8 {
                let mut nm = m;
                nm[j] += 1;
                *out.entry(nm).or_insert(0) += c * row[j];
            }
        }
        out.retain(|_, v| *v != 0);
        out
    };

    let mut p0s: HashMap<[u8; 8], i64> = HashMap::new();
    for &(c, seed) in &P0_SEEDS {
        let mut poly: HashMap<[u8; 8], i64> = HashMap::new();
        poly.insert([0u8; 8], c);
        for &idx in &seed {
            poly = mul_by_lin(&poly, idx);
        }
        for (&m, &val) in &poly {
            let mut cur = m;
            for _ in 0..7 {
                *p0s.entry(cur).or_insert(0) += val;
                let mut nxt = [0u8; 8];
                for i in 0..8 {
                    nxt[perm_sa[i]] = cur[i];
                }
                cur = nxt;
            }
        }
    }
    p0s.retain(|_, v| *v != 0);

    let perm_poly_fwd = |p: &HashMap<[u8; 8], i64>, perm: &[usize; 8]| -> HashMap<[u8; 8], i64> {
        let mut out = HashMap::with_capacity(p.len());
        for (&m, &val) in p {
            let mut nxt = [0u8; 8];
            for i in 0..8 {
                nxt[perm[i]] = m[i];
            }
            out.insert(nxt, val);
        }
        out
    };

    let mut inv_sg = [0usize; 8];
    for i in 0..8 {
        inv_sg[perm_sg[i]] = i;
    }
    let mut p1s = perm_poly_fwd(&p0s, &inv_sg);
    let mut p2s = perm_poly_fwd(&p1s, &inv_sg);

    // Self-check P1S direction against eval_p012(S_0 u)[1] over F_{131^2}
    let tv_raw = [1u64, 2, 130, 3, 129, 1, 2, 128];
    let mut tv = [Fp2P131::ZERO; 8];
    let mut stv = [Fp2P131::ZERO; 8];
    for i in 0..8 {
        tv[i] = Fp2P131::from_u64_pair(tv_raw[i], 0);
    }
    for i in 0..8 {
        let mut acc = Fp2P131::ZERO;
        for j in 0..8 {
            if s_int[i][j] > 0 {
                acc = acc.add(tv[j]);
            } else {
                acc = acc.sub(tv[j]);
            }
        }
        stv[i] = acc;
    }
    let v1_dir = eval_p012(&stv)[1];
    let eval_map = |pm: &HashMap<[u8; 8], i64>| -> Fp2P131 {
        let mut pows = [[Fp2P131::ONE; 11]; 8];
        for k in 0..8 {
            for e in 1..=10 {
                pows[k][e] = pows[k][e - 1].mul(tv[k]);
            }
        }
        let mut tot = Fp2P131::ZERO;
        for (&m, &c) in pm {
            let mut pr = Fp2P131::ONE;
            for k in 0..8 {
                if m[k] > 0 {
                    pr = pr.mul(pows[k][m[k] as usize]);
                }
            }
            tot = tot.add(pr.mul_i64(c));
        }
        tot
    };
    if eval_map(&p1s) != v1_dir {
        p1s = perm_poly_fwd(&p0s, &perm_sg);
        p2s = perm_poly_fwd(&p1s, &perm_sg);
    }
    debug_assert_eq!(eval_map(&p1s), v1_dir);

    let sub_poly = |a: &HashMap<[u8; 8], i64>, b: &HashMap<[u8; 8], i64>| -> HashMap<[u8; 8], i64> {
        let mut out = a.clone();
        for (&m, &c) in b {
            *out.entry(m).or_insert(0) -= c;
        }
        out.retain(|_, v| *v != 0);
        out
    };
    let f3 = sub_poly(&p0s, &p1s);
    let f4 = sub_poly(&p1s, &p2s);

    // Weight Q_MOD4 = [PHASE_TABLE[1], PHASE_TABLE[2], PHASE_TABLE[4]]
    let q4 = [PHASE_TABLE[1], PHASE_TABLE[2], PHASE_TABLE[4]];
    let exp_weight = |m: &[u8; 8]| -> (u8, u8, u8) {
        let mut w = [0u32; 3];
        for k in 0..3 {
            for i in 0..8 {
                w[k] += (m[i] as u32) * (q4[k][i] as u32);
            }
        }
        ((w[0] & 3) as u8, (w[1] & 3) as u8, (w[2] & 3) as u8)
    };

    let mut f3_w: BTreeMap<(u8, u8, u8), BTreeMap<[u8; 8], i64>> = BTreeMap::new();
    let mut f4_w: BTreeMap<(u8, u8, u8), BTreeMap<[u8; 8], i64>> = BTreeMap::new();
    for (&m, &c) in &f3 {
        f3_w.entry(exp_weight(&m)).or_default().insert(m, c);
    }
    for (&m, &c) in &f4 {
        f4_w.entry(exp_weight(&m)).or_default().insert(m, c);
    }

    let mut basis = Vec::with_capacity(72);
    for (w, d3) in &f3_w {
        let d4 = &f4_w[w];
        for d in [d3, d4] {
            let mut g = 0i64;
            for &c in d.values() {
                g = gcd_i64(g, c);
            }
            let mut poly = Vec::with_capacity(d.len());
            for (&m, &c) in d {
                let q = c / g;
                debug_assert!((-128..=127).contains(&q));
                poly.push((m, q as i8));
            }
            basis.push(poly);
        }
    }
    assert_eq!(basis.len(), 72);
    basis
}

/// Access the cached exact 72 pure-integer polynomials of `I_10(H_7)`.
pub fn i10_72_basis() -> &'static [Poly10] {
    static I10: OnceLock<Vec<Poly10>> = OnceLock::new();
    I10.get_or_init(build_i10_72_basis)
}

// ============================================================================
// 2. Tier-4 Decompressor (Macaulay D=11: 288 x 268 -> Unique (u_5, u_6, u_7))
// ============================================================================

struct Tier4Entry {
    i0: u16,
    ix: u16,
    iy: u16,
    iz: u16,
    terms: Vec<(i8, u16)>,
}

struct Tier4Table {
    ncols: usize,
    fmons: Vec<[u8; 4]>,
    polys: Vec<Vec<Tier4Entry>>,
}

fn tier4_table() -> &'static Tier4Table {
    static T4: OnceLock<Tier4Table> = OnceLock::new();
    T4.get_or_init(|| {
        let basis = i10_72_basis();
        let mut mons10_set = std::collections::BTreeSet::new();
        for poly in basis {
            for &(m, _) in poly {
                mons10_set.insert((m[5], m[6], m[7]));
            }
        }
        let mut mons11_set = std::collections::BTreeSet::new();
        for &(sa, sb, sc) in &[(0u8, 0u8, 0u8), (1, 0, 0), (0, 1, 0), (0, 0, 1)] {
            for &(a, b, c) in &mons10_set {
                mons11_set.insert((a + sa, b + sb, c + sc));
            }
        }
        let mut cols11: Vec<(u8, u8, u8)> = mons11_set.into_iter().collect();
        cols11.sort_by(|&(a1, b1, c1), &(a2, b2, c2)| {
            let s1 = a1 + b1 + c1;
            let s2 = a2 + b2 + c2;
            s2.cmp(&s1).then(a2.cmp(&a1)).then(b2.cmp(&b1)).then(c2.cmp(&c1))
        });
        assert_eq!(cols11.len(), 268);
        assert_eq!(cols11[267], (0, 0, 0));
        assert_eq!(cols11[266], (0, 0, 1));
        assert_eq!(cols11[265], (0, 1, 0));
        assert_eq!(cols11[264], (1, 0, 0));
        let mut c2i: HashMap<(u8, u8, u8), u16> = HashMap::with_capacity(268);
        for (i, &m) in cols11.iter().enumerate() {
            c2i.insert(m, i as u16);
        }

        let mut fmons_set = std::collections::BTreeSet::new();
        for poly in basis {
            for &(m, _) in poly {
                fmons_set.insert([m[1], m[2], m[3], m[4]]);
            }
        }
        let fmons: Vec<[u8; 4]> = fmons_set.into_iter().collect();
        let mut fm2i: HashMap<[u8; 4], u16> = HashMap::with_capacity(fmons.len());
        for (i, &fm) in fmons.iter().enumerate() {
            fm2i.insert(fm, i as u16);
        }

        let mut comp: Vec<(usize, u16, Vec<Tier4Entry>)> = Vec::with_capacity(72);
        for poly in basis {
            let mut by_k: BTreeMap<(u8, u8, u8), Vec<(i8, u16)>> = BTreeMap::new();
            for &(m, c) in poly {
                by_k.entry((m[5], m[6], m[7]))
                    .or_default()
                    .push((c, fm2i[&[m[1], m[2], m[3], m[4]]]));
            }
            let mut entries = Vec::with_capacity(by_k.len());
            let mut min_c = u16::MAX;
            for ((a, b, c), terms) in by_k {
                let i0 = c2i[&(a, b, c)];
                if i0 < min_c {
                    min_c = i0;
                }
                entries.push(Tier4Entry {
                    i0,
                    ix: c2i[&(a + 1, b, c)],
                    iy: c2i[&(a, b + 1, c)],
                    iz: c2i[&(a, b, c + 1)],
                    terms,
                });
            }
            comp.push((entries.len(), min_c, entries));
        }
        comp.sort_by_key(|x| (x.0, x.1));
        Tier4Table {
            ncols: 268,
            fmons,
            polys: comp.into_iter().map(|x| x.2).collect(),
        }
    })
}

/// Extract Tier-4 compressed coordinates `(u_1/u_0, u_2/u_0, u_3/u_0, u_4/u_0)`.
pub fn compress_tier4<F: FieldExt2>(u: &[F; 8]) -> Option<[F; 4]> {
    if u[0].is_zero() {
        return None;
    }
    let un = norm_p8(*u);
    Some([un[1], un[2], un[3], un[4]])
}

/// Statistics from Tier-4 Macaulay `D=11` decompression.
#[derive(Clone, Debug)]
pub struct Tier4Stats {
    pub rank: usize,
    pub muls: usize,
    pub invs: usize,
}

/// Recover `(u_5, u_6, u_7)` uniquely from `(u_0 = 1, u_1..u_4)` via Macaulay `D=11`
/// (`288 x 268`, exact `rank = 267`, `nullity = 1`). Immediately rejects non-`H_7` inputs!
pub fn decompress_tier4<F: FieldExt2>(coords4: &[F; 4]) -> Option<([F; 8], Tier4Stats)> {
    let tab = tier4_table();
    let nc = tab.ncols; // 268

    let mut pws = [[F::ONE; 11]; 4];
    for j in 0..4 {
        let uj = coords4[j];
        for e in 1..11 {
            pws[j][e] = pws[j][e - 1].mul(uj);
        }
    }
    let mut fm_vals = Vec::with_capacity(tab.fmons.len());
    for &[a, b, c, d] in &tab.fmons {
        let p01 = pws[0][a as usize].mul(pws[1][b as usize]);
        let p23 = pws[2][c as usize].mul(pws[3][d as usize]);
        fm_vals.push(p01.mul(p23));
    }

    // Build sparse rows for base (0) and shifted (x, y, z)
    let mut rows_0: Vec<Vec<(u16, F)>> = Vec::with_capacity(72);
    let mut rows_x: Vec<Vec<(u16, F)>> = Vec::with_capacity(72);
    let mut rows_y: Vec<Vec<(u16, F)>> = Vec::with_capacity(72);
    let mut rows_z: Vec<Vec<(u16, F)>> = Vec::with_capacity(72);
    for entries in &tab.polys {
        let mut r0 = Vec::with_capacity(entries.len());
        let mut rx = Vec::with_capacity(entries.len());
        let mut ry = Vec::with_capacity(entries.len());
        let mut rz = Vec::with_capacity(entries.len());
        for e in entries {
            let mut acc = F::ZERO;
            for &(c_int, fmi) in &e.terms {
                acc = acc.add(fm_vals[fmi as usize].mul_small_h7(c_int));
            }
            if !acc.is_zero() {
                r0.push((e.i0, acc));
                rx.push((e.ix, acc));
                ry.push((e.iy, acc));
                rz.push((e.iz, acc));
            }
        }
        rows_0.push(r0);
        rows_x.push(rx);
        rows_y.push(ry);
        rows_z.push(rz);
    }

    let mut piv_rows: Vec<Option<Vec<(u16, F)>>> = vec![None; nc];
    let mut dense = [F::ZERO; 268];
    let mut rank = 0usize;
    let mut n_muls = 0usize;
    let mut n_invs = 0usize;

    for row in rows_0.into_iter().chain(rows_x).chain(rows_y).chain(rows_z) {
        if row.is_empty() {
            continue;
        }
        for x in dense.iter_mut() {
            *x = F::ZERO;
        }
        let mut min_col = nc;
        for (c, v) in row {
            let cu = c as usize;
            dense[cu] = v;
            if cu < min_col {
                min_col = cu;
            }
        }
        for col in min_col..nc {
            let v = dense[col];
            if v.is_zero() {
                continue;
            }
            if let Some(ref pr) = piv_rows[col] {
                dense[col] = F::ZERO;
                for &(jc, bv) in pr {
                    dense[jc as usize] = dense[jc as usize].sub(v.mul(bv));
                }
                n_muls += pr.len();
            } else {
                let inv = v.inv();
                n_invs += 1;
                let mut tail = Vec::new();
                for jc in (col + 1)..nc {
                    let rv = dense[jc];
                    if !rv.is_zero() {
                        tail.push((jc as u16, rv.mul(inv)));
                        n_muls += 1;
                    }
                }
                piv_rows[col] = Some(tail);
                rank += 1;
                break;
            }
        }
        if rank == nc {
            // Overdetermined inconsistency (1 == 0): input NOT on H_7!
            return None;
        }
    }

    if rank != nc - 1 || piv_rows[nc - 1].is_some() {
        return None;
    }

    // Back-substitute cols 266 (u_7), 265 (u_6), 264 (u_5)
    let mut sol = [F::ZERO; 268];
    sol[nc - 1] = F::ONE;
    for col in [nc - 2, nc - 3, nc - 4] {
        let pr = piv_rows[col].as_ref()?;
        let mut acc = F::ZERO;
        for &(jc, bv) in pr {
            acc = acc.add(bv.mul(sol[jc as usize]));
        }
        sol[col] = acc.neg();
    }
    let u_rec = [
        F::ONE,
        coords4[0],
        coords4[1],
        coords4[2],
        coords4[3],
        sol[nc - 4],
        sol[nc - 3],
        sol[nc - 2],
    ];
    if !check_4eq(&u_rec) || !check_full10(&u_rec) {
        return None;
    }
    Some((u_rec, Tier4Stats { rank, muls: n_muls, invs: n_invs }))
}

// ============================================================================
// 3. Tier-3 Degree-128 Fiber Decompressor (Two-Stage Markowitz + Stickelberger + CZ)
// ============================================================================

/// Fixed-size 960-bit bitset (`15 x u64`) for O(1) active-row tracking over 908 rows.
#[derive(Clone)]
struct BitSet908 {
    words: [u64; 15],
}

impl BitSet908 {
    const fn empty() -> Self {
        Self { words: [0u64; 15] }
    }
    #[inline(always)]
    fn set(&mut self, idx: usize) {
        self.words[idx >> 6] |= 1u64 << (idx & 63);
    }
    #[inline(always)]
    fn clear(&mut self, idx: usize) {
        self.words[idx >> 6] &= !(1u64 << (idx & 63));
    }
    #[inline(always)]
    fn count(&self) -> usize {
        let mut c = 0usize;
        for &w in &self.words {
            c += w.count_ones() as usize;
        }
        c
    }
    #[inline(always)]
    fn is_empty(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }
    fn collect_into(&self, out: &mut Vec<usize>) {
        out.clear();
        for (wi, &word) in self.words.iter().enumerate() {
            let mut w = word;
            while w != 0 {
                let b = w.trailing_zeros() as usize;
                out.push((wi << 6) | b);
                w &= w - 1;
            }
        }
    }
}

type RowRecipe = Vec<(u16, Vec<(i8, u16)>)>;

struct Tier3Table {
    n_cols: usize, // 1036
    hi_count: usize, // 741 (cols 0..741 have deg >= 10)
    fmons: Vec<[u8; 3]>,
    recipes908: Vec<RowRecipe>,
    b64_cols: [u16; 64],
    is_b64: [bool; 1036],
    hi_sched: Vec<(u16, u16)>, // 677
    lo_sched: Vec<(u16, u16)>, // 231
    mul_u4sq_cols: [u16; 64],
    idx1: usize,
    idx_u42: usize,
    idx_u45: usize,
    idx_u46: usize,
    idx_u47: usize,
}

fn shifts_of_deg4(d: u8) -> Vec<[u8; 4]> {
    let mut out = Vec::new();
    for a in 0..=d {
        for b in 0..=(d - a) {
            for c in 0..=(d - a - b) {
                out.push([a, b, c, d - a - b - c]);
            }
        }
    }
    out
}

fn eval_recipes_t3<F: FieldExt2>(
    fmons: &[[u8; 3]],
    coords3: &[F; 3],
    recipes: &[RowRecipe],
) -> Vec<Vec<(u16, F)>> {
    let mut pws = [[F::ONE; 11]; 3];
    for k in 0..3 {
        let uk = coords3[k];
        for e in 1..11 {
            pws[k][e] = pws[k][e - 1].mul(uk);
        }
    }
    let mut fm_vals = Vec::with_capacity(fmons.len());
    for &[a, b, c] in fmons {
        fm_vals.push(pws[0][a as usize].mul(pws[1][b as usize]).mul(pws[2][c as usize]));
    }
    let mut rows = Vec::with_capacity(recipes.len());
    for recipe in recipes {
        let mut r = Vec::with_capacity(recipe.len());
        for (col, terms) in recipe {
            let mut acc = F::ZERO;
            for &(c_int, fmi) in terms {
                acc = acc.add(fm_vals[fmi as usize].mul_small_h7(c_int));
            }
            if !acc.is_zero() {
                r.push((*col, acc));
            }
        }
        rows.push(r);
    }
    rows
}

fn tier3_table() -> &'static Tier3Table {
    static T3: OnceLock<Tier3Table> = OnceLock::new();
    T3.get_or_init(|| {
        let basis = i10_72_basis();
        let mut cols: Vec<[u8; 4]> = Vec::with_capacity(1036);
        for deg in (0u8..=12).rev().step_by(2) {
            cols.extend(shifts_of_deg4(deg));
        }
        assert_eq!(cols.len(), 1036);
        let hi_count = cols.iter().filter(|m| m[0] + m[1] + m[2] + m[3] >= 10).count();
        assert_eq!(hi_count, 741);
        let mut c2i: HashMap<[u8; 4], u16> = HashMap::with_capacity(1036);
        for (i, &m) in cols.iter().enumerate() {
            c2i.insert(m, i as u16);
        }

        let mut fmons_set = std::collections::BTreeSet::new();
        for poly in basis {
            for &(m, _) in poly {
                fmons_set.insert([m[1], m[2], m[3]]);
            }
        }
        let fmons: Vec<[u8; 3]> = fmons_set.into_iter().collect();
        let mut fm2i: HashMap<[u8; 3], u16> = HashMap::with_capacity(fmons.len());
        for (i, &fm) in fmons.iter().enumerate() {
            fm2i.insert(fm, i as u16);
        }

        let mut all_recipes: Vec<RowRecipe> = Vec::with_capacity(1908);
        for poly in basis {
            let mut by_k4: BTreeMap<[u8; 4], Vec<(i8, u16)>> = BTreeMap::new();
            for &(m, cf) in poly {
                by_k4.entry([m[4], m[5], m[6], m[7]])
                    .or_default()
                    .push((cf, fm2i[&[m[1], m[2], m[3]]]));
            }
            let first_par = by_k4.keys().next().unwrap().iter().sum::<u8>() & 1;
            let md = by_k4.keys().map(|k| k[0] + k[1] + k[2] + k[3]).max().unwrap();
            let base_terms: Vec<([u8; 4], Vec<(i8, u16)>)> = by_k4.into_iter().collect();
            let start_sd = first_par;
            let mut sd = start_sd;
            while sd <= 12 - md {
                for sh in shifts_of_deg4(sd) {
                    let mut shifted = Vec::with_capacity(base_terms.len());
                    for (k, terms) in &base_terms {
                        let col = c2i[&[k[0] + sh[0], k[1] + sh[1], k[2] + sh[2], k[3] + sh[3]]];
                        shifted.push((col, terms.clone()));
                    }
                    all_recipes.push(shifted);
                }
                sd += 2;
            }
        }
        assert_eq!(all_recipes.len(), 1908);

        // Deterministic smooth F_{131^2} calibration point (field-independent schedule!)
        let mut state = 20260713u64;
        let mut next_u64 = || -> u64 {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            state >> 17
        };
        let u131 = loop {
            let re = (next_u64() % 130) + 1;
            let im = (next_u64() % 130) + 1;
            let t = Fp2P131::from_u64_pair(re, im);
            let u0 = gamma_curve(t);
            let b1 = ((next_u64() % 6) + 2) as usize;
            let Some(u1) = step_h7(&u0, b1, true) else { continue };
            let b2 = (next_u64() % 8) as usize;
            let Some(u2) = step_h7(&u1, b2, true) else { continue };
            let b3 = (next_u64() % 8) as usize;
            let Some(u3) = step_h7(&u2, b3, false) else { continue };
            if u3.iter().all(|x| !x.is_zero()) && check_full10(&u3) {
                break norm_p8(u3);
            }
        };

        let cal_rows = eval_recipes_t3(&fmons, &[u131[1], u131[2], u131[3]], &all_recipes);
        let mut order_low: Vec<usize> = (0..cal_rows.len()).collect();
        order_low.sort_by_key(|&i| {
            let min_c = cal_rows[i].iter().map(|&(c, _)| c).min().unwrap_or(u16::MAX);
            (std::cmp::Reverse(min_c), cal_rows[i].len())
        });

        // Select exact 908-row full-rank basis & B_64
        let mut pivs_ref: Vec<Option<Vec<(u16, Fp2P131)>>> = vec![None; 1036];
        let mut dense = [Fp2P131::ZERO; 1036];
        let mut used908 = Vec::with_capacity(908);
        for &ridx in &order_low {
            for x in dense.iter_mut() {
                *x = Fp2P131::ZERO;
            }
            let mut min_c = 1036usize;
            for &(c, v) in &cal_rows[ridx] {
                let cu = c as usize;
                dense[cu] = v;
                if cu < min_c {
                    min_c = cu;
                }
            }
            for col in min_c..1036 {
                let v = dense[col];
                if v.is_zero() {
                    continue;
                }
                if let Some(ref pr) = pivs_ref[col] {
                    dense[col] = Fp2P131::ZERO;
                    for &(jc, bv) in pr {
                        dense[jc as usize] = dense[jc as usize].sub(v.mul(bv));
                    }
                } else {
                    let inv = v.inv();
                    let mut tail = Vec::new();
                    for jc in (col + 1)..1036 {
                        let rv = dense[jc];
                        if !rv.is_zero() {
                            tail.push((jc as u16, rv.mul(inv)));
                        }
                    }
                    pivs_ref[col] = Some(tail);
                    used908.push(ridx);
                    break;
                }
            }
        }
        assert_eq!(used908.len(), 908);

        let recipes908: Vec<RowRecipe> = used908.iter().map(|&i| all_recipes[i].clone()).collect();
        let b64_vec: Vec<u16> = (hi_count..1036)
            .filter(|&c| pivs_ref[c].is_none())
            .map(|c| c as u16)
            .collect();
        assert_eq!(b64_vec.len(), 64);
        let mut b64_cols = [0u16; 64];
        let mut is_b64 = [false; 1036];
        let mut b2idx = [None; 1036];
        for (i, &c) in b64_vec.iter().enumerate() {
            b64_cols[i] = c;
            is_b64[c as usize] = true;
            b2idx[c as usize] = Some(i);
        }

        // Compute static Two-Stage Markowitz schedule (677 hi + 231 lo) on recipes908
        let mut active_rows: Vec<Vec<(u16, Fp2P131)>> =
            used908.iter().map(|&i| cal_rows[i].clone()).collect();
        let mut row_alive = [true; 908];
        let mut col_bits = vec![BitSet908::empty(); 1036];
        for (ri, r) in active_rows.iter().enumerate() {
            for &(c, _) in r {
                col_bits[c as usize].set(ri);
            }
        }

        let mut work_val = [Fp2P131::ZERO; 1036];
        let mut work_stamp = [0u32; 1036];
        let mut cur_stamp = 0u32;
        let mut target_buf = Vec::with_capacity(908);
        let mut rset_buf = Vec::with_capacity(908);

        let mut compute_stage = |allowed_cols: &[usize]| -> Vec<(u16, u16)> {
            let mut sched = Vec::new();
            loop {
                let mut best_sc = usize::MAX;
                let mut best_rc: Option<(usize, usize)> = None;
                for &c in allowed_cols {
                    let cd = col_bits[c].count();
                    if cd == 0 {
                        continue;
                    }
                    if cd - 1 > best_sc {
                        continue;
                    }
                    col_bits[c].collect_into(&mut rset_buf);
                    let mut min_r = rset_buf[0];
                    let mut min_len = active_rows[min_r].len();
                    for &ri in &rset_buf[1..] {
                        let l = active_rows[ri].len();
                        if l < min_len {
                            min_len = l;
                            min_r = ri;
                        }
                    }
                    let sc = (cd - 1) * (min_len.saturating_sub(1));
                    if sc < best_sc {
                        best_sc = sc;
                        best_rc = Some((min_r, c));
                        if sc == 0 {
                            break;
                        }
                    }
                }
                let Some((pr, pc)) = best_rc else { break };
                sched.push((pr as u16, pc as u16));
                row_alive[pr] = false;
                let prow = std::mem::take(&mut active_rows[pr]);
                let mut piv_v = Fp2P131::ZERO;
                for &(c, v) in &prow {
                    col_bits[c as usize].clear(pr);
                    if c as usize == pc {
                        piv_v = v;
                    }
                }
                let inv = piv_v.inv();
                let mut pnorm: Vec<(u16, Fp2P131)> = Vec::with_capacity(prow.len().saturating_sub(1));
                for &(c, v) in &prow {
                    if c as usize != pc {
                        pnorm.push((c, v.mul(inv)));
                    }
                }
                col_bits[pc].collect_into(&mut target_buf);
                col_bits[pc] = BitSet908::empty();
                for &tr in &target_buf {
                    if !row_alive[tr] {
                        continue;
                    }
                    cur_stamp = cur_stamp.wrapping_add(1);
                    let trow = &mut active_rows[tr];
                    let mut fac = Fp2P131::ZERO;
                    for &(c, v) in trow.iter() {
                        let cu = c as usize;
                        if cu == pc {
                            fac = v;
                        } else {
                            work_stamp[cu] = cur_stamp;
                            work_val[cu] = v;
                        }
                    }
                    for &(jc, bv) in &pnorm {
                        let ju = jc as usize;
                        let prod = fac.mul(bv);
                        if work_stamp[ju] == cur_stamp {
                            work_val[ju] = work_val[ju].sub(prod);
                        } else {
                            work_stamp[ju] = cur_stamp;
                            work_val[ju] = prod.neg();
                            trow.push((jc, Fp2P131::ZERO));
                            col_bits[ju].set(tr);
                        }
                    }
                    let mut write_i = 0usize;
                    for read_i in 0..trow.len() {
                        let cu = trow[read_i].0 as usize;
                        if cu == pc {
                            continue;
                        }
                        let nv = work_val[cu];
                        if !nv.is_zero() {
                            trow[write_i] = (cu as u16, nv);
                            write_i += 1;
                        } else {
                            col_bits[cu].clear(tr);
                        }
                    }
                    trow.truncate(write_i);
                }
            }
            sched
        };

        let hi_allowed: Vec<usize> = (0..hi_count).collect();
        let lo_allowed: Vec<usize> = (hi_count..1036).filter(|&c| !is_b64[c]).collect();
        let hi_sched = compute_stage(&hi_allowed);
        let lo_sched = compute_stage(&lo_allowed);
        assert_eq!(hi_sched.len(), 677);
        assert_eq!(lo_sched.len(), 231);

        let mut mul_u4sq_cols = [0u16; 64];
        for (j, &c) in b64_cols.iter().enumerate() {
            let m = cols[c as usize];
            mul_u4sq_cols[j] = c2i[&[m[0] + 2, m[1], m[2], m[3]]];
        }
        let idx1 = b2idx[c2i[&[0, 0, 0, 0]] as usize].unwrap();
        let idx_u42 = b2idx[c2i[&[2, 0, 0, 0]] as usize].unwrap();
        let idx_u45 = b2idx[c2i[&[1, 1, 0, 0]] as usize].unwrap();
        let idx_u46 = b2idx[c2i[&[1, 0, 1, 0]] as usize].unwrap();
        let idx_u47 = b2idx[c2i[&[1, 0, 0, 1]] as usize].unwrap();

        Tier3Table {
            n_cols: 1036,
            hi_count,
            fmons,
            recipes908,
            b64_cols,
            is_b64,
            hi_sched,
            lo_sched,
            mul_u4sq_cols,
            idx1,
            idx_u42,
            idx_u45,
            idx_u46,
            idx_u47,
        }
    })
}

/// Extract Tier-3 compressed coordinates `(u_1/u_0, u_2/u_0, u_3/u_0)`.
pub fn compress_tier3<F: FieldExt2>(u: &[F; 8]) -> Option<[F; 3]> {
    if u[0].is_zero() {
        return None;
    }
    let un = norm_p8(*u);
    Some([un[1], un[2], un[3]])
}

// ---- Univariate Polynomial Arithmetic & Brent-Kung Frobenius + CZ over F_{p^2} ----

fn poly_trim<F: FieldExt2>(p: &mut Vec<F>) {
    while p.len() > 1 && p.last().unwrap().is_zero() {
        p.pop();
    }
    if p.is_empty() {
        p.push(F::ZERO);
    }
}

fn poly_mul<F: FieldExt2>(a: &[F], b: &[F]) -> Vec<F> {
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
    poly_trim(&mut out);
    out
}

fn poly_rem<F: FieldExt2>(a_in: &[F], b_in: &[F]) -> Vec<F> {
    let mut a = a_in.to_vec();
    let mut b = b_in.to_vec();
    poly_trim(&mut a);
    poly_trim(&mut b);
    let db = b.len() - 1;
    let inv_lb = b[db].inv();
    while a.len() - 1 >= db && !(a.len() == 1 && a[0].is_zero()) {
        let fac = a[a.len() - 1].mul(inv_lb);
        let off = a.len() - b.len();
        for j in 0..b.len() {
            a[off + j] = a[off + j].sub(fac.mul(b[j]));
        }
        poly_trim(&mut a);
    }
    a
}

fn poly_div_exact<F: FieldExt2>(a_in: &[F], b_in: &[F]) -> Vec<F> {
    let mut rem = a_in.to_vec();
    let mut b = b_in.to_vec();
    poly_trim(&mut rem);
    poly_trim(&mut b);
    let inv_lb = b.last().unwrap().inv();
    let mut quo = vec![F::ZERO; (rem.len() + 1).saturating_sub(b.len()).max(1)];
    while rem.len() >= b.len() && !(rem.len() == 1 && rem[0].is_zero()) {
        let fac = rem.last().unwrap().mul(inv_lb);
        let off = rem.len() - b.len();
        quo[off] = fac;
        for j in 0..b.len() {
            rem[off + j] = rem[off + j].sub(fac.mul(b[j]));
        }
        poly_trim(&mut rem);
    }
    poly_trim(&mut quo);
    quo
}

fn poly_gcd<F: FieldExt2>(a_in: &[F], b_in: &[F]) -> Vec<F> {
    let mut a = a_in.to_vec();
    let mut b = b_in.to_vec();
    poly_trim(&mut a);
    poly_trim(&mut b);
    while !(b.len() == 1 && b[0].is_zero()) {
        let r = poly_rem(&a, &b);
        a = b;
        b = r;
    }
    let inv_l = a.last().unwrap().inv();
    for x in a.iter_mut() {
        *x = x.mul(inv_l);
    }
    a
}

fn poly_powmod_limbs<F: FieldExt2>(base: &[F], exp: &[u64], modp: &[F]) -> Vec<F> {
    let mut res = vec![F::ONE];
    let mut b = poly_rem(base, modp);
    let mut started = false;
    for &word in exp.iter().rev() {
        if !started && word == 0 {
            continue;
        }
        let top = if started { 63 } else { 63 - word.leading_zeros() as usize };
        for bit in (0..=top).rev() {
            if started {
                res = poly_rem(&poly_mul(&res, &res), modp);
            }
            if ((word >> bit) & 1) != 0 {
                res = if started { poly_rem(&poly_mul(&res, &b), modp) } else { b.clone() };
                started = true;
            }
        }
        let _ = &mut b;
    }
    res
}

fn poly_mul_mod64<F: FieldExt2>(a: &[F; 64], b: &[F; 64], f_lo: &[F; 64]) -> [F; 64] {
    let mut prod = [F::ZERO; 127];
    for i in 0..64 {
        let ai = a[i];
        if ai.is_zero() {
            continue;
        }
        for j in 0..64 {
            prod[i + j] = prod[i + j].add(ai.mul(b[j]));
        }
    }
    for k in (64..127).rev() {
        let c = prod[k];
        if !c.is_zero() {
            let base = k - 64;
            for j in 0..64 {
                prod[base + j] = prod[base + j].sub(c.mul(f_lo[j]));
            }
        }
    }
    let mut out = [F::ZERO; 64];
    out.copy_from_slice(&prod[..64]);
    out
}

fn poly_mul_x_mod64<F: FieldExt2>(a: &[F; 64], f_lo: &[F; 64]) -> [F; 64] {
    let top = a[63];
    let mut out = [F::ZERO; 64];
    out[0] = top.mul(f_lo[0]).neg();
    for j in 1..64 {
        out[j] = a[j - 1].sub(top.mul(f_lo[j]));
    }
    out
}

/// Fast exact `X^(p^2) mod f_64(X)` via `g(X) = X^p mod f_64` and Brent–Kung Frobenius
/// composition `g^sigma(g(X)) mod f_64(X)` (exact for any monic degree-64 `f_64 in F_{p^2}[X]`).
fn poly_frobenius_p2_mod64<F: FieldExt2>(f_lo: &[F; 64]) -> [F; 64] {
    let p_limbs = F::prime_limbs_vec();
    let mut g = [F::ZERO; 64];
    g[0] = F::ONE;
    let mut started = false;
    for &word in p_limbs.iter().rev() {
        if !started && word == 0 {
            continue;
        }
        let top_bit = if started { 63 } else { 63 - word.leading_zeros() as usize };
        for bit in (0..=top_bit).rev() {
            if started {
                g = poly_mul_mod64(&g, &g, f_lo);
            }
            if ((word >> bit) & 1) != 0 {
                if started {
                    g = poly_mul_x_mod64(&g, f_lo);
                } else {
                    g = [F::ZERO; 64];
                    g[1] = F::ONE;
                    started = true;
                }
            }
        }
    }

    let mut pows = [[F::ZERO; 64]; 9];
    pows[0][0] = F::ONE;
    pows[1] = g;
    for k in 2..=8 {
        pows[k] = poly_mul_mod64(&pows[k - 1], &g, f_lo);
    }

    let mut acc = [F::ZERO; 64];
    for b in (0..8).rev() {
        if b < 7 {
            acc = poly_mul_mod64(&acc, &pows[8], f_lo);
        }
        for j in 0..8 {
            let c_conj = g[8 * b + j].conj();
            if !c_conj.is_zero() {
                for t in 0..64 {
                    acc[t] = acc[t].add(c_conj.mul(pows[j][t]));
                }
            }
        }
    }
    acc
}

fn poly_roots_fp2_monic64<F: FieldExt2>(f_lo: &[F; 64]) -> Vec<F> {
    let xp2 = poly_frobenius_p2_mod64(f_lo);
    let mut xp2_x = xp2.to_vec();
    xp2_x[1] = xp2_x[1].sub(F::ONE);
    poly_trim(&mut xp2_x);
    let mut f_full = Vec::with_capacity(65);
    f_full.extend_from_slice(f_lo);
    f_full.push(F::ONE);
    let g_rat = poly_gcd(&xp2_x, &f_full);

    let p = BigUint::from_limbs(F::prime_limbs_vec());
    let q_minus_1 = p.mul(&p).sub_checked(&BigUint::from_u64(1)).unwrap();
    // (p^2 - 1) / 2
    let (half_q, _) = q_minus_1.div_rem(&BigUint::from_u64(2));
    let half_limbs = half_q.limbs().to_vec();

    fn split_rec<F: FieldExt2>(poly: &[F], half_limbs: &[u64], seed: &mut u64, out: &mut Vec<F>) {
        let d = poly.len() - 1;
        if d == 0 {
            return;
        }
        if d == 1 {
            out.push(poly[0].mul(poly[1].inv()).neg());
            return;
        }
        if d == 2 {
            // Direct monic quadratic formula: X^2 + b X + c = 0 -> (-b +- sqrt(b^2 - 4c)) / 2
            let inv_a = poly[2].inv();
            let b = poly[1].mul(inv_a);
            let c = poly[0].mul(inv_a);
            let disc = b.sqr().sub(c.double().double());
            if let Some(sd) = disc.sqrt() {
                let inv2 = F::inv2();
                let r1 = b.neg().add(sd).mul(inv2);
                let r2 = b.neg().sub(sd).mul(inv2);
                out.push(r1);
                if r2 != r1 {
                    out.push(r2);
                }
                return;
            }
        }
        loop {
            *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let r_re = *seed >> 17;
            *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let r_im = *seed >> 17;
            let a = F::from_u64_pair(r_re, r_im);
            let mut h = poly_powmod_limbs(&[a, F::ONE], half_limbs, poly);
            h[0] = h[0].sub(F::ONE);
            poly_trim(&mut h);
            let g = poly_gcd(&h, poly);
            let dg = g.len() - 1;
            if dg > 0 && dg < d {
                let q = poly_div_exact(poly, &g);
                split_rec(&g, half_limbs, seed, out);
                split_rec(&q, half_limbs, seed, out);
                return;
            }
        }
    }

    let mut roots = Vec::new();
    let mut seed = 1337u64;
    split_rec(&g_rat, &half_limbs, &mut seed, &mut roots);
    roots.sort_by(|a, b| a.cmp_canonical(*b));
    roots.dedup();
    roots
}

/// Detailed telemetry from Tier-3 decompression.
#[derive(Clone, Debug)]
pub struct Tier3Stats {
    pub elim_backsub_muls: usize,
    pub elim_invs: usize,
    pub fallback_pivs: usize,
    pub n_rat_roots: usize,
    pub n_valid_h7_pts: usize,
}

/// Full Tier-3 algebraic decompression from `3` `F_{p^2}` ratios `(u_1, u_2, u_3)` (with `u_0 = 1`),
/// returning the canonically sorted, deduplicated list of all `F_{p^2}`-rational `H_7` fiber points!
pub fn decompress_tier3_candidates<F: FieldExt2>(
    coords3: &[F; 3],
) -> Option<(Vec<[F; 8]>, Tier3Stats)> {
    let tab = tier3_table();
    let mut active_rows = eval_recipes_t3(&tab.fmons, coords3, &tab.recipes908);
    let mut row_alive = [true; 908];
    let mut col_bits = vec![BitSet908::empty(); tab.n_cols];
    for (ri, r) in active_rows.iter().enumerate() {
        for &(c, _) in r {
            col_bits[c as usize].set(ri);
        }
    }

    let mut work_val = [F::ZERO; 1036];
    let mut work_stamp = [0u32; 1036];
    let mut cur_stamp = 0u32;
    let mut target_buf = Vec::with_capacity(908);
    let mut rset_buf = Vec::with_capacity(908);

    let mut n_muls = 0usize;
    let mut n_invs = 0usize;
    let mut fallback_pivs = 0usize;

    let replay_stage = |sched: &[(u16, u16)],
                        allowed_cols: &[usize],
                        active_rows: &mut [Vec<(u16, F)>],
                        row_alive: &mut [bool; 908],
                        col_bits: &mut [BitSet908],
                        work_val: &mut [F; 1036],
                        work_stamp: &mut [u32; 1036],
                        cur_stamp: &mut u32,
                        target_buf: &mut Vec<usize>,
                        rset_buf: &mut Vec<usize>,
                        n_muls: &mut usize,
                        n_invs: &mut usize,
                        fallback_pivs: &mut usize|
     -> Option<Vec<(u16, Vec<(u16, F)>)>> {
        let mut out_pivs = Vec::with_capacity(sched.len());
        for &(pr_h, pc_h) in sched {
            let pr_hu = pr_h as usize;
            let pc_hu = pc_h as usize;
            let has_hint = row_alive[pr_hu]
                && active_rows[pr_hu].iter().any(|&(c, _)| c as usize == pc_hu);
            let (pr, pc) = if has_hint {
                (pr_hu, pc_hu)
            } else {
                *fallback_pivs += 1;
                let mut best_sc = usize::MAX;
                let mut best_rc = None;
                for &c in allowed_cols {
                    let cd = col_bits[c].count();
                    if cd == 0 || cd - 1 > best_sc {
                        continue;
                    }
                    col_bits[c].collect_into(rset_buf);
                    let mut min_r = rset_buf[0];
                    let mut min_len = active_rows[min_r].len();
                    for &ri in &rset_buf[1..] {
                        let l = active_rows[ri].len();
                        if l < min_len {
                            min_len = l;
                            min_r = ri;
                        }
                    }
                    let sc = (cd - 1) * (min_len.saturating_sub(1));
                    if sc < best_sc {
                        best_sc = sc;
                        best_rc = Some((min_r, c));
                        if sc == 0 {
                            break;
                        }
                    }
                }
                best_rc?
            };

            row_alive[pr] = false;
            let prow = std::mem::take(&mut active_rows[pr]);
            let mut piv_v = F::ZERO;
            for &(c, v) in &prow {
                col_bits[c as usize].clear(pr);
                if c as usize == pc {
                    piv_v = v;
                }
            }
            if piv_v.is_zero() {
                return None;
            }
            let inv = piv_v.inv();
            *n_invs += 1;
            let mut pnorm: Vec<(u16, F)> = Vec::with_capacity(prow.len().saturating_sub(1));
            for &(c, v) in &prow {
                if c as usize != pc {
                    pnorm.push((c, v.mul(inv)));
                }
            }
            *n_muls += pnorm.len();

            col_bits[pc].collect_into(target_buf);
            col_bits[pc] = BitSet908::empty();
            for &tr in target_buf.iter() {
                if !row_alive[tr] {
                    continue;
                }
                *cur_stamp = cur_stamp.wrapping_add(1);
                let stamp = *cur_stamp;
                let trow = &mut active_rows[tr];
                let mut fac = F::ZERO;
                for &(c, v) in trow.iter() {
                    let cu = c as usize;
                    if cu == pc {
                        fac = v;
                    } else {
                        work_stamp[cu] = stamp;
                        work_val[cu] = v;
                    }
                }
                for &(jc, bv) in &pnorm {
                    let ju = jc as usize;
                    let prod = fac.mul(bv);
                    if work_stamp[ju] == stamp {
                        work_val[ju] = work_val[ju].sub(prod);
                    } else {
                        work_stamp[ju] = stamp;
                        work_val[ju] = prod.neg();
                        trow.push((jc, F::ZERO));
                        col_bits[ju].set(tr);
                    }
                }
                *n_muls += pnorm.len();
                let mut write_i = 0usize;
                for read_i in 0..trow.len() {
                    let cu = trow[read_i].0 as usize;
                    if cu == pc {
                        continue;
                    }
                    let nv = work_val[cu];
                    if !nv.is_zero() {
                        trow[write_i] = (cu as u16, nv);
                        write_i += 1;
                    } else {
                        col_bits[cu].clear(tr);
                    }
                }
                trow.truncate(write_i);
            }
            out_pivs.push((pc as u16, pnorm));
        }
        Some(out_pivs)
    };

    let hi_allowed: Vec<usize> = (0..tab.hi_count).collect();
    let lo_allowed: Vec<usize> = (tab.hi_count..tab.n_cols).filter(|&c| !tab.is_b64[c]).collect();
    let _hi_pivs = replay_stage(
        &tab.hi_sched,
        &hi_allowed,
        &mut active_rows,
        &mut row_alive,
        &mut col_bits,
        &mut work_val,
        &mut work_stamp,
        &mut cur_stamp,
        &mut target_buf,
        &mut rset_buf,
        &mut n_muls,
        &mut n_invs,
        &mut fallback_pivs,
    )?;
    // Verify ZERO top-degree leakage into remaining active rows
    for c in 0..tab.hi_count {
        if !col_bits[c].is_empty() {
            return None;
        }
    }
    let lo_pivs = replay_stage(
        &tab.lo_sched,
        &lo_allowed,
        &mut active_rows,
        &mut row_alive,
        &mut col_bits,
        &mut work_val,
        &mut work_stamp,
        &mut cur_stamp,
        &mut target_buf,
        &mut rset_buf,
        &mut n_muls,
        &mut n_invs,
        &mut fallback_pivs,
    )?;

    // Back-substitute lo_pivs into B_64
    let mut nf: Vec<Option<[F; 64]>> = vec![None; tab.n_cols];
    for (bi, &c) in tab.b64_cols.iter().enumerate() {
        let mut v = [F::ZERO; 64];
        v[bi] = F::ONE;
        nf[c as usize] = Some(v);
    }
    for (pc, pnorm) in lo_pivs.iter().rev() {
        let mut v = [F::ZERO; 64];
        for &(jc, pv) in pnorm {
            let nj = nf[jc as usize].as_ref()?;
            for k in 0..64 {
                let njk = nj[k];
                if !njk.is_zero() {
                    v[k] = v[k].sub(pv.mul(njk));
                    n_muls += 1;
                }
            }
        }
        nf[*pc as usize] = Some(v);
    }

    // Build 64x64 Stickelberger multiplication matrix Mx = M_{u_4^2}
    let mut mx = [[F::ZERO; 64]; 64];
    for j in 0..64 {
        let vec = nf[tab.mul_u4sq_cols[j] as usize].as_ref()?;
        for i in 0..64 {
            mx[i][j] = vec[i];
        }
    }

    // Krylov minimal polynomial f_64(X) on constant 1 in B_64
    let mut v = [F::ZERO; 64];
    v[tab.idx1] = F::ONE;
    let mut k_vecs = [[F::ZERO; 64]; 65];
    for step in 0..65 {
        k_vecs[step] = v;
        if step < 64 {
            let mut nv = [F::ZERO; 64];
            for i in 0..64 {
                let mut s = F::ZERO;
                for j in 0..64 {
                    if !v[j].is_zero() && !mx[i][j].is_zero() {
                        s = s.add(mx[i][j].mul(v[j]));
                    }
                }
                nv[i] = s;
            }
            v = nv;
        }
    }
    let mut a_mat = [[F::ZERO; 65]; 64];
    for i in 0..64 {
        for j in 0..64 {
            a_mat[i][j] = k_vecs[j][i];
        }
        a_mat[i][64] = k_vecs[64][i].neg();
    }
    for col in 0..64 {
        let piv = (col..64).find(|&r| !a_mat[r][col].is_zero())?;
        a_mat.swap(col, piv);
        let inv = a_mat[col][col].inv();
        for j in col..65 {
            a_mat[col][j] = a_mat[col][j].mul(inv);
        }
        for r in 0..64 {
            if r != col && !a_mat[r][col].is_zero() {
                let fac = a_mat[r][col];
                for j in col..65 {
                    let pv = a_mat[col][j];
                    a_mat[r][j] = a_mat[r][j].sub(fac.mul(pv));
                }
            }
        }
    }
    let mut f_lo = [F::ZERO; 64];
    for i in 0..64 {
        f_lo[i] = a_mat[i][64];
    }

    // Extract all F_{p^2}-rational roots of f_64(X)
    let rat_roots = poly_roots_fp2_monic64(&f_lo);

    // Recover all valid H_7(F_{p^2}) points in the fiber via left eigenvector of Mx
    let mut valid_pts: Vec<[F; 8]> = Vec::new();
    for &rt in &rat_roots {
        let mut m_eig = [[F::ZERO; 64]; 64];
        for i in 0..64 {
            for j in 0..64 {
                m_eig[i][j] = mx[j][i];
            }
            m_eig[i][i] = m_eig[i][i].sub(rt);
        }
        let mut piv_cols = Vec::with_capacity(64);
        let mut is_piv = [false; 64];
        let mut rr_i = 0usize;
        for col in 0..64 {
            if rr_i == 64 {
                break;
            }
            let Some(piv) = (rr_i..64).find(|&r| !m_eig[r][col].is_zero()) else { continue };
            m_eig.swap(rr_i, piv);
            let inv = m_eig[rr_i][col].inv();
            for j in col..64 {
                m_eig[rr_i][j] = m_eig[rr_i][j].mul(inv);
            }
            for r in 0..64 {
                if r != rr_i && !m_eig[r][col].is_zero() {
                    let fac = m_eig[r][col];
                    for j in col..64 {
                        let pv = m_eig[rr_i][j];
                        m_eig[r][j] = m_eig[r][j].sub(fac.mul(pv));
                    }
                }
            }
            piv_cols.push(col);
            is_piv[col] = true;
            rr_i += 1;
        }
        let free_cols: Vec<usize> = (0..64).filter(|&c| !is_piv[c]).collect();
        if free_cols.len() != 1 {
            continue;
        }
        let fc = free_cols[0];
        let mut v_eig = [F::ZERO; 64];
        v_eig[fc] = F::ONE;
        for (ri, &pc) in piv_cols.iter().enumerate() {
            v_eig[pc] = m_eig[ri][fc].neg();
        }
        if v_eig[tab.idx1].is_zero() {
            continue;
        }
        let inv_v1 = v_eig[tab.idx1].inv();
        let u4_sq = v_eig[tab.idx_u42].mul(inv_v1);
        let u45 = v_eig[tab.idx_u45].mul(inv_v1);
        let u46 = v_eig[tab.idx_u46].mul(inv_v1);
        let u47 = v_eig[tab.idx_u47].mul(inv_v1);
        let Some(u4_rt) = u4_sq.sqrt() else { continue };
        if u4_rt.is_zero() {
            continue;
        }
        for sgn in [0u8, 1u8] {
            let u4 = if sgn == 0 { u4_rt } else { u4_rt.neg() };
            let inv_u4 = u4.inv();
            let cand = [
                F::ONE,
                coords3[0],
                coords3[1],
                coords3[2],
                u4,
                u45.mul(inv_u4),
                u46.mul(inv_u4),
                u47.mul(inv_u4),
            ];
            if check_full10(&cand) {
                valid_pts.push(cand);
            }
        }
    }
    valid_pts.sort_by(|a, b| cmp_pt8(a, b));
    valid_pts.dedup();
    let stats = Tier3Stats {
        elim_backsub_muls: n_muls,
        elim_invs: n_invs,
        fallback_pivs,
        n_rat_roots: rat_roots.len(),
        n_valid_h7_pts: valid_pts.len(),
    };
    Some((valid_pts, stats))
}

/// Signer-side Tier-3 compression: returns `(coords3, tag)` where `tag < 128` is the exact
/// canonical index of `norm_p8(u)` in `decompress_tier3_candidates(&coords3)`.
pub fn compress_tier3_with_tag<F: FieldExt2>(u: &[F; 8]) -> Option<([F; 3], u8, Tier3Stats)> {
    let un = norm_p8(*u);
    let coords3 = compress_tier3(&un)?;
    let (cands, stats) = decompress_tier3_candidates(&coords3)?;
    if cands.len() > 128 {
        return None;
    }
    let pos = cands.iter().position(|c| *c == un)?;
    Some((coords3, pos as u8, stats))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{Fp2P83, P83_RSEED_MONT};
    use crate::theta_h7::superspecial_smooth_seed_from_rseed;

    #[test]
    fn test_i10_72_invariants_and_tier4_tier3_p83() {
        let basis = i10_72_basis();
        assert_eq!(basis.len(), 72);
        let total_terms: usize = basis.iter().map(|p| p.len()).sum();
        let min_terms = basis.iter().map(|p| p.len()).min().unwrap();
        let max_terms = basis.iter().map(|p| p.len()).max().unwrap();
        let max_c = basis.iter().flat_map(|p| p.iter().map(|&(_, c)| c.abs())).max().unwrap();
        assert_eq!((min_terms, max_terms, total_terms, max_c), (98, 180, 11_648, 12));

        // Test Tier-4 and Tier-3 bit-exact roundtrip on a smooth P83 point
        let mut u = superspecial_smooth_seed_from_rseed(P83_RSEED_MONT);
        u = step_h7(&u, 4, true).unwrap();
        u = step_h7(&u, 2, true).unwrap();
        let un = norm_p8(u);

        let c4 = compress_tier4(&un).unwrap();
        let (rec4, st4) = decompress_tier4(&c4).unwrap();
        assert_eq!(rec4, un);
        assert_eq!(st4.rank, 267);

        // Tampered Tier-4 coordinate must be rejected immediately (rank 268)
        let mut c4_bad = c4;
        c4_bad[0] = c4_bad[0].add(Fp2P83::ONE);
        assert!(decompress_tier4(&c4_bad).is_none());

        // Tier-3 exact roundtrip & tag selection
        let (c3, tag, st3) = compress_tier3_with_tag(&un).unwrap();
        assert_eq!(st3.fallback_pivs, 0);
        let (cands, _) = decompress_tier3_candidates(&c3).unwrap();
        assert_eq!(cands[tag as usize], un);
    }
}
