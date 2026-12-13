use crate::field_trait::FieldExt2;
use crate::theta3_pure::{norm_p8, wht8};

const PHASE_TABLE: [[u8; 8]; 8] = [
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 2, 1, 2, 3, 2, 1],
    [0, 3, 1, 0, 2, 3, 3, 0],
    [0, 0, 3, 1, 0, 2, 1, 1],
    [0, 2, 2, 2, 3, 1, 1, 1],
    [0, 3, 0, 3, 1, 0, 3, 2],
    [0, 1, 3, 2, 1, 0, 0, 1],
    [0, 2, 1, 3, 3, 3, 2, 2],
];

const PERM_G: [usize; 8] = [0, 3, 5, 6, 2, 1, 7, 4];

const P0_PACKED: [(u32, i8); 49] = [(0x020022,1),(0x800102,1),(0x004802,1),(0x120002,1),(0x800022,1),(0x000902,1),(0x104002,1),(0x08901b,2),(0x2080d3,2),(0x203283,2),(0x05a203,2),(0x65000b,2),(0x40064b,2),(0x0c1443,2),(0x20a21a,2),(0x2502c2,2),(0x44320a,2),(0x05844a,2),(0x68104a,2),(0x009652,2),(0x2c9082,2),(0x409029,-2),(0x208541,-2),(0x285201,-2),(0x068211,-2),(0xa40089,-2),(0x002a49,-2),(0x151041,-2),(0x051061,-2),(0x409109,-2),(0x20c441,-2),(0x2a1201,-2),(0x848211,-2),(0x240889,-2),(0x102249,-2),(0x00b099,2),(0x21a0c1,2),(0x613201,2),(0x458601,2),(0x6c0409,2),(0x080659,2),(0x0c10d1,2),(0x451218,6),(0x4484c8,6),(0x283448,6),(0x099250,6),(0x649090,6),(0x20a688,6),(0x2d2240,6)];
const P1_PACKED: [(u32, i8); 49] = [(0x020802,1),(0x004022,1),(0x900002,1),(0x020102,1),(0x000822,1),(0x804002,1),(0x100102,1),(0x048683,2),(0x00b40b,2),(0x2c200b,2),(0x298043,2),(0x01025b,2),(0x601213,2),(0x4410c3,2),(0x28860a,2),(0x21304a,2),(0x2c0252,2),(0x419242,2),(0x04129a,2),(0x649402,2),(0x04a0ca,2),(0x048a11,-2),(0x40d009,-2),(0x340089,-2),(0x228441,-2),(0x002269,-2),(0xa81201,-2),(0x051141,-2),(0x051841,-2),(0x04c211,-2),(0x509009,-2),(0x260089,-2),(0x208461,-2),(0x802249,-2),(0x281301,-2),(0x0ca601,2),(0x09b009,2),(0x2d0019,2),(0x618051,2),(0x4002d9,2),(0x601681,2),(0x0434c1,2),(0x250650,6),(0x40b250,6),(0x4c1288,6),(0x259480,6),(0x04a458,6),(0x68a208,6),(0x2910c8,6)];
const P2_PACKED: [(u32, i8); 49] = [(0x820002,1),(0x100802,1),(0x000122,1),(0x024002,1),(0x800802,1),(0x100022,1),(0x004102,1),(0x60a043,2),(0x4c8203,2),(0x0802cb,2),(0x01908b,2),(0x211603,2),(0x24041b,2),(0x043053,2),(0x60828a,2),(0x0d120a,2),(0x2014ca,2),(0x259012,2),(0x242642,2),(0x44805a,2),(0x08b242,2),(0xa08441,-2),(0x148211,-2),(0x002349,-2),(0x429009,-2),(0x281a01,-2),(0x2400a9,-2),(0x055041,-2),(0x851041,-2),(0x308441,-2),(0x048311,-2),(0x022249,-2),(0x409809,-2),(0x281221,-2),(0x244089,-2),(0x6880c1,2),(0x0d8281,2),(0x0106c9,2),(0x019419,2),(0x203611,2),(0x642019,2),(0x4c3041,2),(0x611448,6),(0x2c9410,6),(0x2422d0,6),(0x45a048,6),(0x489640,6),(0x288298,6),(0x053288,6)];

#[inline(always)]
fn mul_phase<F: FieldExt2>(v: F, q: u8) -> F {
    match q & 3 {
        0 => v,
        1 => v.mul_imag(),
        2 => v.neg(),
        _ => v.mul_neg_imag(),
    }
}

pub fn eval_p012<F: FieldExt2>(u: &[F; 8]) -> [F; 3] {
    let mut pows = [[F::ONE; 6]; 8];
    for k in 0..8 {
        let mut cur = F::ONE;
        for e in 1..6 {
            cur = cur.mul(u[k]);
            pows[k][e] = cur;
        }
    }
    let eval_comp = |comp: &[(u32, i8)]| -> F {
        let mut tot = F::ZERO;
        for &(w, c) in comp {
            let mut pr = F::ONE;
            for idx in 0..8 {
                let e = ((w >> (3 * idx)) & 7) as usize;
                if e != 0 {
                    pr = pr.mul(pows[idx][e]);
                }
            }
            tot = tot.add(pr.mul_i64(c as i64));
        }
        tot
    };
    [eval_comp(&P0_PACKED), eval_comp(&P1_PACKED), eval_comp(&P2_PACKED)]
}

pub fn check_4eq<F: FieldExt2>(u: &[F; 8]) -> bool {
    let v = eval_p012(u);
    if v[0] != v[1] || v[1] != v[2] {
        return false;
    }
    let hu = wht8(*u);
    let mut su = [F::ZERO; 8];
    for i in 0..8 {
        su[i] = hu[PERM_G[i]];
    }
    let w = eval_p012(&su);
    w[0] == w[1] && w[1] == w[2]
}

pub fn check_full10<F: FieldExt2>(u: &[F; 8]) -> bool {
    if !check_4eq(u) {
        return false;
    }
    for b_idx in [1usize, 2, 4] {
        let ph = PHASE_TABLE[b_idx];
        let mut tmp = [F::ZERO; 8];
        for a in 0..8 {
            tmp[a] = mul_phase(u[a], ph[a]);
        }
        let ht = wht8(tmp);
        let mut st = [F::ZERO; 8];
        for i in 0..8 {
            st[i] = ht[PERM_G[i]];
        }
        let w = eval_p012(&st);
        if w[0] != w[1] || w[1] != w[2] {
            return false;
        }
    }
    true
}

pub fn proj_eq8<F: FieldExt2>(a: &[F; 8], b: &[F; 8]) -> bool {
    let mut lead = None;
    for i in 0..8 {
        if !a[i].is_zero() || !b[i].is_zero() {
            if a[i].is_zero() || b[i].is_zero() {
                return false;
            }
            lead = Some(i);
            break;
        }
    }
    let Some(l) = lead else { return true; };
    for i in (l + 1)..8 {
        if a[i].mul(b[l]) != b[i].mul(a[l]) {
            return false;
        }
    }
    true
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
pub enum WeilOp3 {
    HS(u8),
    A([[u8; 3]; 3]),
    U([[u8; 3]; 3]),
    L([[u8; 3]; 3]),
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

pub fn mat6_mul_f2(a: &[[u8; 6]; 6], b: &[[u8; 6]; 6]) -> [[u8; 6]; 6] {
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

pub fn decompose_sp6_f2(m_in: &[[u8; 6]; 6]) -> Vec<WeilOp3> {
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
                out[x] = mul_phase(vec[x], quad);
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

pub fn apply_weil_sp6<F: FieldExt2>(ops: &[WeilOp3], vec: [F; 8]) -> [F; 8] {
    let mut cur = vec;
    for op in ops.iter().rev() {
        cur = apply_weil_op_3d(op, cur);
    }
    cur
}

pub fn std_h7_bflat_e0() -> [[u8; 6]; 6] {
    [
        [1, 1, 0, 1, 0, 0],
        [1, 0, 1, 0, 1, 0],
        [0, 1, 0, 0, 0, 1],
        [0, 0, 0, 1, 0, 0],
        [0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 1],
    ]
}

#[inline]
pub fn symp_dot_f2(u: &[u8], v: &[u8], g: usize) -> u8 {
    let mut s = 0u8;
    for i in 0..g {
        s ^= (u[i] & v[g + i]) ^ (u[g + i] & v[i]);
    }
    s & 1
}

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
        let mut ok_gram = true;
        'gchk: for i in 0..3 {
            for j in 3..6 {
                if symp_dot_f2(&b_s[i], &b_s[j], 3) != symp_dot_f2(&c_flat[i], &c_flat[j], 3) {
                    ok_gram = false;
                    break 'gchk;
                }
            }
        }
        if !ok_gram {
            continue;
        }
        let mut b_mat = [[0u8; 6]; 6];
        for r in 0..6 {
            for c in 0..6 {
                b_mat[r][c] = b_s[c][r];
            }
        }
        let m6 = mat6_mul_f2(&b_mat, &c_inv);
        let ops6 = decompose_sp6_f2(&m6);
        let cand_v = norm_p8(apply_weil_sp6(&ops6, *th_raw));
        if check_full10(&cand_v) {
            return Some(cand_v);
        }
    }
    None
}
