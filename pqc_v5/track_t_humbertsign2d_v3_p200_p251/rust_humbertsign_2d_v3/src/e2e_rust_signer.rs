// e2e_rust_signer.rs
// Track N: Complete Standalone Pure-Safe-Rust End-to-End `HumbertSign-2D v2`
//   `keygen_rust` + `sign_rust` + Wire Codec (pk = 68 B, sig = 139 B, total = 207 B, ZERO fs_xor_pad!)
//   ZERO unsafe blocks, ZERO external crates, ZERO Python in the signing path!

use std::cmp::Ordering;
use std::time::Instant;

use crate::field_trait::FieldExt2;
use super::h5_jac_weil::{
    build_canonical_o5_basis, build_theta_to_kummer_cf_matrix, clebsch_abcd_from_poly,
    find_all_roots_fp2_safe, g2_theta_to_rosenhain, h5_sextic_coeffs, igusa_j123_from_poly,
    invert_clebsch_to_ab_candidates, mat4_vec, poly_from_rosenhain, proj_eq4,
    CanonicalBasis, CanonicalParams, Div, H5Jac, Poly,
};
use super::kani4d_verifier::{
    apply_u_phases, apply_weil_sp8, batch_inv_16, batch_inv_32,
    build_symp_matrix_for_kernel, decompose_sp8_f2, extract_product_factors,
    fiat_shamir_challenge_2d_v2, find_splitting_sp8, hadamard_16, hadamard_16_lazy,
    mat4_trans_f2, mul_16, mul_16_lazy_canon, norm_proj_16, optimal_tree_split,
    precompute_u_phases, run_4d_kani_product_ver, solve_f2_linear_u64, solve_f2_linear_u64_stack,
    sqr_16, theta4_double_fast, Mat4F2, Sig2Dv2, Theta4D, WeilOp, E_VER_BASE,
};
use crate::o5_signer_core::{
    fast_fp_lll_8d, find_short_resp_and_aux_prime_rs, hnf_z8, o0_to_2x, q_conj_2x,
    q_gram_entry_2x, q_mul_2x, q_nrd_2x, q_scale_o5_2x, solve_s2s_o5_prime, tonelli_shanks,
    x2_to_o0, Vec8, BI, O5,
};
use crate::shake256::shake256;
use crate::t2_ferrari::{
    ferrari_sorted_branches, is_origin, on_kummer_cf, r5_coeffs, t2_step_with_back, PhiStep,
};
use crate::u256::{
    compress_o5_matrix, decompress_o5_matrix, extract_o5_matrix_2x2, mat4_inv_mod_2k,
    mat4_mul_mod_2k, o5_det_mod, o5_from_bi_mod, o5_hensel_sqrt_mod_2_256, o5_inv_mod_2k,
    o5_mul_mod, o5_mul_phi_mod, pack_3_o5_entries, O5Mod, U256,
};

pub type F2 = super::F2;
pub type EcPt = Option<(F2, F2)>;
pub type EcPt4 = [EcPt; 4];

// ============================================================================
// 1. Deterministic SHAKE256 PRNG (Zero External Crates)
// ============================================================================

pub struct ShakeRng {
    seed: Vec<u8>,
    ctr: u64,
    buf: Vec<u8>,
    pos: usize,
}

impl ShakeRng {
    pub fn new(domain: &[u8], seed: &[u8]) -> Self {
        let mut s = Vec::with_capacity(domain.len() + seed.len());
        s.extend_from_slice(domain);
        s.extend_from_slice(seed);
        Self { seed: s, ctr: 0, buf: Vec::new(), pos: 0 }
    }

    fn refill(&mut self) {
        let mut inp = Vec::with_capacity(self.seed.len() + 8);
        inp.extend_from_slice(&self.seed);
        inp.extend_from_slice(&self.ctr.to_le_bytes());
        self.ctr += 1;
        self.buf = shake256(&inp, 136);
        self.pos = 0;
    }

    pub fn next_u64(&mut self) -> u64 {
        if self.pos + 8 > self.buf.len() {
            self.refill();
        }
        let mut arr = [0u8; 8];
        arr.copy_from_slice(&self.buf[self.pos..self.pos + 8]);
        self.pos += 8;
        u64::from_le_bytes(arr)
    }

    pub fn next_u256(&mut self) -> U256 {
        U256([
            self.next_u64(),
            self.next_u64(),
            self.next_u64(),
            self.next_u64(),
        ])
    }

    pub fn next_fp2(&mut self) -> F2 {
        let top_mask = {
            let p3 = F2::P_LIMBS[3];
            if p3 == 0 {
                0
            } else {
                let bits = 64 - p3.leading_zeros();
                if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 }
            }
        };
        let mut sample_limbs = || -> [u64; 4] {
            loop {
                let l = [
                    self.next_u64(),
                    self.next_u64(),
                    self.next_u64(),
                    self.next_u64() & top_mask,
                ];
                let p = F2::P_LIMBS;
                if (l[3], l[2], l[1], l[0]) < (p[3], p[2], p[1], p[0]) {
                    return l;
                }
            }
        };
        loop {
            let a = sample_limbs();
            let b = sample_limbs();
            if let Some(v) = F2::from_raw_limbs_pair(a, b) {
                return v;
            }
        }
    }
}

// ============================================================================
// 2. Wire Serialization / Deserialization (Generic for 25B/32B limbs!)
// ============================================================================

pub fn fp2_from_wire_bytes(b: &[u8]) -> Option<F2> {
    F2::from_wire_bytes(b)
}

pub fn serialize_pk_wire(pk_a: F2, pk_b: F2) -> Vec<u8> {
    let mut out = Vec::with_capacity(2 * F2::BYTE_LEN);
    out.extend_from_slice(&pk_a.to_bytes_vec());
    out.extend_from_slice(&pk_b.to_bytes_vec());
    out
}

pub fn deserialize_pk_wire(wire: &[u8]) -> Option<(F2, F2)> {
    let bl = F2::BYTE_LEN;
    if wire.len() != 2 * bl {
        return None;
    }
    Some((fp2_from_wire_bytes(&wire[0..bl])?, fp2_from_wire_bytes(&wire[bl..2 * bl])?))
}

pub fn serialize_sig_wire(sig: &Sig2Dv2) -> Vec<u8> {
    let mut out = Vec::with_capacity(1 + 2 * F2::BYTE_LEN + sig.m_compressed.len() + sig.dual_ch.len());
    out.push(sig.hdr);
    out.extend_from_slice(&sig.auxp_a.to_bytes_vec());
    out.extend_from_slice(&sig.auxp_b.to_bytes_vec());
    out.extend_from_slice(&sig.m_compressed);
    out.extend_from_slice(&sig.dual_ch);
    out
}

pub fn deserialize_sig_wire(wire: &[u8], l_ch: usize) -> Option<Sig2Dv2> {
    let bl = F2::BYTE_LEN;
    let dual_len = (2 * l_ch + 7) / 8;
    if wire.len() < 1 + 2 * bl + dual_len {
        return None;
    }
    let hdr = wire[0];
    let auxp_a = fp2_from_wire_bytes(&wire[1..1 + bl])?;
    let auxp_b = fp2_from_wire_bytes(&wire[1 + bl..1 + 2 * bl])?;
    let m_end = wire.len() - dual_len;
    let m_compressed = wire[1 + 2 * bl..m_end].to_vec();
    let dual_ch = wire[m_end..].to_vec();
    Some(Sig2Dv2 { hdr, auxp_a, auxp_b, m_compressed, dual_ch })
}

// ============================================================================
// 3. Complete O_5, O_5[i], Quaternion Ideal & Fractional Lattice Primitives
// ============================================================================

fn o5_neg(x: &O5) -> O5 {
    O5 { a: x.a.neg(), b: x.b.neg() }
}

fn o5_scale_i64(k: i64, x: &O5) -> O5 {
    let kb = BI::from_i64(k);
    O5 { a: x.a.mul(&kb), b: x.b.mul(&kb) }
}

fn o5_quat_to_2x(x: &O5, y: &O5, z: &O5, w: &O5) -> Vec8 {
    [
        x.a.shl(1), x.b.shl(1),
        y.a.shl(1), y.b.shl(1),
        z.a.shl(1), z.b.shl(1),
        w.a.shl(1), w.b.shl(1),
    ]
}

fn q_div_o5_exact_2x(v: &Vec8, nu: &O5) -> Option<Vec8> {
    let mut out: Vec8 = std::array::from_fn(|_| BI::zero());
    for t in 0..4 {
        let c = O5 { a: v[2 * t].clone(), b: v[2 * t + 1].clone() };
        let q = c.div_exact(nu)?;
        out[2 * t] = q.a;
        out[2 * t + 1] = q.b;
    }
    x2_to_o0(&out)?;
    Some(out)
}

fn in_hnf_z8(v: &Vec8, h: &[Vec8; 8]) -> bool {
    let mut r = v.clone();
    for c in 0..8 {
        let piv = &h[c][c];
        let Some(q) = r[c].div_exact(piv) else { return false };
        if !q.is_zero() {
            for j in c..8 {
                r[j] = r[j].sub(&q.mul(&h[c][j]));
            }
        }
    }
    true
}

fn hnf_index(h: &[Vec8; 8]) -> BI {
    let mut idx = BI::one();
    for i in 0..8 {
        idx = idx.mul(&h[i][i]);
    }
    idx
}

fn ideal_is_primitive_2(h: &[Vec8; 8]) -> bool {
    for row in h {
        for x in row {
            if x.is_odd() {
                return true;
            }
        }
    }
    false
}

fn o0_basis_2x() -> [Vec8; 8] {
    std::array::from_fn(|i| {
        let mut u: Vec8 = std::array::from_fn(|_| BI::zero());
        u[i] = BI::one();
        o0_to_2x(&u)
    })
}

fn make_left_ideal_o0(nu: &O5, alpha_2x: &Vec8, p: &BI) -> [Vec8; 8] {
    let basis = o0_basis_2x();
    let mut rows = Vec::with_capacity(16);
    for e in &basis {
        rows.push(x2_to_o0(&q_scale_o5_2x(nu, e)).expect("scale_o5 in O_0"));
    }
    for e in &basis {
        rows.push(x2_to_o0(&q_mul_2x(e, alpha_2x, p)).expect("mul in O_0"));
    }
    hnf_z8(&rows)
}

fn left_ideal_mul_right_elt(h: &[Vec8; 8], beta_2x: &Vec8, den_o5: &O5, p: &BI) -> Option<[Vec8; 8]> {
    let mut rows = Vec::with_capacity(8);
    for row in h {
        let v = o0_to_2x(row);
        let prod = q_mul_2x(&v, beta_2x, p);
        let q = q_div_o5_exact_2x(&prod, den_o5)?;
        rows.push(x2_to_o0(&q)?);
    }
    Some(hnf_z8(&rows))
}

// Fractional lattice (H, den) representing (1 / den) * span_Z(H) in Q * O_0.
type Lat = ([Vec8; 8], BI);

fn lat_normalize(rows: &[Vec8], den: BI) -> Lat {
    let mut h = hnf_z8(rows);
    let mut g = den.abs();
    'outer: for row in &h {
        for x in row {
            if !x.is_zero() {
                g = g.gcd(x);
                if g == BI::one() {
                    break 'outer;
                }
            }
        }
    }
    if g != BI::one() {
        for row in &mut h {
            for x in row {
                *x = x.div_exact(&g).unwrap();
            }
        }
        let d_new = den.div_exact(&g).unwrap();
        (h, d_new)
    } else {
        (h, den)
    }
}

fn lat_contains(elem_o0: &Vec8, elem_den: &BI, lat: &Lat) -> bool {
    let (h, d) = lat;
    let g = d.gcd(elem_den);
    let m_e = d.div_exact(&g).unwrap();
    let m_h = elem_den.div_exact(&g).unwrap();
    let scaled: Vec8 = std::array::from_fn(|i| elem_o0[i].mul(&m_e));
    if m_h == BI::one() {
        return in_hnf_z8(&scaled, h);
    }
    let h_s: [Vec8; 8] = std::array::from_fn(|r| std::array::from_fn(|c| h[r][c].mul(&m_h)));
    in_hnf_z8(&scaled, &h_s)
}

fn lat_subset(lat1: &Lat, lat2: &Lat) -> bool {
    for row in &lat1.0 {
        if !lat_contains(row, &lat1.1, lat2) {
            return false;
        }
    }
    true
}

fn lat_scale_int(k: u64, lat: &Lat) -> Lat {
    let kb = BI::from_u64(k);
    let g = kb.gcd(&lat.1);
    let k2 = kb.div_exact(&g).unwrap();
    let d2 = lat.1.div_exact(&g).unwrap();
    if k2 == BI::one() {
        (lat.0.clone(), d2)
    } else {
        let h2: [Vec8; 8] = std::array::from_fn(|r| std::array::from_fn(|c| lat.0[r][c].mul(&k2)));
        (h2, d2)
    }
}

fn lat_conj(lat: &Lat) -> Lat {
    let rows: Vec<Vec8> = lat.0.iter().map(|r| x2_to_o0(&q_conj_2x(&o0_to_2x(r))).unwrap()).collect();
    lat_normalize(&rows, lat.1.clone())
}

fn lat_mul(lat1: &Lat, lat2: &Lat, p: &BI) -> Lat {
    let v1: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&lat1.0[i]));
    let v2: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&lat2.0[i]));
    let mut rows = Vec::with_capacity(64);
    for a in &v1 {
        for b in &v2 {
            rows.push(x2_to_o0(&q_mul_2x(a, b, p)).unwrap());
        }
    }
    lat_normalize(&rows, lat1.1.mul(&lat2.1))
}

fn lat_mul_right_elt(lat: &Lat, elt_2x: &Vec8, elt_den_o5: &O5, p: &BI) -> Lat {
    let mut q_den = elt_den_o5.norm();
    let mut c_den = elt_den_o5.gal();
    if q_den.neg {
        q_den = q_den.neg();
        c_den = o5_neg(&c_den);
    }
    let elt_scaled = q_scale_o5_2x(&c_den, elt_2x);
    let mut rows = Vec::with_capacity(8);
    for r in &lat.0 {
        let prod = q_mul_2x(&o0_to_2x(r), &elt_scaled, p);
        rows.push(x2_to_o0(&prod).unwrap());
    }
    lat_normalize(&rows, lat.1.mul(&q_den))
}

fn right_order_of_o0_ideal(h_i: &[Vec8; 8], norm_i: &O5, p: &BI) -> Lat {
    let lat_i = (h_i.clone(), BI::one());
    let lat_bar_i = lat_conj(&lat_i);
    let prod = lat_mul(&lat_bar_i, &lat_i, p);
    let one_2x = o5_quat_to_2x(&O5::of_bi(BI::one()), &O5::zero(), &O5::zero(), &O5::zero());
    lat_mul_right_elt(&prod, &one_2x, norm_i, p)
}

/// Direct 16-row construction of H'_aux_0 = H_ch * I'_aux = H_ch * q_o5 + H_ch * (delta_2x / den_o)!
/// Exploits H_ch * O_ch == H_ch to eliminate I'_aux HNF AND 64-product lat_mul (~10x faster per trial!).
fn build_h_auxp_0_direct(
    h_ch: &[Vec8; 8],
    e_ch: usize,
    o_ch: &Lat,
    q_o5: &O5,
    q_rat: &BI,
    p: &BI,
    rng: &mut ShakeRng,
) -> Option<[Vec8; 8]> {
    let (h_o, den_o) = o_ch;
    let inv_b = q_o5.b.mod_inv(q_rat)?;
    let phi_q = q_o5.a.neg().mul(&inv_b).rem_pos(q_rat);
    let o5_mod_q = |v: &O5| -> BI { v.a.add(&v.b.mul(&phi_q)).rem_pos(q_rat) };
    let o_2x: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&h_o[i]));
    let h_ch_2x: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&h_ch[i]));
    let four = BI::from_u64(4);
    let target_idx = BI::pow2(4 * e_ch).mul(&q_rat.sqr());
    let den_o_o5 = O5::of_bi(den_o.clone());

    let mut base_q_rows = Vec::with_capacity(8);
    for v_ch in &h_ch_2x {
        base_q_rows.push(x2_to_o0(&q_scale_o5_2x(q_o5, v_ch))?);
    }

    for _ in 0..100 {
        let c1: [BI; 8] = std::array::from_fn(|_| BI::from_u64(rng.next_u64() & 0xffff));
        let c2: [BI; 8] = std::array::from_fn(|_| BI::from_u64(rng.next_u64() & 0xffff));
        let mut x: Vec8 = std::array::from_fn(|_| BI::zero());
        let mut y: Vec8 = std::array::from_fn(|_| BI::zero());
        for i in 0..8 {
            for k in 0..8 {
                x[k] = x[k].add(&c1[i].mul(&o_2x[i][k]));
                y[k] = y[k].add(&c2[i].mul(&o_2x[i][k]));
            }
        }
        let nx = o5_mod_q(&q_nrd_2x(&x, p));
        let delta = if nx.is_zero() {
            x
        } else {
            let ny = o5_mod_q(&q_nrd_2x(&y, p));
            let xpy: Vec8 = std::array::from_fn(|k| x[k].add(&y[k]));
            let nxy = o5_mod_q(&q_nrd_2x(&xpy, p)).sub(&nx).sub(&ny).rem_pos(q_rat);
            let disc = nxy.sqr().sub(&four.mul(&nx).mul(&ny)).rem_pos(q_rat);
            let Some(sd) = tonelli_shanks(&disc, q_rat) else { continue };
            let Some(inv_2nx) = nx.shl(1).mod_inv(q_rat) else { continue };
            let u = nxy.neg().add(&sd).mul(&inv_2nx).rem_pos(q_rat);
            let mut cand: Vec8 = std::array::from_fn(|_| BI::zero());
            for i in 0..8 {
                let wi = u.mul(&c1[i]).add(&c2[i]).rem_pos(q_rat);
                for k in 0..8 {
                    cand[k] = cand[k].add(&wi.mul(&o_2x[i][k]));
                }
            }
            if !o5_mod_q(&q_nrd_2x(&cand, p)).is_zero() {
                continue;
            }
            cand
        };

        let mut rows = Vec::with_capacity(16);
        rows.extend_from_slice(&base_q_rows);
        let mut ok = true;
        for v_ch in &h_ch_2x {
            let prod = q_mul_2x(v_ch, &delta, p);
            let Some(q_v) = q_div_o5_exact_2x(&prod, &den_o_o5) else {
                ok = false;
                break;
            };
            let Some(r_o0) = x2_to_o0(&q_v) else {
                ok = false;
                break;
            };
            rows.push(r_o0);
        }
        if !ok {
            continue;
        }
        let h_auxp_0 = hnf_z8(&rows);
        if hnf_index(&h_auxp_0) == target_idx {
            return Some(h_auxp_0);
        }
    }
    None
}

// ---- O_5[i] Arithmetic & Enhanced Sum-of-Two-Squares Solver ----

type O5I = [BI; 4];

fn o5i_mul(u: &O5I, v: &O5I) -> O5I {
    let ua = O5 { a: u[0].clone(), b: u[1].clone() };
    let ub = O5 { a: u[2].clone(), b: u[3].clone() };
    let va = O5 { a: v[0].clone(), b: v[1].clone() };
    let vb = O5 { a: v[2].clone(), b: v[3].clone() };
    let x = ua.mul(&va).sub(&ub.mul(&vb));
    let y = ua.mul(&vb).add(&ub.mul(&va));
    [x.a, x.b, y.a, y.b]
}

const SMALL_SPLIT_PRIMES: [u64; 20] = [
    13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197,
];

struct SmallSplitPrimeCache {
    entries: Vec<(u64, Vec<(O5, O5I)>, Option<(u64, u64)>)>,
}

impl SmallSplitPrimeCache {
    fn new() -> Self {
        let mut entries = Vec::with_capacity(SMALL_SPLIT_PRIMES.len());
        for &q in &SMALL_SPLIT_PRIMES {
            // Rational representation q = a^2 + b^2
            let mut rat_ab = None;
            for a in 1..q {
                let b2 = q - a * a;
                if b2 == 0 {
                    break;
                }
                let b = (b2 as f64).sqrt().round() as u64;
                if b * b == b2 {
                    rat_ab = Some((a, b));
                    break;
                }
            }
            let mut o5_pis = Vec::new();
            if q % 5 == 1 || q % 5 == 4 {
                let lim = (((q as f64).sqrt() * 2.5) as i64) + 5;
                'search: for a in 1..lim {
                    for b in -lim..lim {
                        if a * a - a * b - b * b == (q as i64) && (2 * a - b) > 0 {
                            let pi_q = O5 { a: BI::from_i64(a), b: BI::from_i64(b) };
                            if let Some((x0, y0)) = solve_s2s_o5_prime(&pi_q) {
                                o5_pis.push((pi_q, [x0.a, x0.b, y0.a, y0.b]));
                                if o5_pis.len() == 2 {
                                    break 'search;
                                }
                            }
                        }
                    }
                }
            }
            entries.push((q, o5_pis, rat_ab));
        }
        Self { entries }
    }
}

fn solve_s2s_o5_enhanced(r_in: &O5, cache: &SmallSplitPrimeCache) -> Option<(O5, O5)> {
    if !r_in.is_tot_pos() {
        return None;
    }
    let mut z_acc: O5I = [BI::one(), BI::zero(), BI::zero(), BI::zero()];
    let mut cur = r_in.clone();

    // Strip 2 = 1^2 + 1^2
    let z_2: O5I = [BI::one(), BI::zero(), BI::one(), BI::zero()];
    while !cur.a.is_odd() && !cur.b.is_odd() {
        cur = O5 { a: cur.a.shr_mag(1), b: cur.b.shr_mag(1) };
        z_acc = o5i_mul(&z_acc, &z_2);
    }
    // Strip 3 = (1+phi)^2 + phi^2
    let three = BI::from_u64(3);
    let z_3: O5I = [BI::one(), BI::one(), BI::zero(), BI::one()];
    while cur.a.rem_u64(3) == 0 && cur.b.rem_u64(3) == 0 {
        cur = O5 { a: cur.a.div_exact(&three).unwrap(), b: cur.b.div_exact(&three).unwrap() };
        z_acc = o5i_mul(&z_acc, &z_3);
    }
    // Strip pi_5 = (3, 1) and bar(pi_5) = (2, -1)
    let pi5 = O5 { a: BI::from_u64(3), b: BI::one() };
    let pi5_bar = O5 { a: BI::from_u64(2), b: BI::from_i64(-1) };
    let z_pi5: O5I = [BI::one(), BI::one(), BI::one(), BI::zero()];
    let z_pi5b: O5I = [BI::zero(), BI::one(), BI::one(), BI::zero()];
    while cur.norm().rem_u64(5) == 0 {
        if let Some(nxt) = cur.div_exact(&pi5) {
            cur = nxt;
            z_acc = o5i_mul(&z_acc, &z_pi5);
        } else {
            cur = cur.div_exact(&pi5_bar)?;
            z_acc = o5i_mul(&z_acc, &z_pi5b);
        }
    }

    let mut q_cur = cur.norm();
    for &q in &[11u64, 19, 31, 59, 71, 79] {
        if q_cur.rem_u64(q) == 0 {
            let mut v = 0usize;
            let mut tmp = q_cur.clone();
            let qb = BI::from_u64(q);
            while tmp.rem_u64(q) == 0 {
                tmp = tmp.div_exact(&qb).unwrap();
                v += 1;
            }
            if (v & 1) == 1 {
                return None;
            }
        }
    }

    for (q, o5_pis, rat_ab) in &cache.entries {
        let q2_bi = BI::from_u64(q * q);
        if q_cur.cmp_mag(&q2_bi) == Ordering::Less {
            break;
        }
        if q_cur.rem_u64(*q) != 0 {
            continue;
        }
        let qb = BI::from_u64(*q);
        while q_cur.rem_u64(*q) == 0 {
            if cur.a.rem_u64(*q) == 0 && cur.b.rem_u64(*q) == 0 {
                if let Some((ra, rb)) = rat_ab {
                    cur = O5 { a: cur.a.div_exact(&qb).unwrap(), b: cur.b.div_exact(&qb).unwrap() };
                    let zq: O5I = [BI::from_u64(*ra), BI::zero(), BI::from_u64(*rb), BI::zero()];
                    z_acc = o5i_mul(&z_acc, &zq);
                    q_cur = q_cur.div_exact(&q2_bi).unwrap();
                    continue;
                }
            }
            if o5_pis.is_empty() {
                break;
            }
            let mut hit = false;
            for (pi_q, z_pi) in o5_pis {
                if let Some(nxt) = cur.div_exact(pi_q) {
                    cur = nxt;
                    z_acc = o5i_mul(&z_acc, z_pi);
                    q_cur = q_cur.div_exact(&qb).unwrap();
                    hit = true;
                    break;
                }
            }
            if !hit {
                break;
            }
        }
    }

    let u_unit = O5 { a: BI::one(), b: BI::one() };
    let u_inv = O5 { a: BI::zero(), b: BI::one() };
    if q_cur == BI::one() {
        let (mut unit, k_u) = cur.balance_tot_pos();
        if unit != O5::of_bi(BI::one()) {
            return None;
        }
        let _ = &mut unit;
        let x0 = O5 { a: z_acc[0].clone(), b: z_acc[1].clone() };
        let y0 = O5 { a: z_acc[2].clone(), b: z_acc[3].clone() };
        // cur * eps^{k_u} = 1 => cur = eps^{-k_u} = u^{-2*k_u}
        let fac = if k_u >= 0 { u_inv.pow_u(k_u as usize) } else { u_unit.pow_u((-k_u) as usize) };
        let x = x0.mul(&fac);
        let y = y0.mul(&fac);
        if x.mul(&x).add(&y.mul(&y)) == *r_in {
            return Some((x, y));
        }
        return None;
    }
    if q_cur.d.is_empty() || (q_cur.d[0] & 3) != 1 || !q_cur.is_probable_prime() {
        return None;
    }
    // Balance cur before calling solve_s2s_o5_prime so 4D LLL always succeeds cleanly!
    let (cur_bal, k_bal) = cur.balance_tot_pos();
    let (mut x0, mut y0) = solve_s2s_o5_prime(&cur_bal)?;
    if k_bal != 0 {
        let fac = if k_bal > 0 { u_inv.pow_u(k_bal as usize) } else { u_unit.pow_u((-k_bal) as usize) };
        x0 = x0.mul(&fac);
        y0 = y0.mul(&fac);
    }
    let z = o5i_mul(&z_acc, &[x0.a, x0.b, y0.a, y0.b]);
    let x = O5 { a: z[0].clone(), b: z[1].clone() };
    let y = O5 { a: z[2].clone(), b: z[3].clone() };
    if x.mul(&x).add(&y.mul(&y)) == *r_in {
        Some((x, y))
    } else {
        None
    }
}

// ============================================================================
// 4. Generalized Brahmagupta-O_5 Qlapoti Solver (c = 115, ZERO c<=11 Barrier!)
// ============================================================================

type Vec4 = [BI; 4];

fn hnf_z4(mut rows: [Vec4; 4]) -> [Vec4; 4] {
    let mut piv_row = 0usize;
    for col in 0..4 {
        loop {
            let mut best_idx: Option<usize> = None;
            for r in piv_row..4 {
                if !rows[r][col].is_zero() {
                    let take = match best_idx {
                        None => true,
                        Some(bi) => rows[r][col].cmp_mag(&rows[bi][col]) == Ordering::Less,
                    };
                    if take {
                        best_idx = Some(r);
                    }
                }
            }
            let bi = best_idx.expect("rank < 4 in hnf_z4");
            rows.swap(piv_row, bi);
            if rows[piv_row][col].neg {
                for c in col..4 {
                    rows[piv_row][c] = rows[piv_row][c].neg();
                }
            }
            let piv = rows[piv_row][col].clone();
            let mut reduced_any = false;
            for r in (piv_row + 1)..4 {
                if !rows[r][col].is_zero() {
                    let (q, _) = rows[r][col].div_rem_euclid(&piv);
                    for c in col..4 {
                        rows[r][c] = rows[r][c].sub(&q.mul(&rows[piv_row][c]));
                    }
                    if !rows[r][col].is_zero() {
                        reduced_any = true;
                    }
                }
            }
            if !reduced_any {
                break;
            }
        }
        let piv = rows[piv_row][col].clone();
        for r in 0..piv_row {
            let (q, _) = rows[r][col].div_rem_euclid(&piv);
            if !q.is_zero() {
                for c in col..4 {
                    rows[r][c] = rows[r][c].sub(&q.mul(&rows[piv_row][c]));
                }
            }
        }
        piv_row += 1;
    }
    rows
}

fn gram_z4(u: &Vec4, v: &Vec4) -> BI {
    let fdot = |a0: &BI, a1: &BI, b0: &BI, b1: &BI| -> BI {
        a0.mul(b0).shl(1).sub(&a0.mul(b1).add(&a1.mul(b0))).add(&a1.mul(b1).mul(&BI::from_u64(3)))
    };
    fdot(&u[0], &u[1], &v[0], &v[1]).add(&fdot(&u[2], &u[3], &v[2], &v[3]))
}

fn exact_integer_lll_4d(mut b: [Vec4; 4]) -> [Vec4; 4] {
    let mut g: [[BI; 4]; 4] = std::array::from_fn(|i| std::array::from_fn(|j| gram_z4(&b[i], &b[j])));
    let mut d: [BI; 5] = std::array::from_fn(|_| BI::one());
    let mut lam: [[BI; 4]; 4] = std::array::from_fn(|_| std::array::from_fn(|_| BI::zero()));
    let recomp = |g: &[[BI; 4]; 4], d: &mut [BI; 5], lam: &mut [[BI; 4]; 4]| {
        d[0] = BI::one();
        for i in 0..4 {
            for j in 0..=i {
                let mut u = g[i][j].clone();
                for k in 0..j {
                    u = d[k + 1].mul(&u).sub(&lam[i][k].mul(&lam[j][k])).div_exact(&d[k]).unwrap();
                }
                if j < i {
                    lam[i][j] = u;
                } else {
                    d[i + 1] = u;
                }
            }
        }
    };
    recomp(&g, &mut d, &mut lam);
    let three = BI::from_u64(3);
    let four = BI::from_u64(4);
    let mut k = 1usize;
    while k < 4 {
        for j in (0..k).rev() {
            if lam[k][j].abs().shl(1).cmp_mag(&d[j + 1]) == Ordering::Greater {
                let q = lam[k][j].div_round(&d[j + 1]);
                if !q.is_zero() {
                    for m in 0..4 {
                        b[k][m] = b[k][m].sub(&q.mul(&b[j][m]));
                    }
                    let gkk = g[k][k].sub(&q.mul(&g[k][j]).shl(1)).add(&q.sqr().mul(&g[j][j]));
                    for i in 0..4 {
                        if i != k {
                            let val = g[k][i].sub(&q.mul(&g[j][i]));
                            g[k][i] = val.clone();
                            g[i][k] = val;
                        }
                    }
                    g[k][k] = gkk;
                    lam[k][j] = lam[k][j].sub(&q.mul(&d[j + 1]));
                    for i in 0..j {
                        lam[k][i] = lam[k][i].sub(&q.mul(&lam[j][i]));
                    }
                }
            }
        }
        let lhs = four.mul(&d[k + 1].mul(&d[k - 1]).add(&lam[k][k - 1].sqr()));
        let rhs = three.mul(&d[k].sqr());
        if lhs.cmp_signed(&rhs) == Ordering::Less {
            b.swap(k, k - 1);
            g.swap(k, k - 1);
            for r in 0..4 {
                g[r].swap(k, k - 1);
            }
            recomp(&g, &mut d, &mut lam);
            k = if k > 1 { k - 1 } else { 1 };
        } else {
            k += 1;
        }
    }
    b
}

/// Iterated Babai nearest-plane reduction in Z^4 (exact convergence for arbitrary bit-lengths!).
fn babai_z4(b: &[Vec4; 4], target: &Vec4) -> Vec4 {
    let fdot = |u: &[f64; 4], v: &[f64; 4]| -> f64 {
        (2.0 * u[0] * v[0] - u[0] * v[1] - u[1] * v[0] + 3.0 * u[1] * v[1])
            + (2.0 * u[2] * v[2] - u[2] * v[3] - u[3] * v[2] + 3.0 * u[3] * v[3])
    };
    let bf: [[f64; 4]; 4] = std::array::from_fn(|i| std::array::from_fn(|j| b[i][j].to_f64()));
    let mut b_star = [[0.0f64; 4]; 4];
    let mut b_norm = [0.0f64; 4];
    for i in 0..4 {
        let mut v = bf[i];
        for j in 0..i {
            let mu = fdot(&bf[i], &b_star[j]) / b_norm[j];
            for k in 0..4 {
                v[k] -= mu * b_star[j][k];
            }
        }
        b_star[i] = v;
        b_norm[i] = fdot(&v, &v);
    }

    let mut w = target.clone();
    for _pass in 0..6 {
        let mut moved = false;
        for i in (0..4).rev() {
            let wf: [f64; 4] = std::array::from_fn(|k| w[k].to_f64());
            let m = fdot(&wf, &b_star[i]) / b_norm[i];
            if m.abs() < 0.5 {
                continue;
            }
            let q = if m.abs() < 4.5e15 {
                BI::from_i64(m.round() as i64)
            } else {
                let neg = m < 0.0;
                let am = m.abs();
                let exp = am.log2().floor() as usize;
                let mant = (am / 2.0f64.powi(exp as i32 - 50)).round() as u64;
                let bi = BI::from_u64(mant).shl(exp - 50);
                if neg { bi.neg() } else { bi }
            };
            if !q.is_zero() {
                for k in 0..4 {
                    w[k] = w[k].sub(&q.mul(&b[i][k]));
                }
                moved = true;
            }
        }
        if !moved {
            break;
        }
    }
    w
}

fn solve_linear_mod_o5(a_a: &O5, b_a: &O5, rhs: &O5, nu: &O5) -> Option<(Vec4, [Vec4; 4])> {
    let q_nu = nu.norm();
    let inv_nu_b = nu.b.mod_inv(&q_nu)?;
    let phi_q = nu.a.neg().mul(&inv_nu_b).rem_pos(&q_nu);
    let a_q = a_a.a.add(&a_a.b.mul(&phi_q)).rem_pos(&q_nu);
    let b_q = b_a.a.add(&b_a.b.mul(&phi_q)).rem_pos(&q_nu);
    let r_q = rhs.a.add(&rhs.b.mul(&phi_q)).rem_pos(&q_nu);
    let c_vec = [
        a_q.clone(),
        a_q.mul(&phi_q).rem_pos(&q_nu),
        b_q.clone(),
        b_q.mul(&phi_q).rem_pos(&q_nu),
    ];
    let (piv_i, inv_p, part) = if let Some(inv_a) = a_q.mod_inv(&q_nu) {
        (0usize, inv_a.clone(), [r_q.mul(&inv_a).rem_pos(&q_nu), BI::zero(), BI::zero(), BI::zero()])
    } else if let Some(inv_b) = b_q.mod_inv(&q_nu) {
        (2usize, inv_b.clone(), [BI::zero(), BI::zero(), r_q.mul(&inv_b).rem_pos(&q_nu), BI::zero()])
    } else {
        return None;
    };
    let mut rows: [Vec4; 4] = std::array::from_fn(|_| std::array::from_fn(|_| BI::zero()));
    for j in 0..4 {
        if j == piv_i {
            rows[j][j] = q_nu.clone();
        } else {
            rows[j][j] = BI::one();
            rows[j][piv_i] = c_vec[j].neg().mul(&inv_p).rem_pos(&q_nu);
        }
    }
    Some((part, hnf_z4(rows)))
}

#[derive(Clone, Debug)]
pub struct QlapotiRes {
    pub alpha1_k: Vec8,
    pub theta_2x: Vec8,
    pub n1: O5,
    pub m_mult: i64,
}

fn find_best_odd_nu_in_ideal(h_k: &[Vec8; 8], norm_k: &O5, p: &BI) -> Option<(BI, Vec8, O5, i32)> {
    let vecs_k: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&h_k[i]));
    let mut g_k: [[BI; 8]; 8] = std::array::from_fn(|_| std::array::from_fn(|_| BI::zero()));
    for i in 0..8 {
        for j in i..8 {
            let e = q_gram_entry_2x(&vecs_k[i], &vecs_k[j], p);
            g_k[i][j] = e.clone();
            g_k[j][i] = e;
        }
    }
    let red_k = fast_fp_lll_8d(vecs_k, g_k);
    let mut best: Option<(BI, Vec8, O5, i32)> = None;

    let chk = |v: &Vec8, best: &mut Option<(BI, Vec8, O5, i32)>| {
        let Some(nv) = q_nrd_2x(v, p).div_exact(norm_k) else { return };
        if nv.is_tot_pos() && nv.norm().is_odd() {
            let (nb, ku) = nv.balance_tot_pos();
            let tr = nb.tr();
            let take = match best {
                None => true,
                Some((btr, _, _, _)) => tr.cmp_signed(btr) == Ordering::Less,
            };
            if take {
                *best = Some((tr, v.clone(), nb, ku));
            }
        }
    };
    for i in 0..8 {
        chk(&red_k[i], &mut best);
    }
    for i in 0..6 {
        for j in (i + 1)..6 {
            let vp: Vec8 = std::array::from_fn(|k| red_k[i][k].add(&red_k[j][k]));
            let vm: Vec8 = std::array::from_fn(|k| red_k[i][k].sub(&red_k[j][k]));
            chk(&vp, &mut best);
            chk(&vm, &mut best);
        }
    }
    best
}

fn brahma_reps(m_int: i64) -> &'static [((i64, i64), (i64, i64))] {
    match m_int {
        2 => &[((1, 0), (1, 0))],
        3 => &[((1, 1), (0, 1))],
        5 => &[((2, 0), (1, 0))],
        6 => &[((1, 2), (1, 0))],
        7 => &[((2, 1), (1, -1))],
        9 => &[((2, 0), (1, 2))],
        10 => &[((3, 0), (1, 0)), ((1, 2), (1, 2))],
        13 => &[((2, 0), (3, 0))],
        14 => &[((3, 0), (1, 2))],
        15 => &[((3, 1), (2, -1)), ((2, 3), (1, -1)), ((2, 1), (1, 3))],
        17 => &[((1, 0), (4, 0))],
        21 => &[((1, 0), (2, 4)), ((1, 2), (4, 0))],
        23 => &[((1, 3), (2, 3))],
        26 => &[((1, 0), (5, 0))],
        29 => &[((2, 0), (5, 0)), ((2, 4), (3, 0))],
        30 => &[((1, -2), (3, 4)), ((1, 2), (5, 0)), ((1, 4), (3, 2))],
        34 => &[((3, 0), (5, 0))],
        37 => &[((1, 0), (6, 0))],
        _ => &[],
    }
}

fn build_brahma_offs() -> Vec<(i64, i64, i64, i64)> {
    let mut v = Vec::new();
    for d0 in -2i64..=2 {
        for d1 in -2i64..=2 {
            for d2 in -2i64..=2 {
                for d3 in -2i64..=2 {
                    let l1 = d0.abs() + d1.abs() + d2.abs() + d3.abs();
                    if l1 <= 4 {
                        v.push((l1, d0, d1, d2, d3));
                    }
                }
            }
        }
    }
    v.sort();
    v.into_iter().map(|(_, d0, d1, d2, d3)| (d0, d1, d2, d3)).collect()
}

#[inline(never)]
fn qlapoti_o5_brahmagupta_on_nu(
    h_k: &[Vec8; 8],
    norm_k: &O5,
    best_nu: &(BI, Vec8, O5, i32),
    e: usize,
    p: &BI,
    cache: &SmallSplitPrimeCache,
    brahma_offs: &[(i64, i64, i64, i64)],
    max_alphas: usize,
) -> Option<QlapotiRes> {
    let (tr, v_short, nu, k_u2) = best_nu;
    let nu_approx = tr.to_f64() * 0.5;
    let base_r = (2.0f64.powi(e as i32)) / (nu_approx * nu_approx);
    let m_list: Vec<i64> = [2i64, 3, 5, 6, 7, 10, 13, 14, 15, 17, 21, 23, 26, 29, 30, 34, 37]
        .into_iter()
        .filter(|&m| (m as f64) * base_r >= 0.55)
        .take(if max_alphas > 12 { 8 } else { 3 })
        .collect();
    if m_list.is_empty() {
        return None;
    }

    let u_unit = if *k_u2 >= 0 {
        O5 { a: BI::one(), b: BI::one() }.pow_u(*k_u2 as usize)
    } else {
        O5 { a: BI::zero(), b: BI::one() }.pow_u((-*k_u2) as usize)
    };
    let v_bal = q_scale_o5_2x(&u_unit, v_short);
    let h_i = left_ideal_mul_right_elt(h_k, &q_conj_2x(&v_bal), norm_k, p)?;
    let vecs_i: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&h_i[i]));
    let mut g_i: [[BI; 8]; 8] = std::array::from_fn(|_| std::array::from_fn(|_| BI::zero()));
    for i in 0..8 {
        for j in i..8 {
            let e_val = q_gram_entry_2x(&vecs_i[i], &vecs_i[j], p);
            g_i[i][j] = e_val.clone();
            g_i[j][i] = e_val;
        }
    }
    let red_i = fast_fp_lll_8d(vecs_i, g_i);

    let base_a: Vec<Vec8> = red_i
        .iter()
        .filter(|a| !a[4].is_zero() || !a[5].is_zero() || !a[6].is_zero() || !a[7].is_zero())
        .cloned()
        .collect();
    let mut alphas = base_a.clone();
    let lim = base_a.len().min(if max_alphas > 12 { 6 } else { 4 });
    for i in 0..lim {
        for j in (i + 1)..lim {
            let vp: Vec8 = std::array::from_fn(|k| base_a[i][k].add(&base_a[j][k]));
            let vm: Vec8 = std::array::from_fn(|k| base_a[i][k].sub(&base_a[j][k]));
            if !vp[4].is_zero() || !vp[5].is_zero() || !vp[6].is_zero() || !vp[7].is_zero() {
                alphas.push(vp);
            }
            if !vm[4].is_zero() || !vm[5].is_zero() || !vm[6].is_zero() || !vm[7].is_zero() {
                alphas.push(vm);
            }
        }
    }

    let pow2e = O5::of_bi(BI::pow2(e));
    for alpha in alphas.iter().take(max_alphas) {
        let Some(r) = q_nrd_2x(alpha, p).div_exact(nu) else { continue };
        let a_a = O5 { a: alpha[0].clone(), b: alpha[1].clone() };
        let b_a = O5 { a: alpha[2].clone(), b: alpha[3].clone() };
        for &m_int in &m_list {
            let m_bi = BI::from_i64(m_int);
            let reps = brahma_reps(m_int);
            let rhs = pow2e.sub(&o5_scale_i64(m_int, &r));
            let Some((part, h4)) = solve_linear_mod_o5(&a_a, &b_a, &rhs, nu) else { continue };
            let b4 = exact_integer_lll_4d(h4);
            let st_base = babai_z4(&b4, &part);

            for &(d0, d1, d2, d3) in brahma_offs {
                let d_bi = [BI::from_i64(d0), BI::from_i64(d1), BI::from_i64(d2), BI::from_i64(d3)];
                let st: Vec4 = std::array::from_fn(|k| {
                    st_base[k]
                        .add(&d_bi[0].mul(&b4[0][k]))
                        .add(&d_bi[1].mul(&b4[1][k]))
                        .add(&d_bi[2].mul(&b4[2][k]))
                        .add(&d_bi[3].mul(&b4[3][k]))
                });
                let s = O5 { a: st[0].clone(), b: st[1].clone() };
                let t = O5 { a: st[2].clone(), b: st[3].clone() };
                let w = rhs.sub(&a_a.mul(&s).add(&b_a.mul(&t)));
                let Some(qw) = w.div_exact(nu) else { continue };
                let z = o5_scale_i64(m_int, &qw).sub(&s.mul(&s).add(&t.mul(&t)));
                if !z.is_tot_pos() {
                    continue;
                }
                let Some((z0, z1)) = solve_s2s_o5_enhanced(&z, cache) else { continue };
                let nz0 = o5_neg(&z0);
                let nz1 = o5_neg(&z1);
                let perms = [
                    (&z0, &z1), (&nz0, &z1), (&z0, &nz1), (&nz0, &nz1),
                    (&z1, &z0), (&nz1, &z0), (&z1, &nz0), (&nz1, &nz0),
                ];
                for &((m1a, m1b), (m2a, m2b)) in reps {
                    let m1 = O5 { a: BI::from_i64(m1a), b: BI::from_i64(m1b) };
                    let m2 = O5 { a: BI::from_i64(m2a), b: BI::from_i64(m2b) };
                    for &(c0, c1) in &perms {
                        let nx1 = m1.mul(&s).add(&m2.mul(c0));
                        let (Some(x1a), Some(x1b)) = (nx1.a.div_exact(&m_bi), nx1.b.div_exact(&m_bi)) else { continue };
                        let ny1 = m1.mul(&t).add(&m2.mul(c1));
                        let (Some(y1a), Some(y1b)) = (ny1.a.div_exact(&m_bi), ny1.b.div_exact(&m_bi)) else { continue };
                        let nx2 = m2.mul(&s).sub(&m1.mul(c0));
                        let (Some(x2a), Some(x2b)) = (nx2.a.div_exact(&m_bi), nx2.b.div_exact(&m_bi)) else { continue };
                        let ny2 = m2.mul(&t).sub(&m1.mul(c1));
                        let (Some(y2a), Some(y2b)) = (ny2.a.div_exact(&m_bi), ny2.b.div_exact(&m_bi)) else { continue };

                        let x1 = O5 { a: x1a, b: x1b };
                        let x2 = O5 { a: x2a, b: x2b };
                        let y1 = O5 { a: y1a, b: y1b };
                        let y2 = O5 { a: y2a, b: y2b };
                        let z0_o5 = O5::zero();
                        let u1n = o5_quat_to_2x(&x1.mul(nu), &y1.mul(nu), &z0_o5, &z0_o5);
                        let u2n = o5_quat_to_2x(&x2.mul(nu), &y2.mul(nu), &z0_o5, &z0_o5);
                        let m1a_v = q_scale_o5_2x(&m1, alpha);
                        let m2a_v = q_scale_o5_2x(&m2, alpha);
                        let b1: Vec8 = std::array::from_fn(|k| u1n[k].add(&m1a_v[k]));
                        let b2: Vec8 = std::array::from_fn(|k| u2n[k].add(&m2a_v[k]));
                        let n1 = q_nrd_2x(&b1, p).div_exact(nu)?;
                        let n2 = q_nrd_2x(&b2, p).div_exact(nu)?;
                        debug_assert_eq!(n1.add(&n2), pow2e);
                        if !n1.norm().is_odd() {
                            continue;
                        }
                        let alpha1_k = q_div_o5_exact_2x(&q_mul_2x(&b1, &v_bal, p), nu)?;
                        let theta_2x = q_div_o5_exact_2x(&q_mul_2x(&b2, &q_conj_2x(&b1), p), nu)?;
                        debug_assert_eq!(q_nrd_2x(&theta_2x, p), n1.mul(&n2));
                        return Some(QlapotiRes { alpha1_k, theta_2x, n1, m_mult: m_int });
                    }
                }
            }
        }
    }
    None
}

/// Generate a random primitive left O_0-ideal of exact norm 2^{E_COM} contained in I_glue!
fn random_glue_2power_ideal(surf: &E0Surface, p: &BI, rng: &mut ShakeRng) -> [Vec8; 8] {
    let e_com = F2::E_COM;
    let k_hensel = e_com + 3; // <= F2::PRIME_F, so p == -1 (mod 2^{k_hensel})!
    let mask_h = U256::mask_bits(k_hensel);
    let full = U256([u64::MAX; 4]);
    let norm_2_e = O5::of_bi(BI::pow2(e_com));
    let target_idx = BI::pow2(4 * e_com);
    loop {
        let x1: O5Mod = (rng.next_u256().bitand(mask_h), rng.next_u256().bitand(mask_h));
        let mut x2: O5Mod = (rng.next_u256().bitand(mask_h), rng.next_u256().bitand(mask_h));
        let mut x3: O5Mod = (rng.next_u256().bitand(mask_h), rng.next_u256().bitand(mask_h));
        // Enforce x1 == x2 (mod 2) and x3 == (1, 0) (mod 2) so x0 == x3 (mod 2)!
        x2.0.0[0] = (x2.0.0[0] & !1u64) | (x1.0.0[0] & 1);
        x2.1.0[0] = (x2.1.0[0] & !1u64) | (x1.1.0[0] & 1);
        x3.0.0[0] |= 1;
        x3.1.0[0] &= !1u64;

        // Since p == -1 (mod 2^{k_hensel}), x0^2 + x1^2 - x2^2 - x3^2 == 0 (mod 2^{k_hensel})
        let sq1 = o5_mul_mod(x1, x1, full);
        let sq2 = o5_mul_mod(x2, x2, full);
        let sq3 = o5_mul_mod(x3, x3, full);
        let target: O5Mod = (
            sq2.0.wrapping_add(sq3.0).wrapping_sub(sq1.0),
            sq2.1.wrapping_add(sq3.1).wrapping_sub(sq1.1),
        );
        if (target.0.0[0] & 7) != 1 || (target.1.0[0] & 7) != 0 {
            continue;
        }
        let x0_full = o5_hensel_sqrt_mod_2_256(target);
        let x0: O5Mod = (x0_full.0.bitand(mask_h), x0_full.1.bitand(mask_h));
        let v2x: Vec8 = [
            x0.0.to_bi(), x0.1.to_bi(),
            x1.0.to_bi(), x1.1.to_bi(),
            x2.0.to_bi(), x2.1.to_bi(),
            x3.0.to_bi(), x3.1.to_bi(),
        ];
        let Some(v_o0) = x2_to_o0(&v2x) else { continue };
        // Early reject BEFORE expensive 16-row HNF: I subset I_glue <=> v_o0 in I_glue!
        if !in_hnf_z8(&v_o0, &surf.h_iglue) {
            continue;
        }
        let h = make_left_ideal_o0(&norm_2_e, &v2x, p);
        if hnf_index(&h) == target_idx && ideal_is_primitive_2(&h) {
            return h;
        }
    }
}

fn sample_2power_ideal_with_brahma_qlapoti(
    ctx: &SignerCtx,
    rng: &mut ShakeRng,
    nu_ratio_cap: f64,
) -> ([Vec8; 8], QlapotiRes, usize) {
    let sqrt_p = ctx.p_bi.to_f64().sqrt();
    let norm_k = O5::of_bi(BI::pow2(F2::E_COM));
    let mut tries = 0usize;
    loop {
        tries += 1;
        let h = random_glue_2power_ideal(&ctx.surf, &ctx.p_bi, rng);
        let Some(best) = find_best_odd_nu_in_ideal(&h, &norm_k, &ctx.p_bi) else { continue };
        if (best.0.to_f64() * 0.5) / sqrt_p > nu_ratio_cap {
            continue;
        }
        if let Some(qres) = qlapoti_o5_brahmagupta_on_nu(
            &h, &norm_k, &best, F2::PRIME_F, &ctx.p_bi, &ctx.s2s_cache, &ctx.brahma_offs, 10,
        ) {
            return (h, qres, tries);
        }
    }
}

// ============================================================================
// 5. F_{p^4} = F_{p^2}[w]/(w^2 - delta) (Used ONLY for E_0[2^{130}] Last-Step Lift)
// ============================================================================

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct Fp4 {
    c0: F2,
    c1: F2,
}

type EcPt4Fp4 = [Option<(Fp4, Fp4)>; 4];
type Theta4DFp4 = [Fp4; 16];

struct Fp4Ctx {
    delta: F2,
    w_p: Fp4,
}

impl Fp4Ctx {
    fn new(delta: F2) -> Self {
        let mut ctx = Self { delta, w_p: Fp4 { c0: F2::ZERO, c1: F2::ZERO } };
        let w = Fp4 { c0: F2::ZERO, c1: F2::ONE };
        ctx.w_p = ctx.pow_limbs(w, F2::P_LIMBS);
        ctx
    }

    #[inline(always)]
    fn zero(&self) -> Fp4 { Fp4 { c0: F2::ZERO, c1: F2::ZERO } }
    #[inline(always)]
    fn one(&self) -> Fp4 { Fp4 { c0: F2::ONE, c1: F2::ZERO } }
    #[inline(always)]
    fn lift(&self, a: F2) -> Fp4 { Fp4 { c0: a, c1: F2::ZERO } }
    #[inline(always)]
    fn is_zero(&self, x: Fp4) -> bool { x.c0.is_zero() && x.c1.is_zero() }
    #[inline(always)]
    fn add(&self, x: Fp4, y: Fp4) -> Fp4 { Fp4 { c0: x.c0.add(y.c0), c1: x.c1.add(y.c1) } }
    #[inline(always)]
    fn sub(&self, x: Fp4, y: Fp4) -> Fp4 { Fp4 { c0: x.c0.sub(y.c0), c1: x.c1.sub(y.c1) } }
    #[inline(always)]
    fn neg(&self, x: Fp4) -> Fp4 { Fp4 { c0: x.c0.neg(), c1: x.c1.neg() } }
    #[inline(always)]
    fn mul_fp2(&self, x: Fp4, c: F2) -> Fp4 { Fp4 { c0: x.c0.mul(c), c1: x.c1.mul(c) } }
    #[inline(always)]
    fn mul_i(&self, x: Fp4) -> Fp4 {
        Fp4 {
            c0: F2 { c0: x.c0.c1.neg(), c1: x.c0.c0 },
            c1: F2 { c0: x.c1.c1.neg(), c1: x.c1.c0 },
        }
    }
    #[inline(always)]
    fn mul_neg_i(&self, x: Fp4) -> Fp4 {
        Fp4 {
            c0: F2 { c0: x.c0.c1, c1: x.c0.c0.neg() },
            c1: F2 { c0: x.c1.c1, c1: x.c1.c0.neg() },
        }
    }
    #[inline(never)]
    fn mul(&self, x: Fp4, y: Fp4) -> Fp4 {
        let x0y0 = x.c0.mul(y.c0);
        let x1y1 = x.c1.mul(y.c1);
        let cross = x.c0.add(x.c1).mul(y.c0.add(y.c1)).sub(x0y0).sub(x1y1);
        Fp4 { c0: x0y0.add(self.delta.mul(x1y1)), c1: cross }
    }
    #[inline(never)]
    fn sqr(&self, x: Fp4) -> Fp4 {
        Fp4 {
            c0: x.c0.sqr().add(self.delta.mul(x.c1.sqr())),
            c1: x.c0.mul(x.c1).double(),
        }
    }
    #[inline(never)]
    fn inv(&self, x: Fp4) -> Fp4 {
        let nm = x.c0.sqr().sub(self.delta.mul(x.c1.sqr()));
        let inm = nm.inv();
        Fp4 { c0: x.c0.mul(inm), c1: x.c1.neg().mul(inm) }
    }
    #[inline(always)]
    fn div(&self, x: Fp4, y: Fp4) -> Fp4 { self.mul(x, self.inv(y)) }
    fn pow_limbs(&self, mut base: Fp4, exp: [u64; 4]) -> Fp4 {
        let mut res = self.one();
        for limb in exp {
            for b in 0..64 {
                if ((limb >> b) & 1) != 0 {
                    res = self.mul(res, base);
                }
                base = self.sqr(base);
            }
        }
        res
    }
    fn frob_p(&self, x: Fp4) -> Fp4 {
        self.add(self.lift(x.c0.frob()), self.mul(self.lift(x.c1.frob()), self.w_p))
    }
    fn sqrt(&self, x: Fp4) -> Option<Fp4> {
        if x.c1.is_zero() {
            if let Some(s) = x.c0.sqrt() {
                return Some(Fp4 { c0: s, c1: F2::ZERO });
            }
            let s2 = x.c0.mul(self.delta.inv()).sqrt()?;
            return Some(Fp4 { c0: F2::ZERO, c1: s2 });
        }
        let nm = x.c0.sqr().sub(self.delta.mul(x.c1.sqr()));
        let r = nm.sqrt()?;
        let u1 = x.c0.add(r).mul(F2::inv2());
        let su = if let Some(s) = u1.sqrt() {
            s
        } else {
            x.c0.sub(r).mul(F2::inv2()).sqrt()?
        };
        if su.is_zero() {
            return None;
        }
        Some(Fp4 { c0: su, c1: x.c1.mul(su.double().inv()) })
    }

    // EC ops on E_0(F_{p^4}): y^2 = x^3 + x
    fn ec_dbl(&self, p: Option<(Fp4, Fp4)>) -> Option<(Fp4, Fp4)> {
        let (x, y) = p?;
        if self.is_zero(y) {
            return None;
        }
        let lam = self.div(self.add(self.mul_fp2(self.sqr(x), F2::from_u64(3)), self.one()), self.mul_fp2(y, F2::from_u64(2)));
        let x3 = self.sub(self.sqr(lam), self.mul_fp2(x, F2::from_u64(2)));
        let y3 = self.sub(self.mul(lam, self.sub(x, x3)), y);
        Some((x3, y3))
    }
    fn ec_add(&self, p: Option<(Fp4, Fp4)>, q: Option<(Fp4, Fp4)>) -> Option<(Fp4, Fp4)> {
        let Some((x1, y1)) = p else { return q };
        let Some((x2, y2)) = q else { return p };
        if x1 == x2 {
            if self.is_zero(self.add(y1, y2)) {
                return None;
            }
            return self.ec_dbl(p);
        }
        let lam = self.div(self.sub(y2, y1), self.sub(x2, x1));
        let x3 = self.sub(self.sub(self.sqr(lam), x1), x2);
        let y3 = self.sub(self.mul(lam, self.sub(x1, x3)), y1);
        Some((x3, y3))
    }
    fn ec_neg(&self, p: Option<(Fp4, Fp4)>) -> Option<(Fp4, Fp4)> {
        p.map(|(x, y)| (x, self.neg(y)))
    }
    fn ec_sub(&self, p: Option<(Fp4, Fp4)>, q: Option<(Fp4, Fp4)>) -> Option<(Fp4, Fp4)> {
        self.ec_add(p, self.ec_neg(q))
    }
    fn ec_act_i(&self, p: Option<(Fp4, Fp4)>) -> Option<(Fp4, Fp4)> {
        p.map(|(x, y)| (self.neg(x), self.mul_i(y)))
    }
    fn ec_act_pi(&self, p: Option<(Fp4, Fp4)>) -> Option<(Fp4, Fp4)> {
        p.map(|(x, y)| (self.frob_p(x), self.frob_p(y)))
    }
    #[inline(never)]
    fn ec_half(&self, p_fp2: EcPt) -> Option<(Fp4, Fp4)> {
        let Some((px, py)) = p_fp2 else { return None };
        let (x0, y0) = (self.lift(px), self.lift(py));
        let s_du = self.sqrt(self.add(self.sqr(x0), self.one())).expect("ec_half s_du");
        for sgn1 in [2i64, -2i64] {
            let u = self.add(self.mul_fp2(x0, F2::from_u64(2)), self.mul_fp2(s_du, F2::from_i64(sgn1)));
            let Some(s_x) = self.sqrt(self.sub(self.sqr(u), self.lift(F2::from_u64(4)))) else { continue };
            for sgn2 in [true, false] {
                let xh = self.mul_fp2(if sgn2 { self.add(u, s_x) } else { self.sub(u, s_x) }, F2::inv2());
                let Some(yh) = self.sqrt(self.add(self.mul(self.sqr(xh), xh), xh)) else { continue };
                for yy in [yh, self.neg(yh)] {
                    if self.ec_dbl(Some((xh, yy))) == Some((x0, y0)) {
                        return Some((xh, yy));
                    }
                }
            }
        }
        panic!("ec_half failed on E_0(F_{{p^4}})!")
    }

    #[inline(never)]
    fn hadamard_16(&self, x: Theta4DFp4) -> Theta4DFp4 {
        let mut c0 = [F2::ZERO; 16];
        let mut c1 = [F2::ZERO; 16];
        for i in 0..16 {
            c0[i] = x[i].c0;
            c1[i] = x[i].c1;
        }
        c0 = hadamard_16(c0);
        c1 = hadamard_16(c1);
        std::array::from_fn(|i| Fp4 { c0: c0[i], c1: c1[i] })
    }
    fn sqr_16(&self, x: Theta4DFp4) -> Theta4DFp4 {
        std::array::from_fn(|i| self.sqr(x[i]))
    }
    fn mul_16(&self, a: Theta4DFp4, b: Theta4DFp4) -> Theta4DFp4 {
        std::array::from_fn(|i| self.mul(a[i], b[i]))
    }
    fn apply_u_phases(&self, ph: &[u8; 16], vec: Theta4DFp4) -> Theta4DFp4 {
        std::array::from_fn(|x| match ph[x] {
            0 => vec[x],
            1 => self.mul_i(vec[x]),
            2 => self.neg(vec[x]),
            _ => self.mul_neg_i(vec[x]),
        })
    }
    #[inline(never)]
    fn apply_weil_op(&self, op: &WeilOp, vec: Theta4DFp4) -> Theta4DFp4 {
        match op {
            WeilOp::H => self.hadamard_16(vec),
            WeilOp::A(a) => {
                let at = mat4_trans_f2(a);
                std::array::from_fn(|y| {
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
                    vec[x]
                })
            }
            WeilOp::U(b) => {
                let ph = precompute_u_phases(b);
                self.apply_u_phases(&ph, vec)
            }
            WeilOp::L(c) => {
                let h1 = self.hadamard_16(vec);
                let ph = precompute_u_phases(c);
                self.hadamard_16(self.apply_u_phases(&ph, h1))
            }
        }
    }
    fn apply_weil_sp8(&self, ops: &[WeilOp], mut vec: Theta4DFp4) -> Theta4DFp4 {
        for op in ops.iter().rev() {
            vec = self.apply_weil_op(op, vec);
        }
        vec
    }
}

// ============================================================================
// 6. E_0 Surface, Gluing Map Psi_glue & IdealToIsogeny Walk (100% Pure Safe Rust)
// ============================================================================

pub struct E0Surface {
    pub f: usize, // 129
    pub cofactor: u64, // 115
    pub a1: F2,
    pub b1: F2,
    pub t_split: F2,
    u_m: F2,
    lam_m: F2,
    v_m: F2,
    inv_slead: F2,
    alpha1: F2,
    alpha2: F2,
    f_c: Poly,
    pub p0: (F2, F2),
    pub p1: (F2, F2),
    pub p2: (F2, F2),
    pub g1: EcPt,
    pub g2: EcPt,
    pub h_iglue: [Vec8; 8],
}

impl E0Surface {
    fn from_frac(num: i64, den: i64) -> F2 {
        F2::from_i64(num).mul(F2::from_i64(den).inv())
    }

    pub fn new(p_bi: &BI) -> Self {
        let a1 = Self::from_frac(-7744, 9261);
        let b1 = Self::from_frac(234256, 194481);
        let t_split = Self::from_frac(176, 147);

        let s5 = F2::from_u64(5).sqrt().unwrap();
        let s2 = F2::from_u64(2).sqrt().unwrap();
        let varphi = F2::ONE.add(s5).mul(F2::inv2());
        let c22_21 = Self::from_frac(22, 21);

        let i_s2 = F2::imag_unit().mul(s2);
        let u_m = i_s2.mul(varphi);
        let lam_m = c22_21.mul(varphi);
        let v_m = i_s2.mul(c22_21).neg();
        let lead = F2::from_i64(-44).mul(F2::from_u64(2).add(s5));
        let slead = lead.sqrt().unwrap();
        let inv_slead = slead.inv();

        let neg27_i = F2::neg27_i();
        let alpha1 = neg27_i.sqrt().unwrap();
        let alpha2 = neg27_i.mul(F2::from_u64(8).inv()).sqrt().unwrap();
        let f_c = Poly::from_slice(&[
            F2::from_u64(8), F2::ZERO, F2::from_i64(-6), F2::ZERO, F2::from_i64(-3), F2::ZERO, F2::ONE,
        ]);

        let p0 = (F2::ZERO, F2::ZERO);
        let p1 = (F2::imag_unit(), F2::ZERO);
        let p2 = (F2::imag_unit().neg(), F2::ZERO);

        let mut surf = Self {
            f: F2::PRIME_F,
            cofactor: F2::PRIME_C,
            a1, b1, t_split,
            u_m, lam_m, v_m, inv_slead, alpha1, alpha2, f_c,
            p0, p1, p2,
            g1: None,
            g2: None,
            h_iglue: std::array::from_fn(|_| std::array::from_fn(|_| BI::zero())),
        };
        let (g1, g2) = surf.find_torsion_basis();
        surf.g1 = g1;
        surf.g2 = g2;
        surf.h_iglue = surf.find_i_glue(p_bi);
        surf
    }

    pub fn ec_add(&self, p: EcPt, q: EcPt) -> EcPt {
        let Some((x1, y1)) = p else { return q };
        let Some((x2, y2)) = q else { return p };
        let lam = if x1 == x2 {
            if y1.add(y2).is_zero() {
                return None;
            }
            x1.sqr().mul_i64(3).add(F2::ONE).mul(y1.double().inv())
        } else {
            y2.sub(y1).mul(x2.sub(x1).inv())
        };
        let x3 = lam.sqr().sub(x1).sub(x2);
        let y3 = lam.mul(x1.sub(x3)).sub(y1);
        Some((x3, y3))
    }

    pub fn ec_neg(&self, p: EcPt) -> EcPt {
        p.map(|(x, y)| (x, y.neg()))
    }
    pub fn ec_sub(&self, p: EcPt, q: EcPt) -> EcPt {
        self.ec_add(p, self.ec_neg(q))
    }
    pub fn ec_dbl(&self, p: EcPt) -> EcPt {
        self.ec_add(p, p)
    }
    /// Inversion-free Jacobian projective doubling on E_0: y^2 = x^3 + x (a = 1): 0 inversions!
    #[inline]
    fn jac_dbl(p: (F2, F2, F2)) -> (F2, F2, F2) {
        let (x1, y1, z1) = p;
        if z1.is_zero() || y1.is_zero() {
            return (F2::ONE, F2::ONE, F2::ZERO);
        }
        let xx = x1.sqr();
        let yy = y1.sqr();
        let yyyy = yy.sqr();
        let zz = z1.sqr();
        let zzzz = zz.sqr();
        let s = x1.mul(yy).mul4();
        let m = xx.mul_i64(3).add(zzzz);
        let x3 = m.sqr().sub(s.double());
        let y3 = m.mul(s.sub(x3)).sub(yyyy.mul_i64(8));
        let z3 = y1.mul(z1).double();
        (x3, y3, z3)
    }

    /// Inversion-free Jacobian mixed addition (X1:Y1:Z1) + (x2, y2, 1) on E_0: 0 inversions!
    #[inline]
    fn jac_add_affine(p: (F2, F2, F2), q: (F2, F2)) -> (F2, F2, F2) {
        let (x1, y1, z1) = p;
        let (x2, y2) = q;
        if z1.is_zero() {
            return (x2, y2, F2::ONE);
        }
        let z1z1 = z1.sqr();
        let u2 = x2.mul(z1z1);
        let s2 = y2.mul(z1).mul(z1z1);
        let h = u2.sub(x1);
        let r = s2.sub(y1);
        if h.is_zero() {
            if r.is_zero() {
                return Self::jac_dbl(p);
            }
            return (F2::ONE, F2::ONE, F2::ZERO);
        }
        let hh = h.sqr();
        let hhh = h.mul(hh);
        let v = x1.mul(hh);
        let x3 = r.sqr().sub(hhh).sub(v.double());
        let y3 = r.mul(v.sub(x3)).sub(y1.mul(hhh));
        let z3 = z1.mul(h);
        (x3, y3, z3)
    }

    #[inline]
    fn jac_to_affine(p: (F2, F2, F2)) -> EcPt {
        let (x, y, z) = p;
        if z.is_zero() {
            return None;
        }
        let inv_z = z.inv();
        let iz2 = inv_z.sqr();
        let iz3 = iz2.mul(inv_z);
        Some((x.mul(iz2), y.mul(iz3)))
    }

    pub fn ec_mul_pow2(&self, k: usize, p: EcPt) -> EcPt {
        if k == 0 {
            return p;
        }
        let (x, y) = p?;
        let mut cur = (x, y, F2::ONE);
        for _ in 0..k {
            cur = Self::jac_dbl(cur);
        }
        Self::jac_to_affine(cur)
    }
    pub fn ec_mul_u64(&self, n: u64, p: EcPt) -> EcPt {
        if n == 0 {
            return None;
        }
        let (px, py) = p?;
        let mut acc = (F2::ONE, F2::ONE, F2::ZERO);
        let bits = 64 - n.leading_zeros() as usize;
        for i in (0..bits).rev() {
            acc = Self::jac_dbl(acc);
            if ((n >> i) & 1) != 0 {
                acc = Self::jac_add_affine(acc, (px, py));
            }
        }
        Self::jac_to_affine(acc)
    }
    pub fn ec_mul_bi(&self, n: &BI, p: EcPt) -> EcPt {
        if n.is_zero() {
            return None;
        }
        let (px, py_raw) = p?;
        let py = if n.neg { py_raw.neg() } else { py_raw };
        let mut acc = (F2::ONE, F2::ONE, F2::ZERO);
        let bits = n.bit_len();
        for i in (0..bits).rev() {
            acc = Self::jac_dbl(acc);
            if n.get_bit(i) {
                acc = Self::jac_add_affine(acc, (px, py));
            }
        }
        Self::jac_to_affine(acc)
    }
    pub fn act_i(&self, p: EcPt) -> EcPt {
        p.map(|(x, y)| (x.neg(), y.mul_imag_unit()))
    }
    pub fn act_pi(&self, p: EcPt) -> EcPt {
        p.map(|(x, y)| (x.frob(), y.frob()))
    }
    pub fn act_k(&self, p: EcPt) -> EcPt {
        self.act_i(self.act_pi(p))
    }
    fn in_k4(&self, p: EcPt, q: EcPt) -> bool {
        matches!(
            (p, q),
            (Some(a), Some(b)) if (a == self.p0 && b == self.p1)
                || (a == self.p1 && b == self.p2)
                || (a == self.p2 && b == self.p0)
        )
    }

    fn sample_point_order_2f(&self, rng: &mut ShakeRng) -> (EcPt, EcPt) {
        loop {
            let x = rng.next_fp2();
            let rhs = x.sqr().mul(x).add(x);
            let Some(y) = rhs.sqrt() else { continue };
            let p = self.ec_mul_u64(self.cofactor, Some((x, y)));
            if p.is_none() {
                continue;
            }
            let t = self.ec_mul_pow2(self.f - 1, p);
            if t.is_some() {
                debug_assert!(self.ec_dbl(t).is_none());
                return (p, t);
            }
        }
    }

    fn find_torsion_basis(&self) -> (EcPt, EcPt) {
        let mut rng = ShakeRng::new(b"HumbertSign-2D-v3-E0Basis|", F2::PROFILE_ID.as_bytes());
        let (g1, t1) = self.sample_point_order_2f(&mut rng);
        loop {
            let (g2, t2) = self.sample_point_order_2f(&mut rng);
            if t2 != t1 {
                return (g1, g2);
            }
        }
    }

    fn act_2x_on_surface(&self, v2x: &Vec8, p: EcPt, q: EcPt, mod_bits: usize) -> (EcPt, EcPt) {
        let mod_bi = BI::pow2(mod_bits);
        let m: Vec8 = std::array::from_fn(|i| v2x[i].rem_pos(&mod_bi));
        let eval_q = |c1: &BI, ci: &BI, cj: &BI, ck: &BI, r: EcPt| -> EcPt {
            if r.is_none() {
                return None;
            }
            let mut acc = self.ec_mul_bi(c1, r);
            if !ci.is_zero() {
                acc = self.ec_add(acc, self.ec_mul_bi(ci, self.act_i(r)));
            }
            if !cj.is_zero() {
                acc = self.ec_add(acc, self.ec_mul_bi(cj, self.act_pi(r)));
            }
            if !ck.is_zero() {
                acc = self.ec_add(acc, self.ec_mul_bi(ck, self.act_k(r)));
            }
            acc
        };
        let ap = eval_q(&m[0], &m[2], &m[4], &m[6], p);
        let bq = eval_q(&m[1], &m[3], &m[5], &m[7], q);
        let bp = eval_q(&m[1], &m[3], &m[5], &m[7], p);
        let aq = eval_q(&m[0], &m[2], &m[4], &m[6], q);
        (self.ec_add(ap, bq), self.ec_sub(self.ec_add(bp, aq), bq))
    }

    fn find_i_glue(&self, p_bi: &BI) -> [Vec8; 8] {
        let h1 = self.ec_mul_pow2(self.f - 2, self.g1);
        let h2 = self.ec_mul_pow2(self.f - 2, self.g2);
        let mut q0 = None;
        let mut q1 = None;
        for c1 in 0u64..4 {
            for c2 in 0u64..4 {
                let r = self.ec_add(self.ec_mul_u64(c1, h1), self.ec_mul_u64(c2, h2));
                let r2 = self.ec_dbl(r);
                if r2 == Some(self.p0) && q0.is_none() {
                    q0 = r;
                }
                if r2 == Some(self.p1) && q1.is_none() {
                    q1 = r;
                }
            }
        }
        let two_o5 = O5::of_bi(BI::from_u64(2));
        let idx16 = BI::from_u64(16);
        for bits in 1u16..256 {
            let u: Vec8 = std::array::from_fn(|j| BI::from_u64(((bits >> j) & 1) as u64));
            let v2x = o0_to_2x(&u);
            let nrd = q_nrd_2x(&v2x, p_bi);
            if !nrd.a.is_odd() && !nrd.b.is_odd() {
                let h = make_left_ideal_o0(&two_o5, &v2x, p_bi);
                if hnf_index(&h) == idx16 && ideal_is_primitive_2(&h) {
                    let kills = h.iter().all(|row| {
                        self.act_2x_on_surface(&o0_to_2x(row), q0, q1, 2) == (None, None)
                    });
                    if kills {
                        return h;
                    }
                }
            }
        }
        panic!("Failed to find I_glue!")
    }

    fn cantor_add_c(&self, d1: (&Poly, &Poly), d2: (&Poly, &Poly)) -> (Poly, Poly) {
        let (u1, v1) = d1;
        let (u2, v2) = d2;
        let (d_1, e1, e2) = u1.xgcd(u2);
        let (d, c1, c2) = d_1.xgcd(&v1.add(v2));
        let s1 = c1.mul(&e1);
        let s2 = c1.mul(&e2);
        let s3 = c2;
        let mut u = u1.mul(u2).divmod(&d.mul(&d)).0;
        let v_num = s1.mul(u1).mul(v2).add(&s2.mul(u2).mul(v1)).add(&s3.mul(&v1.mul(v2).add(&self.f_c)));
        let mut v = v_num.divmod(&d).0.divmod(&u).1;
        while u.deg() > 2 {
            let u_new = self.f_c.sub(&v.mul(&v)).divmod(&u).0.make_monic();
            let v_new = v.neg().divmod(&u_new).1;
            u = u_new;
            v = v_new;
        }
        u = u.make_monic();
        (u, v)
    }

    #[inline(never)]
    pub fn psi_glue_to_kummer(&self, p: EcPt, q: EcPt) -> [F2; 4] {
        if (p.is_none() && q.is_none()) || self.in_k4(p, q) {
            return [F2::ZERO, F2::ZERO, F2::ZERO, F2::ONE];
        }
        let (u1, v1) = if let Some((x0, y0)) = p {
            let x1 = F2::imag_unit().mul_i64(3).mul(x0).add(F2::ONE);
            let y1 = self.alpha1.mul(y0);
            (Poly::from_slice(&[x1.neg(), F2::ZERO, F2::ONE]), Poly::from_slice(&[y1]))
        } else {
            (Poly::one(), Poly::zero())
        };
        let (u2, v2) = if let Some((x0, y0)) = self.act_i(q) {
            let x2 = F2::imag_unit().mul_i64(3).mul(F2::inv4()).mul(x0).add(F2::inv4());
            let y2 = self.alpha2.mul(y0);
            let inv_x2 = x2.inv();
            (Poly::from_slice(&[inv_x2.neg(), F2::ZERO, F2::ONE]), Poly::from_slice(&[F2::ZERO, y2.mul(inv_x2)]))
        } else {
            (Poly::one(), Poly::zero())
        };
        let (u, v) = self.cantor_add_c((&u1, &v1), (&u2, &v2));
        if u.deg() == 0 {
            return [F2::ZERO, F2::ZERO, F2::ZERO, F2::ONE];
        }
        let num_z = Poly::from_slice(&[self.v_m, self.u_m]);
        let den_z = Poly::from_slice(&[self.lam_m, F2::ONE]);
        let d2 = den_z.mul(&den_z);
        let nd = num_z.mul(&den_z);
        let n2 = num_z.mul(&num_z);
        let scale_poly = |c: F2, poly: &Poly| -> Poly {
            let mut res = Poly::zero();
            res.len = poly.len;
            for i in 0..poly.len {
                res.c[i] = poly.c[i].mul(c);
            }
            res.trim();
            res
        };
        let big_u = scale_poly(u.c[0], &d2)
            .add(&scale_poly(u.c[1], &nd))
            .add(&scale_poly(u.c[2], &n2))
            .make_monic();
        let s_val = big_u.c[1].neg();
        let p_val = big_u.c[0];

        let d3 = d2.mul(&den_z);
        let v0 = v.c[0];
        let v1 = if v.len > 1 { v.c[1] } else { F2::ZERO };
        let v_num = scale_poly(v0, &d3).add(&scale_poly(v1, &num_z.mul(&d2)));
        let big_v = scale_poly(self.inv_slead, &v_num).divmod(&big_u).1;
        let vv0 = big_v.c[0];
        let vv1 = if big_v.len > 1 { big_v.c[1] } else { F2::ZERO };

        let f0 = self.a1.sqr().mul_i64(5).sub(self.b1.mul4());
        let f1 = self.b1.mul_i64(-4);
        let f3 = self.a1.mul_i64(10);
        let f5 = F2::from_i64(-4);
        let p2 = p_val.sqr();
        let big_f0 = f0.double()
            .add(f1.mul(s_val))
            .add(f3.mul(s_val.mul(p_val)))
            .add(f5.mul(s_val.mul(p2)))
            .add(p2.mul(p_val).double());
        let y1y2 = vv1.sqr().mul(p_val).add(vv1.mul(vv0).mul(s_val)).add(vv0.sqr());
        let disc_u = s_val.sqr().sub(p_val.mul4());
        [disc_u, s_val.mul(disc_u), p_val.mul(disc_u), big_f0.sub(y1y2.double())]
    }

    #[inline(never)]
    pub fn ideal_to_isogeny_walk(&self, h_i: &[Vec8; 8], e: usize, p_bi: &BI) -> (F2, F2) {
        let norm_e = O5::of_bi(BI::pow2(e));
        let mut alpha_2x: Option<Vec8> = None;
        for row in h_i {
            let v = o0_to_2x(row);
            if let Some(u) = q_nrd_2x(&v, p_bi).div_exact(&norm_e) {
                if u.norm().is_odd() {
                    alpha_2x = Some(v);
                    break;
                }
            }
        }
        if alpha_2x.is_none() {
            let mut st: u64 = 0x5555_1234 + (e as u64);
            for _ in 0..500 {
                let mut row: Vec8 = std::array::from_fn(|_| BI::zero());
                for i in 0..8 {
                    st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                    let c = ((st >> 32) % 5) as i64 - 2;
                    if c != 0 {
                        let cb = BI::from_i64(c);
                        for j in 0..8 {
                            row[j] = row[j].add(&cb.mul(&h_i[i][j]));
                        }
                    }
                }
                let v = o0_to_2x(&row);
                if let Some(u) = q_nrd_2x(&v, p_bi).div_exact(&norm_e) {
                    if u.norm().is_odd() {
                        alpha_2x = Some(v);
                        break;
                    }
                }
            }
        }
        let alpha_bar = q_conj_2x(&alpha_2x.expect("odd-cofactor alpha in H_I"));
        let shift = self.f - (e + 1);
        let l1 = self.ec_mul_pow2(shift, self.g1);
        let l2 = self.ec_mul_pow2(shift, self.g2);
        let seeds = [(l1, None), (l2, None), (None, l1), (None, l2), (l1, l2)];
        let mut kern_pt = None;
        for (s1, s2) in seeds {
            let (t1, t2) = self.act_2x_on_surface(&alpha_bar, s1, s2, e + 1);
            let h1 = self.ec_mul_pow2(e - 1, t1);
            let h2 = self.ec_mul_pow2(e - 1, t2);
            if h1.is_some() || h2.is_some() {
                debug_assert!(self.in_k4(h1, h2));
                kern_pt = Some((t1, t2));
                break;
            }
        }
        let (kp, kq) = kern_pt.expect("kernel generator for H_I");
        let k_start = self.psi_glue_to_kummer(kp, kq);
        debug_assert!(on_kummer_cf(self.a1, self.b1, k_start));

        let steps = e - 1;
        let (mut a, mut b, mut tb) = (self.a1, self.b1, self.t_split);
        let mut stack: Vec<([F2; 4], usize)> = Vec::with_capacity(16);
        stack.push((k_start, steps));

        let build_doublers = |aa: F2, bb: F2, t_anc: F2, cands: &[F2; 4]| -> Vec<(PhiStep<F2>, PhiStep<F2>)> {
            if let Some((a2, b2, tb2, p1)) = PhiStep::from_step(aa, bb, t_anc) {
                if let Some((_, _, _, p2)) = PhiStep::from_step(a2, b2, tb2) {
                    return vec![(p1, p2)];
                }
            }
            let mut out = Vec::with_capacity(2);
            for &cr in &cands[0..2] {
                if let Some((a2, b2, tb2, p1)) = PhiStep::from_step(aa, bb, cr) {
                    if let Some((_, _, _, p2)) = PhiStep::from_step(a2, b2, tb2) {
                        out.push((p1, p2));
                    }
                }
            }
            out
        };

        let kummer_dbl = |dbls: &[(PhiStep<F2>, PhiStep<F2>)], k: [F2; 4]| -> [F2; 4] {
            if dbls.len() == 1 {
                return dbls[0].1.eval_cf(dbls[0].0.eval_cf(k));
            }
            for (p1, p2) in dbls {
                let mid = p1.eval_cf(k);
                if !is_origin(mid) {
                    return p2.eval_cf(mid);
                }
            }
            panic!("Both fallback Kummer doublers hit origin!");
        };

        for _s_idx in 0..steps {
            let cands = ferrari_sorted_branches(a, b, tb).expect("Ferrari branches in IdealToIsogeny");
            let (mut cur_k, mut cur_log) = *stack.last().unwrap();
            if cur_log > 1 {
                let dbls = build_doublers(a, b, tb, &cands);
                while cur_log > 1 {
                    let half = cur_log / 2;
                    for _ in 0..half {
                        cur_k = kummer_dbl(&dbls, cur_k);
                    }
                    cur_log -= half;
                    stack.push((cur_k, cur_log));
                }
            }
            let (k2, ord2) = stack.pop().unwrap();
            debug_assert!(ord2 == 1 && !is_origin(k2));

            let mut chosen = None;
            for &tc in &cands {
                let Some((ap, bp, tbn, phi)) = PhiStep::from_step(a, b, tc) else { continue };
                if is_origin(phi.eval_cf(k2)) {
                    chosen = Some((ap, bp, tbn, phi));
                    break;
                }
            }
            let (ap, bp, tbn, phi) = chosen.expect("No Richelot root killed k2");
            for (pt, lg) in stack.iter_mut() {
                *pt = phi.eval_cf(*pt);
                *lg -= 1;
            }
            a = ap;
            b = bp;
            tb = tbn;
        }
        (a, b)
    }
}

// ============================================================================
// 7. Full 129-Step 4D-Kani Engine on E_0^4 (Fast Lazy WHT-16 + F_{p^4} Last Step)
// ============================================================================

struct GlueStepData {
    r_combos: [EcPt4; 16],
    r_combos_fp4: [EcPt4Fp4; 16],
    zero_indices: Vec<usize>,
    nonzero_indices: Vec<usize>,
    nz_pos: [Option<usize>; 16],
    tilde_a_orig: Theta4D,
    inv_tilde_nz: Theta4D,
    b_mat: Mat4F2,
    u_phases: [u8; 16],
}

impl GlueStepData {
    #[inline(always)]
    fn bm_dot_i(&self, m: usize, i: usize) -> bool {
        let mut s_bit = 0u8;
        for r in 0..4 {
            if ((i >> r) & 1) != 0 {
                let mut bm_r = 0u8;
                for c in 0..4 {
                    if self.b_mat[r][c] != 0 && ((m >> c) & 1) != 0 {
                        bm_r ^= 1;
                    }
                }
                s_bit ^= bm_r;
            }
        }
        s_bit != 0
    }
}

pub struct Kani4DEngine {
    f4: Fp4Ctx,
    a_e0: F2,
    b_e0: F2,
    r1_ij: EcPt,
    r2_ij: EcPt,
    /// Precomputed 8 exact 4x4 matrices (mod 2^64) of O_0 basis acting on A_0[2^64]!
    o0_mats_64: [[[u64; 4]; 4]; 8],
}

pub struct Kani4DRes {
    pub th_a1: [F2; 4],
    pub th_a2: [F2; 4],
    pub pts_a1: Vec<[F2; 4]>,
    pub pts_a2: Vec<[F2; 4]>,
}

impl Kani4DEngine {
    pub fn new(surf: &E0Surface, params: &CanonicalParams) -> Self {
        let f4 = Fp4Ctx::new(params.delta_tw);
        let a_e0 = F2::ONE;
        let b_e0 = F2::imag_unit().sqrt().unwrap();
        let h1_4 = f4.ec_half(surf.g1);
        let h2_4 = f4.ec_half(surf.g2);

        let eval_half_ij = |h: Option<(Fp4, Fp4)>, g: EcPt| -> EcPt {
            let r = f4.ec_add(f4.ec_act_i(h), f4.ec_act_pi(h)).expect("R_ij");
            assert!(r.0.c1.is_zero() && r.1.c1.is_zero());
            let r_fp2 = Some((r.0.c0, r.1.c0));
            assert_eq!(surf.ec_dbl(r_fp2), surf.ec_add(surf.act_i(g), surf.act_pi(g)));
            r_fp2
        };
        let r1_ij = eval_half_ij(h1_4, surf.g1);
        let r2_ij = eval_half_ij(h2_4, surf.g2);

        let mut eng = Self { f4, a_e0, b_e0, r1_ij, r2_ij, o0_mats_64: [[[0u64; 4]; 4]; 8] };
        eng.o0_mats_64 = eng.precompute_o0_mats_64(surf);
        eng
    }

    pub fn act_o0_on_basis(&self, surf: &E0Surface, v2x: &Vec8, p_idx: usize) -> (EcPt, EcPt) {
        let u_raw = x2_to_o0(v2x).expect("v2x in O_0");
        let mod_f = BI::pow2(surf.f);
        let u: Vec8 = std::array::from_fn(|i| u_raw[i].rem_pos(&mod_f));
        let eval_q = |c0: &BI, c1: &BI, c2: &BI, c3: &BI, g: EcPt, r: EcPt| -> EcPt {
            let mut acc = surf.ec_mul_bi(c0, g);
            if !c1.is_zero() {
                acc = surf.ec_add(acc, surf.ec_mul_bi(c1, surf.act_i(g)));
            }
            if !c2.is_zero() {
                acc = surf.ec_add(acc, surf.ec_mul_bi(c2, r));
            }
            if !c3.is_zero() {
                acc = surf.ec_add(acc, surf.ec_mul_bi(c3, surf.ec_add(g, surf.act_i(r))));
            }
            acc
        };
        if p_idx < 2 {
            let (g, r) = if p_idx == 0 { (surf.g1, self.r1_ij) } else { (surf.g2, self.r2_ij) };
            (
                eval_q(&u[0], &u[2], &u[4], &u[6], g, r),
                eval_q(&u[1], &u[3], &u[5], &u[7], g, r),
            )
        } else {
            let (g, r) = if p_idx == 2 { (surf.g1, self.r1_ij) } else { (surf.g2, self.r2_ij) };
            let aq = eval_q(&u[0], &u[2], &u[4], &u[6], g, r);
            let bq = eval_q(&u[1], &u[3], &u[5], &u[7], g, r);
            (bq, surf.ec_sub(aq, bq))
        }
    }

    fn precompute_o0_mats_64(&self, surf: &E0Surface) -> [[[u64; 4]; 4]; 8] {
        // Compute action mod 2^64 directly on A_0[2^64] = <2^{f-64}*G1, 2^{f-64}*G2>^2!
        let sh = surf.f - 64;
        let g1_64 = surf.ec_mul_pow2(sh, surf.g1);
        let g2_64 = surf.ec_mul_pow2(sh, surf.g2);
        let mut g1_pow = vec![g1_64; 64];
        let mut g2_pow = vec![g2_64; 64];
        for k in 1..64 {
            g1_pow[k] = surf.ec_dbl(g1_pow[k - 1]);
            g2_pow[k] = surf.ec_dbl(g2_pow[k - 1]);
        }
        let t1 = g1_pow[63];
        let t2 = g2_pow[63];
        let t12 = surf.ec_add(t1, t2);

        let dlp_64 = |mut rem: EcPt| -> (u64, u64) {
            let (mut c1, mut c2) = (0u64, 0u64);
            for k in 0..64 {
                let chk = surf.ec_mul_pow2(63 - k, rem);
                let (b1, b2) = if chk.is_none() {
                    (false, false)
                } else if chk == t1 {
                    (true, false)
                } else if chk == t2 {
                    (false, true)
                } else if chk == t12 {
                    (true, true)
                } else {
                    panic!("Point not in E_0[2^64]!");
                };
                if b1 {
                    c1 |= 1u64 << k;
                    rem = surf.ec_sub(rem, g1_pow[k]);
                }
                if b2 {
                    c2 |= 1u64 << k;
                    rem = surf.ec_sub(rem, g2_pow[k]);
                }
            }
            debug_assert!(rem.is_none());
            (c1, c2)
        };

        let basis = o0_basis_2x();
        let mut mats = [[[0u64; 4]; 4]; 8];
        for b_idx in 0..8 {
            for p_idx in 0..4 {
                let (p_img, q_img) = self.act_o0_on_basis(surf, &basis[b_idx], p_idx);
                let (c1, c2) = dlp_64(surf.ec_mul_pow2(sh, p_img));
                let (c3, c4) = dlp_64(surf.ec_mul_pow2(sh, q_img));
                mats[b_idx][p_idx] = [c1, c2, c3, c4];
            }
        }
        mats
    }

    fn theta_e0_fp2(&self, p: EcPt) -> [F2; 2] {
        match p {
            None => [self.a_e0, self.b_e0],
            Some((x, _)) => [self.a_e0.mul(x.sub(F2::ONE)), self.b_e0.mul(x.add(F2::ONE))],
        }
    }
    fn theta_e0_4_fp2(&self, p4: &EcPt4) -> Theta4D {
        let t = [
            self.theta_e0_fp2(p4[0]),
            self.theta_e0_fp2(p4[1]),
            self.theta_e0_fp2(p4[2]),
            self.theta_e0_fp2(p4[3]),
        ];
        std::array::from_fn(|u| {
            t[0][u & 1].mul(t[1][(u >> 1) & 1]).mul(t[2][(u >> 2) & 1]).mul(t[3][(u >> 3) & 1])
        })
    }
    fn theta_e0_fp4(&self, p: Option<(Fp4, Fp4)>) -> [Fp4; 2] {
        match p {
            None => [self.f4.lift(self.a_e0), self.f4.lift(self.b_e0)],
            Some((x, _)) => [
                self.f4.mul_fp2(self.f4.sub(x, self.f4.one()), self.a_e0),
                self.f4.mul_fp2(self.f4.add(x, self.f4.one()), self.b_e0),
            ],
        }
    }
    fn theta_e0_4_fp4(&self, p4: &EcPt4Fp4) -> Theta4DFp4 {
        let t = [
            self.theta_e0_fp4(p4[0]),
            self.theta_e0_fp4(p4[1]),
            self.theta_e0_fp4(p4[2]),
            self.theta_e0_fp4(p4[3]),
        ];
        std::array::from_fn(|u| {
            let p01 = self.f4.mul(t[0][u & 1], t[1][(u >> 1) & 1]);
            let p23 = self.f4.mul(t[2][(u >> 2) & 1], t[3][(u >> 3) & 1]);
            self.f4.mul(p01, p23)
        })
    }

    fn e0_4_2tor_to_f2_8(&self, surf: &E0Surface, p4: &EcPt4) -> [u8; 8] {
        let mut out = [0u8; 8];
        for j in 0..4 {
            match p4[j] {
                None => {}
                Some(pt) if pt == surf.p0 => { out[j] = 1; }
                Some(pt) if pt == surf.p1 => { out[4 + j] = 1; }
                Some(pt) if pt == surf.p2 => { out[j] = 1; out[4 + j] = 1; }
                _ => panic!("Not 2-torsion in E_0^4"),
            }
        }
        out
    }

    fn add_e0_4(surf: &E0Surface, a: &EcPt4, b: &EcPt4) -> EcPt4 {
        std::array::from_fn(|j| surf.ec_add(a[j], b[j]))
    }
    fn sub_e0_4(surf: &E0Surface, a: &EcPt4, b: &EcPt4) -> EcPt4 {
        std::array::from_fn(|j| surf.ec_sub(a[j], b[j]))
    }
    fn mul_pow2_e0_4(surf: &E0Surface, k: usize, a: &EcPt4) -> EcPt4 {
        std::array::from_fn(|j| surf.ec_mul_pow2(k, a[j]))
    }
    fn add_e0_4_fp4(&self, a: &EcPt4Fp4, b: &EcPt4Fp4) -> EcPt4Fp4 {
        std::array::from_fn(|j| self.f4.ec_add(a[j], b[j]))
    }
    fn sub_e0_4_fp4(&self, a: &EcPt4Fp4, b: &EcPt4Fp4) -> EcPt4Fp4 {
        std::array::from_fn(|j| self.f4.ec_sub(a[j], b[j]))
    }

    #[inline(never)]
    fn eval_glue_chain_fp2(
        &self,
        surf: &E0Surface,
        ops_m_glue: &[WeilOp],
        steps: &[GlueStepData],
        p: &EcPt4,
    ) -> Theta4D {
        if steps.is_empty() {
            return apply_weil_sp8(ops_m_glue, self.theta_e0_4_fp2(p));
        }
        let st = steps.last().unwrap();
        let prev = &steps[..steps.len() - 1];
        let th_p = self.eval_glue_chain_fp2(surf, ops_m_glue, prev, p);
        let h_p = hadamard_16(sqr_16(th_p));
        let mut t_orig = [F2::ZERO; 16];
        for &i in &st.nonzero_indices {
            t_orig[i] = h_p[i].mul(st.inv_tilde_nz[i]);
        }
        for &z_idx in &st.zero_indices {
            let mut filled = false;
            for m in 1usize..16 {
                if st.nz_pos[z_idx ^ m].is_none() {
                    continue;
                }
                let Some(&i0) = st.nonzero_indices.iter().find(|&&ii| st.nz_pos[ii ^ m].is_some() && !t_orig[ii].is_zero()) else {
                    continue;
                };
                let pm = Self::add_e0_4(surf, p, &st.r_combos[m]);
                let mm = Self::sub_e0_4(surf, p, &st.r_combos[m]);
                let th_pm = self.eval_glue_chain_fp2(surf, ops_m_glue, prev, &pm);
                let th_mm = self.eval_glue_chain_fp2(surf, ops_m_glue, prev, &mm);
                let h_pm = hadamard_16(mul_16(th_pm, th_mm));
                let denom_at = |idx: usize| -> F2 {
                    let v = st.tilde_a_orig[idx ^ m];
                    if st.bm_dot_i(m, idx) { v.neg() } else { v }
                };
                let mu = h_pm[i0].mul(t_orig[i0].mul(denom_at(i0)).inv());
                t_orig[z_idx] = h_pm[z_idx].mul(mu.mul(denom_at(z_idx)).inv());
                filled = true;
                break;
            }
            assert!(filled, "Failed to fill zero index in gluing (fp2)");
        }
        hadamard_16(apply_u_phases(&st.u_phases, t_orig))
    }

    #[inline(never)]
    fn eval_glue_chain_fp4(
        &self,
        ops_m_glue: &[WeilOp],
        steps: &[GlueStepData],
        p4: &EcPt4Fp4,
    ) -> Theta4DFp4 {
        if steps.is_empty() {
            return self.f4.apply_weil_sp8(ops_m_glue, self.theta_e0_4_fp4(p4));
        }
        let st = steps.last().unwrap();
        let prev = &steps[..steps.len() - 1];
        let th_p = self.eval_glue_chain_fp4(ops_m_glue, prev, p4);
        let h_p = self.f4.hadamard_16(self.f4.sqr_16(th_p));
        let mut t_orig = [self.f4.zero(); 16];
        for &i in &st.nonzero_indices {
            t_orig[i] = self.f4.mul_fp2(h_p[i], st.inv_tilde_nz[i]);
        }
        for &z_idx in &st.zero_indices {
            let mut filled = false;
            for m in 1usize..16 {
                if st.nz_pos[z_idx ^ m].is_none() {
                    continue;
                }
                let Some(&i0) = st.nonzero_indices.iter().find(|&&ii| st.nz_pos[ii ^ m].is_some() && !self.f4.is_zero(t_orig[ii])) else {
                    continue;
                };
                let pm = self.add_e0_4_fp4(p4, &st.r_combos_fp4[m]);
                let mm = self.sub_e0_4_fp4(p4, &st.r_combos_fp4[m]);
                let th_pm = self.eval_glue_chain_fp4(ops_m_glue, prev, &pm);
                let th_mm = self.eval_glue_chain_fp4(ops_m_glue, prev, &mm);
                let h_pm = self.f4.hadamard_16(self.f4.mul_16(th_pm, th_mm));
                let denom_at = |idx: usize| -> F2 {
                    let v = st.tilde_a_orig[idx ^ m];
                    if st.bm_dot_i(m, idx) { v.neg() } else { v }
                };
                let mu = self.f4.div(h_pm[i0], self.f4.mul_fp2(t_orig[i0], denom_at(i0)));
                t_orig[z_idx] = self.f4.div(h_pm[z_idx], self.f4.mul_fp2(mu, denom_at(z_idx)));
                filled = true;
                break;
            }
            assert!(filled, "Failed to fill zero index in gluing (fp4)");
        }
        self.f4.hadamard_16(self.f4.apply_u_phases(&st.u_phases, t_orig))
    }

    #[inline(never)]
    fn build_glue_step(
        &self,
        surf: &E0Surface,
        ops_m_glue: &[WeilOp],
        prev_steps: &[GlueStepData],
        r_e0_fp2: &[EcPt4; 4],
    ) -> Option<(Theta4D, GlueStepData)> {
        let o4: EcPt4 = [None, None, None, None];
        let th0 = self.eval_glue_chain_fp2(surf, ops_m_glue, prev_steps, &o4);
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
        let mut r_combos: [EcPt4; 16] = [o4; 16];
        let mut r_combos_fp4: [EcPt4Fp4; 16] = [[None; 4]; 16];
        let mut u_arr = [[F2::ZERO; 16]; 16];
        for m in 1usize..16 {
            let lsb = m & m.wrapping_neg();
            let j = lsb.trailing_zeros() as usize;
            r_combos[m] = Self::add_e0_4(surf, &r_combos[m ^ lsb], &r_e0_fp2[j]);
            r_combos_fp4[m] = std::array::from_fn(|k| {
                r_combos[m][k].map(|(px, py)| (self.f4.lift(px), self.f4.lift(py)))
            });
            u_arr[m] = hadamard_16(sqr_16(self.eval_glue_chain_fp2(surf, ops_m_glue, prev_steps, &r_combos[m])));
        }

        let mut s_root = [F2::ZERO; 16];
        let mut inv_s_root = [F2::ZERO; 16];
        {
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
                inv_s_root[i] = inv_acc.mul(pref[pos]);
                inv_acc = inv_acc.mul(s_root[i]);
            }
        }

        const SYM_PAIRS: [(usize, usize); 10] = [
            (0, 0), (0, 1), (0, 2), (0, 3),
            (1, 1), (1, 2), (1, 3),
            (2, 2), (2, 3), (3, 3),
        ];
        let n_vars = n_nz + 10 + 15;
        let mut eq_rows = Vec::with_capacity(200);
        for m in 1usize..16 {
            let mut c_m: Option<F2> = None;
            for &i in &nonzero_indices {
                let t = i ^ m;
                let Some(pos_t) = nz_pos[t] else { continue };
                let pos_i = nz_pos[i].unwrap();
                let r_val = u_arr[m][i].mul(inv_s_root[i].mul(inv_s_root[t]));
                let sig = if let Some(cm) = c_m {
                    if r_val == cm { 0u8 } else if r_val == cm.neg() { 1u8 } else { return None }
                } else {
                    c_m = Some(r_val);
                    0u8
                };
                let mut row = (1u64 << pos_i) ^ (1u64 << pos_t);
                for (b_idx, &(r, s)) in SYM_PAIRS.iter().enumerate() {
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
                row |= 1u64 << (n_nz + 10 + (m - 1));
                eq_rows.push((row, sig));
            }
        }
        let sol = solve_f2_linear_u64(&eq_rows, n_vars)?;
        let mut b_mat = [[0u8; 4]; 4];
        for (b_idx, &(r, s)) in SYM_PAIRS.iter().enumerate() {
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
                inv_tilde_nz[i] = inv_s_root[i].neg();
            } else {
                tilde_a_orig[i] = s_root[i];
                inv_tilde_nz[i] = inv_s_root[i];
            }
        }
        let u_phases = precompute_u_phases(&b_mat);
        let null_next = norm_proj_16(hadamard_16(apply_u_phases(&u_phases, tilde_a_orig)));
        Some((
            null_next,
            GlueStepData {
                r_combos,
                r_combos_fp4,
                zero_indices,
                nonzero_indices,
                nz_pos,
                tilde_a_orig,
                inv_tilde_nz,
                b_mat,
                u_phases,
            },
        ))
    }

    #[inline(never)]
    pub fn evaluate_kani_4d(
        &self,
        surf: &E0Surface,
        n1: &O5,
        theta_2x: &Vec8,
        push_a0_pts: &[(EcPt, EcPt)],
    ) -> Option<Kani4DRes> {
        let e_kani = surf.f; // 129
        let z0 = O5::zero();
        let n1_2x = o5_quat_to_2x(n1, &z0, &z0, &z0);
        let t_ker_e0: [EcPt4; 4] = std::array::from_fn(|p_idx| {
            let a_pt = self.act_o0_on_basis(surf, &n1_2x, p_idx);
            let b_pt = self.act_o0_on_basis(surf, theta_2x, p_idx);
            [a_pt.0, a_pt.1, b_pt.0, b_pt.1]
        });
        let h_lift_fp4: [EcPt4Fp4; 4] = std::array::from_fn(|j| {
            std::array::from_fn(|k| self.f4.ec_half(t_ker_e0[j][k]))
        });
        let k1_e0: [EcPt4; 4] = std::array::from_fn(|j| Self::mul_pow2_e0_4(surf, e_kani - 1, &t_ker_e0[j]));
        let k1_vecs: [[u8; 8]; 4] = std::array::from_fn(|j| self.e0_4_2tor_to_f2_8(surf, &k1_e0[j]));
        let m_glue = build_symp_matrix_for_kernel(&k1_vecs)?;
        let ops_m_glue = decompose_sp8_f2(&m_glue)?;

        let p_push_e0: Vec<EcPt4> = push_a0_pts.iter().map(|&(p, q)| [p, q, None, None]).collect();
        let last_fp2_step = e_kani - 1; // 128
        const SYM_PAIRS: [(usize, usize); 10] = [
            (0, 0), (0, 1), (0, 2), (0, 3),
            (1, 1), (1, 2), (1, 3),
            (2, 2), (2, 3), (3, 3),
        ];

        let mut min_g = 1usize;
        let (null_final, p_final) = loop {
            let mut glue_steps: Vec<GlueStepData> = Vec::with_capacity(4);
            let mut step = 0usize;
            let mut null_c = [F2::ZERO; 16];
            while step < last_fp2_step {
                step += 1;
                let r_step_e0: [EcPt4; 4] = std::array::from_fn(|j| {
                    Self::mul_pow2_e0_4(surf, e_kani - 1 - step, &t_ker_e0[j])
                });
                let (nn, gdata) = self.build_glue_step(surf, &ops_m_glue, &glue_steps, &r_step_e0)?;
                null_c = nn;
                glue_steps.push(gdata);
                let a_next = hadamard_16(sqr_16(null_c));
                if step >= min_g && a_next.iter().all(|x| !x.is_zero()) {
                    break;
                }
            }
            let t_c: [Theta4D; 4] = std::array::from_fn(|j| {
                self.eval_glue_chain_fp2(surf, &ops_m_glue, &glue_steps, &t_ker_e0[j])
            });
            let mut p_c: Vec<Theta4D> = p_push_e0
                .iter()
                .map(|pt| self.eval_glue_chain_fp2(surf, &ops_m_glue, &glue_steps, pt))
                .collect();
            let mut h_c: [Theta4DFp4; 4] = std::array::from_fn(|j| {
                self.eval_glue_chain_fp4(&ops_m_glue, &glue_steps, &h_lift_fp4[j])
            });

            let mut stack: Vec<([Theta4D; 4], usize)> = Vec::with_capacity(16);
            stack.push((t_c, last_fp2_step - (step + 1)));

            let mut fail_s = 0usize;
            for s in (step + 1)..=last_fp2_step {
                let a_cur = hadamard_16(sqr_16(null_c));
                if a_cur.iter().any(|x| x.is_zero()) {
                    fail_s = s;
                    break;
                }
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
                debug_assert_eq!(rem_d, 0);

                // Fast 4-sqrt + 1-inv generic step (identical to kani4d_verifier.rs!)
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
                let sq_out = F2::sqrt_batch_4([
                    a_cur[1].mul(inv_a0),
                    a_cur[2].mul(inv_a0),
                    a_cur[4].mul(inv_a0),
                    a_cur[8].mul(inv_a0),
                ])?;
                let mut u0s = [F2::ZERO; 4];
                for j in 0..4 {
                    let bit = 1usize << j;
                    s_root_g[bit] = sq_out[j];
                    inv_s_root[bit] = sq_out[j].mul(a0).mul(inv_a_cur[bit]);
                    u0s[j] = u_arr_g[j][0];
                }
                let p01 = u0s[0].mul(u0s[1]);
                let p23 = u0s[2].mul(u0s[3]);
                let inv_all = p01.mul(p23).inv();
                let inv_01 = inv_all.mul(p23);
                let inv_23 = inv_all.mul(p01);
                let inv_cj = [
                    s_root_g[1].mul(inv_01.mul(u0s[1])),
                    s_root_g[2].mul(inv_01.mul(u0s[0])),
                    s_root_g[4].mul(inv_23.mul(u0s[3])),
                    s_root_g[8].mul(inv_23.mul(u0s[2])),
                ];
                for &i in &[3usize, 5, 6, 9, 10, 12, 7, 11, 13, 14, 15] {
                    let j = i.trailing_zeros() as usize;
                    let prev = i ^ (1 << j);
                    let sr = u_arr_g[j][prev].mul(inv_cj[j]).mul(inv_s_root[prev]);
                    s_root_g[i] = sr;
                    inv_s_root[i] = sr.mul(a0).mul(inv_a_cur[i]);
                }

                let mut eq_g = [(0u64, 0u8); 64];
                let mut eq_len = 0usize;
                for j in 0..4 {
                    let uj = u_arr_g[j];
                    let bit = 1usize << j;
                    let mut c_j: Option<F2> = None;
                    for i in 0..16 {
                        let t = i ^ bit;
                        if i > t {
                            continue;
                        }
                        let inv_pair = inv_s_root[i].mul(inv_s_root[t]);
                        for &idx in &[i, t] {
                            let r_val = uj[idx].mul(inv_pair);
                            let sig = if let Some(cj) = c_j {
                                if r_val == cj { 0u8 } else if r_val == cj.neg() { 1u8 } else { return None }
                            } else {
                                c_j = Some(r_val);
                                0u8
                            };
                            let mut row = (1u64 << i) ^ (1u64 << t);
                            for (b_idx, &(r, ss)) in SYM_PAIRS.iter().enumerate() {
                                let cond = if r == ss {
                                    r == j && ((idx >> r) & 1) != 0
                                } else {
                                    (ss == j && ((idx >> r) & 1) != 0) ^ (r == j && ((idx >> ss) & 1) != 0)
                                };
                                if cond {
                                    row ^= 1u64 << (16 + b_idx);
                                }
                            }
                            row |= 1u64 << (16 + 10 + j);
                            eq_g[eq_len] = (row, sig);
                            eq_len += 1;
                        }
                    }
                }
                let sol_g = solve_f2_linear_u64_stack(eq_g, eq_len, 30)?;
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
                let mut b_mat_g = [[0u8; 4]; 4];
                for (b_idx, &(r, ss)) in SYM_PAIRS.iter().enumerate() {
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
                for pt in p_c.iter_mut() {
                    let h_lazy = hadamard_16_lazy(sqr_16(*pt));
                    let t_orig = mul_16_lazy_canon(h_lazy, inv_tilde_g);
                    *pt = hadamard_16(apply_u_phases(&u_phases, t_orig));
                }
                for hj in h_c.iter_mut() {
                    let hp = self.f4.hadamard_16(self.f4.sqr_16(*hj));
                    let t_orig: Theta4DFp4 = std::array::from_fn(|i| self.f4.mul_fp2(hp[i], inv_tilde_g[i]));
                    *hj = self.f4.hadamard_16(self.f4.apply_u_phases(&u_phases, t_orig));
                }
            }

            if fail_s != 0 {
                assert!(fail_s <= 6, "Zero dual null at late step {}", fail_s);
                min_g = fail_s;
                continue;
            }

            // Final step 129 using H_c in F_{p^4}!
            let a_last = hadamard_16(sqr_16(null_c));
            if a_last.iter().any(|x| x.is_zero()) {
                return None;
            }
            let mut s_root = [F2::ZERO; 16];
            for chunk in 0..4 {
                let sq = F2::sqrt_batch_4([
                    a_last[chunk * 4],
                    a_last[chunk * 4 + 1],
                    a_last[chunk * 4 + 2],
                    a_last[chunk * 4 + 3],
                ])?;
                for k in 0..4 {
                    s_root[chunk * 4 + k] = sq[k];
                }
            }
            let inv_s_root = batch_inv_16(s_root)?;
            let u_fp4: [Theta4DFp4; 4] = std::array::from_fn(|j| self.f4.hadamard_16(self.f4.sqr_16(h_c[j])));
            let mut eq_l = [(0u64, 0u8); 64];
            let mut eq_len = 0usize;
            for j in 0..4 {
                let bit = 1usize << j;
                let mut c_j: Option<Fp4> = None;
                for i in 0..16 {
                    let t = i ^ bit;
                    let inv_pair = inv_s_root[i].mul(inv_s_root[t]);
                    let r_val = self.f4.mul_fp2(u_fp4[j][i], inv_pair);
                    let sig = if let Some(cj) = c_j {
                        if r_val == cj { 0u8 } else if r_val == self.f4.neg(cj) { 1u8 } else { return None }
                    } else {
                        c_j = Some(r_val);
                        0u8
                    };
                    let mut row = (1u64 << i) ^ (1u64 << t);
                    for r in 0..4 {
                        if ((i >> r) & 1) != 0 {
                            row ^= 1u64 << (16 + r * 4 + j);
                        }
                    }
                    row |= 1u64 << (16 + 16 + j);
                    eq_l[eq_len] = (row, sig);
                    eq_len += 1;
                }
            }
            let sol_l = solve_f2_linear_u64_stack(eq_l, eq_len, 36)?;
            let mut tilde_orig = [F2::ZERO; 16];
            let mut inv_tilde = [F2::ZERO; 16];
            for i in 0..16 {
                if ((sol_l >> i) & 1) != 0 {
                    tilde_orig[i] = s_root[i].neg();
                    inv_tilde[i] = inv_s_root[i].neg();
                } else {
                    tilde_orig[i] = s_root[i];
                    inv_tilde[i] = inv_s_root[i];
                }
            }
            let null_end = norm_proj_16(hadamard_16(tilde_orig));
            let p_end: Vec<Theta4D> = p_c
                .into_iter()
                .map(|pt| {
                    let h_lazy = hadamard_16_lazy(sqr_16(pt));
                    norm_proj_16(hadamard_16(mul_16_lazy_canon(h_lazy, inv_tilde)))
                })
                .collect();
            break (null_end, p_end);
        };

        // Product splitting via 36-null 12-vs-4 dichotomy!
        let (m_sp_opt, n_van) = find_splitting_sp8(null_final);
        if n_van != 36 {
            return None;
        }
        let m_sp = m_sp_opt?;
        let ops_sp = decompose_sp8_f2(&m_sp)?;
        let null_split = norm_proj_16(apply_weil_sp8(&ops_sp, null_final));
        let (th_a1, th_a2) = extract_product_factors(null_split)?;
        let mut pts_a1 = Vec::with_capacity(p_final.len());
        let mut pts_a2 = Vec::with_capacity(p_final.len());
        for pt in p_final {
            let pt_split = norm_proj_16(apply_weil_sp8(&ops_sp, pt));
            let (p1, p2) = extract_product_factors(pt_split)?;
            pts_a1.push(p1);
            pts_a2.push(p2);
        }
        Some(Kani4DRes { th_a1, th_a2, pts_a1, pts_a2 })
    }
}

// ============================================================================
// 8. Forward Challenge Walk + Dual_Ch Packing + Twist-Safe IsogenyToIdeal
// ============================================================================

fn forward_challenge_walk_with_dual(
    a_com: F2,
    b_com: F2,
    raw_c: &[u8],
    l_ch: usize,
) -> Option<(F2, F2, Vec<F2>, bool, Vec<u8>)> {
    let r5_com = r5_coeffs(a_com, b_com);
    let r5_sorted = find_all_roots_fp2_safe(&Poly::from_slice(&r5_com), 40)?;
    if r5_sorted.len() != 5 {
        return None;
    }
    let t0 = r5_sorted[(raw_c[0] % 5) as usize];
    let (mut fa, mut fb, mut ftb) = t2_step_with_back(a_com, b_com, t0)?;
    let mut ch_roots = Vec::with_capacity(l_ch);
    let mut verts = Vec::with_capacity(l_ch + 1);
    let mut t_backs = Vec::with_capacity(l_ch + 1);
    ch_roots.push(t0);
    verts.push((a_com, b_com));
    verts.push((fa, fb));
    t_backs.push(F2::ZERO);
    t_backs.push(ftb);

    for st_i in 1..l_ch {
        let cands = ferrari_sorted_branches(fa, fb, ftb)?;
        let tf = cands[(raw_c[st_i] & 3) as usize];
        let (an, bn, tbn) = t2_step_with_back(fa, fb, tf)?;
        ch_roots.push(tf);
        fa = an;
        fb = bn;
        ftb = tbn;
        verts.push((fa, fb));
        t_backs.push(ftb);
    }

    let (a_ch, b_ch) = verts[l_ch];
    let r5_ch = r5_coeffs(a_ch, b_ch);
    let r5_ch_sorted = find_all_roots_fp2_safe(&Poly::from_slice(&r5_ch), 40)?;
    if r5_ch_sorted.len() != 5 {
        return None;
    }
    let idx0 = r5_ch_sorted.iter().position(|&x| x == t_backs[l_ch])?;
    let dual_step0_is4 = idx0 == 4;
    let mut dual_indices = Vec::with_capacity(l_ch);
    dual_indices.push(if dual_step0_is4 { 0u8 } else { idx0 as u8 });

    let (mut cur_a, mut cur_b, mut cur_tb) = t2_step_with_back(a_ch, b_ch, t_backs[l_ch])?;
    debug_assert_eq!((cur_a, cur_b), verts[l_ch - 1]);
    for j in 1..l_ch {
        let k_vert = l_ch - j;
        let cands_b = ferrari_sorted_branches(cur_a, cur_b, cur_tb)?;
        let idx_j = cands_b.iter().position(|&x| x == t_backs[k_vert])?;
        dual_indices.push(idx_j as u8);
        let (an, bn, tbn) = t2_step_with_back(cur_a, cur_b, t_backs[k_vert])?;
        cur_a = an;
        cur_b = bn;
        cur_tb = tbn;
    }
    debug_assert_eq!((cur_a, cur_b), (a_com, b_com));

    let mut dual_ch_bytes = vec![0u8; (2 * l_ch + 7) / 8];
    for (j, &idx) in dual_indices.iter().enumerate() {
        let bit_pos = 2 * j;
        dual_ch_bytes[bit_pos >> 3] |= (idx & 3) << (bit_pos & 7);
    }
    Some((a_ch, b_ch, ch_roots, dual_step0_is4, dual_ch_bytes))
}

fn inv_u64_mod_2_64(a: u64) -> u64 {
    let mut inv = 1u64;
    for _ in 0..6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(inv)));
    }
    inv
}

fn annihilator_ideal_of_a0_point_64(o0_mats_64: &[[[u64; 4]; 4]; 8], coords_4: [u64; 4]) -> [Vec8; 8] {
    let mut m = [[0u64; 8]; 4];
    for j in 0..8 {
        for p_idx in 0..4 {
            let cp = coords_4[p_idx];
            if cp == 0 {
                continue;
            }
            let img = o0_mats_64[j][p_idx];
            for r in 0..4 {
                m[r][j] = m[r][j].wrapping_add(cp.wrapping_mul(img[r]));
            }
        }
    }
    let mut piv_cols = Vec::with_capacity(4);
    let mut free_cols: Vec<usize> = (0..8).collect();
    for r in 0..4 {
        let piv = *free_cols.iter().find(|&&c| (m[r][c] & 1) == 1).expect("primitive order-2^64 point");
        free_cols.retain(|&c| c != piv);
        piv_cols.push(piv);
        let inv_p = inv_u64_mod_2_64(m[r][piv]);
        for c in 0..8 {
            m[r][c] = m[r][c].wrapping_mul(inv_p);
        }
        for r2 in 0..4 {
            if r2 != r && m[r2][piv] != 0 {
                let fac = m[r2][piv];
                for c in 0..8 {
                    m[r2][c] = m[r2][c].wrapping_sub(fac.wrapping_mul(m[r][c]));
                }
            }
        }
    }
    let mod64 = BI::pow2(64);
    let mut rows = Vec::with_capacity(12);
    for i in 0..8 {
        let mut r: Vec8 = std::array::from_fn(|_| BI::zero());
        r[i] = mod64.clone();
        rows.push(r);
    }
    for &fc in &free_cols {
        let mut u: Vec8 = std::array::from_fn(|_| BI::zero());
        u[fc] = BI::one();
        for (r, &pc) in piv_cols.iter().enumerate() {
            u[pc] = BI::from_u64(m[r][fc].wrapping_neg());
        }
        rows.push(u);
    }
    hnf_z8(&rows)
}

fn lift_kani_7_on_h5(th_side: [F2; 4], pts_side: &[[F2; 4]], jac_target: &H5Jac) -> Option<[Div; 4]> {
    let l_s = build_theta_to_kummer_cf_matrix(th_side, jac_target.a, jac_target.b, Some(jac_target.roots6))?;
    let k_pts: [[F2; 4]; 7] = std::array::from_fn(|i| mat4_vec(&l_s, pts_side[i]));
    let d0 = jac_target.kummer_cf_to_mumford(k_pts[0])?;
    let mut ds: Vec<Div> = Vec::with_capacity(4);
    ds.push(d0.clone());
    for (j_idx, sum_k) in [(1usize, k_pts[4]), (2, k_pts[5]), (3, k_pts[6])] {
        let dj = jac_target.kummer_cf_to_mumford(k_pts[j_idx])?;
        if proj_eq4(jac_target.mumford_to_kummer_cf(&jac_target.add(&d0, &dj)), sum_k) {
            ds.push(dj);
        } else {
            let neg_dj = jac_target.neg(&dj);
            if proj_eq4(jac_target.mumford_to_kummer_cf(&jac_target.add(&d0, &neg_dj)), sum_k) {
                ds.push(neg_dj);
            } else {
                return None;
            }
        }
    }
    Some([ds[0].clone(), ds[1].clone(), ds[2].clone(), ds[3].clone()])
}

/// Precompute the message-independent X_com torsion push (4D-Kani + 64-step pows + i_com_1)
/// so `sign_online` skips ALL of `X_com`'s 4D-Kani work!
fn precompute_com_push_state(
    ctx: &SignerCtx,
    i_com: &[Vec8; 8],
    e_com: usize,
    qres_com: &QlapotiRes,
    a_com: F2,
    b_com: F2,
) -> (H5Jac, Vec<Vec<Div>>, [Vec8; 8]) {
    let l_ch = 64usize;
    let sh = ctx.surf.f - l_ch;
    let g1 = ctx.surf.ec_mul_pow2(sh, ctx.surf.g1);
    let g2 = ctx.surf.ec_mul_pow2(sh, ctx.surf.g2);
    let push_pts = [
        (g1, None),
        (None, g1),
        (g2, None),
        (None, g2),
        (g1, g1),
        (ctx.surf.ec_add(g1, g2), None),
        (g1, g2),
    ];
    let kres = ctx
        .kani
        .evaluate_kani_4d(&ctx.surf, &qres_com.n1, &qres_com.theta_2x, &push_pts)
        .expect("4D-Kani for I_com");
    let j123_com = igusa_j123_from_poly(&h5_sextic_coeffs(a_com, b_com)).unwrap();
    let j123_1 = g2_theta_to_rosenhain(kres.th_a1)
        .and_then(|(l, m, n)| igusa_j123_from_poly(&poly_from_rosenhain(l, m, n)));
    let (th_null, th_pts) = if j123_1 == Some(j123_com) {
        (kres.th_a1, &kres.pts_a1)
    } else {
        (kres.th_a2, &kres.pts_a2)
    };

    let mut jac = H5Jac::new(a_com, b_com, None, None).unwrap();
    let roots6 = jac.roots6;
    let ds = if let Some(d) = lift_kani_7_on_h5(th_null, th_pts, &jac) {
        d
    } else {
        jac = H5Jac::new(a_com, b_com, Some(ctx.params.delta_tw), Some(roots6)).unwrap();
        lift_kani_7_on_h5(th_null, th_pts, &jac).expect("twist lift failed for X_com")
    };

    let mut pows: Vec<Vec<Div>> = vec![Vec::with_capacity(l_ch); 4];
    for r in 0..4 {
        pows[r].push(ds[r].clone());
        for _ in 1..l_ch {
            let nxt = jac.dbl(pows[r].last().unwrap());
            pows[r].push(nxt);
        }
    }
    let i_com_1 = left_ideal_mul_right_elt(
        i_com,
        &q_conj_2x(&qres_com.alpha1_k),
        &O5::of_bi(BI::pow2(e_com)),
        &ctx.p_bi,
    )
    .expect("I_com_1");
    (jac, pows, i_com_1)
}

#[inline(never)]
fn challenge_walk_to_ideal_from_state(
    ctx: &SignerCtx,
    qres_com: &QlapotiRes,
    a_com: F2,
    b_com: F2,
    jac: &H5Jac,
    pows: &[Vec<Div>],
    i_com_1: &[Vec8; 8],
    ch_roots: &[F2],
) -> [Vec8; 8] {
    let l_ch = ch_roots.len();
    assert_eq!(l_ch, 64);

    let mut phi_chain = Vec::with_capacity(l_ch);
    let (mut ac, mut bc) = (a_com, b_com);
    for &t_s in ch_roots {
        let (ap, bp, _, phi) = PhiStep::from_step(ac, bc, t_s).expect("PhiStep on ch_roots");
        phi_chain.push(phi);
        ac = ap;
        bc = bp;
    }

    let is_killed_by_prefix = |d_pt: &Div, n_steps: usize| -> bool {
        let mut k_cur = jac.mumford_to_kummer_cf(d_pt);
        for s_i in 0..n_steps {
            k_cur = phi_chain[s_i].eval_cf(k_cur);
        }
        is_origin(k_cur)
    };

    let (t1_2, t3_2, t4_2) = (&pows[0][l_ch - 1], &pows[2][l_ch - 1], &pows[3][l_ch - 1]);
    let mut case_b1 = false;
    let (mut lam_a, mut lam_b) = (0u64, 0u64);
    'step0: for u in 0u64..2 {
        for v in 0u64..2 {
            let mut cand = t1_2.clone();
            if u == 1 { cand = jac.add(&cand, t3_2); }
            if v == 1 { cand = jac.add(&cand, t4_2); }
            if is_killed_by_prefix(&cand, 1) {
                case_b1 = true;
                lam_a = u;
                lam_b = v;
                break 'step0;
            }
        }
    }
    if !case_b1 {
        assert!(is_killed_by_prefix(t3_2, 1), "Step 0 challenge Hensel lift failed");
    }

    let (base_idx, shft_idx) = if case_b1 { (0usize, (2usize, 3usize)) } else { (2usize, (0usize, 1usize)) };
    let h0 = &pows[shft_idx.0][l_ch - 1];
    let h1 = &pows[shft_idx.1][l_ch - 1];
    for k in 1..l_ch {
        let m_pow = l_ch - 1 - k;
        let q_sh = jac.multi_mul_2(
            U256::from_u64(lam_a),
            &pows[shft_idx.0][m_pow],
            U256::from_u64(lam_b),
            &pows[shft_idx.1][m_pow],
        );
        let q_base = jac.add(&pows[base_idx][m_pow], &q_sh);
        let mut found = None;
        'uv: for u in 0u64..2 {
            for v in 0u64..2 {
                let mut cand = q_base.clone();
                if u == 1 { cand = jac.add(&cand, h0); }
                if v == 1 { cand = jac.add(&cand, h1); }
                if is_killed_by_prefix(&cand, k + 1) {
                    found = Some((u, v));
                    break 'uv;
                }
            }
        }
        let (u, v) = found.expect("Challenge Hensel lift failed");
        if u == 1 { lam_a |= 1u64 << k; }
        if v == 1 { lam_b |= 1u64 << k; }
    }

    let coords_4 = if case_b1 { [1, lam_a, 0, lam_b] } else { [lam_a, 1, lam_b, 0] };
    let j_ch_0 = annihilator_ideal_of_a0_point_64(&ctx.kani.o0_mats_64, coords_4);

    let mut rows_inter = Vec::with_capacity(16);
    for row in i_com_1 {
        rows_inter.push(std::array::from_fn(|k| row[k].shl(l_ch)));
    }
    for row in &j_ch_0 {
        let v2x = q_scale_o5_2x(&qres_com.n1, &o0_to_2x(row));
        rows_inter.push(x2_to_o0(&v2x).unwrap());
    }
    let h_inter = hnf_z8(&rows_inter);
    left_ideal_mul_right_elt(&h_inter, &qres_com.alpha1_k, &qres_com.n1, &ctx.p_bi)
        .expect("H_com_ch")
}

#[inline(never)]
fn challenge_walk_to_ideal(
    ctx: &SignerCtx,
    i_com: &[Vec8; 8],
    e_com: usize,
    qres_com: &QlapotiRes,
    a_com: F2,
    b_com: F2,
    ch_roots: &[F2],
) -> [Vec8; 8] {
    let (jac, pows, i_com_1) = precompute_com_push_state(ctx, i_com, e_com, qres_com, a_com, b_com);
    challenge_walk_to_ideal_from_state(ctx, qres_com, a_com, b_com, &jac, &pows, &i_com_1, ch_roots)
}

// ============================================================================
// 9. 4D Jacobian DLP, 4x4 Mod-2^k Matrix Algebra & 3-Entry O_5 Compression
// ============================================================================

/// Shared O(k log k) divide-and-conquer 4D discrete log in J[2^k] across N target points at once!
/// Caches 16-entry Shamir LUTs per offset across all targets (~3x faster than rebuilding!).
fn jac_4d_dlog_2pow_n<const N: usize>(
    jac: &H5Jac,
    basis4: &[Div; 4],
    targets: &[Div; N],
    k_exp: usize,
) -> [[U256; 4]; N] {
    let mut pows: Vec<Vec<Div>> = vec![Vec::with_capacity(k_exp); 4];
    for r in 0..4 {
        pows[r].push(basis4[r].clone());
        for _ in 1..k_exp {
            let nxt = jac.dbl(pows[r].last().unwrap());
            pows[r].push(nxt);
        }
    }
    let mut lut_cache: Vec<Option<Vec<Div>>> = vec![None; k_exp];
    let mut lut_last: Vec<Div> = Vec::with_capacity(16);
    for mask in 0usize..16 {
        let mut acc = jac.id.clone();
        for r in 0..4 {
            if ((mask >> r) & 1) != 0 {
                acc = jac.add(&acc, &pows[r][k_exp - 1]);
            }
        }
        lut_last.push(acc);
    }
    lut_cache[k_exp - 1] = Some(lut_last);

    fn dlog_rec(
        jac: &H5Jac,
        pows: &[Vec<Div>],
        lut_cache: &mut [Option<Vec<Div>>],
        k_exp: usize,
        rem: &Div,
        len: usize,
    ) -> [U256; 4] {
        if len == 1 {
            let lut = lut_cache[k_exp - 1].as_ref().unwrap();
            let mask = lut.iter().position(|d| *d == *rem).expect("Point not in <basis4>");
            return [
                U256::from_u64((mask & 1) as u64),
                U256::from_u64(((mask >> 1) & 1) as u64),
                U256::from_u64(((mask >> 2) & 1) as u64),
                U256::from_u64(((mask >> 3) & 1) as u64),
            ];
        }
        let lo_len = len / 2;
        let hi_len = len - lo_len;
        let rem_lo = jac.mul_pow2(hi_len, rem);
        let c_lo = dlog_rec(jac, pows, lut_cache, k_exp, &rem_lo, lo_len);
        let offset = k_exp - len;
        if lut_cache[offset].is_none() {
            let base_off = [
                pows[0][offset].clone(),
                pows[1][offset].clone(),
                pows[2][offset].clone(),
                pows[3][offset].clone(),
            ];
            lut_cache[offset] = Some(jac.build_lut_4(&base_off));
        }
        let sub_pt = jac.multi_mul_4_lut(c_lo, lut_cache[offset].as_ref().unwrap());
        let rem_hi = jac.sub(rem, &sub_pt);
        let c_hi = dlog_rec(jac, pows, lut_cache, k_exp, &rem_hi, hi_len);
        std::array::from_fn(|r| c_lo[r].wrapping_add(c_hi[r].shl(lo_len)))
    }

    std::array::from_fn(|t| dlog_rec(jac, &pows, &mut lut_cache, k_exp, &targets[t], k_exp))
}

fn pack_header_v2(
    e_ver: usize,
    piv: u8,
    ch_factor: u8,
    orient_idx: usize,
    dual_step0_is4: bool,
) -> u8 {
    let e_off = (e_ver - E_VER_BASE) as u8;
    assert!(e_off <= 1 && piv < 4 && ch_factor < 2 && orient_idx < 2);
    let val = (e_off << 5) | (piv << 3) | (ch_factor << 2) | ((orient_idx as u8) << 1) | (dual_step0_is4 as u8);
    assert!(val < 64);
    val
}

// ============================================================================
// 10. Public Standalone Native Rust API:
//     `SignerCtx`, `keygen_rust`, `precompute_commitment`, `sign_online`,
//     `sign_full`, and Watch-Only `Humbert-HD` (`derive_hd_child_pk/sk`)
// ============================================================================

pub struct SignerCtx {
    pub params: CanonicalParams,
    pub p_bi: BI,
    pub surf: E0Surface,
    pub kani: Kani4DEngine,
    s2s_cache: SmallSplitPrimeCache,
    brahma_offs: Vec<(i64, i64, i64, i64)>,
}

impl SignerCtx {
    pub fn new() -> Self {
        let params = CanonicalParams::new();
        let p_bi = U256(F2::P_LIMBS).to_bi();
        debug_assert_eq!(p_bi, BI::from_dec_str(F2::P_DEC));
        let surf = E0Surface::new(&p_bi);
        let kani = Kani4DEngine::new(&surf, &params);
        let s2s_cache = SmallSplitPrimeCache::new();
        let brahma_offs = build_brahma_offs();
        Self { params, p_bi, surf, kani, s2s_cache, brahma_offs }
    }
}

#[derive(Clone, Debug)]
pub struct PublicKey {
    pub pk_a: F2,
    pub pk_b: F2,
    pub wire: Vec<u8>,
}

pub struct SecretKey {
    pub i_sk: [Vec8; 8],
    pub e_sk: usize,
    pub qres_sk: QlapotiRes,
    pub pk_a: F2,
    pub pk_b: F2,
    pub j123_pk: [F2; 3],
    pub cached_pk_basis: CanonicalBasis,
}

/// Reusable precomputed commitment (independent of message AND secret key!).
/// Includes precomputed X_com 4D-Kani torsion push state so `sign_online` skips X_com Kani completely!
pub struct PrecompCommitment {
    pub qres_com: QlapotiRes,
    pub com_a: F2,
    pub com_b: F2,
    pub com_jac: H5Jac,
    pub com_pows: Vec<Vec<Div>>,
    pub i_com_1: [Vec8; 8],
    pub com_tries: usize,
    pub commit_ms: f64,
    pub aux_rng_seed: [u8; 32],
}

#[derive(Clone, Debug, Default)]
pub struct SignTimings {
    pub total_ms: f64,
    pub commit_ms: f64,
    pub online_ms: f64,
    pub ch_i2i_ms: f64,
    pub lll_8d_ms: f64,
    pub brahma_qlap_ms: f64,
    pub kani4d_2x_ms: f64,
    pub basis_m_fver_ms: f64,
    pub com_tries: usize,
    pub aux_tries: usize,
    pub e_ver: usize,
    pub m_com: i64,
    pub m_aux: i64,
    pub m_kept_bit_lens: [usize; 6],
    pub q_resp_tr_bits: f64,
}

/// 100% Standalone Pure Safe Rust KeyGen (deterministic from 32-byte seed).
#[inline(never)]
pub fn keygen_rust(ctx: &SignerCtx, seed: &[u8; 32]) -> (SecretKey, PublicKey) {
    let mut rng = ShakeRng::new(b"HumbertSign-2D-v3-KeyGen|", seed);
    let (i_sk, qres_sk, _tries) =
        sample_2power_ideal_with_brahma_qlapoti(ctx, &mut rng, F2::NU_RATIO_CAP);
    let (pk_a, pk_b) = ctx.surf.ideal_to_isogeny_walk(&i_sk, F2::E_COM, &ctx.p_bi);
    let wire = serialize_pk_wire(pk_a, pk_b);
    let j123_pk = igusa_j123_from_poly(&h5_sextic_coeffs(pk_a, pk_b)).expect("pk Igusa j123");
    let cached_pk_basis = build_canonical_o5_basis(pk_a, pk_b, E_VER_BASE, &ctx.params)
        .expect("pk canonical basis (E_VER_BASE)");
    (
        SecretKey {
            i_sk,
            e_sk: F2::E_COM,
            qres_sk,
            pk_a,
            pk_b,
            j123_pk,
            cached_pk_basis,
        },
        PublicKey { pk_a, pk_b, wire },
    )
}

/// Offline commitment precomputation (independent of message AND secret key!).
#[inline(never)]
pub fn precompute_commitment(ctx: &SignerCtx, nonce: &[u8; 32]) -> PrecompCommitment {
    let t_c0 = Instant::now();
    let mut rng = ShakeRng::new(b"HumbertSign-2D-v3-Commit|", nonce);
    let (i_com, qres_com, com_tries) =
        sample_2power_ideal_with_brahma_qlapoti(ctx, &mut rng, F2::NU_RATIO_CAP);
    let (com_a, com_b) = ctx.surf.ideal_to_isogeny_walk(&i_com, F2::E_COM, &ctx.p_bi);
    let (com_jac, com_pows, i_com_1) =
        precompute_com_push_state(ctx, &i_com, F2::E_COM, &qres_com, com_a, com_b);
    let mut aux_rng_seed = [0u8; 32];
    for chunk in aux_rng_seed.chunks_exact_mut(8) {
        chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
    }
    let commit_ms = t_c0.elapsed().as_secs_f64() * 1e3;
    PrecompCommitment {
        qres_com,
        com_a,
        com_b,
        com_jac,
        com_pows,
        i_com_1,
        com_tries,
        commit_ms,
        aux_rng_seed,
    }
}

/// Fast online signing phase consuming a precomputed commitment `com` (message-dependent part ONLY).
#[inline(never)]
pub fn sign_online(
    ctx: &SignerCtx,
    sk: &SecretKey,
    com: &PrecompCommitment,
    msg: &[u8],
) -> (Sig2Dv2, Vec<u8>, SignTimings) {
    let t_on0 = Instant::now();
    let mut rng_seed = Vec::with_capacity(32 + msg.len());
    rng_seed.extend_from_slice(&com.aux_rng_seed);
    rng_seed.extend_from_slice(msg);
    let mut rng = ShakeRng::new(b"HumbertSign-2D-v3-Online|", &rng_seed);

    let com_a = com.com_a;
    let com_b = com.com_b;

    // ---- S2. SHAKE256 CHALLENGE + DUAL_CH + TWIST-SAFE IsogenyToIdeal ----
    let t_ch0 = Instant::now();
    let l_ch = 64usize;
    let raw_c = fiat_shamir_challenge_2d_v2(sk.pk_a, sk.pk_b, com_a, com_b, msg, l_ch);
    let (ch_a, ch_b, ch_roots, dual_step0_is4, dual_ch_bytes) =
        forward_challenge_walk_with_dual(com_a, com_b, &raw_c, l_ch)
            .expect("forward challenge walk with dual");
    let mut h_ch = challenge_walk_to_ideal_from_state(
        ctx, &com.qres_com, com_a, com_b, &com.com_jac, &com.com_pows, &com.i_com_1, &ch_roots,
    );
    let mut e_ch = F2::E_COM + l_ch;
    while h_ch.iter().all(|row| row.iter().all(|x| !x.is_odd())) {
        for row in &mut h_ch {
            for x in row {
                *x = x.shr_mag(1);
            }
        }
        e_ch -= 2;
    }
    let o_ch = right_order_of_o0_ideal(&h_ch, &O5::of_bi(BI::pow2(e_ch)), &ctx.p_bi);
    let ch_i2i_ms = t_ch0.elapsed().as_secs_f64() * 1e3;

    // ---- S3. SINGLE 8D LLL ON J = bar(H_ch) * I_sk + ANY ODD alpha1_ch IN H_ch ----
    let t_lll0 = Instant::now();
    let best_ch = find_best_odd_nu_in_ideal(&h_ch, &O5::of_bi(BI::pow2(e_ch)), &ctx.p_bi)
        .expect("odd element in H_ch");
    let (_, v_ch_short, _n_ch, k_u2_ch) = best_ch;
    let u_ch_unit = if k_u2_ch >= 0 {
        O5 { a: BI::one(), b: BI::one() }.pow_u(k_u2_ch as usize)
    } else {
        O5 { a: BI::zero(), b: BI::one() }.pow_u((-k_u2_ch) as usize)
    };
    let alpha1_ch = q_scale_o5_2x(&u_ch_unit, &v_ch_short);

    let mut lat_j = lat_mul(
        &lat_conj(&(h_ch.clone(), BI::one())),
        &(sk.i_sk.clone(), BI::one()),
        &ctx.p_bi,
    );
    let mut norm_j = O5::of_bi(BI::pow2(e_ch + sk.e_sk));
    let mut strip_m = 0usize;
    let two_o_ch = lat_scale_int(2, &o_ch);
    let four_o5 = O5::of_bi(BI::from_u64(4));
    while lat_subset(&lat_j, &two_o_ch) {
        lat_j = lat_normalize(&lat_j.0, lat_j.1.shl(1));
        norm_j = norm_j.div_exact(&four_o5).unwrap();
        strip_m += 1;
    }

    let mut e_ver = 0usize;
    let mut sres_opt = None;
    for e_try in [E_VER_BASE, E_VER_BASE + 1] {
        if let Some(sr) =
            find_short_resp_and_aux_prime_rs(&lat_j.0, &lat_j.1, &norm_j, e_try, &ctx.p_bi)
        {
            e_ver = e_try;
            sres_opt = Some(sr);
            break;
        }
    }
    let sres = sres_opt.expect("8D LLL short response + prime q_aux in {E_VER_BASE, E_VER_BASE+1}");
    let q_resp_tr_bits = sres.q_resp.tr().to_f64().max(1.0).log2();
    let lll_8d_ms = t_lll0.elapsed().as_secs_f64() * 1e3;

    // ---- S4. RANDOM LEFT O_ch-IDEAL I'_aux + BRAHMAGUPTA-O_5 QLAPOTI ON H'_aux_0 ----
    let t_q0 = Instant::now();
    let sqrt_p = ctx.p_bi.to_f64().sqrt();
    let norm_hauxp0 = O5 {
        a: sres.q_aux.a.shl(e_ch),
        b: sres.q_aux.b.shl(e_ch),
    };
    let mut aux_tries = 0usize;
    let qres_auxp = loop {
        aux_tries += 1;
        let Some(h_auxp_0) = build_h_auxp_0_direct(
            &h_ch, e_ch, &o_ch, &sres.q_aux, &sres.q_aux_rat, &ctx.p_bi, &mut rng,
        ) else { continue };
        let Some(best_auxp) = find_best_odd_nu_in_ideal(&h_auxp_0, &norm_hauxp0, &ctx.p_bi)
        else { continue };
        if (best_auxp.0.to_f64() * 0.5) / sqrt_p > F2::NU_RATIO_CAP {
            continue;
        }
        if let Some(qr) = qlapoti_o5_brahmagupta_on_nu(
            &h_auxp_0, &norm_hauxp0, &best_auxp, F2::PRIME_F, &ctx.p_bi, &ctx.s2s_cache,
            &ctx.brahma_offs, 10,
        ) {
            break qr;
        }
    };
    let brahma_qlap_ms = t_q0.elapsed().as_secs_f64() * 1e3;

    // ---- S5. EXACT DUAL-CHALLENGE ELEMENTS mu_pk, mu'_aux + 2x f-STEP 4D-KANI ----
    let t_k20 = Instant::now();
    let num_pk = q_mul_2x(
        &q_mul_2x(&sk.qres_sk.alpha1_k, &q_conj_2x(&sres.gamma_2x), &ctx.p_bi),
        &q_conj_2x(&alpha1_ch),
        &ctx.p_bi,
    );
    let div_pk = O5::of_bi(BI::pow2(sk.e_sk + e_ch - strip_m).mul(&lat_j.1));
    let mu_pk = q_div_o5_exact_2x(&num_pk, &div_pk).expect("mu_pk exact in O_0");

    let num_auxp = q_mul_2x(&qres_auxp.alpha1_k, &q_conj_2x(&alpha1_ch), &ctx.p_bi);
    let mu_auxp =
        q_div_o5_exact_2x(&num_auxp, &O5::of_bi(BI::pow2(e_ch))).expect("mu_auxp exact in O_0");

    let k_bits = e_ver + 1;
    let mask_lift = U256::mask_bits(k_bits);
    let mask3 = U256::from_u64(3);
    let inv_n_sk = o5_inv_mod_2k(o5_from_bi_mod(&sk.qres_sk.n1, k_bits), k_bits).unwrap();
    let inv_n_auxp = o5_inv_mod_2k(o5_from_bi_mod(&qres_auxp.n1, k_bits), k_bits).unwrap();
    let mu_pk_scaled = q_scale_o5_2x(
        &O5 { a: inv_n_sk.0.to_bi(), b: inv_n_sk.1.to_bi() },
        &mu_pk,
    );
    let mu_auxp_scaled = q_scale_o5_2x(
        &O5 { a: inv_n_auxp.0.to_bi(), b: inv_n_auxp.1.to_bi() },
        &mu_auxp,
    );

    let sh = ctx.surf.f - k_bits;
    let mut u_pts = Vec::with_capacity(7);
    let mut v_pts = Vec::with_capacity(7);
    for p_idx in 0..4 {
        let mut up = ctx.kani.act_o0_on_basis(&ctx.surf, &mu_pk_scaled, p_idx);
        let mut vp = ctx.kani.act_o0_on_basis(&ctx.surf, &mu_auxp_scaled, p_idx);
        if sh > 0 {
            up = (ctx.surf.ec_mul_pow2(sh, up.0), ctx.surf.ec_mul_pow2(sh, up.1));
            vp = (ctx.surf.ec_mul_pow2(sh, vp.0), ctx.surf.ec_mul_pow2(sh, vp.1));
        }
        u_pts.push(up);
        v_pts.push(vp);
    }
    for j in 1..4 {
        u_pts.push((ctx.surf.ec_add(u_pts[0].0, u_pts[j].0), ctx.surf.ec_add(u_pts[0].1, u_pts[j].1)));
        v_pts.push((ctx.surf.ec_add(v_pts[0].0, v_pts[j].0), ctx.surf.ec_add(v_pts[0].1, v_pts[j].1)));
    }

    let kres_pk = ctx
        .kani
        .evaluate_kani_4d(&ctx.surf, &sk.qres_sk.n1, &sk.qres_sk.theta_2x, &u_pts)
        .expect("4D-Kani pk");
    let kres_auxp = ctx
        .kani
        .evaluate_kani_4d(&ctx.surf, &qres_auxp.n1, &qres_auxp.theta_2x, &v_pts)
        .expect("4D-Kani auxp");
    let kani4d_2x_ms = t_k20.elapsed().as_secs_f64() * 1e3;

    // ---- S6. RECOVER X'_aux, EXPRESS & COMPRESS M, RUN F_ver FOR (ch_factor, orient_idx) ----
    let t_m0 = Instant::now();
    let owned_bpk;
    let bpk: &CanonicalBasis = if e_ver == E_VER_BASE {
        &sk.cached_pk_basis
    } else {
        owned_bpk = build_canonical_o5_basis(sk.pk_a, sk.pk_b, e_ver, &ctx.params).unwrap();
        &owned_bpk
    };

    let qa_m = o5_from_bi_mod(&sres.q_aux, k_bits);
    let qr_m = o5_from_bi_mod(&sres.q_resp, k_bits);
    let exp_det = o5_mul_mod(qa_m, o5_inv_mod_2k(qr_m, k_bits).unwrap(), mask_lift);
    let qa_gal = o5_from_bi_mod(&sres.q_aux.gal(), k_bits);
    let qr_gal = o5_from_bi_mod(&sres.q_resp.gal(), k_bits);
    let exp_det_gal = o5_mul_mod(qa_gal, o5_inv_mod_2k(qr_gal, k_bits).unwrap(), mask_lift);

    let exp_det_4 = (exp_det.0.bitand(mask3), exp_det.1.bitand(mask3));
    let exp_det_gal_4 = (exp_det_gal.0.bitand(mask3), exp_det_gal.1.bitand(mask3));

    let pk_sides = [(kres_pk.th_a1, &kres_pk.pts_a1), (kres_pk.th_a2, &kres_pk.pts_a2)];
    let auxp_sides = [(kres_auxp.th_a1, &kres_auxp.pts_a1), (kres_auxp.th_a2, &kres_auxp.pts_a2)];

    let mut chosen = None;
    'outer_m: for (th_pk_k, pts_pk_k) in pk_sides {
        let Some((l, m, n)) = g2_theta_to_rosenhain(th_pk_k) else { continue };
        let Some(j123_pkk) = igusa_j123_from_poly(&poly_from_rosenhain(l, m, n)) else { continue };
        if j123_pkk != sk.j123_pk {
            continue;
        }
        let Some(ds_pk) = lift_kani_7_on_h5(th_pk_k, pts_pk_k, &bpk.jac) else { continue };
        let c_cols = jac_4d_dlog_2pow_n(&bpk.jac, &bpk.basis4, &ds_pk, k_bits);
        let c_mat: [[U256; 4]; 4] = std::array::from_fn(|r| std::array::from_fn(|c| c_cols[c][r]));
        let Some(c_inv) = mat4_inv_mod_2k(&c_mat, mask_lift) else { continue };
        let c_inv_4: [[U256; 4]; 4] = std::array::from_fn(|r| std::array::from_fn(|c| c_inv[r][c].bitand(mask3)));

        for (th_ap_k, pts_ap_k) in auxp_sides {
            let Some((la, ma, na)) = g2_theta_to_rosenhain(th_ap_k) else { continue };
            let Some(abcd_ap) = clebsch_abcd_from_poly(&poly_from_rosenhain(la, ma, na))
            else { continue };
            let auxp_cands = invert_clebsch_to_ab_candidates(abcd_ap);
            for (a_ap_cand, b_ap_cand) in auxp_cands {
                let Some(bap) = build_canonical_o5_basis(a_ap_cand, b_ap_cand, e_ver, &ctx.params)
                else { continue };
                let Some(ds_ap) = lift_kani_7_on_h5(th_ap_k, pts_ap_k, &bap.jac) else { continue };

                // Unconditional fast 2-bit (mod 4) precheck skips wrong (auxp_side, orient)
                // candidates BEFORE running full k_bits-bit 4D discrete log!
                let ds_ap_4: [Div; 4] = std::array::from_fn(|i| bap.jac.mul_pow2(k_bits - 2, &ds_ap[i]));
                let a_cols_4 = jac_4d_dlog_2pow_n(&bap.jac, &bap.ord4, &ds_ap_4, 2);
                let a_mat_4: [[U256; 4]; 4] =
                    std::array::from_fn(|r| std::array::from_fn(|c| a_cols_4[c][r]));
                let m4_4 = mat4_mul_mod_2k(&a_mat_4, &c_inv_4, mask3);
                let Some(m_o5_4) = extract_o5_matrix_2x2(&m4_4, mask3) else { continue };
                let det_4 = o5_det_mod(&m_o5_4, mask3);
                if det_4 != exp_det_4 && det_4 != exp_det_gal_4 {
                    continue;
                }

                let a_cols = jac_4d_dlog_2pow_n(&bap.jac, &bap.basis4, &ds_ap, k_bits);
                let a_mat: [[U256; 4]; 4] =
                    std::array::from_fn(|r| std::array::from_fn(|c| a_cols[c][r]));
                let m4 = mat4_mul_mod_2k(&a_mat, &c_inv, mask_lift);
                let Some(m_o5_raw) = extract_o5_matrix_2x2(&m4, mask_lift) else { continue };
                let det = o5_det_mod(&m_o5_raw, mask_lift);
                if det == exp_det || det == exp_det_gal {
                    let Some((piv, kept_3)) = compress_o5_matrix(&m_o5_raw, e_ver)
                    else { continue };
                    // Reconstruct the exact canonical 2^{e_ver+1}-isotropic lift that verify() will use!
                    let Some(m_o5_ver) = decompress_o5_matrix(piv, kept_3, e_ver)
                    else { continue };
                    chosen = Some((a_ap_cand, b_ap_cand, bap, piv, kept_3, m_o5_ver));
                    break 'outer_m;
                }
            }
        }
    }
    let (auxp_a, auxp_b, bap, piv, kept_3, m_o5) =
        chosen.expect("Failed to recover O_5-linear M for Dual-Challenge!");
    let m_kept_bit_lens = [
        kept_3[0].0.bit_len(),
        kept_3[0].1.bit_len(),
        kept_3[1].0.bit_len(),
        kept_3[1].1.bit_len(),
        kept_3[2].0.bit_len(),
        kept_3[2].1.bit_len(),
    ];
    let m_compressed = pack_3_o5_entries(&kept_3, e_ver);

    // Run F_ver once to determine exact (ch_factor, orient_idx) matching (ch_a, ch_b)!
    let [m00, m01, m10, m11] = m_o5;
    let lut_ap = bap.jac.build_lut_4(&bap.basis4);
    let phi_o5 = |m: O5Mod| -> O5Mod { o5_mul_phi_mod(m, mask_lift) };
    let (k0_r, k2_r) = bap.jac.multi_mul_4_lut_pair(
        [m00.0, m00.1, m01.0, m01.1],
        [m10.0, m10.1, m11.0, m11.1],
        &lut_ap,
    );
    let k1_r = bap
        .jac
        .phi_on_jac(ctx.params.ph, ctx.params.ph_bar, &k0_r)
        .unwrap_or_else(|| {
            let (p0, p1) = (phi_o5(m00), phi_o5(m01));
            bap.jac.multi_mul_4_lut([p0.0, p0.1, p1.0, p1.1], &lut_ap)
        });
    let k3_r = bap
        .jac
        .phi_on_jac(ctx.params.ph, ctx.params.ph_bar, &k2_r)
        .unwrap_or_else(|| {
            let (p0, p1) = (phi_o5(m10), phi_o5(m11));
            bap.jac.multi_mul_4_lut([p0.0, p0.1, p1.0, p1.1], &lut_ap)
        });
    let lut_ord4 = bap.jac.build_lut_4(&bap.ord4);
    let apply_ord4 = |mp: O5Mod, mq: O5Mod| -> Div {
        bap.jac.multi_mul_4_lut(
            [
                mp.0.bitand(mask3),
                mp.1.bitand(mask3),
                mq.0.bitand(mask3),
                mq.1.bitand(mask3),
            ],
            &lut_ord4,
        )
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
    let (n_van, th_c1, th_c2) = run_4d_kani_product_ver(
        bpk.th4_null, &bpk.jac, &bpk.l_cf2th,
        bap.th4_null, &bap.jac, &bap.l_cf2th,
        &k_lift_4, &r1_ord4, e_ver,
    )
    .expect("F_ver split check in signer");
    assert_eq!(n_van, 36);

    let mut ch_orient = None;
    for (fi, th_fi) in [(0u8, th_c1), (1u8, th_c2)] {
        let Some((l, m, n)) = g2_theta_to_rosenhain(th_fi) else { continue };
        let Some(abcd) = clebsch_abcd_from_poly(&poly_from_rosenhain(l, m, n)) else { continue };
        let cands = invert_clebsch_to_ab_candidates(abcd);
        if let Some(pos) = cands.iter().position(|&ab| ab == (ch_a, ch_b)) {
            ch_orient = Some((fi, pos));
            break;
        }
    }
    let (ch_factor, orient_idx) = ch_orient.expect("Failed to locate X_ch in split factors!");
    let hdr = pack_header_v2(e_ver, piv, ch_factor, orient_idx, dual_step0_is4);

    let sig = Sig2Dv2 { hdr, auxp_a, auxp_b, m_compressed, dual_ch: dual_ch_bytes };
    let wire = serialize_sig_wire(&sig);
    let basis_m_fver_ms = t_m0.elapsed().as_secs_f64() * 1e3;
    let online_ms = t_on0.elapsed().as_secs_f64() * 1e3;
    let total_ms = com.commit_ms + online_ms;

    let timings = SignTimings {
        total_ms,
        commit_ms: com.commit_ms,
        online_ms,
        ch_i2i_ms,
        lll_8d_ms,
        brahma_qlap_ms,
        kani4d_2x_ms,
        basis_m_fver_ms,
        com_tries: com.com_tries,
        aux_tries,
        e_ver,
        m_com: com.qres_com.m_mult,
        m_aux: qres_auxp.m_mult,
        m_kept_bit_lens,
        q_resp_tr_bits,
    };
    (sig, wire, timings)
}

/// Honest full cold Sign (`precompute_commitment` + `sign_online`).
#[inline(never)]
pub fn sign_full(
    ctx: &SignerCtx,
    sk: &SecretKey,
    msg: &[u8],
    nonce: &[u8; 32],
) -> (Sig2Dv2, Vec<u8>, SignTimings) {
    let com = precompute_commitment(ctx, nonce);
    sign_online(ctx, sk, &com, msg)
}

// ============================================================================
// 11. Native Rust Watch-Only `Humbert-HD` Hierarchical Deterministic Wallet!
//     (Non-hardened BIP32-style PQ child derivation directly on H_5!)
// ============================================================================

/// Non-hardened WATCH-ONLY public child derivation (ZERO secret key!):
///   (pk, chain_code, idx) -> (child PublicKey, 64-step derivation roots)
#[inline(never)]
pub fn derive_hd_child_pk(
    pk: &PublicKey,
    chain_code: &[u8; 32],
    idx: u32,
) -> (PublicKey, Vec<F2>) {
    let l_der = 64usize;
    let mut buf = Vec::with_capacity(16 + pk.wire.len() + 36);
    buf.extend_from_slice(b"Humbert-HD|");
    buf.extend_from_slice(&pk.wire);
    buf.extend_from_slice(chain_code);
    buf.extend_from_slice(&idx.to_le_bytes());
    let raw_d = shake256(&buf, l_der);
    let (ch_a, ch_b, der_roots, _, _) =
        forward_challenge_walk_with_dual(pk.pk_a, pk.pk_b, &raw_d, l_der)
            .expect("Humbert-HD public derivation walk failed");
    let wire = serialize_pk_wire(ch_a, ch_b);
    (PublicKey { pk_a: ch_a, pk_b: ch_b, wire }, der_roots)
}

/// Collect multiple short odd-norm candidate elements in a fixed ideal (for deterministic HD Qlapoti).
fn find_top_odd_nus_in_ideal(
    h_k: &[Vec8; 8],
    norm_k: &O5,
    p: &BI,
    max_take: usize,
) -> Vec<(BI, Vec8, O5, i32)> {
    let vecs_k: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&h_k[i]));
    let mut g_k: [[BI; 8]; 8] = std::array::from_fn(|_| std::array::from_fn(|_| BI::zero()));
    for i in 0..8 {
        for j in i..8 {
            let e = q_gram_entry_2x(&vecs_k[i], &vecs_k[j], p);
            g_k[i][j] = e.clone();
            g_k[j][i] = e;
        }
    }
    let red_k = fast_fp_lll_8d(vecs_k, g_k);
    let mut cands: Vec<(BI, Vec8, O5, i32)> = Vec::new();
    let mut push_vec = |v: &Vec8| {
        let Some(nv) = q_nrd_2x(v, p).div_exact(norm_k) else { return };
        if nv.is_tot_pos() && nv.norm().is_odd() {
            let (nb, ku) = nv.balance_tot_pos();
            let tr = nb.tr();
            cands.push((tr, v.clone(), nb, ku));
        }
    };
    for i in 0..8 {
        push_vec(&red_k[i]);
    }
    for i in 0..8 {
        for j in (i + 1)..8 {
            let vp: Vec8 = std::array::from_fn(|k| red_k[i][k].add(&red_k[j][k]));
            let vm: Vec8 = std::array::from_fn(|k| red_k[i][k].sub(&red_k[j][k]));
            push_vec(&vp);
            push_vec(&vm);
        }
    }
    for i in 0..6 {
        for j in (i + 1)..6 {
            for m in (j + 1)..6 {
                for s1 in [true, false] {
                    for s2 in [true, false] {
                        let v: Vec8 = std::array::from_fn(|k| {
                            let t1 = if s1 { red_k[i][k].add(&red_k[j][k]) } else { red_k[i][k].sub(&red_k[j][k]) };
                            if s2 { t1.add(&red_k[m][k]) } else { t1.sub(&red_k[m][k]) }
                        });
                        push_vec(&v);
                    }
                }
            }
        }
    }
    cands.sort_by(|a, b| a.0.cmp_signed(&b.0));
    let mut uniq: Vec<(BI, Vec8, O5, i32)> = Vec::with_capacity(max_take);
    for c in cands {
        if !uniq.iter().any(|u| u.2 == c.2) {
            uniq.push(c);
            if uniq.len() >= max_take {
                break;
            }
        }
    }
    uniq
}

/// Non-hardened private child derivation:
///   Recovers exact composed left O_0-ideal `I_child = I_sk * I_der`, solves Brahmagupta-O_5
///   Qlapoti for `I_child`, and returns a full signing-ready `(child SecretKey, child PublicKey)`
///   whose public key matches `derive_hd_child_pk(master_pk, chain_code, idx)` byte-for-byte!
#[inline(never)]
pub fn derive_hd_child_sk(
    ctx: &SignerCtx,
    sk: &SecretKey,
    master_pk: &PublicKey,
    chain_code: &[u8; 32],
    idx: u32,
) -> (SecretKey, PublicKey) {
    let l_der = 64usize;
    let (child_pk, der_roots) = derive_hd_child_pk(master_pk, chain_code, idx);
    let mut h_child = challenge_walk_to_ideal(
        ctx, &sk.i_sk, sk.e_sk, &sk.qres_sk, sk.pk_a, sk.pk_b, &der_roots,
    );
    let mut e_child = sk.e_sk + l_der;
    while h_child.iter().all(|row| row.iter().all(|x| !x.is_odd())) {
        for row in &mut h_child {
            for x in row {
                *x = x.shr_mag(1);
            }
        }
        e_child -= 2;
    }
    let norm_child = O5::of_bi(BI::pow2(e_child));
    assert_eq!(hnf_index(&h_child), BI::pow2(4 * e_child));
    assert!(ideal_is_primitive_2(&h_child));

    let top_nus = find_top_odd_nus_in_ideal(&h_child, &norm_child, &ctx.p_bi, 24);
    let mut qres_child_opt = None;
    for nu_cand in &top_nus {
        if let Some(qr) = qlapoti_o5_brahmagupta_on_nu(
            &h_child, &norm_child, nu_cand, F2::PRIME_F, &ctx.p_bi, &ctx.s2s_cache,
            &ctx.brahma_offs, 24,
        ) {
            qres_child_opt = Some(qr);
            break;
        }
    }
    let qres_child = qres_child_opt.unwrap_or_else(|| {
        let sqrt_p = ctx.p_bi.to_f64().sqrt();
        let ratios: Vec<String> = top_nus
            .iter()
            .take(6)
            .map(|c| {
                let nu = c.0.to_f64() * 0.5;
                let br = (2.0f64.powi(F2::PRIME_F as i32)) / (nu * nu);
                format!("{:.3}(br={:.4})", nu / sqrt_p, br)
            })
            .collect();
        panic!(
            "Humbert-HD Qlapoti failed on child ideal (e_child={}, n_nus={}, top={:?})",
            e_child,
            top_nus.len(),
            ratios
        );
    });
    let j123_child = igusa_j123_from_poly(&h5_sextic_coeffs(child_pk.pk_a, child_pk.pk_b))
        .expect("child pk Igusa j123");
    let cached_pk_basis = build_canonical_o5_basis(
        child_pk.pk_a, child_pk.pk_b, E_VER_BASE, &ctx.params,
    )
    .expect("child pk canonical basis");
    (
        SecretKey {
            i_sk: h_child,
            e_sk: e_child,
            qres_sk: qres_child,
            pk_a: child_pk.pk_a,
            pk_b: child_pk.pk_b,
            j123_pk: j123_child,
            cached_pk_basis,
        },
        child_pk,
    )
}
