// Pure-BI / O_5 Quaternion, Fractional Lattice, & Brahmagupta-O_5 Qlapoti Core.
// Shared across ALL field profiles (P208_C3 & P251_C5) so it compiles ONCE into WASM!
// ZERO unsafe blocks, ZERO external crates.

use std::cmp::Ordering;
use crate::humbert_core::field_trait::FieldExt2;
use crate::humbert_core::o5_signer_core::{
    fast_fp_lll_8d, hnf_z8, o0_to_2x, q_conj_2x, q_gram_entry_2x, q_mul_2x, q_nrd_2x,
    q_scale_o5_2x, solve_s2s_o5_prime, tonelli_shanks, x2_to_o0, HnfZ8Inc, Vec8, BI, O5,
};
use crate::keccak::shake256;
use crate::humbert_core::u256::U256;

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

    pub fn next_fp2<F: FieldExt2>(&mut self) -> F {
        let top_mask = {
            let p3 = F::P_LIMBS[3];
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
                let p = F::P_LIMBS;
                if (l[3], l[2], l[1], l[0]) < (p[3], p[2], p[1], p[0]) {
                    return l;
                }
            }
        };
        loop {
            let a = sample_limbs();
            let b = sample_limbs();
            if let Some(v) = F::from_raw_limbs_pair(a, b) {
                return v;
            }
        }
    }
}


// ============================================================================
// 3. Complete O_5, O_5[i], Quaternion Ideal & Fractional Lattice Primitives
// ============================================================================

pub(crate) fn o5_neg(x: &O5) -> O5 {
    O5 { a: x.a.neg(), b: x.b.neg() }
}

pub(crate) fn o5_scale_i64(k: i64, x: &O5) -> O5 {
    let kb = BI::from_i64(k);
    O5 { a: x.a.mul(&kb), b: x.b.mul(&kb) }
}

pub(crate) fn o5_quat_to_2x(x: &O5, y: &O5, z: &O5, w: &O5) -> Vec8 {
    [
        x.a.shl(1), x.b.shl(1),
        y.a.shl(1), y.b.shl(1),
        z.a.shl(1), z.b.shl(1),
        w.a.shl(1), w.b.shl(1),
    ]
}

pub(crate) fn q_div_o5_exact_2x(v: &Vec8, nu: &O5) -> Option<Vec8> {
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

pub(crate) fn in_hnf_z8(v: &Vec8, h: &[Vec8; 8]) -> bool {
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

pub(crate) fn hnf_index(h: &[Vec8; 8]) -> BI {
    let mut idx = BI::one();
    for i in 0..8 {
        idx = idx.mul(&h[i][i]);
    }
    idx
}

pub(crate) fn ideal_is_primitive_2(h: &[Vec8; 8]) -> bool {
    for row in h {
        for x in row {
            if x.is_odd() {
                return true;
            }
        }
    }
    false
}

pub(crate) fn o0_basis_2x() -> [Vec8; 8] {
    std::array::from_fn(|i| {
        let mut u: Vec8 = std::array::from_fn(|_| BI::zero());
        u[i] = BI::one();
        o0_to_2x(&u)
    })
}

pub(crate) fn make_left_ideal_o0(nu: &O5, alpha_2x: &Vec8, p: &BI) -> [Vec8; 8] {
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

pub(crate) fn left_ideal_mul_right_elt(h: &[Vec8; 8], beta_2x: &Vec8, den_o5: &O5, p: &BI) -> Option<[Vec8; 8]> {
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
pub(crate) type Lat = ([Vec8; 8], BI);

pub(crate) fn lat_normalize_hnf(mut h: [Vec8; 8], den: BI) -> Lat {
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

pub(crate) fn lat_normalize(rows: &[Vec8], den: BI) -> Lat {
    lat_normalize_hnf(hnf_z8(rows), den)
}

pub(crate) fn lat_contains(elem_o0: &Vec8, elem_den: &BI, lat: &Lat) -> bool {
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

pub(crate) fn lat_subset(lat1: &Lat, lat2: &Lat) -> bool {
    for row in &lat1.0 {
        if !lat_contains(row, &lat1.1, lat2) {
            return false;
        }
    }
    true
}

pub(crate) fn lat_scale_int(k: u64, lat: &Lat) -> Lat {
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

pub(crate) fn lat_conj(lat: &Lat) -> Lat {
    let rows: Vec<Vec8> = lat.0.iter().map(|r| x2_to_o0(&q_conj_2x(&o0_to_2x(r))).unwrap()).collect();
    lat_normalize(&rows, lat.1.clone())
}

/// Streaming early-stop lattice product with exact known Z-index `target_det`!
/// Stops immediately once all 8 HNF pivots are populated and `prod(diag) == target_det`
/// (typically 10-16 products instead of all 64, 100% mathematically exact!).
pub(crate) fn lat_mul_target_det(lat1: &Lat, lat2: &Lat, target_det: &BI, p: &BI) -> Lat {
    let v1: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&lat1.0[i]));
    let v2: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&lat2.0[i]));
    let mut h = HnfZ8Inc::new();
    'outer: for d in 0..8 {
        for i in 0..8 {
            let j = (i + d) % 8;
            h.push_row(x2_to_o0(&q_mul_2x(&v1[i], &v2[j], p)).unwrap());
            if h.has_full_rank() {
                if let Some(det) = h.det_if_full() {
                    if det == *target_det {
                        break 'outer;
                    }
                }
            }
        }
    }
    lat_normalize_hnf(h.finish(), lat1.1.mul(&lat2.1))
}

pub(crate) fn right_order_of_2pow_ideal(h_i: &[Vec8; 8], bar_h_i: &Lat, e_i: usize, p: &BI) -> Lat {
    let lat_i = (h_i.clone(), BI::one());
    let target_det = BI::pow2(8 * e_i);
    let prod = lat_mul_target_det(bar_h_i, &lat_i, &target_det, p);
    // Dividing by rational integer 2^{e_i} simply scales the denominator (ZERO extra HNF or q_mul!).
    lat_normalize_hnf(prod.0, prod.1.shl(e_i))
}

/// Direct 16-row construction of H'_aux_0 = H_ch * I'_aux = H_ch * q_o5 + H_ch * (delta_2x / den_o)!
/// Hoisted `AuxpPrecomp` exploits H_ch * O_ch == H_ch to eliminate I'_aux HNF, 64-product lat_mul,
/// AND repeated `phi_q / o_2x / h_ch_2x / base_q_rows` setup across S4 trials!
pub(crate) struct AuxpPrecomp {
    phi_q: BI,
    q_rat: BI,
    four: BI,
    o_2x: [Vec8; 8],
    h_ch_2x: [Vec8; 8],
    target_idx: BI,
    den_o_o5: O5,
    base_q_rows: Vec<Vec8>,
}

impl AuxpPrecomp {
    pub(crate) fn new(
        h_ch: &[Vec8; 8],
        e_ch: usize,
        o_ch: &Lat,
        q_o5: &O5,
        q_rat: &BI,
    ) -> Option<Self> {
        let (h_o, den_o) = o_ch;
        let inv_b = q_o5.b.mod_inv(q_rat)?;
        let phi_q = q_o5.a.neg().mul(&inv_b).rem_pos(q_rat);
        let o_2x: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&h_o[i]));
        let h_ch_2x: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&h_ch[i]));
        let four = BI::from_u64(4);
        let target_idx = BI::pow2(4 * e_ch).mul(&q_rat.sqr());
        let den_o_o5 = O5::of_bi(den_o.clone());

        let mut base_q_rows = Vec::with_capacity(8);
        for v_ch in &h_ch_2x {
            base_q_rows.push(x2_to_o0(&q_scale_o5_2x(q_o5, v_ch))?);
        }
        Some(Self {
            phi_q,
            q_rat: q_rat.clone(),
            four,
            o_2x,
            h_ch_2x,
            target_idx,
            den_o_o5,
            base_q_rows,
        })
    }

    pub(crate) fn sample(&self, p: &BI, rng: &mut ShakeRng) -> Option<[Vec8; 8]> {
        let o5_mod_q = |v: &O5| -> BI { v.a.add(&v.b.mul(&self.phi_q)).rem_pos(&self.q_rat) };
        for _ in 0..100 {
            let c1: [BI; 8] = std::array::from_fn(|_| BI::from_u64(rng.next_u64() & 0xffff));
            let c2: [BI; 8] = std::array::from_fn(|_| BI::from_u64(rng.next_u64() & 0xffff));
            let mut x: Vec8 = std::array::from_fn(|_| BI::zero());
            let mut y: Vec8 = std::array::from_fn(|_| BI::zero());
            for i in 0..8 {
                let c1_zero = c1[i].is_zero();
                let c2_zero = c2[i].is_zero();
                for k in 0..8 {
                    if !self.o_2x[i][k].is_zero() {
                        if !c1_zero {
                            x[k] = x[k].add(&c1[i].mul(&self.o_2x[i][k]));
                        }
                        if !c2_zero {
                            y[k] = y[k].add(&c2[i].mul(&self.o_2x[i][k]));
                        }
                    }
                }
            }
            let nx = o5_mod_q(&q_nrd_2x(&x, p));
            let delta = if nx.is_zero() {
                x
            } else {
                let ny = o5_mod_q(&q_nrd_2x(&y, p));
                let xpy: Vec8 = std::array::from_fn(|k| x[k].add(&y[k]));
                let nxy = o5_mod_q(&q_nrd_2x(&xpy, p)).sub(&nx).sub(&ny).rem_pos(&self.q_rat);
                let disc = nxy.sqr().sub(&self.four.mul(&nx).mul(&ny)).rem_pos(&self.q_rat);
                let Some(sd) = tonelli_shanks(&disc, &self.q_rat) else { continue };
                let Some(inv_2nx) = nx.shl(1).mod_inv(&self.q_rat) else { continue };
                let u = nxy.neg().add(&sd).mul(&inv_2nx).rem_pos(&self.q_rat);
                let mut cand: Vec8 = std::array::from_fn(|_| BI::zero());
                for i in 0..8 {
                    let wi = u.mul(&c1[i]).add(&c2[i]).rem_pos(&self.q_rat);
                    if wi.is_zero() {
                        continue;
                    }
                    for k in 0..8 {
                        if !self.o_2x[i][k].is_zero() {
                            cand[k] = cand[k].add(&wi.mul(&self.o_2x[i][k]));
                        }
                    }
                }
                if !o5_mod_q(&q_nrd_2x(&cand, p)).is_zero() {
                    continue;
                }
                cand
            };

            let mut rows = Vec::with_capacity(16);
            rows.extend_from_slice(&self.base_q_rows);
            let mut ok = true;
            for v_ch in &self.h_ch_2x {
                let prod = q_mul_2x(v_ch, &delta, p);
                let Some(q_v) = q_div_o5_exact_2x(&prod, &self.den_o_o5) else {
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
            if hnf_index(&h_auxp_0) == self.target_idx {
                return Some(h_auxp_0);
            }
        }
        None
    }
}

// ---- O_5[i] Arithmetic & Enhanced Sum-of-Two-Squares Solver ----

pub(crate) type O5I = [BI; 4];

pub(crate) fn o5i_mul(u: &O5I, v: &O5I) -> O5I {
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

pub(crate) struct SmallSplitPrimeCache {
    entries: Vec<(u64, Vec<(O5, O5I)>, Option<(u64, u64)>)>,
}

impl SmallSplitPrimeCache {
    pub(crate) fn new() -> Self {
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

#[inline]
pub(crate) fn bi_mod4(x: &BI) -> u64 {
    let r = if x.d.is_empty() { 0 } else { x.d[0] & 3 };
    if !x.neg || r == 0 { r } else { 4 - r }
}

#[inline]
pub(crate) fn bi_mod5(x: &BI) -> u64 {
    let r = x.rem_u64(5);
    if !x.neg || r == 0 { r } else { 5 - r }
}

pub(crate) fn solve_s2s_o5_enhanced(r_in: &O5, cache: &SmallSplitPrimeCache) -> Option<(O5, O5)> {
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

    // Immediate mod-4 check after stripping 2 (N(cur) = a^2 - a*b - b^2 must be 1 mod 4).
    let a4 = bi_mod4(&cur.a);
    let b4 = bi_mod4(&cur.b);
    if ((a4 * a4 + 32 - a4 * b4 - b4 * b4) & 3) != 1 {
        return None;
    }

    // Strip 3 = (1+phi)^2 + phi^2
    let three = BI::from_u64(3);
    let z_3: O5I = [BI::one(), BI::one(), BI::zero(), BI::one()];
    while cur.a.rem_u64(3) == 0 && cur.b.rem_u64(3) == 0 {
        cur = O5 { a: cur.a.div_exact(&three).unwrap(), b: cur.b.div_exact(&three).unwrap() };
        z_acc = o5i_mul(&z_acc, &z_3);
    }
    // Strip pi_5 = (3, 1) and bar(pi_5) = (2, -1) via exact linear mod-5 identity: 5 | N(a+b*phi) <=> 5 | (2a - b).
    let pi5 = O5 { a: BI::from_u64(3), b: BI::one() };
    let pi5_bar = O5 { a: BI::from_u64(2), b: BI::from_i64(-1) };
    let z_pi5: O5I = [BI::one(), BI::one(), BI::one(), BI::zero()];
    let z_pi5b: O5I = [BI::zero(), BI::one(), BI::one(), BI::zero()];
    while (2 * bi_mod5(&cur.a) + 5 - bi_mod5(&cur.b)) % 5 == 0 {
        if let Some(nxt) = cur.div_exact(&pi5) {
            cur = nxt;
            z_acc = o5i_mul(&z_acc, &z_pi5);
        } else {
            cur = cur.div_exact(&pi5_bar)?;
            z_acc = o5i_mul(&z_acc, &z_pi5b);
        }
    }

    let mut q_cur = cur.norm();
    const CACHE_CHUNKS: [u64; 3] = [0x1bc40158160748e9, 0x034f86f3f3fd11b5, 0x00000000000000c5];
    let has_cached_split = q_cur != BI::one()
        && CACHE_CHUNKS
            .iter()
            .any(|&c| crate::humbert_core::o5_signer_core::gcd_u64(q_cur.rem_u64(c), c) > 1);
    if has_cached_split {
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

pub(crate) type Vec4 = [BI; 4];

pub(crate) fn hnf_z4(mut rows: [Vec4; 4]) -> [Vec4; 4] {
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

pub(crate) fn gram_z4(u: &Vec4, v: &Vec4) -> BI {
    let fdot = |a0: &BI, a1: &BI, b0: &BI, b1: &BI| -> BI {
        a0.mul(b0).shl(1).sub(&a0.mul(b1).add(&a1.mul(b0))).add(&a1.mul(b1).mul(&BI::from_u64(3)))
    };
    fdot(&u[0], &u[1], &v[0], &v[1]).add(&fdot(&u[2], &u[3], &v[2], &v[3]))
}

pub(crate) fn exact_integer_lll_4d(mut b: [Vec4; 4]) -> [Vec4; 4] {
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

/// Precomputed Babai nearest-plane reduction in Z^4 (hoisted outside m_int loop!).
#[inline]
pub(crate) fn fdot4(u: &[f64; 4], v: &[f64; 4]) -> f64 {
    (2.0 * u[0] * v[0] - u[0] * v[1] - u[1] * v[0] + 3.0 * u[1] * v[1])
        + (2.0 * u[2] * v[2] - u[2] * v[3] - u[3] * v[2] + 3.0 * u[3] * v[3])
}

pub(crate) struct BabaiZ4Pre {
    b: [Vec4; 4],
    b_star: [[f64; 4]; 4],
    b_norm: [f64; 4],
}

impl BabaiZ4Pre {
    fn new(b: [Vec4; 4]) -> Self {
        let bf: [[f64; 4]; 4] = std::array::from_fn(|i| std::array::from_fn(|j| b[i][j].to_f64()));
        let mut b_star = [[0.0f64; 4]; 4];
        let mut b_norm = [0.0f64; 4];
        for i in 0..4 {
            let mut v = bf[i];
            for j in 0..i {
                let mu = fdot4(&bf[i], &b_star[j]) / b_norm[j];
                for k in 0..4 {
                    v[k] -= mu * b_star[j][k];
                }
            }
            b_star[i] = v;
            b_norm[i] = fdot4(&v, &v);
        }
        Self { b, b_star, b_norm }
    }

    fn reduce(&self, target: &Vec4) -> Vec4 {
        let mut w = target.clone();
        for _pass in 0..6 {
            let mut moved = false;
            for i in (0..4).rev() {
                let wf: [f64; 4] = std::array::from_fn(|k| w[k].to_f64());
                let m = fdot4(&wf, &self.b_star[i]) / self.b_norm[i];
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
                        w[k] = w[k].sub(&q.mul(&self.b[i][k]));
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
}

pub(crate) struct AlphaLinearKernelPre {
    piv_i: usize,
    inv_p: BI,
    babai: BabaiZ4Pre,
    b4_s: [O5; 4],
    b4_t: [O5; 4],
    dqw: [O5; 4],
    bs1: [f64; 4],
    bt1: [f64; 4],
    bdqw1: [f64; 4],
    bs2: [f64; 4],
    bt2: [f64; 4],
    bdqw2: [f64; 4],
}

// O_5 = Z[w] with w^2 = 1 - w: real embeddings are w_1 = (-1 + sqrt(5))/2 and w_2 = (-1 - sqrt(5))/2.
const O5_W1: f64 = 0.6180339887498949;
const O5_W2: f64 = -1.6180339887498949;

#[inline]
pub(crate) fn o5_sigma1(x: &O5) -> f64 {
    x.a.to_f64() + O5_W1 * x.b.to_f64()
}

#[inline]
pub(crate) fn o5_sigma2(x: &O5) -> f64 {
    x.a.to_f64() + O5_W2 * x.b.to_f64()
}

#[inline]
pub(crate) fn o5_lin_comb_small(base: &O5, d: [i64; 4], basis: &[O5; 4]) -> O5 {
    let mut acc = base.clone();
    for i in 0..4 {
        let c = d[i];
        if c == 0 {
            continue;
        }
        let v = match c {
            1 => basis[i].clone(),
            -1 => o5_neg(&basis[i]),
            2 => O5 { a: basis[i].a.shl(1), b: basis[i].b.shl(1) },
            -2 => O5 { a: basis[i].a.shl(1).neg(), b: basis[i].b.shl(1).neg() },
            _ => o5_scale_i64(c, &basis[i]),
        };
        acc = acc.add(&v);
    }
    acc
}

impl AlphaLinearKernelPre {
    fn new(a_a: &O5, b_a: &O5, nu: &O5, q_nu: &BI, phi_q: &BI) -> Option<Self> {
        let a_q = a_a.a.add(&a_a.b.mul(phi_q)).rem_pos(q_nu);
        let b_q = b_a.a.add(&b_a.b.mul(phi_q)).rem_pos(q_nu);
        let c_vec = [
            a_q.clone(),
            a_q.mul(phi_q).rem_pos(q_nu),
            b_q.clone(),
            b_q.mul(phi_q).rem_pos(q_nu),
        ];
        let (piv_i, inv_p) = if let Some(inv_a) = a_q.mod_inv(q_nu) {
            (0usize, inv_a)
        } else if let Some(inv_b) = b_q.mod_inv(q_nu) {
            (2usize, inv_b)
        } else {
            return None;
        };
        let mut rows: [Vec4; 4] = std::array::from_fn(|_| std::array::from_fn(|_| BI::zero()));
        for j in 0..4 {
            if j == piv_i {
                rows[j][j] = q_nu.clone();
            } else {
                rows[j][j] = BI::one();
                rows[j][piv_i] = c_vec[j].neg().mul(&inv_p).rem_pos(q_nu);
            }
        }
        let b4 = exact_integer_lll_4d(hnf_z4(rows));
        let b4_s: [O5; 4] = std::array::from_fn(|i| O5 { a: b4[i][0].clone(), b: b4[i][1].clone() });
        let b4_t: [O5; 4] = std::array::from_fn(|i| O5 { a: b4[i][2].clone(), b: b4[i][3].clone() });
        let mut dqw_vec = Vec::with_capacity(4);
        for i in 0..4 {
            let term = a_a.mul(&b4_s[i]).add(&b_a.mul(&b4_t[i])).div_exact(nu)?;
            dqw_vec.push(o5_neg(&term));
        }
        let dqw: [O5; 4] = dqw_vec.try_into().ok()?;
        let bs1 = std::array::from_fn(|i| o5_sigma1(&b4_s[i]));
        let bt1 = std::array::from_fn(|i| o5_sigma1(&b4_t[i]));
        let bdqw1 = std::array::from_fn(|i| o5_sigma1(&dqw[i]));
        let bs2 = std::array::from_fn(|i| o5_sigma2(&b4_s[i]));
        let bt2 = std::array::from_fn(|i| o5_sigma2(&b4_t[i]));
        let bdqw2 = std::array::from_fn(|i| o5_sigma2(&dqw[i]));
        let babai = BabaiZ4Pre::new(b4);
        Some(Self { piv_i, inv_p, babai, b4_s, b4_t, dqw, bs1, bt1, bdqw1, bs2, bt2, bdqw2 })
    }

    #[inline]
    fn part_for_rhs(&self, rhs: &O5, phi_q: &BI, q_nu: &BI) -> Vec4 {
        let r_q = rhs.a.add(&rhs.b.mul(phi_q)).rem_pos(q_nu);
        let mut part = [BI::zero(), BI::zero(), BI::zero(), BI::zero()];
        part[self.piv_i] = r_q.mul(&self.inv_p).rem_pos(q_nu);
        part
    }
}

#[derive(Clone, Debug)]
pub struct QlapotiRes {
    pub alpha1_k: Vec8,
    pub theta_2x: Vec8,
    pub n1: O5,
    pub m_mult: i64,
}

pub(crate) fn find_best_odd_nu_in_ideal(h_k: &[Vec8; 8], norm_k: &O5, p: &BI) -> Option<(BI, Vec8, O5, i32)> {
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

pub(crate) fn brahma_reps(m_int: i64) -> &'static [((i64, i64), (i64, i64))] {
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

pub(crate) fn build_brahma_offs() -> Vec<(i64, i64, i64, i64)> {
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
pub(crate) fn qlapoti_o5_brahmagupta_on_nu(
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

    let q_nu = nu.norm();
    let inv_nu_b = nu.b.mod_inv(&q_nu)?;
    let phi_q = nu.a.neg().mul(&inv_nu_b).rem_pos(&q_nu);
    let pow2e = O5::of_bi(BI::pow2(e));
    for alpha in alphas.iter().take(max_alphas) {
        let Some(r) = q_nrd_2x(alpha, p).div_exact(nu) else { continue };
        let a_a = O5 { a: alpha[0].clone(), b: alpha[1].clone() };
        let b_a = O5 { a: alpha[2].clone(), b: alpha[3].clone() };
        let Some(kpre) = AlphaLinearKernelPre::new(&a_a, &b_a, nu, &q_nu, &phi_q) else { continue };
        for &m_int in &m_list {
            let m_bi = BI::from_i64(m_int);
            let m_f = m_int as f64;
            let reps = brahma_reps(m_int);
            let rhs = pow2e.sub(&o5_scale_i64(m_int, &r));
            let part = kpre.part_for_rhs(&rhs, &phi_q, &q_nu);
            let st_base = kpre.babai.reduce(&part);
            let s_base = O5 { a: st_base[0].clone(), b: st_base[1].clone() };
            let t_base = O5 { a: st_base[2].clone(), b: st_base[3].clone() };
            let Some(qw_base) = rhs.sub(&a_a.mul(&s_base).add(&b_a.mul(&t_base))).div_exact(nu) else { continue };

            let sb1 = o5_sigma1(&s_base);
            let tb1 = o5_sigma1(&t_base);
            let qb1 = o5_sigma1(&qw_base);
            let sb2 = o5_sigma2(&s_base);
            let tb2 = o5_sigma2(&t_base);
            let qb2 = o5_sigma2(&qw_base);

            for &(d0, d1, d2, d3) in brahma_offs {
                let fd0 = d0 as f64;
                let fd1 = d1 as f64;
                let fd2 = d2 as f64;
                let fd3 = d3 as f64;
                let s1 = sb1 + fd0 * kpre.bs1[0] + fd1 * kpre.bs1[1] + fd2 * kpre.bs1[2] + fd3 * kpre.bs1[3];
                let t1 = tb1 + fd0 * kpre.bt1[0] + fd1 * kpre.bt1[1] + fd2 * kpre.bt1[2] + fd3 * kpre.bt1[3];
                let q1 = qb1 + fd0 * kpre.bdqw1[0] + fd1 * kpre.bdqw1[1] + fd2 * kpre.bdqw1[2] + fd3 * kpre.bdqw1[3];
                let z1_est = m_f * q1 - (s1 * s1 + t1 * t1);
                let sc1 = (m_f * q1).abs() + s1 * s1 + t1 * t1 + 1.0;
                if z1_est <= -1e-9 * sc1 {
                    continue;
                }
                let s2 = sb2 + fd0 * kpre.bs2[0] + fd1 * kpre.bs2[1] + fd2 * kpre.bs2[2] + fd3 * kpre.bs2[3];
                let t2 = tb2 + fd0 * kpre.bt2[0] + fd1 * kpre.bt2[1] + fd2 * kpre.bt2[2] + fd3 * kpre.bt2[3];
                let q2 = qb2 + fd0 * kpre.bdqw2[0] + fd1 * kpre.bdqw2[1] + fd2 * kpre.bdqw2[2] + fd3 * kpre.bdqw2[3];
                let z2_est = m_f * q2 - (s2 * s2 + t2 * t2);
                let sc2 = (m_f * q2).abs() + s2 * s2 + t2 * t2 + 1.0;
                if z2_est <= -1e-9 * sc2 {
                    continue;
                }

                let d_arr = [d0, d1, d2, d3];
                let s = o5_lin_comb_small(&s_base, d_arr, &kpre.b4_s);
                let t = o5_lin_comb_small(&t_base, d_arr, &kpre.b4_t);
                let qw = o5_lin_comb_small(&qw_base, d_arr, &kpre.dqw);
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

/// Collect multiple short odd-norm candidate elements in a fixed ideal (for deterministic HD Qlapoti).
pub(crate) fn find_top_odd_nus_in_ideal(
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
