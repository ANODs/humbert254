//! Cubic `O_7^+`-KLPT helpers, exact Voronoi cell of `Lambda_3 = sigma(O_7^+)` (`R_3^2 = 53/28`),
//! Gaussian cubic ring `O_7^+[i] = Z[alpha, i]` (`h(K_6) = 1`, zero unit obstruction),
//! Voronoi-Euclidean Cornacchia solver, quaternion algebra `B_p = (-1, -p / F_7)` with
//! maximal order `O_0`, and norm-Euclidean ideal reduction.

use crate::o7::O7;
use std::f64::consts::PI;

/// Exact rational squared Euclidean covering radius `R_3^2 = 53/28` of `Lambda_3 = sigma(O_7^+)`.
pub const VORONOI_R3_SQ: (i128, i128) = (53, 28);

/// Numerator of the exact Voronoi deep hole `w = (-11 - 6*alpha + 4*alpha^2) / 14`.
pub const VORONOI_DEEP_HOLE_NUM: O7 = O7::new(-11, -6, 4);
/// Denominator `14` of the exact Voronoi deep hole.
pub const VORONOI_DEEP_HOLE_DEN: i128 = 14;

/// Four lattice points in `O_7^+` equidistant from the deep hole `w` at squared distance `53/28`.
pub const DEEP_HOLE_FOUR_NEIGHBORS: [O7; 4] = [
    O7::new(0, 0, 0),
    O7::new(0, -1, 0),
    O7::new(-1, -1, 0),
    O7::new(-2, 0, 1),
];

/// All `14` exact Voronoi-relevant facet vectors of `Lambda_3 = sigma(O_7^+)`:
/// `+/-1` (`||v||^2 = 3`), `+/-alpha, +/-sigma(alpha), +/-sigma^2(alpha)` (`||v||^2 = 5`),
/// and `+/-(1+alpha), +/-(1+sigma(alpha)), +/-(1+sigma^2(alpha))` (`||v||^2 = 6`).
pub const VORONOI_FACETS: [O7; 14] = [
    O7::new(-1, 0, 0),
    O7::new(1, 0, 0),
    O7::new(0, -1, 0),
    O7::new(0, 1, 0),
    O7::new(-2, 0, 1),
    O7::new(2, 0, -1),
    O7::new(-1, 1, 1),
    O7::new(1, -1, -1),
    O7::new(-1, -1, 0),
    O7::new(1, 1, 0),
    O7::new(-1, 0, 1),
    O7::new(1, 0, -1),
    O7::new(-2, 1, 1),
    O7::new(2, -1, -1),
];

/// Exact rational verification that the deep hole `w = (-11 - 6*alpha + 4*alpha^2) / 14`
/// has `Tr((w - v)^2) = 53/28` for all four closest lattice points `v`.
pub fn verify_voronoi_deep_hole() -> bool {
    // 14^2 * 53 / 28 = 7 * 53 = 371
    DEEP_HOLE_FOUR_NEIGHBORS.iter().all(|&v| {
        let diff14 = VORONOI_DEEP_HOLE_NUM.sub(v.scale(VORONOI_DEEP_HOLE_DEN));
        diff14.minkowski_norm_sq() == 371
    })
}

/// Exact inverse of the reduced unimodular basis `{1, alpha, alpha^2 - 2}` Minkowski matrix.
fn reduced_basis_inv_matrix() -> [[f64; 3]; 3] {
    let b0 = O7::ONE.embed();
    let b1 = O7::ALPHA.embed();
    let b2 = O7::UNIT2.embed();
    // M[k][j] = b_j[k]
    let m = [
        [b0[0], b1[0], b2[0]],
        [b0[1], b1[1], b2[1]],
        [b0[2], b1[2], b2[2]],
    ];
    let det = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    let inv_d = 1.0 / det;
    [
        [
            (m[1][1] * m[2][2] - m[1][2] * m[2][1]) * inv_d,
            (m[0][2] * m[2][1] - m[0][1] * m[2][2]) * inv_d,
            (m[0][1] * m[1][2] - m[0][2] * m[1][1]) * inv_d,
        ],
        [
            (m[1][2] * m[2][0] - m[1][0] * m[2][2]) * inv_d,
            (m[0][0] * m[2][2] - m[0][2] * m[2][0]) * inv_d,
            (m[0][2] * m[1][0] - m[0][0] * m[1][2]) * inv_d,
        ],
        [
            (m[1][0] * m[2][1] - m[1][1] * m[2][0]) * inv_d,
            (m[0][1] * m[2][0] - m[0][0] * m[2][1]) * inv_d,
            (m[0][0] * m[1][1] - m[0][1] * m[1][0]) * inv_d,
        ],
    ]
}

/// Exact Voronoi CVP in `Lambda_3 = sigma(O_7^+) subset R^3`:
/// returns `(closest_lattice_point, diff_vec, squared_dist)`.
pub fn voronoi_cvp_o7(target_emb: [f64; 3]) -> (O7, [f64; 3], f64) {
    let minv = reduced_basis_inv_matrix();
    let c0 = (minv[0][0] * target_emb[0] + minv[0][1] * target_emb[1] + minv[0][2] * target_emb[2])
        .round() as i128;
    let c1 = (minv[1][0] * target_emb[0] + minv[1][1] * target_emb[1] + minv[1][2] * target_emb[2])
        .round() as i128;
    let c2 = (minv[2][0] * target_emb[0] + minv[2][1] * target_emb[1] + minv[2][2] * target_emb[2])
        .round() as i128;
    // Convert from {1, alpha, alpha^2 - 2} to {1, alpha, alpha^2}
    let mut cur = O7::new(c0 - 2 * c2, c1, c2);
    let ce = cur.embed();
    let mut diff = [target_emb[0] - ce[0], target_emb[1] - ce[1], target_emb[2] - ce[2]];
    let mut best_n2 = diff[0] * diff[0] + diff[1] * diff[1] + diff[2] * diff[2];

    let facet_embs: [[f64; 3]; 14] = VORONOI_FACETS.map(|f| f.embed());
    loop {
        let mut improved = false;
        for (idx, rv) in facet_embs.iter().enumerate() {
            let nd = [diff[0] - rv[0], diff[1] - rv[1], diff[2] - rv[2]];
            let n2 = nd[0] * nd[0] + nd[1] * nd[1] + nd[2] * nd[2];
            if n2 < best_n2 - 1e-11 {
                cur = cur.add(VORONOI_FACETS[idx]);
                diff = nd;
                best_n2 = n2;
                improved = true;
                break;
            }
        }
        if !improved {
            return (cur, diff, best_n2);
        }
    }
}

/// Overflow-safe Voronoi CVP rounding of a rational `num / den` (`den > 0`) in `F_7`.
pub fn round_o7_voronoi(num: O7, den: i128) -> O7 {
    assert!(den > 0);
    let q0 = O7::new(
        num.0[0].div_euclid(den),
        num.0[1].div_euclid(den),
        num.0[2].div_euclid(den),
    );
    let r0 = [
        num.0[0].rem_euclid(den),
        num.0[1].rem_euclid(den),
        num.0[2].rem_euclid(den),
    ];
    let rf = [
        (r0[0] as f64) / (den as f64),
        (r0[1] as f64) / (den as f64),
        (r0[2] as f64) / (den as f64),
    ];
    let a1 = 2.0 * (2.0 * PI / 7.0).cos();
    let a2 = 2.0 * (4.0 * PI / 7.0).cos();
    let a3 = 2.0 * (6.0 * PI / 7.0).cos();
    let t_emb = [
        rf[0] + rf[1] * a1 + rf[2] * a1 * a1,
        rf[0] + rf[1] * a2 + rf[2] * a2 * a2,
        rf[0] + rf[1] * a3 + rf[2] * a3 * a3,
    ];
    let (dq, _, _) = voronoi_cvp_o7(t_emb);
    q0.add(dq)
}

/// Decompose any totally positive unit `eta in (O_7^+)^* = (O_7^*)^2` as `eta = u^2`
/// (`Zero-Unit-Obstruction Theorem`), returning `Some((u, a, b))` where `u = u_1^a * u_2^b`.
pub fn sqrt_totally_positive_unit(eta: O7) -> Option<(O7, i32, i32)> {
    if !eta.is_totally_positive() || eta.norm() != 1 {
        return None;
    }
    let e_emb = eta.embed();
    let u1_emb = O7::UNIT1.embed();
    let u2_emb = O7::UNIT2.embed();
    // Solve 2 * (a * log|u1_k| + b * log|u2_k|) = log(eta_k) for k = 0, 1
    let l10 = u1_emb[0].abs().ln();
    let l11 = u1_emb[1].abs().ln();
    let l20 = u2_emb[0].abs().ln();
    let l21 = u2_emb[1].abs().ln();
    let r0 = 0.5 * e_emb[0].ln();
    let r1 = 0.5 * e_emb[1].ln();
    let det = l10 * l21 - l20 * l11;
    let a0 = ((r0 * l21 - l20 * r1) / det).round() as i32;
    let b0 = ((l10 * r1 - r0 * l11) / det).round() as i32;
    for da in -1..=1 {
        for db in -1..=1 {
            let a = a0 + da;
            let b = b0 + db;
            let u = O7::unit_zpow(O7::UNIT1, O7::UNIT1_INV, a)
                .mul(O7::unit_zpow(O7::UNIT2, O7::UNIT2_INV, b));
            if u.sqr() == eta {
                return Some((u, a, b));
            }
        }
    }
    None
}

/// Normalize an `O_7^+` generator by units (`u_1, u_2, -1`) to minimize `Tr(x^2)` (Voronoi unit rebalancing).
pub fn unit_rebalance_o7(x: O7) -> (O7, O7) {
    if x.is_zero() {
        return (O7::ZERO, O7::ONE);
    }
    let emb = x.embed();
    let log_mean = (emb[0].abs().ln() + emb[1].abs().ln() + emb[2].abs().ln()) / 3.0;
    let u1_emb = O7::UNIT1.embed();
    let u2_emb = O7::UNIT2.embed();
    let l10 = u1_emb[0].abs().ln();
    let l11 = u1_emb[1].abs().ln();
    let l20 = u2_emb[0].abs().ln();
    let l21 = u2_emb[1].abs().ln();
    let r0 = log_mean - emb[0].abs().ln();
    let r1 = log_mean - emb[1].abs().ln();
    let det = l10 * l21 - l20 * l11;
    let a0 = ((r0 * l21 - l20 * r1) / det).round() as i32;
    let b0 = ((l10 * r1 - r0 * l11) / det).round() as i32;

    let mut best_u = O7::ONE;
    let mut best_x = x;
    let mut best_n2 = x.minkowski_norm_sq();
    for da in -1..=1 {
        for db in -1..=1 {
            let u = O7::unit_zpow(O7::UNIT1, O7::UNIT1_INV, a0 + da)
                .mul(O7::unit_zpow(O7::UNIT2, O7::UNIT2_INV, b0 + db));
            let cand = x.mul(u);
            let n2 = cand.minkowski_norm_sq();
            if n2 < best_n2 {
                best_n2 = n2;
                best_x = cand;
                best_u = u;
            }
        }
    }
    if best_x.norm() < 0 {
        best_x = best_x.neg();
        best_u = best_u.neg();
    }
    (best_x, best_u)
}

/// Norm-Euclidean ideal reduction in the PID `O_7^+`:
/// reduces a finitely generated `O_7^+`-ideal `(g_1, ..., g_k)` to a single unit-rebalanced principal generator.
pub fn reduce_o7_ideal(gens: &[O7]) -> O7 {
    let mut g = O7::ZERO;
    for &x in gens {
        g = O7::gcd(g, x);
    }
    unit_rebalance_o7(g).0
}

// ============================================================================
// Gaussian Cubic Ring O_7^+[i] = Z[alpha, i] (Class Number h(K_6) = 1)
// ============================================================================

/// Element `re + i * im` of `O_7^+[i] = Z[alpha, i]`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct O7Gauss {
    pub re: O7,
    pub im: O7,
}

impl O7Gauss {
    pub const ZERO: Self = Self { re: O7::ZERO, im: O7::ZERO };
    pub const ONE: Self = Self { re: O7::ONE, im: O7::ZERO };

    #[inline(always)]
    pub const fn new(re: O7, im: O7) -> Self {
        Self { re, im }
    }

    #[inline(always)]
    pub const fn is_zero(self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }

    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self { re: self.re.add(rhs.re), im: self.im.add(rhs.im) }
    }

    #[inline(always)]
    pub const fn sub(self, rhs: Self) -> Self {
        Self { re: self.re.sub(rhs.re), im: self.im.sub(rhs.im) }
    }

    #[inline(always)]
    pub const fn conj_i(self) -> Self {
        Self { re: self.re, im: self.im.neg() }
    }

    #[inline(always)]
    pub const fn mul(self, rhs: Self) -> Self {
        Self {
            re: self.re.mul(rhs.re).sub(self.im.mul(rhs.im)),
            im: self.re.mul(rhs.im).add(self.im.mul(rhs.re)),
        }
    }

    /// Relative norm `N_{K_6/F_7}(x + i y) = x^2 + y^2 in O_7^+`.
    #[inline(always)]
    pub const fn rel_norm(self) -> O7 {
        self.re.sqr().add(self.im.sqr())
    }

    /// Absolute norm `N_{K_6/Q}(x + i y) = N_{F_7/Q}(x^2 + y^2) >= 0`.
    #[inline(always)]
    pub const fn abs_norm(self) -> i128 {
        self.rel_norm().norm()
    }

    /// Voronoi CVP + 1-hop facet-neighbor division in `O_7^+[i]` (`N(r) < N(b)`).
    pub fn div_rem_voronoi(self, b: Self) -> Option<(Self, Self)> {
        if b.is_zero() {
            return None;
        }
        let num = self.mul(b.conj_i());
        let m = b.rel_norm();
        let d = m.norm();
        debug_assert!(d > 0);
        let m_adj = m.adj();
        let px = num.re.mul(m_adj);
        let py = num.im.mul(m_adj);
        let qx = round_o7_voronoi(px, d);
        let qy = round_o7_voronoi(py, d);
        let q = Self::new(qx, qy);
        let r = self.sub(q.mul(b));
        let nr = r.abs_norm();
        if nr < d {
            return Some((q, r));
        }
        // 1-hop Voronoi facet neighbor check (28 neighbors)
        let mut best_q = q;
        let mut best_r = r;
        let mut best_n = nr;
        for &rc in &VORONOI_FACETS {
            for cand in [Self::new(qx.add(rc), qy), Self::new(qx, qy.add(rc))] {
                let cr = self.sub(cand.mul(b));
                let cn = cr.abs_norm();
                if cn < best_n {
                    best_q = cand;
                    best_r = cr;
                    best_n = cn;
                    if best_n < d {
                        return Some((best_q, best_r));
                    }
                }
            }
        }
        if best_n < d { Some((best_q, best_r)) } else { None }
    }

    /// Voronoi-Euclidean GCD in `O_7^+[i]`, returning `(gcd, step_count)`.
    pub fn gcd_voronoi(mut a: Self, mut b: Self) -> Option<(Self, usize)> {
        let mut steps = 0usize;
        while !b.is_zero() {
            let (_, r) = a.div_rem_voronoi(b)?;
            a = b;
            b = r;
            steps += 1;
        }
        Some((a, steps))
    }
}

/// Modular exponentiation over `u128` for prime norms `q < 2^60`.
fn pow_mod_u128(mut base: u128, mut exp: u128, modu: u128) -> u128 {
    let mut acc = 1u128;
    base %= modu;
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = (acc * base) % modu;
        }
        base = (base * base) % modu;
        exp >>= 1;
    }
    acc
}

/// Find a square root of `-1 mod q` for prime `q == 1 (mod 4)`.
fn sqrt_neg1_mod_prime(q: u128) -> Option<u128> {
    if q % 4 != 1 {
        return None;
    }
    let exp = (q - 1) / 4;
    for a in 2..1000u128 {
        let r = pow_mod_u128(a, exp, q);
        if (r * r) % q == q - 1 {
            return Some(r);
        }
    }
    None
}

/// Exact `O_7^+[i]`-Cornacchia solver with Zero-Unit-Obstruction rescaling:
/// given a totally positive prime element `pi0 in O_7^+` whose rational norm `q = N(pi0)` is
/// a prime `q == 1 (mod 4)`, returns `Some((x, y, gcd_steps))` with `x^2 + y^2 == pi0`.
pub fn cornacchia_o7i(pi0: O7) -> Option<(O7, O7, usize)> {
    if !pi0.is_totally_positive() {
        return None;
    }
    let q = pi0.norm();
    if q <= 1 || (q % 4) != 1 {
        return None;
    }
    let t = sqrt_neg1_mod_prime(q as u128)? as i128;
    let t_centered = if 2 * t > q { t - q } else { t };
    // Reduce t modulo pi0 via norm-Euclidean division in O_7^+ so |N(t_red)| <= (7/8) * q!
    let (_, t_red) = O7::from_int(t_centered).div_rem(pi0);
    // Exact step-1 cancellation: pi0 | (t_red^2 + 1) => m_prime = (t_red^2 + 1) / pi0 in O_7^+
    let m_full = t_red.sqr().add(O7::ONE);
    let m_prod = m_full.mul(pi0.adj());
    if m_prod.0[0] % q != 0 || m_prod.0[1] % q != 0 || m_prod.0[2] % q != 0 {
        return None;
    }
    let m_prime = O7::new(m_prod.0[0] / q, m_prod.0[1] / q, m_prod.0[2] / q);
    let d1 = m_prime.norm();
    debug_assert!(d1 > 0);
    let mp_adj = m_prime.adj();
    let px = t_red.mul(mp_adj);
    let py = mp_adj.neg();
    let q1 = O7Gauss::new(round_o7_voronoi(px, d1), round_o7_voronoi(py, d1));
    let b0 = O7Gauss::new(t_red, O7::ONE);
    let r1 = O7Gauss::new(pi0, O7::ZERO).sub(q1.mul(b0));
    let (g, steps_rest) = O7Gauss::gcd_voronoi(b0, r1)?;
    let steps = steps_rest + 1;
    let rn = g.rel_norm();
    // rn = eta * pi0 for a totally positive unit eta = (rn * adj(pi0)) / q
    let prod = rn.mul(pi0.adj());
    if prod.0[0] % q != 0 || prod.0[1] % q != 0 || prod.0[2] % q != 0 {
        return None;
    }
    let eta = O7::new(prod.0[0] / q, prod.0[1] / q, prod.0[2] / q);
    let (u, _, _) = sqrt_totally_positive_unit(eta)?;
    let u_inv = u.adj();
    let u_inv = if u.norm() == -1 { u_inv.neg() } else { u_inv };
    debug_assert_eq!(u.mul(u_inv), O7::ONE);
    let x = g.re.mul(u_inv);
    let y = g.im.mul(u_inv);
    debug_assert_eq!(x.sqr().add(y.sqr()), pi0);
    Some((x, y, steps))
}

// ============================================================================
// Quaternion Algebra B_p = (-1, -p / F_7) and Maximal Order O_0
// ============================================================================

/// Element `(x0 + x1*i + x2*j + x3*k) / 2` of `B_p = (-1, -p / F_7)` (`i^2 = -1, j^2 = -p, ij = k`).
/// Using scale `1/2` represents every element of the maximal order
/// `O_0 = O_7^+<1, i, (i+j)/2, (1+k)/2>` with exact `O7` coordinates.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct QuatO7 {
    pub p: i128,
    /// Twice the coordinates `[2*x0, 2*x1, 2*x2, 2*x3]` in `{1, i, j, k}`.
    pub c2: [O7; 4],
}

impl QuatO7 {
    /// Construct an integer-coordinate quaternion `a + b*i + c*j + d*k`.
    pub const fn from_integral(p: i128, a: O7, b: O7, c: O7, d: O7) -> Self {
        Self { p, c2: [a.scale(2), b.scale(2), c.scale(2), d.scale(2)] }
    }

    /// Construct from `O_0`-basis coordinates `[a0, a1, a2, a3]` in `<1, i, (i+j)/2, (1+k)/2>`.
    pub const fn from_o0_basis(p: i128, coords: [O7; 4]) -> Self {
        let [a0, a1, a2, a3] = coords;
        Self {
            p,
            c2: [
                a0.scale(2).add(a3),
                a1.scale(2).add(a2),
                a2,
                a3,
            ],
        }
    }

    /// Exact membership test in the maximal order `O_0 = O_7^+<1, i, (i+j)/2, (1+k)/2>`:
    /// `2*x0 == 2*x3 (mod 2)` and `2*x1 == 2*x2 (mod 2)`.
    pub fn is_in_o0(&self) -> bool {
        let d0 = self.c2[0].sub(self.c2[3]);
        let d1 = self.c2[1].sub(self.c2[2]);
        d0.0.iter().all(|&v| v % 2 == 0) && d1.0.iter().all(|&v| v % 2 == 0)
    }

    /// Quaternion conjugate.
    pub const fn conj(&self) -> Self {
        Self {
            p: self.p,
            c2: [self.c2[0], self.c2[1].neg(), self.c2[2].neg(), self.c2[3].neg()],
        }
    }

    /// Exact multiplication in `B_p` (panics if denominator `2` does not divide product).
    pub fn mul(&self, rhs: &Self) -> Self {
        assert_eq!(self.p, rhs.p);
        let [a0, a1, a2, a3] = self.c2;
        let [b0, b1, b2, b3] = rhs.c2;
        let p = self.p;
        // Multiply doubled coords -> result is 4*prod, divide by 2 to keep 2*prod.
        let r0 = a0.mul(b0).sub(a1.mul(b1)).sub(a2.mul(b2).scale(p)).sub(a3.mul(b3).scale(p));
        let r1 = a0.mul(b1).add(a1.mul(b0)).add(a2.mul(b3).scale(p)).sub(a3.mul(b2).scale(p));
        let r2 = a0.mul(b2).sub(a1.mul(b3)).add(a2.mul(b0)).add(a3.mul(b1));
        let r3 = a0.mul(b3).add(a1.mul(b2)).sub(a2.mul(b1)).add(a3.mul(b0));
        let div2 = |v: O7| {
            debug_assert!(v.0[0] % 2 == 0 && v.0[1] % 2 == 0 && v.0[2] % 2 == 0);
            O7::new(v.0[0] / 2, v.0[1] / 2, v.0[2] / 2)
        };
        Self { p, c2: [div2(r0), div2(r1), div2(r2), div2(r3)] }
    }

    /// Exact reduced norm `nrd(q) in O_7^+` (for elements of `O_0`, always integral in `O_7^+`).
    pub fn nrd(&self) -> O7 {
        let [a0, a1, a2, a3] = self.c2;
        let num = a0.sqr().add(a1.sqr()).add(a2.sqr().scale(self.p)).add(a3.sqr().scale(self.p));
        debug_assert!(num.0[0] % 4 == 0 && num.0[1] % 4 == 0 && num.0[2] % 4 == 0);
        O7::new(num.0[0] / 4, num.0[1] / 4, num.0[2] / 4)
    }

    /// Exact reduced trace `trd(q) = 2*x0 in O_7^+`.
    pub const fn trd(&self) -> O7 {
        self.c2[0]
    }
}

/// Deterministic Miller-Rabin primality test for 64-bit positive integers.
pub fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    for p in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n == p {
            return true;
        }
        if n % p == 0 {
            return false;
        }
    }
    let d = (n - 1) >> (n - 1).trailing_zeros();
    let s = (n - 1).trailing_zeros();
    let bases = [2u64, 325, 9375, 28178, 450775, 9780504, 1795265022];
    for &a in &bases {
        if a % n == 0 {
            continue;
        }
        let mut x = pow_mod_u128(a as u128, d as u128, n as u128) as u64;
        if x == 1 || x == n - 1 {
            continue;
        }
        let mut composite = true;
        for _ in 1..s {
            x = ((x as u128 * x as u128) % n as u128) as u64;
            if x == n - 1 {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

/// KLPT `RepresentInteger` over `O_0 subset B_p = (-1, -p / F_7)`:
/// finds a primitive element `gamma in O_0` with exact reduced norm `nrd(gamma) = target in O_7^+`
/// by searching small `(z, w)` and solving `x^2 + y^2 = 4*target - p*(z^2 + w^2)` via `O_7^+[i]`-Cornacchia.
pub fn represent_integer_o0(p: i128, target: O7) -> Option<QuatO7> {
    assert!(p % 4 == 3 && p != 7);
    let m4 = target.scale(4);
    for z0 in 1..=12i128 {
        for z1 in -4..=4i128 {
            for z2 in -3..=3i128 {
                let z = O7::new(z0, z1, z2);
                for w0 in 0..=8i128 {
                    for w1 in -3..=3i128 {
                        let w = O7::new(w0, w1, 0);
                        let rem = m4.sub(z.sqr().add(w.sqr()).scale(p));
                        if !rem.is_totally_positive() {
                            continue;
                        }
                        // Need rem = 4*pi0 (integral) or prime pi0 directly
                        let q_norm = rem.norm();
                        if q_norm > 1
                            && q_norm < (1i128 << 52)
                            && (q_norm % 4) == 1
                            && is_prime_u64(q_norm as u64)
                        {
                            if let Some((x, y, _)) = cornacchia_o7i(rem) {
                                // Check O_0 parity: x == w (mod 2) and y == z (mod 2)
                                let q = QuatO7 { p, c2: [x, y, z, w] };
                                if q.is_in_o0() && q.nrd() == target {
                                    return Some(q);
                                }
                                let q_sw = QuatO7 { p, c2: [y, x, z, w] };
                                if q_sw.is_in_o0() && q_sw.nrd() == target {
                                    return Some(q_sw);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_voronoi_deep_hole_and_cvp() {
        assert!(verify_voronoi_deep_hole());
        // Verify exact deep-hole distance 53/28 = 1.892857142857...
        let w = [
            VORONOI_DEEP_HOLE_NUM.embed()[0] / 14.0,
            VORONOI_DEEP_HOLE_NUM.embed()[1] / 14.0,
            VORONOI_DEEP_HOLE_NUM.embed()[2] / 14.0,
        ];
        let (pt, _, d2) = voronoi_cvp_o7(w);
        assert!(DEEP_HOLE_FOUR_NEIGHBORS.contains(&pt));
        assert!((d2 - 53.0 / 28.0).abs() < 1e-12);

        // Verify all 14 facets have squared Minkowski norms in {3, 5, 6}
        let mut counts = [0usize; 7];
        for &f in &VORONOI_FACETS {
            let n2 = f.minkowski_norm_sq() as usize;
            assert!(matches!(n2, 3 | 5 | 6));
            counts[n2] += 1;
        }
        assert_eq!((counts[3], counts[5], counts[6]), (2, 6, 6));

        // 1-hop Voronoi division drops deep hole w + i*w below norm 1!
        let a = O7Gauss::new(VORONOI_DEEP_HOLE_NUM, VORONOI_DEEP_HOLE_NUM);
        let b = O7Gauss::new(O7::from_int(14), O7::ZERO);
        let (q, r) = a.div_rem_voronoi(b).expect("1-hop Voronoi must succeed on deep hole");
        assert_eq!(q.mul(b).add(r), a);
        assert!(r.abs_norm() < b.abs_norm());
    }

    #[test]
    fn test_zero_unit_obstruction_and_cornacchia() {
        // Test unit square root across a grid of totally positive units
        for a in -3..=3 {
            for b in -3..=3 {
                let u = O7::unit_zpow(O7::UNIT1, O7::UNIT1_INV, a)
                    .mul(O7::unit_zpow(O7::UNIT2, O7::UNIT2_INV, b));
                let eta = u.sqr();
                let (u_rec, _, _) = sqrt_totally_positive_unit(eta).expect("unit sqrt");
                assert_eq!(u_rec.sqr(), eta);
            }
        }

        // Solve O_7^+[i]-Cornacchia on multiple totally positive prime elements (up to 30+ bits!)
        let mut solved = 0usize;
        for c0 in [5i128, 17, 41, 101, 103, 257, 509, 1021, 10007] {
            for c1 in -3..=3i128 {
                let pi0 = O7::new(c0, c1, 1);
                if !pi0.is_totally_positive() {
                    continue;
                }
                let q = pi0.norm();
                if q > 1 && q % 4 == 1 && is_prime_u64(q as u64) {
                    let (x, y, _steps) = cornacchia_o7i(pi0).expect("Cornacchia must succeed");
                    assert_eq!(x.sqr().add(y.sqr()), pi0);
                    solved += 1;
                }
            }
        }
        assert!(solved >= 12, "Expected >= 12 prime Cornacchia solves, got {solved}");
    }

    #[test]
    fn test_norm_euclidean_ideal_reduction_and_klpt_represent_integer() {
        // Ideal reduction in PID O_7^+
        let g_true = O7::new(5, -2, 1);
        let g1 = g_true.mul(O7::new(7, 3, -1));
        let g2 = g_true.mul(O7::new(-4, 5, 2));
        let g_red = reduce_o7_ideal(&[g1, g2]);
        assert_eq!(g_red.norm().abs(), g_true.norm().abs());
        assert_eq!(g1.div_rem(g_red).1, O7::ZERO);
        assert_eq!(g2.div_rem(g_red).1, O7::ZERO);

        // Quaternion O_0 norm multiplicativity & RepresentInteger for p = 23 and p = 83
        for p in [23i128, 83i128] {
            let q1 = QuatO7::from_o0_basis(p, [O7::new(1, 1, 0), O7::new(2, 0, -1), O7::ONE, O7::ALPHA]);
            let q2 = QuatO7::from_o0_basis(p, [O7::new(0, 1, 1), O7::ONE, O7::new(1, -1, 0), O7::ONE]);
            assert!(q1.is_in_o0() && q2.is_in_o0());
            let q12 = q1.mul(&q2);
            assert!(q12.is_in_o0());
            assert_eq!(q12.nrd(), q1.nrd().mul(q2.nrd()));

            let target = O7::from_int(1 << 12); // M = 2^12
            let gamma = represent_integer_o0(p, target).expect("RepresentInteger in O_0");
            assert!(gamma.is_in_o0());
            assert_eq!(gamma.nrd(), target);
        }
    }
}
