//! Smooth plane quartic family `Q_{E,T} subset P^2`, explicit 9-term bidegree-(2,1)
//! cubic-RM correspondence `Phi_7(Z; W)`, universal antisymmetric quartic-preservation syzygy
//! `A_1(Z) p_3 Q_{E,T}(W) - A_1(W) p_3 Q_{E,T}(Z) = B_1(Z; W) Phi_7(Z; W) - B_1(W; Z) Phi_7(W; Z)`,
//! catalecticant `det(C_6)`, Cartier-Manin matrix `H(Q_{E,T})`, and Hasse-Weil maximal seed `p = 29`.

/// Modular arithmetic helpers over prime field `F_p` (`p < 2^31`).
#[inline(always)]
fn m_norm(x: i128, p: i128) -> i128 {
    x.rem_euclid(p)
}

#[inline(always)]
fn m_pow(mut base: i128, mut exp: u64, p: i128) -> i128 {
    let mut acc = 1i128;
    base = m_norm(base, p);
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = (acc * base) % p;
        }
        base = (base * base) % p;
        exp >>= 1;
    }
    acc
}

#[inline(always)]
fn m_inv(a: i128, p: i128) -> i128 {
    m_pow(a, (p - 2) as u64, p)
}

/// Parameters `(u, p3, p4h)` of the cleared smooth plane quartic `p_3 * Q_{E,T}` over `F_p`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct QuarticET {
    pub p: i128,
    pub u: i128,
    pub p3: i128,
    pub p4h: i128,
    pub p5: i128,
}

impl QuarticET {
    /// Construct `Q_{E,T}` over `F_p` with `p_5 = u^2 * p4h - p3^3 (mod p)`.
    pub fn new(p: i128, u: i128, p3: i128, p4h: i128) -> Self {
        let u = m_norm(u, p);
        let p3 = m_norm(p3, p);
        let p4h = m_norm(p4h, p);
        let p5 = m_norm(u * u % p * p4h - m_pow(p3, 3, p), p);
        Self { p, u, p3, p4h, p5 }
    }

    /// Canonical Hasse-Weil maximal superspecial seed at `p = 29`:
    /// `(u, p3, p4h) = (1, 27, 24)` (`#Q(F_29) = 30`, `#Q(F_{29^2}) = 1016`, `H = 0_{3x3}`, `det(C_6) = 5`).
    pub fn hasse_weil_seed_p29() -> Self {
        Self::new(29, 1, 27, 24)
    }

    /// Non-superspecial control quartic `E: y^2 = x^3 + x + 1, T = (0, 1)` reduced mod `29`:
    /// `(u, p3, p4h) = (4, -1, -18)` (`#Q(F_29) = 27`).
    pub fn control_et_p29() -> Self {
        Self::new(29, 4, -1, -18)
    }

    /// All 12 exact monomial terms `(e1, e2, e3, coeff mod p)` of `p_3 * Q_{E,T}(Z1, Z2, Z3)`.
    pub fn terms(&self) -> [(usize, usize, usize, i128); 12] {
        let p = self.p;
        let u = self.u;
        let s = self.p3;
        let t = self.p4h;
        let p5 = self.p5;
        let s2 = (s * s) % p;
        let s3 = (s2 * s) % p;
        let u2 = (u * u) % p;
        [
            (3, 0, 1, m_norm(-u * s, p)),
            (2, 0, 2, m_norm(u2 * s, p)),
            (1, 0, 3, m_norm(-2 * u * s % p * t, p)),
            (0, 0, 4, m_norm(s * p5, p)),
            (2, 2, 0, m_norm(-s2, p)),
            (1, 3, 0, m_norm(-s * t, p)),
            (0, 4, 0, s3),
            (1, 2, 1, m_norm(2 * u * s2, p)),
            (1, 1, 2, m_norm(-2 * s3, p)),
            (0, 3, 1, m_norm(-2 * u * s % p * t, p)),
            (0, 2, 2, m_norm(-s2 * t, p)),
            (0, 1, 3, m_norm(u * ((t * t + p5) % p), p)),
        ]
    }

    /// Evaluate `p_3 * Q_{E,T}(Z1, Z2, Z3) mod p`.
    pub fn eval(&self, z: [i128; 3]) -> i128 {
        let p = self.p;
        let [z1, z2, z3] = [m_norm(z[0], p), m_norm(z[1], p), m_norm(z[2], p)];
        let z1_2 = (z1 * z1) % p;
        let z1_3 = (z1_2 * z1) % p;
        let z2_2 = (z2 * z2) % p;
        let z2_3 = (z2_2 * z2) % p;
        let z2_4 = (z2_2 * z2_2) % p;
        let z3_2 = (z3 * z3) % p;
        let z3_3 = (z3_2 * z3) % p;
        let z3_4 = (z3_2 * z3_2) % p;
        let u = self.u;
        let s = self.p3;
        let t = self.p4h;
        let p5 = self.p5;
        let q1 = (-u * z1_3 % p * z3
            + (u * u % p) * z1_2 % p * z3_2
            - 2 * u * t % p * z1 % p * z3_3
            + p5 * z3_4)
            % p;
        let q2 = (-s * z1_2 % p * z2_2
            - t * z1 % p * z2_3
            + (s * s % p) * z2_4
            + 2 * u * s % p * z1 % p * z2_2 % p * z3)
            % p;
        let q3 = (-2 * (s * s % p) * z1 % p * z2 % p * z3_2
            - 2 * u * t % p * z2_3 % p * z3
            - s * t % p * z2_2 % p * z3_2)
            % p;
        m_norm(s * (q1 + q2 + q3) + u * ((t * t + p5) % p) % p * z2 % p * z3_3, p)
    }

    /// Evaluate the 9-term bidegree-(2,1) correspondence `Phi_7(Z; W) mod p` at root `alpha in F_p`.
    pub fn eval_phi7(&self, alpha: i128, z: [i128; 3], w: [i128; 3]) -> i128 {
        let p = self.p;
        let a = m_norm(alpha, p);
        let a2 = (a * a) % p;
        let [z1, z2, z3] = [m_norm(z[0], p), m_norm(z[1], p), m_norm(z[2], p)];
        let [w1, w2, w3] = [m_norm(w[0], p), m_norm(w[1], p), m_norm(w[2], p)];
        let u = self.u;
        let s = self.p3;
        let t = self.p4h;
        let p5 = self.p5;
        let t1 = (u * s % p)
            * ((a * z1 % p * z1 % p * w3 + (a2 + a - 1) % p * z1 % p * z3 % p * w1) % p);
        let t2 = (s * s % p)
            * ((a2 * z1 % p * z2 % p * w2 + (a2 - 1) * z2 % p * z2 % p * w1) % p);
        let t3 = (u * t % p)
            * ((-a * z2 % p * z3 % p * w1
                + (a2 - 1) * z1 % p * z3 % p * w2
                - z1 * z2 % p * w3)
                % p);
        let t4 = p5 * ((-z3 * z3 % p * w2 + (a - 1) * z2 % p * z3 % p * w3) % p);
        m_norm(t1 + t2 + t3 + t4, p)
    }

    /// Evaluate the `alpha`-independent invariant quartic `A_1(Z) mod p` of the universal syzygy.
    pub fn eval_a1(&self, z: [i128; 3]) -> i128 {
        let p = self.p;
        let [z1, z2, z3] = [m_norm(z[0], p), m_norm(z[1], p), m_norm(z[2], p)];
        let u = self.u;
        let s = self.p3;
        let t = self.p4h;
        let p5 = self.p5;
        let big_u = (u * z1 % p * z3 + s * z2 % p * z2) % p;
        let u2 = (u * u) % p;
        let t2 = (t * t) % p;
        let p5_2 = (p5 * p5) % p;
        let z1_2 = (z1 * z1) % p;
        let z2_3 = (z2 * z2 % p * z2) % p;
        let z3_3 = (z3 * z3 % p * z3) % p;
        let val = u2 * s % p * t % p * z1_2 % p * big_u
            + u2 * s % p * t2 % p * z1 % p * z2_3
            - s * p5 % p * (big_u * big_u % p)
            + 2 * u * s % p * t % p * p5 % p * z2_3 % p * z3
            - u * p5_2 % p * z2 % p * z3_3;
        m_norm(val, p)
    }

    /// Evaluate the exact bidegree-(2,3) cofactor `B_1(Z; W) = B1_0 + alpha*B1_1 + alpha^2*B1_2 (mod p)`.
    pub fn eval_b1(&self, alpha: i128, z: [i128; 3], w: [i128; 3]) -> i128 {
        let p = self.p;
        let a = m_norm(alpha, p);
        let a2 = (a * a) % p;
        let [z1, z2, z3] = [m_norm(z[0], p), m_norm(z[1], p), m_norm(z[2], p)];
        let [w1, w2, w3] = [m_norm(w[0], p), m_norm(w[1], p), m_norm(w[2], p)];

        let u = self.u;
        let u2 = (u * u) % p;
        let u3 = (u2 * u) % p;
        let u4 = (u2 * u2) % p;
        let s = self.p3;
        let s2 = (s * s) % p;
        let t = self.p4h;
        let t2 = (t * t) % p;
        let t3 = (t2 * t) % p;
        let p5 = self.p5;
        let p5_2 = (p5 * p5) % p;

        let z13 = (z1 * z3) % p;
        let z22 = (z2 * z2) % p;
        let z23 = (z2 * z3) % p;
        let z33 = (z3 * z3) % p;

        let w12_3 = (w1 * w1 % p * w3) % p;
        let w1_22 = (w1 * w2 % p * w2) % p;
        let w123 = (w1 * w2 % p * w3) % p;
        let w1_32 = (w1 * w3 % p * w3) % p;
        let w23 = (w2 * w2 % p * w2) % p;
        let w22_3 = (w2 * w2 % p * w3) % p;
        let w2_32 = (w2 * w3 % p * w3) % p;
        let w33 = (w3 * w3 % p * w3) % p;

        let term = |c: i128, zm: i128, wm: i128| -> i128 { m_norm(c, p) * zm % p * wm % p };

        let b0 = (term(s * t % p * u4 - s * p5 % p * u2, z13, w12_3)
            + term(s2 * t % p * u3 - s2 * p5 % p * u, z13, w1_22)
            + term(s * t2 % p * u3 - s * t % p * p5 % p * u, z13, w23)
            + term(s2 * t2 % p * u2, z13, w22_3)
            + term(-2 * t * p5 % p * u3 + 2 * p5_2 * u, z13, w2_32)
            + term(-2 * s * t % p * p5 % p * u2, z13, w33)
            + term(s2 * t % p * u3 - s2 * p5 % p * u, z22, w12_3)
            + term(t2 * u4 - 2 * t * p5 % p * u2 + p5_2, z22, w1_22)
            + term(s2 * t2 % p * u2, z22, w1_32)
            + term(s2 * t2 % p * u2 - s2 * t % p * p5, z22, w23)
            + term(t3 * u3 - t2 * p5 % p * u, z22, w22_3)
            + term(-s * t3 % p * u2 - 2 * s * t % p * p5 % p * u2 + 2 * s * p5_2, z22, w2_32)
            + term(-2 * s2 * t % p * p5 % p * u, z22, w33)
            + term(-t2 * u4 + t * p5 % p * u2, z23, w12_3)
            + term(-s * t2 % p * u3 + s * t % p * p5 % p * u, z23, w1_22)
            + term(s2 * t2 % p * u2, z23, w123)
            + term(2 * t3 * u3 - 3 * t * p5 % p * u3 + 3 * p5_2 * u, z23, w1_32)
            + term(-t3 * u3 + t2 * p5 % p * u, z23, w23)
            + term(s * t3 % p * u2 - 2 * s * t % p * p5 % p * u2 + 2 * s * p5_2, z23, w22_3)
            + term(3 * s2 * t % p * p5 % p * u, z23, w2_32)
            + term(t2 * p5 % p * u2, z23, w33)
            + term(-2 * s * t2 % p * u3, z33, w12_3)
            + term(-s2 * t2 % p * u2, z33, w1_22)
            + term(t3 * u3 - 2 * t * p5 % p * u3 + 2 * p5_2 * u, z33, w123)
            + term(-s * t % p * p5 % p * u2, z33, w1_32)
            + term(-s * t % p * p5 % p * u2 + s * p5_2, z33, w23)
            + term(-s2 * t % p * p5 % p * u, z33, w22_3)
            + term(t2 * p5 % p * u2, z33, w2_32)
            + term(2 * s * p5_2 % p * u, z33, w33))
            % p;

        let b1 = (term(-s * t % p * u4 + s * p5 % p * u2, z13, w12_3)
            + term(-s2 * t % p * u3 + s2 * p5 % p * u, z13, w1_22)
            + term(t2 * u4 - t * p5 % p * u2, z13, w123)
            + term(t3 * u3 + t * p5 % p * u3 - p5_2 * u, z13, w2_32)
            + term(s * t % p * p5 % p * u2, z13, w33)
            + term(-s2 * t % p * u3 + s2 * p5 % p * u, z22, w12_3)
            + term(-t2 * u4 + 2 * t * p5 % p * u2 - p5_2, z22, w1_22)
            + term(s * t2 % p * u3 - s * t % p * p5 % p * u, z22, w123)
            + term(-t3 * u3 + t2 * p5 % p * u, z22, w22_3)
            + term(s * t % p * p5 % p * u2 - s * p5_2, z22, w2_32)
            + term(s2 * t % p * p5 % p * u, z22, w33)
            + term(t2 * u4 - t * p5 % p * u2, z23, w12_3)
            + term(s * t2 % p * u3 - s * t % p * p5 % p * u, z23, w1_22)
            + term(t3 * u3, z23, w1_32)
            + term(s * t3 % p * u2, z23, w22_3)
            + term(-s2 * t % p * p5 % p * u, z23, w2_32)
            + term(-t2 * p5 % p * u2, z23, w33)
            + term(s2 * t2 % p * u2, z33, w1_22)
            + term(-t3 * u3, z33, w123)
            + term(s2 * t % p * p5 % p * u, z33, w22_3)
            + term(-2 * t2 * p5 % p * u2, z33, w2_32)
            + term(-s * p5_2 % p * u, z33, w33))
            % p;

        let b2 = (term(-s * t % p * u4 + s * p5 % p * u2, z13, w12_3)
            + term(-s2 * t % p * u3 + s2 * p5 % p * u, z13, w1_22)
            + term(t2 * u4 - t * p5 % p * u2, z13, w123)
            + term(-2 * s2 * t2 % p * u2, z13, w22_3)
            + term(-t3 * u3 + t * p5 % p * u3 - p5_2 * u, z13, w2_32)
            + term(s * t % p * p5 % p * u2, z13, w33)
            + term(-s2 * t % p * u3 + s2 * p5 % p * u, z22, w12_3)
            + term(-t2 * u4 + 2 * t * p5 % p * u2 - p5_2, z22, w1_22)
            + term(s * t2 % p * u3 - s * t % p * p5 % p * u, z22, w123)
            + term(-t3 * u3 + t2 * p5 % p * u, z22, w22_3)
            + term(s * t % p * p5 % p * u2 - s * p5_2, z22, w2_32)
            + term(s2 * t % p * p5 % p * u, z22, w33)
            + term(t2 * u4 - t * p5 % p * u2, z23, w12_3)
            + term(s * t2 % p * u3 - s * t % p * p5 % p * u, z23, w1_22)
            + term(-3 * s2 * t2 % p * u2, z23, w123)
            + term(-2 * t3 * u3 + t * p5 % p * u3 - p5_2 * u, z23, w1_32)
            + term(s * t % p * p5 % p * u2 - s * p5_2, z23, w22_3)
            + term(-s2 * t % p * p5 % p * u, z23, w2_32)
            + term(2 * s * t2 % p * u3, z33, w12_3)
            + term(s2 * t2 % p * u2, z33, w1_22)
            + term(s2 * t % p * p5 % p * u, z33, w22_3)
            + term(t2 * p5 % p * u2, z33, w2_32)
            + term(-s * p5_2 % p * u, z33, w33))
            % p;

        m_norm(b0 + a * b1 + a2 * b2, p)
    }

    /// Verify the universal antisymmetric quartic-preservation syzygy at `(alpha, Z, W)`.
    pub fn verify_syzygy(&self, alpha: i128, z: [i128; 3], w: [i128; 3]) -> bool {
        let p = self.p;
        let lhs = m_norm(
            self.eval_a1(z) * self.eval(w) - self.eval_a1(w) * self.eval(z),
            p,
        );
        let rhs = m_norm(
            self.eval_b1(alpha, z, w) * self.eval_phi7(alpha, z, w)
                - self.eval_b1(alpha, w, z) * self.eval_phi7(alpha, w, z),
            p,
        );
        lhs == rhs
    }

    /// Verify collinearity `Phi_7(Z; diag(a, a^2 - 2, -a^2 - a + 1) * Z) == 0 (mod p)`.
    pub fn verify_collinearity(&self, alpha: i128, z: [i128; 3]) -> bool {
        let p = self.p;
        let a1 = m_norm(alpha, p);
        let a2 = m_norm(a1 * a1 - 2, p);
        let a3 = m_norm(-a1 * a1 - a1 + 1, p);
        let w = [m_norm(a1 * z[0], p), m_norm(a2 * z[1], p), m_norm(a3 * z[2], p)];
        self.eval_phi7(a1, z, w) == 0
    }

    /// Find all roots of `x^3 + x^2 - 2x - 1 = 0` in `F_p` (3 roots for split `p == 1,6 mod 7`).
    pub fn roots_alpha_fp(&self) -> Vec<i128> {
        let p = self.p;
        (0..p)
            .filter(|&a| m_norm(a * a * a + a * a - 2 * a - 1, p) == 0)
            .collect()
    }

    /// Enumerate all projective points of `Q_{E,T}(F_p)`.
    pub fn rational_points_fp(&self) -> Vec<[i128; 3]> {
        let p = self.p;
        let mut pts = Vec::new();
        for z1 in 0..p {
            for z2 in 0..p {
                if self.eval([z1, z2, 1]) == 0 {
                    pts.push([z1, z2, 1]);
                }
            }
        }
        for z1 in 0..p {
            if self.eval([z1, 1, 0]) == 0 {
                pts.push([z1, 1, 0]);
            }
        }
        if self.eval([1, 0, 0]) == 0 {
            pts.push([1, 0, 0]);
        }
        pts
    }

    /// Count exact `#Q_{E,T}(F_{p^2})` via quadratic extension `F_p[w]/(w^2 - nr)`.
    pub fn count_points_fp2(&self) -> usize {
        let p = self.p;
        let nr = (2..p)
            .find(|&cand| m_pow(cand, ((p - 1) / 2) as u64, p) == p - 1)
            .expect("non-residue mod p");
        let terms = self.terms();
        let f2_add = |a: (i128, i128), b: (i128, i128)| ((a.0 + b.0) % p, (a.1 + b.1) % p);
        let f2_mul = |a: (i128, i128), b: (i128, i128)| {
            ((a.0 * b.0 + nr * a.1 % p * b.1) % p, (a.0 * b.1 + a.1 * b.0) % p)
        };
        let f2_sc = |c: i128, a: (i128, i128)| ((c * a.0) % p, (c * a.1) % p);
        let mut elems = Vec::with_capacity((p * p) as usize);
        for a in 0..p {
            for b in 0..p {
                elems.push((a, b));
            }
        }
        let mut pow_tbl: Vec<[(i128, i128); 5]> = Vec::with_capacity(elems.len());
        for &e in &elems {
            let e2 = f2_mul(e, e);
            let e3 = f2_mul(e2, e);
            let e4 = f2_mul(e2, e2);
            pow_tbl.push([(1, 0), e, e2, e3, e4]);
        }
        let mut count = 0usize;
        // Chart Z3 = 1
        for i1 in 0..elems.len() {
            let p1 = pow_tbl[i1];
            for i2 in 0..elems.len() {
                let p2 = pow_tbl[i2];
                let mut acc = (0i128, 0i128);
                for &(e1, e2, _e3, c) in &terms {
                    let m = f2_mul(p1[e1], p2[e2]);
                    acc = f2_add(acc, f2_sc(c, m));
                }
                if acc == (0, 0) {
                    count += 1;
                }
            }
        }
        // Chart Z3 = 0, Z2 = 1
        for i1 in 0..elems.len() {
            let p1 = pow_tbl[i1];
            let mut acc = (0i128, 0i128);
            for &(e1, _e2, e3, c) in &terms {
                if e3 == 0 {
                    acc = f2_add(acc, f2_sc(c, p1[e1]));
                }
            }
            if acc == (0, 0) {
                count += 1;
            }
        }
        // Point [1:0:0]
        if self.eval([1, 0, 0]) == 0 {
            count += 1;
        }
        count
    }

    /// Exact 6x6 catalecticant determinant `det(C_6) mod p` (`!= 0` certifies non-Klein, non-Fermat).
    pub fn catalecticant_det(&self) -> i128 {
        let p = self.p;
        let mut tensor = [[[[0i128; 3]; 3]; 3]; 3];
        let fact = [1i128, 1, 2, 6, 24];
        for (e1, e2, e3, c) in self.terms() {
            let mult = 24 / (fact[e1] * fact[e2] * fact[e3]);
            let val = (c * m_inv(mult, p)) % p;
            for i0 in 0..3 {
                for i1 in 0..3 {
                    for i2 in 0..3 {
                        for i3 in 0..3 {
                            let c0 = (i0 == 0) as usize
                                + (i1 == 0) as usize
                                + (i2 == 0) as usize
                                + (i3 == 0) as usize;
                            let c1 = (i0 == 1) as usize
                                + (i1 == 1) as usize
                                + (i2 == 1) as usize
                                + (i3 == 1) as usize;
                            let c2 = (i0 == 2) as usize
                                + (i1 == 2) as usize
                                + (i2 == 2) as usize
                                + (i3 == 2) as usize;
                            if c0 == e1 && c1 == e2 && c2 == e3 {
                                tensor[i0][i1][i2][i3] = val;
                            }
                        }
                    }
                }
            }
        }
        let pairs6 = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)];
        let mut mat = [[0i128; 6]; 6];
        for r in 0..6 {
            let (i1, i2) = pairs6[r];
            for c in 0..6 {
                let (j1, j2) = pairs6[c];
                mat[r][c] = tensor[i1][i2][j1][j2];
            }
        }
        // Gaussian elimination mod p
        let mut det = 1i128;
        for col in 0..6 {
            let Some(piv) = (col..6).find(|&r| mat[r][col] != 0) else {
                return 0;
            };
            if piv != col {
                mat.swap(col, piv);
                det = m_norm(-det, p);
            }
            let pv = mat[col][col];
            det = (det * pv) % p;
            let inv = m_inv(pv, p);
            for r in (col + 1)..6 {
                if mat[r][col] != 0 {
                    let f = (mat[r][col] * inv) % p;
                    for j in col..6 {
                        mat[r][j] = m_norm(mat[r][j] - f * mat[col][j], p);
                    }
                }
            }
        }
        det
    }

    /// Exact 3x3 Cartier-Manin matrix `H(Q_{E,T}) mod p` extracted from `(p_3 Q_{E,T})^{p-1}`.
    pub fn cartier_manin_matrix(&self) -> [[i128; 3]; 3] {
        let p = self.p as usize;
        let lim = 2 * p;
        let terms = self.terms();
        let mut cur = vec![0i128; lim * lim];
        cur[0] = 1;
        let mut cur_dim = 1usize;
        for step in 1..p {
            let nxt_dim = (4 * step + 1).min(lim);
            let mut nxt = vec![0i128; lim * lim];
            for &(e1, e2, _e3, c) in &terms {
                let h_use = cur_dim.min(nxt_dim.saturating_sub(e1));
                let w_use = cur_dim.min(nxt_dim.saturating_sub(e2));
                for r in 0..h_use {
                    let row_src = r * lim;
                    let row_dst = (r + e1) * lim + e2;
                    for col in 0..w_use {
                        let v = cur[row_src + col];
                        if v != 0 {
                            nxt[row_dst + col] += c * v;
                        }
                    }
                }
            }
            for r in 0..nxt_dim {
                let base = r * lim;
                for col in 0..nxt_dim {
                    nxt[base + col] %= self.p;
                }
            }
            cur = nxt;
            cur_dim = nxt_dim;
        }
        let es = [(2usize, 1usize), (1, 2), (1, 1)];
        let mut h = [[0i128; 3]; 3];
        for i in 0..3 {
            for j in 0..3 {
                let r = p * es[j].0 - es[i].0;
                let c = p * es[j].1 - es[i].1;
                h[i][j] = m_norm(cur[r * lim + c], self.p);
            }
        }
        h
    }

    /// Verify that for every `P in Q_{E,T}(F_p)` and every root `alpha in F_p`,
    /// both points of `L_P cap C_P` over `F_{p^2}` lie on `Q_{E,T}`.
    /// Returns `(n_pts_fp, checked_image_points)`.
    pub fn verify_correspondence_images(&self) -> (usize, usize) {
        let p = self.p;
        let pts = self.rational_points_fp();
        let roots = self.roots_alpha_fp();
        let nr = (2..p)
            .find(|&cand| m_pow(cand, ((p - 1) / 2) as u64, p) == p - 1)
            .expect("non-residue");
        let inv_nr = m_inv(nr, p);
        let terms = self.terms();

        let f2_add = |a: (i128, i128), b: (i128, i128)| (m_norm(a.0 + b.0, p), m_norm(a.1 + b.1, p));
        let f2_mul = |a: (i128, i128), b: (i128, i128)| {
            (m_norm(a.0 * b.0 + nr * a.1 * b.1, p), m_norm(a.0 * b.1 + a.1 * b.0, p))
        };
        let f2_sc = |c: i128, a: (i128, i128)| (m_norm(c * a.0, p), m_norm(c * a.1, p));
        let f2_pow = |a: (i128, i128), e: usize| {
            let mut r = (1i128, 0i128);
            for _ in 0..e {
                r = f2_mul(r, a);
            }
            r
        };
        let fp_sqrt_to_f2 = |d_in: i128| -> (i128, i128) {
            let d = m_norm(d_in, p);
            if d == 0 {
                return (0, 0);
            }
            if let Some(r) = (1..p).find(|&r| (r * r) % p == d) {
                return (r, 0);
            }
            let d2 = (d * inv_nr) % p;
            let r = (1..p).find(|&r| (r * r) % p == d2).expect("sqrt in F_{p^2}");
            (0, r)
        };
        let eval_q_f2 = |w: [(i128, i128); 3]| -> (i128, i128) {
            let mut acc = (0i128, 0i128);
            for &(e1, e2, e3, c) in &terms {
                let m = f2_mul(f2_mul(f2_pow(w[0], e1), f2_pow(w[1], e2)), f2_pow(w[2], e3));
                acc = f2_add(acc, f2_sc(c, m));
            }
            acc
        };

        let mut checked = 0usize;
        for &alpha in &roots {
            for &pt in &pts {
                let l1 = self.eval_phi7(alpha, pt, [1, 0, 0]);
                let l2 = self.eval_phi7(alpha, pt, [0, 1, 0]);
                let l3 = self.eval_phi7(alpha, pt, [0, 0, 1]);
                if (l1, l2, l3) == (0, 0, 0) {
                    continue;
                }
                let (va, vb) = if l3 != 0 {
                    let inv = m_inv(l3, p);
                    ([1, 0, m_norm(-l1 * inv, p)], [0, 1, m_norm(-l2 * inv, p)])
                } else if l2 != 0 {
                    let inv = m_inv(l2, p);
                    ([1, m_norm(-l1 * inv, p), 0], [0, 0, 1])
                } else {
                    ([0, 1, 0], [0, 0, 1])
                };
                let c2 = self.eval_phi7(alpha, va, pt);
                let c0 = self.eval_phi7(alpha, vb, pt);
                let vab = [
                    (va[0] + vb[0]) % p,
                    (va[1] + vb[1]) % p,
                    (va[2] + vb[2]) % p,
                ];
                let c1 = m_norm(self.eval_phi7(alpha, vab, pt) - c2 - c0, p);
                if (c2, c1, c0) == (0, 0, 0) {
                    continue;
                }
                let mut sols = Vec::with_capacity(2);
                if c2 == 0 {
                    sols.push(((1, 0), (0, 0)));
                    if c1 != 0 {
                        sols.push(((m_norm(-c0 * m_inv(c1, p), p), 0), (1, 0)));
                    } else {
                        sols.push(((1, 0), (0, 0)));
                    }
                } else {
                    let disc = m_norm(c1 * c1 - 4 * c2 * c0, p);
                    let sq = fp_sqrt_to_f2(disc);
                    let inv2c2 = m_inv(m_norm(2 * c2, p), p);
                    for sgn in [1i128, -1] {
                        let num = f2_add((m_norm(-c1, p), 0), f2_sc(sgn, sq));
                        sols.push((f2_sc(inv2c2, num), (1, 0)));
                    }
                }
                assert_eq!(sols.len(), 2);
                for (sv, tv) in sols {
                    let w = [
                        f2_add(f2_sc(va[0], sv), f2_sc(vb[0], tv)),
                        f2_add(f2_sc(va[1], sv), f2_sc(vb[1], tv)),
                        f2_add(f2_sc(va[2], sv), f2_sc(vb[2], tv)),
                    ];
                    assert_eq!(eval_q_f2(w), (0, 0), "L_P cap C_P point failed Q_{{E,T}}=0");
                    checked += 1;
                }
            }
        }
        (pts.len(), checked)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_syzygy_and_collinearity_exhaustive_samples() {
        let q = QuarticET::hasse_weil_seed_p29();
        let roots = q.roots_alpha_fp();
        assert_eq!(roots, vec![3, 7, 18]);

        // Test universal antisymmetric syzygy and collinearity on arbitrary off-curve points too!
        let test_pts = [
            [1, 2, 3],
            [5, 11, 17],
            [7, 13, 23],
            [2, 19, 28],
            [1, 0, 0],
            [0, 1, 4],
        ];
        for &alpha in &roots {
            for &z in &test_pts {
                assert!(q.verify_collinearity(alpha, z));
                for &w in &test_pts {
                    assert!(q.verify_syzygy(alpha, z, w));
                }
            }
        }
    }

    #[test]
    fn test_hasse_weil_maximal_seed_p29() {
        let q = QuarticET::hasse_weil_seed_p29();
        assert_eq!(q.catalecticant_det(), 5);
        assert_eq!(q.cartier_manin_matrix(), [[0; 3]; 3]);
        let (n_fp, checked) = q.verify_correspondence_images();
        assert_eq!(n_fp, 30);
        assert_eq!(checked, 180); // 30 points * 3 roots * 2 image points
        assert_eq!(q.count_points_fp2(), 1016); // p^2 + 1 + 6p = 841 + 1 + 174 = 1016

        // Control quartic (4, -1, -18) mod 29: 27 points * 3 roots * 2 = 162 image points
        let qc = QuarticET::control_et_p29();
        let (nc_fp, checked_c) = qc.verify_correspondence_images();
        assert_eq!(nc_fp, 27);
        assert_eq!(checked_c, 162);
    }
}
