//! Exact arithmetic in the maximal totally real cubic ring `O_7^+ = Z[alpha]`
//! (`alpha^3 + alpha^2 - 2*alpha - 1 = 0`, `alpha = 2*cos(2*pi/7)`),
//! unimodular Gram matrix `G`, exact norm-Euclidean division (`Q_0(s - a) <= 3/4`),
//! symmetric Cholesky `Phi_7^orth in Sym_3(Z)`, and `F_8 = O_7^+ / (2)` symplectic `135 -> 9` map.

use std::f64::consts::PI;

/// Companion matrix `A_alpha` of multiplication by `alpha` in the `Z`-basis `{1, alpha, alpha^2}`.
pub const A_ALPHA: [[i64; 3]; 3] = [[0, 0, 1], [1, 0, 2], [0, 1, -1]];

/// Unimodular inverse-different Gram matrix `G_{ij} = Tr(delta_7^{-1} alpha^{i+j})` (`det G = 1`).
pub const G_GRAM: [[i64; 3]; 3] = [[1, -1, 2], [-1, 2, -3], [2, -3, 6]];

/// Unimodular Cholesky factor `U_chol in SL_3(Z)` satisfying `U_chol^T * U_chol = G`.
pub const U_CHOL: [[i64; 3]; 3] = [[1, -1, 2], [0, 1, -1], [0, 0, 1]];

/// Exact integer inverse `U_chol^{-1} in SL_3(Z)`.
pub const U_CHOL_INV: [[i64; 3]; 3] = [[1, 1, -1], [0, 1, 1], [0, 0, 1]];

/// Rosati-symmetric orthogonal Cholesky endomorphism `Phi_7^orth = U_chol * A_alpha * U_chol^{-1}`.
pub const PHI7_ORTH: [[i64; 3]; 3] = [[-1, 1, 0], [1, 0, 1], [0, 1, 0]];

/// Unimodular Galois 3-cycle matrix `U_gal in SL_3(Z)` (`U_gal^3 = I`, `U_gal^T G U_gal = G`).
pub const U_GAL: [[i64; 3]; 3] = [[-1, 0, -2], [-1, 2, -3], [0, 1, -1]];

/// Exact integer element `c0 + c1*alpha + c2*alpha^2` of `O_7^+ = Z[alpha]`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct O7(pub [i128; 3]);

impl O7 {
    pub const ZERO: Self = Self([0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0]);
    pub const ALPHA: Self = Self([0, 1, 0]);
    pub const ALPHA2: Self = Self([0, 0, 1]);
    /// Totally positive generator of the different: `delta_7 = 4 + 3*alpha + alpha^2`, `N = 49`.
    pub const DELTA7: Self = Self([4, 3, 1]);
    /// Ramified prime above 7: `pi_7 = 2 - alpha`, `N(pi_7) = 7`, totally positive.
    pub const PI7: Self = Self([2, -1, 0]);
    /// Fundamental unit `u_1 = alpha` (`N = 1`, signs `(+, -, -)`).
    pub const UNIT1: Self = Self([0, 1, 0]);
    /// Inverse of `u_1`: `alpha^{-1} = -2 + alpha + alpha^2`.
    pub const UNIT1_INV: Self = Self([-2, 1, 1]);
    /// Fundamental unit `u_2 = alpha^2 - 2 = sigma(alpha)` (`N = 1`, signs `(-, -, +)`).
    pub const UNIT2: Self = Self([-2, 0, 1]);
    /// Inverse of `u_2`: `(alpha^2 - 2)^{-1} = -1 - alpha`.
    pub const UNIT2_INV: Self = Self([-1, -1, 0]);
    /// Totally positive unit square `eps_1 = u_1^2 = alpha^2`.
    pub const EPS1: Self = Self([0, 0, 1]);
    /// Totally positive unit square `eps_2 = u_2^2 = 3 - alpha - alpha^2`.
    pub const EPS2: Self = Self([3, -1, -1]);

    #[inline(always)]
    pub const fn new(c0: i128, c1: i128, c2: i128) -> Self {
        Self([c0, c1, c2])
    }

    #[inline(always)]
    pub const fn from_int(n: i128) -> Self {
        Self([n, 0, 0])
    }

    #[inline(always)]
    pub const fn is_zero(self) -> bool {
        self.0[0] == 0 && self.0[1] == 0 && self.0[2] == 0
    }

    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self([self.0[0] + rhs.0[0], self.0[1] + rhs.0[1], self.0[2] + rhs.0[2]])
    }

    #[inline(always)]
    pub const fn sub(self, rhs: Self) -> Self {
        Self([self.0[0] - rhs.0[0], self.0[1] - rhs.0[1], self.0[2] - rhs.0[2]])
    }

    #[inline(always)]
    pub const fn neg(self) -> Self {
        Self([-self.0[0], -self.0[1], -self.0[2]])
    }

    #[inline(always)]
    pub const fn scale(self, k: i128) -> Self {
        Self([self.0[0] * k, self.0[1] * k, self.0[2] * k])
    }

    /// Exact multiplication in `Z[alpha]/(alpha^3 + alpha^2 - 2*alpha - 1)`.
    #[inline(always)]
    pub const fn mul(self, rhs: Self) -> Self {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = rhs.0;
        let t0 = a0 * b0;
        let t1 = a0 * b1 + a1 * b0;
        let t2 = a0 * b2 + a1 * b1 + a2 * b0;
        let t3 = a1 * b2 + a2 * b1;
        let t4 = a2 * b2;
        Self([t0 + t3 - t4, t1 + 2 * t3 - t4, t2 - t3 + 3 * t4])
    }

    #[inline(always)]
    pub const fn sqr(self) -> Self {
        self.mul(self)
    }

    /// Galois automorphism `sigma(alpha) = alpha^2 - 2`, `sigma(alpha^2) = 3 - alpha - alpha^2`.
    #[inline(always)]
    pub const fn galois(self) -> Self {
        let [a0, a1, a2] = self.0;
        Self([a0 - 2 * a1 + 3 * a2, -a2, a1 - a2])
    }

    /// Second Galois conjugate `sigma^2(x)`.
    #[inline(always)]
    pub const fn galois2(self) -> Self {
        self.galois().galois()
    }

    /// Exact trace `Tr_{F_7/Q}(x) = 3*a0 - a1 + 5*a2`.
    #[inline(always)]
    pub const fn trace(self) -> i128 {
        3 * self.0[0] - self.0[1] + 5 * self.0[2]
    }

    /// Adjoint `adj(x) = sigma(x) * sigma^2(x)`, satisfying `x * adj(x) = norm(x)`.
    #[inline(always)]
    pub const fn adj(self) -> Self {
        self.galois().mul(self.galois2())
    }

    /// Exact algebraic norm `N_{F_7/Q}(x) = x * sigma(x) * sigma^2(x) in Z`.
    #[inline(always)]
    pub const fn norm(self) -> i128 {
        self.mul(self.adj()).0[0]
    }

    /// Exact integer exponentiation `self^e` (`e >= 0`).
    pub fn pow(self, mut e: u32) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while e > 0 {
            if (e & 1) != 0 {
                acc = acc.mul(base);
            }
            base = base.sqr();
            e >>= 1;
        }
        acc
    }

    /// Signed integer power of a unit (`self` must be a unit with known `inv`).
    pub fn unit_zpow(unit: Self, unit_inv: Self, exp: i32) -> Self {
        if exp >= 0 {
            unit.pow(exp as u32)
        } else {
            unit_inv.pow((-exp) as u32)
        }
    }

    /// Unimodular positive-definite quadratic form `Q_0(x) = x^T G x = ||U_chol x||_2^2`.
    #[inline(always)]
    pub const fn q0(self) -> i128 {
        let y = self.apply_u_chol();
        y[0] * y[0] + y[1] * y[1] + y[2] * y[2]
    }

    /// Apply unimodular Cholesky transform `U_chol * x`.
    #[inline(always)]
    pub const fn apply_u_chol(self) -> [i128; 3] {
        let [c0, c1, c2] = self.0;
        [c0 - c1 + 2 * c2, c1 - c2, c2]
    }

    /// Pull back by `U_chol^{-1}`.
    #[inline(always)]
    pub const fn from_u_chol(y: [i128; 3]) -> Self {
        Self([y[0] + y[1] - y[2], y[1] + y[2], y[2]])
    }

    /// Three real embeddings `[sigma_1(x), sigma_2(x), sigma_3(x)]` at `alpha_k = 2*cos(2*pi*k/7)`.
    pub fn embed(self) -> [f64; 3] {
        let a1 = 2.0 * (2.0 * PI / 7.0).cos();
        let a2 = 2.0 * (4.0 * PI / 7.0).cos();
        let a3 = 2.0 * (6.0 * PI / 7.0).cos();
        let [c0, c1, c2] = [self.0[0] as f64, self.0[1] as f64, self.0[2] as f64];
        [
            c0 + c1 * a1 + c2 * a1 * a1,
            c0 + c1 * a2 + c2 * a2 * a2,
            c0 + c1 * a3 + c2 * a3 * a3,
        ]
    }

    /// Exact squared Euclidean Minkowski norm `Tr(x^2) = sum_k sigma_k(x)^2`.
    #[inline(always)]
    pub const fn minkowski_norm_sq(self) -> i128 {
        self.sqr().trace()
    }

    /// Check total positivity (`sigma_k(x) > 0` for all `k = 1, 2, 3`) via exact cubic invariants:
    /// a real cubic `t^3 - e1 t^2 + e2 t - e3 = 0` with real roots has all roots `> 0` iff
    /// `e1 = Tr(x) > 0`, `e2 = Tr(adj(x)) > 0`, and `e3 = N(x) > 0`.
    #[inline(always)]
    pub const fn is_totally_positive(self) -> bool {
        self.trace() > 0 && self.adj().trace() > 0 && self.norm() > 0
    }

    /// Exact integer norm-Euclidean division in `O_7^+`:
    /// computes `(q, r)` with `a = q * b + r` such that `s = a / b` satisfies
    /// `Q_0(s - q) = ||U_chol(s - q)||_2^2 <= 3/4`, whence `|N(r)| <= (7/8) |N(b)| < |N(b)|`.
    /// Also returns exact `(q0_num, q0_den)` certifying `4 * q0_num <= 3 * q0_den`.
    pub fn div_rem_certified(self, b: Self) -> (Self, Self, i128, i128) {
        assert!(!b.is_zero(), "O7 division by zero");
        let mut p = self.mul(b.adj());
        let mut d = b.norm();
        if d < 0 {
            p = p.neg();
            d = -d;
        }
        let y_num = p.apply_u_chol();
        let b_int = [
            div_round_nearest(y_num[0], d),
            div_round_nearest(y_num[1], d),
            div_round_nearest(y_num[2], d),
        ];
        let q = Self::from_u_chol(b_int);
        let r = self.sub(q.mul(b));
        let e0 = y_num[0] - d * b_int[0];
        let e1 = y_num[1] - d * b_int[1];
        let e2 = y_num[2] - d * b_int[2];
        let q0_num = e0 * e0 + e1 * e1 + e2 * e2;
        let q0_den = d * d;
        debug_assert!(4 * q0_num <= 3 * q0_den);
        debug_assert!(r.norm().abs() < b.norm().abs());
        (q, r, q0_num, q0_den)
    }

    /// Exact norm-Euclidean division returning `(quotient, remainder)`.
    #[inline]
    pub fn div_rem(self, b: Self) -> (Self, Self) {
        let (q, r, _, _) = self.div_rem_certified(b);
        (q, r)
    }

    /// Exact Euclidean GCD in the PID `O_7^+`.
    pub fn gcd(mut a: Self, mut b: Self) -> Self {
        while !b.is_zero() {
            let (_, r) = a.div_rem(b);
            a = b;
            b = r;
        }
        a
    }

    /// Extended Euclidean algorithm in `O_7^+`: returns `(g, x, y)` with `a*x + b*y = g`.
    pub fn xgcd(a: Self, b: Self) -> (Self, Self, Self) {
        let (mut old_r, mut r) = (a, b);
        let (mut old_s, mut s) = (Self::ONE, Self::ZERO);
        let (mut old_t, mut t) = (Self::ZERO, Self::ONE);
        while !r.is_zero() {
            let (q, rem) = old_r.div_rem(r);
            old_r = r;
            r = rem;
            let ns = old_s.sub(q.mul(s));
            old_s = s;
            s = ns;
            let nt = old_t.sub(q.mul(t));
            old_t = t;
            t = nt;
        }
        (old_r, old_s, old_t)
    }

    /// Reduce modulo `2` into `F_8 = O_7^+ / (2)`.
    #[inline(always)]
    pub const fn to_f8(self) -> F8 {
        let b0 = (self.0[0].rem_euclid(2)) as u8;
        let b1 = (self.0[1].rem_euclid(2)) as u8;
        let b2 = (self.0[2].rem_euclid(2)) as u8;
        F8(b0 | (b1 << 1) | (b2 << 2))
    }
}

/// Exact integer rounding of `num / den` (`den > 0`) to nearest integer, so `|2*(num - den*q)| <= den`.
#[inline(always)]
fn div_round_nearest(num: i128, den: i128) -> i128 {
    debug_assert!(den > 0);
    let q = num.div_euclid(den);
    let r = num.rem_euclid(den);
    if 2 * r > den { q + 1 } else { q }
}

/// Multiply two 3x3 integer matrices.
pub const fn mat3_mul(a: [[i64; 3]; 3], b: [[i64; 3]; 3]) -> [[i64; 3]; 3] {
    let mut out = [[0i64; 3]; 3];
    let mut r = 0;
    while r < 3 {
        let mut c = 0;
        while c < 3 {
            out[r][c] = a[r][0] * b[0][c] + a[r][1] * b[1][c] + a[r][2] * b[2][c];
            c += 1;
        }
        r += 1;
    }
    out
}

/// Transpose of a 3x3 integer matrix.
pub const fn mat3_transpose(a: [[i64; 3]; 3]) -> [[i64; 3]; 3] {
    [
        [a[0][0], a[1][0], a[2][0]],
        [a[0][1], a[1][1], a[2][1]],
        [a[0][2], a[1][2], a[2][2]],
    ]
}

/// Action of `Phi_7^orth` on a triple `(v0, v1, v2)`: `(-v0 + v1, v0 + v2, v1)`.
#[inline(always)]
pub const fn apply_phi7_orth(v: [i128; 3]) -> [i128; 3] {
    [-v[0] + v[1], v[0] + v[2], v[1]]
}

// ============================================================================
// Finite Field F_8 = O_7^+ / (2) ~= F_2[a] / (a^3 + a^2 + 1)
// ============================================================================

/// Element of `F_8 = O_7^+ / (2) = F_2[a] / (a^3 + a^2 + 1)`, stored as 3 bits `b0 + 2*b1 + 4*b2`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct F8(pub u8);

impl F8 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
    pub const ALPHA: Self = Self(2);

    #[inline(always)]
    pub const fn new(bits: u8) -> Self {
        Self(bits & 7)
    }

    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self((self.0 ^ rhs.0) & 7)
    }

    /// Exact multiplication modulo `a^3 + a^2 + 1` (`a^3 = 1 + a^2`, `a^4 = 1 + a + a^2`).
    #[inline(always)]
    pub const fn mul(self, rhs: Self) -> Self {
        let a0 = self.0 & 1;
        let a1 = (self.0 >> 1) & 1;
        let a2 = (self.0 >> 2) & 1;
        let b0 = rhs.0 & 1;
        let b1 = (rhs.0 >> 1) & 1;
        let b2 = (rhs.0 >> 2) & 1;
        let t0 = a0 & b0;
        let t1 = (a0 & b1) ^ (a1 & b0);
        let t2 = (a0 & b2) ^ (a1 & b1) ^ (a2 & b0);
        let t3 = (a1 & b2) ^ (a2 & b1);
        let t4 = a2 & b2;
        let c0 = t0 ^ t3 ^ t4;
        let c1 = t1 ^ t4;
        let c2 = t2 ^ t3 ^ t4;
        Self(c0 | (c1 << 1) | (c2 << 2))
    }

    #[inline(always)]
    pub const fn sqr(self) -> Self {
        self.mul(self)
    }

    /// Multiplicative inverse in `F_8^*` (`x^{-1} = x^6`).
    #[inline(always)]
    pub const fn inv(self) -> Option<Self> {
        if self.0 == 0 {
            return None;
        }
        let x2 = self.sqr();
        let x4 = x2.sqr();
        Some(x2.mul(x4))
    }

    /// Field trace `Tr_{F_8/F_2}(x) = x + x^2 + x^4 in {0, 1}`.
    #[inline(always)]
    pub const fn trace(self) -> u8 {
        let x2 = self.sqr();
        let x4 = x2.sqr();
        (self.0 ^ x2.0 ^ x4.0) & 1
    }
}

/// Standard symplectic pairing on `F_2^6` (6-bit vectors `(x0,x1,x2,y0,y1,y2)`).
#[inline(always)]
pub const fn symp_dot6(u: u8, v: u8) -> u8 {
    let xu = u & 7;
    let yu = (u >> 3) & 7;
    let xv = v & 7;
    let yv = (v >> 3) & 7;
    (((xu & yv).count_ones() + (yu & xv).count_ones()) & 1) as u8
}

/// Self-adjoint `phi_7` action `diag(A_alpha^T, A_alpha) mod 2` on `F_2^6`.
#[inline(always)]
pub const fn apply_phi7_f2_6(v: u8) -> u8 {
    let x0 = v & 1;
    let x1 = (v >> 1) & 1;
    let x2 = (v >> 2) & 1;
    let y0 = (v >> 3) & 1;
    let y1 = (v >> 4) & 1;
    let y2 = (v >> 5) & 1;
    // A_alpha mod 2 = [[0,0,1],[1,0,0],[0,1,1]], A_alpha^T mod 2 = [[0,1,0],[0,0,1],[1,0,1]]
    let nx0 = x1;
    let nx1 = x2;
    let nx2 = x0 ^ x2;
    let ny0 = y2;
    let ny1 = y0;
    let ny2 = y1 ^ y2;
    nx0 | (nx1 << 1) | (nx2 << 2) | (ny0 << 3) | (ny1 << 4) | (ny2 << 5)
}

/// Canonical RREF basis (3 rows as 6-bit integers) of a 3D subspace of `F_2^6`.
pub fn rref_subspace3(mut rows: [u8; 3]) -> Option<[u8; 3]> {
    let mut r = 0usize;
    for col in 0..6 {
        let bit = 1u8 << col;
        let Some(piv) = (r..3).find(|&i| (rows[i] & bit) != 0) else {
            continue;
        };
        rows.swap(r, piv);
        for i in 0..3 {
            if i != r && (rows[i] & bit) != 0 {
                rows[i] ^= rows[r];
            }
        }
        r += 1;
        if r == 3 {
            break;
        }
    }
    if r == 3 { Some(rows) } else { None }
}

/// Enumerate all `135` maximal isotropic `(2,2,2)`-subgroups of `(F_2^6, omega_std)`.
pub fn enumerate_135_maximal_isotropic() -> Vec<[u8; 3]> {
    let mut subs: Vec<[u8; 3]> = Vec::with_capacity(135);
    for v1 in 1..64u8 {
        for v2 in (v1 + 1)..64u8 {
            if symp_dot6(v1, v2) != 0 {
                continue;
            }
            for v3 in (v2 + 1)..64u8 {
                if symp_dot6(v1, v3) != 0 || symp_dot6(v2, v3) != 0 {
                    continue;
                }
                if let Some(canon) = rref_subspace3([v1, v2, v3]) {
                    if !subs.contains(&canon) {
                        subs.push(canon);
                    }
                }
            }
        }
    }
    subs.sort_unstable();
    subs
}

/// Return true iff a 3D subspace (given by its 3 basis vectors) is `phi_7`-stable.
pub fn is_phi7_stable_subspace(basis: [u8; 3]) -> bool {
    let elems: [u8; 8] = [
        0,
        basis[0],
        basis[1],
        basis[0] ^ basis[1],
        basis[2],
        basis[0] ^ basis[2],
        basis[1] ^ basis[2],
        basis[0] ^ basis[1] ^ basis[2],
    ];
    basis.iter().all(|&b| {
        let img = apply_phi7_f2_6(b);
        elems.contains(&img)
    })
}

/// Result of the `135 -> 9` symplectic collapse and `36` even vs `28` odd theta bijection.
#[derive(Clone, Debug)]
pub struct SymplecticCollapse135To9 {
    /// Total maximal isotropic `(2,2,2)`-subgroups of `(F_2^6, omega)` (always `135`).
    pub total_isotropic: usize,
    /// Exact `9 = |P^1(F_8)|` `phi_7`-stable maximal isotropic kernels (RREF bases).
    pub phi7_stable_kernels: Vec<[u8; 3]>,
    /// Number of distinct nonzero vectors covered by the `9` kernels (`9 * 7 = 63`).
    pub nonzero_partition_size: usize,
    /// Even theta characteristics (`36`) mapped to their unique vanishing line pair `(i, j)` in `0..9`.
    pub even_theta_line_pairs: Vec<(u8, (usize, usize))>,
    /// Odd theta characteristics (`28`, each vanishing on `0` `F_8`-lines).
    pub odd_theta_chars: Vec<u8>,
}

/// Compute the complete `135 -> 9` symplectic collapse and `Theta_even <-> C(P^1(F_8), 2)` map.
pub fn compute_symplectic_135_to_9() -> SymplecticCollapse135To9 {
    let all135 = enumerate_135_maximal_isotropic();
    let phi7_stable: Vec<[u8; 3]> =
        all135.iter().copied().filter(|&b| is_phi7_stable_subspace(b)).collect();

    let mut covered = [false; 64];
    let mut nonzero_cnt = 0usize;
    let mut lines_elems: Vec<[u8; 8]> = Vec::with_capacity(phi7_stable.len());
    for &b in &phi7_stable {
        let elems = [
            0,
            b[0],
            b[1],
            b[0] ^ b[1],
            b[2],
            b[0] ^ b[2],
            b[1] ^ b[2],
            b[0] ^ b[1] ^ b[2],
        ];
        for &e in &elems[1..] {
            if !covered[e as usize] {
                covered[e as usize] = true;
                nonzero_cnt += 1;
            }
        }
        lines_elems.push(elems);
    }

    // Standard quadratic forms q_w(v) = (x_v . y_v) + omega(w, v) mod 2 for w in F_2^6
    let mut even_pairs = Vec::with_capacity(36);
    let mut odd_chars = Vec::with_capacity(28);
    for w in 0..64u8 {
        let mut van_lines = Vec::new();
        for (li, elems) in lines_elems.iter().enumerate() {
            let vanishes = elems.iter().all(|&v| {
                let xv = v & 7;
                let yv = (v >> 3) & 7;
                let q0 = ((xv & yv).count_ones() & 1) as u8;
                (q0 ^ symp_dot6(w, v)) == 0
            });
            if vanishes {
                van_lines.push(li);
            }
        }
        if van_lines.len() == 2 {
            even_pairs.push((w, (van_lines[0], van_lines[1])));
        } else {
            debug_assert!(van_lines.is_empty());
            odd_chars.push(w);
        }
    }

    SymplecticCollapse135To9 {
        total_isotropic: all135.len(),
        phi7_stable_kernels: phi7_stable,
        nonzero_partition_size: nonzero_cnt,
        even_theta_line_pairs: even_pairs,
        odd_theta_chars: odd_chars,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_o7_ring_galois_and_units() {
        // alpha^3 + alpha^2 - 2*alpha - 1 = 0
        let a = O7::ALPHA;
        let poly = a.pow(3).add(a.sqr()).sub(a.scale(2)).sub(O7::ONE);
        assert_eq!(poly, O7::ZERO);

        // Galois order 3, trace, norm, adjoint
        let x = O7::new(3, -5, 2);
        let y = O7::new(-7, 4, 1);
        assert_eq!(x.galois().galois().galois(), x);
        assert_eq!(x.add(x.galois()).add(x.galois2()), O7::from_int(x.trace()));
        assert_eq!(x.mul(x.adj()), O7::from_int(x.norm()));
        assert_eq!(x.mul(y).norm(), x.norm() * y.norm());
        assert_eq!(x.galois().mul(y.galois()), x.mul(y).galois());

        // Fundamental units and totally positive squares
        assert_eq!(O7::UNIT1.mul(O7::UNIT1_INV), O7::ONE);
        assert_eq!(O7::UNIT2.mul(O7::UNIT2_INV), O7::ONE);
        assert_eq!(O7::UNIT1.sqr(), O7::EPS1);
        assert_eq!(O7::UNIT2.sqr(), O7::EPS2);
        assert!(O7::EPS1.is_totally_positive());
        assert!(O7::EPS2.is_totally_positive());
        assert!(O7::DELTA7.is_totally_positive());
        assert_eq!(O7::DELTA7.norm(), 49);
        assert!(O7::PI7.is_totally_positive());
        assert_eq!(O7::PI7.norm(), 7);
    }

    #[test]
    fn test_cholesky_gram_and_phi7_orth() {
        assert_eq!(mat3_mul(mat3_transpose(U_CHOL), U_CHOL), G_GRAM);
        assert_eq!(mat3_mul(U_CHOL, U_CHOL_INV), [[1, 0, 0], [0, 1, 0], [0, 0, 1]]);
        assert_eq!(mat3_mul(mat3_mul(U_CHOL, A_ALPHA), U_CHOL_INV), PHI7_ORTH);
        assert_eq!(mat3_transpose(PHI7_ORTH), PHI7_ORTH);

        // Phi_7^orth satisfies x^3 + x^2 - 2x - I = 0
        let p2 = mat3_mul(PHI7_ORTH, PHI7_ORTH);
        let p3 = mat3_mul(p2, PHI7_ORTH);
        for r in 0..3 {
            for c in 0..3 {
                let id = if r == c { 1 } else { 0 };
                assert_eq!(p3[r][c] + p2[r][c] - 2 * PHI7_ORTH[r][c] - id, 0);
            }
        }

        // U_gal^3 = I and U_gal^T G U_gal = G
        assert_eq!(mat3_mul(mat3_mul(U_GAL, U_GAL), U_GAL), [[1, 0, 0], [0, 1, 0], [0, 0, 1]]);
        assert_eq!(mat3_mul(mat3_mul(mat3_transpose(U_GAL), G_GRAM), U_GAL), G_GRAM);
    }

    #[test]
    fn test_norm_euclidean_division_and_gcd() {
        let samples = [
            (O7::new(137, -89, 53), O7::new(11, -4, 7)),
            (O7::new(-251, 149, -73), O7::new(5, 8, -3)),
            (O7::new(1023, 511, -257), O7::new(19, -13, 17)),
            (O7::new(7, 3, -2), O7::PI7),
        ];
        for (a, b) in samples {
            let (q, r, q0_n, q0_d) = a.div_rem_certified(b);
            assert_eq!(q.mul(b).add(r), a);
            assert!(4 * q0_n <= 3 * q0_d, "Q_0 bound 3/4 violated!");
            assert!(8 * r.norm().abs() <= 7 * b.norm().abs());
            let (g, x, y) = O7::xgcd(a, b);
            assert_eq!(a.mul(x).add(b.mul(y)), g);
            assert_eq!(a.div_rem(g).1, O7::ZERO);
            assert_eq!(b.div_rem(g).1, O7::ZERO);
        }
    }

    #[test]
    fn test_f8_and_symplectic_135_to_9() {
        // F_8 field axioms and order-7 multiplicative group
        let mut cur = F8::ONE;
        for k in 1..=7 {
            cur = cur.mul(F8::ALPHA);
            if k < 7 {
                assert_ne!(cur, F8::ONE);
            }
        }
        assert_eq!(cur, F8::ONE);
        for x in 1..8u8 {
            let e = F8(x);
            let inv = e.inv().unwrap();
            assert_eq!(e.mul(inv), F8::ONE);
        }
        // Homomorphism O_7^+ -> F_8
        let u = O7::new(5, -3, 7);
        let v = O7::new(-2, 9, 4);
        assert_eq!(u.mul(v).to_f8(), u.to_f8().mul(v.to_f8()));

        // Exact 135 -> 9 collapse and 36/28 bijection
        let col = compute_symplectic_135_to_9();
        assert_eq!(col.total_isotropic, 135);
        assert_eq!(col.phi7_stable_kernels.len(), 9);
        assert_eq!(col.nonzero_partition_size, 63);
        assert_eq!(col.even_theta_line_pairs.len(), 36);
        assert_eq!(col.odd_theta_chars.len(), 28);
        // All 36 pairs are distinct unordered pairs in C(9, 2)
        let mut seen = [[false; 9]; 9];
        for &(_, (i, j)) in &col.even_theta_line_pairs {
            assert!(i < j && j < 9);
            assert!(!seen[i][j]);
            seen[i][j] = true;
        }
    }
}
