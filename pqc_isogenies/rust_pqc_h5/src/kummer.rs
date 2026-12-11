use crate::fp128::{Fp, Signed128, U256};

pub type KPoint = [Fp; 4];

#[inline(always)]
pub fn hadamard(p: KPoint) -> KPoint {
    let t1 = p[0].add(p[1]);
    let t2 = p[0].sub(p[1]);
    let t3 = p[2].add(p[3]);
    let t4 = p[2].sub(p[3]);
    [t1.add(t3), t1.sub(t3), t2.add(t4), t2.sub(t4)]
}

#[inline(always)]
pub fn mat_vec(m: &[[Fp; 4]; 4], v: KPoint) -> KPoint {
    let mut out = [Fp::ZERO; 4];
    for i in 0..4 {
        out[i] = m[i][0]
            .mul(v[0])
            .add(m[i][1].mul(v[1]))
            .add(m[i][2].mul(v[2]))
            .add(m[i][3].mul(v[3]));
    }
    out
}

/// Normalize projective point so first nonzero coordinate is 1 (for equality checks).
pub fn proj_norm(p: KPoint) -> KPoint {
    for i in 0..4 {
        if !p[i].is_zero() {
            let inv = p[i].inv();
            return [p[0].mul(inv), p[1].mul(inv), p[2].mul(inv), p[3].mul(inv)];
        }
    }
    panic!("Zero projective point");
}

/// Normalized inverse coordinates `[1, x0/x1, x0/x2, x0/x3]` (pre-scaled for 3M DADD!).
#[derive(Copy, Clone, Debug)]
pub struct NormInv4 {
    pub y: Fp, // x0 / x1
    pub z: Fp, // x0 / x2
    pub t: Fp, // x0 / x3
}

impl NormInv4 {
    pub fn from_point(p: KPoint) -> Self {
        let invs = Fp::batch_inv(&[p[1], p[2], p[3]]);
        NormInv4 {
            y: p[0].mul(invs[0]),
            z: p[0].mul(invs[1]),
            t: p[0].mul(invs[2]),
        }
    }

    /// Batch-construct 4 NormInv4 tables from 4 points using a SINGLE field inversion!
    /// Cost: 1I + 33M (for 12 elements) + 12M = 1I + 45M total for all 4 basepoints!
    pub fn batch_from_4_points(pts: &[KPoint; 4]) -> [NormInv4; 4] {
        let mut denoms = [Fp::ONE; 12];
        for i in 0..4 {
            denoms[3 * i] = pts[i][1];
            denoms[3 * i + 1] = pts[i][2];
            denoms[3 * i + 2] = pts[i][3];
        }
        let invs = Fp::batch_inv(&denoms);
        let mut out = [NormInv4 { y: Fp::ZERO, z: Fp::ZERO, t: Fp::ZERO }; 4];
        for i in 0..4 {
            out[i] = NormInv4 {
                y: pts[i][0].mul(invs[3 * i]),
                z: pts[i][0].mul(invs[3 * i + 1]),
                t: pts[i][0].mul(invs[3 * i + 2]),
            };
        }
        out
    }

    #[inline(always)]
    pub fn scale(&self, p: KPoint) -> KPoint {
        [p[0], p[1].mul(self.y), p[2].mul(self.z), p[3].mul(self.t)]
    }
}

/// Precomputed curve constants for our exact cubic Row 0 of M(k1, k2, k3, k4).
#[derive(Copy, Clone, Debug)]
pub struct PhiRow0Consts {
    pub c_10a: Fp,
    pub c_m4b: Fp,
    pub c_01_13: Fp,
    pub c_01_22: Fp,
    pub c_phim1: Fp,
    pub c_01_33: Fp,
    pub c_4phip1: Fp,
    pub c_02_11: Fp,
    pub c_02_c: Fp,
    pub c_phip2: Fp,
    pub c_03_11: Fp,
    pub c_03_13: Fp,
    pub c_03_22: Fp,
    pub c_16b: Fp,
    pub c_03_24: Fp,
    pub c_03_33: Fp,
    pub c_03_b22: Fp,
    pub c_03_b23: Fp,
}

impl PhiRow0Consts {
    pub fn new(a: Fp, b: Fp, phi: Fp) -> Self {
        let a2 = a.sqr();
        let ab = a.mul(b);
        let phip1 = phi.add(Fp::ONE);
        let phim1 = phi.sub(Fp::ONE);
        let phip2 = phip1.add(Fp::ONE);
        let phip3 = phip2.add(Fp::ONE);
        let phim2 = phim1.sub(Fp::ONE);
        let two_phip1 = phi.double().add(Fp::ONE); // 2*phi + 1 = sqrt(5)
        let three_phi_m1 = phi.double().add(phi).sub(Fp::ONE); // 3*phi - 1
        let seven_phi_p6 = phi.mul_u64(7).add(Fp::new(6));
        let three_phi_p4 = phi.mul_u64(3).add(Fp::new(4));

        let c_10a = a.mul_u64(10);
        let c_m4b = b.mul4().neg();
        let c_01_13 = a.mul(phip3).mul4().neg();
        let c_01_22 = a.mul(three_phi_m1).double();
        let c_01_33 = phip2.mul4().neg();
        let c_4phip1 = phip1.mul4();
        let c_02_11 = b.mul(phip1).mul4().neg();
        let c_02_c = a.mul(phim2).double().neg();
        let c_03_11 = ab.mul(two_phip1).mul_u64(8);
        let c_03_13 = a2.mul(phip1).mul_u64(5).add(b.mul(phi).double()).mul_u64(8);
        let c_03_22 = a2.mul(phi).mul_u64(5).sub(b.double()).mul_u64(8).neg();
        let c_16b = b.mul_u64(16);
        let c_03_24 = a.mul(phim1).mul_u64(10).neg();
        let c_03_33 = a.mul(seven_phi_p6).mul_u64(8);
        let c_03_b22 = a.mul(three_phi_p4).mul_u64(8).neg();
        let c_03_b23 = a.mul(two_phip1).mul_u64(16).neg();

        PhiRow0Consts {
            c_10a,
            c_m4b,
            c_01_13,
            c_01_22,
            c_phim1: phim1,
            c_01_33,
            c_4phip1,
            c_02_11,
            c_02_c,
            c_phip2: phip2,
            c_03_11,
            c_03_13,
            c_03_22,
            c_16b,
            c_03_24,
            c_03_33,
            c_03_b22,
            c_03_b23,
        }
    }

    /// Evaluate Row 0 of M(k1, k2, k3, k4) on Cassels-Flynn K_{E,T}.
    /// Cost: 12M + 4S + 21M_c + 0I = 37 field muls/sqrs (projective, ZERO inversions!).
    #[inline]
    pub fn eval_proj(&self, k: KPoint) -> KPoint {
        let [k1, k2, k3, k4] = k;
        let s1 = k1.sqr();
        let s2 = k2.sqr();
        let s3 = k3.sqr();
        let s4 = k4.sqr();
        let p13 = k1.mul(k3);
        let p23 = k2.mul(k3);
        let p24 = k2.mul(k4);
        let p34 = k3.mul(k4);

        let t_4pp1_s3 = self.c_4phip1.mul(s3);
        let t_phim1_p24 = self.c_phim1.mul(p24);
        let t_4pp1_p34 = self.c_4phip1.mul(p34);
        let t_phi_p24 = t_phim1_p24.add(p24);

        // M[0][0]
        let m00 = s1
            .mul(k4.add(self.c_10a.mul(k2)))
            .add(k2.mul(p13.sub(s2).sub(p23)).mul4());

        // M[0][1]
        let in01 = self
            .c_m4b
            .mul(s1)
            .add(self.c_01_13.mul(p13))
            .add(self.c_01_22.mul(s2))
            .add(t_phim1_p24)
            .add(self.c_01_33.mul(s3));
        let m01 = k1.mul(in01).add(self.c_4phip1.mul(p23.mul(k2.add(k3))));

        // M[0][2]
        let in02 = self
            .c_02_11
            .mul(s1)
            .add(self.c_02_c.mul(p13.add(s2)))
            .sub(t_phi_p24)
            .sub(t_4pp1_s3);
        let m02 = k2.mul(in02).add(self.c_phip2.mul(k1.mul(p34)));

        // M[0][3]
        let in03_a = self
            .c_03_11
            .mul(s1)
            .add(self.c_03_13.mul(p13))
            .add(self.c_03_22.mul(s2))
            .add(self.c_16b.mul(p23))
            .add(self.c_03_24.mul(p24))
            .add(self.c_03_33.mul(s3))
            .sub(self.c_phim1.mul(s4));
        let in03_b = self
            .c_03_b22
            .mul(s2)
            .add(self.c_03_b23.mul(p23))
            .sub(p24.mul4())
            .add(t_4pp1_s3.mul4())
            .sub(t_4pp1_p34);
        let m03 = k1.mul(in03_a).add(k3.mul(in03_b));

        [m00, m01, m02, m03]
    }
}

pub struct KummerCurve {
    pub a: Fp,
    pub b: Fp,
    pub phi: Fp,
    pub phi_consts: PhiRow0Consts,
    pub phi_inv_consts: PhiRow0Consts,
    pub o_can: KPoint,
    pub inv_o: NormInv4,
    pub inv_dual: NormInv4,
    pub t_mat: [[Fp; 4]; 4],
    pub t_inv: [[Fp; 4]; 4],
}

impl KummerCurve {
    pub fn new(
        a: Fp,
        b: Fp,
        phi: Fp,
        o_can: KPoint,
        dual_sq: KPoint,
        t_mat: [[Fp; 4]; 4],
        t_inv: [[Fp; 4]; 4],
    ) -> Self {
        let phi_bar = phi.neg().sub(Fp::ONE); // -1 - phi = sigma(phi)
        KummerCurve {
            a,
            b,
            phi,
            phi_consts: PhiRow0Consts::new(a, b, phi),
            phi_inv_consts: PhiRow0Consts::new(a, b, phi_bar),
            o_can,
            inv_o: NormInv4::from_point(o_can),
            inv_dual: NormInv4::from_point(dual_sq),
            t_mat,
            t_inv,
        }
    }

    /// Verify that a Cassels-Flynn point k = (k1:k2:k3:k4) lies on K_{E,T}: K2*k4^2 + K1*k4 + K0 = 0.
    pub fn on_kummer_cf(&self, k: KPoint) -> bool {
        let [k1, k2, k3, k4] = k;
        let f6 = Fp::ONE;
        let f5 = Fp::from_i64(-4);
        let f3 = self.a.mul_u64(10);
        let f1 = self.b.mul4().neg();
        let f0 = self.a.sqr().mul_u64(5).sub(self.b.mul4());

        let k1_2 = k1.sqr();
        let k2_2 = k2.sqr();
        let k3_2 = k3.sqr();
        let k1_3 = k1_2.mul(k1);
        let k2_3 = k2_2.mul(k2);
        let k3_3 = k3_2.mul(k3);
        let k1_4 = k1_2.sqr();
        let k2_4 = k2_2.sqr();
        let k3_4 = k3_2.sqr();

        let k2_coeff = k2_2.sub(k1.mul(k3).mul4());
        let k1_coeff = f0
            .double()
            .mul(k1_3)
            .add(f1.mul(k1_2).mul(k2))
            .add(f3.mul(k1).mul(k2).mul(k3))
            .add(f5.mul(k2).mul(k3_2))
            .add(f6.double().mul(k3_3))
            .double()
            .neg();

        // K0 specialized to f2 = 0, f4 = 0:
        let k0_coeff = f1.sqr().mul(k1_4)
            .sub(f0.mul(f3).mul4().mul(k1_3).mul(k2))
            .sub(f1.mul(f3).double().mul(k1_3).mul(k3))
            .add(f0.mul(f5).mul4().mul(k1_2).mul(k2).mul(k3))
            .add(f3.sqr().add(f1.mul(f5).double()).sub(f0.mul(f6).mul4()).mul(k1_2).mul(k3_2))
            .sub(f0.mul(f5).mul4().mul(k1).mul(k2_3))
            .add(f0.mul(f6).mul_u64(8).sub(f1.mul(f5).mul4()).mul(k1).mul(k2_2).mul(k3))
            .add(f1.mul(f6).mul4().mul(k1).mul(k2).mul(k3_2))
            .sub(f3.mul(f5).double().mul(k1).mul(k3_3))
            .sub(f0.mul(f6).mul4().mul(k2_4))
            .sub(f1.mul(f6).mul4().mul(k2_3).mul(k3))
            .sub(f3.mul(f6).mul4().mul(k2).mul(k3_3))
            .add(f5.sqr().mul(k3_4));

        k2_coeff.mul(k4.sqr()).add(k1_coeff.mul(k4)).add(k0_coeff).is_zero()
    }

    #[inline(always)]
    pub fn cf_to_can(&self, k: KPoint) -> KPoint {
        mat_vec(&self.t_mat, k)
    }

    #[inline(always)]
    pub fn can_to_cf(&self, p: KPoint) -> KPoint {
        mat_vec(&self.t_inv, p)
    }

    /// Direct cubic phi(k) on Cassels-Flynn K_{E,T}.
    #[inline]
    pub fn phi_cf(&self, k: KPoint) -> KPoint {
        self.phi_consts.eval_proj(k)
    }

    /// Direct cubic phi^{-1}(k) = (phi + 1)(k) on Cassels-Flynn K_{E,T}.
    #[inline]
    pub fn phi_inv_cf(&self, k: KPoint) -> KPoint {
        self.phi_inv_consts.eval_proj(k)
    }

    /// Compute BOTH Q = phi(k) AND P+Q = phi^{-1}(k) simultaneously sharing squares, cross-products, and M00!
    /// Cost: 16M + 4S + 41M_c = 61 ops (instead of 74)!
    #[inline]
    pub fn phi_and_inv_cf(&self, k: KPoint) -> (KPoint, KPoint) {
        let [k1, k2, k3, k4] = k;
        let s1 = k1.sqr();
        let s2 = k2.sqr();
        let s3 = k3.sqr();
        let s4 = k4.sqr();
        let p13 = k1.mul(k3);
        let p23 = k2.mul(k3);
        let p24 = k2.mul(k4);
        let p34 = k3.mul(k4);

        let p23_k23 = p23.mul(k2.add(k3));
        let k1_p34 = k1.mul(p34);
        let p13_s2 = p13.add(s2);
        let p24_4 = p24.mul4();

        // M[0][0] is IDENTICAL for phi and phi^{-1}!
        let m00 = s1
            .mul(k4.add(self.phi_consts.c_10a.mul(k2)))
            .add(k2.mul(p13.sub(s2).sub(p23)).mul4());

        let eval_rest = |c: &PhiRow0Consts| -> KPoint {
            let t_4pp1_s3 = c.c_4phip1.mul(s3);
            let t_phim1_p24 = c.c_phim1.mul(p24);
            let t_4pp1_p34 = c.c_4phip1.mul(p34);
            let t_phi_p24 = t_phim1_p24.add(p24);

            let in01 = c.c_m4b.mul(s1)
                .add(c.c_01_13.mul(p13))
                .add(c.c_01_22.mul(s2))
                .add(t_phim1_p24)
                .add(c.c_01_33.mul(s3));
            let m01 = k1.mul(in01).add(c.c_4phip1.mul(p23_k23));

            let in02 = c.c_02_11.mul(s1)
                .add(c.c_02_c.mul(p13_s2))
                .sub(t_phi_p24)
                .sub(t_4pp1_s3);
            let m02 = k2.mul(in02).add(c.c_phip2.mul(k1_p34));

            let in03_a = c.c_03_11.mul(s1)
                .add(c.c_03_13.mul(p13))
                .add(c.c_03_22.mul(s2))
                .add(c.c_16b.mul(p23))
                .add(c.c_03_24.mul(p24))
                .add(c.c_03_33.mul(s3))
                .sub(c.c_phim1.mul(s4));
            let in03_b = c.c_03_b22.mul(s2)
                .add(c.c_03_b23.mul(p23))
                .sub(p24_4)
                .add(t_4pp1_s3.mul4())
                .sub(t_4pp1_p34);
            let m03 = k1.mul(in03_a).add(k3.mul(in03_b));
            [m00, m01, m02, m03]
        };

        (eval_rest(&self.phi_consts), eval_rest(&self.phi_inv_consts))
    }

    /// Direct phi on K_can: P -> T^{-1} P -> phi_cf -> T (...)
    #[inline]
    pub fn phi_can(&self, p: KPoint) -> KPoint {
        self.cf_to_can(self.phi_cf(self.can_to_cf(p)))
    }

    #[inline]
    pub fn phi_inv_can(&self, p: KPoint) -> KPoint {
        self.cf_to_can(self.phi_inv_cf(self.can_to_cf(p)))
    }

    /// Fast Canonical Kummer Doubling: 8S + 6M_c = 14 ops!
    #[inline(always)]
    pub fn dbl(&self, p: KPoint) -> KPoint {
        let p2 = [p[0].sqr(), p[1].sqr(), p[2].sqr(), p[3].sqr()];
        let u = hadamard(p2);
        let u2 = [u[0].sqr(), u[1].sqr(), u[2].sqr(), u[3].sqr()];
        let v = self.inv_dual.scale(u2);
        let w = hadamard(v);
        self.inv_o.scale(w)
    }

    /// Fast Canonical Kummer Differential Addition (with pre-normalized difference `diff_inv`):
    /// Cost: 7M + 8S + 3M_c = 18 ops standalone (or 7M + 4S = 11 ops incremental when u_p, v_p are shared!).
    #[inline(always)]
    pub fn dadd(&self, p: KPoint, q: KPoint, diff_inv: &NormInv4) -> KPoint {
        let u_p = hadamard([p[0].sqr(), p[1].sqr(), p[2].sqr(), p[3].sqr()]);
        let u_q = hadamard([q[0].sqr(), q[1].sqr(), q[2].sqr(), q[3].sqr()]);
        let v_p = self.inv_dual.scale(u_p);
        let prod = [
            v_p[0].mul(u_q[0]),
            v_p[1].mul(u_q[1]),
            v_p[2].mul(u_q[2]),
            v_p[3].mul(u_q[3]),
        ];
        diff_inv.scale(hadamard(prod))
    }

    /// Combined 1D Montgomery Ladder Step: (R0, R1) -> (2*R0, R0+R1) with known diff R1 - R0 = P!
    /// Cost: 11M + 8S + 6M_c = 25 ops/bit!
    #[inline(always)]
    pub fn dbladd_1d(&self, r0: KPoint, r1: KPoint, p_inv: &NormInv4) -> (KPoint, KPoint) {
        let u0 = hadamard([r0[0].sqr(), r0[1].sqr(), r0[2].sqr(), r0[3].sqr()]);
        let u1 = hadamard([r1[0].sqr(), r1[1].sqr(), r1[2].sqr(), r1[3].sqr()]);
        let v0 = self.inv_dual.scale(u0); // 3 M_c (SHARED between DBL and DADD!)

        let dbl_prod = [
            v0[0].mul(u0[0]),
            v0[1].mul(u0[1]),
            v0[2].mul(u0[2]),
            v0[3].mul(u0[3]),
        ];
        let add_prod = [
            v0[0].mul(u1[0]),
            v0[1].mul(u1[1]),
            v0[2].mul(u1[2]),
            v0[3].mul(u1[3]),
        ];
        (
            self.inv_o.scale(hadamard(dbl_prod)),
            p_inv.scale(hadamard(add_prod)),
        )
    }

    /// Plain 1D Montgomery Ladder for [k]P on K_can (variable-base, arbitrary bit-length `nbits`).
    pub fn ladder_1d(&self, p: KPoint, k: U256, nbits: usize) -> KPoint {
        if k == U256::ZERO {
            return self.o_can;
        }
        let p_inv = NormInv4::from_point(p);
        self.ladder_1d_precomp(p, &p_inv, k, nbits)
    }

    /// Plain 1D Montgomery Ladder with pre-normalized basepoint `p_inv` (fixed-base).
    pub fn ladder_1d_precomp(&self, p: KPoint, p_inv: &NormInv4, k: U256, nbits: usize) -> KPoint {
        let mut r0 = self.o_can;
        let mut r1 = p;
        for idx in (0..nbits).rev() {
            if k.bit(idx) == 0 {
                let (d, a) = self.dbladd_1d(r0, r1, p_inv);
                r0 = d;
                r1 = a;
            } else {
                let (d, a) = self.dbladd_1d(r1, r0, p_inv);
                r0 = a;
                r1 = d;
            }
        }
        r0
    }

    /// Precompute the 4 basepoints (P, Q=phi(P), P+Q=phi^{-1}(P), P-Q=phi^2(P)) on K_can
    /// and their normalized inverse tables in 1 batch inversion!
    /// ZERO Jacobian lifts, ZERO square roots!
    pub fn glv_2d_prepare(&self, p_can: KPoint) -> ([KPoint; 4], [NormInv4; 4]) {
        let k_p = self.can_to_cf(p_can);
        let (k_q, k_ppq) = self.phi_and_inv_cf(k_p);
        let k_pmq = self.phi_cf(k_q); // phi^2(P) = (1 - phi)(P) = P - Q!

        let q_can = self.cf_to_can(k_q);
        let ppq_can = self.cf_to_can(k_ppq);
        let pmq_can = self.cf_to_can(k_pmq);

        let pts = [p_can, q_can, ppq_can, pmq_can];
        let invs = NormInv4::batch_from_4_points(&pts);
        (pts, invs)
    }

    /// 2D GLV differential addition ladder for [k0]P + [k1]phi(P) using our verified 4-state automaton!
    /// `pts = [P, Q, P+Q, P-Q]`, `invs = NormInv4 for [P, Q, P+Q, P-Q]`.
    pub fn glv_2d_with_table(
        &self,
        pts: &[KPoint; 4],
        invs: &[NormInv4; 4],
        k0: Signed128,
        k1: Signed128,
        nbits: usize,
    ) -> KPoint {
        let a = k0.mag;
        let b = k1.mag;
        if a == 0 && b == 0 {
            return self.o_can;
        }
        // If signs of k0 and k1 differ, replace Q with -Q -> swaps (P+Q) <-> (P-Q)!
        let swap_signs = k0.neg ^ k1.neg;
        let (ppq_pt, inv_table): (KPoint, [NormInv4; 4]) = if swap_signs {
            (pts[3], [invs[0], invs[1], invs[3], invs[2]])
        } else {
            (pts[2], *invs)
        };

        // Backwards greedy state selection (128 bytes on stack, < 60 ns!):
        // States: 0=A{(0,0),(1,0),(0,1)}, 1=B{(0,0),(1,0),(1,1)}, 2=C{(0,0),(0,1),(1,1)}, 3=D{(1,0),(0,1),(1,1)}
        // State s stays valid for all bit-pairs EXCEPT its forbidden pair:
        //   0(A) forbids (1,1)=3,  1(B) forbids (0,1)=2,  2(C) forbids (1,0)=1,  3(D) forbids (0,0)=0!
        // Notice: forbidden(s) == 3 - s  (where bit_code = (ai << 1) | bi? Wait: (0,0)=0, (1,0)=1, (0,1)=2, (1,1)=3!)
        // Check:
        //   code(0,0) = 0 -> free state is 0 (A), forbidden by state 3 (D) = 3 - 0!
        //   code(1,0) = 1 -> free state is 1 (B), forbidden by state 2 (C) = 3 - 1!
        //   code(0,1) = 2 -> free state is 2 (C), forbidden by state 1 (B) = 3 - 2!
        //   code(1,1) = 3 -> free state is 3 (D), forbidden by state 0 (A) = 3 - 3!
        // OH!! WHAT A SYMMETRY!! `bit_code = ai | (bi << 1)` has `free_state == bit_code` and `forbidden_by == 3 - bit_code`!!
        let mut states = [0u8; 130];
        let mut bit_codes = [0u8; 130];
        for idx in 0..nbits {
            let shift = nbits - 1 - idx;
            let ai = ((a >> shift) & 1) as u8;
            let bi = ((b >> shift) & 1) as u8;
            bit_codes[idx] = ai | (bi << 1);
        }
        states[nbits] = 0; // end in state 0 (A) so R[0] == (a, b)!
        for idx in (0..nbits).rev() {
            let bc = bit_codes[idx];
            let sn = states[idx + 1];
            if sn != (3 - bc) {
                states[idx] = sn;
            } else {
                states[idx] = bc;
            }
        }

        // Initialize R[0..3] for states[0] from {O, P, Q, P+/-Q}:
        let mut r: [KPoint; 3] = match states[0] {
            0 => [self.o_can, pts[0], pts[1]],       // (0,0), (1,0), (0,1)
            1 => [self.o_can, pts[0], ppq_pt],       // (0,0), (1,0), (1,1)
            2 => [self.o_can, pts[1], ppq_pt],       // (0,0), (0,1), (1,1)
            3 => [pts[0], pts[1], ppq_pt],           // (1,0), (0,1), (1,1)
            _ => unreachable!(),
        };

        // Main 128-bit 2D ladder loop!
        for idx in 0..nbits {
            let s = states[idx];
            let bc = bit_codes[idx];
            let sn = states[idx + 1];

            // Compute u[0..3] = H(R[i]^2) -> 12S!
            let u0 = hadamard([r[0][0].sqr(), r[0][1].sqr(), r[0][2].sqr(), r[0][3].sqr()]);
            let u1 = hadamard([r[1][0].sqr(), r[1][1].sqr(), r[1][2].sqr(), r[1][3].sqr()]);
            let u2 = hadamard([r[2][0].sqr(), r[2][1].sqr(), r[2][2].sqr(), r[2][3].sqr()]);
            let u = [u0, u1, u2];

            if s == sn {
                // Fast STAY transition (75% of steps): 1 shared base -> 36 ops (18M + 12S + 6M_c)!
                let (base, ops): (usize, [(usize, i8); 3]) = match (s, bc) {
                    (0, 0) => (0, [(0, -1), (1, 0), (2, 1)]),
                    (0, 1) => (1, [(0, 0), (1, -1), (2, 3)]),
                    (0, 2) => (2, [(0, 1), (1, 3), (2, -1)]),
                    (1, 0) => (0, [(0, -1), (1, 0), (2, 2)]),
                    (1, 1) => (1, [(0, 0), (1, -1), (2, 1)]),
                    (1, 3) => (2, [(0, 2), (1, 1), (2, -1)]),
                    (2, 0) => (0, [(0, -1), (1, 1), (2, 2)]),
                    (2, 2) => (1, [(0, 1), (1, -1), (2, 0)]),
                    (2, 3) => (2, [(0, 2), (1, 0), (2, -1)]),
                    (3, 1) => (0, [(0, -1), (1, 3), (2, 1)]),
                    (3, 2) => (1, [(0, 3), (1, -1), (2, 0)]),
                    (3, 3) => (2, [(0, 1), (1, 0), (2, -1)]),
                    _ => unreachable!(),
                };
                let vb = self.inv_dual.scale(u[base]); // 3 M_c SHARED by all 3 outputs!
                let mut next_r = [[Fp::ZERO; 4]; 3];
                for out_i in 0..3 {
                    let (other, dc) = ops[out_i];
                    let uo = u[other];
                    let prod = [
                        vb[0].mul(uo[0]),
                        vb[1].mul(uo[1]),
                        vb[2].mul(uo[2]),
                        vb[3].mul(uo[3]),
                    ];
                    let w = hadamard(prod);
                    next_r[out_i] = if dc < 0 {
                        self.inv_o.scale(w)
                    } else {
                        inv_table[dc as usize].scale(w)
                    };
                }
                r = next_r;
            } else {
                // State-switch transition (25% of steps): always from free state s == bc to sn != s -> 39 ops!
                let ops: [(usize, usize, i8); 3] = match (s, sn) {
                    (0, 1) => [(0, 0, -1), (0, 1, 0), (1, 2, 3)],
                    (0, 2) => [(0, 0, -1), (0, 2, 1), (1, 2, 3)],
                    (0, 3) => [(0, 1, 0), (0, 2, 1), (1, 2, 3)],
                    (1, 0) => [(0, 1, 0), (1, 1, -1), (0, 2, 2)],
                    (1, 2) => [(0, 1, 0), (0, 2, 2), (1, 2, 1)],
                    (1, 3) => [(1, 1, -1), (0, 2, 2), (1, 2, 1)],
                    (2, 0) => [(0, 1, 1), (0, 2, 2), (1, 1, -1)],
                    (2, 1) => [(0, 1, 1), (0, 2, 2), (1, 2, 0)],
                    (2, 3) => [(0, 2, 2), (1, 1, -1), (1, 2, 0)],
                    (3, 0) => [(0, 1, 3), (0, 2, 1), (1, 2, 0)],
                    (3, 1) => [(0, 1, 3), (0, 2, 1), (2, 2, -1)],
                    (3, 2) => [(0, 1, 3), (1, 2, 0), (2, 2, -1)],
                    _ => unreachable!(),
                };
                // Compute v0 = inv_dual * u[0] and v1 = inv_dual * u[1] (or u[2] if needed):
                // Notice every pair (i, j) has i in {0, 1} EXCEPT (2, 2) in (3,1) and (3,2)!
                let v0 = self.inv_dual.scale(u[0]);
                let v_extra_idx = if s == 3 && (sn == 1 || sn == 2) { 2 } else { 1 };
                let v_extra = self.inv_dual.scale(u[v_extra_idx]);
                let mut next_r = [[Fp::ZERO; 4]; 3];
                for out_i in 0..3 {
                    let (i, j, dc) = ops[out_i];
                    let (va, ub) = if i == 0 {
                        (v0, u[j])
                    } else if i == v_extra_idx {
                        (v_extra, u[j])
                    } else {
                        // j == v_extra_idx
                        (v_extra, u[i])
                    };
                    let prod = [
                        va[0].mul(ub[0]),
                        va[1].mul(ub[1]),
                        va[2].mul(ub[2]),
                        va[3].mul(ub[3]),
                    ];
                    let w = hadamard(prod);
                    next_r[out_i] = if dc < 0 {
                        self.inv_o.scale(w)
                    } else {
                        inv_table[dc as usize].scale(w)
                    };
                }
                r = next_r;
            }
        }
        r[0]
    }

    /// Full variable-base 2D GLV scalar multiplication [k0]P + [k1]phi(P) from a single input point P on K_can!
    pub fn glv_2d(&self, p_can: KPoint, k0: Signed128, k1: Signed128, nbits: usize) -> KPoint {
        let (pts, invs) = self.glv_2d_prepare(p_can);
        self.glv_2d_with_table(&pts, &invs, k0, k1, nbits)
    }
}
