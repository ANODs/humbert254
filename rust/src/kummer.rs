#![allow(clippy::needless_range_loop)]

use crate::fp127::{
    ct_cswap_point, ct_select3, ct_select_point, hadamard4, mul4, sqr4, Fp127, KPoint,
};
use crate::scalar::{GlvBasis, Signed128, U256};

#[inline(always)]
pub fn mat_vec<const C: u64>(m: &[[Fp127<C>; 4]; 4], v: KPoint<C>) -> KPoint<C> {
    let mut out = [Fp127::ZERO; 4];
    for i in 0..4 {
        out[i] = m[i][0]
            .mul(v[0])
            .add(m[i][1].mul(v[1]))
            .add(m[i][2].mul(v[2]))
            .add(m[i][3].mul(v[3]));
    }
    out
}

/// Normalize projective point so first nonzero coordinate is 1 (public utility / testing).
pub fn proj_norm<const C: u64>(p: KPoint<C>) -> KPoint<C> {
    for i in 0..4 {
        if !p[i].is_zero() {
            let inv = p[i].inv();
            return [p[0].mul(inv), p[1].mul(inv), p[2].mul(inv), p[3].mul(inv)];
        }
    }
    [Fp127::ZERO; 4]
}

/// Projective equality check in constant time (checks all 6 cross-products p[i]*q[j] == p[j]*q[i]).
pub fn proj_eq<const C: u64>(p: KPoint<C>, q: KPoint<C>) -> bool {
    let mut diff = 0u128;
    for i in 0..4 {
        for j in (i + 1)..4 {
            let a = p[i].mul(q[j]).canonicalize().0;
            let b = p[j].mul(q[i]).canonicalize().0;
            diff |= a ^ b;
        }
    }
    diff == 0
}

/// Normalized inverse coordinates `[1, x0/x1, x0/x2, x0/x3]` (for 3M DADD scaling).
#[derive(Copy, Clone, Debug, Default)]
pub struct NormInv4<const C: u64> {
    pub y: Fp127<C>, // x0 / x1
    pub z: Fp127<C>, // x0 / x2
    pub t: Fp127<C>, // x0 / x3
}

impl<const C: u64> NormInv4<C> {
    pub fn from_point(p: KPoint<C>) -> Self {
        let invs = Fp127::batch_inv(&[p[1], p[2], p[3]]);
        Self {
            y: p[0].mul(invs[0]),
            z: p[0].mul(invs[1]),
            t: p[0].mul(invs[2]),
        }
    }

    /// Batch-construct 4 NormInv4 tables from 4 points using a SINGLE field inversion (1I + 45M).
    pub fn batch_from_4_points(pts: &[KPoint<C>; 4]) -> [Self; 4] {
        let mut denoms = [Fp127::ONE; 12];
        for i in 0..4 {
            denoms[3 * i] = pts[i][1];
            denoms[3 * i + 1] = pts[i][2];
            denoms[3 * i + 2] = pts[i][3];
        }
        let invs = Fp127::batch_inv(&denoms);
        let mut out = [Self::default(); 4];
        for i in 0..4 {
            out[i] = Self {
                y: pts[i][0].mul(invs[3 * i]),
                z: pts[i][0].mul(invs[3 * i + 1]),
                t: pts[i][0].mul(invs[3 * i + 2]),
            };
        }
        out
    }

    #[inline(always)]
    pub fn scale(&self, p: KPoint<C>) -> KPoint<C> {
        [p[0], p[1].mul(self.y), p[2].mul(self.z), p[3].mul(self.t)]
    }

    #[inline(always)]
    pub fn ct_select(a: Self, b: Self, choice: u8) -> Self {
        let mask = ((choice & 1) as u128).wrapping_neg();
        Self {
            y: Fp127((a.y.0 & !mask) | (b.y.0 & mask)),
            z: Fp127((a.z.0 & !mask) | (b.z.0 & mask)),
            t: Fp127((a.t.0 & !mask) | (b.t.0 & mask)),
        }
    }

    /// Constant-time select from 5 NormInv4 entries (inv_o, P, Q, P+Q, P-Q) with zero secret indexing.
    #[inline(always)]
    pub fn ct_select5(tbl: &[Self; 5], idx: u8) -> Self {
        let mut acc = tbl[0];
        for k in 1..5 {
            let eq = ((idx ^ (k as u8)) == 0) as u8;
            acc = Self::ct_select(acc, tbl[k], eq);
        }
        acc
    }
}

/// Precomputed curve constants for our exact minimal degree-3 cubic Row 0 of M(k1, k2, k3, k4).
#[derive(Copy, Clone, Debug)]
pub struct PhiRow0Consts<const C: u64> {
    pub c_10a: Fp127<C>,
    pub c_m4b: Fp127<C>,
    pub c_01_13: Fp127<C>,
    pub c_01_22: Fp127<C>,
    pub c_phim1: Fp127<C>,
    pub c_01_33: Fp127<C>,
    pub c_4phip1: Fp127<C>,
    pub c_02_11: Fp127<C>,
    pub c_02_c: Fp127<C>,
    pub c_phip2: Fp127<C>,
    pub c_03_11: Fp127<C>,
    pub c_03_13: Fp127<C>,
    pub c_03_22: Fp127<C>,
    pub c_16b: Fp127<C>,
    pub c_03_24: Fp127<C>,
    pub c_03_33: Fp127<C>,
    pub c_03_b22: Fp127<C>,
    pub c_03_b23: Fp127<C>,
}

impl<const C: u64> PhiRow0Consts<C> {
    pub fn new(a: Fp127<C>, b: Fp127<C>, phi: Fp127<C>) -> Self {
        let a2 = a.sqr();
        let ab = a.mul(b);
        let phip1 = phi.add(Fp127::ONE);
        let phim1 = phi.sub(Fp127::ONE);
        let phip2 = phip1.add(Fp127::ONE);
        let phip3 = phip2.add(Fp127::ONE);
        let phim2 = phim1.sub(Fp127::ONE);
        let two_phip1 = phi.double().add(Fp127::ONE);
        let three_phi_m1 = phi.double().add(phi).sub(Fp127::ONE);
        let seven_phi_p6 = phi.mul_small(7).add(Fp127::from_u64(6));
        let three_phi_p4 = phi.mul_small(3).add(Fp127::from_u64(4));

        Self {
            c_10a: a.mul_small(10),
            c_m4b: b.mul4().neg(),
            c_01_13: a.mul(phip3).mul4().neg(),
            c_01_22: a.mul(three_phi_m1).double(),
            c_phim1: phim1,
            c_01_33: phip2.mul4().neg(),
            c_4phip1: phip1.mul4(),
            c_02_11: b.mul(phip1).mul4().neg(),
            c_02_c: a.mul(phim2).double().neg(),
            c_phip2: phip2,
            c_03_11: ab.mul(two_phip1).mul_small(8),
            c_03_13: a2
                .mul(phip1)
                .mul_small(5)
                .add(b.mul(phi).double())
                .mul_small(8),
            c_03_22: a2
                .mul(phi)
                .mul_small(5)
                .sub(b.double())
                .mul_small(8)
                .neg(),
            c_16b: b.mul_small(16),
            c_03_24: a.mul(phim1).mul_small(10).neg(),
            c_03_33: a.mul(seven_phi_p6).mul_small(8),
            c_03_b22: a.mul(three_phi_p4).mul_small(8).neg(),
            c_03_b23: a.mul(two_phip1).mul_small(16).neg(),
        }
    }

    /// Evaluate Row 0 of M(k1, k2, k3, k4) on Cassels-Flynn K_{E,T}.
    /// Cost: 12M + 4S + 21M_c + 0I = 37 field ops (zero inversions, zero square roots!).
    #[inline]
    pub fn eval_proj(&self, k: KPoint<C>) -> KPoint<C> {
        let [k1, k2, k3, k4] = k;
        let [s1, s2, s3, s4] = sqr4(k);
        let p13 = k1.mul(k3);
        let p23 = k2.mul(k3);
        let p24 = k2.mul(k4);
        let p34 = k3.mul(k4);

        let t_4pp1_s3 = self.c_4phip1.mul(s3);
        let t_phim1_p24 = self.c_phim1.mul(p24);
        let t_4pp1_p34 = self.c_4phip1.mul(p34);
        let t_phi_p24 = t_phim1_p24.add(p24);

        let m00 = s1
            .mul(k4.add(self.c_10a.mul(k2)))
            .add(k2.mul(p13.sub(s2).sub(p23)).mul4());

        let in01 = self
            .c_m4b
            .mul(s1)
            .add(self.c_01_13.mul(p13))
            .add(self.c_01_22.mul(s2))
            .add(t_phim1_p24)
            .add(self.c_01_33.mul(s3));
        let m01 = k1.mul(in01).add(self.c_4phip1.mul(p23.mul(k2.add(k3))));

        let in02 = self
            .c_02_11
            .mul(s1)
            .add(self.c_02_c.mul(p13.add(s2)))
            .sub(t_phi_p24)
            .sub(t_4pp1_s3);
        let m02 = k2.mul(in02).add(self.c_phip2.mul(k1.mul(p34)));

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

/// Precomputed constants for Renes-Smith exact off-diagonal biquadratic forms B_ij(P, Q) on K_can.
#[derive(Copy, Clone, Debug)]
pub struct BiquadConsts<const C: u64> {
    pub inv_4a: Fp127<C>,
    /// For each Klein-4 pair {(i,j), (k,l)}: c_ij_same = 2*O_i*O_j / (O_i^2 O_j^2 - O_k^2 O_l^2)
    /// and c_ij_cross = 2*O_k*O_l / (O_i^2 O_j^2 - O_k^2 O_l^2).
    pub pair_same: [Fp127<C>; 3],
    pub pair_cross: [Fp127<C>; 3],
    pub comp_same: [Fp127<C>; 3],
    pub comp_cross: [Fp127<C>; 3],
}

impl<const C: u64> BiquadConsts<C> {
    pub fn new(o_can: KPoint<C>, dual_a: Fp127<C>) -> Self {
        let inv_4a = dual_a.mul4().inv();
        let pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))];
        let mut pair_same = [Fp127::ZERO; 3];
        let mut pair_cross = [Fp127::ZERO; 3];
        let mut comp_same = [Fp127::ZERO; 3];
        let mut comp_cross = [Fp127::ZERO; 3];
        for (idx, ((i, j), (k, l))) in pairs.iter().enumerate() {
            let oij = o_can[*i].mul(o_can[*j]);
            let okl = o_can[*k].mul(o_can[*l]);
            let den = oij.sqr().sub(okl.sqr());
            let inv_den = den.inv().double(); // 2 / den
            pair_same[idx] = oij.mul(inv_den);
            pair_cross[idx] = okl.mul(inv_den);
            comp_same[idx] = okl.mul(inv_den).neg(); // 2*okl / (-den)
            comp_cross[idx] = oij.mul(inv_den).neg(); // 2*oij / (-den)
        }
        Self {
            inv_4a,
            pair_same,
            pair_cross,
            comp_same,
            comp_cross,
        }
    }
}

/// Uniform transition descriptor for the 4-state 2D GLV Kummer automaton.
/// Every step computes:
///   v0 = inv_dual * u[base0],  v1 = inv_dual * u[base1]
///   out[m] = inv_tbl[diff[m]] * H(v_{use_v[m]} * u[other[m]])   for m = 0, 1, 2
/// where `diff` indexes `[inv_o=0, P=1, Q=2, P+Q=3, P-Q=4]`.
#[derive(Copy, Clone, Debug)]
struct StepPlan {
    base0: u8,
    base1: u8,
    use_v: [u8; 3], // 0 -> v0, 1 -> v1
    other: [u8; 3], // 0, 1, 2 -> u[0..3]
    diff: [u8; 3],  // 0..5 -> inv_tbl5
}

const STAY_PLAN: [[StepPlan; 4]; 4] = [
    // s = 0 (forbids bc=3)
    [
        StepPlan { base0: 0, base1: 0, use_v: [0, 0, 0], other: [0, 1, 2], diff: [0, 1, 2] }, // bc=0
        StepPlan { base0: 1, base1: 1, use_v: [0, 0, 0], other: [0, 1, 2], diff: [1, 0, 4] }, // bc=1
        StepPlan { base0: 2, base1: 2, use_v: [0, 0, 0], other: [0, 1, 2], diff: [2, 4, 0] }, // bc=2
        StepPlan { base0: 0, base1: 0, use_v: [0, 0, 0], other: [0, 1, 2], diff: [0, 1, 2] }, // dummy
    ],
    // s = 1 (forbids bc=2)
    [
        StepPlan { base0: 0, base1: 0, use_v: [0, 0, 0], other: [0, 1, 2], diff: [0, 1, 3] }, // bc=0
        StepPlan { base0: 1, base1: 1, use_v: [0, 0, 0], other: [0, 1, 2], diff: [1, 0, 2] }, // bc=1
        StepPlan { base0: 0, base1: 0, use_v: [0, 0, 0], other: [0, 1, 2], diff: [0, 1, 3] }, // dummy
        StepPlan { base0: 2, base1: 2, use_v: [0, 0, 0], other: [0, 1, 2], diff: [3, 2, 0] }, // bc=3
    ],
    // s = 2 (forbids bc=1)
    [
        StepPlan { base0: 0, base1: 0, use_v: [0, 0, 0], other: [0, 1, 2], diff: [0, 2, 3] }, // bc=0
        StepPlan { base0: 0, base1: 0, use_v: [0, 0, 0], other: [0, 1, 2], diff: [0, 2, 3] }, // dummy
        StepPlan { base0: 1, base1: 1, use_v: [0, 0, 0], other: [0, 1, 2], diff: [2, 0, 1] }, // bc=2
        StepPlan { base0: 2, base1: 2, use_v: [0, 0, 0], other: [0, 1, 2], diff: [3, 1, 0] }, // bc=3
    ],
    // s = 3 (forbids bc=0)
    [
        StepPlan { base0: 0, base1: 0, use_v: [0, 0, 0], other: [0, 1, 2], diff: [0, 4, 2] }, // dummy
        StepPlan { base0: 0, base1: 0, use_v: [0, 0, 0], other: [0, 1, 2], diff: [0, 4, 2] }, // bc=1
        StepPlan { base0: 1, base1: 1, use_v: [0, 0, 0], other: [0, 1, 2], diff: [4, 0, 1] }, // bc=2
        StepPlan { base0: 2, base1: 2, use_v: [0, 0, 0], other: [0, 1, 2], diff: [2, 1, 0] }, // bc=3
    ],
];

const SWITCH_PLAN: [[StepPlan; 4]; 4] = [
    // s = 0 -> sn in {1, 2, 3}
    [
        StepPlan { base0: 0, base1: 1, use_v: [0, 0, 1], other: [0, 1, 2], diff: [0, 1, 4] }, // dummy
        StepPlan { base0: 0, base1: 1, use_v: [0, 0, 1], other: [0, 1, 2], diff: [0, 1, 4] }, // 0->1
        StepPlan { base0: 0, base1: 1, use_v: [0, 0, 1], other: [0, 2, 2], diff: [0, 2, 4] }, // 0->2
        StepPlan { base0: 0, base1: 1, use_v: [0, 0, 1], other: [1, 2, 2], diff: [1, 2, 4] }, // 0->3
    ],
    // s = 1 -> sn in {0, 2, 3}
    [
        StepPlan { base0: 0, base1: 1, use_v: [0, 1, 0], other: [1, 1, 2], diff: [1, 0, 3] }, // 1->0
        StepPlan { base0: 0, base1: 1, use_v: [0, 1, 0], other: [1, 1, 2], diff: [1, 0, 3] }, // dummy
        StepPlan { base0: 0, base1: 1, use_v: [0, 0, 1], other: [1, 2, 2], diff: [1, 3, 2] }, // 1->2
        StepPlan { base0: 0, base1: 1, use_v: [1, 0, 1], other: [1, 2, 2], diff: [0, 3, 2] }, // 1->3
    ],
    // s = 2 -> sn in {0, 1, 3}
    [
        StepPlan { base0: 0, base1: 1, use_v: [0, 0, 1], other: [1, 2, 1], diff: [2, 3, 0] }, // 2->0
        StepPlan { base0: 0, base1: 1, use_v: [0, 0, 1], other: [1, 2, 2], diff: [2, 3, 1] }, // 2->1
        StepPlan { base0: 0, base1: 1, use_v: [0, 0, 1], other: [1, 2, 1], diff: [2, 3, 0] }, // dummy
        StepPlan { base0: 0, base1: 1, use_v: [0, 1, 1], other: [2, 1, 2], diff: [3, 0, 1] }, // 2->3
    ],
    // s = 3 -> sn in {0, 1, 2}
    [
        StepPlan { base0: 0, base1: 1, use_v: [0, 0, 1], other: [1, 2, 2], diff: [4, 2, 1] }, // 3->0
        StepPlan { base0: 0, base1: 2, use_v: [0, 0, 1], other: [1, 2, 2], diff: [4, 2, 0] }, // 3->1
        StepPlan { base0: 0, base1: 2, use_v: [0, 1, 1], other: [1, 1, 2], diff: [4, 1, 0] }, // 3->2
        StepPlan { base0: 0, base1: 1, use_v: [0, 0, 1], other: [1, 2, 2], diff: [4, 2, 1] }, // dummy
    ],
];

#[inline(always)]
fn ct_select_u8(a: u8, b: u8, choice: u8) -> u8 {
    let mask = (choice & 1).wrapping_neg();
    (a & !mask) | (b & mask)
}

/// Constant-time lookup of `StepPlan` from `STAY_PLAN` / `SWITCH_PLAN` (zero secret memory indexing).
#[inline(always)]
fn ct_fetch_plan(s: u8, bc: u8, sn: u8) -> StepPlan {
    let is_stay = ((s ^ sn) == 0) as u8;
    // Pack StepPlan into a single u64 for 1-instruction branchless muxing!
    #[inline(always)]
    const fn pack(p: StepPlan) -> u64 {
        (p.base0 as u64)
            | ((p.base1 as u64) << 8)
            | ((p.use_v[0] as u64) << 16)
            | ((p.use_v[1] as u64) << 24)
            | ((p.use_v[2] as u64) << 32)
            | ((p.other[0] as u64) << 40)
            | ((p.other[1] as u64) << 44)
            | ((p.other[2] as u64) << 48)
            | ((p.diff[0] as u64) << 52)
            | ((p.diff[1] as u64) << 56)
            | ((p.diff[2] as u64) << 60)
    }

    let mut stay_packed = 0u64;
    let mut switch_packed = 0u64;
    let stay_idx = (s << 2) | bc;
    let switch_idx = (s << 2) | sn;
    for si in 0..4u8 {
        for j in 0..4u8 {
            let idx = (si << 2) | j;
            let m_stay = (((idx ^ stay_idx) == 0) as u64).wrapping_neg();
            stay_packed |= pack(STAY_PLAN[si as usize][j as usize]) & m_stay;
            let m_sw = (((idx ^ switch_idx) == 0) as u64).wrapping_neg();
            switch_packed |= pack(SWITCH_PLAN[si as usize][j as usize]) & m_sw;
        }
    }
    let m = (is_stay as u64).wrapping_neg();
    let p = (stay_packed & m) | (switch_packed & !m);
    StepPlan {
        base0: (p & 0xff) as u8,
        base1: ((p >> 8) & 0xff) as u8,
        use_v: [
            ((p >> 16) & 0xff) as u8,
            ((p >> 24) & 0xff) as u8,
            ((p >> 32) & 0xff) as u8,
        ],
        other: [
            ((p >> 40) & 0xf) as u8,
            ((p >> 44) & 0xf) as u8,
            ((p >> 48) & 0xf) as u8,
        ],
        diff: [
            ((p >> 52) & 0xf) as u8,
            ((p >> 56) & 0xf) as u8,
            ((p >> 60) & 0xf) as u8,
        ],
    }
}

pub struct KummerCurve<const C: u64> {
    pub a: Fp127<C>,
    pub b: Fp127<C>,
    pub phi: Fp127<C>,
    pub phi_consts: PhiRow0Consts<C>,
    pub phi_inv_consts: PhiRow0Consts<C>,
    pub o_can: KPoint<C>,
    pub dual_sq: KPoint<C>,
    pub inv_o: NormInv4<C>,
    pub inv_dual: NormInv4<C>,
    pub t_mat: [[Fp127<C>; 4]; 4],
    pub t_inv: [[Fp127<C>; 4]; 4],
    pub biquad: BiquadConsts<C>,
    pub base_g: KPoint<C>,
    pub base_g_table: ([KPoint<C>; 4], [NormInv4<C>; 4]),
    pub glv: GlvBasis,
}

impl<const C: u64> KummerCurve<C> {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        a: Fp127<C>,
        b: Fp127<C>,
        phi: Fp127<C>,
        o_can: KPoint<C>,
        dual_sq: KPoint<C>,
        t_mat: [[Fp127<C>; 4]; 4],
        t_inv: [[Fp127<C>; 4]; 4],
        base_g: KPoint<C>,
        glv: GlvBasis,
    ) -> Self {
        let phi_bar = phi.neg().sub(Fp127::ONE);
        let phi_consts = PhiRow0Consts::new(a, b, phi);
        let phi_inv_consts = PhiRow0Consts::new(a, b, phi_bar);
        let inv_o = NormInv4::from_point(o_can);
        let inv_dual = NormInv4::from_point(dual_sq);
        let biquad = BiquadConsts::new(o_can, dual_sq[0]);

        let mut curve = Self {
            a,
            b,
            phi,
            phi_consts,
            phi_inv_consts,
            o_can,
            dual_sq,
            inv_o,
            inv_dual,
            t_mat,
            t_inv,
            biquad,
            base_g,
            base_g_table: ([o_can; 4], [NormInv4::default(); 4]),
            glv,
        };
        curve.base_g_table = curve.glv_2d_prepare(base_g);
        curve
    }

    /// Verify a Cassels-Flynn point lies on K_{E,T}: K2*k4^2 + K1*k4 + K0 = 0.
    pub fn on_kummer_cf(&self, k: KPoint<C>) -> bool {
        let [k1, k2, k3, k4] = k;
        let f6 = Fp127::ONE;
        let f5 = Fp127::from_i64(-4);
        let f3 = self.a.mul_small(10);
        let f1 = self.b.mul4().neg();
        let f0 = self.a.sqr().mul_small(5).sub(self.b.mul4());

        let [k1_2, k2_2, k3_2, _] = sqr4(k);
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

        let k0_coeff = f1.sqr().mul(k1_4)
            .sub(f0.mul(f3).mul4().mul(k1_3).mul(k2))
            .sub(f1.mul(f3).double().mul(k1_3).mul(k3))
            .add(f0.mul(f5).mul4().mul(k1_2).mul(k2).mul(k3))
            .add(f3.sqr().add(f1.mul(f5).double()).sub(f0.mul(f6).mul4()).mul(k1_2).mul(k3_2))
            .sub(f0.mul(f5).mul4().mul(k1).mul(k2_3))
            .add(f0.mul(f6).mul_small(8).sub(f1.mul(f5).mul4()).mul(k1).mul(k2_2).mul(k3))
            .add(f1.mul(f6).mul4().mul(k1).mul(k2).mul(k3_2))
            .sub(f3.mul(f5).double().mul(k1).mul(k3_3))
            .sub(f0.mul(f6).mul4().mul(k2_4))
            .sub(f1.mul(f6).mul4().mul(k2_3).mul(k3))
            .sub(f3.mul(f6).mul4().mul(k2).mul(k3_3))
            .add(f5.sqr().mul(k3_4));

        k2_coeff.mul(k4.sqr()).add(k1_coeff.mul(k4)).add(k0_coeff).is_zero()
    }

    #[inline(always)]
    pub fn on_kummer_can(&self, p: KPoint<C>) -> bool {
        self.on_kummer_cf(self.can_to_cf(p))
    }

    #[inline(always)]
    pub fn cf_to_can(&self, k: KPoint<C>) -> KPoint<C> {
        mat_vec(&self.t_mat, k)
    }

    #[inline(always)]
    pub fn can_to_cf(&self, p: KPoint<C>) -> KPoint<C> {
        mat_vec(&self.t_inv, p)
    }

    #[inline]
    pub fn phi_cf(&self, k: KPoint<C>) -> KPoint<C> {
        self.phi_consts.eval_proj(k)
    }

    #[inline]
    pub fn phi_inv_cf(&self, k: KPoint<C>) -> KPoint<C> {
        self.phi_inv_consts.eval_proj(k)
    }

    /// Simultaneous evaluation of Q = phi(k) and P+Q = phi^{-1}(k) in 61 field ops (0I, 0 sqrt).
    #[inline]
    pub fn phi_and_inv_cf(&self, k: KPoint<C>) -> (KPoint<C>, KPoint<C>) {
        let [k1, k2, k3, k4] = k;
        let [s1, s2, s3, s4] = sqr4(k);
        let p13 = k1.mul(k3);
        let p23 = k2.mul(k3);
        let p24 = k2.mul(k4);
        let p34 = k3.mul(k4);

        let p23_k23 = p23.mul(k2.add(k3));
        let k1_p34 = k1.mul(p34);
        let p13_s2 = p13.add(s2);
        let p24_4 = p24.mul4();

        let m00 = s1
            .mul(k4.add(self.phi_consts.c_10a.mul(k2)))
            .add(k2.mul(p13.sub(s2).sub(p23)).mul4());

        let eval_rest = |c: &PhiRow0Consts<C>| -> KPoint<C> {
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

    #[inline]
    pub fn phi_can(&self, p: KPoint<C>) -> KPoint<C> {
        self.cf_to_can(self.phi_cf(self.can_to_cf(p)))
    }

    #[inline]
    pub fn phi_inv_can(&self, p: KPoint<C>) -> KPoint<C> {
        self.cf_to_can(self.phi_inv_cf(self.can_to_cf(p)))
    }

    /// Fast Canonical Kummer Doubling: 8S + 6M_c = 14 ops.
    #[inline(always)]
    pub fn dbl(&self, p: KPoint<C>) -> KPoint<C> {
        let u = hadamard4(sqr4(p));
        let v = self.inv_dual.scale(sqr4(u));
        self.inv_o.scale(hadamard4(v))
    }

    /// Fast Canonical Kummer Differential Addition.
    #[inline(always)]
    pub fn dadd(&self, p: KPoint<C>, q: KPoint<C>, diff_inv: &NormInv4<C>) -> KPoint<C> {
        let u_p = hadamard4(sqr4(p));
        let u_q = hadamard4(sqr4(q));
        let v_p = self.inv_dual.scale(u_p);
        diff_inv.scale(hadamard4(mul4(v_p, u_q)))
    }

    /// Combined 1D Montgomery Ladder Step: 11M + 8S + 6M_c = 25 ops/bit.
    #[inline(always)]
    pub fn dbladd_1d(
        &self,
        r0: KPoint<C>,
        r1: KPoint<C>,
        p_inv: &NormInv4<C>,
    ) -> (KPoint<C>, KPoint<C>) {
        let u0 = hadamard4(sqr4(r0));
        let u1 = hadamard4(sqr4(r1));
        let v0 = self.inv_dual.scale(u0);
        let dbl_prod = mul4(v0, u0);
        let add_prod = mul4(v0, u1);
        (
            self.inv_o.scale(hadamard4(dbl_prod)),
            p_inv.scale(hadamard4(add_prod)),
        )
    }

    /// Strictly constant-time 1D Montgomery Ladder for `[k]P` (zero secret branches).
    pub fn ladder_1d_ct(&self, p: KPoint<C>, k: U256, nbits: usize) -> KPoint<C> {
        let p_inv = NormInv4::from_point(p);
        self.ladder_1d_precomp_ct(p, &p_inv, k, nbits)
    }

    pub fn ladder_1d_precomp_ct(
        &self,
        p: KPoint<C>,
        p_inv: &NormInv4<C>,
        k: U256,
        nbits: usize,
    ) -> KPoint<C> {
        let mut r0 = self.o_can;
        let mut r1 = p;
        let mut prev_bit = 0u8;
        for idx in (0..nbits).rev() {
            let bit = k.bit(idx);
            let swap = bit ^ prev_bit;
            ct_cswap_point(&mut r0, &mut r1, swap);
            let (d, a) = self.dbladd_1d(r0, r1, p_inv);
            r0 = d;
            r1 = a;
            prev_bit = bit;
        }
        ct_cswap_point(&mut r0, &mut r1, prev_bit);
        r0
    }

    /// Precompute (P, Q=phi(P), P+Q=phi^{-1}(P), P-Q=phi^2(P)) + 4-point batch inverse (0 sqrt, 0 Jac lift).
    pub fn glv_2d_prepare(&self, p_can: KPoint<C>) -> ([KPoint<C>; 4], [NormInv4<C>; 4]) {
        let k_p = self.can_to_cf(p_can);
        let (k_q, k_ppq) = self.phi_and_inv_cf(k_p);
        let k_pmq = self.phi_cf(k_q);

        let pts = [
            p_can,
            self.cf_to_can(k_q),
            self.cf_to_can(k_ppq),
            self.cf_to_can(k_pmq),
        ];
        let invs = NormInv4::batch_from_4_points(&pts);
        (pts, invs)
    }

    /// Strictly constant-time 2D GLV differential ladder for `[k0]P + [k1]phi(P)`.
    /// ZERO secret-dependent branches and ZERO secret-dependent memory indexing!
    /// Uniform cost: exactly 12S + 12M + 6M_c + 9M = 39 field ops per bit.
    pub fn glv_2d_with_table_ct(
        &self,
        pts: &[KPoint<C>; 4],
        invs: &[NormInv4<C>; 4],
        k0: Signed128,
        k1: Signed128,
        nbits: usize,
    ) -> KPoint<C> {
        let a = k0.mag;
        let b = k1.mag;
        let swap_signs = k0.neg ^ k1.neg;

        // Constant-time sign swap: if k0 and k1 have opposite signs, swap (P+Q) <-> (P-Q).
        let ppq_pt = ct_select_point(pts[2], pts[3], swap_signs);
        let inv_ppq = NormInv4::ct_select(invs[2], invs[3], swap_signs);
        let inv_pmq = NormInv4::ct_select(invs[3], invs[2], swap_signs);
        let inv_tbl5: [NormInv4<C>; 5] = [self.inv_o, invs[0], invs[1], inv_ppq, inv_pmq];

        // Constant-time backwards state planning (zero secret branches).
        let mut states = [0u8; 130];
        let mut bit_codes = [0u8; 130];
        for idx in 0..nbits {
            let shift = nbits - 1 - idx;
            let ai = ((a >> shift) & 1) as u8;
            let bi = ((b >> shift) & 1) as u8;
            bit_codes[idx] = ai | (bi << 1);
        }
        states[nbits] = 0;
        for idx in (0..nbits).rev() {
            let bc = bit_codes[idx];
            let sn = states[idx + 1];
            let is_forb = ((sn ^ (3 - bc)) == 0) as u8;
            states[idx] = ct_select_u8(sn, bc, is_forb);
        }

        // Constant-time initial register selection for states[0] in {0, 1, 2, 3}.
        let s0 = states[0];
        let init_sets: [[KPoint<C>; 3]; 4] = [
            [self.o_can, pts[0], pts[1]],
            [self.o_can, pts[0], ppq_pt],
            [self.o_can, pts[1], ppq_pt],
            [pts[0], pts[1], ppq_pt],
        ];
        let mut r = init_sets[0];
        for cand in 1..4u8 {
            let eq = ((s0 ^ cand) == 0) as u8;
            r[0] = ct_select_point(r[0], init_sets[cand as usize][0], eq);
            r[1] = ct_select_point(r[1], init_sets[cand as usize][1], eq);
            r[2] = ct_select_point(r[2], init_sets[cand as usize][2], eq);
        }

        // Uniform constant-time 2D GLV loop: exact same arithmetic every bit!
        for idx in 0..nbits {
            let plan = ct_fetch_plan(states[idx], bit_codes[idx], states[idx + 1]);

            let u = [
                hadamard4(sqr4(r[0])),
                hadamard4(sqr4(r[1])),
                hadamard4(sqr4(r[2])),
            ];

            let u_b0 = ct_select3(&u, plan.base0);
            let u_b1 = ct_select3(&u, plan.base1);
            let v0 = self.inv_dual.scale(u_b0);
            let v1 = self.inv_dual.scale(u_b1);

            let mut next_r = [[Fp127::ZERO; 4]; 3];
            for out_i in 0..3 {
                let va = ct_select_point(v0, v1, plan.use_v[out_i]);
                let ub = ct_select3(&u, plan.other[out_i]);
                let w = hadamard4(mul4(va, ub));
                let scale_d = NormInv4::ct_select5(&inv_tbl5, plan.diff[out_i]);
                next_r[out_i] = scale_d.scale(w);
            }
            r = next_r;
        }
        r[0]
    }

    /// Full variable-base constant-time 2D GLV scalar multiplication `[k]P` on K_can.
    pub fn scalarmul_glv_ct(&self, p_can: KPoint<C>, k: U256, nbits_half: usize) -> KPoint<C> {
        let (k0, k1) = self.glv.decompose(k);
        let (pts, invs) = self.glv_2d_prepare(p_can);
        self.glv_2d_with_table_ct(&pts, &invs, k0, k1, nbits_half)
    }

    /// Fixed-base constant-time 2D GLV scalar multiplication `[k]G` using precomputed `base_g_table`.
    pub fn scalarmul_base_glv_ct(&self, k: U256, nbits_half: usize) -> KPoint<C> {
        let (k0, k1) = self.glv.decompose(k);
        self.glv_2d_with_table_ct(
            &self.base_g_table.0,
            &self.base_g_table.1,
            k0,
            k1,
            nbits_half,
        )
    }

    /// Renes-Smith (Asiacrypt 2017) exact Kummer verification: returns `true` iff `R in {P+Q, P-Q}`!
    /// Uses all 10 canonical biquadratic forms B_{ij}(P, Q) with ZERO inversions and ZERO Jacobian lifts:
    ///   R_i^2 * B_jj(P, Q) + R_j^2 * B_ii(P, Q) == R_i * R_j * B_ij(P, Q)   for all 0 <= i < j <= 3.
    pub fn verify_sum_or_diff(&self, p: KPoint<C>, q: KPoint<C>, r: KPoint<C>) -> bool {
        // Compute diagonal B_ii(P, Q) = (1 / 4A) * H(inv_dual * H(P^2) * H(Q^2))
        let up = hadamard4(sqr4(p));
        let uq = hadamard4(sqr4(q));
        let w = hadamard4(mul4(self.inv_dual.scale(up), uq));
        let b_diag = [
            w[0].mul(self.biquad.inv_4a),
            w[1].mul(self.biquad.inv_4a),
            w[2].mul(self.biquad.inv_4a),
            w[3].mul(self.biquad.inv_4a),
        ];

        let r2 = sqr4(r);
        let pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))];
        let mut acc = 0u128;

        for (idx, ((i, j), (k, l))) in pairs.iter().enumerate() {
            let pij = p[*i].mul(p[*j]);
            let pkl = p[*k].mul(p[*l]);
            let qij = q[*i].mul(q[*j]);
            let qkl = q[*k].mul(q[*l]);

            let same_term = pij.mul(qij).add(pkl.mul(qkl));
            let cross_term = pij.mul(qkl).add(pkl.mul(qij));

            let b_ij = self.biquad.pair_same[idx]
                .mul(same_term)
                .sub(self.biquad.pair_cross[idx].mul(cross_term));
            let b_kl = self.biquad.comp_same[idx]
                .mul(same_term)
                .sub(self.biquad.comp_cross[idx].mul(cross_term));

            let lhs_ij = r2[*i].mul(b_diag[*j]).add(r2[*j].mul(b_diag[*i])).canonicalize();
            let rhs_ij = r[*i].mul(r[*j]).mul(b_ij).canonicalize();
            acc |= lhs_ij.0 ^ rhs_ij.0;

            let lhs_kl = r2[*k].mul(b_diag[*l]).add(r2[*l].mul(b_diag[*k])).canonicalize();
            let rhs_kl = r[*k].mul(r[*l]).mul(b_kl).canonicalize();
            acc |= lhs_kl.0 ^ rhs_kl.0;
        }
        acc == 0
    }

    /// Compress a canonical Kummer point `P in K_can` to 32 bytes (255 bits exact!):
    /// Maps P -> k = (k1:k2:k3:k4) on Cassels-Flynn K_{E,T}, stores affine (u = k2/k1, v = k3/k1)
    /// as two 127-bit little-endian integers + 1 quadratic-root sign bit for k4 (in bit 7 of byte 31).
    pub fn compress(&self, p_can: KPoint<C>) -> [u8; 32] {
        let k = self.can_to_cf(p_can);
        if k[0].is_zero() {
            // Special boundary point (e.g. O = (0:0:0:1)): encode with bit 7 of byte 15 set
            let mut out = [0u8; 32];
            out[15] = 0x80;
            return out;
        }
        let inv_k1 = k[0].inv();
        let u = k[1].mul(inv_k1);
        let v = k[2].mul(inv_k1);
        let k4_aff = k[3].mul(inv_k1);

        // Quadratic for k4_aff: K2 * k4^2 + K1 * k4 + K0 = 0 => (2*K2*k4 + K1)^2 = K1^2 - 4*K2*K0
        let (k2_c, k1_c, _k0_c) = self.cf_quad_coeffs_affine(u, v);
        let disc_root = k2_c.double().mul(k4_aff).add(k1_c).canonicalize();
        let sign_bit = (disc_root.0 & 1) as u8;

        let mut out = [0u8; 32];
        out[0..16].copy_from_slice(&u.to_le_bytes());
        out[16..32].copy_from_slice(&v.to_le_bytes());
        out[31] |= sign_bit << 7;
        out
    }

    /// Decompress 32 bytes back to a verified point on `K_can` (rejects invalid points!).
    /// Requires `sqrt_fn` (provided for p == 3 mod 4 or Tonelli-Shanks for p == 1 mod 4).
    pub fn decompress(&self, bytes: [u8; 32], sqrt_fn: fn(Fp127<C>) -> Option<Fp127<C>>) -> Option<KPoint<C>> {
        if (bytes[15] & 0x80) != 0 {
            if bytes[15] == 0x80 && bytes[0..15].iter().all(|&x| x == 0) && bytes[16..32].iter().all(|&x| x == 0) {
                return Some(self.o_can);
            }
            return None;
        }
        let sign_bit = (bytes[31] >> 7) & 1;
        let mut ub = [0u8; 16];
        let mut vb = [0u8; 16];
        ub.copy_from_slice(&bytes[0..16]);
        vb.copy_from_slice(&bytes[16..32]);
        vb[15] &= 0x7f;

        let u = Fp127::from_le_bytes(ub)?;
        let v = Fp127::from_le_bytes(vb)?;
        let (k2_c, k1_c, k0_c) = self.cf_quad_coeffs_affine(u, v);
        if k2_c.is_zero() {
            return None;
        }
        let disc = k1_c.sqr().sub(k2_c.mul(k0_c).mul4());
        let mut s = sqrt_fn(disc)?.canonicalize();
        if ((s.0 & 1) as u8) != sign_bit {
            s = s.neg();
        }
        let k4 = s.sub(k1_c).mul(k2_c.double().inv());
        let k_pt = [Fp127::ONE, u, v, k4];
        if !self.on_kummer_cf(k_pt) {
            return None;
        }
        Some(self.cf_to_can(k_pt))
    }

    fn cf_quad_coeffs_affine(&self, u: Fp127<C>, v: Fp127<C>) -> (Fp127<C>, Fp127<C>, Fp127<C>) {
        let f6 = Fp127::ONE;
        let f5 = Fp127::from_i64(-4);
        let f3 = self.a.mul_small(10);
        let f1 = self.b.mul4().neg();
        let f0 = self.a.sqr().mul_small(5).sub(self.b.mul4());

        let u2 = u.sqr();
        let v2 = v.sqr();
        let u3 = u2.mul(u);
        let v3 = v2.mul(v);
        let u4 = u2.sqr();
        let v4 = v2.sqr();

        let k2_c = u2.sub(v.mul4());
        let k1_c = f0
            .double()
            .add(f1.mul(u))
            .add(f3.mul(u).mul(v))
            .add(f5.mul(u).mul(v2))
            .add(f6.double().mul(v3))
            .double()
            .neg();
        let k0_c = f1.sqr()
            .sub(f0.mul(f3).mul4().mul(u))
            .sub(f1.mul(f3).double().mul(v))
            .add(f0.mul(f5).mul4().mul(u).mul(v))
            .add(f3.sqr().add(f1.mul(f5).double()).sub(f0.mul(f6).mul4()).mul(v2))
            .sub(f0.mul(f5).mul4().mul(u3))
            .add(f0.mul(f6).mul_small(8).sub(f1.mul(f5).mul4()).mul(u2).mul(v))
            .add(f1.mul(f6).mul4().mul(u).mul(v2))
            .sub(f3.mul(f5).double().mul(v3))
            .sub(f0.mul(f6).mul4().mul(u4))
            .sub(f1.mul(f6).mul4().mul(u3).mul(v))
            .sub(f3.mul(f6).mul4().mul(u).mul(v3))
            .add(f5.sqr().mul(v4));
        (k2_c, k1_c, k0_c)
    }
}
