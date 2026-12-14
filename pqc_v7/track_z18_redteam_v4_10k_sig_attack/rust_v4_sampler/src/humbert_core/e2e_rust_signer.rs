// e2e_rust_signer.rs
// Track N: Complete Standalone Pure-Safe-Rust End-to-End `HumbertSign-2D v2`
//   `keygen_rust` + `sign_rust` + Wire Codec (pk = 68 B, sig = 139 B, total = 207 B, ZERO fs_xor_pad!)
//   ZERO unsafe blocks, ZERO external crates, ZERO Python in the signing path!

use crate::humbert_core::compat_time::Timer;

use crate::humbert_core::field_trait::FieldExt2;
use super::h5_jac_weil::{
    build_canonical_o5_basis, build_theta_to_kummer_cf_matrix, clebsch_abcd_from_poly,
    find_all_roots_fp2_safe, g2_theta_to_rosenhain, h5_sextic_coeffs, igusa_j123_from_poly,
    invert_clebsch_to_ab_candidates, mat4_vec, poly_from_rosenhain, proj_eq4,
    CanonicalBasis, CanonicalParams, Div, H5Jac, Poly,
};
use super::kani4d_verifier::{
    apply_u_phases, apply_weil_sp8, batch_inv_7, batch_inv_16, batch_inv_32,
    build_symp_matrix_for_kernel, decompose_sp8_f2, extract_product_factors,
    fiat_shamir_challenge_2d_v2, find_splitting_sp8, hadamard_16, hadamard_16_lazy,
    hadamard_16_push, mat4_trans_f2, mul_16, mul_16_lazy_canon, norm_proj_16, optimal_tree_split,
    precompute_diag_phases, precompute_u_phases, run_4d_kani_product_ver, solve_f2_linear_u64,
    solve_f2_linear_u64_stack, sqr_16, sqr_16_push, theta4_double_fast, Mat4F2, Sig2Dv2, Theta4D,
    WeilOp, E_VER_BASE,
};
use crate::humbert_core::o5_signer_core::{
    find_zk_gpv_resp_and_aux_prime_rs, hnf_z8, o0_to_2x, q_conj_2x, q_mul_2x, q_nrd_2x,
    q_scale_o5_2x, x2_to_o0, Vec8, BI, O5,
};
use crate::keccak::shake256;
use crate::humbert_core::t2_ferrari::{
    ferrari_sorted_branches, is_origin, on_kummer_cf, r5_coeffs, t2_step_with_back, PhiStep,
};
use crate::humbert_core::u256::{
    compress_o5_matrix, decompress_o5_matrix, extract_o5_matrix_2x2, mat4_inv_mod_2k,
    mat4_mul_mod_2k, o5_det_mod, o5_from_bi_mod, o5_hensel_sqrt_mod_2_256, o5_inv_mod_2k,
    o5_mul_mod, o5_mul_phi_mod, pack_3_o5_entries, O5Mod, U256,
};

pub type F2 = super::F2;
pub type EcPt = Option<(F2, F2)>;
pub type EcPt4 = [EcPt; 4];

pub use crate::humbert_core::quat_o5::QlapotiRes;
use crate::humbert_core::quat_o5::*;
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

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn zero(&self) -> Fp4 { Fp4 { c0: F2::ZERO, c1: F2::ZERO } }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn one(&self) -> Fp4 { Fp4 { c0: F2::ONE, c1: F2::ZERO } }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn lift(&self, a: F2) -> Fp4 { Fp4 { c0: a, c1: F2::ZERO } }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn is_zero(&self, x: Fp4) -> bool { x.c0.is_zero() && x.c1.is_zero() }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn add(&self, x: Fp4, y: Fp4) -> Fp4 { Fp4 { c0: x.c0.add(y.c0), c1: x.c1.add(y.c1) } }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn sub(&self, x: Fp4, y: Fp4) -> Fp4 { Fp4 { c0: x.c0.sub(y.c0), c1: x.c1.sub(y.c1) } }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn neg(&self, x: Fp4) -> Fp4 { Fp4 { c0: x.c0.neg(), c1: x.c1.neg() } }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn mul_fp2(&self, x: Fp4, c: F2) -> Fp4 { Fp4 { c0: x.c0.mul(c), c1: x.c1.mul(c) } }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn mul_i(&self, x: Fp4) -> Fp4 {
        Fp4 {
            c0: F2 { c0: x.c0.c1.neg(), c1: x.c0.c0 },
            c1: F2 { c0: x.c1.c1.neg(), c1: x.c1.c0 },
        }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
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
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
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
    /// Fused zero-reduction lazy WHT-16 + `mul_lazy_canon(inv_tilde_phased)` in F_{p^4}:
    /// eliminates 256 `reduce_4limb` calls AND `apply_u_phases` per 4D-Kani step!
    #[inline(never)]
    fn push_step_fp4(&self, hj: Theta4DFp4, inv_tilde_phased: &Theta4D) -> Theta4DFp4 {
        let sq = self.sqr_16(hj);
        let mut c0 = [F2::ZERO; 16];
        let mut c1 = [F2::ZERO; 16];
        for i in 0..16 {
            c0[i] = sq[i].c0;
            c1[i] = sq[i].c1;
        }
        let h0 = hadamard_16_lazy(c0);
        let h1 = hadamard_16_lazy(c1);
        let mut t_orig = [self.zero(); 16];
        for i in 0..16 {
            t_orig[i] = Fp4 {
                c0: h0[i].mul_lazy_canon(inv_tilde_phased[i]),
                c1: h1[i].mul_lazy_canon(inv_tilde_phased[i]),
            };
        }
        self.hadamard_16(t_orig)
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
            let x: F2 = rng.next_fp2();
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
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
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
        // Cache (h_pm, inv_mu) per shift m so all vanishing indices sharing m reuse 1 recursive pair!
        let mut m_cache: [Option<(Theta4D, F2)>; 16] = [None; 16];
        for &z_idx in &st.zero_indices {
            let mut filled = false;
            for m in 1usize..16 {
                if st.nz_pos[z_idx ^ m].is_none() {
                    continue;
                }
                let denom_at = |idx: usize| -> F2 {
                    let v = st.tilde_a_orig[idx ^ m];
                    if st.bm_dot_i(m, idx) { v.neg() } else { v }
                };
                if m_cache[m].is_none() {
                    let Some(&i0) = st.nonzero_indices.iter().find(|&&ii| st.nz_pos[ii ^ m].is_some() && !t_orig[ii].is_zero()) else {
                        continue;
                    };
                    let pm = Self::add_e0_4(surf, p, &st.r_combos[m]);
                    let mm = Self::sub_e0_4(surf, p, &st.r_combos[m]);
                    let th_pm = self.eval_glue_chain_fp2(surf, ops_m_glue, prev, &pm);
                    let th_mm = self.eval_glue_chain_fp2(surf, ops_m_glue, prev, &mm);
                    let h_pm = hadamard_16(mul_16(th_pm, th_mm));
                    let inv_mu = t_orig[i0].mul(denom_at(i0)).mul(h_pm[i0].inv());
                    m_cache[m] = Some((h_pm, inv_mu));
                }
                let (ref h_pm, inv_mu) = m_cache[m].as_ref().unwrap();
                let inv_d = st.inv_tilde_nz[z_idx ^ m];
                let inv_d_signed = if st.bm_dot_i(m, z_idx) { inv_d.neg() } else { inv_d };
                t_orig[z_idx] = h_pm[z_idx].mul(*inv_mu).mul(inv_d_signed);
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
        // Cache (h_pm, inv_mu) per shift m: slashes branching factor from 17^depth down to 3^depth!
        let mut m_cache: [Option<(Theta4DFp4, Fp4)>; 16] = [None; 16];
        for &z_idx in &st.zero_indices {
            let mut filled = false;
            for m in 1usize..16 {
                if st.nz_pos[z_idx ^ m].is_none() {
                    continue;
                }
                let denom_at = |idx: usize| -> F2 {
                    let v = st.tilde_a_orig[idx ^ m];
                    if st.bm_dot_i(m, idx) { v.neg() } else { v }
                };
                if m_cache[m].is_none() {
                    let Some(&i0) = st.nonzero_indices.iter().find(|&&ii| st.nz_pos[ii ^ m].is_some() && !self.f4.is_zero(t_orig[ii])) else {
                        continue;
                    };
                    let pm = self.add_e0_4_fp4(p4, &st.r_combos_fp4[m]);
                    let mm = self.sub_e0_4_fp4(p4, &st.r_combos_fp4[m]);
                    let th_pm = self.eval_glue_chain_fp4(ops_m_glue, prev, &pm);
                    let th_mm = self.eval_glue_chain_fp4(ops_m_glue, prev, &mm);
                    let h_pm = self.f4.hadamard_16(self.f4.mul_16(th_pm, th_mm));
                    let inv_mu = self.f4.div(self.f4.mul_fp2(t_orig[i0], denom_at(i0)), h_pm[i0]);
                    m_cache[m] = Some((h_pm, inv_mu));
                }
                let (ref h_pm, inv_mu) = m_cache[m].as_ref().unwrap();
                let inv_d = st.inv_tilde_nz[z_idx ^ m];
                let inv_d_signed = if st.bm_dot_i(m, z_idx) { inv_d.neg() } else { inv_d };
                t_orig[z_idx] = self.f4.mul_fp2(self.f4.mul(h_pm[z_idx], *inv_mu), inv_d_signed);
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
                let is_last = s == last_fp2_step;
                let a_cur = hadamard_16(sqr_16(null_c));
                if a_cur.iter().any(|x| x.is_zero()) {
                    fail_s = s;
                    break;
                }
                let a0 = a_cur[0];
                let mut s_root_g = [F2::ZERO; 16];
                let mut inv_s_root = [F2::ZERO; 16];
                s_root_g[0] = F2::ONE;
                inv_s_root[0] = F2::ONE;
                let mut lam_neg = [false; 4];

                if !is_last {
                    let (inv_a_cur, inv_null) = batch_inv_32(a_cur, null_c)?;
                    let inv_a0 = inv_a_cur[0];
                    let cur_dbls = stack.last().unwrap().1;
                    if cur_dbls > 1 {
                        let mut cur_t = stack.last().unwrap().0;
                        let mut rem = cur_dbls;
                        while rem > 1 {
                            let k_dbl = optimal_tree_split(rem - 1);
                            for _ in 0..k_dbl {
                                for j in 0..4 {
                                    cur_t[j] = theta4_double_fast(&inv_null, &inv_a_cur, cur_t[j]);
                                }
                            }
                            rem -= k_dbl;
                            stack.push((cur_t, rem));
                        }
                    }
                    let q_cur = if s + 1 < last_fp2_step {
                        let (q, rem_d) = stack.pop().unwrap();
                        debug_assert_eq!(rem_d, 1);
                        q
                    } else {
                        let (q, rem_d) = stack.last().unwrap();
                        debug_assert_eq!(*rem_d, 1);
                        *q
                    };

                    // Zero-Sqrt + Zero-`eq_g` Closed-Form 8-Torsion Step:
                    //   j = 3 skips 2nd half of doubling, r_cur[3], and u_arr_g[3];
                    //   j = 0..3 computes r_cur[j]^2 ONLY on the 8 nonzero indices;
                    //   ONE batch_inv_7 recovers s_root_g[1,2,4,8] + inv_u0s[0..3]!
                    let mut w0 = [F2::ZERO; 4];
                    let mut wb = [F2::ZERO; 4];
                    let mut fast_ok = true;
                    {
                        let w3 = hadamard_16_lazy(sqr_16_push(q_cur[3]));
                        let w0_c = w3[0].mul_lazy_canon(F2::ONE);
                        let wb_c = w3[8].mul_lazy_canon(F2::ONE);
                        let z0 = w3[0].sqr_lazy().mul_lazy_canon(inv_a_cur[0]);
                        let z8 = w3[8].sqr_lazy().mul_lazy_canon(inv_a_cur[8]);
                        if w0_c.is_zero() || wb_c.is_zero() {
                            fast_ok = false;
                        } else if z8 == z0 {
                            w0[3] = w0_c;
                            wb[3] = wb_c;
                            lam_neg[3] = false;
                        } else if z8 == z0.neg() {
                            w0[3] = w0_c;
                            wb[3] = wb_c;
                            lam_neg[3] = true;
                        } else {
                            fast_ok = false;
                        }
                    }
                    let mut u_arr_g_lazy = [[F2::ZERO; 16]; 3];
                    if fast_ok {
                        for j in 0..3 {
                            let bit = 1usize << j;
                            let w_lazy = hadamard_16_lazy(sqr_16_push(q_cur[j]));
                            let mut z = [F2::ZERO; 16];
                            for i in 0..16 {
                                z[i] = w_lazy[i].sqr_lazy().mul_lazy_canon(inv_a_cur[i]);
                            }
                            let w0_c = w_lazy[0].mul_lazy_canon(F2::ONE);
                            let wb_c = w_lazy[bit].mul_lazy_canon(F2::ONE);
                            if w0_c.is_zero() || wb_c.is_zero() {
                                fast_ok = false;
                                break;
                            } else if z[bit] == z[0] {
                                w0[j] = w0_c;
                                wb[j] = wb_c;
                                lam_neg[j] = false;
                            } else if z[bit] == z[0].neg() {
                                w0[j] = w0_c;
                                wb[j] = wb_c;
                                lam_neg[j] = true;
                            } else {
                                fast_ok = false;
                                break;
                            }
                            let h_lazy = hadamard_16_lazy(z);
                            let target_bit = lam_neg[j] as usize;
                            let mut r_sq = [F2::ZERO; 16];
                            for i in 0..16 {
                                if ((i >> j) & 1) == target_bit {
                                    r_sq[i] = h_lazy[i].mul_lazy_canon(inv_null[i]).sqr();
                                }
                            }
                            u_arr_g_lazy[j] = hadamard_16_lazy(r_sq);
                        }
                    }

                    if fast_ok {
                        let u0s = [
                            u_arr_g_lazy[0][0].mul_lazy_canon(F2::ONE),
                            u_arr_g_lazy[1][0].mul_lazy_canon(F2::ONE),
                            u_arr_g_lazy[2][0].mul_lazy_canon(F2::ONE),
                        ];
                        let inv7 = batch_inv_7([
                            u0s[0], u0s[1], u0s[2],
                            w0[0], w0[1], w0[2], w0[3],
                        ])?;
                        for j in 0..4 {
                            let bit = 1usize << j;
                            let mut sr = wb[j].mul(inv7[3 + j]);
                            if lam_neg[j] {
                                sr = sr.mul_imag_unit();
                            }
                            s_root_g[bit] = sr;
                            inv_s_root[bit] = sr.mul(a0).mul(inv_a_cur[bit]);
                        }
                        let inv_cj = [
                            s_root_g[1].mul(inv7[0]),
                            s_root_g[2].mul(inv7[1]),
                            s_root_g[4].mul(inv7[2]),
                        ];
                        for &i in &[3usize, 5, 6, 9, 10, 12, 7, 11, 13, 14, 15] {
                            let j = i.trailing_zeros() as usize;
                            let prev = i ^ (1 << j);
                            let sr = u_arr_g_lazy[j][prev].mul_lazy_canon(inv_cj[j]).mul(inv_s_root[prev]);
                            s_root_g[i] = sr;
                            inv_s_root[i] = sr.mul(a0).mul(inv_a_cur[i]);
                        }
                    } else {
                        let r_cur = [
                            theta4_double_fast(&inv_null, &inv_a_cur, q_cur[0]),
                            theta4_double_fast(&inv_null, &inv_a_cur, q_cur[1]),
                            theta4_double_fast(&inv_null, &inv_a_cur, q_cur[2]),
                            theta4_double_fast(&inv_null, &inv_a_cur, q_cur[3]),
                        ];
                        let u4: [Theta4D; 4] = [
                            hadamard_16_lazy(sqr_16(r_cur[0])),
                            hadamard_16_lazy(sqr_16(r_cur[1])),
                            hadamard_16_lazy(sqr_16(r_cur[2])),
                            hadamard_16_lazy(sqr_16(r_cur[3])),
                        ];
                        let u0s = [
                            u4[0][0].mul_lazy_canon(F2::ONE),
                            u4[1][0].mul_lazy_canon(F2::ONE),
                            u4[2][0].mul_lazy_canon(F2::ONE),
                            u4[3][0].mul_lazy_canon(F2::ONE),
                        ];
                        let p01 = u0s[0].mul(u0s[1]);
                        let p23 = u0s[2].mul(u0s[3]);
                        let (sq_out, inv_all) = F2::sqrt_batch_4_plus_inv(
                            [
                                a_cur[1].mul(inv_a0),
                                a_cur[2].mul(inv_a0),
                                a_cur[4].mul(inv_a0),
                                a_cur[8].mul(inv_a0),
                            ],
                            p01.mul(p23),
                        )?;
                        for j in 0..4 {
                            let bit = 1usize << j;
                            s_root_g[bit] = sq_out[j];
                            inv_s_root[bit] = sq_out[j].mul(a0).mul(inv_a_cur[bit]);
                            lam_neg[j] = u4[j][bit].mul_lazy_canon(F2::ONE) == u0s[j].neg();
                        }
                        let inv_01 = inv_all.mul(p23);
                        let inv_23 = inv_all.mul(p01);
                        let inv_cj = [
                            s_root_g[1].mul(inv_01.mul(u0s[1])),
                            s_root_g[2].mul(inv_01.mul(u0s[0])),
                            s_root_g[4].mul(inv_23.mul(u0s[3])),
                        ];
                        for &i in &[3usize, 5, 6, 9, 10, 12, 7, 11, 13, 14, 15] {
                            let j = i.trailing_zeros() as usize;
                            let prev = i ^ (1 << j);
                            let sr = u4[j][prev].mul_lazy_canon(inv_cj[j]).mul(inv_s_root[prev]);
                            s_root_g[i] = sr;
                            inv_s_root[i] = sr.mul(a0).mul(inv_a_cur[i]);
                        }
                    }
                } else {
                    // Single final F_{p^2} step (`s == last_fp2_step`): sqrt_batch_4_plus_inv + closed-form diag_phases!
                    let inv_a_cur = batch_inv_16(a_cur)?;
                    let inv_a0 = inv_a_cur[0];
                    let (r_cur, rem_d) = stack.pop().unwrap();
                    debug_assert_eq!(rem_d, 0);
                    let u4: [Theta4D; 4] = [
                        hadamard_16_lazy(sqr_16_push(r_cur[0])),
                        hadamard_16_lazy(sqr_16_push(r_cur[1])),
                        hadamard_16_lazy(sqr_16_push(r_cur[2])),
                        hadamard_16_lazy(sqr_16_push(r_cur[3])),
                    ];
                    let u0s = [
                        u4[0][0].mul_lazy_canon(F2::ONE),
                        u4[1][0].mul_lazy_canon(F2::ONE),
                        u4[2][0].mul_lazy_canon(F2::ONE),
                        u4[3][0].mul_lazy_canon(F2::ONE),
                    ];
                    let p01 = u0s[0].mul(u0s[1]);
                    let p23 = u0s[2].mul(u0s[3]);
                    let (sq_out, inv_all) = F2::sqrt_batch_4_plus_inv(
                        [
                            a_cur[1].mul(inv_a0),
                            a_cur[2].mul(inv_a0),
                            a_cur[4].mul(inv_a0),
                            a_cur[8].mul(inv_a0),
                        ],
                        p01.mul(p23),
                    )?;
                    for j in 0..4 {
                        let bit = 1usize << j;
                        s_root_g[bit] = sq_out[j];
                        inv_s_root[bit] = sq_out[j].mul(a0).mul(inv_a_cur[bit]);
                        lam_neg[j] = u4[j][bit].mul_lazy_canon(F2::ONE) == u0s[j].neg();
                    }
                    let inv_01 = inv_all.mul(p23);
                    let inv_23 = inv_all.mul(p01);
                    let inv_cj = [
                        s_root_g[1].mul(inv_01.mul(u0s[1])),
                        s_root_g[2].mul(inv_01.mul(u0s[0])),
                        s_root_g[4].mul(inv_23.mul(u0s[3])),
                    ];
                    for &i in &[3usize, 5, 6, 9, 10, 12, 7, 11, 13, 14, 15] {
                        let j = i.trailing_zeros() as usize;
                        let prev = i ^ (1 << j);
                        let sr = u4[j][prev].mul_lazy_canon(inv_cj[j]).mul(inv_s_root[prev]);
                        s_root_g[i] = sr;
                        inv_s_root[i] = sr.mul(a0).mul(inv_a_cur[i]);
                    }
                }

                let diag_phases = precompute_diag_phases(lam_neg);
                null_c = hadamard_16(apply_u_phases(&diag_phases, s_root_g));
                let inv_tilde_phased = apply_u_phases(&diag_phases, inv_s_root);

                for node in stack.iter_mut() {
                    for j in 0..4 {
                        let h_lazy = hadamard_16_lazy(sqr_16_push(node.0[j]));
                        node.0[j] = hadamard_16_push(mul_16_lazy_canon(h_lazy, inv_tilde_phased));
                    }
                    node.1 -= 1;
                }
                for pt in p_c.iter_mut() {
                    let h_lazy = hadamard_16_lazy(sqr_16_push(*pt));
                    *pt = hadamard_16_push(mul_16_lazy_canon(h_lazy, inv_tilde_phased));
                }
                for hj in h_c.iter_mut() {
                    *hj = self.f4.push_step_fp4(*hj, &inv_tilde_phased);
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
                    let h_lazy = hadamard_16_lazy(sqr_16_push(pt));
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

/// 1-Pass Forward Challenge Walk + Direct Dual_Ch Recovery!
/// Computes all 64 dual indices in ONE forward pass (eliminates 64 backward Ferrari solves + 1 CZ at X_ch!).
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
    ch_roots.push(t0);
    let mut dual_indices = vec![0u8; l_ch];

    for st_i in 1..l_ch {
        let cands = ferrari_sorted_branches(fa, fb, ftb)?;
        let idx_fwd = (raw_c[st_i] & 3) as usize;
        // Exact dual index at verts[st_i] = position of ftb among sorted({ftb} U (cands \ {cands[idx_fwd]})):
        let mut dual_idx = 0u8;
        for m in 0..4 {
            if m != idx_fwd && cands[m].cmp_canonical(ftb).is_lt() {
                dual_idx += 1;
            }
        }
        dual_indices[l_ch - st_i] = dual_idx;
        let tf = cands[idx_fwd];
        let (an, bn, tbn) = t2_step_with_back(fa, fb, tf)?;
        ch_roots.push(tf);
        fa = an;
        fb = bn;
        ftb = tbn;
    }

    // At X_ch = (fa, fb), ftb is t_backs[l_ch]: find its index among all 5 sorted roots of R_5(X_ch)
    // using ONE Ferrari call (ZERO Cantor-Zassenhaus at X_ch!)
    let cands_ch = ferrari_sorted_branches(fa, fb, ftb)?;
    let mut idx0 = 0usize;
    for m in 0..4 {
        if cands_ch[m].cmp_canonical(ftb).is_lt() {
            idx0 += 1;
        }
    }
    let dual_step0_is4 = idx0 == 4;
    dual_indices[0] = if dual_step0_is4 { 0u8 } else { idx0 as u8 };

    let mut dual_ch_bytes = vec![0u8; (2 * l_ch + 7) / 8];
    for (j, &idx) in dual_indices.iter().enumerate() {
        let bit_pos = 2 * j;
        dual_ch_bytes[bit_pos >> 3] |= (idx & 3) << (bit_pos & 7);
    }
    Some((fa, fb, ch_roots, dual_step0_is4, dual_ch_bytes))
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
    let (mut mid_a, mut mid_b) = (a_com, b_com);
    for (s_idx, &t_s) in ch_roots.iter().enumerate() {
        let (ap, bp, _, phi) = PhiStep::from_step(ac, bc, t_s).expect("PhiStep on ch_roots");
        phi_chain.push(phi);
        ac = ap;
        bc = bp;
        if s_idx == 31 {
            mid_a = ap;
            mid_b = bp;
        }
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
    let mut k_cur_div = pows[base_idx][0].clone();
    if lam_a == 1 {
        k_cur_div = jac.add(&k_cur_div, &pows[shft_idx.0][0]);
    }
    if lam_b == 1 {
        k_cur_div = jac.add(&k_cur_div, &pows[shft_idx.1][0]);
    }

    // Stage 1 (k = 1..32) on X_0 with (1, 1) elimination (only max 3 evals/step!).
    for k in 1..32 {
        let m_pow = l_ch - 1 - k;
        let q_sh = jac.multi_mul_2(
            U256::from_u64(lam_a),
            &pows[shft_idx.0][m_pow],
            U256::from_u64(lam_b),
            &pows[shft_idx.1][m_pow],
        );
        let q_base = jac.add(&pows[base_idx][m_pow], &q_sh);
        let (u, v) = if is_killed_by_prefix(&q_base, k + 1) {
            (0u64, 0u64)
        } else if is_killed_by_prefix(&jac.add(&q_base, h1), k + 1) {
            (0u64, 1u64)
        } else if is_killed_by_prefix(&jac.add(&q_base, h0), k + 1) {
            (1u64, 0u64)
        } else {
            (1u64, 1u64)
        };
        if u == 1 {
            lam_a |= 1u64 << k;
            k_cur_div = jac.add(&k_cur_div, &pows[shft_idx.0][k]);
        }
        if v == 1 {
            lam_b |= 1u64 << k;
            k_cur_div = jac.add(&k_cur_div, &pows[shft_idx.1][k]);
        }
    }

    // Stage 2 (k = 32..64): Push 5 points across phi_0..phi_31 onto X_32, lift to H5Jac(mid_a, mid_b),
    // and evaluate ONLY phi_32..phi_63 (cuts eval_cf calls by 2.5x!), with automatic fallback to X_0!
    let eval_prefix32 = |d_pt: &Div| -> [F2; 4] {
        let mut kc = jac.mumford_to_kummer_cf(d_pt);
        for s_i in 0..32 {
            kc = phi_chain[s_i].eval_cf(kc);
        }
        kc
    };
    let s0_mid_src = &pows[shft_idx.0][32];
    let s1_mid_src = &pows[shft_idx.1][32];
    let kp_32 = eval_prefix32(&k_cur_div);
    let ks0_32 = eval_prefix32(s0_mid_src);
    let ks1_32 = eval_prefix32(s1_mid_src);
    let kps0_32 = eval_prefix32(&jac.add(&k_cur_div, s0_mid_src));
    let kps1_32 = eval_prefix32(&jac.add(&k_cur_div, s1_mid_src));

    let try_lift_3 = |j_mid: &H5Jac| -> Option<(Div, Div, Div)> {
        let p_m = j_mid.kummer_cf_to_mumford(kp_32)?;
        let s0_raw = j_mid.kummer_cf_to_mumford(ks0_32)?;
        let s0_m = if proj_eq4(j_mid.mumford_to_kummer_cf(&j_mid.add(&p_m, &s0_raw)), kps0_32) {
            s0_raw
        } else {
            let ns0 = j_mid.neg(&s0_raw);
            if proj_eq4(j_mid.mumford_to_kummer_cf(&j_mid.add(&p_m, &ns0)), kps0_32) {
                ns0
            } else {
                return None;
            }
        };
        let s1_raw = j_mid.kummer_cf_to_mumford(ks1_32)?;
        let s1_m = if proj_eq4(j_mid.mumford_to_kummer_cf(&j_mid.add(&p_m, &s1_raw)), kps1_32) {
            s1_raw
        } else {
            let ns1 = j_mid.neg(&s1_raw);
            if proj_eq4(j_mid.mumford_to_kummer_cf(&j_mid.add(&p_m, &ns1)), kps1_32) {
                ns1
            } else {
                return None;
            }
        };
        Some((p_m, s0_m, s1_m))
    };

    let mid_lifted = H5Jac::new(mid_a, mid_b, None, None).and_then(|j0| {
        let r6 = j0.roots6;
        if let Some(pts) = try_lift_3(&j0) {
            Some((j0, pts))
        } else {
            let j1 = H5Jac::new(mid_a, mid_b, Some(ctx.params.delta_tw), Some(r6))?;
            let pts = try_lift_3(&j1)?;
            Some((j1, pts))
        }
    });

    if let Some((j_mid, (mut p_mid_cur, s0_mid, s1_mid))) = mid_lifted {
        let mut s0_pows: Vec<Div> = Vec::with_capacity(32);
        let mut s1_pows: Vec<Div> = Vec::with_capacity(32);
        s0_pows.push(s0_mid);
        s1_pows.push(s1_mid);
        for _ in 1..32 {
            let n0 = j_mid.dbl(s0_pows.last().unwrap());
            let n1 = j_mid.dbl(s1_pows.last().unwrap());
            s0_pows.push(n0);
            s1_pows.push(n1);
        }
        let h0_m = &s0_pows[31];
        let h1_m = &s1_pows[31];
        let is_killed_mid = |d_pt: &Div, m_steps: usize| -> bool {
            let mut kc = j_mid.mumford_to_kummer_cf(d_pt);
            for s_i in 0..m_steps {
                kc = phi_chain[32 + s_i].eval_cf(kc);
            }
            is_origin(kc)
        };
        for m in 0..32 {
            let q_base = j_mid.mul_pow2(31 - m, &p_mid_cur);
            let (u, v) = if is_killed_mid(&q_base, m + 1) {
                (0u64, 0u64)
            } else if is_killed_mid(&j_mid.add(&q_base, h1_m), m + 1) {
                (0u64, 1u64)
            } else if is_killed_mid(&j_mid.add(&q_base, h0_m), m + 1) {
                (1u64, 0u64)
            } else {
                (1u64, 1u64)
            };
            if u == 1 {
                lam_a |= 1u64 << (32 + m);
                p_mid_cur = j_mid.add(&p_mid_cur, &s0_pows[m]);
            }
            if v == 1 {
                lam_b |= 1u64 << (32 + m);
                p_mid_cur = j_mid.add(&p_mid_cur, &s1_pows[m]);
            }
        }
    } else {
        for k in 32..l_ch {
            let m_pow = l_ch - 1 - k;
            let q_base = jac.mul_pow2(m_pow, &k_cur_div);
            let (u, v) = if is_killed_by_prefix(&q_base, k + 1) {
                (0u64, 0u64)
            } else if is_killed_by_prefix(&jac.add(&q_base, h1), k + 1) {
                (0u64, 1u64)
            } else if is_killed_by_prefix(&jac.add(&q_base, h0), k + 1) {
                (1u64, 0u64)
            } else {
                (1u64, 1u64)
            };
            if u == 1 {
                lam_a |= 1u64 << k;
                k_cur_div = jac.add(&k_cur_div, &pows[shft_idx.0][k]);
            }
            if v == 1 {
                lam_b |= 1u64 << k;
                k_cur_div = jac.add(&k_cur_div, &pows[shft_idx.1][k]);
            }
        }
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
/// Uses 4-way batched doubling for `pows` (saves 3*k invs!) + projective `multi_mul_4_lut`!
fn jac_4d_dlog_2pow_slice_with_lut(
    jac: &H5Jac,
    basis4: &[Div; 4],
    targets: &[Div],
    k_exp: usize,
) -> (Vec<[U256; 4]>, Option<Vec<Div>>) {
    let mut pows: Vec<Vec<Div>> = vec![Vec::with_capacity(k_exp); 4];
    for r in 0..4 {
        pows[r].push(basis4[r].clone());
    }
    let f4 = jac.g5.c[4];
    let f3 = jac.g5.c[3];
    let f2 = jac.g5.c[2];
    for _ in 1..k_exp {
        let mut all_deg2 = true;
        let mut cur = [[F2::ZERO; 4]; 4];
        for r in 0..4 {
            let d = pows[r].last().unwrap();
            if d.u.len == 3 {
                cur[r] = [d.u.c[0], d.u.c[1], d.v.c[0], if d.v.len > 1 { d.v.c[1] } else { F2::ZERO }];
            } else {
                all_deg2 = false;
                break;
            }
        }
        let mut batched_ok = false;
        if all_deg2 {
            let mut prep = [(F2::ZERO, F2::ZERO, F2::ZERO, F2::ZERO); 4];
            let mut ok = true;
            for r in 0..4 {
                let [u0, u1, v0, v1] = cur[r];
                let tv0 = v0.double();
                let tv1 = v1.double();
                let inv1 = tv1.neg();
                let inv0 = tv0.sub(tv1.mul(u1));
                let rr = tv0.mul(inv0).add(tv1.sqr().mul(u0));
                if rr.is_zero() { ok = false; break; }
                let k2 = f4.sub(u1);
                let k1 = f3.sub(u0).sub(u1.mul(k2));
                let k0 = f2.sub(v1.sqr()).sub(u0.mul(k2)).sub(u1.mul(k1));
                let kp1 = k1.sub(u1.mul(k2)).add(u1.sqr().sub(u0));
                let kp0 = k0.sub(u0.mul(k2)).add(u1.mul(u0));
                let w2_v = inv0.mul(kp0);
                let w3_v = inv1.mul(kp1);
                let sp1 = inv0.add(inv1).mul(kp0.add(kp1)).sub(w2_v).sub(w3_v).sub(u1.mul(w3_v));
                let sp0 = w2_v.sub(u0.mul(w3_v));
                if sp1.is_zero() { ok = false; break; }
                prep[r] = (rr, sp1, sp0, rr.mul(sp1));
            }
            if ok {
                let p01 = prep[0].3.mul(prep[1].3);
                let p23 = prep[2].3.mul(prep[3].3);
                let inv_all = p01.mul(p23).inv();
                let inv_01 = inv_all.mul(p23);
                let inv_23 = inv_all.mul(p01);
                let w1s = [
                    inv_01.mul(prep[1].3),
                    inv_01.mul(prep[0].3),
                    inv_23.mul(prep[3].3),
                    inv_23.mul(prep[2].3),
                ];
                for r in 0..4 {
                    let [u0, u1, v0, v1] = cur[r];
                    let (rr, sp1, sp0, _) = prep[r];
                    let w1 = w1s[r];
                    let w2 = rr.mul(w1);
                    let s1 = sp1.sqr().mul(w1);
                    let w4 = rr.mul(w2);
                    let w5 = w4.sqr();
                    let s00 = sp0.mul(w2);
                    let up1 = s00.double().sub(w5);
                    let up0 = s00.sqr().add(w4.mul(v1).double()).add(w5.mul(u1.double().sub(f4)));
                    let l2 = u1.add(s00);
                    let l1 = u0.add(s00.mul(u1));
                    let l0 = s00.mul(u0);
                    let t = l2.sub(up1);
                    let vp1 = s1.mul(l1.sub(up0).sub(up1.mul(t))).add(v1).neg();
                    let vp0 = s1.mul(l0.sub(up0.mul(t))).add(v0).neg();
                    pows[r].push(Div {
                        u: Poly::from_slice(&[up0, up1, F2::ONE]),
                        v: Poly::from_slice(&[vp0, vp1]),
                    });
                }
                batched_ok = true;
            }
        }
        if !batched_ok {
            for r in 0..4 {
                let nxt = jac.dbl(pows[r].last().unwrap());
                pows[r].push(nxt);
            }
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

    let res: Vec<[U256; 4]> = targets
        .iter()
        .map(|tgt| dlog_rec(jac, &pows, &mut lut_cache, k_exp, tgt, k_exp))
        .collect();
    (res, lut_cache[0].take())
}

fn jac_4d_dlog_2pow_n_with_lut<const N: usize>(
    jac: &H5Jac,
    basis4: &[Div; 4],
    targets: &[Div; N],
    k_exp: usize,
) -> ([[U256; 4]; N], Option<Vec<Div>>) {
    let (v, lut) = jac_4d_dlog_2pow_slice_with_lut(jac, basis4, targets, k_exp);
    (std::array::from_fn(|t| v[t]), lut)
}

fn jac_4d_dlog_2pow_n<const N: usize>(
    jac: &H5Jac,
    basis4: &[Div; 4],
    targets: &[Div; N],
    k_exp: usize,
) -> [[U256; 4]; N] {
    jac_4d_dlog_2pow_n_with_lut(jac, basis4, targets, k_exp).0
}

/// Fast O_5-equivariant 4D discrete log for `[T0, T1, T2, T3]` where `T2 = ±Phi(T0)` or `±Phi_bar(T0)`
/// and `T3` follows the same O_5 action from `T1`!
/// Computes ONLY 2 full 4D dlogs (`T0, T1`), reuses `lut0` (ZERO duplicate `build_lut_4`!),
/// and returns `(cols, lut0)` so callers can also reuse `lut0` for final MSM!
fn jac_4d_dlog_o5_fast_with_lut(
    jac: &H5Jac,
    basis4: &[Div; 4],
    targets: &[Div; 4],
    k_exp: usize,
) -> ([[U256; 4]; 4], Vec<Div>) {
    let mask = U256::mask_bits(k_exp);
    let ([c0, c1], lut0_opt) =
        jac_4d_dlog_2pow_n_with_lut(jac, basis4, &[targets[0].clone(), targets[1].clone()], k_exp);

    // Action of Phi, -Phi, Phi_bar, -Phi_bar on coords [a0, a1, b0, b1] in basis [P, Phi(P), Q, Phi(Q)]:
    let apply_mode = |c: [U256; 4], mode: usize| -> [U256; 4] {
        let phi_pair = |u: U256, v: U256| -> (U256, U256) {
            match mode {
                0 => (v.bitand(mask), u.wrapping_sub(v).bitand(mask)),                  // +Phi
                1 => (v.wrapping_neg().bitand(mask), v.wrapping_sub(u).bitand(mask)),   // -Phi
                2 => (u.wrapping_add(v).wrapping_neg().bitand(mask), u.wrapping_neg().bitand(mask)), // +Phi_bar
                _ => (u.wrapping_add(v).bitand(mask), u.bitand(mask)),                  // -Phi_bar
            }
        };
        let (p0, p1) = phi_pair(c[0], c[1]);
        let (q0, q1) = phi_pair(c[2], c[3]);
        [p0, p1, q0, q1]
    };

    let lut0 = lut0_opt.unwrap_or_else(|| jac.build_lut_4(basis4));
    for mode in 0..4 {
        let c2 = apply_mode(c0, mode);
        if jac.multi_mul_4_lut(c2, &lut0) == targets[2] {
            let c3 = apply_mode(c1, mode);
            if jac.multi_mul_4_lut(c3, &lut0) == targets[3] {
                return ([c0, c1, c2, c3], lut0);
            }
        }
    }
    let [c2, c3] = jac_4d_dlog_2pow_n(jac, basis4, &[targets[2].clone(), targets[3].clone()], k_exp);
    ([c0, c1, c2, c3], lut0)
}

fn pack_header_v2(
    e_ver: usize,
    piv: u8,
    ch_factor: u8,
    orient_idx: usize,
    dual_step0_is4: bool,
) -> u8 {
    let e_off = (e_ver - E_VER_BASE) as u8;
    assert!(e_off == 0 && piv < 4 && ch_factor < 2 && orient_idx < 2);
    let val = (piv << 3) | (ch_factor << 2) | ((orient_idx as u8) << 1) | (dual_step0_is4 as u8);
    assert!(val < 32);
    val
}

/// Precompute canonical O_5-symplectic basis on X_pk for Warm Verify (`PreparedHumbertPk`).
pub fn prepare_pk_basis(
    pk_wire: &[u8],
    params: &CanonicalParams,
) -> Option<(F2, F2, CanonicalBasis)> {
    let (pk_a, pk_b) = deserialize_pk_wire(pk_wire)?;
    let basis = build_canonical_o5_basis(pk_a, pk_b, E_VER_BASE, params)?;
    Some((pk_a, pk_b, basis))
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
    pub gpv_tries: usize,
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
    let mut rng = ShakeRng::new(b"HumbertSign-2D-v4-KeyGen|", seed);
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
    let t_c0 = Timer::now();
    let mut rng = ShakeRng::new(b"HumbertSign-2D-v4-Commit|", nonce);
    let (i_com, qres_com, com_tries) =
        sample_2power_ideal_with_brahma_qlapoti(ctx, &mut rng, F2::NU_RATIO_CAP);
    let (com_a, com_b) = ctx.surf.ideal_to_isogeny_walk(&i_com, F2::E_COM, &ctx.p_bi);
    let (com_jac, com_pows, i_com_1) =
        precompute_com_push_state(ctx, &i_com, F2::E_COM, &qres_com, com_a, com_b);
    let mut aux_rng_seed = [0u8; 32];
    for chunk in aux_rng_seed.chunks_exact_mut(8) {
        chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
    }
    let commit_ms = t_c0.elapsed_ms();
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
) -> Option<(Sig2Dv2, Vec<u8>, SignTimings)> {
    let t_on0 = Timer::now();
    let mut rng_seed = Vec::with_capacity(32 + msg.len());
    rng_seed.extend_from_slice(&com.aux_rng_seed);
    rng_seed.extend_from_slice(msg);
    let mut rng = ShakeRng::new(b"HumbertSign-2D-v4-Online|", &rng_seed);

    let com_a = com.com_a;
    let com_b = com.com_b;

    // ---- S2. SHAKE256 CHALLENGE + DUAL_CH + TWIST-SAFE IsogenyToIdeal ----
    let t_ch0 = Timer::now();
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
    let bar_h_ch = lat_conj(&(h_ch.clone(), BI::one()));
    let o_ch = right_order_of_2pow_ideal(&h_ch, &bar_h_ch, e_ch, &ctx.p_bi);
    let ch_i2i_ms = t_ch0.elapsed_ms();

    // ---- S3. SINGLE 8D LLL ON J = bar(H_ch) * I_sk + ANY ODD alpha1_ch IN H_ch ----
    let t_lll0 = Timer::now();
    let best_ch = find_best_odd_nu_in_ideal(&h_ch, &O5::of_bi(BI::pow2(e_ch)), &ctx.p_bi)
        .expect("odd element in H_ch");
    let (_, v_ch_short, _n_ch, k_u2_ch) = best_ch;
    let u_ch_unit = if k_u2_ch >= 0 {
        O5 { a: BI::one(), b: BI::one() }.pow_u(k_u2_ch as usize)
    } else {
        O5 { a: BI::zero(), b: BI::one() }.pow_u((-k_u2_ch) as usize)
    };
    let alpha1_ch = q_scale_o5_2x(&u_ch_unit, &v_ch_short);

    let target_j_det = BI::pow2(4 * (e_ch + sk.e_sk));
    let mut lat_j = lat_mul_target_det(&bar_h_ch, &(sk.i_sk.clone(), BI::one()), &target_j_det, &ctx.p_bi);
    let mut norm_j = O5::of_bi(BI::pow2(e_ch + sk.e_sk));
    let mut strip_m = 0usize;
    let two_o_ch = lat_scale_int(2, &o_ch);
    let four_o5 = O5::of_bi(BI::from_u64(4));
    while lat_subset(&lat_j, &two_o_ch) {
        lat_j = lat_normalize(&lat_j.0, lat_j.1.shl(1));
        norm_j = norm_j.div_exact(&four_o5).unwrap();
        strip_m += 1;
    }

    let mut gpv_seed = [0u8; 32];
    for chunk in gpv_seed.chunks_exact_mut(8) {
        chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
    }
    let e_ver = E_VER_BASE;
    let sres = find_zk_gpv_resp_and_aux_prime_rs(
        &lat_j.0, &lat_j.1, &norm_j, e_ver, &ctx.p_bi, &gpv_seed,
    )?;
    let gpv_tries = sres.n_cands;
    let q_resp_tr_bits = sres.q_resp.tr().to_f64().max(1.0).log2();
    let lll_8d_ms = t_lll0.elapsed_ms();

    // ---- S4. RANDOM LEFT O_ch-IDEAL I'_aux + BRAHMAGUPTA-O_5 QLAPOTI ON H'_aux_0 ----
    let t_q0 = Timer::now();
    let sqrt_p = ctx.p_bi.to_f64().sqrt();
    let norm_hauxp0 = O5 {
        a: sres.q_aux.a.shl(e_ch),
        b: sres.q_aux.b.shl(e_ch),
    };
    let auxp_pre = AuxpPrecomp::new(&h_ch, e_ch, &o_ch, &sres.q_aux, &sres.q_aux_rat)
        .expect("AuxpPrecomp");
    let mut aux_tries = 0usize;
    let qres_auxp = loop {
        aux_tries += 1;
        let Some(h_auxp_0) = auxp_pre.sample(&ctx.p_bi, &mut rng) else { continue };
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
    let brahma_qlap_ms = t_q0.elapsed_ms();

    // ---- S5. EXACT DUAL-CHALLENGE ELEMENTS mu_pk, mu'_aux + 2x f-STEP 4D-KANI ----
    let t_k20 = Timer::now();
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
    let kani4d_2x_ms = t_k20.elapsed_ms();

    // ---- S6. RECOVER X'_aux, EXPRESS & COMPRESS M, RUN F_ver FOR (ch_factor, orient_idx) ----
    let t_m0 = Timer::now();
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
        let (c_cols, _) = jac_4d_dlog_o5_fast_with_lut(&bpk.jac, &bpk.basis4, &ds_pk, k_bits);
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

                let (a_cols, lut_ap) = jac_4d_dlog_o5_fast_with_lut(&bap.jac, &bap.basis4, &ds_ap, k_bits);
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
                    chosen = Some((a_ap_cand, b_ap_cand, bap, lut_ap, piv, kept_3, m_o5_ver));
                    break 'outer_m;
                }
            }
        }
    }
    let (auxp_a, auxp_b, bap, lut_ap, piv, kept_3, m_o5) =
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
    let basis_m_fver_ms = t_m0.elapsed_ms();
    let online_ms = t_on0.elapsed_ms();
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
        gpv_tries,
        aux_tries,
        e_ver,
        m_com: com.qres_com.m_mult,
        m_aux: qres_auxp.m_mult,
        m_kept_bit_lens,
        q_resp_tr_bits,
    };
    Some((sig, wire, timings))
}

/// Honest full cold Sign (`precompute_commitment` + `sign_online`), automatically
/// retrying with a fresh commitment if the `< 2^{-64}` ZK basis-quality gate ever aborts.
#[inline(never)]
pub fn sign_full(
    ctx: &SignerCtx,
    sk: &SecretKey,
    msg: &[u8],
    nonce: &[u8; 32],
) -> (Sig2Dv2, Vec<u8>, SignTimings) {
    let mut attempt: u32 = 0;
    loop {
        let cur_nonce = if attempt == 0 {
            *nonce
        } else {
            let mut buf = Vec::with_capacity(40);
            buf.extend_from_slice(b"H2Dv4-R|");
            buf.extend_from_slice(nonce);
            buf.extend_from_slice(&attempt.to_le_bytes());
            crate::keccak::shake256_fixed::<32>(&buf)
        };
        let com = precompute_commitment(ctx, &cur_nonce);
        if let Some(res) = sign_online(ctx, sk, &com, msg) {
            return res;
        }
        attempt = attempt.wrapping_add(1);
    }
}

/// Deterministic zero-dependency multi-threaded offline commitment precomputation (`std::thread::scope`):
///   1. Partitions commitment Qlapoti candidate trials deterministically across `n_threads` (lowest-index winner).
///   2. Runs `ideal_to_isogeny_walk`, `evaluate_kani_4d`, and `i_com_1` concurrently!
#[cfg(not(target_arch = "wasm32"))]
#[inline(never)]
pub fn precompute_commitment_mt(
    ctx: &SignerCtx,
    nonce: &[u8; 32],
    n_threads: usize,
) -> PrecompCommitment {
    let nt = n_threads.max(1);
    if nt == 1 {
        return precompute_commitment(ctx, nonce);
    }
    let t_c0 = Timer::now();
    let sqrt_p = ctx.p_bi.to_f64().sqrt();
    let norm_k = O5::of_bi(BI::pow2(F2::E_COM));

    let mut batch_base = 0usize;
    let (i_com, qres_com, com_tries) = loop {
        let mut results: Vec<Option<([Vec8; 8], QlapotiRes)>> = vec![None; nt];
        std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(nt);
            for tid in 0..nt {
                let trial_id = (batch_base + tid) as u64;
                let norm_ref = &norm_k;
                handles.push(s.spawn(move || {
                    let mut seed_buf = [0u8; 40];
                    seed_buf[0..32].copy_from_slice(nonce);
                    seed_buf[32..40].copy_from_slice(&trial_id.to_le_bytes());
                    let mut rng_t = ShakeRng::new(b"HumbertSign-2D-v3-CommitMT|", &seed_buf);
                    let h = random_glue_2power_ideal(&ctx.surf, &ctx.p_bi, &mut rng_t);
                    let best = find_best_odd_nu_in_ideal(&h, norm_ref, &ctx.p_bi)?;
                    if (best.0.to_f64() * 0.5) / sqrt_p > F2::NU_RATIO_CAP {
                        return None;
                    }
                    let qres = qlapoti_o5_brahmagupta_on_nu(
                        &h, norm_ref, &best, F2::PRIME_F, &ctx.p_bi, &ctx.s2s_cache,
                        &ctx.brahma_offs, 10,
                    )?;
                    Some((h, qres))
                }));
            }
            for (tid, h) in handles.into_iter().enumerate() {
                results[tid] = h.join().unwrap();
            }
        });
        if let Some((win_tid, (h, qres))) = results
            .into_iter()
            .enumerate()
            .find_map(|(tid, r)| r.map(|v| (tid, v)))
        {
            break (h, qres, batch_base + win_tid + 1);
        }
        batch_base += nt;
    };

    // Run `ideal_to_isogeny_walk`, `evaluate_kani_4d`, AND `i_com_1` concurrently!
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

    let ((com_a, com_b), kres, i_com_1) = std::thread::scope(|s| {
        let h_walk = s.spawn(|| ctx.surf.ideal_to_isogeny_walk(&i_com, F2::E_COM, &ctx.p_bi));
        let h_kani = s.spawn(|| {
            ctx.kani
                .evaluate_kani_4d(&ctx.surf, &qres_com.n1, &qres_com.theta_2x, &push_pts)
                .expect("4D-Kani for I_com")
        });
        let h_ic1 = s.spawn(|| {
            left_ideal_mul_right_elt(
                &i_com,
                &q_conj_2x(&qres_com.alpha1_k),
                &O5::of_bi(BI::pow2(F2::E_COM)),
                &ctx.p_bi,
            )
            .expect("I_com_1")
        });
        (h_walk.join().unwrap(), h_kani.join().unwrap(), h_ic1.join().unwrap())
    });

    let j123_com = igusa_j123_from_poly(&h5_sextic_coeffs(com_a, com_b)).unwrap();
    let j123_1 = g2_theta_to_rosenhain(kres.th_a1)
        .and_then(|(l, m, n)| igusa_j123_from_poly(&poly_from_rosenhain(l, m, n)));
    let (th_null, th_pts) = if j123_1 == Some(j123_com) {
        (kres.th_a1, &kres.pts_a1)
    } else {
        (kres.th_a2, &kres.pts_a2)
    };

    let mut com_jac = H5Jac::new(com_a, com_b, None, None).unwrap();
    let roots6 = com_jac.roots6;
    let ds = if let Some(d) = lift_kani_7_on_h5(th_null, th_pts, &com_jac) {
        d
    } else {
        com_jac = H5Jac::new(com_a, com_b, Some(ctx.params.delta_tw), Some(roots6)).unwrap();
        lift_kani_7_on_h5(th_null, th_pts, &com_jac).expect("twist lift failed for X_com")
    };
    let mut com_pows: Vec<Vec<Div>> = vec![Vec::with_capacity(l_ch); 4];
    for r in 0..4 {
        com_pows[r].push(ds[r].clone());
        for _ in 1..l_ch {
            let nxt = com_jac.dbl(com_pows[r].last().unwrap());
            com_pows[r].push(nxt);
        }
    }

    let mut aux_rng = ShakeRng::new(b"HumbertSign-2D-v3-AuxSeedMT|", nonce);
    let mut aux_rng_seed = [0u8; 32];
    for chunk in aux_rng_seed.chunks_exact_mut(8) {
        chunk.copy_from_slice(&aux_rng.next_u64().to_le_bytes());
    }
    let commit_ms = t_c0.elapsed_ms();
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

/// Deterministic zero-dependency multi-threaded online signing (`std::thread::scope`):
///   - S3: overlaps `find_best_odd_nu_in_ideal(H_ch)` with `lat_mul(bar(H_ch), I_sk)`.
///   - S4: partitions `auxp` Qlapoti candidate search deterministically across `n_threads` (lowest-index winner).
///   - S5: runs both independent `2^f` 4D-Kani chains (`kres_pk`, `kres_auxp`) in parallel!
///   - S6: overlaps `ds_pk` 4D-DLP with parallel `auxp_cands` canonical basis & 2-bit precheck!
#[cfg(not(target_arch = "wasm32"))]
#[inline(never)]
pub fn sign_online_mt(
    ctx: &SignerCtx,
    sk: &SecretKey,
    com: &PrecompCommitment,
    msg: &[u8],
    n_threads: usize,
) -> Option<(Sig2Dv2, Vec<u8>, SignTimings)> {
    let nt = n_threads.max(1);
    if nt == 1 {
        return sign_online(ctx, sk, com, msg);
    }
    let t_on0 = Timer::now();
    let mut rng_seed = Vec::with_capacity(32 + msg.len());
    rng_seed.extend_from_slice(&com.aux_rng_seed);
    rng_seed.extend_from_slice(msg);

    let com_a = com.com_a;
    let com_b = com.com_b;

    // ---- S2. SHAKE256 CHALLENGE + DUAL_CH + TWIST-SAFE IsogenyToIdeal ----
    let t_ch0 = Timer::now();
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
    let ch_i2i_ms = t_ch0.elapsed_ms();

    // ---- S3. 3-WAY PARALLEL: O_ch + alpha1_ch + J = bar(H_ch) * I_sk + 8D LLL ----
    let t_lll0 = Timer::now();
    let bar_h_ch = lat_conj(&(h_ch.clone(), BI::one()));
    let target_j_det = BI::pow2(4 * (e_ch + sk.e_sk));
    let (o_ch, best_ch, mut lat_j) = std::thread::scope(|s| {
        let h_o = s.spawn(|| right_order_of_2pow_ideal(&h_ch, &bar_h_ch, e_ch, &ctx.p_bi));
        let h_nu = s.spawn(|| {
            find_best_odd_nu_in_ideal(&h_ch, &O5::of_bi(BI::pow2(e_ch)), &ctx.p_bi)
                .expect("odd element in H_ch")
        });
        let h_j = s.spawn(|| {
            lat_mul_target_det(&bar_h_ch, &(sk.i_sk.clone(), BI::one()), &target_j_det, &ctx.p_bi)
        });
        (h_o.join().unwrap(), h_nu.join().unwrap(), h_j.join().unwrap())
    });
    let (_, v_ch_short, _n_ch, k_u2_ch) = best_ch;
    let u_ch_unit = if k_u2_ch >= 0 {
        O5 { a: BI::one(), b: BI::one() }.pow_u(k_u2_ch as usize)
    } else {
        O5 { a: BI::zero(), b: BI::one() }.pow_u((-k_u2_ch) as usize)
    };
    let alpha1_ch = q_scale_o5_2x(&u_ch_unit, &v_ch_short);

    let mut norm_j = O5::of_bi(BI::pow2(e_ch + sk.e_sk));
    let mut strip_m = 0usize;
    let two_o_ch = lat_scale_int(2, &o_ch);
    let four_o5 = O5::of_bi(BI::from_u64(4));
    while lat_subset(&lat_j, &two_o_ch) {
        lat_j = lat_normalize(&lat_j.0, lat_j.1.shl(1));
        norm_j = norm_j.div_exact(&four_o5).unwrap();
        strip_m += 1;
    }

    let mut gpv_in = Vec::with_capacity(24 + rng_seed.len());
    gpv_in.extend_from_slice(b"HumbertSign-2D-v4-GpvMt|");
    gpv_in.extend_from_slice(&rng_seed);
    let gpv_seed = crate::keccak::shake256_fixed::<32>(&gpv_in);
    let e_ver = E_VER_BASE;
    let sres = find_zk_gpv_resp_and_aux_prime_rs(
        &lat_j.0, &lat_j.1, &norm_j, e_ver, &ctx.p_bi, &gpv_seed,
    )?;
    let gpv_tries = sres.n_cands;
    let q_resp_tr_bits = sres.q_resp.tr().to_f64().max(1.0).log2();
    let lll_8d_ms = t_lll0.elapsed_ms();

    // ---- S4. DETERMINISTIC PARALLEL `n_threads` BRAHMAGUPTA-O_5 QLAPOTI ON H'_aux_0 ----
    let t_q0 = Timer::now();
    let sqrt_p = ctx.p_bi.to_f64().sqrt();
    let norm_hauxp0 = O5 {
        a: sres.q_aux.a.shl(e_ch),
        b: sres.q_aux.b.shl(e_ch),
    };
    let auxp_pre = AuxpPrecomp::new(&h_ch, e_ch, &o_ch, &sres.q_aux, &sres.q_aux_rat)
        .expect("AuxpPrecomp");
    let mut batch_base = 0usize;
    let (qres_auxp, aux_tries) = loop {
        let mut results: Vec<Option<QlapotiRes>> = vec![None; nt];
        std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(nt);
            for tid in 0..nt {
                let trial_id = (batch_base + tid) as u64;
                let auxp_ref = &auxp_pre;
                let norm_ref = &norm_hauxp0;
                let seed_ref = &rng_seed;
                handles.push(s.spawn(move || {
                    let mut sbuf = Vec::with_capacity(seed_ref.len() + 8);
                    sbuf.extend_from_slice(seed_ref);
                    sbuf.extend_from_slice(&trial_id.to_le_bytes());
                    let mut rng_t = ShakeRng::new(b"HumbertSign-2D-v3-OnlineMT|", &sbuf);
                    let h_auxp_0 = auxp_ref.sample(&ctx.p_bi, &mut rng_t)?;
                    let best_auxp = find_best_odd_nu_in_ideal(&h_auxp_0, norm_ref, &ctx.p_bi)?;
                    if (best_auxp.0.to_f64() * 0.5) / sqrt_p > F2::NU_RATIO_CAP {
                        return None;
                    }
                    qlapoti_o5_brahmagupta_on_nu(
                        &h_auxp_0, norm_ref, &best_auxp, F2::PRIME_F, &ctx.p_bi, &ctx.s2s_cache,
                        &ctx.brahma_offs, 10,
                    )
                }));
            }
            for (tid, h) in handles.into_iter().enumerate() {
                results[tid] = h.join().unwrap();
            }
        });
        if let Some((win_tid, qr)) = results
            .into_iter()
            .enumerate()
            .find_map(|(tid, r)| r.map(|v| (tid, v)))
        {
            break (qr, batch_base + win_tid + 1);
        }
        batch_base += nt;
    };
    let brahma_qlap_ms = t_q0.elapsed_ms();

    // ---- S5. PARALLEL 2x f-STEP 4D-KANI (`kres_pk` || `kres_auxp`) ----
    let t_k20 = Timer::now();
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
    let (kres_pk, kres_auxp) = std::thread::scope(|s| {
        let h_pk = s.spawn(|| {
            let mut u_pts = Vec::with_capacity(7);
            for p_idx in 0..4 {
                let mut up = ctx.kani.act_o0_on_basis(&ctx.surf, &mu_pk_scaled, p_idx);
                if sh > 0 {
                    up = (ctx.surf.ec_mul_pow2(sh, up.0), ctx.surf.ec_mul_pow2(sh, up.1));
                }
                u_pts.push(up);
            }
            for j in 1..4 {
                u_pts.push((ctx.surf.ec_add(u_pts[0].0, u_pts[j].0), ctx.surf.ec_add(u_pts[0].1, u_pts[j].1)));
            }
            ctx.kani
                .evaluate_kani_4d(&ctx.surf, &sk.qres_sk.n1, &sk.qres_sk.theta_2x, &u_pts)
                .expect("4D-Kani pk")
        });
        let h_ap = s.spawn(|| {
            let mut v_pts = Vec::with_capacity(7);
            for p_idx in 0..4 {
                let mut vp = ctx.kani.act_o0_on_basis(&ctx.surf, &mu_auxp_scaled, p_idx);
                if sh > 0 {
                    vp = (ctx.surf.ec_mul_pow2(sh, vp.0), ctx.surf.ec_mul_pow2(sh, vp.1));
                }
                v_pts.push(vp);
            }
            for j in 1..4 {
                v_pts.push((ctx.surf.ec_add(v_pts[0].0, v_pts[j].0), ctx.surf.ec_add(v_pts[0].1, v_pts[j].1)));
            }
            ctx.kani
                .evaluate_kani_4d(&ctx.surf, &qres_auxp.n1, &qres_auxp.theta_2x, &v_pts)
                .expect("4D-Kani auxp")
        });
        (h_pk.join().unwrap(), h_ap.join().unwrap())
    });
    let kani4d_2x_ms = t_k20.elapsed_ms();

    // ---- S6. PARALLEL BASIS + 4D-DLP + F_ver ----
    let t_m0 = Timer::now();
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

    // Pre-enumerate all (th_ap_k, pts_ap_k, a_ap, b_ap) candidates (typically 2-4 total)
    let auxp_sides = [(kres_auxp.th_a1, &kres_auxp.pts_a1), (kres_auxp.th_a2, &kres_auxp.pts_a2)];
    let mut flat_auxp: Vec<([F2; 4], &Vec<[F2; 4]>, F2, F2)> = Vec::with_capacity(4);
    for (th_ap_k, pts_ap_k) in auxp_sides {
        if let Some((la, ma, na)) = g2_theta_to_rosenhain(th_ap_k) {
            if let Some(abcd_ap) = clebsch_abcd_from_poly(&poly_from_rosenhain(la, ma, na)) {
                for (aa, ba) in invert_clebsch_to_ab_candidates(abcd_ap) {
                    flat_auxp.push((th_ap_k, pts_ap_k, aa, ba));
                }
            }
        }
    }

    // Overlap `pk` 4D-DLP + ALL `auxp` canonical bases & mod-4 pre-lifts concurrently!
    let pk_sides = [(kres_pk.th_a1, &kres_pk.pts_a1), (kres_pk.th_a2, &kres_pk.pts_a2)];
    let (pk_inv_list, prepped_auxp) = std::thread::scope(|s| {
        let h_pk = s.spawn(|| {
            let mut out = Vec::with_capacity(2);
            for (th_pk_k, pts_pk_k) in pk_sides {
                let Some((l, m, n)) = g2_theta_to_rosenhain(th_pk_k) else { continue };
                let Some(j123_pkk) = igusa_j123_from_poly(&poly_from_rosenhain(l, m, n)) else { continue };
                if j123_pkk != sk.j123_pk {
                    continue;
                }
                let Some(ds_pk) = lift_kani_7_on_h5(th_pk_k, pts_pk_k, &bpk.jac) else { continue };
                let (c_cols, _) = jac_4d_dlog_o5_fast_with_lut(&bpk.jac, &bpk.basis4, &ds_pk, k_bits);
                let c_mat: [[U256; 4]; 4] = std::array::from_fn(|r| std::array::from_fn(|c| c_cols[c][r]));
                let Some(c_inv) = mat4_inv_mod_2k(&c_mat, mask_lift) else { continue };
                let c_inv_4: [[U256; 4]; 4] = std::array::from_fn(|r| std::array::from_fn(|c| c_inv[r][c].bitand(mask3)));
                out.push((c_inv, c_inv_4));
            }
            out
        });
        let mut ap_handles = Vec::with_capacity(flat_auxp.len());
        for &(th_ap_k, pts_ap_k, a_ap, b_ap) in &flat_auxp {
            ap_handles.push(s.spawn(move || {
                let bap = build_canonical_o5_basis(a_ap, b_ap, e_ver, &ctx.params)?;
                let ds_ap = lift_kani_7_on_h5(th_ap_k, pts_ap_k, &bap.jac)?;
                let ds_ap_4: [Div; 4] = std::array::from_fn(|i| bap.jac.mul_pow2(k_bits - 2, &ds_ap[i]));
                let a_cols_4 = jac_4d_dlog_2pow_n(&bap.jac, &bap.ord4, &ds_ap_4, 2);
                let a_mat_4: [[U256; 4]; 4] =
                    std::array::from_fn(|r| std::array::from_fn(|c| a_cols_4[c][r]));
                Some((a_ap, b_ap, bap, ds_ap, a_mat_4))
            }));
        }
        let pk_res = h_pk.join().unwrap();
        let ap_res: Vec<_> = ap_handles.into_iter().map(|h| h.join().unwrap()).collect();
        (pk_res, ap_res)
    });

    let mut chosen = None;
    'outer_mt: for (c_inv, c_inv_4) in &pk_inv_list {
        for cand_opt in &prepped_auxp {
            let Some((a_ap_cand, b_ap_cand, bap, ds_ap, a_mat_4)) = cand_opt else { continue };
            let m4_4 = mat4_mul_mod_2k(a_mat_4, c_inv_4, mask3);
            let Some(m_o5_4) = extract_o5_matrix_2x2(&m4_4, mask3) else { continue };
            let det_4 = o5_det_mod(&m_o5_4, mask3);
            if det_4 != exp_det_4 && det_4 != exp_det_gal_4 {
                continue;
            }
            let (a_cols, lut_ap) = jac_4d_dlog_o5_fast_with_lut(&bap.jac, &bap.basis4, ds_ap, k_bits);
            let a_mat: [[U256; 4]; 4] =
                std::array::from_fn(|r| std::array::from_fn(|c| a_cols[c][r]));
            let m4 = mat4_mul_mod_2k(&a_mat, c_inv, mask_lift);
            let Some(m_o5_raw) = extract_o5_matrix_2x2(&m4, mask_lift) else { continue };
            let det = o5_det_mod(&m_o5_raw, mask_lift);
            if det == exp_det || det == exp_det_gal {
                let Some((piv, kept_3)) = compress_o5_matrix(&m_o5_raw, e_ver) else { continue };
                let Some(m_o5_ver) = decompress_o5_matrix(piv, kept_3, e_ver) else { continue };
                chosen = Some((*a_ap_cand, *b_ap_cand, bap, lut_ap, piv, kept_3, m_o5_ver));
                break 'outer_mt;
            }
        }
    }
    let (auxp_a, auxp_b, bap, lut_ap, piv, kept_3, m_o5) =
        chosen.expect("Failed to recover O_5-linear M for Dual-Challenge (MT)!");
    let m_kept_bit_lens = [
        kept_3[0].0.bit_len(),
        kept_3[0].1.bit_len(),
        kept_3[1].0.bit_len(),
        kept_3[1].1.bit_len(),
        kept_3[2].0.bit_len(),
        kept_3[2].1.bit_len(),
    ];
    let m_compressed = pack_3_o5_entries(&kept_3, e_ver);

    let [m00, m01, m10, m11] = m_o5;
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
    .expect("F_ver split check in signer (MT)");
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
    let (ch_factor, orient_idx) = ch_orient.expect("Failed to locate X_ch in split factors (MT)!");
    let hdr = pack_header_v2(e_ver, piv, ch_factor, orient_idx, dual_step0_is4);

    let sig = Sig2Dv2 { hdr, auxp_a, auxp_b, m_compressed, dual_ch: dual_ch_bytes };
    let wire = serialize_sig_wire(&sig);
    let basis_m_fver_ms = t_m0.elapsed_ms();
    let online_ms = t_on0.elapsed_ms();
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
        gpv_tries,
        aux_tries,
        e_ver,
        m_com: com.qres_com.m_mult,
        m_aux: qres_auxp.m_mult,
        m_kept_bit_lens,
        q_resp_tr_bits,
    };
    Some((sig, wire, timings))
}

/// Deterministic zero-dependency multi-threaded full cold Sign (`precompute_commitment_mt` + `sign_online_mt`).
#[cfg(not(target_arch = "wasm32"))]
#[allow(dead_code)]
#[inline(never)]
pub fn sign_full_mt(
    ctx: &SignerCtx,
    sk: &SecretKey,
    msg: &[u8],
    nonce: &[u8; 32],
    n_threads: usize,
) -> (Sig2Dv2, Vec<u8>, SignTimings) {
    let mut attempt: u32 = 0;
    loop {
        let cur_nonce = if attempt == 0 {
            *nonce
        } else {
            let mut buf = Vec::with_capacity(40);
            buf.extend_from_slice(b"H2Dv4-R|");
            buf.extend_from_slice(nonce);
            buf.extend_from_slice(&attempt.to_le_bytes());
            crate::keccak::shake256_fixed::<32>(&buf)
        };
        let com = precompute_commitment_mt(ctx, &cur_nonce, n_threads);
        if let Some(res) = sign_online_mt(ctx, sk, &com, msg, n_threads) {
            return res;
        }
        attempt = attempt.wrapping_add(1);
    }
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
        panic!(
            "Humbert-HD Qlapoti failed on child ideal (e_child={}, n_nus={})",
            e_child,
            top_nus.len()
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


// ============================================================================
// Track Z18 Read-Only White-Box Audit Instrumentation (ZERO behavioral change)
// ============================================================================

pub struct PrecompAudit {
    pub com: PrecompCommitment,
    pub nu_ratio_com: f64,
    pub nu_ratio_com_raw_first: f64,
    pub com_rej_cap: u32,
    pub com_rej_qlap: u32,
}

#[derive(Clone, Debug)]
pub struct SigAuditRecord {
    pub sig_idx: u32,
    pub wire: Vec<u8>,
    pub verify_ok: bool,
    pub hdr: u8,
    pub e_ver: u16,
    pub e_ch: u16,
    pub piv: u8,
    pub ch_factor: u8,
    pub orient_idx: u8,
    pub dual_step0_is4: u8,
    pub strip_m: u8,
    pub sign_restarts: u8,
    pub q_resp_a_mod16: u8,
    pub q_resp_b_mod16: u8,
    pub com_tries: u32,
    pub aux_tries: u32,
    pub gpv_tries: u32,
    pub com_rej_cap: u32,
    pub com_rej_qlap: u32,
    pub aux_rej_cap: u32,
    pub aux_rej_qlap: u32,
    pub nu_ratio_com: f64,
    pub nu_ratio_com_raw_first: f64,
    pub nu_ratio_aux: f64,
    pub nu_ratio_aux_raw_first: f64,
    pub nu_ratio_ch: f64,
    pub q_resp_tr_over_sqrtp: f64,
    pub q_resp_tr_bits: f64,
    pub q_resp_norm_over_p: f64,
    pub q_resp_norm_bits: f64,
    pub q_resp_wedge_u: f64,
    pub max_bstar_sq_over_sqrtp: f64,
    pub total_ms: f64,
    pub gamma_ortho_8d: [f64; 8],
    pub gamma_z_8d: [i64; 8],
    pub m_decompressed_lo64: [u64; 8],
    pub m_decompressed_norm_f64: [f64; 8],
    pub com_ab_bytes: [u8; 104],
    pub ch_ab_bytes: [u8; 104],
}

fn u256_norm_f64(val: U256, n_bits: usize) -> f64 {
    let mut top: u64 = 0;
    let start = n_bits.saturating_sub(53);
    let width = n_bits - start;
    for b in start..n_bits {
        if val.get_bit(b) {
            top |= 1u64 << (b - start);
        }
    }
    (top as f64) * (-(width as f64)).exp2()
}

fn bi_mod16_u8(x: &BI) -> u8 {
    let m16 = BI::from_u64(16);
    let r = x.rem_pos(&m16);
    if r.d.is_empty() { 0 } else { (r.d[0] & 15) as u8 }
}

fn fp2_pair_to_104(a: F2, b: F2) -> [u8; 104] {
    let mut out = [0u8; 104];
    let va = a.to_bytes_vec();
    let vb = b.to_bytes_vec();
    out[0..52].copy_from_slice(&va);
    out[52..104].copy_from_slice(&vb);
    out
}

fn sample_2power_ideal_with_brahma_qlapoti_audit(
    ctx: &SignerCtx,
    rng: &mut ShakeRng,
    nu_ratio_cap: f64,
) -> ([Vec8; 8], QlapotiRes, usize, f64, f64, u32, u32) {
    let sqrt_p = ctx.p_bi.to_f64().sqrt();
    let norm_k = O5::of_bi(BI::pow2(F2::E_COM));
    let mut tries = 0usize;
    let mut first_nu: Option<f64> = None;
    let mut rej_cap = 0u32;
    let mut rej_qlap = 0u32;
    loop {
        tries += 1;
        let h = random_glue_2power_ideal(&ctx.surf, &ctx.p_bi, rng);
        let Some(best) = find_best_odd_nu_in_ideal(&h, &norm_k, &ctx.p_bi) else { continue };
        let nu_r = (best.0.to_f64() * 0.5) / sqrt_p;
        if first_nu.is_none() {
            first_nu = Some(nu_r);
        }
        if nu_r > nu_ratio_cap {
            rej_cap += 1;
            continue;
        }
        if let Some(qres) = qlapoti_o5_brahmagupta_on_nu(
            &h, &norm_k, &best, F2::PRIME_F, &ctx.p_bi, &ctx.s2s_cache, &ctx.brahma_offs, 10,
        ) {
            return (h, qres, tries, nu_r, first_nu.unwrap_or(nu_r), rej_cap, rej_qlap);
        } else {
            rej_qlap += 1;
        }
    }
}

pub fn precompute_commitment_audit(ctx: &SignerCtx, nonce: &[u8; 32]) -> PrecompAudit {
    let t_c0 = Timer::now();
    let mut rng = ShakeRng::new(b"HumbertSign-2D-v4-Commit|", nonce);
    let (i_com, qres_com, com_tries, nu_ratio_com, nu_ratio_com_raw_first, com_rej_cap, com_rej_qlap) =
        sample_2power_ideal_with_brahma_qlapoti_audit(ctx, &mut rng, F2::NU_RATIO_CAP);
    let (com_a, com_b) = ctx.surf.ideal_to_isogeny_walk(&i_com, F2::E_COM, &ctx.p_bi);
    let (com_jac, com_pows, i_com_1) =
        precompute_com_push_state(ctx, &i_com, F2::E_COM, &qres_com, com_a, com_b);
    let mut aux_rng_seed = [0u8; 32];
    for chunk in aux_rng_seed.chunks_exact_mut(8) {
        chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
    }
    let commit_ms = t_c0.elapsed_ms();
    PrecompAudit {
        com: PrecompCommitment {
            qres_com,
            com_a,
            com_b,
            com_jac,
            com_pows,
            i_com_1,
            com_tries,
            commit_ms,
            aux_rng_seed,
        },
        nu_ratio_com,
        nu_ratio_com_raw_first,
        com_rej_cap,
        com_rej_qlap,
    }
}

/// Bit-for-bit identical to `sign_online` (v4), returning full white-box + black-box `SigAuditRecord`.
pub fn sign_online_audit_v4(
    ctx: &SignerCtx,
    sk: &SecretKey,
    pa: &PrecompAudit,
    msg: &[u8],
    sig_idx: u32,
    sign_restarts: u8,
    run_verify: bool,
) -> Option<SigAuditRecord> {
    use crate::humbert_core::o5_signer_core::{
        bi_log2_pos, find_zk_gpv_resp_and_aux_prime_rs_audit, gamma_to_ortho_8d_over_p14,
    };

    let com = &pa.com;
    let t_on0 = Timer::now();
    let mut rng_seed = Vec::with_capacity(32 + msg.len());
    rng_seed.extend_from_slice(&com.aux_rng_seed);
    rng_seed.extend_from_slice(msg);
    let mut rng = ShakeRng::new(b"HumbertSign-2D-v4-Online|", &rng_seed);

    let com_a = com.com_a;
    let com_b = com.com_b;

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
    let bar_h_ch = lat_conj(&(h_ch.clone(), BI::one()));
    let o_ch = right_order_of_2pow_ideal(&h_ch, &bar_h_ch, e_ch, &ctx.p_bi);

    let sqrt_p = ctx.p_bi.to_f64().sqrt();
    let best_ch = find_best_odd_nu_in_ideal(&h_ch, &O5::of_bi(BI::pow2(e_ch)), &ctx.p_bi)
        .expect("odd element in H_ch");
    let nu_ratio_ch = (best_ch.0.to_f64() * 0.5) / sqrt_p;
    let (_, v_ch_short, _n_ch, k_u2_ch) = best_ch;
    let u_ch_unit = if k_u2_ch >= 0 {
        O5 { a: BI::one(), b: BI::one() }.pow_u(k_u2_ch as usize)
    } else {
        O5 { a: BI::zero(), b: BI::one() }.pow_u((-k_u2_ch) as usize)
    };
    let alpha1_ch = q_scale_o5_2x(&u_ch_unit, &v_ch_short);

    let target_j_det = BI::pow2(4 * (e_ch + sk.e_sk));
    let mut lat_j = lat_mul_target_det(&bar_h_ch, &(sk.i_sk.clone(), BI::one()), &target_j_det, &ctx.p_bi);
    let mut norm_j = O5::of_bi(BI::pow2(e_ch + sk.e_sk));
    let mut strip_m = 0usize;
    let two_o_ch = lat_scale_int(2, &o_ch);
    let four_o5 = O5::of_bi(BI::from_u64(4));
    while lat_subset(&lat_j, &two_o_ch) {
        lat_j = lat_normalize(&lat_j.0, lat_j.1.shl(1));
        norm_j = norm_j.div_exact(&four_o5).unwrap();
        strip_m += 1;
    }

    let mut gpv_seed = [0u8; 32];
    for chunk in gpv_seed.chunks_exact_mut(8) {
        chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
    }
    let e_ver = E_VER_BASE;
    let (sres, gpv_info) = find_zk_gpv_resp_and_aux_prime_rs_audit(
        &lat_j.0, &lat_j.1, &norm_j, e_ver, &ctx.p_bi, &gpv_seed,
    )?;

    let gamma_ortho_8d = gamma_to_ortho_8d_over_p14(&sres.gamma_2x, &lat_j.1, &norm_j.a, &ctx.p_bi);
    let n1_sq: f64 = gamma_ortho_8d[0..4].iter().map(|v| v * v).sum();
    let n2_sq: f64 = gamma_ortho_8d[4..8].iter().map(|v| v * v).sum();
    let log2_p = bi_log2_pos(&ctx.p_bi);
    let q_resp_tr_bits = bi_log2_pos(&sres.q_resp.tr());
    let q_resp_norm_bits = bi_log2_pos(&sres.q_resp.norm());
    let q_resp_tr_over_sqrtp = (q_resp_tr_bits - 0.5 * log2_p).exp2();
    let q_resp_norm_over_p = (q_resp_norm_bits - log2_p).exp2();
    let q_resp_wedge_u = n1_sq / (n1_sq + n2_sq);
    debug_assert!(
        ((n1_sq + n2_sq) - q_resp_tr_over_sqrtp).abs() / q_resp_tr_over_sqrtp < 1e-8,
        "gamma_ortho_8d isometry mismatch!"
    );

    let norm_hauxp0 = O5 {
        a: sres.q_aux.a.shl(e_ch),
        b: sres.q_aux.b.shl(e_ch),
    };
    let auxp_pre = AuxpPrecomp::new(&h_ch, e_ch, &o_ch, &sres.q_aux, &sres.q_aux_rat)
        .expect("AuxpPrecomp");
    let mut aux_tries = 0usize;
    let mut aux_first_nu: Option<f64> = None;
    let mut aux_rej_cap = 0u32;
    let mut aux_rej_qlap = 0u32;
    let (qres_auxp, nu_ratio_aux) = loop {
        aux_tries += 1;
        let Some(h_auxp_0) = auxp_pre.sample(&ctx.p_bi, &mut rng) else { continue };
        let Some(best_auxp) = find_best_odd_nu_in_ideal(&h_auxp_0, &norm_hauxp0, &ctx.p_bi)
        else { continue };
        let nu_r = (best_auxp.0.to_f64() * 0.5) / sqrt_p;
        if aux_first_nu.is_none() {
            aux_first_nu = Some(nu_r);
        }
        if nu_r > F2::NU_RATIO_CAP {
            aux_rej_cap += 1;
            continue;
        }
        if let Some(qr) = qlapoti_o5_brahmagupta_on_nu(
            &h_auxp_0, &norm_hauxp0, &best_auxp, F2::PRIME_F, &ctx.p_bi, &ctx.s2s_cache,
            &ctx.brahma_offs, 10,
        ) {
            break (qr, nu_r);
        } else {
            aux_rej_qlap += 1;
        }
    };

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

    let bpk: &CanonicalBasis = &sk.cached_pk_basis;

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
        let (c_cols, _) = jac_4d_dlog_o5_fast_with_lut(&bpk.jac, &bpk.basis4, &ds_pk, k_bits);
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

                let (a_cols, lut_ap) = jac_4d_dlog_o5_fast_with_lut(&bap.jac, &bap.basis4, &ds_ap, k_bits);
                let a_mat: [[U256; 4]; 4] =
                    std::array::from_fn(|r| std::array::from_fn(|c| a_cols[c][r]));
                let m4 = mat4_mul_mod_2k(&a_mat, &c_inv, mask_lift);
                let Some(m_o5_raw) = extract_o5_matrix_2x2(&m4, mask_lift) else { continue };
                let det = o5_det_mod(&m_o5_raw, mask_lift);
                if det == exp_det || det == exp_det_gal {
                    let Some((piv, kept_3)) = compress_o5_matrix(&m_o5_raw, e_ver)
                    else { continue };
                    let Some(m_o5_ver) = decompress_o5_matrix(piv, kept_3, e_ver)
                    else { continue };
                    chosen = Some((a_ap_cand, b_ap_cand, bap, lut_ap, piv, kept_3, m_o5_ver));
                    break 'outer_m;
                }
            }
        }
    }
    let (auxp_a, auxp_b, bap, lut_ap, piv, kept_3, m_o5) =
        chosen.expect("Failed to recover O_5-linear M for Dual-Challenge!");
    let m_compressed = pack_3_o5_entries(&kept_3, e_ver);

    let [m00, m01, m10, m11] = m_o5;
    let mask_e = U256::mask_bits(e_ver);
    let m_entries_e = [
        m00.0.bitand(mask_e), m00.1.bitand(mask_e),
        m01.0.bitand(mask_e), m01.1.bitand(mask_e),
        m10.0.bitand(mask_e), m10.1.bitand(mask_e),
        m11.0.bitand(mask_e), m11.1.bitand(mask_e),
    ];
    let m_decompressed_lo64: [u64; 8] = std::array::from_fn(|i| m_entries_e[i].0[0]);
    let m_decompressed_norm_f64: [f64; 8] = std::array::from_fn(|i| u256_norm_f64(m_entries_e[i], e_ver));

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
    let total_ms = com.commit_ms + t_on0.elapsed_ms();

    let verify_ok = if run_verify {
        let sig_dec = deserialize_sig_wire(&wire, l_ch).expect("deserialize sig wire");
        super::kani4d_verifier::verify_humbertsign_2d_v2(
            sk.pk_a,
            sk.pk_b,
            msg,
            &sig_dec,
            l_ch,
            &ctx.params,
            Some(&sk.cached_pk_basis),
        )
        .is_ok()
    } else {
        true
    };

    Some(SigAuditRecord {
        sig_idx,
        wire,
        verify_ok,
        hdr,
        e_ver: e_ver as u16,
        e_ch: e_ch as u16,
        piv,
        ch_factor,
        orient_idx: orient_idx as u8,
        dual_step0_is4: dual_step0_is4 as u8,
        strip_m: strip_m as u8,
        sign_restarts,
        q_resp_a_mod16: bi_mod16_u8(&sres.q_resp.a),
        q_resp_b_mod16: bi_mod16_u8(&sres.q_resp.b),
        com_tries: com.com_tries as u32,
        aux_tries: aux_tries as u32,
        gpv_tries: sres.n_cands as u32,
        com_rej_cap: pa.com_rej_cap,
        com_rej_qlap: pa.com_rej_qlap,
        aux_rej_cap,
        aux_rej_qlap,
        nu_ratio_com: pa.nu_ratio_com,
        nu_ratio_com_raw_first: pa.nu_ratio_com_raw_first,
        nu_ratio_aux,
        nu_ratio_aux_raw_first: aux_first_nu.unwrap_or(nu_ratio_aux),
        nu_ratio_ch,
        q_resp_tr_over_sqrtp,
        q_resp_tr_bits,
        q_resp_norm_over_p,
        q_resp_norm_bits,
        q_resp_wedge_u,
        max_bstar_sq_over_sqrtp: gpv_info.max_bstar_sq_over_sqrtp,
        total_ms,
        gamma_ortho_8d,
        gamma_z_8d: gpv_info.z_8d,
        m_decompressed_lo64,
        m_decompressed_norm_f64,
        com_ab_bytes: fp2_pair_to_104(com_a, com_b),
        ch_ab_bytes: fp2_pair_to_104(ch_a, ch_b),
    })
}

pub fn sign_full_audit_v4(
    ctx: &SignerCtx,
    sk: &SecretKey,
    msg: &[u8],
    nonce: &[u8; 32],
    sig_idx: u32,
    run_verify: bool,
) -> SigAuditRecord {
    let mut attempt: u32 = 0;
    loop {
        let cur_nonce = if attempt == 0 {
            *nonce
        } else {
            let mut buf = Vec::with_capacity(40);
            buf.extend_from_slice(b"H2Dv4-R|");
            buf.extend_from_slice(nonce);
            buf.extend_from_slice(&attempt.to_le_bytes());
            crate::keccak::shake256_fixed::<32>(&buf)
        };
        let pa = precompute_commitment_audit(ctx, &cur_nonce);
        if let Some(rec) = sign_online_audit_v4(ctx, sk, &pa, msg, sig_idx, attempt as u8, run_verify) {
            return rec;
        }
        attempt = attempt.wrapping_add(1);
    }
}

/// Positive-control v3 full signer (plain 8D LLL shortest-prime search, e_ver in {107, 108, 109}).
pub fn sign_full_audit_v3(
    ctx: &SignerCtx,
    sk: &SecretKey,
    bpk_107: &CanonicalBasis,
    bpk_108: &CanonicalBasis,
    msg: &[u8],
    nonce: &[u8; 32],
    sig_idx: u32,
) -> (SigAuditRecord, [Vec8; 8], usize) {
    use crate::humbert_core::o5_signer_core::{
        bi_log2_pos, find_short_resp_and_aux_prime_rs, gamma_to_ortho_8d_over_p14,
    };

    const E_VER_V3_BASE: usize = 107;
    let mut attempt: u32 = 0;
    loop {
        let cur_nonce = if attempt == 0 {
            *nonce
        } else {
            let mut buf = Vec::with_capacity(40);
            buf.extend_from_slice(b"H2Dv3-R|");
            buf.extend_from_slice(nonce);
            buf.extend_from_slice(&attempt.to_le_bytes());
            crate::keccak::shake256_fixed::<32>(&buf)
        };
        let pa = precompute_commitment_audit(ctx, &cur_nonce);
        let com = &pa.com;
        let t_on0 = Timer::now();
        let mut rng_seed = Vec::with_capacity(32 + msg.len());
        rng_seed.extend_from_slice(&com.aux_rng_seed);
        rng_seed.extend_from_slice(msg);
        let mut rng = ShakeRng::new(b"HumbertSign-2D-v4-Online|", &rng_seed);

        let com_a = com.com_a;
        let com_b = com.com_b;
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
        let bar_h_ch = lat_conj(&(h_ch.clone(), BI::one()));
        let o_ch = right_order_of_2pow_ideal(&h_ch, &bar_h_ch, e_ch, &ctx.p_bi);

        let sqrt_p = ctx.p_bi.to_f64().sqrt();
        let best_ch = find_best_odd_nu_in_ideal(&h_ch, &O5::of_bi(BI::pow2(e_ch)), &ctx.p_bi)
            .expect("odd element in H_ch");
        let nu_ratio_ch = (best_ch.0.to_f64() * 0.5) / sqrt_p;
        let (_, v_ch_short, _n_ch, k_u2_ch) = best_ch;
        let u_ch_unit = if k_u2_ch >= 0 {
            O5 { a: BI::one(), b: BI::one() }.pow_u(k_u2_ch as usize)
        } else {
            O5 { a: BI::zero(), b: BI::one() }.pow_u((-k_u2_ch) as usize)
        };
        let alpha1_ch = q_scale_o5_2x(&u_ch_unit, &v_ch_short);

        let target_j_det = BI::pow2(4 * (e_ch + sk.e_sk));
        let mut lat_j = lat_mul_target_det(&bar_h_ch, &(sk.i_sk.clone(), BI::one()), &target_j_det, &ctx.p_bi);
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
        for e_try in [E_VER_V3_BASE, E_VER_V3_BASE + 1] {
            if let Some(sr) = find_short_resp_and_aux_prime_rs(
                &lat_j.0, &lat_j.1, &norm_j, e_try, &ctx.p_bi,
            ) {
                e_ver = e_try;
                sres_opt = Some(sr);
                break;
            }
        }
        let Some(sres) = sres_opt else {
            attempt = attempt.wrapping_add(1);
            continue;
        };

        let gamma_ortho_8d = gamma_to_ortho_8d_over_p14(&sres.gamma_2x, &lat_j.1, &norm_j.a, &ctx.p_bi);
        let n1_sq: f64 = gamma_ortho_8d[0..4].iter().map(|v| v * v).sum();
        let n2_sq: f64 = gamma_ortho_8d[4..8].iter().map(|v| v * v).sum();
        let log2_p = bi_log2_pos(&ctx.p_bi);
        let q_resp_tr_bits = bi_log2_pos(&sres.q_resp.tr());
        let q_resp_norm_bits = bi_log2_pos(&sres.q_resp.norm());
        let q_resp_tr_over_sqrtp = (q_resp_tr_bits - 0.5 * log2_p).exp2();
        let q_resp_norm_over_p = (q_resp_norm_bits - log2_p).exp2();
        let q_resp_wedge_u = n1_sq / (n1_sq + n2_sq);

        let norm_hauxp0 = O5 {
            a: sres.q_aux.a.shl(e_ch),
            b: sres.q_aux.b.shl(e_ch),
        };
        let auxp_pre = AuxpPrecomp::new(&h_ch, e_ch, &o_ch, &sres.q_aux, &sres.q_aux_rat)
            .expect("AuxpPrecomp");
        let mut aux_tries = 0usize;
        let mut aux_first_nu: Option<f64> = None;
        let mut aux_rej_cap = 0u32;
        let mut aux_rej_qlap = 0u32;
        let (qres_auxp, nu_ratio_aux) = loop {
            aux_tries += 1;
            let Some(h_auxp_0) = auxp_pre.sample(&ctx.p_bi, &mut rng) else { continue };
            let Some(best_auxp) = find_best_odd_nu_in_ideal(&h_auxp_0, &norm_hauxp0, &ctx.p_bi)
            else { continue };
            let nu_r = (best_auxp.0.to_f64() * 0.5) / sqrt_p;
            if aux_first_nu.is_none() {
                aux_first_nu = Some(nu_r);
            }
            if nu_r > F2::NU_RATIO_CAP {
                aux_rej_cap += 1;
                continue;
            }
            if let Some(qr) = qlapoti_o5_brahmagupta_on_nu(
                &h_auxp_0, &norm_hauxp0, &best_auxp, F2::PRIME_F, &ctx.p_bi, &ctx.s2s_cache,
                &ctx.brahma_offs, 10,
            ) {
                break (qr, nu_r);
            } else {
                aux_rej_qlap += 1;
            }
        };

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
            .expect("4D-Kani pk v3");
        let kres_auxp = ctx
            .kani
            .evaluate_kani_4d(&ctx.surf, &qres_auxp.n1, &qres_auxp.theta_2x, &v_pts)
            .expect("4D-Kani auxp v3");

        let bpk: &CanonicalBasis = if e_ver == E_VER_V3_BASE { bpk_107 } else { bpk_108 };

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
            let (c_cols, _) = jac_4d_dlog_o5_fast_with_lut(&bpk.jac, &bpk.basis4, &ds_pk, k_bits);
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

                    let (a_cols, lut_ap) = jac_4d_dlog_o5_fast_with_lut(&bap.jac, &bap.basis4, &ds_ap, k_bits);
                    let a_mat: [[U256; 4]; 4] =
                        std::array::from_fn(|r| std::array::from_fn(|c| a_cols[c][r]));
                    let m4 = mat4_mul_mod_2k(&a_mat, &c_inv, mask_lift);
                    let Some(m_o5_raw) = extract_o5_matrix_2x2(&m4, mask_lift) else { continue };
                    let det = o5_det_mod(&m_o5_raw, mask_lift);
                    if det == exp_det || det == exp_det_gal {
                        let Some((piv, kept_3)) = compress_o5_matrix(&m_o5_raw, e_ver)
                        else { continue };
                        let Some(m_o5_ver) = decompress_o5_matrix(piv, kept_3, e_ver)
                        else { continue };
                        chosen = Some((a_ap_cand, b_ap_cand, bap, lut_ap, piv, kept_3, m_o5_ver));
                        break 'outer_m;
                    }
                }
            }
        }
        let (auxp_a, auxp_b, bap, lut_ap, piv, kept_3, m_o5) =
            chosen.expect("Failed to recover O_5-linear M for v3!");
        let m_compressed = pack_3_o5_entries(&kept_3, e_ver);

        let [m00, m01, m10, m11] = m_o5;
        let mask_e = U256::mask_bits(e_ver);
        let m_entries_e = [
            m00.0.bitand(mask_e), m00.1.bitand(mask_e),
            m01.0.bitand(mask_e), m01.1.bitand(mask_e),
            m10.0.bitand(mask_e), m10.1.bitand(mask_e),
            m11.0.bitand(mask_e), m11.1.bitand(mask_e),
        ];
        let m_decompressed_lo64: [u64; 8] = std::array::from_fn(|i| m_entries_e[i].0[0]);
        let m_decompressed_norm_f64: [f64; 8] = std::array::from_fn(|i| u256_norm_f64(m_entries_e[i], e_ver));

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
        .expect("F_ver split check in v3 signer");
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
        let (ch_factor, orient_idx) = ch_orient.expect("Failed to locate X_ch in split factors (v3)!");
        let e_off = (e_ver - E_VER_V3_BASE) as u8;
        let hdr = (e_off << 5) | (piv << 3) | (ch_factor << 2) | ((orient_idx as u8) << 1) | (dual_step0_is4 as u8);

        let sig = Sig2Dv2 { hdr, auxp_a, auxp_b, m_compressed, dual_ch: dual_ch_bytes };
        let wire = serialize_sig_wire(&sig);
        let total_ms = com.commit_ms + t_on0.elapsed_ms();

        let rec = SigAuditRecord {
            sig_idx,
            wire,
            verify_ok: true,
            hdr,
            e_ver: e_ver as u16,
            e_ch: e_ch as u16,
            piv,
            ch_factor,
            orient_idx: orient_idx as u8,
            dual_step0_is4: dual_step0_is4 as u8,
            strip_m: strip_m as u8,
            sign_restarts: attempt as u8,
            q_resp_a_mod16: bi_mod16_u8(&sres.q_resp.a),
            q_resp_b_mod16: bi_mod16_u8(&sres.q_resp.b),
            com_tries: com.com_tries as u32,
            aux_tries: aux_tries as u32,
            gpv_tries: sres.n_cands as u32,
            com_rej_cap: pa.com_rej_cap,
            com_rej_qlap: pa.com_rej_qlap,
            aux_rej_cap,
            aux_rej_qlap,
            nu_ratio_com: pa.nu_ratio_com,
            nu_ratio_com_raw_first: pa.nu_ratio_com_raw_first,
            nu_ratio_aux,
            nu_ratio_aux_raw_first: aux_first_nu.unwrap_or(nu_ratio_aux),
            nu_ratio_ch,
            q_resp_tr_over_sqrtp,
            q_resp_tr_bits,
            q_resp_norm_over_p,
            q_resp_norm_bits,
            q_resp_wedge_u,
            max_bstar_sq_over_sqrtp: 0.0,
            total_ms,
            gamma_ortho_8d,
            gamma_z_8d: [0i64; 8],
            m_decompressed_lo64,
            m_decompressed_norm_f64,
            com_ab_bytes: fp2_pair_to_104(com_a, com_b),
            ch_ab_bytes: fp2_pair_to_104(ch_a, ch_b),
        };
        return (rec, h_ch, e_ch);
    }
}

/// Extract exact LLL-reduced 8D orthonormal basis unit directions for both I_sk and right order O_sk.
pub fn extract_secret_key_bases(
    ctx: &SignerCtx,
    sk: &SecretKey,
) -> (([[f64; 8]; 8], [f64; 8]), ([[f64; 8]; 8], [f64; 8])) {
    use crate::humbert_core::o5_signer_core::lll_basis_ortho_unit_dirs;
    let norm_sk = BI::pow2(sk.e_sk);
    let isk_info = lll_basis_ortho_unit_dirs(&sk.i_sk, &BI::one(), &norm_sk, &ctx.p_bi);
    let bar_sk = lat_conj(&(sk.i_sk.clone(), BI::one()));
    let o_sk = right_order_of_2pow_ideal(&sk.i_sk, &bar_sk, sk.e_sk, &ctx.p_bi);
    let osk_info = lll_basis_ortho_unit_dirs(&o_sk.0, &o_sk.1, &BI::one(), &ctx.p_bi);
    (isk_info, osk_info)
}

#[derive(Clone, Debug)]
pub struct CuspResponseRow {
    pub idx: u32,
    pub v3_ok: bool,
    pub v3_e_ver: u16,
    pub v3_tr_over_sqrtp: f64,
    pub v3_tr_bits: f64,
    pub v3_norm_over_p: f64,
    pub v3_norm_bits: f64,
    pub v3_wedge_u: f64,
    pub v3_gamma_ortho_8d: [f64; 8],
    pub v4_ok: bool,
    pub v4_gpv_tries: u32,
    pub v4_tr_over_sqrtp: f64,
    pub v4_tr_bits: f64,
    pub v4_norm_over_p: f64,
    pub v4_norm_bits: f64,
    pub v4_wedge_u: f64,
    pub v4_gamma_ortho_8d: [f64; 8],
}

/// Track Z1 positive control: evaluate BOTH v3 (plain LLL) and v4 (Klein-GPV) on the extreme cusp key I_sk = O_0
/// using the exact same real challenge ideals `h_ch` collected during Dataset C1.
pub fn eval_cusp_o0_response(
    ctx: &SignerCtx,
    h_ch: &[Vec8; 8],
    e_ch: usize,
    gpv_seed: &[u8; 32],
    idx: u32,
) -> CuspResponseRow {
    use crate::humbert_core::o5_signer_core::{
        bi_log2_pos, find_short_resp_and_aux_prime_rs, find_zk_gpv_resp_and_aux_prime_rs_audit,
        gamma_to_ortho_8d_over_p14,
    };
    let bar_h_ch = lat_conj(&(h_ch.clone(), BI::one()));
    let norm_j = O5::of_bi(BI::pow2(e_ch));
    let log2_p = bi_log2_pos(&ctx.p_bi);

    // v3 plain LLL on O_0 cusp
    let mut v3_ok = false;
    let mut v3_e_ver = 0u16;
    let mut v3_tr_over_sqrtp = 0.0;
    let mut v3_tr_bits = 0.0;
    let mut v3_norm_over_p = 0.0;
    let mut v3_norm_bits = 0.0;
    let mut v3_wedge_u = 0.0;
    let mut v3_gamma_ortho_8d = [0.0f64; 8];
    for e_try in [107usize, 108usize, 109usize] {
        if let Some(sr) = find_short_resp_and_aux_prime_rs(&bar_h_ch.0, &bar_h_ch.1, &norm_j, e_try, &ctx.p_bi) {
            v3_ok = true;
            v3_e_ver = e_try as u16;
            v3_gamma_ortho_8d = gamma_to_ortho_8d_over_p14(&sr.gamma_2x, &bar_h_ch.1, &norm_j.a, &ctx.p_bi);
            let n1: f64 = v3_gamma_ortho_8d[0..4].iter().map(|v| v * v).sum();
            let n2: f64 = v3_gamma_ortho_8d[4..8].iter().map(|v| v * v).sum();
            v3_tr_bits = bi_log2_pos(&sr.q_resp.tr());
            v3_norm_bits = bi_log2_pos(&sr.q_resp.norm());
            v3_tr_over_sqrtp = (v3_tr_bits - 0.5 * log2_p).exp2();
            v3_norm_over_p = (v3_norm_bits - log2_p).exp2();
            v3_wedge_u = n1 / (n1 + n2);
            break;
        }
    }

    // v4 Klein-GPV on O_0 cusp
    let mut v4_ok = false;
    let mut v4_gpv_tries = 0u32;
    let mut v4_tr_over_sqrtp = 0.0;
    let mut v4_tr_bits = 0.0;
    let mut v4_norm_over_p = 0.0;
    let mut v4_norm_bits = 0.0;
    let mut v4_wedge_u = 0.0;
    let mut v4_gamma_ortho_8d = [0.0f64; 8];
    if let Some((sr, _info)) = find_zk_gpv_resp_and_aux_prime_rs_audit(&bar_h_ch.0, &bar_h_ch.1, &norm_j, E_VER_BASE, &ctx.p_bi, gpv_seed) {
        v4_ok = true;
        v4_gpv_tries = sr.n_cands as u32;
        v4_gamma_ortho_8d = gamma_to_ortho_8d_over_p14(&sr.gamma_2x, &bar_h_ch.1, &norm_j.a, &ctx.p_bi);
        let n1: f64 = v4_gamma_ortho_8d[0..4].iter().map(|v| v * v).sum();
        let n2: f64 = v4_gamma_ortho_8d[4..8].iter().map(|v| v * v).sum();
        v4_tr_bits = bi_log2_pos(&sr.q_resp.tr());
        v4_norm_bits = bi_log2_pos(&sr.q_resp.norm());
        v4_tr_over_sqrtp = (v4_tr_bits - 0.5 * log2_p).exp2();
        v4_norm_over_p = (v4_norm_bits - log2_p).exp2();
        v4_wedge_u = n1 / (n1 + n2);
    }

    CuspResponseRow {
        idx,
        v3_ok,
        v3_e_ver,
        v3_tr_over_sqrtp,
        v3_tr_bits,
        v3_norm_over_p,
        v3_norm_bits,
        v3_wedge_u,
        v3_gamma_ortho_8d,
        v4_ok,
        v4_gpv_tries,
        v4_tr_over_sqrtp,
        v4_tr_bits,
        v4_norm_over_p,
        v4_norm_bits,
        v4_wedge_u,
        v4_gamma_ortho_8d,
    }
}
