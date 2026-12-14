//! Valgrind `ctgrind` Constant-Time Taint-Tracking Probe Across All 14 Hardened Kernel Families.
//!
//! When a C caller poisons `secret_bytes` with `VALGRIND_MAKE_MEM_UNDEFINED`, every single
//! kernel below executes on **genuinely tainted** secret inputs expanded via branchless
//! `Shake256` (`keccak_f1600`) and mixes every output limb into a 32-byte `Shake256` digest
//! so LLVM cannot dead-code-eliminate any computation.
//!
//! Strict invariants enforced across the entire execution path:
//! - `#![forbid(unsafe_code)]`, `0` external crates, `0` hardware `udiv`/`sdiv`, `0` FP instructions.
//! - `0` secret-dependent branches (`if`/`match`), `0` secret-dependent `cmov`/`csel`,
//!   `0` secret-dependent memory addresses, `0` `BI::to_bi()` / `from_bi()` conversions on secrets.
//! - Public protocol parameters (`P251`, `P208`, public primes, loop bounds) are strictly
//!   public; all secret scalars, residues, ideal rows, lattice bases, Gaussian coins, and
//!   `mldsa44` polynomial coefficients derive directly from `secret_bytes`.

#![forbid(unsafe_code)]

use core::hint::black_box;
use std::sync::OnceLock;

use ct_zeroize::Zeroize;

use crate::humbert_core::ct_bigint::{
    ct_cipolla_sqrt_given_t, ct_clz_u64, ct_cornacchia_gauss_divstep, ct_ctz_u64, ct_exp1_q56,
    ct_exp_neg_q56, ct_gcd_odd_divstep, ct_mask_barrier, ct_modinv_divstep,
    ct_saturating_sub_u128, CtFp128, CtI, CtMont320, CtU, CtU256, CtU384, CtU768,
};
use crate::humbert_core::ct_e0::{ct_e0_montgomery_ladder, ct_ec_add_e0, ct_ec_sub_e0, CtEcPt};
use crate::humbert_core::ct_lattice::{
    ct_annihilator_ideal_of_a0_point_64_raw, ct_fixed_lll_dim_2phase, ct_gram_z4, ct_hnf_mod_odd,
    ct_hnf_z8_crt_combine, ct_hnf_z8_mod_pow2, ct_klein_gpv_single_attempt_branchless_batch,
    ct_q_gram_entry_2x, ct_q_mul_2x, ct_q_nrd_2x, CtGpvRng, CtKleinGpvPrecomp, CtPrimeRref8,
};
use crate::humbert_core::field_trait::FieldExt2;
use crate::humbert_core::fp4_limb::{Fp208, Fp208_2, Fp251, Fp251_2};
use crate::humbert_core::p251;
use crate::humbert_core::u256::U256;
use crate::keccak::Shake256;
use crate::mldsa44;

/// Verified 250-bit public prime `2^249 + 521 == 1 (mod 4)` for `CtPrimeRref8` F_q audit.
const Q_PUB_250: [u64; 5] = [
    0x0000_0000_0000_0209u64,
    0,
    0,
    0x0200_0000_0000_0000u64,
    0,
];

/// Verified 295-bit public prime `2^294 + 169 == 1 (mod 4)` for `ct_modinv_divstep` audit.
const M_PUB_295: [u64; 6] = [
    0x0000_0000_0000_00a9u64,
    0,
    0,
    0,
    0x0000_0040_0000_0000u64,
    0,
];

struct PublicE0Fixture {
    surf: p251::e2e_rust_signer::E0Surface,
    kani: p251::e2e_rust_signer::Kani4DEngine,
}

fn public_e0_fixture() -> &'static PublicE0Fixture {
    static FIXTURE: OnceLock<PublicE0Fixture> = OnceLock::new();
    FIXTURE.get_or_init(|| {
        let params = p251::h5_jac_weil::CanonicalParams::new();
        let p_bi = U256(Fp251_2::P_LIMBS).to_bi();
        let surf = p251::e2e_rust_signer::E0Surface::new(&p_bi);
        let kani = p251::e2e_rust_signer::Kani4DEngine::new(&surf, &params);
        PublicE0Fixture { surf, kani }
    })
}

#[inline(always)]
fn next_u64(xof: &mut Shake256) -> u64 {
    u64::from_le_bytes(xof.squeeze_array::<8>())
}

#[inline(always)]
fn absorb_u64(out: &mut Shake256, v: u64) {
    out.absorb(&v.to_le_bytes());
}

#[inline(always)]
fn absorb_u128(out: &mut Shake256, v: u128) {
    out.absorb(&v.to_le_bytes());
}

#[inline(always)]
fn absorb_fp128(out: &mut Shake256, f: CtFp128) {
    absorb_u128(out, f.mant);
    absorb_u64(out, f.exp as u32 as u64);
    absorb_u64(out, f.neg);
    absorb_u64(out, f.is_zero);
}

#[inline]
fn absorb_ctu<const L: usize>(out: &mut Shake256, u: &CtU<L>) {
    for &w in &u.limbs {
        absorb_u64(out, w);
    }
}

#[inline]
fn absorb_cti<const L: usize>(out: &mut Shake256, x: &CtI<L>) {
    for &w in &x.limbs {
        absorb_u64(out, w);
    }
}

/// Pure `CtI<L>` version of `o0_to_2x` (zero `BI`, zero branches).
#[inline]
fn ct_o0_to_2x<const L: usize>(r: &[CtI<L>; 8]) -> [CtI<L>; 8] {
    [
        r[0].ct_shift_left_1().ct_add(&r[6]),
        r[1].ct_shift_left_1().ct_add(&r[7]),
        r[2].ct_shift_left_1().ct_add(&r[4]),
        r[3].ct_shift_left_1().ct_add(&r[5]),
        r[4],
        r[5],
        r[6],
        r[7],
    ]
}

/// Executes all 14 Track Z20 constant-time kernel families on tainted inputs expanded from
/// `secret_bytes` and returns a 32-byte `Shake256` digest over all kernel outputs.
#[inline(never)]
pub fn run_all_ct_kernels(secret_bytes: &[u8]) -> [u8; 32] {
    // Initialize public P251 E_0 fixture BEFORE touching secret bytes.
    let fix = public_e0_fixture();

    let mut in_xof = Shake256::new();
    in_xof.absorb(b"HumbertSign-Z22-ctgrind-v1|");
    in_xof.absorb(secret_bytes);
    in_xof.finalize();

    let mut out_xof = Shake256::new();
    out_xof.absorb(b"HumbertSign-Z22-ctgrind-out|");

    // ------------------------------------------------------------------------
    // 1. CtU<8> / CtI<8> core arithmetic, barrel shifts, divrem, isqrt, inv_mod_pow2
    // ------------------------------------------------------------------------
    {
        let mut a = CtU::<8>::ZERO;
        let mut b = CtU::<8>::ZERO;
        let mut si = CtI::<8>::ZERO;
        for i in 0..4 {
            a.limbs[i] = next_u64(&mut in_xof);
            b.limbs[i] = next_u64(&mut in_xof);
            si.limbs[i] = next_u64(&mut in_xof);
        }
        // Keep b odd & nonzero, si sign-extended in 256 bits (bitwise only -> stays tainted)
        b.limbs[0] |= 1;
        b.limbs[2] |= 1;
        let s_neg_ext = ((si.limbs[3] as i64) >> 63) as u64;
        for i in 4..8 {
            si.limbs[i] = s_neg_ext;
        }
        let sh = next_u64(&mut in_xof) & 63;

        let (sum, carry) = a.ct_add_carry(&b);
        let (diff, borrow) = a.ct_sub_borrow(&b);
        let prod = a.ct_mul(&b);
        let (quo, rem) = a.ct_divrem_fixed(&b, 256);
        let isq = a.ct_isqrt_fixed(128);
        let inv2 = b.ct_inv_mod_pow2(256);
        let shl = a.ct_shl_secret(sh, 6);
        let shr = a.ct_shr_secret(sh, 6);
        let ctz = a.ct_ctz_bits(256);
        let clz0 = ct_clz_u64(a.limbs[0]);
        let ctz0 = ct_ctz_u64(a.limbs[1]);
        let sat = ct_saturating_sub_u128(
            ((a.limbs[1] as u128) << 64) | (a.limbs[0] as u128),
            ((b.limbs[1] as u128) << 64) | (b.limbs[0] as u128),
        );
        let m_sh = si.ct_mul_shifted_u128(
            ((a.limbs[0] as u128) << 64) | (b.limbs[0] as u128),
            sh,
            ct_mask_barrier((sh & 1).wrapping_neg()),
            6,
        );
        let srem = si.ct_rem_pos_fixed(&b, 256);

        absorb_ctu(&mut out_xof, &sum);
        absorb_u64(&mut out_xof, carry);
        absorb_ctu(&mut out_xof, &diff);
        absorb_u64(&mut out_xof, borrow);
        absorb_ctu(&mut out_xof, &prod);
        absorb_ctu(&mut out_xof, &quo);
        absorb_ctu(&mut out_xof, &rem);
        absorb_ctu(&mut out_xof, &isq);
        absorb_ctu(&mut out_xof, &inv2);
        absorb_ctu(&mut out_xof, &shl);
        absorb_ctu(&mut out_xof, &shr);
        absorb_u64(&mut out_xof, ctz ^ clz0 ^ ctz0);
        absorb_u128(&mut out_xof, sat);
        absorb_cti(&mut out_xof, &m_sh);
        absorb_ctu(&mut out_xof, &srem);

        a.zeroize();
        b.zeroize();
        si.zeroize();
    }

    // ------------------------------------------------------------------------
    // 2. CtFp128 pure-integer 128-bit software float (add/sub/mul/div/sqrt/round)
    // ------------------------------------------------------------------------
    {
        let mut xi = CtI::<16>::ZERO;
        let mut yi = CtI::<16>::ZERO;
        for i in 0..8 {
            xi.limbs[i] = next_u64(&mut in_xof);
            yi.limbs[i] = next_u64(&mut in_xof);
        }
        let x_ext = ((xi.limbs[7] as i64) >> 63) as u64;
        for i in 8..16 {
            xi.limbs[i] = x_ext;
        }
        // yi strictly positive & nonzero
        yi.limbs[0] |= 1;
        yi.limbs[7] &= 0x7fff_ffff_ffff_ffff;

        let af = CtFp128::from_cti(&xi);
        let bf = CtFp128::from_cti(&yi);
        let f_add = af.ct_add(bf);
        let f_sub = af.ct_sub(bf);
        let f_mul = af.ct_mul(bf);
        let f_div = af.ct_div(bf);
        let f_sqrt = bf.ct_sqrt();
        let (q_m, q_sh, q_neg, q_fp) = f_div.ct_round_to_shifted_u128(128);
        let (r192, r192_neg) = af.ct_round_to_signed_192([u64::MAX, 1u64 << 56, 0]);
        let (mi, frac_q56) = f_div.ct_round_i64_and_frac_q56();
        let u_q56 = f_sqrt.ct_to_u64_q56();

        absorb_fp128(&mut out_xof, f_add);
        absorb_fp128(&mut out_xof, f_sub);
        absorb_fp128(&mut out_xof, f_mul);
        absorb_fp128(&mut out_xof, f_div);
        absorb_fp128(&mut out_xof, f_sqrt);
        absorb_u128(&mut out_xof, q_m);
        absorb_u64(&mut out_xof, q_sh ^ q_neg ^ r192_neg);
        absorb_fp128(&mut out_xof, q_fp);
        for &w in &r192 {
            absorb_u64(&mut out_xof, w);
        }
        absorb_u64(&mut out_xof, (mi as u64) ^ (frac_q56 as u64) ^ u_q56);

        xi.zeroize();
        yi.zeroize();
    }

    // ------------------------------------------------------------------------
    // 3. Bernstein-Yang divstep: ct_modinv_divstep, ct_gcd_odd_divstep, ct_cornacchia_gauss_divstep
    // ------------------------------------------------------------------------
    {
        let m_pub = CtU384 { limbs: M_PUB_295 };
        let mut a_raw = CtU384::ZERO;
        for i in 0..5 {
            a_raw.limbs[i] = next_u64(&mut in_xof);
        }
        let (_, a_mod) = a_raw.ct_divrem_fixed(&m_pub, 320);
        let (inv_a, inv_ok) = ct_modinv_divstep(&a_mod, &m_pub, 295);

        let mut n_sec = CtU384::ZERO;
        for i in 0..4 {
            n_sec.limbs[i] = next_u64(&mut in_xof);
        }
        n_sec.limbs[0] |= 1;
        n_sec.limbs[3] = (n_sec.limbs[3] & 0x03ff_ffff_ffff_ffff) | (1u64 << 57);
        let g_odd = ct_gcd_odd_divstep(&n_sec, &a_mod, 295);

        let mut n768 = CtU768::ZERO;
        let mut r768 = CtU768::ZERO;
        for i in 0..4 {
            n768.limbs[i] = n_sec.limbs[i];
            r768.limbs[i] = next_u64(&mut in_xof);
        }
        let (_, r0_mod) = r768.ct_divrem_fixed(&n768, 256);
        let (cx, cy, cok) = ct_cornacchia_gauss_divstep(&n768, &r0_mod, 250);

        absorb_ctu(&mut out_xof, &inv_a);
        absorb_u64(&mut out_xof, inv_ok ^ cok);
        absorb_ctu(&mut out_xof, &g_odd);
        absorb_ctu(&mut out_xof, &cx);
        absorb_ctu(&mut out_xof, &cy);

        a_raw.zeroize();
        n_sec.zeroize();
        n768.zeroize();
        r768.zeroize();
    }

    // ------------------------------------------------------------------------
    // 4. CtMont320 + Constant-Time Cipolla Sqrt (tainted modulus, base, AND witness!)
    // ------------------------------------------------------------------------
    {
        let mut q_sec = [0u64; 5];
        for w in q_sec.iter_mut() {
            *w = next_u64(&mut in_xof);
        }
        q_sec[0] |= 1;
        q_sec[4] = (q_sec[4] & 0x0000_0003_ffff_ffff) | (1u64 << 33); // 290-bit odd secret modulus

        let mut q_u6 = CtU384::ZERO;
        q_u6.limbs[..5].copy_from_slice(&q_sec);
        let mut a_u6 = CtU384::ZERO;
        let mut t_u6 = CtU384::ZERO;
        for i in 0..5 {
            a_u6.limbs[i] = next_u64(&mut in_xof);
            t_u6.limbs[i] = next_u64(&mut in_xof);
        }
        let (_, a_red) = a_u6.ct_divrem_fixed(&q_u6, 320);
        let (_, t_red) = t_u6.ct_divrem_fixed(&q_u6, 320);
        let mut a5 = [0u64; 5];
        let mut t5 = [0u64; 5];
        a5.copy_from_slice(&a_red.limbs[..5]);
        t5.copy_from_slice(&t_red.limbs[..5]);

        let mut ctx_m = CtMont320::new(&q_sec);
        let pow_m = ctx_m.pow_ct(&ctx_m.to_mont(&a5), &t5, 290);
        let (cip_r, cip_ok) = ct_cipolla_sqrt_given_t(&ctx_m, &a5, &t5, 290);

        for &w in &pow_m {
            absorb_u64(&mut out_xof, w);
        }
        for &w in &cip_r {
            absorb_u64(&mut out_xof, w);
        }
        absorb_u64(&mut out_xof, cip_ok);

        q_sec.zeroize();
        a5.zeroize();
        t5.zeroize();
        ctx_m.zeroize();
    }

    // ------------------------------------------------------------------------
    // 5. Fp251_2::ct_sqrt & Fp208_2::ct_sqrt (+ inv/mul/sub/neg on tainted elements)
    // ------------------------------------------------------------------------
    {
        let mut c0_raw = [0u64; 4];
        let mut c1_raw = [0u64; 4];
        for i in 0..4 {
            c0_raw[i] = next_u64(&mut in_xof);
            c1_raw[i] = next_u64(&mut in_xof);
        }
        let x251 = Fp251_2 {
            c0: Fp251::reduce_4limb(c0_raw),
            c1: Fp251::reduce_4limb(c1_raw),
        };
        let sq251 = x251.sqr();
        let (r251_a, ok251_a) = x251.ct_sqrt();
        let (r251_b, ok251_b) = sq251.ct_sqrt();
        let inv251 = x251.inv();

        let x208 = Fp208_2 {
            c0: Fp208::reduce_4limb(c0_raw),
            c1: Fp208::reduce_4limb(c1_raw),
        };
        let sq208 = x208.sqr();
        let (r208_a, ok208_a) = x208.ct_sqrt();
        let (r208_b, ok208_b) = sq208.ct_sqrt();

        for pt in [r251_a, r251_b, inv251] {
            for &w in &pt.c0.limbs {
                absorb_u64(&mut out_xof, w);
            }
            for &w in &pt.c1.limbs {
                absorb_u64(&mut out_xof, w);
            }
        }
        for pt in [r208_a, r208_b] {
            for &w in &pt.c0.limbs {
                absorb_u64(&mut out_xof, w);
            }
            for &w in &pt.c1.limbs {
                absorb_u64(&mut out_xof, w);
            }
        }
        absorb_u64(&mut out_xof, ok251_a ^ ok251_b ^ ok208_a ^ ok208_b);
        c0_raw.zeroize();
        c1_raw.zeroize();
    }

    // ------------------------------------------------------------------------
    // 6. 251-bit CT Montgomery ladder + ct_ec_add_e0 + Kani4DEngine::act_o0_on_basis_ct
    // ------------------------------------------------------------------------
    {
        let g1_ct = CtEcPt::from_option(fix.surf.g1);
        let g2_ct = CtEcPt::from_option(fix.surf.g2);
        let mut s1 = [0u64; 4];
        let mut s2 = [0u64; 4];
        for i in 0..4 {
            s1[i] = next_u64(&mut in_xof);
            s2[i] = next_u64(&mut in_xof);
        }
        s1[3] &= (1u64 << 59) - 1;
        s2[3] &= (1u64 << 59) - 1;

        let p1 = ct_e0_montgomery_ladder(s1, g1_ct);
        let p2 = ct_e0_montgomery_ladder(s2, g2_ct);
        let p_sum = ct_ec_add_e0(p1, p2);
        let p_dbl = ct_ec_add_e0(p1, p1);
        let p_sub = ct_ec_sub_e0(p1, p2);

        let mut u_o0 = [[0u64; 4]; 8];
        for row in u_o0.iter_mut() {
            for w in row.iter_mut() {
                *w = next_u64(&mut in_xof);
            }
            row[3] &= (1u64 << 56) - 1; // mod 2^248
        }
        let (q0, q1) = fix.kani.act_o0_on_basis_ct(&fix.surf, &u_o0, 0);

        for pt in [p1, p2, p_sum, p_dbl, p_sub, q0, q1] {
            for &w in &pt.x.c0.limbs {
                absorb_u64(&mut out_xof, w);
            }
            for &w in &pt.x.c1.limbs {
                absorb_u64(&mut out_xof, w);
            }
            for &w in &pt.y.c0.limbs {
                absorb_u64(&mut out_xof, w);
            }
            for &w in &pt.y.c1.limbs {
                absorb_u64(&mut out_xof, w);
            }
            absorb_u64(&mut out_xof, pt.is_inf);
        }
        s1.zeroize();
        s2.zeroize();
        u_o0.zeroize();
    }

    // ------------------------------------------------------------------------
    // 7. CT 8x8 mod-2^247 HNF (`ct_hnf_z8_mod_pow2`)
    // ------------------------------------------------------------------------
    {
        let mut rows_247 = [[CtU256::ZERO; 8]; 8];
        for r in 0..8 {
            for c in 0..8 {
                for l in 0..4 {
                    rows_247[r][c].limbs[l] = next_u64(&mut in_xof);
                }
            }
        }
        let mut h247 = ct_hnf_z8_mod_pow2::<4>(&rows_247, 247);
        for row in &h247 {
            for entry in row {
                absorb_ctu(&mut out_xof, entry);
            }
        }
        rows_247.zeroize();
        h247.zeroize();
    }

    // ------------------------------------------------------------------------
    // 8. CT mod-2^64 Annihilator Ideal (`ct_annihilator_ideal_of_a0_point_64_raw`)
    // ------------------------------------------------------------------------
    {
        let mut coords = [
            next_u64(&mut in_xof) | 1,
            next_u64(&mut in_xof),
            next_u64(&mut in_xof),
            next_u64(&mut in_xof),
        ];
        let mut h_ann = ct_annihilator_ideal_of_a0_point_64_raw(&fix.kani.o0_mats_64, coords);
        for row in &h_ann {
            for entry in row {
                absorb_ctu(&mut out_xof, entry);
            }
        }
        coords.zeroize();
        h_ann.zeroize();
    }

    // ------------------------------------------------------------------------
    // 9 & 10. CT Odd-Modulus 4x4 & 8x8 HNF (`ct_hnf_mod_odd`) + CRT HNF (`ct_hnf_z8_crt_combine`)
    // ------------------------------------------------------------------------
    {
        let mut m_odd = CtU768::ZERO;
        m_odd.limbs[0] = next_u64(&mut in_xof) | 1;
        m_odd.limbs[1] = (next_u64(&mut in_xof) & 0x7fff_ffff_ffff_ffff) | (1u64 << 62); // 127-bit secret odd modulus

        let mut rows4 = [[CtU768::ZERO; 4]; 4];
        for r in 0..4 {
            for c in 0..4 {
                let mut raw = CtU768::ZERO;
                raw.limbs[0] = next_u64(&mut in_xof);
                raw.limbs[1] = next_u64(&mut in_xof);
                rows4[r][c] = raw.ct_divrem_fixed(&m_odd, 128).1;
            }
        }
        let mut h4_odd = ct_hnf_mod_odd::<12, 4>(&rows4, &m_odd, 128);
        for row in &h4_odd {
            for entry in row {
                absorb_ctu(&mut out_xof, entry);
            }
        }

        let mut rows8_odd = [[CtU768::ZERO; 8]; 8];
        let mut rows8_64 = [[CtU256::ZERO; 8]; 8];
        for r in 0..8 {
            for c in 0..8 {
                let mut raw = CtU768::ZERO;
                raw.limbs[0] = next_u64(&mut in_xof);
                raw.limbs[1] = next_u64(&mut in_xof);
                rows8_odd[r][c] = raw.ct_divrem_fixed(&m_odd, 128).1;
                rows8_64[r][c] = CtU256::from_u64(next_u64(&mut in_xof));
            }
        }
        let mut h8_odd = ct_hnf_mod_odd::<12, 8>(&rows8_odd, &m_odd, 128);
        let mut h8_64 = ct_hnf_z8_mod_pow2::<4>(&rows8_64, 64);

        let mut h2_24 = [[CtU::<24>::ZERO; 8]; 8];
        let mut ho_24 = [[CtU::<24>::ZERO; 8]; 8];
        for r in 0..8 {
            for c in 0..8 {
                h2_24[r][c] = h8_64[r][c].resize::<24>();
                ho_24[r][c] = h8_odd[r][c].resize::<24>();
            }
        }
        let m_odd_24 = m_odd.resize::<24>();
        let mut h_crt = ct_hnf_z8_crt_combine::<24>(&h2_24, 64, &ho_24, &m_odd_24, 128);
        for row in &h_crt {
            for entry in row {
                absorb_ctu(&mut out_xof, entry);
            }
        }

        m_odd.zeroize();
        rows4.zeroize();
        h4_odd.zeroize();
        rows8_odd.zeroize();
        rows8_64.zeroize();
        h8_odd.zeroize();
        h8_64.zeroize();
        h2_24.zeroize();
        ho_24.zeroize();
        h_crt.zeroize();
    }

    // ------------------------------------------------------------------------
    // 11. CtPrimeRref8::push_row_raw + finish_hnf_raw (`AuxpPrecomp` F_q RREF)
    // ------------------------------------------------------------------------
    {
        let mut q_u6 = CtU384::ZERO;
        q_u6.limbs[..5].copy_from_slice(&Q_PUB_250);
        let mut rref = CtPrimeRref8::new(&Q_PUB_250, 250);
        for _ in 0..6 {
            let mut row_raw = [[0u64; 5]; 8];
            for entry in row_raw.iter_mut() {
                let mut tmp = CtU384::ZERO;
                for l in 0..4 {
                    tmp.limbs[l] = next_u64(&mut in_xof);
                }
                let (_, rem) = tmp.ct_divrem_fixed(&q_u6, 256);
                entry.copy_from_slice(&rem.limbs[..5]);
            }
            rref.push_row_raw(&row_raw);
            row_raw.zeroize();
        }
        let (mut hq_raw, q_pivs) = rref.finish_hnf_raw();
        absorb_u64(&mut out_xof, q_pivs as u64);
        for row in &hq_raw {
            for entry in row {
                for &w in entry {
                    absorb_u64(&mut out_xof, w);
                }
            }
        }
        hq_raw.zeroize();
        rref.zeroize();
    }

    // ------------------------------------------------------------------------
    // 12 & 13. Oblivious 2-Phase CT 4D & 8D LLL + Pure-Integer Q56/Q60 CT 8D Klein-GPV
    // ------------------------------------------------------------------------
    {
        // (12a) 4D LLL on tainted 128-bit split-lattice basis (exercises Phase A, Phase B, sw%16 rescue, Polish)
        let mut b4 = [[CtI::<16>::ZERO; 4]; 4];
        b4[0][0] = CtI::<16>::from_u(CtU::<16>::pow2(128));
        b4[1][1] = CtI::<16>::from_u(CtU::<16>::pow2(128));
        b4[2][2] = CtI::<16>::ONE;
        b4[3][3] = CtI::<16>::ONE;
        for r in 2..4 {
            for c in 0..2 {
                b4[r][c].limbs[0] = next_u64(&mut in_xof);
                b4[r][c].limbs[1] = next_u64(&mut in_xof);
            }
        }
        let mut g4 = [[CtI::<16>::ZERO; 4]; 4];
        for i in 0..4 {
            for j in i..4 {
                let e = ct_gram_z4::<16>(&b4[i], &b4[j]);
                g4[i][j] = e;
                g4[j][i] = e;
            }
        }
        let (mut br4, mut gr4, mu4, bs4) =
            ct_fixed_lll_dim_2phase::<16, 4>(b4, g4, 6, 16, 4, 2, 800);
        for i in 0..4 {
            for j in 0..4 {
                absorb_cti(&mut out_xof, &br4[i][j]);
                absorb_cti(&mut out_xof, &gr4[i][j]);
                absorb_fp128(&mut out_xof, mu4[i][j]);
            }
            absorb_fp128(&mut out_xof, bs4[i]);
        }
        br4.zeroize();
        gr4.zeroize();

        // (12b) 8D LLL on tainted 247-bit skewed ideal basis + ct_q_mul_2x + ct_q_nrd_2x
        let p_ct20 = CtI::<20>::from_u(CtU::<20>::from_limbs_4(Fp251_2::P_LIMBS));
        let mut h8_in = [[CtI::<20>::ZERO; 8]; 8];
        for i in 0..4 {
            h8_in[i][i] = CtI::<20>::ONE;
            for j in 4..8 {
                h8_in[i][j].limbs[0] = next_u64(&mut in_xof);
                h8_in[i][j].limbs[1] = next_u64(&mut in_xof);
                h8_in[i][j].limbs[2] = next_u64(&mut in_xof);
                h8_in[i][j].limbs[3] = next_u64(&mut in_xof) & ((1u64 << 55) - 1);
            }
        }
        for i in 4..8 {
            h8_in[i][i] = CtI::<20>::from_u(CtU::<20>::pow2(247));
        }
        let mut b8 = [[CtI::<20>::ZERO; 8]; 8];
        for i in 0..8 {
            b8[i] = ct_o0_to_2x(&h8_in[i]);
        }
        let mut g8 = [[CtI::<20>::ZERO; 8]; 8];
        for i in 0..8 {
            for j in i..8 {
                let e = ct_q_gram_entry_2x(&b8[i], &b8[j], &p_ct20);
                g8[i][j] = e;
                g8[j][i] = e;
            }
        }
        let qprod = ct_q_mul_2x(&b8[0], &b8[1], &p_ct20);
        let (qn_a, qn_b) = ct_q_nrd_2x(&b8[0], &p_ct20);
        for c in &qprod {
            absorb_cti(&mut out_xof, c);
        }
        absorb_cti(&mut out_xof, &qn_a);
        absorb_cti(&mut out_xof, &qn_b);

        let (mut br8, mut gr8, mu8, bs8) =
            ct_fixed_lll_dim_2phase::<20, 8>(b8, g8, 6, 18, 4, 4, 890);
        for i in 0..8 {
            for j in 0..8 {
                absorb_cti(&mut out_xof, &br8[i][j]);
                absorb_cti(&mut out_xof, &gr8[i][j]);
                absorb_fp128(&mut out_xof, mu8[i][j]);
            }
            absorb_fp128(&mut out_xof, bs8[i]);
        }

        // (13) Pure-integer Q56/Q60 exp1/exp_neg + CT 8D Klein-GPV single attempt (branchless batch)
        let r0 = next_u64(&mut in_xof);
        let r1 = next_u64(&mut in_xof);
        let xq = next_u64(&mut in_xof) & ((1u64 << 60) - 1);
        let e1 = ct_exp1_q56(r0, r1);
        let en = ct_exp_neg_q56(xq);
        absorb_u64(&mut out_xof, e1 ^ en);

        let p_ct32 = CtI::<32>::from_u(CtU::<32>::from_limbs_4(Fp251_2::P_LIMBS));
        let p_fp = CtFp128::from_cti(&p_ct32);
        let sqrt_p_fp = p_fp.ct_sqrt();
        let scale_den = sqrt_p_fp.ct_scale_pow2(249);
        let c_gs_fp = CtFp128::from_f64_public(131_072.0);
        let s_fac_fp = CtFp128::from_f64_public(1.199_860_516_720_512_2);
        let s_over_p14 = s_fac_fp.ct_mul(c_gs_fp.ct_sqrt());
        let half_fp = CtFp128::ONE.ct_scale_pow2(-1);

        let mut red32 = [[CtI::<32>::ZERO; 8]; 8];
        let mut s_i = [CtFp128::ONE; 8];
        let mut inv_s_i = [CtFp128::ONE; 8];
        let mut half_inv_s2_i = [CtFp128::ONE; 8];
        for i in 0..8 {
            for j in 0..8 {
                red32[i][j] = br8[i][j].resize_signed::<32>();
            }
            // Clamp bs_ratio branchlessly into [1.0, c_gs_fp] so s_i is realistic and finite
            let raw_ratio = bs8[i].ct_div(scale_den);
            let too_lo = ct_mask_barrier(
                raw_ratio.is_zero | raw_ratio.neg | raw_ratio.ct_lt(CtFp128::ONE),
            );
            let r_lo = CtFp128::ct_select(too_lo, CtFp128::ONE, raw_ratio);
            let too_hi = c_gs_fp.ct_lt(r_lo);
            let r_clamped = CtFp128::ct_select(too_hi, c_gs_fp, r_lo);

            let bs_over_p14 = r_clamped.ct_sqrt();
            let si = s_over_p14.ct_div(bs_over_p14);
            let inv_si = CtFp128::ONE.ct_div(si);
            s_i[i] = si;
            inv_s_i[i] = inv_si;
            half_inv_s2_i[i] = half_fp.ct_mul(inv_si).ct_mul(inv_si);
        }

        let pre = CtKleinGpvPrecomp::<32> {
            red: red32,
            mu: mu8,
            s_i,
            inv_s_i,
            half_inv_s2_i,
            p_ct: p_ct32,
            e_norm_den: 247,
            t_min: CtI::<32>::from_u(CtU::<32>::pow2(142)),
            t_max: CtI::<32>::from_u(CtU::<32>::pow2(146)),
            pow2e: CtI::<32>::from_u(CtU::<32>::pow2(147)),
            five_ct: CtI::<32>::from_u64(5),
            three_ct: CtI::<32>::from_u64(3),
            max_bs_ratio: 0.0,
        };
        let mut gpv_seed = in_xof.squeeze_array::<32>();
        let mut gpv_rng = CtGpvRng::new(&gpv_seed);
        let gpv_out = ct_klein_gpv_single_attempt_branchless_batch(&pre, &mut gpv_rng);
        for c in &gpv_out.v {
            absorb_cti(&mut out_xof, c);
        }
        absorb_cti(&mut out_xof, &gpv_out.q_a);
        absorb_cti(&mut out_xof, &gpv_out.q_b);
        absorb_cti(&mut out_xof, &gpv_out.qa_a);
        absorb_cti(&mut out_xof, &gpv_out.qa_b);
        absorb_cti(&mut out_xof, &gpv_out.qa_rat);
        absorb_u64(&mut out_xof, gpv_out.alg_ok_mask);

        gpv_seed.zeroize();
        h8_in.zeroize();
        b8.zeroize();
        g8.zeroize();
        br8.zeroize();
        gr8.zeroize();
    }

    // ------------------------------------------------------------------------
    // 14. ML-DSA-44 constant-time polynomial kernels (chknorm, power2round, decompose, make_hint, NTT)
    // ------------------------------------------------------------------------
    {
        let mut a_poly: mldsa44::Poly = [0i32; mldsa44::N];
        let mut b_poly: mldsa44::Poly = [0i32; mldsa44::N];
        for i in 0..mldsa44::N {
            let w = next_u64(&mut in_xof);
            // Branchless masking into [-GAMMA1, GAMMA1) (zero modulo/div!)
            a_poly[i] = ((w & 0x0003_ffff) as i32) - mldsa44::GAMMA1;
            b_poly[i] = (((w >> 32) & 0x0003_ffff) as i32) - mldsa44::GAMMA1;
        }
        let bad = mldsa44::poly_chknorm_centered(&a_poly, mldsa44::GAMMA1 - mldsa44::BETA) as u64;
        let mut acc = bad;
        for i in 0..mldsa44::N {
            let (p1, p0) = mldsa44::power2round(a_poly[i]);
            let (hi, lo) = mldsa44::decompose(a_poly[i]);
            let h = mldsa44::make_hint(b_poly[i], a_poly[i]) as u64;
            acc ^= ((p1 as u32 as u64) << 32)
                ^ (p0 as u32 as u64)
                ^ ((hi as u32 as u64) << 16)
                ^ (lo as u32 as u64)
                ^ h;
        }
        let mut prod = mldsa44::poly_mul_ntt(&a_poly, &b_poly);
        for &c in &prod {
            acc = acc.rotate_left(7) ^ (c as u32 as u64);
        }
        absorb_u64(&mut out_xof, black_box(acc));
        a_poly.zeroize();
        b_poly.zeroize();
        prod.zeroize();
    }

    in_xof.zeroize();
    let digest = out_xof.squeeze_array::<32>();
    out_xof.zeroize();
    digest
}
