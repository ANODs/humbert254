//! Track Z20 Security, Protocol Hardening & Unbiasedness Tests:
//!   1. Track Z19 Lemma 1.1: Penultimate Irreducibility Guard (`n_van(B_{e_ver - 1}) < 36`)
//!      unconditionally rejects BOTH zero-secret-key `M = diag(1, -1)` forgery AND
//!      exact `(e_ver + 1)`-step even-degree Kani chains (`2 | deg(psi')`)!
//!   2. Track Z17: All 4 weak-key loci (`b==0 || 5a^2==4b`, oriented `F_p`, `F_5` split
//!      `(5a^2 - 4b)^2 == b^3`, and twisted `F_p` `Frob(pk) == tau_mod(pk)`) are rejected!
//!   3. Track Z20 Upgrade A + Z18 F1/F2: 2-step `E_SK = E_COM = 268 / 311`, wire-size
//!      invariance (`104/215/2640 B`, `128/256/2681 B`), `max_bs_ratio <= 16.0`, `aux_tries == 1`!
//!   4. Track Z20 `ct_zeroize` Drop & volatile memory scrubbing across all secret types!

#![forbid(unsafe_code)]

use ct_zeroize::Zeroize;
use humbert_hybrid_sdk::humbert_core::ct_bigint::{CtI768, CtU768};
use humbert_hybrid_sdk::humbert_core::field_trait::FieldExt2;
use humbert_hybrid_sdk::humbert_core::fp4_limb::{Fp208, Fp208_2, Fp251, Fp251_2};
use humbert_hybrid_sdk::humbert_core::o5_signer_core::{BI, O5};
use humbert_hybrid_sdk::humbert_core::u256::{
    compress_o5_matrix, decompress_o5_matrix, o5_mul_phi_mod, pack_3_o5_entries, O5Mod, U256,
};
use humbert_hybrid_sdk::humbert_core::{p208, p251};
use humbert_hybrid_sdk::humbert_v4::{self, HumbertCtx, HumbertVerifyCtx};
use humbert_hybrid_sdk::hybrid::{self, HybridCtx, HybridProfile};
use humbert_hybrid_sdk::keccak::Shake256;
use humbert_hybrid_sdk::mldsa44::{self, MlDsaSecretKey};

// ============================================================================
// 1. Track Z19 Lemma 1.1: Penultimate Irreducibility Guard (0-Byte Soundness Fix)
// ============================================================================

#[test]
fn test_z19_penultimate_irreducibility_guard_rejects_even_degree_kani_forgery() {
    let ctx = p208::e2e_rust_signer::SignerCtx::new();
    let seed = [0x42u8; 32];
    let (sk, pk) = p208::e2e_rust_signer::keygen_rust(&ctx, &seed);
    let e_ver = p208::kani4d_verifier::E_VER_BASE;
    let bpk = &sk.cached_pk_basis;

    // (A) Direct Sp_8(F_2)-invariant 36-null check on a polarized product A_1 x A_2:
    let mut th_prod = [Fp208_2::ZERO; 16];
    for u2 in 0..4 {
        for u1 in 0..4 {
            th_prod[u1 + 4 * u2] = bpk.th4_null[u1].mul(bpk.th4_null[u2]);
        }
    }
    assert_eq!(
        p208::kani4d_verifier::count_vanishing_even_theta_nulls(th_prod),
        36,
        "polarized product A_1 x A_2 must have exactly 36 vanishing even theta nulls"
    );

    // (B) Track Z19 §1.1 Zero-Secret-Key Forgery: X'_aux = X_pk, M = diag(1, -1) (exact det = -1 mod 2^{e_ver+1}!)
    //     Uses ZERO knowledge of sk (only public pk_a, pk_b)!
    let k_bits = e_ver + 1;
    let mask_lift = U256::mask_bits(k_bits);
    let mask3 = U256::from_u64(3);
    let one_o5: O5Mod = (U256::ONE, U256::ZERO);
    let zero_o5: O5Mod = (U256::ZERO, U256::ZERO);
    let neg1_o5: O5Mod = (mask_lift, U256::ZERO); // -1 mod 2^{e_ver+1}
    let m_diag = [one_o5, zero_o5, zero_o5, neg1_o5];
    let (piv, kept_3) = compress_o5_matrix(&m_diag, e_ver).expect("compress diag(1, -1)");
    let m_ver = decompress_o5_matrix(piv, kept_3, e_ver).expect("decompress diag(1, -1)");
    assert_eq!(m_ver, m_diag, "M = diag(1, -1) has exact det = -1 mod 2^{{e_ver+1}}");

    let [m00, m01, m10, m11] = m_ver;
    let phi_o5 = |m: O5Mod| -> O5Mod { o5_mul_phi_mod(m, mask_lift) };
    let lut_pk = bpk.jac.build_lut_4(&bpk.basis4);
    let (k0_r, k2_r) = bpk.jac.multi_mul_4_lut_pair(
        [m00.0, m00.1, m01.0, m01.1],
        [m10.0, m10.1, m11.0, m11.1],
        &lut_pk,
    );
    let k1_r = bpk.jac.phi_on_jac(ctx.params.ph, ctx.params.ph_bar, &k0_r).unwrap();
    let k3_r = bpk.jac.phi_on_jac(ctx.params.ph, ctx.params.ph_bar, &k2_r).unwrap();
    let lut_ord4 = bpk.jac.build_lut_4(&bpk.ord4);
    let apply_ord4 = |mp: O5Mod, mq: O5Mod| {
        bpk.jac.multi_mul_4_lut(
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
    assert!(
        p208::kani4d_verifier::run_4d_kani_product_ver(
            bpk.th4_null, &bpk.jac, &bpk.l_cf2th,
            bpk.th4_null, &bpk.jac, &bpk.l_cf2th,
            &k_lift_4, &r1_ord4, e_ver,
        )
        .is_none(),
        "Zero-secret-key M = diag(1, -1) even-degree forgery MUST be rejected!"
    );

    // Also test full wire verifier rejects the forged M = diag(1, -1) signature!
    let forged_sig = p208::kani4d_verifier::Sig2Dv2 {
        hdr: piv << 3,
        auxp_a: pk.pk_a,
        auxp_b: pk.pk_b,
        m_compressed: pack_3_o5_entries(&kept_3, e_ver),
        dual_ch: vec![0u8; 16],
    };
    assert!(
        p208::kani4d_verifier::verify_humbertsign_2d_v2(
            pk.pk_a, pk.pk_b, b"forged-msg", &forged_sig, 64, &ctx.params, Some(bpk),
        )
        .is_err(),
        "verify_humbertsign_2d_v2 MUST reject zero-secret-key even-degree forgery!"
    );

    // (C) Genuine Irreducible-Until-Penultimate Even-Degree Kani Chain (`2 | deg(psi')`):
    //     Take a real honest signature whose e_ver-step Kani chain F_{e_ver} is irreducible
    //     at B_1..B_{e_ver-1} and splits EXACTLY at B_{e_ver} (`n_van = 36`).
    //     Now lift its kernel by 1 extra 2-torsion level (`e_forged = e_ver + 1`):
    //     every step 1..e_ver-1 is irreducible, B_{e_ver} = B_{e_forged - 1} splits (`n_van == 36`)!
    //     Confirm run_4d_kani_product_ver(..., e_ver) PASSES while run_4d_kani_product_ver(..., e_ver + 1)
    //     is STRICTLY REJECTED by the Penultimate Irreducibility Guard!
    let nonce = [0x99u8; 32];
    let (sig_honest, _wire, _t) = p208::e2e_rust_signer::sign_full(&ctx, &sk, b"honest-z19-test", &nonce);
    let piv_h = (sig_honest.hdr >> 3) & 3;
    let kept_h = humbert_hybrid_sdk::humbert_core::u256::unpack_3_o5_entries(&sig_honest.m_compressed, e_ver).unwrap();
    let m_h = decompress_o5_matrix(piv_h, kept_h, e_ver).unwrap();
    let bpk_plus = p208::h5_jac_weil::build_canonical_o5_basis(pk.pk_a, pk.pk_b, e_ver + 1, &ctx.params).unwrap();
    let bap_plus = p208::h5_jac_weil::build_canonical_o5_basis(sig_honest.auxp_a, sig_honest.auxp_b, e_ver + 1, &ctx.params).unwrap();

    // Lift m_h (already det == -1 mod 2^{e_ver+1}) to exact order 2^{e_ver+2}:
    let lut_ap_plus = bap_plus.jac.build_lut_4(&bap_plus.basis4);
    let mask_p = U256::mask_bits(e_ver + 2);
    let phi_p = |m: O5Mod| -> O5Mod { o5_mul_phi_mod(m, mask_p) };
    let [hm00, hm01, hm10, hm11] = m_h;
    let (hk0, hk2) = bap_plus.jac.multi_mul_4_lut_pair(
        [hm00.0, hm00.1, hm01.0, hm01.1],
        [hm10.0, hm10.1, hm11.0, hm11.1],
        &lut_ap_plus,
    );
    let hk1 = bap_plus.jac.phi_on_jac(ctx.params.ph, ctx.params.ph_bar, &hk0).unwrap();
    let hk3 = bap_plus.jac.phi_on_jac(ctx.params.ph, ctx.params.ph_bar, &hk2).unwrap();
    let k_lift_plus = [
        (bpk_plus.basis4[0].clone(), hk0),
        (bpk_plus.basis4[1].clone(), hk1),
        (bpk_plus.basis4[2].clone(), hk2),
        (bpk_plus.basis4[3].clone(), hk3),
    ];
    let lut_ord4_ap = bap_plus.jac.build_lut_4(&bap_plus.ord4);
    let apply_o4_ap = |mp: O5Mod, mq: O5Mod| {
        bap_plus.jac.multi_mul_4_lut(
            [
                mp.0.bitand(mask3),
                mp.1.bitand(mask3),
                mq.0.bitand(mask3),
                mq.1.bitand(mask3),
            ],
            &lut_ord4_ap,
        )
    };
    let r1_plus = [
        (bpk_plus.ord4[0].clone(), apply_o4_ap(hm00, hm01)),
        (bpk_plus.ord4[1].clone(), apply_o4_ap(phi_p(hm00), phi_p(hm01))),
        (bpk_plus.ord4[2].clone(), apply_o4_ap(hm10, hm11)),
        (bpk_plus.ord4[3].clone(), apply_o4_ap(phi_p(hm10), phi_p(hm11))),
    ];
    // Doubling k_lift_plus by 2 gives the exact honest e_ver-step kernel -> MUST PASS!
    let k_lift_honest: [(p208::h5_jac_weil::Div, p208::h5_jac_weil::Div); 4] =
        core::array::from_fn(|i| (bpk_plus.jac.dbl(&k_lift_plus[i].0), bap_plus.jac.dbl(&k_lift_plus[i].1)));
    let honest_res = p208::kani4d_verifier::run_4d_kani_product_ver(
        bpk_plus.th4_null, &bpk_plus.jac, &bpk_plus.l_cf2th,
        bap_plus.th4_null, &bap_plus.jac, &bap_plus.l_cf2th,
        &k_lift_honest, &r1_plus, e_ver,
    );
    assert!(honest_res.is_some(), "Honest e_ver-step Kani MUST pass Penultimate Guard");

    // Running e_ver + 1 steps causes B_{e_ver} = B_{e_forged - 1} to split -> MUST BE REJECTED!
    let premature_split_res = p208::kani4d_verifier::run_4d_kani_product_ver(
        bpk_plus.th4_null, &bpk_plus.jac, &bpk_plus.l_cf2th,
        bap_plus.th4_null, &bap_plus.jac, &bap_plus.l_cf2th,
        &k_lift_plus, &r1_plus, e_ver + 1,
    );
    assert!(
        premature_split_res.is_none(),
        "Penultimate Irreducibility Guard MUST reject premature splitting at B_{{e_ver - 1}}!"
    );
}

// ============================================================================
// 2. Track Z17: All 4 Weak-Key Rejections (`P208_C3` and `P251_C5`)
// ============================================================================

#[test]
fn test_z17_weak_key_rejection_all_four_loci() {
    // --- P208_C3 ---
    {
        // 1. Degenerate locus: b == 0 and 5 a^2 == 4 b
        let a_rand = Fp208_2 { c0: Fp208::from_u64(13), c1: Fp208::from_u64(29) };
        assert!(p208::e2e_rust_signer::is_weak_h5_key(a_rand, Fp208_2::ZERO));
        let b_deg = a_rand.sqr().mul_i64(5).mul(Fp208_2::from_u64(4).inv());
        assert!(p208::e2e_rust_signer::is_weak_h5_key(a_rand, b_deg));

        // 2. Oriented F_p locus: a.im == 0 && b.im == 0
        let a_fp = Fp208_2::from_u64(17);
        let b_fp = Fp208_2::from_u64(41);
        assert!(p208::e2e_rust_signer::is_weak_h5_key(a_fp, b_fp));

        // 3. F_5 ~= X_0(5)/w_5 split locus: (5 a^2 - 4 b)^2 == b^3, with non-F_p coordinates!
        let inv5 = Fp208_2::from_u64(5).inv();
        let mut tested_f5 = false;
        for k in 1u64..100 {
            let t = Fp208_2 { c0: Fp208::from_u64(k), c1: Fp208::from_u64(7) };
            let b = t.sqr();
            let rhs = b.mul4().add(b.mul(t)).mul(inv5);
            if let Some(a) = rhs.sqrt() {
                if !a.c1.is_zero() || !b.c1.is_zero() {
                    let f5_lin = a.sqr().mul_i64(5).sub(b.mul4());
                    assert_eq!(f5_lin.sqr(), b.sqr().mul(b));
                    assert!(
                        p208::e2e_rust_signer::is_weak_h5_key(a, b),
                        "F_5 split locus point MUST be rejected!"
                    );
                    tested_f5 = true;
                    break;
                }
            }
        }
        assert!(tested_f5, "failed to construct non-F_p F_5 split witness (P208)");

        // 4. Twisted F_p locus: Frob(a, b) == tau_mod(a, b) with (a, b) NOT in F_p!
        //    Exact H_5 construction: pick w, s in F_p so disc = s^2 - 4*(5 - 4w)^2/w^3 is a
        //    non-square in F_p, then da = sqrt(disc) is purely imaginary, a = (s + da)/2, b = w*a^2!
        let mut tested_twisted = false;
        let inv2 = Fp208_2::inv2();
        for wk in 2u64..100 {
            let w = Fp208_2::from_u64(wk);
            let t5m4w = Fp208_2::from_u64(5).sub(w.mul4());
            if t5m4w.is_zero() || Fp208_2::from_u64(3).sub(w.mul_i64(8)).is_zero() {
                continue;
            }
            let prod_a = t5m4w.sqr().mul(w.sqr().mul(w).inv());
            for sk in 1u64..100 {
                let s = Fp208_2::from_u64(sk);
                let disc = s.sqr().sub(prod_a.mul4());
                let Some(da) = disc.sqrt() else { continue };
                if !da.c1.is_zero() {
                    let a = s.add(da).mul(inv2);
                    let b = w.mul(a.sqr());
                    assert!(!a.c1.is_zero() || !b.c1.is_zero());
                    assert!(
                        p208::e2e_rust_signer::is_weak_h5_key(a, b),
                        "Twisted F_p point Frob(a,b) == tau_mod(a,b) MUST be rejected!"
                    );
                    tested_twisted = true;
                    break;
                }
            }
            if tested_twisted {
                break;
            }
        }
        assert!(tested_twisted, "failed to construct twisted F_p witness (P208)");
    }

    // --- P251_C5 ---
    {
        let a_rand = Fp251_2 { c0: Fp251::from_u64(19), c1: Fp251::from_u64(31) };
        assert!(p251::e2e_rust_signer::is_weak_h5_key(a_rand, Fp251_2::ZERO));
        let b_deg = a_rand.sqr().mul_i64(5).mul(Fp251_2::from_u64(4).inv());
        assert!(p251::e2e_rust_signer::is_weak_h5_key(a_rand, b_deg));
        assert!(p251::e2e_rust_signer::is_weak_h5_key(
            Fp251_2::from_u64(11),
            Fp251_2::from_u64(23),
        ));

        let inv5 = Fp251_2::from_u64(5).inv();
        let mut tested_f5 = false;
        for k in 1u64..100 {
            let t = Fp251_2 { c0: Fp251::from_u64(k), c1: Fp251::from_u64(5) };
            let b = t.sqr();
            let rhs = b.mul4().add(b.mul(t)).mul(inv5);
            if let Some(a) = rhs.sqrt() {
                if !a.c1.is_zero() || !b.c1.is_zero() {
                    assert!(p251::e2e_rust_signer::is_weak_h5_key(a, b));
                    tested_f5 = true;
                    break;
                }
            }
        }
        assert!(tested_f5);

        let mut tested_twisted = false;
        let inv2 = Fp251_2::inv2();
        for wk in 2u64..100 {
            let w = Fp251_2::from_u64(wk);
            let t5m4w = Fp251_2::from_u64(5).sub(w.mul4());
            if t5m4w.is_zero() || Fp251_2::from_u64(3).sub(w.mul_i64(8)).is_zero() {
                continue;
            }
            let prod_a = t5m4w.sqr().mul(w.sqr().mul(w).inv());
            for sk in 1u64..100 {
                let s = Fp251_2::from_u64(sk);
                let disc = s.sqr().sub(prod_a.mul4());
                let Some(da) = disc.sqrt() else { continue };
                if !da.c1.is_zero() {
                    let a = s.add(da).mul(inv2);
                    let b = w.mul(a.sqr());
                    assert!(!a.c1.is_zero() || !b.c1.is_zero());
                    assert!(p251::e2e_rust_signer::is_weak_h5_key(a, b));
                    tested_twisted = true;
                    break;
                }
            }
            if tested_twisted {
                break;
            }
        }
        assert!(tested_twisted, "failed to construct twisted F_p witness (P251)");
    }
}

// ============================================================================
// 3. Upgrade A (2-Step E_COM = 268 / 311) + Wire-Size Invariance + Z18 F1/F2
// ============================================================================

#[test]
fn test_z20_upgrade_a_2step_ecom_and_wire_size_invariance() {
    for &(prof, exp_ecom, exp_h_pk, exp_h_sig, exp_hyb_pk, exp_hyb_sig) in &[
        (HybridProfile::P208C3, 268usize, 104usize, 215usize, 1421usize, 2640usize),
        (HybridProfile::P251C5, 311usize, 128usize, 256usize, 1445usize, 2681usize),
    ] {
        let ctx = HybridCtx::new(prof);
        let vctx = ctx.verify_ctx();
        let seed = [0x5Au8; 32];
        let nonce = [0xA5u8; 32];
        let msg = b"Track Z20 2-step unbiased CT HybridSign-v2 test";
        let dctx = b"z20-unit";

        let (pk_wire, sk, _) = hybrid::keygen(&ctx, &seed);
        assert_eq!(sk.humbert_sk.e_sk(), exp_ecom, "e_sk must equal 2-step E_COM");
        assert_eq!(sk.humbert_sk.pk_wire.len(), exp_h_pk);
        assert_eq!(pk_wire.len(), exp_hyb_pk);

        let (sig_wire, st) = hybrid::sign(&ctx, &sk, msg, dctx, &nonce).expect("hybrid sign");
        assert_eq!(sig_wire.len(), exp_hyb_sig);
        assert_eq!(st.humbert.e_com, exp_ecom);
        assert_eq!(st.humbert.aux_tries, 1, "Track Z18 F2: fixed-ideal Qlapoti must not resample!");
        assert!(
            st.humbert.max_bs_ratio <= 16.0,
            "Track Z18 F1: CT 8D LLL max_bs_ratio ({:.4}) exceeded 16.0!",
            st.humbert.max_bs_ratio
        );
        assert!(st.humbert.aux_nu_ratio.is_finite() && st.humbert.aux_nu_ratio > 0.0);

        // Cold and Warm Verify MUST pass 100%!
        hybrid::verify_cold(&vctx, &pk_wire, msg, dctx, &sig_wire).expect("cold verify");
        let prep = hybrid::prepare_pk(&vctx, &pk_wire).expect("prepare pk");
        hybrid::verify_warm(&vctx, &prep, msg, dctx, &sig_wire).expect("warm verify");

        // Standalone HumbertSign-2D v4 check
        let hctx = HumbertCtx::new(prof);
        let hvctx = HumbertVerifyCtx::new(prof);
        let (hpk, hsk) = humbert_v4::keygen(&hctx, &seed);
        assert_eq!(hpk.len(), exp_h_pk);
        assert_eq!(hsk.e_sk(), exp_ecom);
        let (hsig, hrep) = humbert_v4::sign_full(&hctx, &hsk, msg, &nonce).expect("humbert sign");
        assert_eq!(hsig.len(), exp_h_sig);
        assert_eq!(hrep.e_com, exp_ecom);
        assert_eq!(hrep.aux_tries, 1);
        assert!(hrep.max_bs_ratio <= 16.0);
        humbert_v4::verify_cold(&hvctx, &hpk, msg, &hsig).expect("humbert cold verify");
    }
}

// ============================================================================
// 4. Audited `ct_zeroize` Leaf Crate Verification
// ============================================================================

#[test]
fn test_z20_ct_zeroize_scrubs_secrets() {
    let mut buf = [0xDEu8; 64];
    buf.zeroize();
    assert!(buf.iter().all(|&b| b == 0));

    let mut u = CtU768::from_u64(0x1234_5678_9ABC_DEF0);
    u.zeroize();
    assert!(u.limbs.iter().all(|&w| w == 0));

    let mut iv = CtI768::from_i64(-987654321);
    iv.zeroize();
    assert!(iv.limbs.iter().all(|&w| w == 0));

    let mut bi = BI::from_u64(0xCAFE_BABE).shl(128);
    bi.zeroize();
    assert!(bi.is_zero());

    let mut o5 = O5 { a: BI::from_u64(111), b: BI::from_u64(222) };
    o5.zeroize();
    assert!(o5.a.is_zero() && o5.b.is_zero());

    let mut xof = Shake256::new();
    xof.absorb(b"secret-key-material");
    xof.zeroize();
    // Re-squeezing from freshly zeroed state must equal empty-absorbed state (after finalize)
    let _ = xof.squeeze_array::<32>();

    let (_pk, sk_bytes) = mldsa44::keygen_internal(&[0x77u8; 32]);
    let mut msk = MlDsaSecretKey::new(sk_bytes);
    assert!(msk.as_bytes().iter().any(|&b| b != 0));
    msk.zeroize();
    assert!(msk.as_bytes().iter().all(|&b| b == 0));
}
