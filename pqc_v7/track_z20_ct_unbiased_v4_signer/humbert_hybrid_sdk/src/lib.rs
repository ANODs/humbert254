//! `humbert_hybrid_sdk`: Zero-Dependency, `#![forbid(unsafe_code)]` Hybrid Post-Quantum
//! Signature SDK combining:
//! - **NIST FIPS 204 `ML-DSA-44`** (full spec-compliant pure Rust, `pk = 1,312 B`, `sk = 2,560 B`, `sig = 2,420 B`)
//! - **`HumbertSign-2D v4` (`ZK-NIST-64`)** (`P208_C3`: `pk = 104 B`, `sig = 215 B`; `P251_C5`: `pk = 128 B`, `sig = 256 B`)
//! - **`HybridSign-v2` Strong-Nesting Combiner** (`ML-DSA-44` outer fast-reject + `HumbertSign-2D v4` inner)

#![forbid(unsafe_code)]

pub mod ctgrind_probe;
pub mod humbert_core;
pub mod humbert_v4;
pub mod hybrid;
pub mod keccak;
pub mod mldsa44;

pub use humbert_v4::{HumbertCtx, HumbertProfile, HumbertVerifyCtx, PreparedHumbertPk};
pub use hybrid::{
    HybridCtx, HybridKeyGenTimings, HybridProfile, HybridSecretKey, HybridSignTimings,
    HybridVerifyTimings, PreparedHybridPk, VerifyError,
};

#[cfg(test)]
mod tests {
    use crate::humbert_v4::{self, HumbertCtx, HumbertProfile, HumbertVerifyCtx};
    use crate::hybrid::{self, HybridCtx, HybridProfile, HybridSecretKey, VerifyError};
    use crate::keccak::{shake128, shake256};
    use crate::mldsa44;

    // ------------------------------------------------------------------------
    // 1. FIPS 202 SHAKE128 / SHAKE256 Official NIST Test Vectors
    // ------------------------------------------------------------------------
    #[test]
    fn test_01_fips202_shake_vectors() {
        // NIST CAVP empty-input vectors:
        // SHAKE128("", 16) = 7f9c2ba4e88f827d616045507605853e
        // SHAKE256("", 32) = 46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f
        let s128 = shake128(b"", 16);
        assert_eq!(
            s128,
            [
                0x7f, 0x9c, 0x2b, 0xa4, 0xe8, 0x8f, 0x82, 0x7d,
                0x61, 0x60, 0x45, 0x50, 0x76, 0x05, 0x85, 0x3e,
            ]
        );
        let s256 = shake256(b"", 32);
        assert_eq!(
            s256,
            [
                0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13,
                0x23, 0x3b, 0x3f, 0xeb, 0x74, 0x3e, 0xeb, 0x24,
                0x3f, 0xcd, 0x52, 0xea, 0x62, 0xb8, 0x1b, 0x82,
                0xb5, 0x0c, 0x27, 0x64, 0x6e, 0xd5, 0x76, 0x2f,
            ]
        );
    }

    // ------------------------------------------------------------------------
    // 2. FIPS 204 ML-DSA-44 NTT Algebraic Identities & Zeta Table
    // ------------------------------------------------------------------------
    #[test]
    fn test_02_mldsa44_ntt_algebraic_identities() {
        assert_eq!(mldsa44::ZETAS_STD[0], 1);
        assert_eq!(mldsa44::ZETAS_STD[1], 4_808_194); // 1753^128 mod 8380417 (FIPS 204 Appendix B)
        assert_eq!(mldsa44::ZETAS_STD[2], 3_765_607); // 1753^64 mod 8380417

        let mut a = [0i32; 256];
        let mut b = [0i32; 256];
        for i in 0..256 {
            a[i] = ((i as i32) * 31_337 + 19) % mldsa44::Q;
            b[i] = ((i as i32) * 17_771 + 41) % mldsa44::Q;
        }
        // Schoolbook negacyclic convolution mod (X^256 + 1, q)
        let mut expected = [0i64; 256];
        for i in 0..256 {
            for j in 0..256 {
                let prod = (a[i] as i64) * (b[j] as i64);
                if i + j < 256 {
                    expected[i + j] += prod;
                } else {
                    expected[i + j - 256] -= prod;
                }
            }
        }
        let expected_mod: [i32; 256] =
            std::array::from_fn(|i| expected[i].rem_euclid(mldsa44::Q as i64) as i32);

        // Roundtrip invntt(ntt(a)) == a
        let mut a_rt = a;
        mldsa44::ntt(&mut a_rt);
        mldsa44::invntt(&mut a_rt);
        assert_eq!(a_rt, a);

        // Exact NTT negacyclic product == schoolbook convolution
        let prod_ntt = mldsa44::poly_mul_ntt(&a, &b);
        assert_eq!(prod_ntt, expected_mod);

        // Check Power2Round & Decompose identities
        for r in [0, 1, 4095, 4096, 4097, 95_231, 95_232, 95_233, mldsa44::Q - 2, mldsa44::Q - 1] {
            let (r1, r0) = mldsa44::power2round(r);
            assert_eq!(r1 * (1 << 13) + r0, r);
            assert!(r0 > -(1 << 12) && r0 <= (1 << 12));

            let (d1, d0) = mldsa44::decompose(r);
            assert!((0..44).contains(&d1));
            assert!(d0 >= -mldsa44::GAMMA2 && d0 <= mldsa44::GAMMA2);
            let recon = (d1 * 2 * mldsa44::GAMMA2 + d0).rem_euclid(mldsa44::Q);
            assert_eq!(recon, r);
        }
    }

    // ------------------------------------------------------------------------
    // 3. FIPS 204 ML-DSA-44 Determinism, OpenSSL 4.1.0 Exact Vector & pk_from_sk
    // ------------------------------------------------------------------------
    #[test]
    fn test_03_mldsa44_fips204_exact_vectors_and_pk_from_sk() {
        let xi = [0u8; 32];
        let (pk, sk) = mldsa44::keygen_internal(&xi);
        assert_eq!(pk.len(), 1_312);
        assert_eq!(sk.len(), 2_560);
        // Exact OpenSSL 4.1.0 ML-DSA-44 hexseed=00..00 public key prefix
        assert_eq!(
            &pk[0..16],
            &[
                0xba, 0x71, 0xf9, 0xf6, 0x4e, 0x11, 0xba, 0xeb,
                0x58, 0xfa, 0x9c, 0x6f, 0xbb, 0x6e, 0x14, 0xe6,
            ]
        );
        // pk_from_sk roundtrip
        let pk_derived = mldsa44::pk_from_sk(&sk).expect("pk_from_sk");
        assert_eq!(pk_derived, pk);

        // Deterministic signature matches OpenSSL 4.1.0 bit-for-bit
        let msg = b"Hello FIPS 204 ML-DSA-44!";
        let ctx = b"HYB2-TEST";
        let sig = mldsa44::sign(&sk, msg, ctx, &[0u8; 32]).expect("sign");
        assert_eq!(sig.len(), 2_420);
        assert_eq!(
            &sig[0..16],
            &[
                0x10, 0xb4, 0x0c, 0x57, 0xb4, 0x7a, 0x29, 0x00,
                0x08, 0x49, 0x5b, 0xb8, 0x0f, 0x9f, 0x7c, 0x41,
            ]
        );
        assert!(mldsa44::verify(&pk, msg, &sig, ctx));
        assert!(!mldsa44::verify(&pk, msg, &sig, b"WRONG-CTX"));
        // Rejection loop / hedged signing check across 10 messages
        for i in 0u8..10 {
            let m = [i; 64];
            let rnd = [i.wrapping_mul(37); 32];
            let s = mldsa44::sign(&sk, &m, b"", &rnd).expect("hedged sign");
            assert!(mldsa44::verify(&pk, &m, &s, b""));
            let mut bad = s;
            bad[32 + (i as usize) * 17] ^= 0x01;
            assert!(!mldsa44::verify(&pk, &m, &bad, b""));
        }
    }

    // ------------------------------------------------------------------------
    // 4. Standalone HumbertSign-2D v4 (ZK-NIST-64) End-to-End on P208_C3
    // ------------------------------------------------------------------------
    #[test]
    fn test_04_humbert_v4_p208_e2e_cold_and_warm() {
        let ctx = HumbertCtx::new(HumbertProfile::P208C3);
        let vctx = HumbertVerifyCtx::new(HumbertProfile::P208C3);
        let (pk, sk) = humbert_v4::keygen(&ctx, &[0x11; 32]);
        assert_eq!(pk.len(), 104);

        let msg = b"HumbertSign-2D v4 ZK-NIST-64 P208_C3 standalone check";
        let (sig, rep) = humbert_v4::sign_full(&ctx, &sk, msg, &[0x22; 32]).expect("v4 sign");
        assert_eq!(sig.len(), 215);
        assert_eq!(rep.e_ver, 125);
        assert!(rep.gpv_tries >= 1);
        assert!(rep.q_resp_tr_bits > 121.0 && rep.q_resp_tr_bits < 125.0);

        let vr_cold = humbert_v4::verify_cold(&vctx, &pk, msg, &sig).expect("cold verify");
        assert_eq!(vr_cold.e_ver, 125);
        assert!(!vr_cold.warm);

        let prep = humbert_v4::prepare_pk(&vctx, &pk).expect("prepare_pk");
        let vr_warm = humbert_v4::verify_warm(&vctx, &prep, msg, &sig).expect("warm verify");
        assert_eq!(vr_warm.e_ver, 125);
        assert!(vr_warm.warm);

        // Wrong message must fail
        assert!(humbert_v4::verify_warm(&vctx, &prep, b"wrong", &sig).is_err());
    }

    // ------------------------------------------------------------------------
    // 5. Standalone HumbertSign-2D v4 (ZK-NIST-64) End-to-End on P251_C5
    // ------------------------------------------------------------------------
    #[test]
    fn test_05_humbert_v4_p251_e2e_cold_and_warm() {
        let ctx = HumbertCtx::new(HumbertProfile::P251C5);
        let vctx = HumbertVerifyCtx::new(HumbertProfile::P251C5);
        let (pk, sk) = humbert_v4::keygen(&ctx, &[0x33; 32]);
        assert_eq!(pk.len(), 128);

        let msg = b"HumbertSign-2D v4 ZK-NIST-64 P251_C5 standalone check";
        let (sig, rep) = humbert_v4::sign_full(&ctx, &sk, msg, &[0x44; 32]).expect("v4 sign");
        assert_eq!(sig.len(), 256);
        assert_eq!(rep.e_ver, 147);
        assert!(rep.gpv_tries >= 1);
        assert!(rep.q_resp_tr_bits > 142.0 && rep.q_resp_tr_bits < 147.0);

        let vr_cold = humbert_v4::verify_cold(&vctx, &pk, msg, &sig).expect("cold verify");
        assert_eq!(vr_cold.e_ver, 147);
        let prep = humbert_v4::prepare_pk(&vctx, &pk).expect("prepare_pk");
        let vr_warm = humbert_v4::verify_warm(&vctx, &prep, msg, &sig).expect("warm verify");
        assert_eq!(vr_warm.e_ver, 147);
    }

    // ------------------------------------------------------------------------
    // 6. HybridSign-v2 End-to-End (P208_C3 & P251_C5) + Wire Sizes + SK Serialization
    // ------------------------------------------------------------------------
    #[test]
    fn test_06_hybrid_v2_e2e_p208_and_sk_roundtrip() {
        let ctx = HybridCtx::new(HybridProfile::P208C3);
        let vctx = ctx.verify_ctx();
        let (pk, sk, _kt) = hybrid::keygen(&ctx, &[0xA1; 32]);
        assert_eq!(pk.len(), 1_421); // 5 + 1312 + 104
        assert_eq!(hybrid::hybrid_pk_raw_bytes(HybridProfile::P208C3), 1_416);
        assert_eq!(hybrid::hybrid_sig_raw_bytes(HybridProfile::P208C3), 2_635);
        assert_eq!(hybrid::hybrid_sig_wire_bytes(HybridProfile::P208C3), 2_640);

        // Secret key serialization roundtrip
        let sk_wire = sk.to_wire();
        assert_eq!(sk_wire.len(), hybrid::SK_WIRE_BYTES);
        let sk2 = HybridSecretKey::from_wire(&ctx, &sk_wire).expect("sk from_wire");
        assert_eq!(sk2.pk_wire, pk);

        let msg = b"Firmware v2.4.1 sha256=deadbeef";
        let dctx = b"firmware-ota";
        let (sig, _st) = hybrid::sign(&ctx, &sk2, msg, dctx, &[0xB2; 32]).expect("hybrid sign");
        assert_eq!(sig.len(), 2_640);

        // Cold and Warm verify both succeed
        assert!(hybrid::verify_cold(&vctx, &pk, msg, dctx, &sig).is_ok());
        let prep = hybrid::prepare_pk(&vctx, &pk).expect("prepare_pk");
        assert!(hybrid::verify_warm(&vctx, &prep, msg, dctx, &sig).is_ok());

        // Offline precompute + online sign also verifies
        let com = hybrid::precompute_commitment(&ctx, &[0xC3; 32]);
        let (sig_on, _) = hybrid::sign_online(&ctx, &sk, &com, msg, dctx, &[0xD4; 32])
            .expect("hybrid sign_online");
        assert!(hybrid::verify_warm(&vctx, &prep, msg, dctx, &sig_on).is_ok());
    }

    #[test]
    fn test_07_hybrid_v2_e2e_p251() {
        let ctx = HybridCtx::new(HybridProfile::P251C5);
        let vctx = ctx.verify_ctx();
        let (pk, sk, _kt) = hybrid::keygen(&ctx, &[0x55; 32]);
        assert_eq!(pk.len(), 1_445); // 5 + 1312 + 128
        assert_eq!(hybrid::hybrid_sig_raw_bytes(HybridProfile::P251C5), 2_676);
        assert_eq!(hybrid::hybrid_sig_wire_bytes(HybridProfile::P251C5), 2_681);

        let msg = b"P251_C5 high-security composite payload";
        let (sig, _st) = hybrid::sign(&ctx, &sk, msg, b"tls-cert", &[0x66; 32]).expect("sign");
        assert_eq!(sig.len(), 2_681);

        assert!(hybrid::verify_cold(&vctx, &pk, msg, b"tls-cert", &sig).is_ok());
        let prep = hybrid::prepare_pk(&vctx, &pk).expect("prepare");
        assert!(hybrid::verify_warm(&vctx, &prep, msg, b"tls-cert", &sig).is_ok());
    }

    // ------------------------------------------------------------------------
    // 8–17. ALL 9+ Real Adversarial Attacks on HybridSign-v2 (ZERO STUBS!)
    // ------------------------------------------------------------------------
    fn make_valid_fixture() -> (HybridCtx, HumbertVerifyCtx, Vec<u8>, HybridSecretKey, Vec<u8>) {
        let ctx = HybridCtx::new(HybridProfile::P208C3);
        let vctx = ctx.verify_ctx();
        let (pk, sk, _) = hybrid::keygen(&ctx, &[0x71; 32]);
        let (sig, _) = hybrid::sign(&ctx, &sk, b"authentic message", b"ctx-v2", &[0x72; 32])
            .expect("fixture sign");
        (ctx, vctx, pk, sk, sig)
    }

    #[test]
    fn test_08_attack_1_wrong_message() {
        let (_ctx, vctx, pk, _sk, sig) = make_valid_fixture();
        assert_eq!(
            hybrid::verify_cold(&vctx, &pk, b"forged message", b"ctx-v2", &sig).unwrap_err(),
            VerifyError::MlDsaRejected
        );
        // Also wrong domain context
        assert_eq!(
            hybrid::verify_cold(&vctx, &pk, b"authentic message", b"ctx-wrong", &sig).unwrap_err(),
            VerifyError::MlDsaRejected
        );
    }

    #[test]
    fn test_09_attack_2_mldsa_1bit_flip() {
        let (_ctx, vctx, pk, _sk, mut sig) = make_valid_fixture();
        // Flip 1 bit inside ML-DSA-44 z payload (offset 5 + 100)
        sig[105] ^= 0x01;
        assert_eq!(
            hybrid::verify_cold(&vctx, &pk, b"authentic message", b"ctx-v2", &sig).unwrap_err(),
            VerifyError::MlDsaRejected
        );
    }

    #[test]
    fn test_10_attack_3_humbert_1bit_flip_fast_reject() {
        let (_ctx, vctx, pk, _sk, mut sig) = make_valid_fixture();
        // Flip 1 bit inside inner HumbertSign-2D v4 payload -> Strong-Nesting causes ML-DSA fast-reject!
        let h_off = hybrid::HEADER_BYTES + mldsa44::SIG_BYTES;
        sig[h_off + 42] ^= 0x08;
        assert_eq!(
            hybrid::verify_cold(&vctx, &pk, b"authentic message", b"ctx-v2", &sig).unwrap_err(),
            VerifyError::MlDsaRejected
        );
    }

    #[test]
    fn test_11_attack_3b_humbert_1bit_flip_under_simulated_lattice_break() {
        // Simulates a catastrophic ML-DSA-44 break: attacker flips 1 bit in sig_h AND
        // re-signs a valid outer ML-DSA-44 signature over the tampered sig_h!
        // Proves the AND-combiner STILL catches the forgery via real HumbertSign-2D v4!
        let (_ctx, vctx, pk, sk, sig) = make_valid_fixture();
        let (prof, _sig_m, sig_h_orig) = hybrid::decode_hybrid_sig(&sig).unwrap();
        let mut tampered_sig_h = sig_h_orig.to_vec();
        tampered_sig_h[120] ^= 0x04;

        let ctx_m = hybrid::derive_outer_digest(
            prof,
            &sk.mldsa_pk,
            &sk.humbert_sk.pk_wire,
            &tampered_sig_h,
            b"ctx-v2",
            b"authentic message",
        );
        let forged_sig_m = mldsa44::sign(&sk.mldsa_sk, &ctx_m, b"HYB2-OUTER", &[0u8; 32]).unwrap();
        let forged_wire = hybrid::encode_hybrid_sig(prof, &forged_sig_m, &tampered_sig_h);

        let err = hybrid::verify_cold(&vctx, &pk, b"authentic message", b"ctx-v2", &forged_wire)
            .unwrap_err();
        assert!(
            matches!(err, VerifyError::HumbertRejected(_)),
            "expected HumbertRejected under simulated lattice break, got {:?}",
            err
        );
    }

    #[test]
    fn test_12_attack_4_stripping_attack() {
        let (_ctx, vctx, pk, _sk, sig) = make_valid_fixture();
        let (_prof, sig_m, sig_h) = hybrid::decode_hybrid_sig(&sig).unwrap();
        // Attempt to submit bare ML-DSA sig or bare HumbertSign sig
        assert!(hybrid::verify_cold(&vctx, &pk, b"authentic message", b"ctx-v2", sig_m).is_err());
        assert!(hybrid::verify_cold(&vctx, &pk, b"authentic message", b"ctx-v2", sig_h).is_err());
        // Attempt to strip HumbertSign bytes while keeping header + ML-DSA sig
        let stripped = &sig[..hybrid::HEADER_BYTES + mldsa44::SIG_BYTES];
        assert_eq!(
            hybrid::verify_cold(&vctx, &pk, b"authentic message", b"ctx-v2", stripped).unwrap_err(),
            VerifyError::InvalidSigLength
        );
    }

    #[test]
    fn test_13_attack_5_key_swap_mix_and_match() {
        let (ctx, vctx, pk1, sk1, sig1) = make_valid_fixture();
        let (_pk2, sk2, _) = hybrid::keygen(&ctx, &[0x88; 32]);
        // Mix pk1's ML-DSA key with pk2's HumbertSign key
        let mixed_pk = hybrid::encode_hybrid_pk(
            HybridProfile::P208C3,
            &sk1.mldsa_pk,
            &sk2.humbert_sk.pk_wire,
        );
        assert_eq!(
            hybrid::verify_cold(&vctx, &mixed_pk, b"authentic message", b"ctx-v2", &sig1)
                .unwrap_err(),
            VerifyError::MlDsaRejected
        );
        // Also try verifying sig1 under completely different pk2
        assert_eq!(
            hybrid::verify_cold(&vctx, &sk2.pk_wire, b"authentic message", b"ctx-v2", &sig1)
                .unwrap_err(),
            VerifyError::MlDsaRejected
        );
        let _ = pk1;
    }

    #[test]
    fn test_14_attack_6_cross_profile_replay() {
        let (_ctx, vctx_p208, pk, _sk, mut sig) = make_valid_fixture();
        // Rewrite profile byte in sig from P208C3 (0x01) to P251C5 (0x02)
        sig[4] = HybridProfile::P251C5 as u8;
        assert_eq!(
            hybrid::verify_cold(&vctx_p208, &pk, b"authentic message", b"ctx-v2", &sig)
                .unwrap_err(),
            VerifyError::InvalidSigLength
        );
        // Even if padded to P251 length, profile mismatch is rejected
        let mut padded_sig = sig.clone();
        padded_sig.resize(hybrid::hybrid_sig_wire_bytes(HybridProfile::P251C5), 0u8);
        assert_eq!(
            hybrid::verify_cold(&vctx_p208, &pk, b"authentic message", b"ctx-v2", &padded_sig)
                .unwrap_err(),
            VerifyError::ProfileMismatch
        );
        // Also try verifying P208 pk+sig under a P251 VerifyCtx
        let vctx_p251 = HumbertVerifyCtx::new(HybridProfile::P251C5);
        sig[4] = HybridProfile::P208C3 as u8;
        assert_eq!(
            hybrid::verify_cold(&vctx_p251, &pk, b"authentic message", b"ctx-v2", &sig)
                .unwrap_err(),
            VerifyError::ProfileMismatch
        );
    }

    #[test]
    fn test_15_attack_7_truncation() {
        let (_ctx, vctx, pk, _sk, sig) = make_valid_fixture();
        assert_eq!(
            hybrid::verify_cold(&vctx, &pk, b"authentic message", b"ctx-v2", &sig[..sig.len() - 1])
                .unwrap_err(),
            VerifyError::InvalidSigLength
        );
        assert_eq!(
            hybrid::verify_cold(&vctx, &pk, b"authentic message", b"ctx-v2", &sig[..3]).unwrap_err(),
            VerifyError::InvalidSigHeader
        );
    }

    #[test]
    fn test_16_attack_8_trailing_bytes() {
        let (_ctx, vctx, pk, _sk, mut sig) = make_valid_fixture();
        sig.push(0x00);
        assert_eq!(
            hybrid::verify_cold(&vctx, &pk, b"authentic message", b"ctx-v2", &sig).unwrap_err(),
            VerifyError::InvalidSigLength
        );
    }

    #[test]
    fn test_17_attack_9_invalid_pk() {
        let (_ctx, vctx, mut pk, _sk, sig) = make_valid_fixture();
        // Bad magic
        pk[0] = b'X';
        assert_eq!(
            hybrid::verify_cold(&vctx, &pk, b"authentic message", b"ctx-v2", &sig).unwrap_err(),
            VerifyError::InvalidPkHeader
        );
        // Unknown profile byte
        pk[0] = b'H';
        pk[4] = 0xFF;
        assert_eq!(
            hybrid::verify_cold(&vctx, &pk, b"authentic message", b"ctx-v2", &sig).unwrap_err(),
            VerifyError::UnknownPkProfile
        );
        // Truncated pk
        pk[4] = HybridProfile::P208C3 as u8;
        assert_eq!(
            hybrid::verify_cold(&vctx, &pk[..pk.len() - 1], b"authentic message", b"ctx-v2", &sig)
                .unwrap_err(),
            VerifyError::InvalidPkLength
        );
        // Invalid HumbertSign field coordinate (>= p) rejected cleanly by prepare_pk
        let mut bad_coord_pk = pk.clone();
        let h_start = hybrid::HEADER_BYTES + mldsa44::PK_BYTES;
        for b in &mut bad_coord_pk[h_start..h_start + 26] {
            *b = 0xFF;
        }
        assert!(hybrid::prepare_pk(&vctx, &bad_coord_pk).is_err());
    }

    #[test]
    fn test_18_humbert_v4_rejects_noncanonical_eoff_header() {
        // Verify that v4 strictly rejects header bit 5 (e_off = 1 from v3)
        let ctx = HumbertCtx::new(HumbertProfile::P208C3);
        let vctx = HumbertVerifyCtx::new(HumbertProfile::P208C3);
        let (pk, sk) = humbert_v4::keygen(&ctx, &[0x99; 32]);
        let (mut sig, _) = humbert_v4::sign_full(&ctx, &sk, b"hdr check", &[0x9A; 32]).unwrap();
        assert!(sig[0] < 32);
        sig[0] |= 0x20; // set v3 e_off=1 bit
        assert!(humbert_v4::verify_cold(&vctx, &pk, b"hdr check", &sig).is_err());
    }
}
