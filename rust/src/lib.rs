#![cfg_attr(not(test), allow(dead_code))]

pub mod fp127;
pub mod kummer;
pub mod params;
pub mod protocols;
pub mod scalar;

#[cfg(test)]
mod tests {
    use crate::fp127::Fp127;
    use crate::kummer::proj_eq;
    use crate::params::{
        humbert254_curve, HUMBERT254_C, HUMBERT254_GLV_BITS, HUMBERT254_LAMBDA, HUMBERT254_Q,
        HUMBERT254_Q_BITS,
    };
    use crate::scalar::{Sha256, U256};

    #[test]
    fn test_sha256_nist_vectors() {
        let h0 = Sha256::new().finalize();
        assert_eq!(
            h0,
            [
                0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14,
                0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
                0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c,
                0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55,
            ]
        );
        let mut s = Sha256::new();
        s.update(b"abc");
        let h1 = s.finalize();
        assert_eq!(
            h1,
            [
                0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
                0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
                0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
                0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad,
            ]
        );
    }

    #[test]
    fn test_fp127_humbert254_field() {
        for x in [1u64, 2, 3, 5, 7, 11, 997, 1234567] {
            let a = Fp127::<HUMBERT254_C>::from_u64(x);
            assert_eq!(a.mul(a.inv()), Fp127::ONE);
            let sq = a.sqr();
            let rt = sq.sqrt().unwrap();
            assert_eq!(rt.sqr(), sq);
        }
        let s5 = Fp127::<HUMBERT254_C>::from_u64(5).sqrt().unwrap();
        assert_eq!(s5.sqr(), Fp127::from_u64(5));
    }

    #[test]
    fn test_humbert254_group_order_and_glv_exact() {
        let curve = humbert254_curve();
        let g = curve.base_g;

        // 1. Basepoint on Kummer & nontrivial
        assert!(curve.on_kummer_can(g));
        assert!(!proj_eq(g, curve.o_can));

        // 2. Exact prime order: [q]G == O
        let qg = curve.ladder_1d_ct(g, HUMBERT254_Q, HUMBERT254_Q_BITS);
        assert!(proj_eq(qg, curve.o_can), "[q]G must equal O");

        // 3. Direct cubic RM endomorphism: phi(G) == [lambda]G
        let phi_g = curve.phi_can(g);
        let lam_g = curve.ladder_1d_ct(g, HUMBERT254_LAMBDA, HUMBERT254_Q_BITS);
        assert!(proj_eq(phi_g, lam_g), "phi(G) must equal [lambda]G");

        // 4. 1D CT ladder vs 2D GLV CT ladder across 100 deterministic 251-bit scalars
        let mut seed = [0x42u8; 32];
        for i in 0..100u32 {
            let mut h = Sha256::new();
            h.update(&seed);
            h.update(&i.to_le_bytes());
            seed = h.finalize();
            let k = U256::from_le_bytes(seed).rem_mod(HUMBERT254_Q);
            if k == U256::ZERO { continue; }
            let p1 = curve.ladder_1d_ct(g, k, HUMBERT254_Q_BITS);
            let p2 = curve.scalarmul_glv_ct(g, k, HUMBERT254_GLV_BITS);
            let p3 = curve.scalarmul_base_glv_ct(k, HUMBERT254_GLV_BITS);
            assert!(proj_eq(p1, p2), "1D vs var-base 2D GLV mismatch at iter {i}");
            assert!(proj_eq(p1, p3), "1D vs fixed-base 2D GLV mismatch at iter {i}");
        }
    }

    #[test]
    fn test_humbert254_compress_dh_qdsa_prf() {
        let curve = humbert254_curve();
        let mut s_alice = [0x11u8; 32];
        let mut s_bob = [0x22u8; 32];

        for i in 0..25u32 {
            s_alice[0] = i as u8;
            s_bob[0] = (i + 100) as u8;

            let alice = curve.keygen(s_alice, HUMBERT254_GLV_BITS);
            let bob = curve.keygen(s_bob, HUMBERT254_GLV_BITS);

            // Roundtrip compress/decompress
            let pk_pt = curve.decompress(alice.public, Fp127::sqrt).expect("valid pk");
            assert_eq!(curve.compress(pk_pt), alice.public);

            // X-Humbert254 Diffie-Hellman
            let ss_ab = curve.diffie_hellman(alice.secret, bob.public, HUMBERT254_GLV_BITS).unwrap();
            let ss_ba = curve.diffie_hellman(bob.secret, alice.public, HUMBERT254_GLV_BITS).unwrap();
            assert_eq!(ss_ab, ss_ba, "DH shared secret mismatch at iter {i}");

            // qDSA-Humbert254 Sign & Verify (purely on Kummer surface!)
            let msg = format!("Humbert254 certified genus-2 RM message #{i}");
            let sig = curve.qdsa_sign(&alice, msg.as_bytes(), HUMBERT254_GLV_BITS);
            assert!(
                curve.qdsa_verify(alice.public, msg.as_bytes(), sig, HUMBERT254_GLV_BITS),
                "Valid qDSA signature rejected at iter {i}"
            );

            // Tampered message must reject
            let bad_msg = format!("Tampered message #{i}");
            assert!(
                !curve.qdsa_verify(alice.public, bad_msg.as_bytes(), sig, HUMBERT254_GLV_BITS),
                "Tampered message accepted!"
            );

            // Tampered signature must reject
            let mut bad_sig = sig;
            bad_sig[40] ^= 0x01;
            assert!(
                !curve.qdsa_verify(alice.public, msg.as_bytes(), bad_sig, HUMBERT254_GLV_BITS),
                "Tampered signature accepted!"
            );

            // Wrong public key must reject
            assert!(
                !curve.qdsa_verify(bob.public, msg.as_bytes(), sig, HUMBERT254_GLV_BITS),
                "Wrong public key accepted!"
            );
        }

        // EC-Dickson / Kummer-Legendre PRF sanity & balance
        let key = U256::new(0x123456789abcdef, 0xfedcba987654321);
        let mut ones = 0u32;
        for j in 1..=64u128 {
            let b = curve.kummer_legendre_prf_bit(key, U256::from_u128(j), HUMBERT254_GLV_BITS);
            assert!(b <= 1);
            ones += b as u32;
        }
        assert!(ones > 10 && ones < 54, "PRF output severely biased: {ones}/64");
    }
}


