//! Track Z10 Comprehensive Positive & Negative Security Test Suite (`#![forbid(unsafe_code)]`).
//!
//! Tests:
//! 1. Byte-exact Z8 JSONL mixed-radix Tier-3 replay on all 6 Track U/Z8 points (`P130_C11`, `P194_C19`),
//! 2. Real Track U/Z3 cryptographic 6D-Kani diamonds (`P130_C11` 366/290 B & `P194_C19` 530/422 B),
//! 3. Full End-to-End Real-SHA-256 (`L_ch = 43`) `Humbert7Sign-2D` Sign -> Wire -> Verify
//!    for `P130_C11` (`e_ver=67`) and `P194_C19` (`e_ver=98`), Cold & Warm, Tier-4 & Z8 Tier-3,
//! 4. Comprehensive adversarial/negative security rejections (wrong message, 1-bit flips in pk & sig,
//!    Z8 overflow `N >= 128 p^6`, non-zero trailing padding bits, header/step-0 mismatch,
//!    tag out of range, bad `H_7` point, and bad 6D-Kani matrix — ALL cleanly rejected, ZERO panics!),
//! 5. Online pure-Rust `KeyGen` + `Commit` + `SHA-256` 43-step challenge walk on fresh random messages.

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;

use rust_humbert7sign_e2e::field::{FieldExt2, Fp2P130C11, Fp2P194C19};
use rust_humbert7sign_e2e::i10_compress::{compress_tier4, decompress_tier4};
use rust_humbert7sign_e2e::kani6d::run_generic_6d_kani_p7_checked;
use rust_humbert7sign_e2e::o7_basis::{build_canonical_o7_symplectic_basis_p7, canonical_zeta_2pow};
use rust_humbert7sign_e2e::protocol::{
    commit_and_challenge_walk_online, compress_track_u_diamond, decode_point_wire,
    encode_point_wire, hex_to_bytes, keygen_wht16_online, parse_json, parse_p8,
    parse_track_u_diamond, parse_z10_e0_witness, point_wire_len, prepare_pk_from_wire,
    sign_from_z10_witness, verify_diamond_wire, verify_full, VerifyError, WireFormat,
};
use rust_humbert7sign_e2e::theta_h7::{check_4eq, check_full10};
use rust_humbert7sign_e2e::wire::{
    pack_point_z8, unpack_point_z8, z8_body_size, z8_point_size, BigUint, WireError,
};

fn research_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn track_u_vectors_path() -> PathBuf {
    let root = research_root();
    let rel = "track_u_genus3_6dkani_and_higher_g/output/kani6d_vectors_p130_p192.json";
    let p_btc = root.join("humbert254_pqc_v5").join(rel);
    if p_btc.exists() { p_btc } else { root.join("pqc_v5").join(rel) }
}

fn track_z8_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .join("track_z8_mixed_radix_wire")
}

fn z10_vectors_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/z10_sha256_vectors.json")
}

#[test]
fn test_z8_jsonl_byte_exact_decompression_all_6_points() {
    let raw_u = fs::read_to_string(track_u_vectors_path()).expect("read track U vectors");
    let json_u = parse_json(&raw_u);
    let u_map = json_u.as_obj();

    fn verify_profile_jsonl<F: FieldExt2>(
        profile: &str,
        u_entry: &std::collections::HashMap<String, rust_humbert7sign_e2e::protocol::JsonVal>,
        exp_len: usize,
    ) {
        let jsonl = fs::read_to_string(track_z8_dir().join(format!("{profile}.jsonl")))
            .expect("read Z8 jsonl");
        let lines: Vec<&str> = jsonl.lines().filter(|l| !l.trim().is_empty()).collect();
        assert_eq!(lines.len(), 3);
        for line in lines {
            let row = parse_json(line);
            let obj = row.as_obj();
            let pt_name = obj["point"].as_str();
            let wire_hex = obj["wire"].as_str();
            let exp_tag = obj["tag"].as_u128() as u8;
            let wire = hex_to_bytes(wire_hex);
            assert_eq!(wire.len(), exp_len);

            let pt_gt: [F; 8] = parse_p8(&u_entry[pt_name]);
            // 1. Decompress directly from Track Z8 wire bytes
            let (pt_rec, _, _) = decode_point_wire::<F>(WireFormat::Z8Tier3, &wire, "z8_jsonl")
                .expect("Z8 Tier-3 decode must succeed");
            assert_eq!(pt_rec, pt_gt, "Bit-exact Z8 Tier-3 mismatch on {profile} {pt_name}");

            // 2. Re-encode from scratch and verify BYTE-EXACT match to Z8 JSONL!
            let (re_wire, got_tag) =
                encode_point_wire(WireFormat::Z8Tier3, &pt_gt).expect("re-encode Z8 Tier-3");
            assert_eq!(got_tag, Some(exp_tag));
            assert_eq!(re_wire, wire, "Byte-exact Z8 re-encode mismatch on {profile} {pt_name}");
        }
    }

    verify_profile_jsonl::<Fp2P130C11>("P130_C11", u_map["P130_C11"].as_obj(), 98);
    verify_profile_jsonl::<Fp2P194C19>("P194_C19", u_map["P194_C19"].as_obj(), 146);
}

#[test]
fn test_track_u_z3_diamonds_exact_wire_sizes_and_verify() {
    let raw_u = fs::read_to_string(track_u_vectors_path()).expect("read track U vectors");
    let json_u = parse_json(&raw_u);
    let u_map = json_u.as_obj();

    // P130_C11: e_ver = 67 -> Tier-4 = 136 + 230 = 366 B | Z8 Tier-3 = 98 + 192 = 290 B
    let d130 = parse_track_u_diamond::<Fp2P130C11>(u_map["P130_C11"].as_obj());
    let (b130, vid130) = compress_track_u_diamond(&d130, 67, 43).expect("compress P130 diamond");
    assert_eq!((b130.piv, b130.u2_bits), (0, 1));
    assert_eq!((b130.pk_tier4.len(), b130.sig_tier4.len()), (136, 230));
    assert_eq!((b130.pk_z8_tier3.len(), b130.sig_z8_tier3.len()), (98, 192));

    let out130_t4 = verify_diamond_wire::<Fp2P130C11>(
        WireFormat::Tier4,
        67,
        43,
        &b130.pk_tier4,
        &b130.sig_tier4,
        &vid130,
        None,
    )
    .expect("P130 Tier-4 diamond verify");
    assert_eq!(out130_t4.n_van, 784);
    assert!(check_full10(&out130_t4.u_ch_aligned));

    let out130_t3 = verify_diamond_wire::<Fp2P130C11>(
        WireFormat::Z8Tier3,
        67,
        43,
        &b130.pk_z8_tier3,
        &b130.sig_z8_tier3,
        &vid130,
        None,
    )
    .expect("P130 Z8 Tier-3 diamond verify");
    assert_eq!(out130_t3.n_van, 784);
    assert!(check_full10(&out130_t3.u_ch_aligned));

    // P194_C19: e_ver = 99 -> Tier-4 = 200 + 330 = 530 B | Z8 Tier-3 = 146 + 276 = 422 B
    let d194 = parse_track_u_diamond::<Fp2P194C19>(u_map["P194_C19"].as_obj());
    let (b194, vid194) = compress_track_u_diamond(&d194, 98, 43).expect("compress P194 diamond");
    assert_eq!((b194.piv, b194.u2_bits, b194.e_ver), (0, 1, 99));
    assert_eq!((b194.pk_tier4.len(), b194.sig_tier4.len()), (200, 330));
    assert_eq!((b194.pk_z8_tier3.len(), b194.sig_z8_tier3.len()), (146, 276));

    let out194_t4 = verify_diamond_wire::<Fp2P194C19>(
        WireFormat::Tier4,
        98,
        43,
        &b194.pk_tier4,
        &b194.sig_tier4,
        &vid194,
        None,
    )
    .expect("P194 Tier-4 diamond verify");
    assert_eq!(out194_t4.n_van, 784);

    let out194_t3 = verify_diamond_wire::<Fp2P194C19>(
        WireFormat::Z8Tier3,
        98,
        43,
        &b194.pk_z8_tier3,
        &b194.sig_z8_tier3,
        &vid194,
        None,
    )
    .expect("P194 Z8 Tier-3 diamond verify");
    assert_eq!(out194_t3.n_van, 784);
}

fn run_negative_security_battery<F: FieldExt2>(
    e_ver_base: usize,
    e_ver: usize,
    l_ch: usize,
    msg: &[u8],
    pk_t4: &[u8],
    sig_t4: &[u8],
    pk_t3: &[u8],
    sig_t3: &[u8],
) {
    let (prep_t4, _, _, _) = prepare_pk_from_wire::<F>(WireFormat::Tier4, pk_t4, e_ver).unwrap();
    let (prep_t3, _, _, _) = prepare_pk_from_wire::<F>(WireFormat::Z8Tier3, pk_t3, e_ver).unwrap();
    assert_eq!(prep_t4.u_pk, prep_t3.u_pk);

    // 1. Positive Cold & Warm in BOTH formats
    let ok_t4_cold = verify_full::<F>(WireFormat::Tier4, e_ver_base, l_ch, pk_t4, sig_t4, msg, None)
        .expect("Tier-4 cold verify must ACCEPT");
    assert_eq!(ok_t4_cold.n_van, 784);
    let ok_t4_warm =
        verify_full::<F>(WireFormat::Tier4, e_ver_base, l_ch, pk_t4, sig_t4, msg, Some(&prep_t4))
            .expect("Tier-4 warm verify must ACCEPT");
    assert_eq!(ok_t4_warm.n_van, 784);

    let ok_t3_cold =
        verify_full::<F>(WireFormat::Z8Tier3, e_ver_base, l_ch, pk_t3, sig_t3, msg, None)
            .expect("Z8 Tier-3 cold verify must ACCEPT");
    assert_eq!(ok_t3_cold.n_van, 784);
    let ok_t3_warm = verify_full::<F>(
        WireFormat::Z8Tier3,
        e_ver_base,
        l_ch,
        pk_t3,
        sig_t3,
        msg,
        Some(&prep_t3),
    )
    .expect("Z8 Tier-3 warm verify must ACCEPT");
    assert_eq!(ok_t3_warm.n_van, 784);

    // 2. Wrong message rejected (BOTH formats!)
    let mut wrong_msg = msg.to_vec();
    wrong_msg[0] ^= 1;
    let err_m4 = verify_full::<F>(
        WireFormat::Tier4,
        e_ver_base,
        l_ch,
        pk_t4,
        sig_t4,
        &wrong_msg,
        Some(&prep_t4),
    )
    .unwrap_err();
    assert!(matches!(err_m4, VerifyError::ChallengeWalkMismatch { .. }));
    let err_m3 = verify_full::<F>(
        WireFormat::Z8Tier3,
        e_ver_base,
        l_ch,
        pk_t3,
        sig_t3,
        &wrong_msg,
        Some(&prep_t3),
    )
    .unwrap_err();
    assert!(matches!(err_m3, VerifyError::ChallengeWalkMismatch { .. }));

    // 3. 1-bit flip in pk rejected (BOTH Tier-4 and Z8 Tier-3!)
    let mut pk_t4_flip = pk_t4.to_vec();
    pk_t4_flip[0] ^= 1;
    assert!(verify_full::<F>(WireFormat::Tier4, e_ver_base, l_ch, &pk_t4_flip, sig_t4, msg, None).is_err());

    let mut pk_t3_flip = pk_t3.to_vec();
    pk_t3_flip[0] ^= 1;
    assert!(verify_full::<F>(WireFormat::Z8Tier3, e_ver_base, l_ch, &pk_t3_flip, sig_t3, msg, None).is_err());

    // 4. 1-bit flips in sig rejected across ALL sections (aux' point, header, M_o7, dual_ch)!
    let pt4_len = point_wire_len::<F>(WireFormat::Tier4);
    let pt3_len = point_wire_len::<F>(WireFormat::Z8Tier3);
    // 4a. Flip in u_auxp (Tier-4 & Z8 Tier-3)
    let mut sig_t4_aux = sig_t4.to_vec();
    sig_t4_aux[0] ^= 1;
    assert!(
        verify_full::<F>(WireFormat::Tier4, e_ver_base, l_ch, pk_t4, &sig_t4_aux, msg, Some(&prep_t4))
            .is_err()
    );
    let mut sig_t3_aux = sig_t3.to_vec();
    sig_t3_aux[0] ^= 1;
    assert!(
        verify_full::<F>(WireFormat::Z8Tier3, e_ver_base, l_ch, pk_t3, &sig_t3_aux, msg, Some(&prep_t3))
            .is_err()
    );
    // 4b. Flip in M_o7 matrix byte (corrupts 6D-Kani matrix!)
    let mut sig_t4_mat = sig_t4.to_vec();
    sig_t4_mat[pt4_len + 2] ^= 1;
    assert!(
        verify_full::<F>(WireFormat::Tier4, e_ver_base, l_ch, pk_t4, &sig_t4_mat, msg, Some(&prep_t4))
            .is_err()
    );
    let mut sig_t3_mat = sig_t3.to_vec();
    sig_t3_mat[pt3_len + 2] ^= 1;
    assert!(
        verify_full::<F>(WireFormat::Z8Tier3, e_ver_base, l_ch, pk_t3, &sig_t3_mat, msg, Some(&prep_t3))
            .is_err()
    );
    // 4c. Flip in dual_ch byte (corrupts 43-step challenge walk!)
    let mut sig_t4_ch = sig_t4.to_vec();
    let last_t4 = sig_t4_ch.len() - 2;
    sig_t4_ch[last_t4] ^= 1;
    assert!(
        verify_full::<F>(WireFormat::Tier4, e_ver_base, l_ch, pk_t4, &sig_t4_ch, msg, Some(&prep_t4))
            .is_err()
    );

    // 5. Non-canonical Z8 overflow N >= 128 * p^6 rejected in BOTH pk and sig!
    let p = BigUint::from_limbs(F::prime_limbs_vec());
    let overflow = BigUint::bound_128_p6(&p)
        .to_le_bytes_fixed(z8_point_size::<F>())
        .unwrap();
    assert_eq!(
        verify_full::<F>(WireFormat::Z8Tier3, e_ver_base, l_ch, &overflow, sig_t3, msg, None)
            .unwrap_err(),
        VerifyError::Wire(WireError::NonCanonicalMixedRadixOverflow)
    );
    let mut sig_t3_ovf = sig_t3.to_vec();
    sig_t3_ovf[..pt3_len].copy_from_slice(&overflow);
    assert_eq!(
        verify_full::<F>(WireFormat::Z8Tier3, e_ver_base, l_ch, pk_t3, &sig_t3_ovf, msg, Some(&prep_t3))
            .unwrap_err(),
        VerifyError::Wire(WireError::NonCanonicalMixedRadixOverflow)
    );

    // 6. Non-zero trailing padding bit in body rejected in BOTH Tier-4 and Z8 Tier-3!
    let mut sig_t4_pad = sig_t4.to_vec();
    let end4 = sig_t4_pad.len() - 1;
    sig_t4_pad[end4] |= 0x80;
    assert_eq!(
        verify_full::<F>(WireFormat::Tier4, e_ver_base, l_ch, pk_t4, &sig_t4_pad, msg, Some(&prep_t4))
            .unwrap_err(),
        VerifyError::Wire(WireError::NonCanonicalTrailingBits)
    );
    let mut sig_t3_pad = sig_t3.to_vec();
    let end3 = sig_t3_pad.len() - 1;
    sig_t3_pad[end3] |= 0x80;
    assert_eq!(
        verify_full::<F>(WireFormat::Z8Tier3, e_ver_base, l_ch, pk_t3, &sig_t3_pad, msg, Some(&prep_t3))
            .unwrap_err(),
        VerifyError::Wire(WireError::NonCanonicalTrailingBits)
    );

    // 7. Header / step-0 mismatch (hdr bit 0 = 1 while step-0 code != 0) rejected!
    let mut sig_bad_s0 = sig_t3.to_vec();
    sig_bad_s0[pt3_len] |= 1; // force dual_step0_is8 = 1
    let s0_bit = 8 + 9 * (e_ver + 1);
    sig_bad_s0[pt3_len + (s0_bit >> 3)] |= 1u8 << (s0_bit & 7); // force digits[0] != 0
    assert_eq!(
        verify_full::<F>(WireFormat::Z8Tier3, e_ver_base, l_ch, pk_t3, &sig_bad_s0, msg, Some(&prep_t3))
            .unwrap_err(),
        VerifyError::Wire(WireError::HeaderStep0Mismatch)
    );

    // 8. Z8 Tier-3 tag out of recovered candidate list rejected!
    let (c3_aux, _tag_ok) = unpack_point_z8::<F>(&sig_t3[..pt3_len]).unwrap();
    let bad_tag_pt = pack_point_z8(&c3_aux, 99).unwrap();
    let mut sig_bad_tag = sig_t3.to_vec();
    sig_bad_tag[..pt3_len].copy_from_slice(&bad_tag_pt);
    assert!(matches!(
        verify_full::<F>(WireFormat::Z8Tier3, e_ver_base, l_ch, pk_t3, &sig_bad_tag, msg, Some(&prep_t3))
            .unwrap_err(),
        VerifyError::TagOutOfCandidates { tag: 99, .. }
    ));

    // 9. Bad H_7 point explicitly rejected by check_4eq / check_full10 AND Tier-4 rank=268!
    let mut bad_h7 = prep_t4.u_pk;
    bad_h7[1] = bad_h7[1].add(F::ONE);
    assert!(!check_4eq(&bad_h7));
    assert!(!check_full10(&bad_h7));
    let c4_bad = compress_tier4(&bad_h7).unwrap();
    assert!(decompress_tier4(&c4_bad).is_none());

    // 10. Bad 6D-Kani matrix directly rejected cleanly by run_generic_6d_kani_p7_checked (zero panics!)
    let mut bad_m = [[0u128; 6]; 6];
    for i in 0..6 {
        bad_m[i][i] = 1;
    }
    bad_m[0][1] = 3;
    bad_m[2][4] = 5;
    let zeta = canonical_zeta_2pow::<F>(e_ver).unwrap();
    let b_aux = build_canonical_o7_symplectic_basis_p7(ok_t4_cold.u_auxp, e_ver + 1, zeta).unwrap();
    assert!(run_generic_6d_kani_p7_checked(&prep_t4.b_pk.ctx_k, &b_aux.ctx_k, &bad_m, e_ver, 0).is_err());

    // Verify exact body size matches Z8 spec
    assert_eq!(sig_t4.len() - pt4_len, z8_body_size(e_ver, l_ch));
    assert_eq!(sig_t3.len() - pt3_len, z8_body_size(e_ver, l_ch));
}

#[test]
fn test_full_e2e_real_sha256_p130_c11_and_security_negatives() {
    let raw = fs::read_to_string(z10_vectors_path()).expect("read output/z10_sha256_vectors.json");
    let root = parse_json(&raw);
    let w = parse_z10_e0_witness::<Fp2P130C11>(root.as_obj()["P130_C11"].as_obj());
    assert_eq!((w.e_ver_base, w.e_ver, w.l_ch), (67, 67, 43));

    let signed = sign_from_z10_witness(&w).expect("P130_C11 Rust Sign must succeed");
    assert_eq!((signed.pk_tier4.len(), signed.sig_tier4.len()), (136, 230));
    assert_eq!((signed.pk_z8_tier3.len(), signed.sig_z8_tier3.len()), (98, 192));

    run_negative_security_battery::<Fp2P130C11>(
        w.e_ver_base,
        w.e_ver,
        w.l_ch,
        &w.msg,
        &signed.pk_tier4,
        &signed.sig_tier4,
        &signed.pk_z8_tier3,
        &signed.sig_z8_tier3,
    );
}

#[test]
fn test_full_e2e_real_sha256_p194_c19_and_security_negatives() {
    let raw = fs::read_to_string(z10_vectors_path()).expect("read output/z10_sha256_vectors.json");
    let root = parse_json(&raw);
    let w = parse_z10_e0_witness::<Fp2P194C19>(root.as_obj()["P194_C19"].as_obj());
    assert_eq!((w.e_ver_base, w.l_ch), (98, 43));

    let signed = sign_from_z10_witness(&w).expect("P194_C19 Rust Sign must succeed");
    let exp_body = z8_body_size(w.e_ver, 43);
    assert_eq!((signed.pk_tier4.len(), signed.sig_tier4.len()), (200, 200 + exp_body));
    assert_eq!((signed.pk_z8_tier3.len(), signed.sig_z8_tier3.len()), (146, 146 + exp_body));

    run_negative_security_battery::<Fp2P194C19>(
        w.e_ver_base,
        w.e_ver,
        w.l_ch,
        &w.msg,
        &signed.pk_tier4,
        &signed.sig_tier4,
        &signed.pk_z8_tier3,
        &signed.sig_z8_tier3,
    );
}

#[test]
fn test_online_pure_rust_keygen_and_43step_challenge_multiple_messages() {
    let raw_u = fs::read_to_string(track_u_vectors_path()).expect("read track U vectors");
    let json_u = parse_json(&raw_u);
    let seed130: [Fp2P130C11; 8] = parse_p8(&json_u.as_obj()["P130_C11"].as_obj()["u_pk"]);

    // Fresh 32-step secret walk KeyGen -> Tier-4 + Z8 Tier-3 wire + canonical basis
    let steps: Vec<usize> = (0..32).map(|i| (i * 5 + 3) & 7).collect();
    let kg = keygen_wht16_online::<Fp2P130C11>(seed130, &steps, 67).expect("online KeyGen");
    assert_eq!(kg.pk_tier4.len(), 136);
    assert_eq!(kg.pk_z8_tier3.len(), 98);
    assert_eq!(decode_point_wire::<Fp2P130C11>(WireFormat::Tier4, &kg.pk_tier4, "pk").unwrap().0, kg.u_pk);
    assert_eq!(decode_point_wire::<Fp2P130C11>(WireFormat::Z8Tier3, &kg.pk_z8_tier3, "pk").unwrap().0, kg.u_pk);

    // Online 43-step SHA-256 challenge walk & dual_ch on 2 distinct random messages
    let u_com: [Fp2P130C11; 8] = parse_p8(&json_u.as_obj()["P130_C11"].as_obj()["u_auxp"]);
    let w1 = commit_and_challenge_walk_online(&kg.u_pk, &u_com, b"Random test message Alpha", 43)
        .expect("challenge walk 1");
    let w2 = commit_and_challenge_walk_online(&kg.u_pk, &u_com, b"Random test message Beta", 43)
        .expect("challenge walk 2");
    assert_ne!(w1.vid_ch, w2.vid_ch);
    assert_ne!(w1.dual_ch, w2.dual_ch);
    assert!(check_full10(&w1.u_ch));
    assert!(check_full10(&w2.u_ch));
}
