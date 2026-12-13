//! Track Z10 Honest End-to-End Apple M4 Pro Benchmark Suite (`#![forbid(unsafe_code)]`, 0 crates).
//!
//! Run with:
//!   RUSTFLAGS="-C target-cpu=native" cargo run --release --example bench_z10_e2e

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use rust_humbert7sign_e2e::field::{FieldExt2, Fp2P130C11, Fp2P194C19};
use rust_humbert7sign_e2e::i10_compress::{decompress_tier3_candidates, decompress_tier4};
use rust_humbert7sign_e2e::klpt::{
    cornacchia_o7i, is_prime_u64, reduce_o7_ideal, represent_integer_o0, voronoi_cvp_o7,
};
use rust_humbert7sign_e2e::o7::O7;
use rust_humbert7sign_e2e::protocol::{
    commit_and_challenge_walk_online, compress_track_u_diamond, decode_point_wire,
    encode_point_wire, hex_to_bytes, keygen_wht16_online, parse_json, parse_p8,
    parse_track_u_diamond, parse_z10_e0_witness, prepare_pk_from_wire, sign_from_z10_witness,
    verify_diamond_wire, verify_full, VerifyTimings, WireFormat,
};
use rust_humbert7sign_e2e::theta_h7::{check_4eq, check_full10, step_h7};

fn median(vals: &mut [f64]) -> f64 {
    vals.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = vals.len();
    if n % 2 == 1 {
        vals[n / 2]
    } else {
        0.5 * (vals[n / 2 - 1] + vals[n / 2])
    }
}

fn median_timings(samples: &[VerifyTimings]) -> VerifyTimings {
    let med = |f: fn(&VerifyTimings) -> f64| -> f64 {
        let mut v: Vec<f64> = samples.iter().map(f).collect();
        median(&mut v)
    };
    let mut kprof = [0.0; 6];
    for idx in 0..6 {
        let mut v: Vec<f64> = samples.iter().map(|s| s.kani_prof_ms[idx]).collect();
        kprof[idx] = median(&mut v);
    }
    VerifyTimings {
        wire_unpack_ms: med(|s| s.wire_unpack_ms),
        point_decomp_pk_ms: med(|s| s.point_decomp_pk_ms),
        point_decomp_aux_ms: med(|s| s.point_decomp_aux_ms),
        h7_check_ms: med(|s| s.h7_check_ms),
        basis_pk_ms: med(|s| s.basis_pk_ms),
        basis_aux_ms: med(|s| s.basis_aux_ms),
        kani6d_chain_ms: med(|s| s.kani6d_chain_ms),
        wht4096_split_ms: med(|s| s.wht4096_split_ms),
        align_ms: med(|s| s.align_ms),
        challenge_walk_ms: med(|s| s.challenge_walk_ms),
        total_ms: med(|s| s.total_ms),
        kani_prof_ms: kprof,
    }
}

fn print_verify_breakdown(label: &str, t: &VerifyTimings) {
    let decomp_tot = t.point_decomp_pk_ms + t.point_decomp_aux_ms;
    let pure_core = t.basis_pk_ms
        + t.basis_aux_ms
        + t.kani6d_chain_ms
        + t.wht4096_split_ms
        + t.align_ms
        + t.challenge_walk_ms;
    println!("  [{label}]");
    println!(
        "    Wire unpack (strict canon)     : {:8.3} ms",
        t.wire_unpack_ms
    );
    println!(
        "    Point decomp (pk / aux')       : {:8.2} ms / {:8.2} ms  (sum = {:8.2} ms)",
        t.point_decomp_pk_ms, t.point_decomp_aux_ms, decomp_tot
    );
    println!(
        "    H_7 membership (4eq+full10 2x) : {:8.3} ms",
        t.h7_check_ms
    );
    println!(
        "    Canonical O_7^+ basis (pk/aux) : {:8.2} ms / {:8.2} ms",
        t.basis_pk_ms, t.basis_aux_ms
    );
    println!(
        "    6D-Kani e_ver chain            : {:8.2} ms  [k1={:.2}, glue={:.2}, init={:.2}, tree={:.2}]",
        t.kani6d_chain_ms, t.kani_prof_ms[0], t.kani_prof_ms[1], t.kani_prof_ms[2], t.kani_prof_ms[3]
    );
    println!(
        "    WHT-4096 split (784/2080)      : {:8.3} ms",
        t.wht4096_split_ms
    );
    println!(
        "    Sp_6(F_2) H_7 frame alignment  : {:8.3} ms",
        t.align_ms
    );
    println!(
        "    43-step WHT-16 SHA-256 walk    : {:8.2} ms",
        t.challenge_walk_ms
    );
    println!(
        "    Core (Basis + Kani + Walk)     : {:8.2} ms",
        pure_core
    );
    println!(
        "    ==> TOTAL END-TO-END VERIFY    : {:8.2} ms <==",
        t.total_ms
    );
}

fn bench_profile_full<F: FieldExt2>(
    profile_name: &str,
    entry: &std::collections::HashMap<String, rust_humbert7sign_e2e::protocol::JsonVal>,
    e_sk_walk: usize,
    n_runs: usize,
) {
    println!("\n================================================================================");
    println!("PROFILE: {profile_name} — FULL END-TO-END REAL SHA-256 (L_ch = 43) BENCHMARK");
    println!("================================================================================");

    let w = parse_z10_e0_witness::<F>(entry);

    // 1. Online pure-Rust KeyGen WHT-16 walk + encoding + canonical basis
    let steps: Vec<usize> = (0..e_sk_walk).map(|i| (i * 5 + 3) & 7).collect();
    let kg = keygen_wht16_online::<F>(w.u_pk, &steps, w.e_ver).expect("online KeyGen");
    // Raw 43-step WHT-16 walk latency (direct step_h7 without 9-neighbor sort)
    let t_raw43 = Instant::now();
    let mut cur = w.u_pk;
    for i in 0..43usize {
        cur = step_h7(&cur, (i * 5 + 1) & 7, false).unwrap();
    }
    let ms_raw43 = t_raw43.elapsed().as_secs_f64() * 1000.0;
    assert!(check_4eq(&cur));

    println!(
        "  [Online KeyGen WHT-16 ({e_sk_walk} steps)] walk={:.2} ms | Tier-4 pk enc={:.3} ms ({} B) | Z8 Tier-3 pk enc+tag={:.2} ms ({} B, tag={}) | canon basis={:.2} ms",
        kg.walk_ms,
        kg.encode_tier4_ms,
        kg.pk_tier4.len(),
        kg.encode_z8_tier3_ms,
        kg.pk_z8_tier3.len(),
        kg.tier3_tag,
        kg.basis_ms,
    );
    println!(
        "  [Raw 43-step WHT-16 walk (no 9-nb sort)] {:.3} ms ({:.2} us/step)",
        ms_raw43,
        ms_raw43 * 1000.0 / 43.0
    );

    // 2. Online pure-Rust 43-step SHA-256 Challenge Walk + dual_ch
    let ch_walk = commit_and_challenge_walk_online(&w.u_pk, &w.u_com, &w.msg, w.l_ch).unwrap();
    println!(
        "  [Online SHA-256 43-step Walk (9-nb sorted)] fwd={:.2} ms | dual_ch={:.2} ms | sum={:.2} ms",
        ch_walk.fwd_ms,
        ch_walk.dual_ms,
        ch_walk.fwd_ms + ch_walk.dual_ms
    );

    // 3. Pure-Rust Sign completion from E_0^3 witness -> BOTH Tier-4 and Z8 Tier-3 wire signatures
    let signed = sign_from_z10_witness(&w).expect("Rust Sign from E_0^3 witness");
    println!(
        "  [Wire Sizes (e_ver={}, L_ch={})]",
        signed.e_ver, w.l_ch
    );
    println!(
        "    Tier-4 (Track Z3)        : pk = {:3} B, sig = {:3} B, total = {:3} B  (piv={}, u2'={}, cf={})",
        signed.pk_tier4.len(),
        signed.sig_tier4.len(),
        signed.pk_tier4.len() + signed.sig_tier4.len(),
        signed.piv,
        signed.u2_bits,
        signed.ch_factor
    );
    println!(
        "    Z8 Mixed-Radix Tier-3    : pk = {:3} B, sig = {:3} B, total = {:3} B  (pk_tag={}, aux_tag={})",
        signed.pk_z8_tier3.len(),
        signed.sig_z8_tier3.len(),
        signed.pk_z8_tier3.len() + signed.sig_z8_tier3.len(),
        signed.pk_tier3_tag,
        signed.aux_tier3_tag
    );
    println!(
        "  [Signer Rust Sub-Steps] walk_chk={:.2} ms | basis_pk={:.2} ms | basis_aux={:.2} ms | 6D_PH+M_o7={:.2} ms | Kani_chk={:.2} ms",
        signed.timings_tier4.challenge_check_ms,
        signed.timings_tier4.basis_pk_ms,
        signed.timings_tier4.basis_aux_ms,
        signed.timings_tier4.ph6d_and_m_o7_ms,
        signed.timings_tier4.kani6d_selfcheck_ms,
    );
    println!(
        "  [Signer Wire Encode]    Tier-4 sig={:.3} ms | Z8 Tier-3 sig (incl. tag search!)={:.2} ms",
        signed.timings_tier4.wire_encode_sig_ms,
        signed.timings_z8_tier3.wire_encode_sig_ms,
    );
    let pt = entry["py_timings_ms"].as_obj();
    let py_sum = pt["keygen_e0"].as_f64()
        + pt["commit_e0"].as_f64()
        + pt["challenge_walk"].as_f64()
        + pt["hensel_isog2ideal"].as_f64()
        + pt["lll_hnf"].as_f64()
        + pt["s4_qlapoti"].as_f64()
        + pt["s5_push_e0"].as_f64();
    println!(
        "  [Signer Precomputed Python E_0^3 Witness (z10_sha256_vectors.json)]"
    );
    println!(
        "    keygen_e0={:.1} ms | commit_e0={:.1} ms | ch_walk={:.1} ms | hensel={:.1} ms | lll_hnf={:.1} ms | s4_qlapoti={:.1} ms | s5_push_e0={:.1} ms | py_sum={:.1} ms",
        pt["keygen_e0"].as_f64(),
        pt["commit_e0"].as_f64(),
        pt["challenge_walk"].as_f64(),
        pt["hensel_isog2ideal"].as_f64(),
        pt["lll_hnf"].as_f64(),
        pt["s4_qlapoti"].as_f64(),
        pt["s5_push_e0"].as_f64(),
        py_sum,
    );

    // 4. Prepare cached pk for Warm Verify
    let (prep_t4, _, _, _) =
        prepare_pk_from_wire::<F>(WireFormat::Tier4, &signed.pk_tier4, signed.e_ver).unwrap();
    let (prep_t3, _, _, _) =
        prepare_pk_from_wire::<F>(WireFormat::Z8Tier3, &signed.pk_z8_tier3, signed.e_ver).unwrap();

    // 5. Run n_runs timed iterations of Cold & Warm Verify for BOTH formats!
    let mut t4_cold = Vec::with_capacity(n_runs);
    let mut t4_warm = Vec::with_capacity(n_runs);
    let mut t3_cold = Vec::with_capacity(n_runs);
    let mut t3_warm = Vec::with_capacity(n_runs);

    for _ in 0..n_runs {
        let r = verify_full::<F>(
            WireFormat::Tier4,
            w.e_ver_base,
            w.l_ch,
            &signed.pk_tier4,
            &signed.sig_tier4,
            &w.msg,
            None,
        )
        .unwrap();
        assert_eq!(r.n_van, 784);
        t4_cold.push(r.timings);

        let r = verify_full::<F>(
            WireFormat::Tier4,
            w.e_ver_base,
            w.l_ch,
            &signed.pk_tier4,
            &signed.sig_tier4,
            &w.msg,
            Some(&prep_t4),
        )
        .unwrap();
        assert_eq!(r.n_van, 784);
        t4_warm.push(r.timings);

        let r = verify_full::<F>(
            WireFormat::Z8Tier3,
            w.e_ver_base,
            w.l_ch,
            &signed.pk_z8_tier3,
            &signed.sig_z8_tier3,
            &w.msg,
            None,
        )
        .unwrap();
        assert_eq!(r.n_van, 784);
        t3_cold.push(r.timings);

        let r = verify_full::<F>(
            WireFormat::Z8Tier3,
            w.e_ver_base,
            w.l_ch,
            &signed.pk_z8_tier3,
            &signed.sig_z8_tier3,
            &w.msg,
            Some(&prep_t3),
        )
        .unwrap();
        assert_eq!(r.n_van, 784);
        t3_warm.push(r.timings);
    }

    println!("\n  --- VERIFY MEDIANS OVER {n_runs} RUNS ({profile_name}, e_ver={}, L_ch={}) ---", signed.e_ver, w.l_ch);
    print_verify_breakdown("Tier-4 COLD Verify", &median_timings(&t4_cold));
    print_verify_breakdown("Tier-4 WARM Verify (cached pk)", &median_timings(&t4_warm));
    print_verify_breakdown("Z8 Mixed-Radix Tier-3 COLD Verify", &median_timings(&t3_cold));
    print_verify_breakdown("Z8 Mixed-Radix Tier-3 WARM Verify (cached pk)", &median_timings(&t3_warm));
}

fn main() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let research_root = manifest_dir.parent().unwrap().parent().unwrap().to_path_buf();
    let track_u_rel = "track_u_genus3_6dkani_and_higher_g/output/kani6d_vectors_p130_p192.json";
    let track_u_btc = research_root.join("humbert254_pqc_v5").join(track_u_rel);
    let track_u_path = if track_u_btc.exists() { track_u_btc } else { research_root.join("pqc_v5").join(track_u_rel) };
    let z8_dir = manifest_dir.parent().unwrap().join("track_z8_mixed_radix_wire");
    let z10_path = manifest_dir.join("output/z10_sha256_vectors.json");

    println!("================================================================================");
    println!("TRACK Z10 — FULL END-TO-END SAFE-RUST `Humbert7Sign-2D` BENCHMARK (Apple M4 Pro)");
    println!("Crate: rust_humbert7sign_e2e | #![forbid(unsafe_code)] | 0 external crates");
    println!("================================================================================");

    // Warm up static OnceLock tables (I_10 72-poly + Tier-4 + Tier-3 Markowitz schedule)
    let t_init = Instant::now();
    let raw_u = fs::read_to_string(&track_u_path).expect("read track U vectors");
    let json_u = parse_json(&raw_u);
    let u_map = json_u.as_obj();
    let pk130_u: [Fp2P130C11; 8] = parse_p8(&u_map["P130_C11"].as_obj()["u_pk"]);
    let _ = decompress_tier4(&[pk130_u[1], pk130_u[2], pk130_u[3], pk130_u[4]]).unwrap();
    let _ = decompress_tier3_candidates(&[pk130_u[1], pk130_u[2], pk130_u[3]]).unwrap();
    let ms_init = t_init.elapsed().as_secs_f64() * 1000.0;
    println!("\n[0] One-time I_10(H_7) + Tier-4 + Tier-3 Two-Stage Markowitz table init + first solve: {:.2} ms", ms_init);

    // 1. O_7^+-KLPT pure-Rust primitives quick check
    let t_klpt = Instant::now();
    let (cvp_pt, _, _) = voronoi_cvp_o7([1.23, -0.45, 0.67]);
    let g_red = reduce_o7_ideal(&[O7::new(35, -10, 5), O7::new(-20, 25, 10)]);
    let rep = represent_integer_o0(83, O7::from_int(1 << 12)).unwrap();
    let mut corn_cnt = 0usize;
    for c0 in 1021..1060i128 {
        let pi0 = O7::new(c0, 1, 1);
        if pi0.is_totally_positive() && pi0.norm() % 4 == 1 && is_prime_u64(pi0.norm() as u64) {
            let (x, y, _) = cornacchia_o7i(pi0).unwrap();
            assert_eq!(x.sqr().add(y.sqr()), pi0);
            corn_cnt += 1;
        }
    }
    println!(
        "[1] Pure-Rust O_7^+-KLPT self-check ({:.3} ms): CVP={:?}, red={:?}, RepInt(2^12)=OK, Cornacchia={corn_cnt} primes OK",
        t_klpt.elapsed().as_secs_f64() * 1000.0,
        cvp_pt.0,
        g_red.0,
    );
    let _ = rep;

    // 2. Track Z8 JSONL byte-exact decompression benchmark (all 6 Track U/Z8 points!)
    println!("\n[2] Track Z8 Mixed-Radix JSONL Byte-Exact Decompression Replay (6/6 Track U points):");
    for (prof, exp_len) in [("P130_C11", 98usize), ("P194_C19", 146usize)] {
        let jsonl = fs::read_to_string(z8_dir.join(format!("{prof}.jsonl"))).unwrap();
        for line in jsonl.lines().filter(|l| !l.trim().is_empty()) {
            let row = parse_json(line);
            let obj = row.as_obj();
            let pt_name = obj["point"].as_str();
            let wire = hex_to_bytes(obj["wire"].as_str());
            assert_eq!(wire.len(), exp_len);
            if prof == "P130_C11" {
                let gt: [Fp2P130C11; 8] = parse_p8(&u_map[prof].as_obj()[pt_name]);
                let (rec, u_ms, d_ms) = decode_point_wire::<Fp2P130C11>(WireFormat::Z8Tier3, &wire, "z8").unwrap();
                assert_eq!(rec, gt);
                let (re, _) = encode_point_wire(WireFormat::Z8Tier3, &gt).unwrap();
                assert_eq!(re, wire);
                println!("  {prof} {pt_name:<12} | {exp_len} B | BYTE-EXACT=true | unpack={u_ms:.3} ms | Tier-3 decomp={d_ms:.2} ms");
            } else {
                let gt: [Fp2P194C19; 8] = parse_p8(&u_map[prof].as_obj()[pt_name]);
                let (rec, u_ms, d_ms) = decode_point_wire::<Fp2P194C19>(WireFormat::Z8Tier3, &wire, "z8").unwrap();
                assert_eq!(rec, gt);
                let (re, _) = encode_point_wire(WireFormat::Z8Tier3, &gt).unwrap();
                assert_eq!(re, wire);
                println!("  {prof} {pt_name:<12} | {exp_len} B | BYTE-EXACT=true | unpack={u_ms:.3} ms | Tier-3 decomp={d_ms:.2} ms");
            }
        }
    }

    // 3. Track U / Z3 original cryptographic diamonds (P130_C11 e_ver=67: 366/290 B, P194_C19 e_ver=99: 530/422 B)
    println!("\n[3] Original Track U / Z3 6D-Kani Diamonds (Zero-Oracle Pure-Rust Wire Verification):");
    {
        let d130 = parse_track_u_diamond::<Fp2P130C11>(u_map["P130_C11"].as_obj());
        let (b130, vid130) = compress_track_u_diamond(&d130, 67, 43).unwrap();
        let o4 = verify_diamond_wire::<Fp2P130C11>(WireFormat::Tier4, 67, 43, &b130.pk_tier4, &b130.sig_tier4, &vid130, None).unwrap();
        let o3 = verify_diamond_wire::<Fp2P130C11>(WireFormat::Z8Tier3, 67, 43, &b130.pk_z8_tier3, &b130.sig_z8_tier3, &vid130, None).unwrap();
        assert!(check_full10(&o4.u_ch_aligned) && o4.n_van == 784 && o3.n_van == 784);
        println!(
            "  P130_C11 (e_ver=67, piv={}, u2'={}): Tier-4 {}/{}={} B ({:.1} ms cold) | Z8 Tier-3 {}/{}={} B ({:.1} ms cold) | n_van=784/2080 OK",
            b130.piv, b130.u2_bits,
            b130.pk_tier4.len(), b130.sig_tier4.len(), b130.pk_tier4.len() + b130.sig_tier4.len(), o4.timings.total_ms,
            b130.pk_z8_tier3.len(), b130.sig_z8_tier3.len(), b130.pk_z8_tier3.len() + b130.sig_z8_tier3.len(), o3.timings.total_ms
        );

        let d194 = parse_track_u_diamond::<Fp2P194C19>(u_map["P194_C19"].as_obj());
        let (b194, vid194) = compress_track_u_diamond(&d194, 98, 43).unwrap();
        let o4 = verify_diamond_wire::<Fp2P194C19>(WireFormat::Tier4, 98, 43, &b194.pk_tier4, &b194.sig_tier4, &vid194, None).unwrap();
        let o3 = verify_diamond_wire::<Fp2P194C19>(WireFormat::Z8Tier3, 98, 43, &b194.pk_z8_tier3, &b194.sig_z8_tier3, &vid194, None).unwrap();
        assert!(check_full10(&o4.u_ch_aligned) && o4.n_van == 784 && o3.n_van == 784);
        println!(
            "  P194_C19 (e_ver=99, piv={}, u2'={}): Tier-4 {}/{}={} B ({:.1} ms cold) | Z8 Tier-3 {}/{}={} B ({:.1} ms cold) | n_van=784/2080 OK",
            b194.piv, b194.u2_bits,
            b194.pk_tier4.len(), b194.sig_tier4.len(), b194.pk_tier4.len() + b194.sig_tier4.len(), o4.timings.total_ms,
            b194.pk_z8_tier3.len(), b194.sig_z8_tier3.len(), b194.pk_z8_tier3.len() + b194.sig_z8_tier3.len(), o3.timings.total_ms
        );
    }

    // 4. Full End-to-End Real-SHA-256 (L_ch = 43) Sign & Verify Medians (P130_C11 & P194_C19)
    let raw_z10 = fs::read_to_string(&z10_path).expect("read output/z10_sha256_vectors.json");
    let json_z10 = parse_json(&raw_z10);
    let z10_map = json_z10.as_obj();

    bench_profile_full::<Fp2P130C11>("P130_C11 (130b, 3-limb)", z10_map["P130_C11"].as_obj(), 120, 5);
    bench_profile_full::<Fp2P194C19>("P194_C19 (194b, 4-limb)", z10_map["P194_C19"].as_obj(), 180, 5);

    println!("\n================================================================================");
    println!("ALL TRACK Z10 END-TO-END BENCHMARKS & CROSS-VERIFICATIONS COMPLETED CLEANLY!");
    println!("================================================================================");
}
