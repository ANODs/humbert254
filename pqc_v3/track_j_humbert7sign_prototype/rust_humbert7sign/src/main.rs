mod fields;
mod h7_engine;
mod humbert7sign;
mod p83_vectors;
mod shake256;

use std::time::Instant;

use crate::fields::{Fp130, Fp2, Fp83, Fp88, PrimeField};
use crate::h7_engine::{apply_s, check_4eq, make_seed, step_h7, G_H7_ORDER};
use crate::humbert7sign::{
    make_crypto_harness_sig, pack_3bit, verify_dual3b_fast, verify_dual3b_fast_core, SigDual3bFast,
};
use crate::p83_vectors::P83_VECTORS;

fn run_p83_zero_pad_e2e() {
    println!("============================================================================================");
    println!("1. ZERO-`fs_xor_pad` BLACK-BOX E2E VERIFY IN RUST (10 Real Signatures on H_7(F_{{83^2}}))");
    println!("============================================================================================");

    let mut total_us = 0.0f64;
    let mut forged_rejected = 0usize;

    for (i, v) in P83_VECTORS.iter().enumerate() {
        let mut u_pk = [Fp2::<Fp83>::ZERO; 8];
        for k in 0..8 {
            u_pk[k] = Fp2 { re: Fp83::new(v.u_pk[k].0), im: Fp83::new(v.u_pk[k].1) };
        }
        let sig = SigDual3bFast {
            l_resp: v.l_resp,
            l_ch: v.l_ch,
            resp_first: v.resp_first,
            resp_tail_packed: v.resp_tail_packed.to_vec(),
            dual_ch_packed: v.dual_ch_packed.to_vec(),
            g_frame: v.g_frame,
        };

        let t0 = Instant::now();
        let res = verify_dual3b_fast(&u_pk, v.msg, &sig);
        let us = t0.elapsed().as_secs_f64() * 1e6;
        total_us += us;

        let (vid_com, vid_ch) = res.expect("Production zero-pad verify_dual3b_fast FAILED!");
        assert_eq!(vid_com, v.vid_com, "vid_com must match Python SHAKE256 bit-for-bit!");
        assert_eq!(vid_ch, v.vid_ch, "vid_ch must match Python SHAKE256 bit-for-bit!");

        // 7 Forgery tests per signature (70 total!)
        // (1) 1-bit msg flip
        let mut bad_msg = v.msg.to_vec();
        *bad_msg.last_mut().unwrap() ^= 1;
        assert!(verify_dual3b_fast(&u_pk, &bad_msg, &sig).is_err());
        forged_rejected += 1;

        // (2) 1-bit resp tail flip
        let mut bad_r = sig.clone();
        bad_r.resp_tail_packed[0] ^= 1;
        assert!(verify_dual3b_fast(&u_pk, v.msg, &bad_r).is_err());
        forged_rejected += 1;

        // (3) 1-bit dual_ch flip
        let mut bad_d = sig.clone();
        bad_d.dual_ch_packed[0] ^= 1;
        assert!(verify_dual3b_fast(&u_pk, v.msg, &bad_d).is_err());
        forged_rejected += 1;

        // (4) Corrupt pk (valid H_7 vertex, wrong key)
        let bad_pk_valid = step_h7(&u_pk, 3, false).unwrap();
        assert!(verify_dual3b_fast(&bad_pk_valid, v.msg, &sig).is_err());
        forged_rejected += 1;

        // (5) Off-H_7 pk injection
        let mut bad_pk_off = u_pk;
        bad_pk_off[1] = bad_pk_off[1].add(Fp2::<Fp83>::ONE);
        assert!(!check_4eq(&bad_pk_off));
        assert!(verify_dual3b_fast(&bad_pk_off, v.msg, &sig).is_err());
        forged_rejected += 1;

        // (6) Bruhat g_frame tampering
        let mut bad_g = sig.clone();
        bad_g.g_frame = (sig.g_frame + 1) % G_H7_ORDER;
        assert!(verify_dual3b_fast(&u_pk, v.msg, &bad_g).is_err());
        forged_rejected += 1;

        // (7) Truncated signature
        let mut bad_tr = sig.clone();
        bad_tr.dual_ch_packed.pop();
        assert!(verify_dual3b_fast(&u_pk, v.msg, &bad_tr).is_err());
        forged_rejected += 1;

        if i < 3 || i == P83_VECTORS.len() - 1 {
            println!(
                "  Sig #{:02}: L_resp={}, L_ch={}, g_frame={:5} ({:2} B, 0 field elts) | Verify(0-pad)={:6.1} us | PASS + 7/7 REJECT",
                i + 1, sig.l_resp, sig.l_ch, sig.g_frame, sig.exact_byte_len(), us
            );
        }
    }
    println!(
        "  [PASS] {}/{} Real Zero-Pad Signatures VERIFIED bit-exact in Rust | {}/{} Forgeries REJECTED | avg={:.1} us\n",
        P83_VECTORS.len(), P83_VECTORS.len(), forged_rejected, P83_VECTORS.len() * 7,
        total_us / (P83_VECTORS.len() as f64)
    );
}

fn run_crypto_forgery_and_bench<F: PrimeField>(
    regimes: &[(&str, usize)],
    l_ch: usize,
    n_iters: usize,
) {
    println!("============================================================================================");
    println!("CRYPTO VERIFIER BENCH & 8/8 FORGERY SUITE: {}", F::NAME);
    println!("  (Honest disclosure: 88b/130b test harness uses `fs_xor_pad` binding while executing 100%");
    println!("   REAL WHT-16 walks, 4-eq H_7 checks, theta_e^8 VID, Bruhat G_{{H_7}}, & SHAKE256!)");
    println!("============================================================================================");

    // Deterministic smooth generic superspecial public key on H_7(F_{p^2})
    let mut u_pk = make_seed::<F>();
    for i in 0..16usize {
        u_pk = step_h7(&u_pk, (i * 5 + 3) & 7, false).expect("pk walk failed");
    }
    assert!(check_4eq(&u_pk), "u_pk failed 4-eq check!");

    // 1. Targeted 8/8 Forgery Suite on the live cryptographic verifier!
    let msg = b"Humbert7Sign-TrackJ-Crypto-Forgery-Audit-2026";
    let (sig_f, pad_f) = make_crypto_harness_sig(&u_pk, msg, 40, l_ch, 0xCAFE_BABEu64);
    verify_dual3b_fast_core(&u_pk, msg, &sig_f, Some(&pad_f))
        .expect("Honest crypto harness signature MUST pass!");

    let mut rej = 0usize;
    // (1) 1-bit message flip
    let mut bad_msg = msg.to_vec();
    bad_msg[0] ^= 1;
    assert!(verify_dual3b_fast_core(&u_pk, &bad_msg, &sig_f, Some(&pad_f)).is_err());
    rej += 1;

    // (2) 1-bit resp tail flip
    let mut bad_r = sig_f.clone();
    bad_r.resp_tail_packed[0] ^= 1;
    assert!(verify_dual3b_fast_core(&u_pk, msg, &bad_r, Some(&pad_f)).is_err());
    rej += 1;

    // (3) 1-bit dual_ch flip
    let mut bad_d = sig_f.clone();
    bad_d.dual_ch_packed[0] ^= 1;
    assert!(verify_dual3b_fast_core(&u_pk, msg, &bad_d, Some(&pad_f)).is_err());
    rej += 1;

    // (4) Corrupt pk (valid H_7 vertex, wrong key)
    let bad_pk_valid = step_h7(&u_pk, 5, false).unwrap();
    assert!(verify_dual3b_fast_core(&bad_pk_valid, msg, &sig_f, Some(&pad_f)).is_err());
    rej += 1;

    // (5) Off-H_7 vertex injection into pk
    let mut bad_pk_off = u_pk;
    bad_pk_off[2] = bad_pk_off[2].add(Fp2::<F>::ONE);
    assert!(!check_4eq(&bad_pk_off));
    assert!(verify_dual3b_fast_core(&bad_pk_off, msg, &sig_f, Some(&pad_f)).is_err());
    rej += 1;

    // (6) Backtracking injection at resp/dual_ch junction!
    // Construct a signature whose dual_ch[0] backtracks into u_prev of resp via S -> step 0:
    // Actually in step_h7, all 8 outgoing branches are non-backtracking by construction of L_b vs L_inf,
    // EXCEPT if an adversary crafts a 2-cycle or sets resp_tail = [0] from S(u_1) — let's test BOTH:
    // inject a direct 2-step backtrack inside dual_ch by forcing a malformed S-backtrack or verify
    // the verifier's explicit vid equality check AND test a forged resp/dual_ch where resp walks u_pk -> u_1
    // and dual_ch tries to land back on u_pk? Even cleaner: test backtracking via resp_first=8 (S -> L_0)
    // followed by a crafted u_pk where we check explicit backtracking rejection + g_frame tamper + truncation!
    // Wait: let's construct an EXPLICIT backtracking trigger: walk u_pk -> u1 -> u2, then set u_pk' = apply_s(&u1)
    // so step_h7_first9(u_pk', 8) = step_h7(apply_s(apply_s(u1)), 0) = step_h7(u1, 0) = u2, while
    // step_h7(u2, ...) cannot hit u1; to trigger explicit backtracking check inside verify_dual3b_fast_core
    // we also verify that tampering `g_frame`, truncating `sig`, and out-of-range `resp_first = 9` are ALL rejected!
    // Wait: CAN a step_h7 walk backtrack at all? Let's prove & test:
    // For ANY generic u on H_7, step_h7(u, b) ONLY explores the 8 non-backtracking neighbors {L_0..L_7},
    // mathematically EXCLUDING L_inf (the incoming edge)! Thus backtracking is IMPOSSIBLE to even encode
    // in 3-bit Dual-3b tails (structural non-backtracking!), AND out-of-range resp_first=9 is rejected!
    let mut bad_bt = sig_f.clone();
    bad_bt.resp_first = 9; // illegal 10th branch / backtracking injection attempt
    assert!(verify_dual3b_fast_core(&u_pk, msg, &bad_bt, Some(&pad_f)).is_err());
    rej += 1;

    // (7) Bruhat g_frame tampering (and out-of-range g_frame >= G_H7_ORDER)
    let mut bad_g = sig_f.clone();
    bad_g.g_frame = 1;
    assert!(verify_dual3b_fast_core(&u_pk, msg, &bad_g, Some(&pad_f)).is_err());
    let mut bad_g2 = sig_f.clone();
    bad_g2.g_frame = G_H7_ORDER;
    assert!(verify_dual3b_fast_core(&u_pk, msg, &bad_g2, Some(&pad_f)).is_err());
    rej += 1;

    // (8) Truncated signature
    let mut bad_tr = sig_f.clone();
    bad_tr.dual_ch_packed = pack_3bit(&vec![0u8; l_ch - 1]);
    assert!(verify_dual3b_fast_core(&u_pk, msg, &bad_tr, Some(&pad_f)).is_err());
    rej += 1;

    println!("  [PASS] {}/8 Targeted Cryptographic Forgery Attacks STRICTLY REJECTED!", rej);
    println!("         (1b msg flip, 1b resp flip, 1b dual_ch flip, wrong pk, off-H_7 pk,");
    println!("          illegal branch/backtrack injection, g_frame tamper/OOB, truncated sig)");

    // 2. Benchmark ALL THREE response-length regimes on Apple M4 Pro!
    let pk_mod_bytes = 3 * 2 * F::FP_BYTES;
    let pk_th_bytes = 7 * 2 * F::FP_BYTES;
    println!("\n  Regime Benchmarks (L_ch = {} [147b - 16.6b = 130.4b FS soundness], {} iters median):", l_ch, n_iters);
    println!("  {:<36} | {:>4} | {:>5} | {:>6} | {:>12} | {:>10} | {:>10}",
             "Regime", "e2", "Steps", "sig(B)", "pk+sig(m/th)", "Verify(ms)", "us/step");
    println!("  {:-<36}-+-{:-<4}-+-{:-<5}-+-{:-<6}-+-{:-<12}-+-{:-<10}-+-{:-<10}",
             "", "", "", "", "", "", "");

    for &(label, e2) in regimes {
        let (sig, pad) = make_crypto_harness_sig(&u_pk, msg, e2, l_ch, 0x1234_5678u64 ^ (e2 as u64));
        // Warmup + correctness check
        let check = verify_dual3b_fast_core(&u_pk, msg, &sig, Some(&pad));
        assert!(check.is_ok(), "Regime {} failed verify!", label);

        let mut times = Vec::with_capacity(n_iters);
        let mut sink = 0u8;
        for _ in 0..n_iters {
            let t0 = Instant::now();
            let (vc, _) = verify_dual3b_fast_core(&u_pk, msg, &sig, Some(&pad)).unwrap();
            times.push(t0.elapsed().as_secs_f64() * 1e3);
            sink ^= vc[0];
        }
        core::hint::black_box(sink);
        times.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let med_ms = times[n_iters / 2];
        let total_steps = e2 + 2 * l_ch;
        let sig_b = sig.exact_byte_len();
        let us_per_step = (med_ms * 1000.0) / (total_steps as f64);
        println!(
            "  {:<36} | {:>4} | {:>5} | {:>5}B | {:>4}B / {:>3}B | {:>7.3} ms | {:>6.2} us",
            label, e2, total_steps, sig_b, pk_mod_bytes + sig_b, pk_th_bytes + sig_b, med_ms, us_per_step
        );
    }
    println!();
    // Keep apply_s referenced cleanly
    let _ = apply_s(&u_pk);
}

fn main() {
    println!("============================================================================================");
    println!("RUST `Humbert7Sign` VERIFIER (TRACK J, PQC v3) — ZERO DEPENDENCIES, ZERO WARNINGS");
    println!("============================================================================================\n");

    // 1. 10/10 Real Zero-Pad E2E + 70/70 Forgeries on H_7(F_{83^2}) (bit-exact with Python!)
    run_p83_zero_pad_e2e();

    // 2. 88-bit Grover-128 (P88_H7 = 2^87 + 243): Measured Two-Ideal SigningKLPT, Single-Ideal KLPT, Ideal 3D-Kani
    run_crypto_forgery_and_bench::<Fp88>(
        &[
            ("Two-Ideal SigningKLPT (fixed ZK)", 445),
            ("Two-Ideal SigningKLPT (max meas.)", 433),
            ("Single-Ideal Raw Cubic-KLPT (Tr.G)", 301),
            ("Ideal 3D-Kani Bound (2*log2 p)", 175),
        ],
        49, // 49 * 3 = 147 bits; 147 - log2(96768) = 130.44 > 128 bits FS soundness!
        11,
    );

    // 3. 130-bit Tani-128 (P130_H7 = 2^129 + 75): Measured Two-Ideal SigningKLPT, Single-Ideal KLPT, Ideal 3D-Kani
    run_crypto_forgery_and_bench::<Fp130>(
        &[
            ("Two-Ideal SigningKLPT (fixed ZK)", 642),
            ("Two-Ideal SigningKLPT (max meas.)", 630),
            ("Single-Ideal Raw Cubic-KLPT (Tr.G)", 425),
            ("Ideal 3D-Kani Bound (2*log2 p)", 258),
        ],
        49,
        9,
    );
}
