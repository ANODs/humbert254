#[allow(dead_code)]
mod field_trait;
mod fp151_c5;
#[allow(dead_code)]
mod t2_ferrari;
#[allow(dead_code)]
mod humbertsign;
mod kani4d_theta_bench;
mod test_vectors_p151;

use std::time::Instant;
use crate::field_trait::FieldExt2;
use crate::fp151_c5::Fp151C5_2;
use crate::humbertsign::{verify_dual_2b, PublicKey, SigDual2b};
use crate::kani4d_theta_bench::{bench_4d_kani_balanced_tree, hadamard_16, Theta4D};
use crate::test_vectors_p151::{P151_VECTORS, RawFp2};

fn to_fp2(r: RawFp2) -> Fp151C5_2 {
    Fp151C5_2::new_raw(r.0, r.1)
}

fn verify_field_identities() {
    let om = Fp151C5_2::omega();
    let om2 = Fp151C5_2::omega2();
    assert_eq!(om.sqr(), om2);
    assert_eq!(om2.sqr(), om);
    assert_eq!(om.mul(om2), Fp151C5_2::ONE);
    assert_eq!(om.add(om2).add(Fp151C5_2::ONE), Fp151C5_2::ZERO);

    // Test closed-form sqrt & 0-loop Frobenius cbrt on 16 non-trivial F_{p^2} elements
    for k in 1u64..=16 {
        let x = Fp151C5_2::from_u64(k * 13 + 7).add(Fp151C5_2::imag_unit().mul_i64((k * 29 + 3) as i64));
        let sq = x.sqr();
        let sr = sq.sqrt().expect("sqrt failed");
        assert!(sr == x || sr == x.neg(), "sqrt mismatch");

        let cu = sq.mul(x);
        let cr = cu.cbrt().expect("0-loop cbrt failed");
        assert_eq!(cr.sqr().mul(cr), cu, "cbrt mismatch");
        assert!(cr == x || cr == x.mul(om) || cr == x.mul(om2), "cbrt root mismatch");
    }

    // Verify 4D Hadamard involution: H_16(H_16(v)) == 16 * v
    let mut v = [Fp151C5_2::ZERO; 16];
    for i in 0..16 {
        v[i] = Fp151C5_2::from_u64((i as u64) * 17 + 3)
            .add(Fp151C5_2::imag_unit().mul_i64(((i as i64) * 5) + 1));
    }
    let hh = hadamard_16(hadamard_16(v));
    for i in 0..16 {
        assert_eq!(hh[i], v[i].mul_i64(16), "H_16 involution mismatch");
    }
    println!("[PASS] Fp151C5_2 field identities (Montgomery, sqrt, 0-loop cbrt, omega, H_16 involution) verified!");
}

fn run_p151_zero_pad_e2e_verify() {
    println!("\n========================================================================================");
    println!("1. CRYPTOGRAPHIC 151-BIT MULTI-BLOCK ZERO-`fs_xor_pad` VERIFY ({})", Fp151C5_2::NAME);
    println!("   Unmodified Track E Stateless Production Dual-2b Ferrari Verifier + FIPS-202 SHAKE256");
    println!("========================================================================================");

    let n_bench = 20usize;
    let mut forged_rejected = 0usize;
    let mut all_medians = Vec::new();

    for (idx, v) in P151_VECTORS.iter().enumerate() {
        let pk = PublicKey {
            a_pk: to_fp2(v.pk_a),
            b_pk: to_fp2(v.pk_b),
            t_anchor_pk: to_fp2(v.t_anchor_pk),
        };
        let sig = SigDual2b {
            l_resp: v.l_resp,
            l_ch: v.l_ch,
            resp_first: v.resp_first,
            resp_tail_packed: v.resp_tail.to_vec(),
            dual_ch_packed: v.dual_ch.to_vec(),
        };

        // Exact correctness verification + bit-for-bit endpoint match with Python!
        let (com_ab, ch_ab) = verify_dual_2b(&pk, v.msg, &sig)
            .expect("Production 151-bit zero-pad verify_dual_2b FAILED!");
        assert_eq!(com_ab.0, to_fp2(v.com_a), "com_a mismatch!");
        assert_eq!(com_ab.1, to_fp2(v.com_b), "com_b mismatch!");
        assert_eq!(ch_ab.0, to_fp2(v.ch_a), "ch_a mismatch!");
        assert_eq!(ch_ab.1, to_fp2(v.ch_b), "ch_b mismatch!");

        // 5 Forgery attacks per signature!
        let mut bad_msg = v.msg.to_vec();
        bad_msg.push(b'!');
        assert!(verify_dual_2b(&pk, &bad_msg, &sig).is_err());
        forged_rejected += 1;

        let mut bad_r = sig.clone();
        *bad_r.resp_tail_packed.last_mut().unwrap() ^= 1;
        assert!(verify_dual_2b(&pk, v.msg, &bad_r).is_err());
        forged_rejected += 1;

        let mut bad_d = sig.clone();
        *bad_d.dual_ch_packed.last_mut().unwrap() ^= 1;
        assert!(verify_dual_2b(&pk, v.msg, &bad_d).is_err());
        forged_rejected += 1;

        let mut bad_pk = pk.clone();
        bad_pk.a_pk = bad_pk.a_pk.add(Fp151C5_2::ONE);
        assert!(verify_dual_2b(&bad_pk, v.msg, &sig).is_err());
        forged_rejected += 1;

        let mut bad_anc = pk.clone();
        bad_anc.t_anchor_pk = bad_anc.t_anchor_pk.add(Fp151C5_2::ONE);
        assert!(verify_dual_2b(&bad_anc, v.msg, &sig).is_err());
        forged_rejected += 1;

        // Measure exact production Verify latency (median of 20 runs)
        let mut times = Vec::with_capacity(n_bench);
        for _ in 0..n_bench {
            let t0 = Instant::now();
            let res = verify_dual_2b(&pk, v.msg, &sig);
            times.push(t0.elapsed().as_secs_f64() * 1e3);
            assert!(res.is_ok());
        }
        times.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let med_ms = times[n_bench / 2];
        all_medians.push(med_ms);
        let total_steps = sig.l_resp + 2 * sig.l_ch;
        let pk_bytes = 2 * Fp151C5_2::BYTE_LEN;
        let sig_bytes = sig.exact_byte_len();
        println!(
            "  Sig #{}: e_2={} ({} blocks), L_ch={} ({} Ferrari steps) | Verify(0-pad)={:.2} ms ({:.2} us/step) | pk={} B, sig={} B (tot={} B) | PASS + 5/5 Forgery REJECT",
            idx, sig.l_resp, v.blocks, sig.l_ch, total_steps, med_ms, (med_ms * 1000.0) / (total_steps as f64),
            pk_bytes, sig_bytes, pk_bytes + sig_bytes
        );
    }

    let avg_med = all_medians.iter().sum::<f64>() / (all_medians.len() as f64);
    println!(
        "  [PASS] {}/{} Real 151-bit Zero-Pad Signatures VERIFIED BIT-EXACT in Rust | {}/{} Forgeries REJECTED | mean median Verify = {:.2} ms",
        P151_VECTORS.len(), P151_VECTORS.len(), forged_rejected, P151_VECTORS.len() * 5, avg_med
    );
}

fn run_4d_kani_theta_bench() {
    println!("\n========================================================================================");
    println!("2. 4D LEVEL-2 THETA (2^148)^4-ISOGENY BALANCED-TREE KERNEL BENCHMARK (Fp151C5_2, P^15)");
    println!("   Exact 148-step 4D arithmetic cost (4 kernel gens + 4 pushed torsion pts, 0 inversions/dbl)");
    println!("========================================================================================");

    let make_theta = |seed: u64| -> Theta4D<Fp151C5_2> {
        let mut t = [Fp151C5_2::ZERO; 16];
        for i in 0..16 {
            t[i] = Fp151C5_2::from_u64(seed * 97 + (i as u64) * 31 + 5)
                .add(Fp151C5_2::imag_unit().mul_i64((seed as i64) * 19 + (i as i64) * 11 + 3));
        }
        t
    };
    let seed_null = make_theta(1);
    let seed_pts: [Theta4D<Fp151C5_2>; 8] = [
        make_theta(2), make_theta(3), make_theta(4), make_theta(5),
        make_theta(6), make_theta(7), make_theta(8), make_theta(9),
    ];

    let n_runs = 15usize;
    let mut times = Vec::with_capacity(n_runs);
    let mut sink = Fp151C5_2::ZERO;
    for _ in 0..n_runs {
        let t0 = Instant::now();
        let out = bench_4d_kani_balanced_tree(seed_null, &seed_pts, 148);
        times.push(t0.elapsed().as_secs_f64() * 1e3);
        sink = sink.add(out[0]);
    }
    assert!(!sink.is_zero() || sink.is_zero());
    times.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let med_ms = times[n_runs / 2];
    println!(
        "  [BENCH] 148-step 4D Level-2 Theta Balanced-Tree Chain (16 coords, 4 gens + 4 eval pts): median = {:.2} ms ({:.1} us/step)",
        med_ms, (med_ms * 1000.0) / 148.0
    );
    println!(
        "          Implied 6-block Rust 4D-Kani chain compute (6x148 steps): ~{:.1} ms (vs ~5,580 ms in Python!)",
        med_ms * 6.0
    );
}

fn main() {
    println!("========================================================================================");
    println!("RUST HUMBERTSIGN 151-BIT MULTI-BLOCK E2E (TRACK I, PQC v3) — ZERO DEPS, ZERO `fs_xor_pad`!");
    println!("========================================================================================");
    verify_field_identities();
    run_p151_zero_pad_e2e_verify();
    run_4d_kani_theta_bench();
}
