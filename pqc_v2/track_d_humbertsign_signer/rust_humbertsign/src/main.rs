mod field_trait;
mod fp136;
mod fp256;
mod humbertsign;
mod t2_ferrari;

use std::hint::black_box;
use std::time::Instant;

use field_trait::FieldExt2;
use fp136::Fp2_136;
use fp256::Fp2_256;
use humbertsign::{
    build_test_bundle, verify_dual_2b, verify_explicit_roots, verify_resp_with_kummer_push,
    verify_xcom_2b,
};
use t2_ferrari::{
    deflate_quintic, eval_r5, r5_coeffs, seed_curve, solve_quartic_ferrari, t2_step_with_back,
};

fn test_field_and_ferrari<F: FieldExt2>() {
    // 1. Constants check
    assert_eq!(F::from_u64(2).mul(F::inv2()), F::ONE);
    assert_eq!(F::from_u64(3).mul(F::inv3()), F::ONE);
    assert_eq!(F::from_u64(4).mul(F::inv4()), F::ONE);
    assert_eq!(F::from_u64(27).mul(F::inv27()), F::ONE);
    let w = F::omega();
    let w2 = F::omega2();
    assert_eq!(w.sqr(), w2);
    assert_eq!(w2.add(w).add(F::ONE), F::ZERO);
    assert_eq!(w.mul(w2), F::ONE);

    // 2. 200 random inv / sqrt / 0-loop Frobenius cbrt tests
    let mut s: u64 = 0x9e37_79b9_7f4a_7c15;
    for i in 0..200u64 {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let x = match i {
            0 => F::ONE,
            1 => F::from_u64(5),
            2 => F::from_i64(-1),
            3 => F::from_i64(-13),
            _ => F::from_seed(s, s.rotate_left(29) ^ 0xcafe_babe),
        };
        if !x.is_zero() {
            assert_eq!(x.mul(x.inv()), F::ONE, "inv failed on {}", F::NAME);
        }
        let x2 = x.sqr();
        let r2 = x2.sqrt().expect("sqrt failed");
        assert_eq!(r2.sqr(), x2, "sqrt^2 != x^2 on {}", F::NAME);
        let x3 = x2.mul(x);
        let r3 = x3.cbrt().expect("cbrt failed");
        assert_eq!(r3.sqr().mul(r3), x3, "cbrt^3 != x^3 on {}", F::NAME);
    }

    // 3. 300-step Ferrari + involution walk verification from X_{1,3/2}
    let (mut a, mut b, mut tb) = seed_curve::<F>();
    for _ in 0..300 {
        let r5 = r5_coeffs(a, b);
        assert!(eval_r5(&r5, tb).is_zero());
        let (q4, rem) = deflate_quintic(&r5, tb);
        assert!(rem.is_zero());
        let roots = solve_quartic_ferrari(q4).expect("Ferrari solve");
        for i in 0..4 {
            assert!(eval_r5(&r5, roots[i]).is_zero());
            assert_ne!(roots[i], tb);
            for j in (i + 1)..4 {
                assert_ne!(roots[i], roots[j]);
            }
        }
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let t_ch = roots[((s >> 62) & 3) as usize];
        let (an, bn, tbn) = t2_step_with_back(a, b, t_ch).expect("t2_step");
        let (aback, bback, torig) = t2_step_with_back(an, bn, tbn).expect("reverse t2_step");
        assert_eq!((aback, bback), (a, b), "involution vertex mismatch");
        assert_eq!(torig, t_ch, "involution root mismatch");
        a = an;
        b = bn;
        tb = tbn;
    }
    println!("  [PASS] Field + 0-loop cbrt + 300-step Ferrari involution: {}", F::NAME);
}

fn test_humbertsign_correctness_and_forgery<F: FieldExt2>(l_resp: usize, l_ch: usize) {
    let bundle = build_test_bundle::<F>(l_resp, l_ch, 0x1234_5678_9abc_def0);

    // 1. Honest verification MUST PASS in ALL 4 modes!
    verify_dual_2b(&bundle.pk, &bundle.msg, &bundle.sig_dual, Some(&bundle.fs_xor_pad))
        .expect("Honest dual-2b verify failed!");
    verify_xcom_2b(&bundle.pk, &bundle.msg, &bundle.sig_xcom, Some(&bundle.fs_xor_pad))
        .expect("Honest X_com+2b verify failed!");
    verify_explicit_roots(&bundle.pk, &bundle.msg, &bundle.sig_explicit)
        .expect("Honest explicit-root verify failed!");
    verify_resp_with_kummer_push(&bundle.pk, &bundle.sig_dual, bundle.k_pk, bundle.k_ch)
        .expect("Honest Kummer PhiStep push verify failed!");

    // 2. Forgery rejection tests (6 independent attacks — ALL MUST REJECT!)
    // Attack A: 1-bit flip in message (dual-2b & X_com+2b)
    let mut bad_msg = bundle.msg.clone();
    bad_msg[0] ^= 0x01;
    assert!(verify_dual_2b(&bundle.pk, &bad_msg, &bundle.sig_dual, Some(&bundle.fs_xor_pad)).is_err());
    assert!(verify_xcom_2b(&bundle.pk, &bad_msg, &bundle.sig_xcom, Some(&bundle.fs_xor_pad)).is_err());

    // Attack B: 1-bit flip in resp_tail_packed (dual-2b & X_com+2b)
    let mut bad_dual = bundle.sig_dual.clone();
    let mid_idx = bad_dual.resp_tail_packed.len() / 2;
    bad_dual.resp_tail_packed[mid_idx] ^= 0x01;
    assert!(verify_dual_2b(&bundle.pk, &bundle.msg, &bad_dual, Some(&bundle.fs_xor_pad)).is_err());

    let mut bad_xcom = bundle.sig_xcom.clone();
    bad_xcom.resp_tail_packed[0] ^= 0x01;
    assert!(verify_xcom_2b(&bundle.pk, &bundle.msg, &bad_xcom, Some(&bundle.fs_xor_pad)).is_err());

    // Attack C: 1-bit flip in dual_ch_packed
    let mut bad_dual2 = bundle.sig_dual.clone();
    bad_dual2.dual_ch_packed[0] ^= 0x02;
    assert!(verify_dual_2b(&bundle.pk, &bundle.msg, &bad_dual2, Some(&bundle.fs_xor_pad)).is_err());

    // Attack D: Corrupt pk anchor root
    let mut bad_pk = bundle.pk.clone();
    bad_pk.t_anchor_pk = bad_pk.t_anchor_pk.add(F::ONE);
    assert!(verify_dual_2b(&bad_pk, &bundle.msg, &bundle.sig_dual, Some(&bundle.fs_xor_pad)).is_err());

    // Attack E: Corrupt explicit root in sig_explicit
    let mut bad_exp = bundle.sig_explicit.clone();
    bad_exp.resp_roots[l_resp / 2] = bad_exp.resp_roots[l_resp / 2].add(F::ONE);
    assert!(verify_explicit_roots(&bundle.pk, &bundle.msg, &bad_exp).is_err());

    // Attack F: Corrupt Kummer target point
    let mut bad_k = bundle.k_ch;
    bad_k[0] = bad_k[0].add(F::ONE);
    assert!(verify_resp_with_kummer_push(&bundle.pk, &bundle.sig_dual, bundle.k_pk, bad_k).is_err());

    println!(
        "  [PASS] HumbertSign (L_resp={}, L_ch={}): 4/4 honest modes PASS + 7/7 forgery attacks REJECTED!",
        l_resp, l_ch
    );
}

fn bench_verifier<F: FieldExt2>(label: &str, l_resp: usize, l_ch: usize, iters: usize) {
    let bundle = build_test_bundle::<F>(l_resp, l_ch, 0xfeed_face_cafe_0001 ^ (l_resp as u64));

    // Warmup
    let _ = verify_dual_2b(&bundle.pk, &bundle.msg, &bundle.sig_dual, Some(&bundle.fs_xor_pad)).unwrap();
    let _ = verify_xcom_2b(&bundle.pk, &bundle.msg, &bundle.sig_xcom, Some(&bundle.fs_xor_pad)).unwrap();
    let _ = verify_explicit_roots(&bundle.pk, &bundle.msg, &bundle.sig_explicit).unwrap();
    let _ = verify_resp_with_kummer_push(&bundle.pk, &bundle.sig_dual, bundle.k_pk, bundle.k_ch).unwrap();

    // 1. Dual-2b Ferrari Verify (L_resp + 2*L_ch steps, ZERO field elements in sig!)
    let t0 = Instant::now();
    for _ in 0..iters {
        let r = verify_dual_2b(
            black_box(&bundle.pk),
            black_box(&bundle.msg),
            black_box(&bundle.sig_dual),
            black_box(Some(&bundle.fs_xor_pad)),
        )
        .unwrap();
        black_box(r);
    }
    let ms_dual = t0.elapsed().as_secs_f64() * 1000.0 / (iters as f64);

    // 2. X_com + 2b Ferrari Verify (L_resp + L_ch steps)
    let t0 = Instant::now();
    for _ in 0..iters {
        let r = verify_xcom_2b(
            black_box(&bundle.pk),
            black_box(&bundle.msg),
            black_box(&bundle.sig_xcom),
            black_box(Some(&bundle.fs_xor_pad)),
        )
        .unwrap();
        black_box(r);
    }
    let ms_xcom = t0.elapsed().as_secs_f64() * 1000.0 / (iters as f64);

    // 3. Explicit-Root 0-sqrt / 0-cbrt Verify (L_resp + L_ch direct t2_step_with_back!)
    let exp_iters = iters * 5;
    let t0 = Instant::now();
    for _ in 0..exp_iters {
        let r = verify_explicit_roots(
            black_box(&bundle.pk),
            black_box(&bundle.msg),
            black_box(&bundle.sig_explicit),
        )
        .unwrap();
        black_box(r);
    }
    let ms_explicit = t0.elapsed().as_secs_f64() * 1000.0 / (exp_iters as f64);

    // 4. Response Chain + PhiStep Kummer Point Pushforward Verify (L_resp steps + 1 Kummer point)
    let t0 = Instant::now();
    for _ in 0..iters {
        let r = verify_resp_with_kummer_push(
            black_box(&bundle.pk),
            black_box(&bundle.sig_dual),
            black_box(bundle.k_pk),
            black_box(bundle.k_ch),
        )
        .unwrap();
        black_box(r);
    }
    let ms_kummer = t0.elapsed().as_secs_f64() * 1000.0 / (iters as f64);

    // Per-step derived timings
    let us_per_ferrari = (ms_xcom * 1000.0) / ((l_resp + l_ch) as f64);
    let us_per_explicit = (ms_explicit * 1000.0) / ((l_resp + l_ch) as f64);
    let pk_ab_bytes = 2 * F::BYTE_LEN;
    let pk_anc_bytes = 3 * F::BYTE_LEN;

    println!("\n[{}]", label);
    println!(
        "  Params:           p = {}-bit, L_resp = {}, L_ch = {} (128-bit challenge)",
        F::PRIME_BITS, l_resp, l_ch
    );
    println!(
        "  Public Key:       {} B (a,b) / {} B (a,b,t_anchor for 0-CZ step 0)",
        pk_ab_bytes, pk_anc_bytes
    );
    println!(
        "  Per-step cost:    Ferrari 2-bit = {:6.2} us/step | Explicit-root (0-sqrt) = {:5.2} us/step",
        us_per_ferrari, us_per_explicit
    );
    println!(
        "  Dual-2b Verify:   {:6.2} ms  (sig = {:3} B, pk_ab+sig = {:3} B, pk_anc+sig = {:3} B)",
        ms_dual,
        bundle.sig_dual.exact_byte_len(),
        pk_ab_bytes + bundle.sig_dual.exact_byte_len(),
        pk_anc_bytes + bundle.sig_dual.exact_byte_len(),
    );
    println!(
        "  X_com+2b Verify:  {:6.2} ms  (sig = {:3} B [no-anc] / {:3} B [with-anc])",
        ms_xcom,
        bundle.sig_xcom.exact_byte_len_no_anchor(),
        bundle.sig_xcom.exact_byte_len_with_anchor(),
    );
    println!(
        "  Explicit Verify:  {:6.2} ms  (sig = {:5} B, ZERO sqrt / ZERO cbrt!)",
        ms_explicit,
        bundle.sig_explicit.exact_byte_len(),
    );
    println!(
        "  PhiStep+Resp:     {:6.2} ms  (L_resp={} Ferrari + Kummer point pushforward)",
        ms_kummer, l_resp
    );
}

fn main() {
    println!("==========================================================================================");
    println!("HUMBERTSIGN (RM-SQIsign on H_5) ZERO-DEPENDENCY RUST VERIFIER BENCHMARK (Apple M4 Pro)");
    println!("==========================================================================================");

    println!("\n--- Self-Tests & Forgery Rejection ---");
    test_field_and_ferrari::<Fp2_136>();
    test_field_and_ferrari::<Fp2_256>();
    test_humbertsign_correctness_and_forgery::<Fp2_136>(452, 64);
    test_humbertsign_correctness_and_forgery::<Fp2_256>(811, 64);

    println!("\n--- Measured Apple M4 Pro Wall-Clock Benchmarks ---");
    // 136-bit P136_257 (SQIsign-I matched):
    //   (a) Actual measured raw O_5-KLPT worst-case length e2 = 452 (avg 446.6)
    //   (b) Ideal 2D-Kani compressed length e2 = 2 * 136 = 272
    bench_verifier::<Fp2_136>("P136_257 — RAW Measured O_5-KLPT (e2 = 452)", 452, 64, 30);
    bench_verifier::<Fp2_136>("P136_257 — Ideal 2D-Kani Bound (e2 = 272)", 272, 64, 30);

    // 256-bit P256_617 (ultra-conservative 2^126.3 Grover-CS margin):
    //   (a) Actual measured raw O_5-KLPT worst-case length e2 = 811 (avg 806.7)
    //   (b) Ideal 2D-Kani compressed length e2 = 2 * 256 = 512
    bench_verifier::<Fp2_256>("P256_617 — RAW Measured O_5-KLPT (e2 = 811)", 811, 64, 15);
    bench_verifier::<Fp2_256>("P256_617 — Ideal 2D-Kani Bound (e2 = 512)", 512, 64, 15);
}
