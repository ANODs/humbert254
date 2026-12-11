mod field_trait;
mod fp128;
mod fp256;
mod t2_ferrari;

use std::hint::black_box;
use std::time::Instant;

use field_trait::FieldExt2;
use fp128::{Fp2_237, Fp2_2477};
use fp256::Fp2_256;
use t2_ferrari::{
    cantor_zassenhaus_roots, deflate_quintic, eval_r5, h5_pqc_hash_32, h5_pqc_hash_raw,
    r5_coeffs, seed_curve, solve_quartic_ferrari, t2_step_with_back,
};

fn test_field_primitives<F: FieldExt2>() {
    // Verify constants: 2*inv2==1, 3*inv3==1, 4*inv4==1, 27*inv27==1, omega^2+omega+1==0
    assert_eq!(F::from_u64(2).mul(F::inv2()), F::ONE);
    assert_eq!(F::from_u64(3).mul(F::inv3()), F::ONE);
    assert_eq!(F::from_u64(4).mul(F::inv4()), F::ONE);
    assert_eq!(F::from_u64(27).mul(F::inv27()), F::ONE);
    let w = F::omega();
    let w2 = F::omega2();
    assert_eq!(w.sqr(), w2);
    assert_eq!(w2.add(w).add(F::ONE), F::ZERO);
    assert_eq!(w.mul(w2), F::ONE);

    // Test 200 pseudo-random elements for inv, sqrt, cbrt
    let mut s: u64 = 0x9e3779b97f4a7c15;
    for i in 0..200u64 {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let x = if i == 0 {
            F::ONE
        } else if i == 1 {
            F::from_u64(5) // real F_p square
        } else if i == 2 {
            F::from_i64(-1) // real F_p non-square => sqrt is i
        } else if i == 3 {
            F::from_i64(-7)
        } else {
            F::from_seed(s, s.rotate_left(31) ^ 0xdeadbeef)
        };
        if !x.is_zero() {
            assert_eq!(x.mul(x.inv()), F::ONE, "inv failed for {}", F::NAME);
        }
        let x2 = x.sqr();
        let r2 = x2.sqrt().expect("sqrt of square must exist");
        assert_eq!(r2.sqr(), x2, "sqrt failed for {}", F::NAME);

        let x3 = x2.mul(x);
        let r3 = x3.cbrt().expect("cbrt of cube must exist");
        assert_eq!(r3.sqr().mul(r3), x3, "cbrt failed for {}", F::NAME);
    }

    // Test degenerate biquadratic (Q = 0): (t - r1)(t - r2)(t - r3)(t - r4) with r1+r2 = r3+r4 = 2s
    let r1 = F::from_seed(17, 29);
    let r2 = r1.neg();
    let r3 = F::from_seed(41, 53);
    let r4 = r3.neg();
    // (t^2 - r1^2)(t^2 - r3^2) = t^4 - (r1^2+r3^2)t^2 + r1^2*r3^2
    let p_bi = r1.sqr().add(r3.sqr()).neg();
    let r_bi = r1.sqr().mul(r3.sqr());
    let mut expected = [r1, r2, r3, r4];
    t2_ferrari::sort4_canonical(&mut expected);
    let got = solve_quartic_ferrari([r_bi, F::ZERO, p_bi, F::ZERO]).expect("biquadratic solve");
    assert_eq!(got, expected, "biquadratic Q=0 Ferrari failed for {}", F::NAME);
    println!("  [PASS] Field primitives + constants + biquadratic edge-case: {}", F::NAME);
}

fn verify_walk_1000<F: FieldExt2>(cz_check_steps: usize) {
    let (mut a, mut b, mut t_back) = seed_curve::<F>();
    let mut prng: u64 = 0x1234_5678_9abc_def0;

    let mut cz_matched = 0usize;
    for step in 0..1000usize {
        let r5 = r5_coeffs(a, b);
        // 1. Check R_5(t_back; a, b) == 0
        assert!(
            eval_r5(&r5, t_back).is_zero(),
            "Step {}: R5(t_back; a, b) != 0 on {}",
            step, F::NAME
        );

        // 2. Deflate R_5 by (t - t_back) and check remainder == 0
        let (q4, rem) = deflate_quintic(&r5, t_back);
        assert!(rem.is_zero(), "Step {}: deflation remainder != 0 on {}", step, F::NAME);

        // 3. Solve Q_4 via closed-form Euler-Ferrari
        let roots = solve_quartic_ferrari(q4)
            .unwrap_or_else(|| panic!("Step {}: Ferrari failed on {}", step, F::NAME));

        // 4. Verify all 4 roots are distinct, != t_back, and satisfy R_5 == 0
        for i in 0..4 {
            assert!(
                eval_r5(&r5, roots[i]).is_zero(),
                "Step {}: Ferrari root {} does not satisfy R_5 == 0 on {}",
                step, i, F::NAME
            );
            assert_ne!(
                roots[i], t_back,
                "Step {}: Ferrari root {} equals t_back on {}",
                step, i, F::NAME
            );
            for j in (i + 1)..4 {
                assert_ne!(
                    roots[i], roots[j],
                    "Step {}: duplicate Ferrari roots {}, {} on {}",
                    step, i, j, F::NAME
                );
            }
        }

        // 5. Cross-check against Cantor-Zassenhaus on first `cz_check_steps` steps!
        if step < cz_check_steps {
            let cz_roots = cantor_zassenhaus_roots(&r5);
            assert_eq!(cz_roots.len(), 5, "Step {}: CZ did not find 5 roots", step);
            let mut combined = vec![t_back, roots[0], roots[1], roots[2], roots[3]];
            combined.sort_by(|x, y| x.cmp_canonical(*y));
            assert_eq!(
                combined, cz_roots,
                "Step {}: Ferrari + t_back != Cantor-Zassenhaus on {}",
                step, F::NAME
            );
            cz_matched += 1;
        }

        // 6. Pick 2-bit deterministic branch and advance via t2_step_with_back
        prng = prng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let branch = ((prng >> 62) & 3) as usize;
        let t_chosen = roots[branch];

        let (a_next, b_next, tb_next) = t2_step_with_back(a, b, t_chosen)
            .unwrap_or_else(|| panic!("Step {}: degenerate T_2 step on {}", step, F::NAME));

        // 7. Verify R_5(tb_next; a_next, b_next) == 0 AND T_2(a_next, b_next, tb_next) == (a, b)!
        let r5_next = r5_coeffs(a_next, b_next);
        assert!(
            eval_r5(&r5_next, tb_next).is_zero(),
            "Step {}: R5(tb_next; a_next, b_next) != 0 on {}",
            step, F::NAME
        );
        let (a_back, b_back, t_orig) = t2_step_with_back(a_next, b_next, tb_next)
            .unwrap_or_else(|| panic!("Step {}: reverse T_2 step failed on {}", step, F::NAME));
        assert_eq!(
            (a_back, b_back), (a, b),
            "Step {}: T_2(a', b', t_back) != (a, b) on {}",
            step, F::NAME
        );
        assert_eq!(
            t_orig, t_chosen,
            "Step {}: involution t_back(a', b', t_back) != t on {}",
            step, F::NAME
        );

        a = a_next;
        b = b_next;
        t_back = tb_next;
    }

    println!(
        "  [PASS] 1,000-step walk (2,000 bits): 1000/1000 R5(t_back)=0, 1000/1000 exact involution T2(a',b',t_back)=(a,b), \
         4000/4000 distinct Ferrari roots, {}/{} CZ cross-check MATCH | {}",
        cz_matched, cz_check_steps, F::NAME
    );
}

fn verify_hash_api<F: FieldExt2>() {
    let h_empty_1 = h5_pqc_hash_32::<F>(b"");
    let h_empty_2 = h5_pqc_hash_32::<F>(b"");
    assert_eq!(h_empty_1, h_empty_2, "Hash not deterministic!");

    let h_zero = h5_pqc_hash_32::<F>(b"\x00");
    assert_ne!(h_empty_1, h_zero, "Padding failed to distinguish empty vs 0x00!");

    let h_a = h5_pqc_hash_raw::<F>(b"Track 3 H_5 Ferrari PQC Hash");
    let h_b = h5_pqc_hash_raw::<F>(b"Track 3 H_5 Ferrari PQC Hasi"); // 1-bit flip in last byte!
    assert_ne!(h_a, h_b, "Avalanche failed!");
    let diff_bits: u32 = h_a.iter().zip(h_b.iter()).map(|(x, y)| (x ^ y).count_ones()).sum();
    let total_bits = (h_a.len() * 8) as f64;
    let h32_hex: String = h5_pqc_hash_32::<F>(b"Track 3 H_5 Ferrari PQC Hash")
        .iter().map(|b| format!("{:02x}", b)).collect();
    println!(
        "  [PASS] h5_pqc_hash deterministic + 1-bit flip Hamming = {}/{} ({:.1}%) | digest32={} | {}",
        diff_bits, h_a.len() * 8, 100.0 * (diff_bits as f64) / total_bits, &h32_hex[..16], F::NAME
    );
}

struct BenchResult {
    name: &'static str,
    mul_ns: f64,
    sqr_ns: f64,
    inv_ns: f64,
    sqrt_ns: f64,
    cbrt_ns: f64,
    t2_ns: f64,
    ferrari_ns: f64,
    full_step_us: f64,
    per_bit_us: f64,
    msg256_ms: f64,
}

fn benchmark_field<F: FieldExt2>(iters_prim: usize, iters_step: usize) -> BenchResult {
    // Prepare realistic superspecial state after 10 steps
    let (mut a, mut b, mut t_back) = seed_curve::<F>();
    for k in 0..10usize {
        let r5 = r5_coeffs(a, b);
        let (q4, _) = deflate_quintic(&r5, t_back);
        let roots = solve_quartic_ferrari(q4).unwrap();
        let (an, bn, tbn) = t2_step_with_back(a, b, roots[k & 3]).unwrap();
        a = an; b = bn; t_back = tbn;
    }

    // 1. Fp2 mul
    let mut x = a;
    let y = b;
    let t0 = Instant::now();
    for _ in 0..(iters_prim * 20) {
        x = black_box(x).mul(black_box(y));
    }
    let mul_ns = t0.elapsed().as_nanos() as f64 / ((iters_prim * 20) as f64);
    black_box(x);

    // 2. Fp2 sqr
    let mut x = a;
    let t0 = Instant::now();
    for _ in 0..(iters_prim * 20) {
        x = black_box(x).sqr();
    }
    let sqr_ns = t0.elapsed().as_nanos() as f64 / ((iters_prim * 20) as f64);
    black_box(x);

    // 3. Fp2 inv
    let mut x = a;
    let t0 = Instant::now();
    for _ in 0..iters_prim {
        x = black_box(x).inv().add(F::ONE);
    }
    let inv_ns = t0.elapsed().as_nanos() as f64 / (iters_prim as f64);
    black_box(x);

    // 4. Fp2 sqrt (on squares)
    let mut squares = Vec::with_capacity(64);
    let mut z = a;
    for _ in 0..64 {
        z = z.mul(b).add(F::ONE);
        squares.push(z.sqr());
    }
    let mut acc = F::ZERO;
    let t0 = Instant::now();
    for i in 0..iters_prim {
        let r = black_box(squares[i & 63]).sqrt().unwrap();
        acc = acc.add(r);
    }
    let sqrt_ns = t0.elapsed().as_nanos() as f64 / (iters_prim as f64);
    black_box(acc);

    // 5. Fp2 cbrt (on cubes)
    let mut cubes = Vec::with_capacity(64);
    let mut z = a;
    for _ in 0..64 {
        z = z.mul(b).add(F::ONE);
        cubes.push(z.sqr().mul(z));
    }
    let mut acc = F::ZERO;
    let t0 = Instant::now();
    for i in 0..iters_prim {
        let r = black_box(cubes[i & 63]).cbrt().unwrap();
        acc = acc.add(r);
    }
    let cbrt_ns = t0.elapsed().as_nanos() as f64 / (iters_prim as f64);
    black_box(acc);

    // 6. t2_step_with_back alone
    let r5 = r5_coeffs(a, b);
    let (q4, _) = deflate_quintic(&r5, t_back);
    let roots0 = solve_quartic_ferrari(q4).unwrap();
    let t_pick = roots0[0];
    let mut acc = F::ZERO;
    let t0 = Instant::now();
    for _ in 0..iters_prim {
        let (an, bn, tbn) = t2_step_with_back(black_box(a), black_box(b), black_box(t_pick)).unwrap();
        acc = acc.add(an).add(bn).add(tbn);
    }
    let t2_ns = t0.elapsed().as_nanos() as f64 / (iters_prim as f64);
    black_box(acc);

    // 7. r5 + deflate + solve_quartic_ferrari alone
    let mut acc = F::ZERO;
    let t0 = Instant::now();
    for _ in 0..iters_step {
        let r5_v = r5_coeffs(black_box(a), black_box(b));
        let (q4_v, _) = deflate_quintic(&r5_v, black_box(t_back));
        let rts = solve_quartic_ferrari(q4_v).unwrap();
        acc = acc.add(rts[0]);
    }
    let ferrari_ns = t0.elapsed().as_nanos() as f64 / (iters_step as f64);
    black_box(acc);

    // 8. Full live chained superspecial walk (true end-to-end 2-bit step!)
    let (mut wa, mut wb, mut wtb) = (a, b, t_back);
    let t0 = Instant::now();
    for step in 0..iters_step {
        let r5_v = r5_coeffs(wa, wb);
        let (q4_v, _) = deflate_quintic(&r5_v, wtb);
        let rts = solve_quartic_ferrari(q4_v).unwrap();
        let (an, bn, tbn) = t2_step_with_back(wa, wb, rts[step & 3]).unwrap();
        wa = an;
        wb = bn;
        wtb = tbn;
    }
    let total_ns = t0.elapsed().as_nanos() as f64;
    black_box((wa, wb, wtb));

    let full_step_us = (total_ns / (iters_step as f64)) / 1000.0;
    let per_bit_us = full_step_us / 2.0;
    let msg256_ms = (full_step_us * 128.0) / 1000.0; // 256 bits = 128 steps of 2 bits

    BenchResult {
        name: F::NAME,
        mul_ns,
        sqr_ns,
        inv_ns,
        sqrt_ns,
        cbrt_ns,
        t2_ns,
        ferrari_ns,
        full_step_us,
        per_bit_us,
        msg256_ms,
    }
}

fn benchmark_cz_baseline_p237(steps: usize) -> f64 {
    let (mut a, mut b, mut t_back) = seed_curve::<Fp2_237>();
    // Advance 2 steps first
    for k in 0..2usize {
        let r5 = r5_coeffs(a, b);
        let (q4, _) = deflate_quintic(&r5, t_back);
        let roots = solve_quartic_ferrari(q4).unwrap();
        let (an, bn, tbn) = t2_step_with_back(a, b, roots[k & 3]).unwrap();
        a = an; b = bn; t_back = tbn;
    }
    let t0 = Instant::now();
    for step in 0..steps {
        let r5 = r5_coeffs(a, b);
        let roots = cantor_zassenhaus_roots(&r5);
        let fwd: Vec<Fp2_237> = roots.into_iter().filter(|&r| r != t_back).collect();
        let (an, bn, tbn) = t2_step_with_back(a, b, fwd[step & 3]).unwrap();
        a = an; b = bn; t_back = tbn;
    }
    let elapsed_us = t0.elapsed().as_nanos() as f64 / 1000.0;
    black_box((a, b, t_back));
    elapsed_us / (steps as f64)
}

fn main() {
    println!("==========================================================================================");
    println!("  H_5 PQC FERRARI HASH ENGINE — EXACT t_back + EULER-FERRARI QUARTIC SOLVER (Apple M4 Pro)");
    println!("==========================================================================================");

    println!("\n[1] Exhaustive Primitive & Edge-Case Verification:");
    test_field_primitives::<Fp2_237>();
    test_field_primitives::<Fp2_2477>();
    test_field_primitives::<Fp2_256>();

    println!("\n[2] Exhaustive 1,000-Step Superspecial Walks (2,000 bits hashed per prime!):");
    verify_walk_1000::<Fp2_237>(50);
    verify_walk_1000::<Fp2_2477>(50);
    verify_walk_1000::<Fp2_256>(10);

    println!("\n[3] Deterministic PQC Hash API & 1-Bit Avalanche Verification:");
    verify_hash_api::<Fp2_237>();
    verify_hash_api::<Fp2_2477>();
    verify_hash_api::<Fp2_256>();

    println!("\n[4] Apple M4 Pro Microbenchmarks (release LTO=fat):");
    let b237 = benchmark_field::<Fp2_237>(20_000, 5_000);
    let b2477 = benchmark_field::<Fp2_2477>(20_000, 5_000);
    let b256 = benchmark_field::<Fp2_256>(5_000, 1_500);
    let cz237_us = benchmark_cz_baseline_p237(30);

    for r in [&b237, &b2477, &b256] {
        println!("\n  --- {} ---", r.name);
        println!(
            "    Fp2 ops : mul = {:6.1} ns | sqr = {:6.1} ns | inv = {:7.1} ns | sqrt = {:7.1} ns | cbrt = {:7.1} ns",
            r.mul_ns, r.sqr_ns, r.inv_ns, r.sqrt_ns, r.cbrt_ns
        );
        println!(
            "    Stages  : t2_step_with_back = {:6.2} us | r5+deflate+Ferrari = {:6.2} us",
            r.t2_ns / 1000.0, r.ferrari_ns / 1000.0
        );
        println!(
            "    TOTAL   : {:6.2} us / 2-bit step  |  {:6.2} us / bit  |  {:6.3} ms / 256-bit msg (128 steps)",
            r.full_step_us, r.per_bit_us, r.msg256_ms
        );
    }

    println!("\n[5] Speedup vs Cantor-Zassenhaus Baseline:");
    println!("  Prior rust_pqc_h5 CZ baseline (P237) : 4,193.80 us / 2-bit step");
    println!("  This crate CZ baseline (P237, opt)   : {:8.2} us / 2-bit step", cz237_us);
    println!(
        "  Ferrari P237  speedup vs prior CZ    : {:8.1}x  (vs this crate CZ: {:.1}x)",
        4193.80 / b237.full_step_us, cz237_us / b237.full_step_us
    );
    println!(
        "  Ferrari P2477 speedup vs prior CZ    : {:8.1}x  (vs this crate CZ: {:.1}x)",
        4193.80 / b2477.full_step_us, cz237_us / b2477.full_step_us
    );

    println!("\n[6] Honest Component-Level Comparison on Apple M4 Pro (using our exact Fp2 sqrt/cbrt timings):");
    // g=1 CGL (256-bit p for 128-bit classical security): 1 sqrt in F_{p^2} per 1 bit
    let cgl_256_per_bit_us = (b256.sqrt_ns + 50.0 * b256.mul_ns) / 1000.0;
    // g=2 CDS / Decru-Kunzweiler-Robert theta (2,2)-isogeny:
    //   3 sqrt in F_{p^2} per 3-bit step (8 non-backtracking neighbors in A_2) + ~150 Fp2 muls
    let theta_128_per_bit_us = (3.0 * b2477.sqrt_ns + 150.0 * b2477.mul_ns) / 3000.0;
    let theta_256_per_bit_us = (3.0 * b256.sqrt_ns + 150.0 * b256.mul_ns) / 3000.0;
    println!("  * 128-bit classical collision security:");
    println!("      g=1 CGL (p ~ 2^256, 1 bit/step, 1 Fp2-sqrt/bit)       : ~{:5.2} us/bit (~{:5.2} ms / 256-bit msg)", cgl_256_per_bit_us, cgl_256_per_bit_us * 0.256);
    println!("      g=2 Theta CDS (p ~ 2^128, 3 bits/step, 1 Fp2-sqrt/bit): ~{:5.2} us/bit (~{:5.2} ms / 256-bit msg)", theta_128_per_bit_us, theta_128_per_bit_us * 0.256);
    println!("      g=2 H_5 Ferrari P2477 (p ~ 2^128, 2 bits/step)        :  {:5.2} us/bit ( {:5.2} ms / 256-bit msg) [MEASURED]", b2477.per_bit_us, b2477.msg256_ms);
    println!("  * 128-bit QUANTUM collision security (against quantum Costello-Smith O(p^{{1/2}})):");
    println!("      g=2 Theta CDS (p ~ 2^256, 3 bits/step, 1 Fp2-sqrt/bit): ~{:5.2} us/bit (~{:5.2} ms / 256-bit msg)", theta_256_per_bit_us, theta_256_per_bit_us * 0.256);
    println!("      g=2 H_5 Ferrari P256_617 (p ~ 2^256, 2 bits/step)     :  {:5.2} us/bit ( {:5.2} ms / 256-bit msg) [MEASURED]", b256.per_bit_us, b256.msg256_ms);
}
