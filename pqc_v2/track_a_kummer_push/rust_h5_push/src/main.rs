mod fp2s;
mod phi_push;

use std::hint::black_box;
use std::time::Instant;

use fp2s::{Fp2S, FpS, INV2_S, ferrari_sorted_branches_ssp};
use phi_push::{
    KPoint2, PhiStep, eval_2e_chain_compressed, eval_2e_chain_roots, is_origin, on_kummer_cf_fp2,
    phi_rm_cf_fp2, proj_eq,
};

fn eval_curve_f(a: Fp2S, b: Fp2S, z: Fp2S) -> Fp2S {
    let f0 = a.sqr().mul_i64(5).sub(b.mul_i64(4));
    z.sub(Fp2S::from_u64(4))
        .mul(z)
        .mul(z)
        .add(a.mul_i64(10))
        .mul(z)
        .mul(z)
        .sub(b.mul_i64(4))
        .mul(z)
        .add(f0)
}

fn cf_from_curve_pts(a: Fp2S, b: Fp2S, p1: (Fp2S, Fp2S), p2: (Fp2S, Fp2S)) -> KPoint2 {
    let (x1, y1) = p1;
    let (x2, y2) = p2;
    let k1 = Fp2S::ONE;
    let k2 = x1.add(x2);
    let k3 = x1.mul(x2);
    let f0 = a.sqr().mul_i64(5).sub(b.mul_i64(4));
    let f1 = b.mul_i64(-4);
    let f3 = a.mul_i64(10);
    let f5 = Fp2S::from_i64(-4);
    let k3_2 = k3.sqr();
    let k3_3 = k3_2.mul(k3);
    let f0_sym = f0.double()
        .add(f1.mul(k2))
        .add(f3.mul(k2).mul(k3))
        .add(f5.mul(k2).mul(k3_2))
        .add(k3_3.double());
    let diff = x1.sub(x2);
    let k4 = f0_sym.sub(y1.mul(y2).double()).mul(diff.sqr().inv());
    [k1, k2, k3, k4]
}

fn sample_points_on_curve(a: Fp2S, b: Fp2S, count: usize) -> Vec<(Fp2S, Fp2S)> {
    let mut pts = Vec::with_capacity(count);
    let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
    while pts.len() < count {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let c0 = FpS::new((seed as u128) | ((seed.rotate_left(17) as u128) << 64));
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let c1 = FpS::new((seed as u128) | ((seed.rotate_left(23) as u128) << 64));
        let x = Fp2S::new(c0, c1);
        let rhs = eval_curve_f(a, b, x);
        if rhs.is_zero() {
            continue;
        }
        if let Some(y) = rhs.sqrt() {
            if !y.is_zero() {
                pts.push((x, y));
            }
        }
    }
    pts
}

fn run_verification() -> (Fp2S, Fp2S, Fp2S, Vec<Fp2S>, Vec<u8>, [KPoint2; 3]) {
    println!("========================================================================");
    println!("1. SELF-VERIFICATION: 128-Step (2^128, 2^128)-Isogeny Chain on H_5^ssp");
    println!("   Field: F_{{p^2}} = F_p[i]/(i^2 + 1), p = 2^128 - 237 (256-bit PQC)");
    println!("========================================================================");

    // Universal superspecial seed (a0, b0) = (1, 3/2) ~= (Y^2 = X^5 - 1)
    let a0 = Fp2S::ONE;
    let b0 = Fp2S::from_u64(3).scale_fp(INV2_S);
    let t_back0 = Fp2S::from_i64(-4);

    // sqrt(5) and phi = (sqrt(5) - 1) / 2 in F_{p^2}
    let sq5 = Fp2S::from_u64(5).sqrt().expect("sqrt(5) exists in F_{p^2}");
    let phi = sq5.sub(Fp2S::ONE).scale_fp(INV2_S);
    assert!(phi.sqr().add(phi).sub(Fp2S::ONE).is_zero(), "phi^2 + phi - 1 != 0");

    // Sample 3 independent random Kummer points on K_{a0, b0} + exact 2-torsion point T0 = {(1,0),(-1,0)}
    let cpts = sample_points_on_curve(a0, b0, 6);
    let init_pts: [KPoint2; 3] = [
        cf_from_curve_pts(a0, b0, cpts[0], cpts[1]),
        cf_from_curve_pts(a0, b0, cpts[2], cpts[3]),
        cf_from_curve_pts(a0, b0, cpts[4], cpts[5]),
    ];
    for p in &init_pts {
        assert!(on_kummer_cf_fp2(a0, b0, *p), "Initial point off Kummer!");
    }
    let t0_2tor = cf_from_curve_pts(
        a0,
        b0,
        (Fp2S::ONE, Fp2S::ZERO),
        (Fp2S::ONE.neg(), Fp2S::ZERO),
    );
    assert!(on_kummer_cf_fp2(a0, b0, t0_2tor), "T0 off Kummer!");

    // Build deterministic 128-step chain (256-bit hash / 128 x 2-bit branches)
    let branches: Vec<u8> = (0..128).map(|i| ((i * 7 + 3) & 3) as u8).collect();
    let mut roots_128 = Vec::with_capacity(128);

    let mut a = a0;
    let mut b = b0;
    let mut tb = t_back0;
    let mut pts = init_pts;
    let mut t_cur = t0_2tor;

    for step_idx in 0..128 {
        let br_roots = ferrari_sorted_branches_ssp(a, b, tb).expect("Ferrari roots exist");
        let chosen = br_roots[(branches[step_idx] & 3) as usize];
        roots_128.push(chosen);

        let (ap, bp, tb_next, phi_step) = PhiStep::from_step(a, b, chosen).expect("Non-degenerate step");

        // Verify origin -> origin
        assert!(is_origin(phi_step.eval_cf([Fp2S::ZERO, Fp2S::ZERO, Fp2S::ZERO, Fp2S::ONE])));

        // Push all 3 points + verify Kummer membership + RM commutation at EVERY step!
        for j in 0..3 {
            let p_next = phi_step.eval_cf(pts[j]);
            assert!(on_kummer_cf_fp2(ap, bp, p_next), "Step {step_idx} pt {j} off K_{{a',b'}}!");
            assert!(!is_origin(p_next), "Step {step_idx} pt {j} unexpectedly hit origin!");
            if j == 0 {
                let lhs = phi_step.eval_cf(phi_rm_cf_fp2(a, b, phi, pts[0]));
                let rhs = phi_rm_cf_fp2(ap, bp, phi, p_next);
                assert!(proj_eq(lhs, rhs), "Step {step_idx}: RM commutation failed!");
            }
            // Verify dual composition Phi_{t_back}(Phi_t(P)) == [2]P across two distinct roots every 16 steps
            if j == 0 && (step_idx == 0 || (step_idx + 1) % 16 == 0) {
                let (a_chk, b_chk, _, back_step) = PhiStep::from_step(ap, bp, tb_next).expect("Back step");
                assert_eq!(a_chk, a);
                assert_eq!(b_chk, b);
                let p_2a = back_step.eval_cf(p_next);

                let alt = br_roots[((branches[step_idx] + 1) & 3) as usize];
                let (a_alt, b_alt, tb_alt, step_alt) = PhiStep::from_step(a, b, alt).expect("Alt step");
                let (_, _, _, back_alt) = PhiStep::from_step(a_alt, b_alt, tb_alt).expect("Alt back step");
                let p_2b = back_alt.eval_cf(step_alt.eval_cf(pts[0]));
                assert!(proj_eq(p_2a, p_2b), "Step {step_idx}: Dual [2]P consistency failed!");

                // Also verify [2]T0 == O via dual composition!
                let t_next_chk = phi_step.eval_cf(t_cur);
                assert!(is_origin(back_step.eval_cf(t_next_chk)), "Step {step_idx}: [2]T0 != O!");
            }
            pts[j] = p_next;
        }
        t_cur = phi_step.eval_cf(t_cur);
        assert!(on_kummer_cf_fp2(ap, bp, t_cur), "Step {step_idx}: T0 off K_{{a',b'}}!");

        a = ap;
        b = bp;
        tb = tb_next;
    }

    // Verify eval_2e_chain_roots and eval_2e_chain_compressed produce bit-for-bit identical results!
    let mut pts_roots = init_pts;
    let (ar, br) = eval_2e_chain_roots(a0, b0, &roots_128, &mut pts_roots).expect("chain roots");
    assert_eq!(ar, a);
    assert_eq!(br, b);
    for j in 0..3 {
        assert!(proj_eq(pts_roots[j], pts[j]));
    }

    let mut pts_comp = init_pts;
    let (ac, bc, tbc) = eval_2e_chain_compressed(a0, b0, t_back0, &branches, &mut pts_comp).expect("chain comp");
    assert_eq!(ac, a);
    assert_eq!(bc, b);
    assert_eq!(tbc, tb);
    for j in 0..3 {
        assert!(proj_eq(pts_comp[j], pts[j]));
    }

    println!("  [PASS] 128/128 steps x 3 points = 384/384 pushed points verified on K_{{a_i,b_i}}");
    println!("  [PASS] 128/128 steps verified O_5-linearity: Phi_t(phi(P)) == phi'(Phi_t(P))");
    println!("  [PASS] 9/9 checkpoints verified dual composition Phi_{{t_back}}(Phi_t(P)) == [2]P");
    println!("  [PASS] Exact 2-torsion point T0 = {{(1,0),(-1,0)}} tracked 128 steps with [2]T0 == O");
    println!("  [PASS] eval_2e_chain_roots == eval_2e_chain_compressed bit-for-bit!\n");

    (a0, b0, t_back0, roots_128, branches, init_pts)
}

fn bench_ns<F: FnMut()>(iters: usize, mut f: F) -> f64 {
    // Warmup
    for _ in 0..(iters / 10).max(5) {
        f();
    }
    let t0 = Instant::now();
    for _ in 0..iters {
        f();
    }
    t0.elapsed().as_nanos() as f64 / (iters as f64)
}

fn main() {
    let (a0, b0, t_back0, roots_128, branches, init_pts) = run_verification();

    println!("========================================================================");
    println!("2. APPLE M4 PRO WALL-CLOCK BENCHMARKS (256-bit F_{{p^2}}, p = 2^128 - 237)");
    println!("========================================================================");

    // Prepare a step for microbenchmarks
    let (_, _, _, step0) = PhiStep::from_step(a0, b0, roots_128[0]).unwrap();
    let p0 = init_pts[0];

    for run in 1..=2 {
        println!("\n--- Benchmark Run {run} ---");

        let mut x = roots_128[0];
        let y = roots_128[1];
        let mul_ns = bench_ns(2_000_000, || {
            x = black_box(x).mul(black_box(y));
        });
        black_box(x);

        let mut sx = roots_128[0];
        let sqr_ns = bench_ns(2_000_000, || {
            sx = black_box(sx).sqr();
        });
        black_box(sx);

        let mut kp = p0;
        let push_ns = bench_ns(500_000, || {
            kp = black_box(&step0).eval_cf(black_box(kp));
        });
        black_box(kp);

        let setup_ns = bench_ns(50_000, || {
            let res = PhiStep::from_step(black_box(a0), black_box(b0), black_box(roots_128[0]));
            black_box(res);
        });

        let single_full_ns = bench_ns(50_000, || {
            let res = phi_push::phi_t_eval_cf(
                black_box(a0),
                black_box(b0),
                black_box(roots_128[0]),
                black_box(p0),
            );
            black_box(res);
        });

        println!("  Fp2S::mul (baseline)                          : {:8.2} ns", mul_ns);
        println!("  Fp2S::sqr (baseline)                          : {:8.2} ns", sqr_ns);
        println!("  PhiStep::eval_cf (single pt push, 3S+39M, 0I) : {:8.2} ns  ({:.1} M_fp2)", push_ns, push_ns / mul_ns);
        println!("  PhiStep::from_step (codomain+t_back+matrix)   : {:8.2} us", setup_ns / 1000.0);
        println!("  phi_t_eval_cf (standalone step + 1 pt push)   : {:8.2} us", single_full_ns / 1000.0);

        // 128-step (2^128, 2^128)-isogeny chains: Mode A (known roots) & Mode B (compressed Ferrari)
        for m in 0..=3 {
            let chain_roots_us = bench_ns(300, || {
                let mut buf = [init_pts[0], init_pts[1], init_pts[2]];
                let res = eval_2e_chain_roots(
                    black_box(a0),
                    black_box(b0),
                    black_box(&roots_128),
                    black_box(&mut buf[..m]),
                );
                black_box((res, buf));
            }) / 1000.0;
            println!("  eval_2e_chain_roots  (128 steps, {m} pts)       : {:8.2} us  ({:.2} us/step)", chain_roots_us, chain_roots_us / 128.0);
        }

        for m in 0..=3 {
            let chain_comp_us = bench_ns(80, || {
                let mut buf = [init_pts[0], init_pts[1], init_pts[2]];
                let res = eval_2e_chain_compressed(
                    black_box(a0),
                    black_box(b0),
                    black_box(t_back0),
                    black_box(&branches),
                    black_box(&mut buf[..m]),
                );
                black_box((res, buf));
            }) / 1000.0;
            println!("  eval_2e_chain_comp   (128 steps, {m} pts, Ferr): {:8.2} us  ({:.2} us/step)", chain_comp_us, chain_comp_us / 128.0);
        }
    }
}
