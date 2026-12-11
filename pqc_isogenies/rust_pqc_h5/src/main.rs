mod fp128;
mod isogeny_h5;
mod kummer;
mod ssp_walk;

use fp128::{Fp, U256};
use isogeny_h5::{
    find_roots_fp2, psi5_kcan_standalone, psi5_kcan_with_inv, r5_coeffs_fp2, r5_eval_fp,
    t2_step_fp, t2_step_fp2, Fp2,
};
use kummer::{proj_norm, KPoint, KummerCurve, NormInv4};
use ssp_walk::{
    ferrari_hash_step_ssp, ferrari_quartic_roots_ssp, ferrari_solve_quartic_ssp, find_roots_ssp,
    r5_coeffs_ssp, r5_eval_coeffs_ssp, same_h5_ssp, t2_step_ssp, t2_step_with_backtrack_ssp,
    Fp2S, FpS,
};
use std::hint::black_box;
use std::time::Instant;

fn build_curve_128() -> (KummerCurve, KPoint) {
    let a = Fp::new(1);
    let b = Fp::new(129);
    let phi = Fp::new(84835715562225017052895471901645895893);

    let o_can = [
        Fp::new(246985290785504804082140421894401725346),
        Fp::new(164980648126996353217304944980281856859),
        Fp::new(315905728981935717766840908510996443341),
        Fp::new(292975432868378515323837546909624604911),
    ];
    let dual_sq = [
        Fp::new(227316425077560353920719869428609073562),
        Fp::new(260996106727339617676613866243500274195),
        Fp::new(44169826364518095263277408972693066940),
        Fp::new(8169763684752054934159998528338559825),
    ];
    let t_mat = [
        [
            Fp::new(251895566330744511155307869805745808713),
            Fp::new(166288859656755831740910778009215747967),
            Fp::new(224216728659019234297675333027946740464),
            Fp::new(246985290785504804082140421894401725346),
        ],
        [
            Fp::new(41416538847076843482856050254725704444),
            Fp::new(107408039751739049788722150969720394444),
            Fp::new(123211569174869813749370781065783184398),
            Fp::new(164980648126996353217304944980281856859),
        ],
        [
            Fp::new(117748604367715951285326075628265102129),
            Fp::new(15235081174704709061064684780667959576),
            Fp::new(296353200959812455330801963235044215401),
            Fp::new(315905728981935717766840908510996443341),
        ],
        [
            Fp::new(12183575971490489516464088284462963753),
            Fp::new(60689673692539685185636607756192095502),
            Fp::new(194000726603287990435801696175772525598),
            Fp::new(292975432868378515323837546909624604911),
        ],
    ];
    let t_inv = [
        [
            Fp::new(131062545402300009838359745461974902544),
            Fp::new(16485703652263178286008634145244521735),
            Fp::new(175055973644523099482958696245079449301),
            Fp::new(53490414962433437177638670881322476419),
        ],
        [
            Fp::new(187366736036959844209411919335528416090),
            Fp::new(86625657557562620944060543334282606740),
            Fp::new(7190429073967721861967410134805427083),
            Fp::new(333383429392336693601496507101835643463),
        ],
        [
            Fp::new(102745928684179685817324316288610642058),
            Fp::new(1861631751088883567038222816011849595),
            Fp::new(193068423495979178363848084498885692335),
            Fp::new(61834679867957392755246414569153326473),
        ],
        [
            Fp::new(62109599673593057912454999651570467716),
            Fp::new(257153970745774576506790565998437445946),
            Fp::new(80355071228667649604007497108327146925),
            Fp::new(28137212528388165500736290538506180926),
        ],
    ];
    let p_base_can = [
        Fp::new(1),
        Fp::new(122820338658885926552128438066610242632),
        Fp::new(282707153961090418083965602227567119580),
        Fp::new(46210353421792890319324619892562352570),
    ];

    (KummerCurve::new(a, b, phi, o_can, dual_sq, t_mat, t_inv), p_base_can)
}

fn main() {
    let (curve, p0) = build_curve_128();

    println!("=== 1. Verifying Explicit (5,5)-Isogeny psi_5 = sqrt(5) on K_can (p = 2^128 - 1305) ===");
    let mut cur = p0;
    for i in 0..200 {
        let psi_p = psi5_kcan_standalone(&curve, cur);
        let psi2_p = psi5_kcan_standalone(&curve, psi_p);
        let five_p = curve.ladder_1d(cur, U256 { hi: 0, lo: 5 }, 4);
        assert_eq!(
            proj_norm(psi2_p),
            proj_norm(five_p),
            "psi_5(psi_5(P)) != [5]P at step {}",
            i
        );
        // Verify on_kummer_cf
        assert!(curve.on_kummer_cf(curve.can_to_cf(psi_p)));
        cur = curve.dbl(cur);
    }
    // Check homomorphism psi_5([m]P) == [m]psi_5(P) on 20 random 252-bit scalars!
    let mut s: u64 = 0xdead_beef_cafe_1234;
    for _ in 0..20 {
        let mut next64 = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1);
            s
        };
        let k = U256 {
            hi: (((next64() as u128) << 64) | (next64() as u128)) >> 4,
            lo: ((next64() as u128) << 64) | (next64() as u128),
        };
        let kp = curve.ladder_1d(p0, k, 252);
        let lhs = psi5_kcan_standalone(&curve, kp);
        let psi_p0 = psi5_kcan_standalone(&curve, p0);
        let rhs = curve.ladder_1d(psi_p0, k, 252);
        assert_eq!(proj_norm(lhs), proj_norm(rhs));
    }
    println!("  [PASS] psi_5(psi_5(P)) == [5]P verified on 200 distinct points + psi_5([m]P)==[m]psi_5(P) on 20 random 252-bit scalars!");

    println!("\n=== 2. Verifying F_{{p^2}} sqrt/cbrt & Ferrari Quartic Edge Cases (p = 2^128 - 237) ===");
    let mut rng_s: u64 = 0xfeed_face_0123_4567;
    let mut next_fp2s = || -> Fp2S {
        let mut n64 = || {
            rng_s = rng_s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            rng_s
        };
        let lo0 = ((n64() as u128) << 64) | (n64() as u128);
        let lo1 = ((n64() as u128) << 64) | (n64() as u128);
        Fp2S::new(FpS::new(lo0), FpS::new(lo1))
    };
    for i in 0..200 {
        let z = if i == 0 {
            Fp2S::ZERO
        } else if i < 10 {
            Fp2S::from_fp(next_fp2s().c0)
        } else if i < 20 {
            Fp2S::new(FpS::ZERO, next_fp2s().c1)
        } else {
            next_fp2s()
        };
        if !z.is_zero() {
            assert_eq!(z.mul(z.inv()), Fp2S::ONE, "Fp2S::inv failed at {}", i);
        }
        let z2 = z.sqr();
        let sr = z2.sqrt().expect("sqrt of square failed");
        assert_eq!(sr.sqr(), z2, "Fp2S::sqrt failed at {}", i);
        let z3 = z2.mul(z);
        let cr = z3.cbrt().expect("cbrt of cube failed");
        assert_eq!(cr.sqr().mul(cr), z3, "Fp2S::cbrt failed at {}", i);
    }
    // Helper to build quartic (t - r0)(t - r1)(t - r2)(t - r3) and check Ferrari recovers exact roots
    let check_quartic_roots = |expected: [Fp2S; 4], label: &str| {
        let [r0, r1, r2, r3] = expected;
        let b3 = r0.add(r1).add(r2).add(r3).neg();
        let b2 = r0.mul(r1).add(r0.mul(r2)).add(r0.mul(r3))
            .add(r1.mul(r2)).add(r1.mul(r3)).add(r2.mul(r3));
        let b1 = r0.mul(r1).mul(r2).add(r0.mul(r1).mul(r3))
            .add(r0.mul(r2).mul(r3)).add(r1.mul(r2).mul(r3)).neg();
        let b0 = r0.mul(r1).mul(r2).mul(r3);
        let mut got = ferrari_solve_quartic_ssp(b3, b2, b1, b0)
            .unwrap_or_else(|| panic!("Ferrari failed on {}", label));
        let mut exp_s = expected;
        got.sort_by_key(|x| (x.c0.0, x.c1.0));
        exp_s.sort_by_key(|x| (x.c0.0, x.c1.0));
        assert_eq!(got, exp_s, "Ferrari root mismatch on {}", label);
    };
    let u = next_fp2s();
    let v = next_fp2s();
    let sh = next_fp2s();
    // Biquadratic (Q = 0): roots sh +/- u, sh +/- v
    check_quartic_roots([sh.add(u), sh.sub(u), sh.add(v), sh.sub(v)], "biquadratic Q=0");
    // Repeated resolvent root (Delta_3 = 0): r0 + r1 == r2 + r3 is handled by Q=0;
    // try double root (r0 = r1 != r2 != r3) where Delta_3 = 0 and Q != 0!
    check_quartic_roots([u, u, v, sh], "double root Delta_3=0");
    // Triple root (p_c = 0, Delta_3 = 0, Q != 0)!
    check_quartic_roots([u, u, u, v], "triple root p_c=0");
    // Random generic distinct quartics
    for _ in 0..20 {
        check_quartic_roots([next_fp2s(), next_fp2s(), next_fp2s(), next_fp2s()], "random quartic");
    }
    println!("  [PASS] 200 F_{{p^2}} inv/sqrt/cbrt tests + biquadratic (Q=0) + Delta_3=0 + p_c=0 + 20 random quartics PASSED!");

    println!("\n=== 3. Verifying 200-Step SUPERSPECIAL 5-Regular PQC Walk (400-bit Hash): Ferrari vs Cantor-Zassenhaus ===");
    println!("       Prime p = 2^128 - 237 (p == 4 mod 5, p == 3 mod 4, v_3(p-1)=2), universal seed (a=1, b=3/2) ~ Y^2=X^5-1");
    let inv2_ssp = FpS::new(2).inv();
    let mut a_cur = Fp2S::from_fp(FpS::ONE);
    let mut b_cur = Fp2S::from_fp(FpS::new(3).mul(inv2_ssp));
    let mut prev = (a_cur, b_cur);
    let mut t_back_cur = Fp2S::ZERO;
    let msg_bits: [u64; 7] = [
        0x1234_5678_9abc_def0,
        0xfedc_ba98_7654_3210,
        0x0123_4567_89ab_cdef,
        0xa5a5_5a5a_dead_beef,
        0xcafe_babe_1337_4242,
        0x9e37_79b9_7f4a_7c15,
        0x6c62_272e_07bb_0142,
    ];

    // Save a walk state after step 10 for benchmarking
    let mut bench_state = (a_cur, b_cur, Fp2S::ZERO);
    let mut ferrari_steps_verified = 0usize;
    let mut backtracks_verified = 0usize;

    for step in 0..=200 {
        let r5 = r5_coeffs_ssp(a_cur, b_cur);
        let mut cz_roots = find_roots_ssp(&r5);
        assert_eq!(
            cz_roots.len(),
            5,
            "Expected 5 F_{{p^2}}-roots on superspecial H_5 at step {}, got {}",
            step,
            cz_roots.len()
        );
        cz_roots.sort_by_key(|r| (r.c0.0, r.c1.0));

        let chosen_t = if step == 0 {
            // Initial step from seed has no previous vertex: pick canonical branch 0
            cz_roots[0]
        } else {
            // 1. Verify our closed-form dual backtracking root t_back_cur!
            assert!(
                r5_eval_coeffs_ssp(&r5, t_back_cur).is_zero(),
                "R_5(t_back) != 0 at step {}",
                step
            );
            let (ab_back, bb_back) = t2_step_ssp(a_cur, b_cur, t_back_cur)
                .expect("t2_step failed on t_back");
            assert!(
                same_h5_ssp(ab_back, bb_back, prev.0, prev.1),
                "Dual t_back did not map back to previous H_5 vertex at step {}",
                step
            );
            backtracks_verified += 1;

            // 2. Run Ferrari quartic solver using known t_back_cur!
            let mut fer_roots = ferrari_quartic_roots_ssp(&r5, t_back_cur)
                .unwrap_or_else(|| panic!("Ferrari returned None at step {}", step));
            for &rt in &fer_roots {
                assert!(
                    r5_eval_coeffs_ssp(&r5, rt).is_zero(),
                    "R_5(ferrari_root) != 0 at step {}",
                    step
                );
            }
            fer_roots.sort_by_key(|r| (r.c0.0, r.c1.0));

            // 3. Verify 100% agreement between Ferrari's 4 roots and CZ's 4 non-backtracking roots!
            let cz_forward: Vec<Fp2S> = cz_roots
                .iter()
                .copied()
                .filter(|&r| r != t_back_cur)
                .collect();
            assert_eq!(
                cz_forward.len(),
                4,
                "Expected 4 non-backtracking CZ roots at step {}",
                step
            );
            assert_eq!(
                &fer_roots[..],
                &cz_forward[..],
                "Ferrari != Cantor-Zassenhaus at step {}",
                step
            );
            ferrari_steps_verified += 1;

            if step == 10 {
                bench_state = (a_cur, b_cur, t_back_cur);
            }

            let word = msg_bits[(step * 2) / 64];
            let branch = ((word >> ((step * 2) % 64)) & 3) as usize;
            // Also verify ferrari_hash_step_ssp matches!
            let step_res = ferrari_hash_step_ssp(a_cur, b_cur, t_back_cur, branch)
                .expect("ferrari_hash_step_ssp failed");
            let t_sel = fer_roots[branch];
            let manual_res = t2_step_with_backtrack_ssp(a_cur, b_cur, t_sel).unwrap();
            assert_eq!(step_res, manual_res);
            t_sel
        };

        let (a_next, b_next, t_back_next) = t2_step_with_backtrack_ssp(a_cur, b_cur, chosen_t)
            .unwrap_or_else(|| panic!("t2_step_with_backtrack_ssp hit split/pole at step {}", step));
        prev = (a_cur, b_cur);
        a_cur = a_next;
        b_cur = b_next;
        t_back_cur = t_back_next;
    }
    println!(
        "  [PASS] 200 consecutive non-backtracking Ferrari steps (400-bit PQC hash) PASSED!"
    );
    println!(
        "         200/200 steps: 100% exact match between Ferrari & Cantor-Zassenhaus (800/800 roots verified R_5(t)=0, {}/200 dual backtracks verified)!",
        backtracks_verified
    );
    assert_eq!(ferrari_steps_verified, 200);

    // Also verify F_p vs F_{p^2} consistency on p = 2^128 - 1305 at (1, 129)
    let r5_0 = r5_coeffs_fp2(Fp2::from_fp(Fp::new(1)), Fp2::from_fp(Fp::new(129)));
    let roots0 = find_roots_fp2(&r5_0);
    assert_eq!(roots0.len(), 5);
    let sample_root_fp = roots0.iter().find(|r| r.c1.is_zero()).unwrap().c0;
    let sample_root_fp2 = roots0[0];
    assert!(r5_eval_fp(Fp::new(1), Fp::new(129), sample_root_fp).is_zero());
    let (ap_fp, bp_fp) = t2_step_fp(Fp::new(1), Fp::new(129), sample_root_fp).unwrap();
    let (ap_fp2, bp_fp2) =
        t2_step_fp2(Fp2::from_fp(Fp::new(1)), Fp2::from_fp(Fp::new(129)), Fp2::from_fp(sample_root_fp)).unwrap();
    assert_eq!(Fp2::from_fp(ap_fp), ap_fp2);
    assert_eq!(Fp2::from_fp(bp_fp), bp_fp2);
    let prev = (Fp2::from_fp(Fp::new(1)), Fp2::from_fp(Fp::new(129)));

    println!("\n=== 4. Apple M4 Pro Microbenchmarks: PQC (5,5)-Isogeny & Ferrari (2,2)-Hash Step ===");
    let n_it = 20_000usize;
    let p0_inv = NormInv4::from_point(p0);

    // --- Part A: p = 2^128 - 1305 baselines & (5,5)-isogeny psi_5 ---
    let t0 = Instant::now();
    let mut xf = Fp::new(123456789);
    let yf = Fp::new(987654321);
    for _ in 0..(n_it * 50) {
        xf = black_box(xf).mul(black_box(yf));
    }
    let fp_mul_ns = t0.elapsed().as_nanos() as f64 / (n_it * 50) as f64;
    black_box(xf);

    let t0 = Instant::now();
    let mut x2 = Fp2::new(Fp::new(12345), Fp::new(67890));
    let y2 = Fp2::new(Fp::new(54321), Fp::new(98765));
    for _ in 0..(n_it * 20) {
        x2 = black_box(x2).mul(black_box(y2));
    }
    let fp2_mul_ns = t0.elapsed().as_nanos() as f64 / (n_it * 20) as f64;
    black_box(x2);

    let t0 = Instant::now();
    let mut acc = p0;
    for _ in 0..n_it {
        acc = psi5_kcan_with_inv(&curve, black_box(p0), black_box(&p0_inv));
    }
    let psi5_noinv_ns = t0.elapsed().as_nanos() as f64 / n_it as f64;
    black_box(acc);

    let t0 = Instant::now();
    let mut acc2 = p0;
    for _ in 0..n_it {
        acc2 = psi5_kcan_standalone(&curve, black_box(p0));
    }
    let psi5_full_ns = t0.elapsed().as_nanos() as f64 / n_it as f64;
    black_box(acc2);

    let t0 = Instant::now();
    let mut res_fp = (Fp::new(1), Fp::new(129));
    for _ in 0..n_it {
        res_fp = t2_step_fp(black_box(Fp::new(1)), black_box(Fp::new(129)), black_box(sample_root_fp)).unwrap();
    }
    let t2_fp_ns = t0.elapsed().as_nanos() as f64 / n_it as f64;
    black_box(res_fp);

    let t0 = Instant::now();
    let mut res_fp2 = (prev.0, prev.1);
    for _ in 0..n_it {
        res_fp2 = t2_step_fp2(black_box(prev.0), black_box(prev.1), black_box(sample_root_fp2)).unwrap();
    }
    let t2_fp2_ns = t0.elapsed().as_nanos() as f64 / n_it as f64;
    black_box(res_fp2);

    // --- Part B: Superspecial PQC field p = 2^128 - 237 (F_{p^2}, 256-bit) ---
    let (ba, bb, bt_back) = bench_state;
    let br5 = r5_coeffs_ssp(ba, bb);
    let b_fer_roots = ferrari_quartic_roots_ssp(&br5, bt_back).unwrap();
    let b_t_fwd = b_fer_roots[0];

    let t0 = Instant::now();
    let mut xs = ba.c0;
    let ys = bb.c0;
    for _ in 0..(n_it * 50) {
        xs = black_box(xs).mul(black_box(ys));
    }
    let fps_mul_ns = t0.elapsed().as_nanos() as f64 / (n_it * 50) as f64;
    black_box(xs);

    let t0 = Instant::now();
    let mut x2s = ba;
    for _ in 0..(n_it * 20) {
        x2s = black_box(x2s).mul(black_box(bb));
    }
    let fp2s_mul_ns = t0.elapsed().as_nanos() as f64 / (n_it * 20) as f64;
    black_box(x2s);

    let t0 = Instant::now();
    let mut inv_acc = ba;
    for _ in 0..n_it {
        inv_acc = black_box(ba).inv();
    }
    let fp2s_inv_ns = t0.elapsed().as_nanos() as f64 / n_it as f64;
    black_box(inv_acc);

    let sq_in = ba.sqr();
    let t0 = Instant::now();
    let mut sq_acc = Fp2S::ZERO;
    for _ in 0..n_it {
        sq_acc = black_box(sq_in).sqrt().unwrap();
    }
    let fp2s_sqrt_ns = t0.elapsed().as_nanos() as f64 / n_it as f64;
    black_box(sq_acc);

    let cb_in = ba.sqr().mul(ba);
    let t0 = Instant::now();
    let mut cb_acc = Fp2S::ZERO;
    for _ in 0..n_it {
        cb_acc = black_box(cb_in).cbrt().unwrap();
    }
    let fp2s_cbrt_ns = t0.elapsed().as_nanos() as f64 / n_it as f64;
    black_box(cb_acc);

    let t0 = Instant::now();
    let mut t2b_acc = (ba, bb, bt_back);
    for _ in 0..n_it {
        t2b_acc = t2_step_with_backtrack_ssp(black_box(ba), black_box(bb), black_box(b_t_fwd)).unwrap();
    }
    let t2_with_bt_ns = t0.elapsed().as_nanos() as f64 / n_it as f64;
    black_box(t2b_acc);

    // Benchmark Ferrari quartic solver alone (5,000 iterations)
    let n_fer = 5_000usize;
    let t0 = Instant::now();
    let mut f_acc = Fp2S::ZERO;
    for _ in 0..n_fer {
        let rts = ferrari_quartic_roots_ssp(black_box(&br5), black_box(bt_back)).unwrap();
        f_acc = f_acc.add(rts[0]);
    }
    let ferrari_only_us = t0.elapsed().as_nanos() as f64 / (n_fer as f64 * 1000.0);
    black_box(f_acc);

    // Benchmark FULL 2-bit PQC superspecial hash step (real chained 2,000-step walk = 4,000 bits!)
    let n_walk = 2_000usize;
    let t0 = Instant::now();
    let mut wa = ba;
    let mut wb = bb;
    let mut wtb = bt_back;
    for step in 0..n_walk {
        let branch = (step ^ (step >> 3)) & 3;
        let (na, nb, ntb) = ferrari_hash_step_ssp(black_box(wa), black_box(wb), black_box(wtb), black_box(branch))
            .expect("walk hit split curve");
        wa = na;
        wb = nb;
        wtb = ntb;
    }
    let ferrari_full_step_us = t0.elapsed().as_nanos() as f64 / (n_walk as f64 * 1000.0);
    black_box((wa, wb, wtb));

    // Benchmark OLD Cantor-Zassenhaus full 2-bit step on p = 2^128 - 237 (50 iterations)
    let n_cz = 50usize;
    let t0 = Instant::now();
    let mut cz_acc = (ba, bb);
    for _ in 0..n_cz {
        let r5c = r5_coeffs_ssp(black_box(ba), black_box(bb));
        let mut rts = find_roots_ssp(black_box(&r5c));
        rts.sort_by_key(|r| (r.c0.0, r.c1.0));
        let t_sel = rts.iter().copied().find(|&r| r != bt_back).unwrap();
        cz_acc = t2_step_ssp(black_box(ba), black_box(bb), black_box(t_sel)).unwrap();
    }
    let cz_full_step_us = t0.elapsed().as_nanos() as f64 / (n_cz as f64 * 1000.0);
    black_box(cz_acc);

    println!("  --- (5,5)-Isogeny psi_5 & Field Baselines (p = 2^128 - 1305) ---");
    println!("  Field F_p (128-bit) mul:                      {:7.2} ns", fp_mul_ns);
    println!("  Field F_{{p^2}} (256-bit) mul:                  {:7.2} ns", fp2_mul_ns);
    println!(
        "  (5,5)-isogeny psi_5 (pre-norm P, 0I):         {:7.1} ns  ({:.1} M_p)",
        psi5_noinv_ns,
        psi5_noinv_ns / fp_mul_ns
    );
    println!(
        "  (5,5)-isogeny psi_5 (standalone, 1I):         {:7.1} ns  ({:.1} M_p)",
        psi5_full_ns,
        psi5_full_ns / fp_mul_ns
    );
    println!(
        "  T_2 (2,2)-codomain step over F_p:             {:7.1} ns  ({:.1} M_p)",
        t2_fp_ns,
        t2_fp_ns / fp_mul_ns
    );
    println!(
        "  T_2 (2,2)-codomain step over F_{{p^2}}:         {:7.1} ns  ({:.1} M_{{p^2}})",
        t2_fp2_ns,
        t2_fp2_ns / fp2_mul_ns
    );

    println!("\n  --- Superspecial PQC Hash Engine (p = 2^128 - 237, F_{{p^2}} 256-bit) ---");
    println!("  FpS (128-bit) mul:                            {:7.2} ns", fps_mul_ns);
    println!("  Fp2S (256-bit) mul:                           {:7.2} ns", fp2s_mul_ns);
    println!("  Fp2S inv (addition chain):                    {:7.1} ns  ({:.2} us)", fp2s_inv_ns, fp2s_inv_ns / 1000.0);
    println!("  Fp2S sqrt (2 F_p exps, 0I):                   {:7.1} ns  ({:.2} us)", fp2s_sqrt_ns, fp2s_sqrt_ns / 1000.0);
    println!("  Fp2S cbrt (Frobenius d1+d2, 0I):              {:7.1} ns  ({:.2} us)", fp2s_cbrt_ns, fp2s_cbrt_ns / 1000.0);
    println!("  T_2 step + closed-form t_back (1I):           {:7.1} ns  ({:.2} us)", t2_with_bt_ns, t2_with_bt_ns / 1000.0);
    println!("  Ferrari quartic root-finder alone:            {:7.2} us", ferrari_only_us);
    println!("  OLD Cantor-Zassenhaus full 2-bit step:        {:7.2} us  ({:.2} ms)", cz_full_step_us, cz_full_step_us / 1000.0);
    println!(
        "  NEW Ferrari FULL 2-bit PQC hash step:         {:7.2} us  ({:.2} us / bit, 2000-step chained walk!)",
        ferrari_full_step_us,
        ferrari_full_step_us / 2.0
    );
    println!(
        "  SPEEDUP (OLD CZ vs NEW Ferrari 2-bit step):   {:7.1}x FASTER!",
        cz_full_step_us / ferrari_full_step_us
    );
}
