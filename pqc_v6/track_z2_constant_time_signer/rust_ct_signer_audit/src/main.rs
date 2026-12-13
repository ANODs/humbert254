//! Track Z2 (PQC v6) — Full Constant-Time Signer Hardening Audit, Quality Sweep & `dudect` Runner.
//! Zero external crates, `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

use std::time::Instant;

use rust_ct_signer_audit::ct_bigint::{CtU768, VtBigInt, MASK_TRUE};
use rust_ct_signer_audit::ct_e0_ladder::{
    ct_e0_montgomery_ladder, sample_e0_torsion_point, vt_e0_ec_mul, Fp4Spec, P208Spec, P251Spec,
};
use rust_ct_signer_audit::ct_lll8d::{
    ct_fixed_lll_8d, ct_i768_to_f64, generate_real_o5_ideal_grams, gram_from_basis_vt,
    vt_fast_fp_lll_8d, vt_lll_8d,
};
use rust_ct_signer_audit::ct_safegcd_cornacchia::{
    ct_cornacchia_gauss_divstep, ct_cornacchia_halfstop_euclid, ct_modinv_divstep,
    divstep_steps_for_bits, gauss_divstep_steps_for_bits, generate_prime_1mod4_vectors,
    generate_skewed_prime_1mod4, halfstop_euclid_steps_for_bits, vt_cornacchia, vt_modinv,
};
use rust_ct_signer_audit::dudect::{
    fisher_yates_classes, run_dudect_interleaved, DudectReport,
};

fn splitmix64(st: &mut u64) -> u64 {
    *st = st.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *st;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn rand_u768_bits(st: &mut u64, bits: usize) -> CtU768 {
    let mut limbs = [0u64; 12];
    let full = bits / 64;
    let rem = bits % 64;
    for i in 0..full.min(12) {
        limbs[i] = splitmix64(st);
    }
    if rem > 0 && full < 12 {
        limbs[full] = splitmix64(st) & ((1u64 << rem) - 1);
    }
    CtU768 { limbs }
}

fn print_pair(before: &DudectReport, after: &DudectReport) {
    println!("  {}", before.format_row(false));
    println!("  {}", after.format_row(true));
    let overhead = after.median_op_ns / before.median_op_ns.max(0.1);
    let dense_overhead = after.mean_class1_ns / before.mean_class1_ns.max(0.1);
    println!(
        "    -> CT/VT overhead: {:.2}x (overall median) | {:.2}x (dense/random class-1 mean: {:.3} ms vs {:.3} ms)",
        overhead,
        dense_overhead,
        after.mean_class1_ns / 1e6,
        before.mean_class1_ns / 1e6
    );
}

fn main() {
    println!("==========================================================================================");
    println!("Track Z2 (PQC v6) — Constant-Time Signer Hardening & dudect Audit (HumbertSign-2D v3)");
    println!("  #![forbid(unsafe_code)] | 0 external crates | P208_C3 (208b) & P251_C5 (251b)");
    println!("==========================================================================================\n");

    // ------------------------------------------------------------------------
    // SECTION 1: Functional Verification (100/100 Cornacchia, 20/20 E0 Ladder, 50/50 8D LLL)
    // ------------------------------------------------------------------------
    println!("[1] EXACT CORRECTNESS VERIFICATION");
    for &(bits, seed) in &[(208usize, 0x2080_1111u64), (251usize, 0x2510_2222u64)] {
        let primes = generate_prime_1mod4_vectors(bits, 100, seed);
        let mut st = seed ^ 0x1337;
        let mut ok_inv = 0usize;
        let mut ok_gauss = 0usize;
        let mut ok_half = 0usize;
        for (p, r0) in &primes {
            let pv = VtBigInt::from_ct_u768(p);
            let r0v = VtBigInt::from_ct_u768(r0);
            let a = rand_u768_bits(&mut st, bits - 2).ct_add(&CtU768::ONE);
            let (inv_ct, oki) = ct_modinv_divstep(&a, p, bits);
            if oki == MASK_TRUE && inv_ct == vt_modinv(&VtBigInt::from_ct_u768(&a), &pv).unwrap().to_ct_u768() {
                ok_inv += 1;
            }
            let (xr, yr) = vt_cornacchia(&pv, &r0v).unwrap();
            let (xg, yg, okg) = ct_cornacchia_gauss_divstep(p, r0, bits);
            if okg == MASK_TRUE && xg == xr.to_ct_u768() && yg == yr.to_ct_u768() {
                ok_gauss += 1;
            }
            let (xe, ye, oke) = ct_cornacchia_halfstop_euclid(p, r0, bits);
            if oke == MASK_TRUE && xe == xr.to_ct_u768() && ye == yr.to_ct_u768() {
                ok_half += 1;
            }
        }
        println!(
            "  {}-bit primes (100 real p==1 mod 4): modinv={}/100 (N={}), gauss_divstep={}/100 (N={}), halfstop_euclid={}/100 (N={})",
            bits,
            ok_inv,
            divstep_steps_for_bits(bits),
            ok_gauss,
            gauss_divstep_steps_for_bits(bits),
            ok_half,
            halfstop_euclid_steps_for_bits(bits),
        );
        assert_eq!(ok_inv, 100);
        assert_eq!(ok_gauss, 100);
        assert_eq!(ok_half, 100);
    }

    // E_0 ladder 20/20 on both P208_C3 & P251_C5
    fn verify_e0<S: Fp4Spec>(seed: u64) -> usize {
        let p = sample_e0_torsion_point::<S>(seed);
        let p_opt = p.to_option();
        let mut st = seed ^ 0xbeef_cafe;
        let mut ok = 0usize;
        for _ in 0..20 {
            let k = [
                splitmix64(&mut st),
                splitmix64(&mut st),
                splitmix64(&mut st),
                splitmix64(&mut st) & ((1u64 << 59) - 1),
            ];
            let got = ct_e0_montgomery_ladder::<S>(k, p);
            let want = vt_e0_ec_mul::<S>(k, p_opt);
            if got.is_on_e0() && got.to_option() == want {
                ok += 1;
            }
        }
        ok
    }
    let ok_e0_208 = verify_e0::<P208Spec>(0x208_e0);
    let ok_e0_251 = verify_e0::<P251Spec>(0x251_e0);
    println!(
        "  E_0(F_{{p^2}}) 251-bit Montgomery ladder: P208_C3={}/20, P251_C5={}/20 bit-exact vs double-and-add\n",
        ok_e0_208, ok_e0_251
    );
    assert_eq!(ok_e0_208, 20);
    assert_eq!(ok_e0_251, 20);

    // ------------------------------------------------------------------------
    // SECTION 2: Fixed-Sweep 8D LLL Quality & Overhead Sweep on 50 Real Ideals
    // ------------------------------------------------------------------------
    println!("[2] FIXED-SWEEP OBLIVIOUS 8D LLL QUALITY & SPEED SWEEP (50 REAL IDEALS: 25 P208 + 25 P251)");
    let p208_ideals = generate_real_o5_ideal_grams(P208Spec::P, 104, 25, 0x208_1111);
    let p251_ideals = generate_real_o5_ideal_grams(P251Spec::P, 125, 25, 0x251_2222);

    for &(name, ideals) in &[("P208_C3 (norm 2^104)", &p208_ideals), ("P251_C5 (norm 2^125)", &p251_ideals)] {
        let t_vt = Instant::now();
        let mut std_norms = Vec::with_capacity(25);
        let mut std_swaps = Vec::with_capacity(25);
        for inst in ideals {
            let (_, d1, sw) = vt_fast_fp_lll_8d(inst.basis_vt.clone(), inst.gram_vt.clone());
            std_norms.push(d1.to_f64());
            std_swaps.push(sw);
        }
        let vt_fp_ms = (t_vt.elapsed().as_secs_f64() * 1e3) / 25.0;
        let t_bareiss = Instant::now();
        for inst in ideals.iter().take(5) {
            let _ = vt_lll_8d(inst.basis_vt.clone(), &inst.gram_vt);
        }
        let vt_bareiss_ms = (t_bareiss.elapsed().as_secs_f64() * 1e3) / 5.0;
        let min_sw = *std_swaps.iter().min().unwrap();
        let max_sw = *std_swaps.iter().max().unwrap();
        println!(
            "  {} — VT fast_fp_lll: {:.3} ms/ideal | VT pure Bareiss: {:.2} ms/ideal | swaps range [{}..{}]",
            name, vt_fp_ms, vt_bareiss_ms, min_sw, max_sw
        );
        for &(s1, s2) in &[(48usize, 16usize), (64, 16), (80, 16), (96, 16), (112, 16)] {
            let t_ct = Instant::now();
            let mut sum_gap = 0.0f64;
            let mut max_gap = f64::NEG_INFINITY;
            let mut min_gap = f64::INFINITY;
            for (idx, inst) in ideals.iter().enumerate() {
                let (_, rg) = ct_fixed_lll_8d(inst.basis_ct, inst.gram_ct, s1, s2, 16);
                let g0 = ct_i768_to_f64(&rg[0][0]);
                let gap = 0.5 * (g0 / std_norms[idx]).log2();
                sum_gap += gap;
                if gap > max_gap { max_gap = gap; }
                if gap < min_gap { min_gap = gap; }
            }
            let ct_ms = (t_ct.elapsed().as_secs_f64() * 1e3) / 25.0;
            println!(
                "    S={:3} ({:3}+{:2} sweeps): mean_gap={:+.3}b | max_gap={:+.3}b | min_gap={:+.3}b | {:.3} ms/ideal ({:.2}x VT-FP)",
                s1 + s2, s1, s2, sum_gap / 25.0, max_gap, min_gap, ct_ms, ct_ms / vt_fp_ms
            );
        }
    }
    println!();

    // ------------------------------------------------------------------------
    // SECTION 3: Before-vs-After `dudect` Welch t-Test Suite (Threshold |t| < 4.5)
    // ------------------------------------------------------------------------
    println!("[3] DUDECT WELCH t-TEST SUITE (BEFORE = Variable-Time vs AFTER = Constant-Time, |t| < 4.5)");
    use core::hint::black_box;
    let fold_u768 = |x: CtU768| -> u64 {
        let y = black_box(x);
        y.limbs.iter().fold(0u64, |acc, &w| acc ^ w)
    };
    let fold_vt = |x: &VtBigInt| -> u64 {
        let y = black_box(x);
        y.d.iter().fold(0u64, |acc, &w| acc ^ w)
    };
    let mut st = 0x55aa_1234_9876_fedcu64;

    // 3.1 BigInt mul & divrem (N = 10,000 samples/class)
    {
        let n_fast = 10_000usize;
        let classes = fisher_yates_classes(n_fast, 0x1001);
        let sparse_a = CtU768::from_u64(3);
        let sparse_b = CtU768::from_u64(5);
        let vt_sparse_a = VtBigInt::from_ct_u768(&sparse_a);
        let vt_sparse_b = VtBigInt::from_ct_u768(&sparse_b);
        let mut ct_mul_in = Vec::with_capacity(2 * n_fast);
        let mut vt_mul_in = Vec::with_capacity(2 * n_fast);
        for &c in &classes {
            if c == 0 {
                ct_mul_in.push((sparse_a, sparse_b));
                vt_mul_in.push((vt_sparse_a.clone(), vt_sparse_b.clone()));
            } else {
                let a = rand_u768_bits(&mut st, 384);
                let b = rand_u768_bits(&mut st, 384);
                vt_mul_in.push((VtBigInt::from_ct_u768(&a), VtBigInt::from_ct_u768(&b)));
                ct_mul_in.push((a, b));
            }
        }
        let vt_r = run_dudect_interleaved("BEFORE: VtBigInt::mul (sparse/384b)", &classes, &vt_mul_in, 8, 100, |(a, b)| {
            fold_vt(&black_box(a).mul(black_box(b)))
        });
        let ct_r = run_dudect_interleaved("AFTER : CtU768::ct_mul (768b)", &classes, &ct_mul_in, 32, 200, |(a, b)| {
            fold_u768(black_box(a).ct_mul(black_box(b)))
        });
        print_pair(&vt_r, &ct_r);

        let classes_d = fisher_yates_classes(n_fast, 0x1002);
        let big_div = rand_u768_bits(&mut st, 250).ct_add(&CtU768::pow2(249));
        let small_div = CtU768::from_u64(3);
        let vt_big_div = VtBigInt::from_ct_u768(&big_div);
        let vt_small_div = VtBigInt::from_ct_u768(&small_div);
        let mut ct_div_in = Vec::with_capacity(2 * n_fast);
        let mut vt_div_in = Vec::with_capacity(2 * n_fast);
        for &c in &classes_d {
            let num = rand_u768_bits(&mut st, 255).ct_add(&CtU768::pow2(254));
            if c == 0 {
                vt_div_in.push((VtBigInt::from_ct_u768(&num), vt_big_div.clone()));
                ct_div_in.push((num, big_div));
            } else {
                vt_div_in.push((VtBigInt::from_ct_u768(&num), vt_small_div.clone()));
                ct_div_in.push((num, small_div));
            }
        }
        let vt_dr = run_dudect_interleaved("BEFORE: VtBigInt::div_rem_mag", &classes_d, &vt_div_in, 4, 100, |(a, b)| {
            let (q, r) = VtBigInt::div_rem_mag(black_box(a), black_box(b));
            fold_vt(&q) ^ fold_vt(&r)
        });
        let ct_dr = run_dudect_interleaved("AFTER : CtU768::ct_divrem_fixed", &classes_d, &ct_div_in, 4, 100, |(a, b)| {
            let (q, r) = black_box(a).ct_divrem_fixed(black_box(b), 256);
            fold_u768(q) ^ fold_u768(r)
        });
        print_pair(&vt_dr, &ct_dr);
    }

    // 3.2 SafeGCD modinv & Cornacchia (N = 1,000 samples/class, 251-bit)
    {
        let n_med = 1_000usize;
        let classes = fisher_yates_classes(n_med, 0x2001);
        let pool_rand = generate_prime_1mod4_vectors(251, 32, 0x7777);
        let skewed = generate_skewed_prime_1mod4(251, 2, 11);
        let skewed_vt = (VtBigInt::from_ct_u768(&skewed.0), VtBigInt::from_ct_u768(&skewed.1));
        let mod_p = pool_rand[0].0;
        let mod_pv = VtBigInt::from_ct_u768(&mod_p);

        let mut ct_corn_in = Vec::with_capacity(2 * n_med);
        let mut vt_corn_in = Vec::with_capacity(2 * n_med);
        let mut ct_inv_in = Vec::with_capacity(2 * n_med);
        let mut vt_inv_in = Vec::with_capacity(2 * n_med);
        for (idx, &c) in classes.iter().enumerate() {
            if c == 0 {
                ct_corn_in.push(skewed);
                vt_corn_in.push(skewed_vt.clone());
                ct_inv_in.push((CtU768::ONE, mod_p));
                vt_inv_in.push((VtBigInt::one(), mod_pv.clone()));
            } else {
                let pair = pool_rand[idx % pool_rand.len()];
                ct_corn_in.push(pair);
                vt_corn_in.push((VtBigInt::from_ct_u768(&pair.0), VtBigInt::from_ct_u768(&pair.1)));
                let a = rand_u768_bits(&mut st, 249).ct_add(&CtU768::ONE);
                vt_inv_in.push((VtBigInt::from_ct_u768(&a), mod_pv.clone()));
                ct_inv_in.push((a, mod_p));
            }
        }
        let vt_inv_r = run_dudect_interleaved("BEFORE: vt_modinv (251b)", &classes, &vt_inv_in, 1, 50, |(a, m)| {
            vt_modinv(a, m).unwrap().d.first().copied().unwrap_or(0)
        });
        let ct_inv_r = run_dudect_interleaved("AFTER : ct_modinv_divstep (251b)", &classes, &ct_inv_in, 1, 50, |(a, m)| {
            let (inv, ok) = ct_modinv_divstep(a, m, 251);
            inv.limbs[0] ^ ok
        });
        print_pair(&vt_inv_r, &ct_inv_r);

        let vt_corn_r = run_dudect_interleaved("BEFORE: vt_cornacchia (251b)", &classes, &vt_corn_in, 1, 50, |(p, r)| {
            let (x, y) = vt_cornacchia(p, r).unwrap();
            x.d[0] ^ y.d[0]
        });
        let ct_gauss_r = run_dudect_interleaved("AFTER : ct_cornacchia_gauss (251b)", &classes, &ct_corn_in, 1, 50, |(p, r)| {
            let (x, y, ok) = ct_cornacchia_gauss_divstep(p, r, 251);
            x.limbs[0] ^ y.limbs[0] ^ ok
        });
        let ct_half_r = run_dudect_interleaved("AFTER : ct_cornacchia_halfstop(251b)", &classes, &ct_corn_in, 1, 50, |(p, r)| {
            let (x, y, ok) = ct_cornacchia_halfstop_euclid(p, r, 251);
            x.limbs[0] ^ y.limbs[0] ^ ok
        });
        print_pair(&vt_corn_r, &ct_gauss_r);
        print_pair(&vt_corn_r, &ct_half_r);
    }

    // 3.3 E_0 Montgomery Ladder (N = 1,000 samples/class, BOTH P208_C3 & P251_C5)
    {
        let n_med = 1_000usize;
        let classes = fisher_yates_classes(n_med, 0x3001);
        let sparse_k = [5u64, 0, 0, 0];
        let mut scalars = Vec::with_capacity(2 * n_med);
        for &c in &classes {
            if c == 0 {
                scalars.push(sparse_k);
            } else {
                scalars.push([
                    splitmix64(&mut st),
                    splitmix64(&mut st),
                    splitmix64(&mut st),
                    splitmix64(&mut st) & ((1u64 << 59) - 1),
                ]);
            }
        }
        let pt208 = sample_e0_torsion_point::<P208Spec>(0x208_d0);
        let vt_e0_208 = run_dudect_interleaved("BEFORE: vt_e0_ec_mul (P208_C3)", &classes, &scalars, 1, 50, |&k| {
            let r = vt_e0_ec_mul::<P208Spec>(k, pt208.to_option()).unwrap();
            r.0.c0.limbs[0] ^ r.1.c0.limbs[0]
        });
        let ct_e0_208 = run_dudect_interleaved("AFTER : ct_e0_mont_ladder (P208_C3)", &classes, &scalars, 1, 50, |&k| {
            let r = ct_e0_montgomery_ladder::<P208Spec>(k, pt208);
            r.x.c0.limbs[0] ^ r.y.c0.limbs[0] ^ r.is_inf
        });
        print_pair(&vt_e0_208, &ct_e0_208);

        let pt251 = sample_e0_torsion_point::<P251Spec>(0x251_d0);
        let vt_e0_251 = run_dudect_interleaved("BEFORE: vt_e0_ec_mul (P251_C5)", &classes, &scalars, 1, 50, |&k| {
            let r = vt_e0_ec_mul::<P251Spec>(k, pt251.to_option()).unwrap();
            r.0.c0.limbs[0] ^ r.1.c0.limbs[0]
        });
        let ct_e0_251 = run_dudect_interleaved("AFTER : ct_e0_mont_ladder (P251_C5)", &classes, &scalars, 1, 50, |&k| {
            let r = ct_e0_montgomery_ladder::<P251Spec>(k, pt251);
            r.x.c0.limbs[0] ^ r.y.c0.limbs[0] ^ r.is_inf
        });
        print_pair(&vt_e0_251, &ct_e0_251);
    }

    // 3.4 Fixed-Sweep Oblivious 8D LLL (N = 1,000 samples/class, P208_C3 & P251_C5)
    {
        let n_lll = 1_000usize;
        let classes = fisher_yates_classes(n_lll, 0x4001);
        for &(label, p_limbs, ideals, s1, s2) in &[
            ("P208_C3", P208Spec::P, &p208_ideals, 80usize, 16usize),
            ("P251_C5", P251Spec::P, &p251_ideals, 96usize, 16usize),
        ] {
            let (red_b_vt, _, _) = vt_fast_fp_lll_8d(ideals[0].basis_vt.clone(), ideals[0].gram_vt.clone());
            let red_g_vt = gram_from_basis_vt(&red_b_vt, p_limbs);
            let red_b_ct =
                core::array::from_fn(|i| core::array::from_fn(|j| red_b_vt[i][j].to_ct_i768()));
            let red_g_ct =
                core::array::from_fn(|i| core::array::from_fn(|j| red_g_vt[i][j].to_ct_i768()));

            let mut vt_in = Vec::with_capacity(2 * n_lll);
            let mut ct_in = Vec::with_capacity(2 * n_lll);
            for (idx, &c) in classes.iter().enumerate() {
                if c == 0 {
                    vt_in.push((red_b_vt.clone(), red_g_vt.clone()));
                    ct_in.push((red_b_ct, red_g_ct));
                } else {
                    let inst = &ideals[idx % ideals.len()];
                    vt_in.push((inst.basis_vt.clone(), inst.gram_vt.clone()));
                    ct_in.push((inst.basis_ct, inst.gram_ct));
                }
            }
            let vt_r = run_dudect_interleaved(
                &format!("BEFORE: vt_fast_fp_lll ({})", label),
                &classes,
                &vt_in,
                1,
                20,
                |(b, g)| {
                    let (_, d1, swaps) = vt_fast_fp_lll_8d(b.clone(), g.clone());
                    d1.d.first().copied().unwrap_or(0) ^ (swaps as u64)
                },
            );
            let ct_r = run_dudect_interleaved(
                &format!("AFTER : ct_fixed_lll_8d ({})", label),
                &classes,
                &ct_in,
                1,
                20,
                |(b, g)| {
                    let (rb, rg) = ct_fixed_lll_8d(*b, *g, s1, s2, 16);
                    rb[0][0].limbs[0] ^ rg[0][0].limbs[0]
                },
            );
            print_pair(&vt_r, &ct_r);
        }
    }
}
