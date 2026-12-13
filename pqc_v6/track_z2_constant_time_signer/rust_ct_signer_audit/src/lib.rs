//! Track Z2 (PQC v6) — Constant-Time Signer Hardening & `dudect` Verification
//! for `HumbertSign-2D v3` (`P208_C3` & `P251_C5`).
//!
//! Zero external crates, `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

pub mod ct_bigint;
pub mod ct_e0_ladder;
pub mod ct_lll8d;
pub mod ct_safegcd_cornacchia;
pub mod dudect;

#[cfg(test)]
mod tests {
    use crate::ct_bigint::{CtI768, CtU768, VtBigInt, MASK_FALSE, MASK_TRUE};
    use crate::ct_e0_ladder::{
        ct_e0_montgomery_ladder, sample_e0_torsion_point, vt_e0_ec_mul, CtEcPt, Fp4_2, Fp4Spec,
        P208Spec, P251Spec,
    };
    use crate::ct_lll8d::{
        ct_fixed_lll_8d, ct_i768_to_f64, generate_real_o5_ideal_grams, gram_from_basis_vt,
        vt_fast_fp_lll_8d, vt_lll_8d, Basis8Vt,
    };
    use crate::ct_safegcd_cornacchia::{
        ct_cornacchia_gauss_divstep, ct_cornacchia_halfstop_euclid, ct_modinv_divstep,
        generate_prime_1mod4_vectors, generate_skewed_prime_1mod4, vt_cornacchia, vt_modinv,
    };
    use crate::dudect::{fisher_yates_classes, run_dudect_interleaved, DUDECT_THRESHOLD};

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

    #[test]
    fn test_module1_ct_bigint_exactness() {
        let mut st = 0x1234_5678_9abc_def0u64;
        for _ in 0..100 {
            let a = rand_u768_bits(&mut st, 320);
            let b = rand_u768_bits(&mut st, 320);
            let va = VtBigInt::from_ct_u768(&a);
            let vb = VtBigInt::from_ct_u768(&b);

            assert_eq!(a.ct_add(&b), va.add(&vb).to_ct_u768());
            assert_eq!(a.ct_mul(&b), va.mul(&vb).to_ct_u768());
            assert_eq!(a.ct_eq(&a), MASK_TRUE);
            assert_eq!(a.ct_eq(&b), if va == vb { MASK_TRUE } else { MASK_FALSE });
            assert_eq!(
                a.ct_lt(&b),
                if va.cmp_mag(&vb) == core::cmp::Ordering::Less {
                    MASK_TRUE
                } else {
                    MASK_FALSE
                }
            );
            assert_eq!(a.ct_shift_right_1(), va.shr_mag(1).to_ct_u768());

            // Conditional swap & cmov
            let (mut x1, mut y1) = (a, b);
            CtU768::ct_cswap(MASK_TRUE, &mut x1, &mut y1);
            assert_eq!((x1, y1), (b, a));
            CtU768::ct_cswap(MASK_FALSE, &mut x1, &mut y1);
            assert_eq!((x1, y1), (b, a));

            let mut z1 = a;
            CtU768::ct_cmov(MASK_FALSE, &mut z1, &b);
            assert_eq!(z1, a);
            CtU768::ct_cmov(MASK_TRUE, &mut z1, &b);
            assert_eq!(z1, b);

            // Fixed-width division
            let div = rand_u768_bits(&mut st, 180).ct_add(&CtU768::ONE);
            let vdiv = VtBigInt::from_ct_u768(&div);
            let (q_ct, r_ct) = a.ct_divrem_fixed(&div, 320);
            let (q_vt, r_vt) = VtBigInt::div_rem_mag(&va, &vdiv);
            assert_eq!(q_ct, q_vt.to_ct_u768());
            assert_eq!(r_ct, r_vt.to_ct_u768());

            // Fixed-width digit-by-digit isqrt
            let sq_ct = a.ct_isqrt_fixed(160);
            let sq_vt = va.isqrt().to_ct_u768();
            assert_eq!(sq_ct, sq_vt);

            // Signed CtI768 ops (including negative values, arithmetic shift, shifted div_round)
            let sa = if splitmix64(&mut st) & 1 == 1 {
                CtI768::from_u768(a).ct_neg()
            } else {
                CtI768::from_u768(a)
            };
            let sb = if splitmix64(&mut st) & 1 == 1 {
                CtI768::from_u768(b).ct_neg()
            } else {
                CtI768::from_u768(b)
            };
            let vsa = VtBigInt::from_ct_i768(&sa);
            let vsb = VtBigInt::from_ct_i768(&sb);
            assert_eq!(sa.ct_add(&sb), vsa.add(&vsb).to_ct_i768());
            assert_eq!(sa.ct_sub(&sb), vsa.sub(&vsb).to_ct_i768());
            assert_eq!(sa.ct_mul(&sb), vsa.mul(&vsb).to_ct_i768());
            assert_eq!(
                sa.ct_lt(&sb),
                if vsa.cmp_signed(&vsb) == core::cmp::Ordering::Less {
                    MASK_TRUE
                } else {
                    MASK_FALSE
                }
            );
            // Arithmetic shift right by 1 for even signed values:
            let sa_even = sa.ct_shift_left_1();
            assert_eq!(sa_even.ct_shift_right_1(), sa);
            // Signed wide mul + trunc shr 256:
            let prod_shr = sa.ct_mul_trunc_shr_256(&sb);
            let vprod = vsa.mul(&vsb);
            let vprod_shr = VtBigInt {
                neg: vprod.neg,
                d: vprod.abs().shr_mag(256).d,
            };
            let mut vprod_norm = vprod_shr;
            vprod_norm.norm();
            assert_eq!(prod_shr, vprod_norm.to_ct_i768());
        }
    }

    #[test]
    fn test_module2_ct_safegcd_and_cornacchia_100_p208_p251() {
        // 1) 100/100 real 208-bit AND 100/100 real 251-bit prime-norm Cornacchia + modinv!
        for &(bit_len, seed) in &[(208usize, 0x2080_1111u64), (251usize, 0x2510_2222u64)] {
            let primes = generate_prime_1mod4_vectors(bit_len, 100, seed);
            assert_eq!(primes.len(), 100);
            let mut rng = seed ^ 0xdead_beef;
            for (idx, (p, r0)) in primes.iter().enumerate() {
                let pv = VtBigInt::from_ct_u768(p);
                let r0v = VtBigInt::from_ct_u768(r0);

                // (a) Verify ct_modinv_divstep matches reference vt_modinv
                let a = rand_u768_bits(&mut rng, bit_len - 2).ct_add(&CtU768::ONE);
                let av = VtBigInt::from_ct_u768(&a);
                let inv_ref = vt_modinv(&av, &pv).expect("invertible mod prime");
                let (inv_ct, ok) = ct_modinv_divstep(&a, p, bit_len);
                assert_eq!(ok, MASK_TRUE, "modinv failed on {}b prime #{}", bit_len, idx);
                assert_eq!(inv_ct, inv_ref.to_ct_u768());

                // (b) Verify BOTH CT Cornacchia methods match reference vt_cornacchia!
                let (xref, yref) = vt_cornacchia(&pv, &r0v).expect("ref Cornacchia");
                let (xg, yg, okg) = ct_cornacchia_gauss_divstep(p, r0, bit_len);
                assert_eq!(okg, MASK_TRUE, "gauss divstep failed on {}b prime #{}", bit_len, idx);
                assert_eq!(xg, xref.to_ct_u768());
                assert_eq!(yg, yref.to_ct_u768());
                assert_eq!(xg.ct_mul(&xg).ct_add(&yg.ct_mul(&yg)), *p);

                let (xe, ye, oke) = ct_cornacchia_halfstop_euclid(p, r0, bit_len);
                assert_eq!(oke, MASK_TRUE, "halfstop euclid failed on {}b prime #{}", bit_len, idx);
                assert_eq!(xe, xref.to_ct_u768());
                assert_eq!(ye, yref.to_ct_u768());
            }

            // Also verify skewed y=2 adversarial prime AND non-invertible gcd>1 modinv rejection
            let (ps, r0s) = generate_skewed_prime_1mod4(bit_len, 2, 7);
            let (xg, yg, okg) = ct_cornacchia_gauss_divstep(&ps, &r0s, bit_len);
            let (xe, ye, oke) = ct_cornacchia_halfstop_euclid(&ps, &r0s, bit_len);
            assert_eq!(okg, MASK_TRUE);
            assert_eq!(oke, MASK_TRUE);
            assert_eq!((xg, yg), (xe, ye));
            assert_eq!(xg, CtU768::from_u64(2));

            let m_comp = CtU768::from_u64(15);
            let a_noncop = CtU768::from_u64(6);
            let (_, ok_bad) = ct_modinv_divstep(&a_noncop, &m_comp, 16);
            assert_eq!(ok_bad, MASK_FALSE);
        }
    }

    fn check_e0_ladder_profile<S: Fp4Spec>(seed: u64) {
        let p = sample_e0_torsion_point::<S>(seed);
        assert!(p.is_on_e0());
        let p_opt = p.to_option();
        let mut st = seed ^ 0xabcd_ef01_2345_6789;

        // 20/20 random 251-bit scalars match reference double-and-add bit-for-bit!
        for idx in 0..20 {
            let k = [
                splitmix64(&mut st),
                splitmix64(&mut st),
                splitmix64(&mut st),
                splitmix64(&mut st) & ((1u64 << 59) - 1), // < 2^251
            ];
            let got = ct_e0_montgomery_ladder::<S>(k, p);
            let want = vt_e0_ec_mul::<S>(k, p_opt);
            assert!(got.is_on_e0(), "{} random #{} off curve", S::NAME, idx);
            assert_eq!(got.to_option(), want, "{} random #{} mismatch", S::NAME, idx);
        }

        // Edge cases: k = 0, 1, 2, 3, 2^f - 1 (-P), 2^f (O), 2^f + 1 (P), sparse, all-ones
        let mut pow2f = [0u64; 4];
        pow2f[S::PRIME_F / 64] = 1u64 << (S::PRIME_F % 64);
        let mut pow2f_m1 = [u64::MAX; 4];
        for w in (S::PRIME_F / 64)..4 {
            pow2f_m1[w] = 0;
        }
        pow2f_m1[S::PRIME_F / 64] = (1u64 << (S::PRIME_F % 64)) - 1;
        let mut pow2f_p1 = pow2f;
        pow2f_p1[0] |= 1;

        let edge_scalars = [
            [0, 0, 0, 0],
            [1, 0, 0, 0],
            [2, 0, 0, 0],
            [3, 0, 0, 0],
            [5, 0, 0, 0],
            pow2f_m1,
            pow2f,
            pow2f_p1,
            [u64::MAX, u64::MAX, u64::MAX, (1u64 << 59) - 1],
        ];
        for k in edge_scalars {
            let got = ct_e0_montgomery_ladder::<S>(k, p);
            let want = vt_e0_ec_mul::<S>(k, p_opt);
            assert_eq!(got.to_option(), want, "{} edge scalar {:?} mismatch", S::NAME, k);
        }

        // 2-torsion point (0, 0) and point at infinity O
        let p_2tor = CtEcPt::<S>::affine(Fp4_2::ZERO, Fp4_2::ZERO);
        assert_eq!(
            ct_e0_montgomery_ladder::<S>([3, 0, 0, 0], p_2tor).to_option(),
            Some((Fp4_2::ZERO, Fp4_2::ZERO))
        );
        assert_eq!(
            ct_e0_montgomery_ladder::<S>([4, 0, 0, 0], p_2tor).to_option(),
            None
        );
        assert_eq!(
            ct_e0_montgomery_ladder::<S>([17, 0, 0, 0], CtEcPt::<S>::INFINITY).to_option(),
            None
        );
    }

    #[test]
    fn test_module3_ct_e0_ladder_p208_and_p251() {
        check_e0_ladder_profile::<P208Spec>(0x208_e0);
        check_e0_ladder_profile::<P251Spec>(0x251_e0);
    }

    #[test]
    fn test_module4_ct_fixed_lll_8d_50_real_ideals() {
        use std::time::Instant;
        // Test 25 real P208_C3 ideals + 25 real P251_C5 ideals = 50 real 8D ideal Gram matrices!
        for &(name, p_limbs, e_norm, seed, s1, s2) in &[
            ("P208_C3", P208Spec::P, 104usize, 0x208_1111u64, 80usize, 16usize),
            ("P251_C5", P251Spec::P, 125usize, 0x251_2222u64, 96usize, 16usize),
        ] {
            let t_gen = Instant::now();
            let ideals = generate_real_o5_ideal_grams(p_limbs, e_norm, 25, seed);
            let gen_ms = t_gen.elapsed().as_secs_f64() * 1e3;
            assert_eq!(ideals.len(), 25);
            let mut sum_gap = 0.0f64;
            let mut max_gap = f64::NEG_INFINITY;
            let mut sum_gap_min = 0.0f64;
            let mut max_gap_min = f64::NEG_INFINITY;
            let t_vt = Instant::now();
            let mut std_norms = Vec::with_capacity(25);
            for inst in &ideals {
                let (_, std_d1, _) = vt_fast_fp_lll_8d(inst.basis_vt.clone(), inst.gram_vt.clone());
                std_norms.push(std_d1.to_f64());
            }
            let vt_ms = t_vt.elapsed().as_secs_f64() * 1e3 / 25.0;
            let t_ct = Instant::now();
            for (idx, inst) in ideals.iter().enumerate() {
                let (ct_basis, ct_gram) = ct_fixed_lll_8d(inst.basis_ct, inst.gram_ct, s1, s2, 16);

                // Verify exact Gram-basis consistency on the reduced basis (proves exact unimodularity!)
                let basis_vt_out: Basis8Vt = core::array::from_fn(|i| {
                    core::array::from_fn(|j| VtBigInt::from_ct_i768(&ct_basis[i][j]))
                });
                let g_recomp = gram_from_basis_vt(&basis_vt_out, p_limbs);
                for i in 0..8 {
                    for j in 0..8 {
                        assert_eq!(
                            VtBigInt::from_ct_i768(&ct_gram[i][j]),
                            g_recomp[i][j],
                            "{} ideal #{} Gram mismatch at ({},{})",
                            name,
                            idx,
                            i,
                            j
                        );
                    }
                }
                let g0_ct = ct_i768_to_f64(&ct_gram[0][0]);
                let mut gmin_ct = g0_ct;
                for i in 1..8 {
                    let gi = ct_i768_to_f64(&ct_gram[i][i]);
                    if gi < gmin_ct {
                        gmin_ct = gi;
                    }
                }
                let g0_std = std_norms[idx];
                let gap_bits = 0.5 * (g0_ct / g0_std).log2();
                let gap_min = 0.5 * (gmin_ct / g0_std).log2();
                sum_gap += gap_bits;
                sum_gap_min += gap_min;
                if gap_bits > max_gap {
                    max_gap = gap_bits;
                }
                if gap_min > max_gap_min {
                    max_gap_min = gap_min;
                }
            }
            let ct_ms = t_ct.elapsed().as_secs_f64() * 1e3 / 25.0;
            let mean_gap = sum_gap / 25.0;
            let mean_gap_min = sum_gap_min / 25.0;
            eprintln!(
                "[Module 4 {}] gen={:.1}ms | VT(fast_fp)={:.3}ms/ideal | CT({})={:.3}ms/ideal | b0 mean={:+.3}b max={:+.3}b | min_i mean={:+.3}b max={:+.3}b",
                name, gen_ms, vt_ms, s1 + s2, ct_ms, mean_gap, max_gap, mean_gap_min, max_gap_min
            );
            assert!(
                mean_gap < 1.5,
                "{}: mean_gap {:.3}b >= 1.5b (max_gap {:.3}b)",
                name,
                mean_gap,
                max_gap
            );
            assert!(
                max_gap_min < 4.0,
                "{}: max_gap_min {:.3}b >= 4.0b (max_gap_b0 {:.3}b)",
                name,
                max_gap_min,
                max_gap
            );
        }
    }

    #[test]
    fn test_module5_dudect_before_vs_after() {
        let mut st = 0x55aa_1234_9876_fedcu64;

        use core::hint::black_box;
        let fold_u768 = |x: CtU768| -> u64 {
            let y = black_box(x);
            y.limbs.iter().fold(0u64, |acc, &w| acc ^ w)
        };
        let fold_vt = |x: &VtBigInt| -> u64 {
            let y = black_box(x);
            y.d.iter().fold(0u64, |acc, &w| acc ^ w)
        };

        // 1. Module 1: BigInt mul & divrem (N = 10,000 samples/class)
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
            let vt_mul_r = run_dudect_interleaved("BEFORE: VtBigInt::mul", &classes, &vt_mul_in, 8, 100, |(a, b)| {
                let p = black_box(a).mul(black_box(b));
                fold_vt(&p)
            });
            let ct_mul_r = run_dudect_interleaved("AFTER : CtU768::ct_mul", &classes, &ct_mul_in, 32, 200, |(a, b)| {
                fold_u768(black_box(a).ct_mul(black_box(b)))
            });
            assert!(
                vt_mul_r.t_crop95.abs() > DUDECT_THRESHOLD,
                "VT mul should leak! got t={:.2}",
                vt_mul_r.t_crop95
            );
            assert!(
                ct_mul_r.passed_ct(),
                "CT mul FAILED dudect: t_crop95={:.2}",
                ct_mul_r.t_crop95
            );

            // Divrem (N = 10,000 samples/class, 256-bit)
            let classes_d = fisher_yates_classes(n_fast, 0x1002);
            let mut ct_div_in = Vec::with_capacity(2 * n_fast);
            let mut vt_div_in = Vec::with_capacity(2 * n_fast);
            let big_div = rand_u768_bits(&mut st, 250).ct_add(&CtU768::pow2(249));
            let small_div = CtU768::from_u64(3);
            let vt_big_div = VtBigInt::from_ct_u768(&big_div);
            let vt_small_div = VtBigInt::from_ct_u768(&small_div);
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
            let vt_div_r = run_dudect_interleaved("BEFORE: VtBigInt::div_rem_mag", &classes_d, &vt_div_in, 4, 100, |(a, b)| {
                let (q, r) = VtBigInt::div_rem_mag(black_box(a), black_box(b));
                fold_vt(&q) ^ fold_vt(&r)
            });
            let ct_div_r = run_dudect_interleaved("AFTER : CtU768::ct_divrem_fixed", &classes_d, &ct_div_in, 4, 100, |(a, b)| {
                let (q, r) = black_box(a).ct_divrem_fixed(black_box(b), 256);
                fold_u768(q) ^ fold_u768(r)
            });
            assert!(
                vt_div_r.t_crop95.abs() > DUDECT_THRESHOLD,
                "VT divrem should leak! got t={:.2}",
                vt_div_r.t_crop95
            );
            assert!(
                ct_div_r.passed_ct(),
                "CT divrem FAILED dudect: t_crop95={:.2}",
                ct_div_r.t_crop95
            );
        }

        // 2. Module 2: SafeGCD modinv + Cornacchia (N = 1,000 samples/class, 251-bit)
        {
            let n_med = 1_000usize;
            let classes = fisher_yates_classes(n_med, 0x2001);
            let pool_rand = generate_prime_1mod4_vectors(251, 32, 0x7777);
            let skewed = generate_skewed_prime_1mod4(251, 2, 11);
            let skewed_vt = (VtBigInt::from_ct_u768(&skewed.0), VtBigInt::from_ct_u768(&skewed.1));

            let mut ct_corn_in = Vec::with_capacity(2 * n_med);
            let mut vt_corn_in = Vec::with_capacity(2 * n_med);
            let mut ct_inv_in = Vec::with_capacity(2 * n_med);
            let mut vt_inv_in = Vec::with_capacity(2 * n_med);
            let mod_p = pool_rand[0].0;
            let mod_pv = VtBigInt::from_ct_u768(&mod_p);
            for (idx, &c) in classes.iter().enumerate() {
                if c == 0 {
                    ct_corn_in.push(skewed);
                    vt_corn_in.push(skewed_vt.clone());
                    ct_inv_in.push((CtU768::ONE, mod_p));
                    vt_inv_in.push((VtBigInt::one(), mod_pv.clone()));
                } else {
                    let pair = pool_rand[idx % pool_rand.len()];
                    ct_corn_in.push(pair);
                    vt_corn_in.push((
                        VtBigInt::from_ct_u768(&pair.0),
                        VtBigInt::from_ct_u768(&pair.1),
                    ));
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
            assert!(vt_inv_r.t_crop95.abs() > DUDECT_THRESHOLD);
            assert!(ct_inv_r.passed_ct(), "ct_modinv_divstep FAILED: t={:.2}", ct_inv_r.t_crop95);

            let vt_corn_r = run_dudect_interleaved("BEFORE: vt_cornacchia (251b)", &classes, &vt_corn_in, 1, 50, |(p, r)| {
                let (x, y) = vt_cornacchia(p, r).unwrap();
                x.d[0] ^ y.d[0]
            });
            let ct_gauss_r = run_dudect_interleaved("AFTER : ct_cornacchia_gauss (251b)", &classes, &ct_corn_in, 1, 50, |(p, r)| {
                let (x, y, ok) = ct_cornacchia_gauss_divstep(p, r, 251);
                x.limbs[0] ^ y.limbs[0] ^ ok
            });
            let ct_half_r = run_dudect_interleaved("AFTER : ct_cornacchia_halfstop (251b)", &classes, &ct_corn_in, 1, 50, |(p, r)| {
                let (x, y, ok) = ct_cornacchia_halfstop_euclid(p, r, 251);
                x.limbs[0] ^ y.limbs[0] ^ ok
            });
            assert!(vt_corn_r.t_crop95.abs() > DUDECT_THRESHOLD);
            assert!(ct_gauss_r.passed_ct(), "ct_cornacchia_gauss FAILED: t={:.2}", ct_gauss_r.t_crop95);
            assert!(ct_half_r.passed_ct(), "ct_cornacchia_halfstop FAILED: t={:.2}", ct_half_r.t_crop95);
        }

        // 3. Module 3: E_0 Montgomery Ladder (N = 1,000 samples/class, P251_C5)
        {
            let n_med = 1_000usize;
            let classes = fisher_yates_classes(n_med, 0x3001);
            let pt = sample_e0_torsion_point::<P251Spec>(0x251_d0);
            let pt_opt = pt.to_option();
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
            let vt_ec_r = run_dudect_interleaved("BEFORE: vt_e0_ec_mul (P251)", &classes, &scalars, 1, 50, |&k| {
                let r = vt_e0_ec_mul::<P251Spec>(k, pt_opt).unwrap();
                r.0.c0.limbs[0] ^ r.1.c0.limbs[0]
            });
            let ct_ec_r = run_dudect_interleaved("AFTER : ct_e0_mont_ladder (P251)", &classes, &scalars, 1, 50, |&k| {
                let r = ct_e0_montgomery_ladder::<P251Spec>(k, pt);
                r.x.c0.limbs[0] ^ r.y.c0.limbs[0] ^ r.is_inf
            });
            assert!(vt_ec_r.t_crop95.abs() > DUDECT_THRESHOLD);
            assert!(ct_ec_r.passed_ct(), "ct_e0_ladder FAILED: t={:.2}", ct_ec_r.t_crop95);
        }

        // 4. Module 4: Fixed-Sweep Oblivious 8D LLL (N = 1,000 samples/class, P208_C3 real ideals)
        {
            let n_lll = 1_000usize;
            let classes = fisher_yates_classes(n_lll, 0x4001);
            let pool = generate_real_o5_ideal_grams(P208Spec::P, 104, 8, 0x9999);
            // Class 0: already LLL-reduced basis (VT LLL does 0 swaps!)
            let (red_b_vt, _, _) = vt_lll_8d(pool[0].basis_vt.clone(), &pool[0].gram_vt);
            let red_g_vt = gram_from_basis_vt(&red_b_vt, P208Spec::P);
            let red_b_ct = core::array::from_fn(|i| core::array::from_fn(|j| red_b_vt[i][j].to_ct_i768()));
            let red_g_ct = core::array::from_fn(|i| core::array::from_fn(|j| red_g_vt[i][j].to_ct_i768()));

            let mut vt_lll_in = Vec::with_capacity(2 * n_lll);
            let mut ct_lll_in = Vec::with_capacity(2 * n_lll);
            for (idx, &c) in classes.iter().enumerate() {
                if c == 0 {
                    vt_lll_in.push((red_b_vt.clone(), red_g_vt.clone()));
                    ct_lll_in.push((red_b_ct, red_g_ct));
                } else {
                    let inst = &pool[idx % pool.len()];
                    vt_lll_in.push((inst.basis_vt.clone(), inst.gram_vt.clone()));
                    ct_lll_in.push((inst.basis_ct, inst.gram_ct));
                }
            }
            let vt_lll_r = run_dudect_interleaved("BEFORE: vt_fast_fp_lll_8d (P208)", &classes, &vt_lll_in, 1, 20, |(b, g)| {
                let (_, d1, swaps) = vt_fast_fp_lll_8d(b.clone(), g.clone());
                d1.d.first().copied().unwrap_or(0) ^ (swaps as u64)
            });
            let ct_lll_r = run_dudect_interleaved("AFTER : ct_fixed_lll_8d (P208)", &classes, &ct_lll_in, 1, 20, |(b, g)| {
                let (rb, rg) = ct_fixed_lll_8d(*b, *g, 80, 16, 16);
                rb[0][0].limbs[0] ^ rg[0][0].limbs[0]
            });
            assert!(vt_lll_r.t_crop95.abs() > DUDECT_THRESHOLD);
            assert!(ct_lll_r.passed_ct(), "ct_fixed_lll_8d FAILED: t={:.2}", ct_lll_r.t_crop95);
        }
    }
}
