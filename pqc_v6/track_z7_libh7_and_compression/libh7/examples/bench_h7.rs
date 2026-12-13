//! Apple M4 Pro benchmark suite for every module of `libh7`.
//!
//! Run with:
//!   RUSTFLAGS="-C target-cpu=native" cargo run --release --example bench_h7

#![forbid(unsafe_code)]

use std::hint::black_box;
use std::time::Instant;

use libh7::field::{
    FieldExt2, Fp2Mont, Fp2P130C11, Fp2P130Walk, Fp2P192C69, Fp2P194C19, Fp2P88Walk, PrimeSpec,
    SpecP130C11, SpecP192C69, SpecP194C19, P130_RSEED_MONT, P88_RSEED_MONT,
};
use libh7::kani6d::{
    find_splitting_sp12, norm_proj64, sqr64, tensor_product_p63, theta6_double_fast, wht64,
};
use libh7::klpt::{
    cornacchia_o7i, is_prime_u64, reduce_o7_ideal, represent_integer_o0, verify_voronoi_deep_hole,
    voronoi_cvp_o7,
};
use libh7::o7::{compute_symplectic_135_to_9, F8, O7};
use libh7::quartic::QuarticET;
use libh7::theta_h7::{
    check_4eq, check_full10, count_vanishing_even_thetas, eval_p012, step_h7,
    superspecial_smooth_seed_from_rseed,
};

fn bench_kani6d_core<F: FieldExt2>(label: &str, e_ver: usize, iters: usize) {
    let mut null_c = [F::ONE; 64];
    for i in 0..64 {
        null_c[i] = F::from_u64_pair((i as u64) * 17 + 3, ((i as u64) ^ 0x5a) + 1);
    }
    null_c = norm_proj64(null_c);
    let a_cur = wht64(sqr64(&null_c));
    let inv_n: [F; 64] = F::batch_inv(&null_c).try_into().unwrap();
    let inv_a: [F; 64] = F::batch_inv(&a_cur).try_into().unwrap();

    // 1. Single WHT-64 latency
    let t_w = Instant::now();
    let mut acc_w = null_c;
    for _ in 0..20_000 {
        acc_w = wht64(black_box(acc_w));
    }
    let ns_wht64 = t_w.elapsed().as_nanos() as f64 / 20_000.0;
    black_box(acc_w);

    // 2. Single P^63 theta6_double_fast latency
    let t_d = Instant::now();
    let mut pt = null_c;
    for _ in 0..5_000 {
        pt = theta6_double_fast(&inv_n, &inv_a, black_box(&pt));
    }
    let us_dbl6 = t_d.elapsed().as_secs_f64() * 1e6 / 5_000.0;
    black_box(pt);

    // 3. Full e_ver balanced-tree WHT-64 + batch_inv(128) + 6-point doubling workload
    let mut best_ms = f64::INFINITY;
    for _ in 0..iters {
        let t0 = Instant::now();
        let mut s_acc = null_c;
        let mut pts = [null_c; 6];
        for _ in 0..e_ver {
            let a_c = wht64(sqr64(&s_acc));
            let mut both = [F::ZERO; 128];
            both[..64].copy_from_slice(&a_c);
            both[64..].copy_from_slice(&s_acc);
            let inv128 = F::batch_inv(&both);
            let mut ia = [F::ZERO; 64];
            let mut inu = [F::ZERO; 64];
            ia.copy_from_slice(&inv128[..64]);
            inu.copy_from_slice(&inv128[64..]);
            for p in pts.iter_mut() {
                for _ in 0..6 {
                    *p = theta6_double_fast(&inu, &ia, p);
                }
            }
            s_acc = pts[0];
        }
        black_box(s_acc);
        best_ms = best_ms.min(t0.elapsed().as_secs_f64() * 1000.0);
    }
    println!(
        "  {label:<18} | WHT-64 = {ns_wht64:7.1} ns | dbl6(P^63) = {us_dbl6:6.2} us | e_ver={e_ver} core = {best_ms:6.2} ms"
    );
}

fn poly_mul_mod64<F: FieldExt2>(a: &[F; 64], b: &[F; 64], f_lo: &[F; 64]) -> [F; 64] {
    let mut prod = [F::ZERO; 127];
    for i in 0..64 {
        let ai = a[i];
        if ai.is_zero() {
            continue;
        }
        for j in 0..64 {
            prod[i + j] = prod[i + j].add(ai.mul(b[j]));
        }
    }
    for k in (64..127).rev() {
        let c = prod[k];
        if !c.is_zero() {
            let base = k - 64;
            for j in 0..64 {
                prod[base + j] = prod[base + j].sub(c.mul(f_lo[j]));
            }
        }
    }
    let mut out = [F::ZERO; 64];
    out.copy_from_slice(&prod[..64]);
    out
}

fn poly_mul_x_mod64<F: FieldExt2>(a: &[F; 64], f_lo: &[F; 64]) -> [F; 64] {
    let top = a[63];
    let mut out = [F::ZERO; 64];
    out[0] = top.mul(f_lo[0]).neg();
    for j in 1..64 {
        out[j] = a[j - 1].sub(top.mul(f_lo[j]));
    }
    out
}

fn poly_eval64<F: FieldExt2>(p: &[F; 64], x: F) -> F {
    let mut acc = F::ZERO;
    for j in (0..64).rev() {
        acc = acc.mul(x).add(p[j]);
    }
    acc
}

/// Compute `X^(p^2) mod f(X)` for a monic degree-64 polynomial `f(X) = X^64 + sum f_lo[j] X^j`
/// over `F_{p^2}` via `g(X) = X^p mod f(X)` followed by Brent-Kung Frobenius composition
/// `g^sigma(g(X)) mod f(X)` (exact in char `p` since `(f(X))^p = f^sigma(X^p)`).
fn poly_frobenius_p2_mod64<S: PrimeSpec<N>, const N: usize>(
    f_lo: &[Fp2Mont<S, N>; 64],
) -> [Fp2Mont<S, N>; 64] {
    type F<S, const N: usize> = Fp2Mont<S, N>;
    let mut g = [F::<S, N>::ZERO; 64];
    g[0] = F::<S, N>::ONE;
    let mut started = false;
    for limb_idx in (0..N).rev() {
        let e = S::P[limb_idx];
        if !started && e == 0 {
            continue;
        }
        let top_bit = if started { 63 } else { 63 - e.leading_zeros() as usize };
        for bit in (0..=top_bit).rev() {
            if started {
                g = poly_mul_mod64(&g, &g, f_lo);
            }
            if ((e >> bit) & 1) != 0 {
                if started {
                    g = poly_mul_x_mod64(&g, f_lo);
                } else {
                    g = [F::<S, N>::ZERO; 64];
                    g[1] = F::<S, N>::ONE;
                    started = true;
                }
            }
        }
    }

    // Baby steps pows[k] = g(X)^k mod f(X) for k = 0..=8
    let mut pows = [[F::<S, N>::ZERO; 64]; 9];
    pows[0][0] = F::<S, N>::ONE;
    pows[1] = g;
    for k in 2..=8 {
        pows[k] = poly_mul_mod64(&pows[k - 1], &g, f_lo);
    }

    // Giant steps: Horner evaluation of g^sigma(g(X)) = sum_{b=0}^7 H_b(g) * (g^8)^b mod f
    let mut acc = [F::<S, N>::ZERO; 64];
    for b in (0..8).rev() {
        if b < 7 {
            acc = poly_mul_mod64(&acc, &pows[8], f_lo);
        }
        for j in 0..8 {
            let c_orig = g[8 * b + j];
            let c_conj = F::<S, N>::new(c_orig.re, c_orig.im.neg());
            if !c_conj.is_zero() {
                for t in 0..64 {
                    acc[t] = acc[t].add(c_conj.mul(pows[j][t]));
                }
            }
        }
    }
    acc
}

fn bench_tier3_primitives<S: PrimeSpec<N>, const N: usize>(label: &str) {
    type F<S, const N: usize> = Fp2Mont<S, N>;
    let a = F::<S, N>::from_u64_pair(123456789, 987654321);
    let b = F::<S, N>::from_u64_pair(314159265, 271828182);

    // 1. Single Fp2::mul latency (measured over 1,000,000 dependent muls)
    let t_m = Instant::now();
    let mut m_acc = a;
    for _ in 0..1_000_000 {
        m_acc = black_box(m_acc).mul(black_box(b));
    }
    let ns_mul = t_m.elapsed().as_nanos() as f64 / 1_000_000.0;
    black_box(m_acc);

    // 2. Single Fp2::inv latency (measured over 2,000 invs)
    let t_i = Instant::now();
    let mut i_acc = a;
    for _ in 0..2_000 {
        i_acc = black_box(i_acc).inv().add(b);
    }
    let us_inv = t_i.elapsed().as_secs_f64() * 1e6 / 2_000.0;
    black_box(i_acc);

    // 3. Exact 15,768,065 FMA (row[j] -= fac * piv[j]) + 908 Fp2 inversions
    //    (exact arithmetic count of Two-Stage Markowitz sparse elimination for Tier-3)
    let mut row = [F::<S, N>::ONE; 64];
    let mut piv = [F::<S, N>::ONE; 64];
    for j in 0..64 {
        row[j] = F::<S, N>::from_u64_pair((j as u64) * 19 + 5, (j as u64) * 31 + 7);
        piv[j] = F::<S, N>::from_u64_pair((j as u64) * 23 + 11, (j as u64) * 17 + 3);
    }
    let t_fma = Instant::now();
    let n_chunks = 15_768_065usize / 64;
    let mut fac = a;
    for c in 0..n_chunks {
        let p = black_box(&piv);
        for j in 0..64 {
            row[j] = row[j].sub(fac.mul(p[j]));
        }
        fac = row[c & 63].add(b);
    }
    for _ in 0..908 {
        fac = black_box(fac).inv().add(b);
    }
    let ms_elim_arith = t_fma.elapsed().as_secs_f64() * 1000.0;
    black_box(row);
    black_box(fac);

    // Also measure Track Z3 Tier-4 arithmetic floor (1,210,000 FMAs + 267 invs)
    let mut row4 = [F::<S, N>::ONE; 64];
    for j in 0..64 {
        row4[j] = F::<S, N>::from_u64_pair((j as u64) * 29 + 1, (j as u64) * 13 + 9);
    }
    let t_fma4 = Instant::now();
    let n_chunks4 = 1_210_000usize / 64;
    let mut fac4 = a;
    for c in 0..n_chunks4 {
        let p = black_box(&piv);
        for j in 0..64 {
            row4[j] = row4[j].sub(fac4.mul(p[j]));
        }
        fac4 = row4[c & 63].add(b);
    }
    for _ in 0..267 {
        fac4 = black_box(fac4).inv().add(b);
    }
    let ms_tier4_arith = t_fma4.elapsed().as_secs_f64() * 1000.0;
    black_box(row4);
    black_box(fac4);

    // 4. Genuine degree-64 polynomial Frobenius X^(p^2) mod f_64(X) with root self-check
    //    Build f_64(X) = (X - r1)(X - r2) * h_62(X) where r1, r2 in F_{p^2}
    let r1 = F::<S, N>::from_u64_pair(17, 29);
    let r2 = F::<S, N>::from_u64_pair(43, 61);
    let mut h = vec![F::<S, N>::ZERO; 63];
    for j in 0..62 {
        h[j] = F::<S, N>::from_u64_pair((j as u64) * 13 + 3, (j as u64) * 7 + 11);
    }
    h[62] = F::<S, N>::ONE;
    // Multiply by (X - r1), then (X - r2)
    let mul_lin = |p: &[F<S, N>], r: F<S, N>| -> Vec<F<S, N>> {
        let mut out = vec![F::<S, N>::ZERO; p.len() + 1];
        for (i, &c) in p.iter().enumerate() {
            out[i] = out[i].sub(c.mul(r));
            out[i + 1] = out[i + 1].add(c);
        }
        out
    };
    let f_full = mul_lin(&mul_lin(&h, r1), r2);
    let mut f_lo = [F::<S, N>::ZERO; 64];
    f_lo.copy_from_slice(&f_full[..64]);

    let t_cz = Instant::now();
    let g2 = poly_frobenius_p2_mod64(black_box(&f_lo));
    let ms_frob64 = t_cz.elapsed().as_secs_f64() * 1000.0;
    // Exact verification: X^(p^2) - X vanishes at r1 and r2
    assert_eq!(poly_eval64(&g2, r1), r1, "Frobenius X^(p^2) must fix r1");
    assert_eq!(poly_eval64(&g2, r2), r2, "Frobenius X^(p^2) must fix r2");

    println!(
        "  {label:<18} | Fp2::mul={ns_mul:4.1}ns | inv={us_inv:4.2}us | Tier4(1.21M)={ms_tier4_arith:5.1}ms | Tier3(15.77M)={ms_elim_arith:6.1}ms | deg64 X^(p^2)={ms_frob64:5.1}ms"
    );
}

fn main() {
    println!("================================================================================");
    println!("libh7 — Standalone Safe-Rust Benchmark Suite (#![forbid(unsafe_code)], 0 crates)");
    println!("================================================================================\n");

    // ------------------------------------------------------------------------
    // 1. o7.rs: O_7^+ arithmetic, norm-Euclidean division, F_8, 135 -> 9 map
    // ------------------------------------------------------------------------
    println!("[1] o7.rs (O_7^+ = Z[alpha], Q_0 <= 3/4 norm-Euclidean, F_8, 135 -> 9)");
    {
        let a = O7::new(137, -89, 53);
        let b = O7::new(11, -4, 7);
        let t0 = Instant::now();
        let mut acc = a;
        for _ in 0..1_000_000 {
            acc = black_box(acc).mul(black_box(b)).add(a);
        }
        let ns_mul = t0.elapsed().as_nanos() as f64 / 1_000_000.0;
        black_box(acc);

        let t1 = Instant::now();
        let mut r_acc = O7::ZERO;
        for i in 0..200_000i128 {
            let (q, r) = black_box(O7::new(137 + i, -89, 53)).div_rem(black_box(b));
            r_acc = r_acc.add(q).add(r);
        }
        let ns_div = t1.elapsed().as_nanos() as f64 / 200_000.0;
        black_box(r_acc);

        let t2 = Instant::now();
        let mut f_acc = F8::ONE;
        for i in 1..1_000_000u64 {
            f_acc = black_box(f_acc).mul(F8::new((i as u8 & 7).max(1)));
        }
        let ns_f8 = t2.elapsed().as_nanos() as f64 / 1_000_000.0;
        black_box(f_acc);

        let t3 = Instant::now();
        let col = compute_symplectic_135_to_9();
        let us_135 = t3.elapsed().as_secs_f64() * 1e6;
        assert_eq!(col.total_isotropic, 135);
        assert_eq!(col.phi7_stable_kernels.len(), 9);
        assert_eq!(col.even_theta_line_pairs.len(), 36);
        println!(
            "  O7::mul = {ns_mul:.2} ns | O7::div_rem(Q_0<=3/4) = {ns_div:.2} ns | F8::mul = {ns_f8:.2} ns | 135->9 enum = {us_135:.1} us\n"
        );
    }

    // ------------------------------------------------------------------------
    // 2. quartic.rs: Q_{E,T}, Phi_7 syzygy, Hasse-Weil maximal seed p = 29
    // ------------------------------------------------------------------------
    println!("[2] quartic.rs (Q_{{E,T}}, 9-term Phi_7 syzygy, Hasse-Weil seed p = 29)");
    {
        let q29 = QuarticET::hasse_weil_seed_p29();
        let t0 = Instant::now();
        let mut ok_cnt = 0usize;
        for i in 0..50_000i128 {
            if q29.verify_syzygy(3, [1 + (i % 7), 2, 3], [5, 7 + (i % 5), 11]) {
                ok_cnt += 1;
            }
        }
        let ns_syz = t0.elapsed().as_nanos() as f64 / 50_000.0;
        assert_eq!(ok_cnt, 50_000);

        let t1 = Instant::now();
        let cm = q29.cartier_manin_matrix();
        let us_cm = t1.elapsed().as_secs_f64() * 1e6;
        assert_eq!(cm, [[0; 3]; 3]);

        let t2 = Instant::now();
        let (n_fp, checked) = q29.verify_correspondence_images();
        let n_fp2 = q29.count_points_fp2();
        let ms_seed = t2.elapsed().as_secs_f64() * 1000.0;
        assert_eq!((n_fp, checked, n_fp2), (30, 180, 1016));
        println!(
            "  syzygy check = {ns_syz:.1} ns | Cartier-Manin(p=29) = {us_cm:.1} us | p=29 (#Fp={n_fp}, #Fp2={n_fp2}, {checked} Phi_7 imgs) = {ms_seed:.2} ms\n"
        );
    }

    // ------------------------------------------------------------------------
    // 3. theta_h7.rs: eval_p012, check_4eq, WHT-16 step_h7 (p88 & p130)
    // ------------------------------------------------------------------------
    println!("[3] theta_h7.rs (P_0..P_2, F_1..F_4, O(1) WHT-16 (2,2,2)-isogeny step)");
    {
        // p88 (88-bit Grover-128, 2-limb CIOS Montgomery)
        let u88_start: [Fp2P88Walk; 8] = superspecial_smooth_seed_from_rseed(P88_RSEED_MONT);
        assert_eq!(count_vanishing_even_thetas(&u88_start), 0);

        let t_p = Instant::now();
        let mut p_acc = Fp2P88Walk::ZERO;
        for _ in 0..20_000 {
            let v = eval_p012(black_box(&u88_start));
            p_acc = p_acc.add(v[0]);
        }
        let us_p012_88 = t_p.elapsed().as_secs_f64() * 1e6 / 20_000.0;
        black_box(p_acc);

        let t_4 = Instant::now();
        let mut c_ok = 0usize;
        for _ in 0..10_000 {
            if check_4eq(black_box(&u88_start)) {
                c_ok += 1;
            }
        }
        let us_4eq_88 = t_4.elapsed().as_secs_f64() * 1e6 / 10_000.0;
        assert_eq!(c_ok, 10_000);

        let t_s88 = Instant::now();
        let mut u88 = u88_start;
        for i in 0..2_000usize {
            u88 = step_h7(black_box(&u88), (i * 5 + 3) & 7, false).unwrap();
        }
        let us_step_88 = t_s88.elapsed().as_secs_f64() * 1e6 / 2_000.0;
        assert!(check_full10(&u88));
        println!(
            "  p88  (2-limb, 88b)  | eval_p012 = {us_p012_88:5.2} us | check_4eq = {us_4eq_88:5.2} us | WHT-16 step = {us_step_88:6.2} us (86-step hash = {:.3} ms)",
            us_step_88 * 86.0 / 1000.0
        );

        // p130 (130-bit Tani-128, 3-limb CIOS Montgomery)
        let u130_start: [Fp2P130Walk; 8] = superspecial_smooth_seed_from_rseed(P130_RSEED_MONT);
        let t_p130 = Instant::now();
        let mut p_acc130 = Fp2P130Walk::ZERO;
        for _ in 0..10_000 {
            let v = eval_p012(black_box(&u130_start));
            p_acc130 = p_acc130.add(v[0]);
        }
        let us_p012_130 = t_p130.elapsed().as_secs_f64() * 1e6 / 10_000.0;
        black_box(p_acc130);

        let t_4130 = Instant::now();
        let mut c130 = 0usize;
        for _ in 0..10_000 {
            if check_4eq(black_box(&u130_start)) {
                c130 += 1;
            }
        }
        let us_4eq_130 = t_4130.elapsed().as_secs_f64() * 1e6 / 10_000.0;
        assert_eq!(c130, 10_000);

        let t_s130 = Instant::now();
        let mut u130 = u130_start;
        for i in 0..2_000usize {
            u130 = step_h7(black_box(&u130), (i * 5 + 3) & 7, false).unwrap();
        }
        let us_step_130 = t_s130.elapsed().as_secs_f64() * 1e6 / 2_000.0;
        assert!(check_full10(&u130));
        println!(
            "  p130 (3-limb, 130b) | eval_p012 = {us_p012_130:5.2} us | check_4eq = {us_4eq_130:5.2} us | WHT-16 step = {us_step_130:6.2} us (128-step hash = {:.3} ms)\n",
            us_step_130 * 128.0 / 1000.0
        );
    }

    // ------------------------------------------------------------------------
    // 4. klpt.rs: Voronoi CVP (R_3^2=53/28), O_7^+[i]-Cornacchia, ideal reduction
    // ------------------------------------------------------------------------
    println!("[4] klpt.rs (Voronoi R_3^2 = 53/28, O_7^+[i]-Cornacchia, O_0 RepresentInteger)");
    {
        assert!(verify_voronoi_deep_hole());
        let t0 = Instant::now();
        let mut v_acc = O7::ZERO;
        for i in 0..100_000 {
            let x = (i as f64) * 0.137;
            let (pt, _, _) = voronoi_cvp_o7(black_box([x, -0.5 * x, 0.25 * x]));
            v_acc = v_acc.add(pt);
        }
        let ns_cvp = t0.elapsed().as_nanos() as f64 / 100_000.0;
        black_box(v_acc);

        // Collect 30-bit prime elements pi0 in O_7^+ with N(pi0) == 1 (mod 4)
        let mut primes30 = Vec::new();
        for c0 in 1020..1200i128 {
            for c1 in -5..=5i128 {
                let pi0 = O7::new(c0, c1, 1);
                if pi0.is_totally_positive() {
                    let q = pi0.norm();
                    if q > (1i128 << 29) && (q % 4) == 1 && is_prime_u64(q as u64) {
                        primes30.push(pi0);
                        if primes30.len() >= 32 {
                            break;
                        }
                    }
                }
            }
            if primes30.len() >= 32 {
                break;
            }
        }
        let t1 = Instant::now();
        let mut tot_steps = 0usize;
        for _ in 0..20 {
            for &pi0 in &primes30 {
                let (x, y, st) = cornacchia_o7i(black_box(pi0)).unwrap();
                assert_eq!(x.sqr().add(y.sqr()), pi0);
                tot_steps += st;
            }
        }
        let n_solves = 20 * primes30.len();
        let us_corn = t1.elapsed().as_secs_f64() * 1e6 / (n_solves as f64);
        let avg_steps = (tot_steps as f64) / (n_solves as f64);

        let t2 = Instant::now();
        let g_base = O7::new(13, -5, 2);
        let g1 = g_base.mul(O7::new(7, 3, -1));
        let g2 = g_base.mul(O7::new(-4, 5, 2));
        let mut red_acc = O7::ZERO;
        for _ in 0..50_000 {
            red_acc = red_acc.add(reduce_o7_ideal(black_box(&[g1, g2])));
        }
        let ns_red = t2.elapsed().as_nanos() as f64 / 50_000.0;
        black_box(red_acc);

        let t3 = Instant::now();
        let gamma = represent_integer_o0(83, O7::from_int(1 << 12)).unwrap();
        let us_rep = t3.elapsed().as_secs_f64() * 1e6;
        assert_eq!(gamma.nrd(), O7::from_int(1 << 12));

        println!(
            "  Voronoi CVP = {ns_cvp:.1} ns | 30b O_7^+[i]-Cornacchia = {us_corn:.2} us (avg {avg_steps:.1} GCD steps) | ideal_reduce = {ns_red:.1} ns | RepInt(p=83,2^12) = {us_rep:.1} us\n"
        );
    }

    // ------------------------------------------------------------------------
    // 5. kani6d.rs: WHT-64, P^63 doubling, WHT-4096 split, P130/P192/P194 core
    // ------------------------------------------------------------------------
    println!("[5] kani6d.rs (WHT-64, P^63 doubling, WHT-4096 split, 6D-Kani core)");
    {
        bench_kani6d_core::<Fp2P130C11>("P130_C11 (3L,130b)", 67, 5);
        bench_kani6d_core::<Fp2P192C69>("P192_C69 (3L,192b)", 98, 5);
        bench_kani6d_core::<Fp2P194C19>("P194_C19 (4L,194b)", 99, 5);

        // Benchmark WHT-4096 splitting detector on a real P130Walk smooth product
        let ua: [Fp2P130Walk; 8] = superspecial_smooth_seed_from_rseed(P130_RSEED_MONT);
        let ub = step_h7(&ua, 4, false).unwrap();
        let prod = norm_proj64(tensor_product_p63(&ua, &ub));
        let t_sp = Instant::now();
        let (m_opt, n_van) = find_splitting_sp12(black_box(&prod));
        let ms_sp = t_sp.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(n_van, 784);
        assert!(m_opt.is_some());
        println!("  WHT-4096 splitting detector (P130, n_van={n_van}/2080) = {ms_sp:.2} ms\n");
    }

    // ------------------------------------------------------------------------
    // 6. Tier-3 vs Tier-4 decompression arithmetic & deg-64 Frobenius benchmark
    // ------------------------------------------------------------------------
    println!("[6] Tier-3 (3-coord) vs Tier-4 (4-coord) Decompression Primitives (M4 Pro)");
    {
        bench_tier3_primitives::<SpecP130C11, 3>("P130_C11 (3L,130b)");
        bench_tier3_primitives::<SpecP192C69, 3>("P192_C69 (3L,192b)");
        bench_tier3_primitives::<SpecP194C19, 4>("P194_C19 (4L,194b)");
        println!();
    }

    println!("================================================================================");
    println!("ALL libh7 BENCHMARKS & SELF-CHECKS PASSED!");
    println!("================================================================================");
}
