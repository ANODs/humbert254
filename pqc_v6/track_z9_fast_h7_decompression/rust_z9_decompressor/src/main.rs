//! Track Z9 — Fast Safe-Rust H_7 Tier-3 Decompressor Benchmark & 6/6 Real-Curve Bit-Exact Verifier.
//!
//! Run on Apple M4 Pro:
//!   RUSTFLAGS="-C target-cpu=native" cargo run --release

#![forbid(unsafe_code)]

mod decompressor;
mod poly64;
mod vectors;
mod wide_fp2;

use std::time::Instant;

use libh7::field::{
    FieldExt2, Fp2Mont, Fp2P130C11, Fp2P192C69, Fp2P194C19, PrimeSpec, SpecP130C11, SpecP192C69,
    SpecP194C19,
};
use libh7::theta_h7::{check_full10, step_h7};

use crate::decompressor::{decompress_3coord, DecompTimings, Z9Table};
use crate::poly64::verify_poly64;
use crate::vectors::{CurveHex, P130_C11_CURVES, P194_C19_CURVES};
use crate::wide_fp2::verify_wide_kernels;

fn hex_to_bytes(h: &str) -> Vec<u8> {
    assert_eq!(h.len() % 2, 0);
    (0..h.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&h[i..i + 2], 16).unwrap())
        .collect()
}

fn load_curve_pt<S: PrimeSpec<N>, const N: usize>(c: &CurveHex) -> [Fp2Mont<S, N>; 8] {
    let mut u = [Fp2Mont::<S, N>::ZERO; 8];
    for i in 0..8 {
        let re = hex_to_bytes(c.coords[i][0]);
        let im = hex_to_bytes(c.coords[i][1]);
        u[i] = Fp2Mont::<S, N>::from_le_bytes(&re, &im);
    }
    assert!(!u[0].is_zero());
    let inv0 = u[0].inv();
    for x in u.iter_mut() {
        *x = x.mul(inv0);
    }
    assert!(check_full10(&u), "Loaded test curve {} failed check_full10!", c.name);
    u
}

fn bench_curve<S: PrimeSpec<N> + Send + Sync, const N: usize>(
    table: &Z9Table,
    name: &str,
    u_true: &[Fp2Mont<S, N>; 8],
    n_threads: usize,
    use_strassen: bool,
    iters: usize,
) -> (usize, DecompTimings) {
    let c3 = [u_true[1], u_true[2], u_true[3]];
    let (pts, _) = decompress_3coord::<S, N>(table, c3, n_threads, use_strassen);
    let tag_pos = pts
        .iter()
        .position(|p| p == u_true)
        .unwrap_or_else(|| panic!("FAILED BIT-EXACT RECOVERY ON {name}!"));

    let mut runs = Vec::with_capacity(iters);
    for _ in 0..iters {
        let (p2, tm) = decompress_3coord::<S, N>(table, c3, n_threads, use_strassen);
        assert_eq!(p2[tag_pos], *u_true);
        runs.push(tm);
    }
    runs.sort_by(|a, b| a.ms_total.partial_cmp(&b.ms_total).unwrap());
    let med = runs[runs.len() / 2].clone();
    (tag_pos, med)
}

fn find_smooth_p192_curve() -> [Fp2P192C69; 8] {
    for seed in 2u64..2000 {
        let t = Fp2P192C69::from_u64_pair(seed * 17 + 3, seed * 31 + 11);
        let t2 = t.sqr();
        let t3 = t2.mul(t);
        let u0 = [Fp2P192C69::ONE, t, t2, t, t2, t3, t2, t];
        for b1 in 2..8 {
            if let Some(u1) = step_h7(&u0, b1, true) {
                for b2 in 0..8 {
                    if let Some(u2) = step_h7(&u1, b2, true) {
                        for b3 in 0..8 {
                            if let Some(mut u3) = step_h7(&u2, b3, true) {
                                if u3.iter().all(|x| !x.is_zero()) && check_full10(&u3) {
                                    let inv0 = u3[0].inv();
                                    for x in u3.iter_mut() {
                                        *x = x.mul(inv0);
                                    }
                                    return u3;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    panic!("Failed to find smooth P192_C69 curve");
}

fn main() {
    println!("===================================================================================================");
    println!("Track Z9 — Fast Safe-Rust H_7 Tier-3 Decompressor (#![forbid(unsafe_code)], 0 external crates)");
    println!("Algebraic Formulation: Exact-Z 133 x 197 ODD cap<=7 (132 I_13 + 1 P_14^(u4^7), ZERO Stage-1!)");
    println!("===================================================================================================\n");

    let t_st = Instant::now();
    verify_wide_kernels::<SpecP130C11, 3>();
    verify_wide_kernels::<SpecP192C69, 3>();
    verify_wide_kernels::<SpecP194C19, 4>();
    verify_poly64::<SpecP130C11, 3>();
    verify_poly64::<SpecP192C69, 3>();
    verify_poly64::<SpecP194C19, 4>();
    println!(
        "[1] Self-tests PASSED (WideFp2Acc + Barrett Karatsuba poly64 on P130_C11, P192_C69, P194_C19) in {:.1} ms",
        t_st.elapsed().as_secs_f64() * 1000.0
    );

    let t_ld = Instant::now();
    let table = Z9Table::load_embedded();
    println!(
        "[2] Loaded embedded Z9 exact-Z table (669.2 KB: 419 fmons, 132 I_13 + 1 P_14 rows) in {:.2} ms\n",
        t_ld.elapsed().as_secs_f64() * 1000.0
    );

    let u192 = find_smooth_p192_curve();

    // Section 3: SINGLE-CORE Blocked LU (2x2 register-tiled)
    println!("[3] SINGLE-CORE (1 thread, 2x2-Tiled Blocked LU) — ALL 6 Real Curves + P192 (median of 7 runs):");
    println!(
        "  {:<22} | {:>5} | {:>9} | {:>5} | {:>6} | {:>6} | {:>6} | {:>6} | {:>6} | {:>8}",
        "Curve", "Exact", "elim_muls", "invs", "build", "elim", "krylov", "roots", "recov", "TOTAL"
    );
    println!("  {}", "-".repeat(104));

    let mut p130_tiled = Vec::new();
    for c in &P130_C11_CURVES {
        let u = load_curve_pt::<SpecP130C11, 3>(c);
        let (tag, tm) = bench_curve::<SpecP130C11, 3>(&table, c.name, &u, 1, false, 7);
        p130_tiled.push(tm.ms_total);
        println!(
            "  {:<22} | {:>2}/{:<2} | {:>9} | {:>5} | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>6.2}ms",
            c.name, tag, tm.n_valid_h7, tm.elim_fp2_muls, tm.elim_fp2_invs,
            tm.ms_build, tm.ms_elim, tm.ms_krylov, tm.ms_roots, tm.ms_recover, tm.ms_total
        );
    }
    let (tag192, tm192_tiled) = bench_curve::<SpecP192C69, 3>(&table, "P192_C69_smooth", &u192, 1, false, 7);
    println!(
        "  {:<22} | {:>2}/{:<2} | {:>9} | {:>5} | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>6.2}ms",
        "P192_C69_smooth", tag192, tm192_tiled.n_valid_h7, tm192_tiled.elim_fp2_muls, tm192_tiled.elim_fp2_invs,
        tm192_tiled.ms_build, tm192_tiled.ms_elim, tm192_tiled.ms_krylov, tm192_tiled.ms_roots, tm192_tiled.ms_recover, tm192_tiled.ms_total
    );
    let mut p194_tiled = Vec::new();
    for c in &P194_C19_CURVES {
        let u = load_curve_pt::<SpecP194C19, 4>(c);
        let (tag, tm) = bench_curve::<SpecP194C19, 4>(&table, c.name, &u, 1, false, 7);
        p194_tiled.push(tm.ms_total);
        println!(
            "  {:<22} | {:>2}/{:<2} | {:>9} | {:>5} | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>6.2}ms",
            c.name, tag, tm.n_valid_h7, tm.elim_fp2_muls, tm.elim_fp2_invs,
            tm.ms_build, tm.ms_elim, tm.ms_krylov, tm.ms_roots, tm.ms_recover, tm.ms_total
        );
    }

    // Section 4: SINGLE-CORE Strassen-LU (2-level Strassen on 64x64x128 Schur complement!)
    println!("\n[4] SINGLE-CORE (1 thread, 2-Level Strassen-LU) — Exact Muls & Timings (median of 7 runs):");
    println!(
        "  {:<22} | {:>5} | {:>9} | {:>5} | {:>6} | {:>6} | {:>6} | {:>6} | {:>6} | {:>8}",
        "Curve", "Exact", "elim_muls", "invs", "build", "elim", "krylov", "roots", "recov", "TOTAL"
    );
    println!("  {}", "-".repeat(104));
    let mut p130_stras = Vec::new();
    for c in &P130_C11_CURVES {
        let u = load_curve_pt::<SpecP130C11, 3>(c);
        let (tag, tm) = bench_curve::<SpecP130C11, 3>(&table, c.name, &u, 1, true, 7);
        p130_stras.push(tm.ms_total);
        println!(
            "  {:<22} | {:>2}/{:<2} | {:>9} | {:>5} | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>6.2}ms",
            c.name, tag, tm.n_valid_h7, tm.elim_fp2_muls, tm.elim_fp2_invs,
            tm.ms_build, tm.ms_elim, tm.ms_krylov, tm.ms_roots, tm.ms_recover, tm.ms_total
        );
    }
    let (tag192_s, tm192_stras) = bench_curve::<SpecP192C69, 3>(&table, "P192_C69_smooth", &u192, 1, true, 7);
    println!(
        "  {:<22} | {:>2}/{:<2} | {:>9} | {:>5} | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>6.2}ms",
        "P192_C69_smooth", tag192_s, tm192_stras.n_valid_h7, tm192_stras.elim_fp2_muls, tm192_stras.elim_fp2_invs,
        tm192_stras.ms_build, tm192_stras.ms_elim, tm192_stras.ms_krylov, tm192_stras.ms_roots, tm192_stras.ms_recover, tm192_stras.ms_total
    );
    let mut p194_stras = Vec::new();
    for c in &P194_C19_CURVES {
        let u = load_curve_pt::<SpecP194C19, 4>(c);
        let (tag, tm) = bench_curve::<SpecP194C19, 4>(&table, c.name, &u, 1, true, 7);
        p194_stras.push(tm.ms_total);
        println!(
            "  {:<22} | {:>2}/{:<2} | {:>9} | {:>5} | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>6.2}ms",
            c.name, tag, tm.n_valid_h7, tm.elim_fp2_muls, tm.elim_fp2_invs,
            tm.ms_build, tm.ms_elim, tm.ms_krylov, tm.ms_roots, tm.ms_recover, tm.ms_total
        );
    }

    // Section 5: MULTI-CORE (4 threads on 2x2-Tiled Blocked LU GEMM)
    println!("\n[5] MULTI-CORE (4 threads, 2x2-Tiled Blocked LU) — End-to-End Timings (median of 7 runs):");
    println!(
        "  {:<22} | {:>5} | {:>6} | {:>6} | {:>6} | {:>6} | {:>6} | {:>8}",
        "Curve", "Exact", "build", "elim", "krylov", "roots", "recov", "TOTAL"
    );
    println!("  {}", "-".repeat(86));
    for c in &P130_C11_CURVES {
        let u = load_curve_pt::<SpecP130C11, 3>(c);
        let (tag, tm) = bench_curve::<SpecP130C11, 3>(&table, c.name, &u, 4, false, 7);
        println!(
            "  {:<22} | {:>2}/{:<2} | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>6.2}ms",
            c.name, tag, tm.n_valid_h7, tm.ms_build, tm.ms_elim, tm.ms_krylov, tm.ms_roots, tm.ms_recover, tm.ms_total
        );
    }
    let (tag192_4, tm192_4c) = bench_curve::<SpecP192C69, 3>(&table, "P192_C69_smooth", &u192, 4, false, 7);
    println!(
        "  {:<22} | {:>2}/{:<2} | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>6.2}ms",
        "P192_C69_smooth", tag192_4, tm192_4c.n_valid_h7, tm192_4c.ms_build, tm192_4c.ms_elim, tm192_4c.ms_krylov, tm192_4c.ms_roots, tm192_4c.ms_recover, tm192_4c.ms_total
    );
    for c in &P194_C19_CURVES {
        let u = load_curve_pt::<SpecP194C19, 4>(c);
        let (tag, tm) = bench_curve::<SpecP194C19, 4>(&table, c.name, &u, 4, false, 7);
        println!(
            "  {:<22} | {:>2}/{:<2} | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>5.2}m | {:>6.2}ms",
            c.name, tag, tm.n_valid_h7, tm.ms_build, tm.ms_elim, tm.ms_krylov, tm.ms_roots, tm.ms_recover, tm.ms_total
        );
    }

    let avg_p130_t = p130_tiled.iter().sum::<f64>() / 3.0;
    let avg_p194_t = p194_tiled.iter().sum::<f64>() / 3.0;
    let avg_p130_s = p130_stras.iter().sum::<f64>() / 3.0;
    let avg_p194_s = p194_stras.iter().sum::<f64>() / 3.0;
    println!("\n===================================================================================================");
    println!("HEADLINE SUMMARY (SINGLE-CORE SAFE RUST, APPLE M4 PRO, 6/6 REAL CURVES 100% BIT-EXACT):");
    println!(
        "  P130_C11 (130b, 3L): Tiled = {:.2} ms | Strassen = {:.2} ms (vs Z7 638 ms arith floor -> {:.1}x speedup!)",
        avg_p130_t, avg_p130_s, 638.0 / avg_p130_t.min(avg_p130_s)
    );
    println!(
        "  P192_C69 (192b, 3L): Tiled = {:.2} ms | Strassen = {:.2} ms (vs Z7 558 ms arith floor -> {:.1}x speedup!)",
        tm192_tiled.ms_total, tm192_stras.ms_total, 558.0 / tm192_tiled.ms_total.min(tm192_stras.ms_total)
    );
    println!(
        "  P194_C19 (194b, 4L): Tiled = {:.2} ms | Strassen = {:.2} ms (vs Z7 885 ms arith floor -> {:.1}x speedup!)",
        avg_p194_t, avg_p194_s, 885.0 / avg_p194_t.min(avg_p194_s)
    );
    println!("===================================================================================================");
    let _ = (Fp2P130C11::ZERO, Fp2P194C19::ZERO);
}
