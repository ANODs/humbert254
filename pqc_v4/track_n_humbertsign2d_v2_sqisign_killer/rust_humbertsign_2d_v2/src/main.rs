mod field_trait;
mod fp136_c115;
mod h5_jac_weil;
mod kani4d_verifier;
mod o5_signer_core;
mod shake256;
mod t2_ferrari;
mod vectors_2d_v2;

use std::time::Instant;
use crate::field_trait::FieldExt2;
use crate::fp136_c115::Fp136_2;
use crate::h5_jac_weil::{build_canonical_o5_basis, CanonicalParams};
use crate::kani4d_verifier::verify_humbertsign_2d_v2;
use crate::o5_signer_core::run_native_rust_signer_core_bench;
use crate::vectors_2d_v2::{
    load_p136_2d_v2_vectors, BENCH_DEN_J, BENCH_DEN_OCH, BENCH_H_J, BENCH_H_OCH, BENCH_NORM_J,
    P136_DEC,
};

fn main() {
    println!("==============================================================================================");
    println!("TRACK N: ZERO-DEPENDENCY NATIVE RUST 136-BIT DUAL-CHALLENGE `HumbertSign-2D v2`");
    println!("  Prime: P136_C115 = 115*2^129 - 1 | v_2 = 129 | Grover = 2^66.26 | L_ch = 64 | ZERO fs_xor_pad");
    println!("  Wire:  pk = 68 B | sig = 139 B | TOTAL pk + sig = 207 B  <  SQIsign-NIST-R2 (213 B)!!");
    println!("==============================================================================================");

    let params = CanonicalParams::for_p136_c115();
    let vecs = load_p136_2d_v2_vectors();

    // Precompute cached X_pk basis ONCE (same pk across all 5 signatures; e_ver = 71)
    let t_pk0 = Instant::now();
    let cached_pk_basis = build_canonical_o5_basis(vecs[0].pk_a, vecs[0].pk_b, 71, &params)
        .expect("Failed to precompute pk basis!");
    let pk_cache_ms = t_pk0.elapsed().as_secs_f64() * 1e3;
    println!("\n[0] One-time X_pk Canonical O_5-Basis Precomputation: {:.2} ms (reused in Warm Verify)", pk_cache_ms);

    // ------------------------------------------------------------------------
    // 1. BIT-EXACT VERIFICATION OF ALL 5 REAL 136-BIT DUAL-CHALLENGE SIGNATURES
    //    + 25/25 TARGETED FORGERIES REJECTED
    // ------------------------------------------------------------------------
    println!("\n[1] Verifying {}/{} Exported Real 136-Bit Zero-fs_xor_pad Dual-Challenge Signatures:", vecs.len(), vecs.len());
    let mut ver_pass = 0usize;
    let mut forg_rej = 0usize;
    let mut forg_tot = 0usize;

    let mut cold_totals = Vec::new();
    let mut cold_bas = Vec::new();
    let mut cold_k4 = Vec::new();
    let mut cold_cl = Vec::new();
    let mut cold_ch = Vec::new();

    let mut warm_totals = Vec::new();
    let mut warm_bas = Vec::new();

    for v in &vecs {
        let vt = verify_humbertsign_2d_v2(v.pk_a, v.pk_b, &v.msg, &v.sig, 64, &params, None)
            .expect("REAL 136-BIT DUAL-CHALLENGE SIGNATURE FAILED RUST COLD VERIFY!");
        assert_eq!(vt.ch_ab.0, v.expected_ch_a, "ch_a mismatch Python <-> Rust!");
        assert_eq!(vt.ch_ab.1, v.expected_ch_b, "ch_b mismatch Python <-> Rust!");
        assert_eq!(vt.com_ab.0, v.expected_com_a, "com_a mismatch Python <-> Rust!");
        assert_eq!(vt.com_ab.1, v.expected_com_b, "com_b mismatch Python <-> Rust!");
        assert_eq!(vt.n_vanish, 36);

        let pk_cache_opt = if vt.e_ver == 71 { Some(&cached_pk_basis) } else { None };
        let vtw = verify_humbertsign_2d_v2(v.pk_a, v.pk_b, &v.msg, &v.sig, 64, &params, pk_cache_opt)
            .expect("REAL 136-BIT DUAL-CHALLENGE SIGNATURE FAILED RUST WARM VERIFY!");
        assert_eq!(vtw.ch_ab, vt.ch_ab);
        assert_eq!(vtw.com_ab, vt.com_ab);
        ver_pass += 1;

        // 5-run median Cold Verify
        let mut tc_tot = Vec::new();
        let mut tc_bas = Vec::new();
        let mut tc_k4 = Vec::new();
        let mut tc_cl = Vec::new();
        let mut tc_ch = Vec::new();
        for _ in 0..5 {
            let r = verify_humbertsign_2d_v2(v.pk_a, v.pk_b, &v.msg, &v.sig, 64, &params, None).unwrap();
            tc_tot.push(r.total_us / 1000.0);
            tc_bas.push(r.basis_us / 1000.0);
            tc_k4.push(r.kani4d_us / 1000.0);
            tc_cl.push(r.clebsch_us / 1000.0);
            tc_ch.push(r.ch_dual_fwd_us / 1000.0);
        }
        tc_tot.sort_by(|a, b| a.partial_cmp(b).unwrap());
        tc_bas.sort_by(|a, b| a.partial_cmp(b).unwrap());
        tc_k4.sort_by(|a, b| a.partial_cmp(b).unwrap());
        tc_cl.sort_by(|a, b| a.partial_cmp(b).unwrap());
        tc_ch.sort_by(|a, b| a.partial_cmp(b).unwrap());

        // 5-run median Warm (cached-pk) Verify
        let mut tw_tot = Vec::new();
        let mut tw_bas = Vec::new();
        for _ in 0..5 {
            let r = verify_humbertsign_2d_v2(v.pk_a, v.pk_b, &v.msg, &v.sig, 64, &params, pk_cache_opt).unwrap();
            tw_tot.push(r.total_us / 1000.0);
            tw_bas.push(r.basis_us / 1000.0);
        }
        tw_tot.sort_by(|a, b| a.partial_cmp(b).unwrap());
        tw_bas.sort_by(|a, b| a.partial_cmp(b).unwrap());

        cold_totals.push(tc_tot[2]);
        cold_bas.push(tc_bas[2]);
        cold_k4.push(tc_k4[2]);
        cold_cl.push(tc_cl[2]);
        cold_ch.push(tc_ch[2]);
        warm_totals.push(tw_tot[2]);
        warm_bas.push(tw_bas[2]);

        // 5 targeted forgery attacks per signature (25/25 total!)
        let mut f_msg = v.msg.clone();
        f_msg.push(b'!');
        let mut f_auxp = v.sig.clone();
        f_auxp.auxp_a = f_auxp.auxp_a.add(Fp136_2::ONE);
        let mut f_m = v.sig.clone();
        f_m.m_compressed[0] ^= 1;
        let mut f_dc = v.sig.clone();
        f_dc.dual_ch[0] ^= 1;
        let f_pk_a = v.pk_a.add(Fp136_2::ONE);

        let attacks: [(&str, _, _, &[u8], &_); 5] = [
            ("msg_flip", v.pk_a, v.pk_b, &f_msg, &v.sig),
            ("auxp_tamper", v.pk_a, v.pk_b, &v.msg, &f_auxp),
            ("M_bit_flip", v.pk_a, v.pk_b, &v.msg, &f_m),
            ("dual_ch_flip", v.pk_a, v.pk_b, &v.msg, &f_dc),
            ("wrong_pk", f_pk_a, v.pk_b, &v.msg, &v.sig),
        ];
        let mut local_rej = 0usize;
        for (name, pa, pb, m, s) in attacks {
            forg_tot += 1;
            let res = verify_humbertsign_2d_v2(pa, pb, m, s, 64, &params, None);
            assert!(res.is_err(), "FORGERY {} ACCEPTED on Sig #{}!", name, v.sig_idx);
            local_rej += 1;
            forg_rej += 1;
        }

        println!(
            "  Sig #{}: PASS (e_ver={}, piv={}, pk={}B, sig={}B, tot={}B) | COLD={:.2} ms (bas={:.2}, 4D-Kani={:.2}, cl={:.3}, dual+fwd={:.2}) | WARM={:.2} ms (bas={:.2}) | Forg {}/5 REJECT",
            v.sig_idx, vt.e_ver, vt.piv, v.pk_bytes, v.sig_bytes, v.pk_bytes + v.sig_bytes,
            tc_tot[2], tc_bas[2], tc_k4[2], tc_cl[2], tc_ch[2],
            tw_tot[2], tw_bas[2], local_rej
        );
    }

    let n = vecs.len() as f64;
    let avg_cold = cold_totals.iter().sum::<f64>() / n;
    let avg_cold_bas = cold_bas.iter().sum::<f64>() / n;
    let avg_k4 = cold_k4.iter().sum::<f64>() / n;
    let avg_cl = cold_cl.iter().sum::<f64>() / n;
    let avg_ch = cold_ch.iter().sum::<f64>() / n;
    let avg_warm = warm_totals.iter().sum::<f64>() / n;
    let avg_warm_bas = warm_bas.iter().sum::<f64>() / n;

    println!(
        "\n  >>> VERIFIER SUMMARY: {}/{} BIT-EXACT PASS | {}/{} FORGERIES REJECTED <<<",
        ver_pass, vecs.len(), forg_rej, forg_tot
    );
    println!(
        "  >>> COLD VERIFY MEAN MEDIAN: {:.2} ms (basis={:.2}, 4D-Kani={:.2}, clebsch={:.3}, dual+fwd={:.2} ms) <<<",
        avg_cold, avg_cold_bas, avg_k4, avg_cl, avg_ch
    );
    println!(
        "  >>> WARM (CACHED-PK) VERIFY MEAN MEDIAN: {:.2} ms (basis={:.2}, 4D-Kani={:.2}, clebsch={:.3}, dual+fwd={:.2} ms) <<<",
        avg_warm, avg_warm_bas, avg_k4, avg_cl, avg_ch
    );

    // ------------------------------------------------------------------------
    // 2. NATIVE RUST SIGNER CORE BENCHMARK (KNUTH-D 8D LLL + REAL P136_C115 IDEALS!)
    // ------------------------------------------------------------------------
    println!("\n[2] Native Rust Signer Core Benchmark (Zero External Crates, Real 136-Bit P136_C115 Ideals):");
    let sb = run_native_rust_signer_core_bench(
        P136_DEC,
        &BENCH_H_J,
        BENCH_DEN_J,
        BENCH_NORM_J,
        &BENCH_H_OCH,
        BENCH_DEN_OCH,
    );
    let lll_ms = sb.lll_short_resp_us / 1000.0;
    let iaux_ms = sb.i_aux_build_us / 1000.0;
    let corn_ms = sb.cornacchia_o5i_us / 1000.0;
    let k129_ms = sb.kani4d_148_step_us / 1000.0;

    // Dual-Challenge v2 Signer Pipeline (ZERO Qlapoti on H_ch!):
    //   - Commit 129-step 4D-Kani (1x) + 64-step ch walk + I2I
    //   - 8D LLL on J = bar(H_ch)*I_sk (1x) + 8D LLL on H_ch for alpha1_ch (1x)
    //   - I'_aux construction (1x) + Brahmagupta-Qlapoti Cornacchia core
    //   - 2x 129-step 4D-Kani (push 7 pts for X_pk and X'_aux)
    //   - 1x canonical basis on X'_aux (X_pk basis cached!) + 1x 71-step F_ver check
    let full_sign_sum_ms = 2.0 * lll_ms + iaux_ms + 2.0 * corn_ms + 3.0 * k129_ms + avg_warm;

    println!(
        "  (a) Knuth-D 8D Integer LLL + short q_resp + prime q_aux (e=71):  {:7.2} ms  (q_resp~{:.1}b, q_aux_rat={}b, {} cands)",
        lll_ms, sb.q_resp_bits, sb.q_aux_rat_bits, sb.n_cands
    );
    println!(
        "  (b) Left O_ch-ideal I'_aux Construction (Tonelli-Shanks + HNF):  {:7.2} ms",
        iaux_ms
    );
    println!(
        "  (c) O_5[i]-Cornacchia Solver (136-bit prime-norm z = x^2 + y^2): {:7.2} ms",
        corn_ms
    );
    println!(
        "  (d) 129-Step 4D-Kani Balanced-Tree Theta Kernel (push 7 pts):    {:7.2} ms  (2x = {:.2} ms)",
        k129_ms, 2.0 * k129_ms
    );
    println!(
        "  (e) Warm Verify / Basis + 71-Step F_ver + Dual-Ch Ferrari:       {:7.2} ms",
        avg_warm
    );
    println!(
        "  >>> MEASURED NATIVE RUST SIGN PIPELINE CORE SUM (2*LLL + I'_aux + 2*Corn + 3*Kani129 + WarmVer): ~{:.2} ms <<<",
        full_sign_sum_ms
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fp136_c115::Fp136;
    use crate::kani4d_verifier::hadamard_16;
    use std::hint::black_box;

    #[test]
    fn microbench_field_ops() {
        let mut a = Fp136::from_raw([0x1234_5678_9abc_def1, 0xfedc_ba98_7654_3211, 0x7a]);
        let b = Fp136::from_raw([0x0fed_cba9_8765_4321, 0x1122_3344_5566_7789, 0xb3]);

        let n = 2_000_000usize;
        let t0 = Instant::now();
        for _ in 0..n {
            a = black_box(a).mul(black_box(b));
        }
        let fp_mul_ns = t0.elapsed().as_secs_f64() * 1e9 / (n as f64);
        black_box(a);

        let mut a = Fp136::from_raw([0x1234_5678_9abc_def1, 0xfedc_ba98_7654_3211, 0x7a]);
        let t0 = Instant::now();
        for _ in 0..n {
            a = black_box(a).sqr();
        }
        let fp_sqr_ns = t0.elapsed().as_secs_f64() * 1e9 / (n as f64);
        black_box(a);

        let mut x = Fp136_2::new_raw(
            [0x1234_5678_9abc_def1, 0xfedc_ba98_7654_3211, 0x7a],
            [0x5566_7788_99aa_bbcc, 0x3344_5566_7788_99aa, 0x41],
        );
        let y = Fp136_2::new_raw(
            [0x0fed_cba9_8765_4321, 0x1122_3344_5566_7789, 0xb3],
            [0xaabb_ccdd_eeff_0011, 0x8899_aabb_ccdd_eeff, 0xc2],
        );

        let t0 = Instant::now();
        for _ in 0..n {
            x = black_box(x).mul(black_box(y));
        }
        let fp2_mul_ns = t0.elapsed().as_secs_f64() * 1e9 / (n as f64);
        black_box(x);

        let t0 = Instant::now();
        for _ in 0..n {
            x = black_box(x).sqr();
        }
        let fp2_sqr_ns = t0.elapsed().as_secs_f64() * 1e9 / (n as f64);
        black_box(x);

        let n_inv = 200_000usize;
        let t0 = Instant::now();
        for _ in 0..n_inv {
            x = black_box(x).inv();
        }
        let fp2_inv_ns = t0.elapsed().as_secs_f64() * 1e9 / (n_inv as f64);
        black_box(x);

        let n_sq = 100_000usize;
        let mut sq_in = x.sqr();
        let t0 = Instant::now();
        for _ in 0..n_sq {
            sq_in = black_box(sq_in).sqrt().unwrap();
            sq_in = sq_in.sqr();
        }
        let fp2_sqrt_ns = t0.elapsed().as_secs_f64() * 1e9 / (n_sq as f64) - fp2_sqr_ns;
        black_box(sq_in);

        let mut sq4_in = [x.sqr(), y.sqr(), x.add(y).sqr(), x.sub(y).sqr()];
        let t0 = Instant::now();
        for _ in 0..n_sq {
            let r = Fp136_2::sqrt_batch_4(black_box(sq4_in)).unwrap();
            sq4_in = [r[0].sqr(), r[1].sqr(), r[2].sqr(), r[3].sqr()];
        }
        let fp2_sqrt4_ns = t0.elapsed().as_secs_f64() * 1e9 / (n_sq as f64) - 4.0 * fp2_sqr_ns;
        black_box(sq4_in);

        let n_cb = 50_000usize;
        let cb_in = x.sqr().mul(x);
        let t0 = Instant::now();
        let mut cb_acc = Fp136_2::ZERO;
        for _ in 0..n_cb {
            cb_acc = cb_acc.add(black_box(cb_in).cbrt().unwrap());
        }
        let fp2_cbrt_ns = t0.elapsed().as_secs_f64() * 1e9 / (n_cb as f64);
        black_box(cb_acc);

        let mut th = [x; 16];
        for i in 0..16 {
            th[i] = x.mul_i64((i + 1) as i64).add(y);
        }
        let n_wht = 500_000usize;
        let t0 = Instant::now();
        for _ in 0..n_wht {
            th = hadamard_16(black_box(th));
        }
        let wht16_ns = t0.elapsed().as_secs_f64() * 1e9 / (n_wht as f64);
        black_box(th);

        let t0 = Instant::now();
        let mut mi = x;
        for _ in 0..n {
            mi = black_box(mi).mul_i64(black_box(17280));
        }
        let fp2_muli64_ns = t0.elapsed().as_secs_f64() * 1e9 / (n as f64);
        black_box(mi);

        println!("=== FIELD MICROBENCHMARKS (Apple M4 Pro) ===");
        println!("  Fp136::mul:        {:6.2} ns", fp_mul_ns);
        println!("  Fp136::sqr:        {:6.2} ns", fp_sqr_ns);
        println!("  Fp136_2::mul:      {:6.2} ns", fp2_mul_ns);
        println!("  Fp136_2::sqr:      {:6.2} ns", fp2_sqr_ns);
        println!("  Fp136_2::mul_i64:  {:6.2} ns", fp2_muli64_ns);
        println!("  Fp136_2::inv:      {:6.2} ns", fp2_inv_ns);
        println!("  Fp136_2::sqrt:     {:6.2} ns", fp2_sqrt_ns);
        println!("  Fp136_2::sqrt_4:   {:6.2} ns ({:.2} ns/ea)", fp2_sqrt4_ns, fp2_sqrt4_ns / 4.0);
        println!("  Fp136_2::cbrt:     {:6.2} ns", fp2_cbrt_ns);
        println!("  hadamard_16:       {:6.2} ns", wht16_ns);
    }

    #[test]
    fn profile_hotspots() {
        use crate::h5_jac_weil::{build_h5_theta_and_l_cf2th, dlog_2pow_fp2, H5Jac};
        use crate::o5_signer_core::{exact_integer_lll_8d, o0_to_2x, q_gram_entry_2x, BI, Vec8};
        let params = CanonicalParams::for_p136_c115();
        let vecs = load_p136_2d_v2_vectors();
        let v = &vecs[1];

        let t0 = Instant::now();
        let jac = H5Jac::new(v.pk_a, v.pk_b, None, None).unwrap();
        let t_jac_new = t0.elapsed().as_secs_f64() * 1e3;

        let t0 = Instant::now();
        let _th = build_h5_theta_and_l_cf2th(v.pk_a, v.pk_b, jac.roots6).unwrap();
        let t_theta_l = t0.elapsed().as_secs_f64() * 1e3;

        let mut zeta_k = params.zeta_f;
        for _ in 0..(129 - 72) { zeta_k = zeta_k.sqr(); }
        let target = crate::h5_jac_weil::fp2_pow_u64(zeta_k, 0x1234_5678_9abc_def1);
        let t0 = Instant::now();
        let dl = dlog_2pow_fp2(zeta_k, target, 72).unwrap();
        let t_dlog = t0.elapsed().as_secs_f64() * 1e3;
        black_box(dl);

        let t0 = Instant::now();
        let bpk = build_canonical_o5_basis(v.pk_a, v.pk_b, 71, &params).unwrap();
        let t_basis = t0.elapsed().as_secs_f64() * 1e3;

        let t0 = Instant::now();
        let w = bpk.jac.weil_p_with_q_and_phiq(&bpk.basis4[0], &bpk.basis4[2], &bpk.basis4[3], 72).unwrap();
        let t_weil = t0.elapsed().as_secs_f64() * 1e3;
        black_box(w);

        let t0 = Instant::now();
        let lut = bpk.jac.build_lut_4(&bpk.basis4);
        let t_lut = t0.elapsed().as_secs_f64() * 1e3;
        let t0 = Instant::now();
        let k0 = bpk.jac.multi_mul_4_lut([0x1234_5678_9abc_def1, 0x2345_6789_abcd_ef12, 0x3456_789a_bcde_f123, 0x4567_89ab_cdef_1234], &lut);
        let t_msm4 = t0.elapsed().as_secs_f64() * 1e3;
        black_box(k0);

        println!("=== BASIS & VERIFY HOTSPOTS ===");
        println!("  H5Jac::new (deg-6 CZ):       {:6.3} ms", t_jac_new);
        println!("  build_h5_theta_and_l_cf2th:  {:6.3} ms", t_theta_l);
        println!("  dlog_2pow_fp2 (1x, k=72):    {:6.3} ms (2x = {:.3} ms)", t_dlog, 2.0 * t_dlog);
        println!("  weil_p_with_q_and_phiq:      {:6.3} ms", t_weil);
        println!("  build_canonical_o5_basis:    {:6.3} ms", t_basis);
        println!("  build_lut_4:                 {:6.3} ms", t_lut);
        println!("  multi_mul_4_lut (1x):        {:6.3} ms (2x = {:.3} ms)", t_msm4, 2.0 * t_msm4);

        // Signer LLL breakdown
        let p = BI::from_dec_str(P136_DEC);
        let h_j: [Vec8; 8] = std::array::from_fn(|r| std::array::from_fn(|c| BI::from_dec_str(BENCH_H_J[r][c])));
        let vecs_j: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&h_j[i]));
        let mut g: [[BI; 8]; 8] = std::array::from_fn(|_| std::array::from_fn(|_| BI::zero()));
        for i in 0..8 {
            for j in i..8 {
                let e = q_gram_entry_2x(&vecs_j[i], &vecs_j[j], &p);
                g[i][j] = e.clone();
                g[j][i] = e;
            }
        }
        let t0 = Instant::now();
        let red = exact_integer_lll_8d(vecs_j, g);
        let t_lll_only = t0.elapsed().as_secs_f64() * 1e3;
        black_box(red);
        println!("=== SIGNER HOTSPOTS ===");
        println!("  exact_integer_lll_8d ONLY:   {:6.3} ms", t_lll_only);
    }

    #[test]
    fn self_check_p136_mont_and_lazy_wht16_vs_reference_bigint() {
        use crate::fp136_c115::{Fp136, P};
        use crate::kani4d_verifier::{hadamard_16, hadamard_16_lazy};
        use crate::o5_signer_core::BI;

        let bi_from_limbs = |l: [u64; 3]| -> BI {
            let mut acc = BI::from_u64(l[2]).shl(128);
            acc = acc.add(&BI::from_u64(l[1]).shl(64));
            acc.add(&BI::from_u64(l[0]))
        };
        let bi_to_limbs = |x: &BI| -> [u64; 3] {
            let s = x.d.as_slice();
            [
                if !s.is_empty() { s[0] } else { 0 },
                if s.len() > 1 { s[1] } else { 0 },
                if s.len() > 2 { s[2] } else { 0 },
            ]
        };
        let p_bi = bi_from_limbs(P);
        assert_eq!(p_bi, BI::from_dec_str(P136_DEC));

        // Edge cases + 100 deterministic pseudo-random elements in [0, P)
        let mut elems: Vec<[u64; 3]> = vec![
            [0, 0, 0],
            [1, 0, 0],
            [2, 0, 0],
            [u64::MAX, 0, 0],
            [0, 1, 0],
            [u64::MAX, u64::MAX, 0],
            [0, 0, 1],
            [0, 0, 0xe5],
            [u64::MAX - 1, u64::MAX, 0xe5], // P - 1
            [u64::MAX - 2, u64::MAX, 0xe5], // P - 2
            [0, 0, 0xe4],
        ];
        let mut st: u64 = 0xD1B5_4A32_D192_ED03;
        let mut nxt = || -> u64 {
            st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            st ^ (st >> 29)
        };
        for _ in 0..100 {
            let mut l = [nxt(), nxt(), nxt() % 230];
            if l == P { l[0] -= 1; }
            elems.push(l);
        }

        // 1. Verify Fp136 mul (asm & portable), sqr (asm & portable), add, sub, neg, mul_i64, inv vs BI!
        for i in 0..elems.len() {
            let a_l = elems[i];
            let b_l = elems[(i * 7 + 3) % elems.len()];
            let a_bi = bi_from_limbs(a_l);
            let b_bi = bi_from_limbs(b_l);
            let a_fp = Fp136::from_raw(a_l);
            let b_fp = Fp136::from_raw(b_l);
            assert_eq!(a_fp.to_canonical(), a_l, "roundtrip failed on {:?}", a_l);

            let prod_ref = bi_to_limbs(&a_bi.mul(&b_bi).rem_pos(&p_bi));
            assert_eq!(a_fp.mul(b_fp).to_canonical(), prod_ref, "Fp136::mul mismatch");

            let sqr_ref = bi_to_limbs(&a_bi.sqr().rem_pos(&p_bi));
            assert_eq!(a_fp.sqr().to_canonical(), sqr_ref, "Fp136::sqr mismatch");

            let add_ref = bi_to_limbs(&a_bi.add(&b_bi).rem_pos(&p_bi));
            assert_eq!(a_fp.add(b_fp).to_canonical(), add_ref, "Fp136::add mismatch");

            let sub_ref = bi_to_limbs(&a_bi.sub(&b_bi).rem_pos(&p_bi));
            assert_eq!(a_fp.sub(b_fp).to_canonical(), sub_ref, "Fp136::sub mismatch");

            let neg_ref = bi_to_limbs(&a_bi.neg().rem_pos(&p_bi));
            assert_eq!(a_fp.neg().to_canonical(), neg_ref, "Fp136::neg mismatch");

            for &k in &[0i64, 1, -1, 2, -2, 4, -4, 5, -60, 17280, -1153280, 12_800_000, (1i64 << 56) + 7] {
                let mk_ref = bi_to_limbs(&a_bi.mul(&BI::from_i64(k)).rem_pos(&p_bi));
                assert_eq!(a_fp.mul_i64(k).to_canonical(), mk_ref, "Fp136::mul_i64({}) mismatch", k);
            }
            if !a_fp.is_zero() {
                assert_eq!(a_fp.mul(a_fp.inv()), Fp136::ONE, "Fp136::inv mismatch");
            }
        }

        // 2. Verify Fp136_2 lazy-Karatsuba mul, sqr, inv, sqrt, sqrt_batch_2, sqrt_batch_4, cbrt vs reference!
        for i in 0..40 {
            let x = Fp136_2::new_raw(elems[i], elems[(i + 1) % elems.len()]);
            let y = Fp136_2::new_raw(elems[(i + 2) % elems.len()], elems[(i + 3) % elems.len()]);
            // Schoolbook F_{p^2} reference
            let ref_c0 = x.c0.mul(y.c0).sub(x.c1.mul(y.c1));
            let ref_c1 = x.c0.mul(y.c1).add(x.c1.mul(y.c0));
            assert_eq!(x.mul(y), Fp136_2 { c0: ref_c0, c1: ref_c1 }, "Fp136_2::mul mismatch");

            let sq_ref_c0 = x.c0.sqr().sub(x.c1.sqr());
            let sq_ref_c1 = x.c0.mul(x.c1).double();
            assert_eq!(x.sqr(), Fp136_2 { c0: sq_ref_c0, c1: sq_ref_c1 }, "Fp136_2::sqr mismatch");

            if !x.is_zero() {
                assert_eq!(x.mul(x.inv()), Fp136_2::ONE, "Fp136_2::inv mismatch");
            }
            let x2 = x.sqr();
            let s = x2.sqrt().expect("sqrt of square must exist");
            assert_eq!(s.sqr(), x2, "Fp136_2::sqrt mismatch");
            let x3 = x2.mul(x);
            let cb = x3.cbrt().expect("cbrt of cube must exist");
            assert_eq!(cb.sqr().mul(cb), x3, "Fp136_2::cbrt mismatch");
        }
        // Batch sqrt_2 and sqrt_4
        let sq4_src = [
            Fp136_2::new_raw(elems[12], elems[13]).sqr(),
            Fp136_2::new_raw(elems[14], elems[15]).sqr(),
            Fp136_2::new_raw(elems[16], elems[17]).sqr(),
            Fp136_2::new_raw(elems[18], elems[19]).sqr(),
        ];
        let sq4_out = Fp136_2::sqrt_batch_4(sq4_src).unwrap();
        for k in 0..4 {
            assert_eq!(sq4_out[k].sqr(), sq4_src[k], "sqrt_batch_4[{}] mismatch", k);
        }
        let sq2_out = Fp136_2::sqrt_batch_2([sq4_src[0], sq4_src[1]]).unwrap();
        assert_eq!(sq2_out[0].sqr(), sq4_src[0]);
        assert_eq!(sq2_out[1].sqr(), sq4_src[1]);

        // 3. Verify Lazy WHT-16 (`hadamard_16_lazy` -> `reduce_lazy`, `sqr_lazy`, `mul_lazy_canon`)
        //    against reference canonical WHT-16 on adversarial max-limb (P-1) and random inputs!
        let ref_wht16 = |mut v: [Fp136_2; 16]| -> [Fp136_2; 16] {
            let mut step = 1usize;
            while step < 16 {
                let mut i = 0;
                while i < 16 {
                    for j in i..(i + step) {
                        let u = v[j];
                        let w = v[j + step];
                        v[j] = u.add(w);
                        v[j + step] = u.sub(w);
                    }
                    i += step * 2;
                }
                step <<= 1;
            }
            v
        };
        let p_m1 = Fp136_2::new_raw([u64::MAX - 1, u64::MAX, 0xe5], [u64::MAX - 1, u64::MAX, 0xe5]);
        let mut test_vecs: Vec<[Fp136_2; 16]> = vec![
            [p_m1; 16],
            std::array::from_fn(|i| if i % 2 == 0 { p_m1 } else { Fp136_2::ZERO }),
            std::array::from_fn(|i| if i % 2 == 0 { Fp136_2::ZERO } else { p_m1 }),
            [Fp136_2::ONE; 16],
        ];
        for t in 0..50 {
            test_vecs.push(std::array::from_fn(|i| {
                Fp136_2::new_raw(elems[(t * 17 + i) % elems.len()], elems[(t * 13 + i + 5) % elems.len()])
            }));
        }
        for (tv_idx, v) in test_vecs.iter().enumerate() {
            let canon_ref = ref_wht16(*v);
            let canon_fast = hadamard_16(*v);
            assert_eq!(canon_fast, canon_ref, "hadamard_16 mismatch on vec #{}", tv_idx);
            let lazy = hadamard_16_lazy(*v);
            for i in 0..16 {
                assert_eq!(lazy[i].reduce_lazy(), canon_ref[i], "reduce_lazy mismatch");
                assert_eq!(lazy[i].sqr_lazy(), canon_ref[i].sqr(), "sqr_lazy mismatch");
                let rhs = v[(i + 5) % 16];
                assert_eq!(lazy[i].mul_lazy_canon(rhs), canon_ref[i].mul(rhs), "mul_lazy_canon mismatch");
            }
        }
    }
}
