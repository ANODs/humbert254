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
