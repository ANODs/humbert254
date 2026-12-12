mod field_trait;
mod fp151_c5;
mod h5_jac_weil;
mod kani4d_verifier;
mod o5_signer_core;
mod shake256;
mod t2_ferrari;
mod vectors_2d_p151;

use crate::field_trait::FieldExt2;
use crate::h5_jac_weil::CanonicalParams;
use crate::kani4d_verifier::verify_humbertsign_2d;
use crate::o5_signer_core::run_native_rust_signer_core_bench;
use crate::vectors_2d_p151::{
    load_p151_2d_vectors, BENCH_DEN_J, BENCH_DEN_OPK, BENCH_H_J, BENCH_H_OPK, BENCH_NORM_J,
    P151_DEC,
};

fn main() {
    println!("==========================================================================================");
    println!("TRACK K: ZERO-DEPENDENCY NATIVE RUST 151-BIT `HumbertSign-2D` VERIFIER & SIGNER CORE");
    println!("  Prime: P151_C5 = 5*2^148 - 1 | v_2 = 148 | L_ch = 64 (2^128 FS) | ZERO fs_xor_pad");
    println!("==========================================================================================");

    let params = CanonicalParams::for_p151_c5();
    let vecs = load_p151_2d_vectors();

    // ------------------------------------------------------------------------
    // 1. BIT-EXACT VERIFICATION OF ALL 5 REAL 151-BIT SIGNATURES + 25/25 FORGERIES
    // ------------------------------------------------------------------------
    println!("\n[1] Verifying {}/{} Exported Real 151-Bit Zero-fs_xor_pad HumbertSign-2D Signatures:", vecs.len(), vecs.len());
    let mut ver_pass = 0usize;
    let mut forg_rej = 0usize;
    let mut forg_tot = 0usize;
    let mut med_totals_ms = Vec::new();
    let mut med_ch_ms = Vec::new();
    let mut med_bas_ms = Vec::new();
    let mut med_k4_ms = Vec::new();
    let mut med_ig_ms = Vec::new();

    for v in &vecs {
        let vt = verify_humbertsign_2d(v.pk_a, v.pk_b, &v.msg, &v.sig, 64, &params)
            .expect("REAL 151-BIT SIGNATURE FAILED RUST VERIFY!");
        assert_eq!(vt.ch_ab.0, v.expected_ch_a, "ch_a mismatch Python <-> Rust!");
        assert_eq!(vt.ch_ab.1, v.expected_ch_b, "ch_b mismatch Python <-> Rust!");
        assert_eq!(vt.n_vanish, 36);
        ver_pass += 1;

        // Benchmark 5 runs per signature for clean single-core median latency!
        let mut t_tot = Vec::new();
        let mut t_ch = Vec::new();
        let mut t_bas = Vec::new();
        let mut t_k4 = Vec::new();
        let mut t_ig = Vec::new();
        for _ in 0..5 {
            let r = verify_humbertsign_2d(v.pk_a, v.pk_b, &v.msg, &v.sig, 64, &params).unwrap();
            t_tot.push(r.total_us / 1000.0);
            t_ch.push(r.ch_walk_us / 1000.0);
            t_bas.push(r.basis_us / 1000.0);
            t_k4.push(r.kani4d_us / 1000.0);
            t_ig.push(r.igusa_us / 1000.0);
        }
        t_tot.sort_by(|a, b| a.partial_cmp(b).unwrap());
        t_ch.sort_by(|a, b| a.partial_cmp(b).unwrap());
        t_bas.sort_by(|a, b| a.partial_cmp(b).unwrap());
        t_k4.sort_by(|a, b| a.partial_cmp(b).unwrap());
        t_ig.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let mt = t_tot[2];
        let mc = t_ch[2];
        let mb = t_bas[2];
        let mk = t_k4[2];
        let mi = t_ig[2];
        med_totals_ms.push(mt);
        med_ch_ms.push(mc);
        med_bas_ms.push(mb);
        med_k4_ms.push(mk);
        med_ig_ms.push(mi);

        // 5 targeted forgery attacks per signature (25/25 total!)
        let mut f_msg = v.msg.clone();
        f_msg.push(b'!');
        let mut f_aux = v.sig.clone();
        f_aux.aux_a = f_aux.aux_a.add(crate::fp151_c5::Fp151C5_2::ONE);
        let mut f_m = v.sig.clone();
        f_m.m_compressed[0] ^= 1;
        let f_pk_a = v.pk_a.add(crate::fp151_c5::Fp151C5_2::ONE);
        let mut f_com = v.sig.clone();
        f_com.com_a = f_com.com_a.add(crate::fp151_c5::Fp151C5_2::ONE);

        let attacks: [(&str, _, _, &[u8], &_); 5] = [
            ("msg_flip", v.pk_a, v.pk_b, &f_msg, &v.sig),
            ("aux_tamper", v.pk_a, v.pk_b, &v.msg, &f_aux),
            ("M_bit_flip", v.pk_a, v.pk_b, &v.msg, &f_m),
            ("wrong_pk", f_pk_a, v.pk_b, &v.msg, &v.sig),
            ("com_tamper", v.pk_a, v.pk_b, &v.msg, &f_com),
        ];
        let mut local_rej = 0usize;
        for (name, pa, pb, m, s) in attacks {
            forg_tot += 1;
            let res = verify_humbertsign_2d(pa, pb, m, s, 64, &params);
            assert!(res.is_err(), "FORGERY {} ACCEPTED on Sig #{}!", name, v.sig_idx);
            local_rej += 1;
            forg_rej += 1;
        }

        println!(
            "  Sig #{}: PASS (bit-exact ch_ab, n_vanish=36, e_ver={}, piv={}, pk={}B, sig={}B) | \
             median Verify = {:.2} ms (ch={:.2}, basis={:.2}, 4D-Kani={:.2}, igusa={:.3} ms) | Forgeries {}/5 REJECT",
            v.sig_idx, v.sig.e_ver, v.sig.piv, v.pk_bytes, v.sig_bytes, mt, mc, mb, mk, mi, local_rej
        );
    }

    let n = vecs.len() as f64;
    let avg_tot = med_totals_ms.iter().sum::<f64>() / n;
    let avg_ch = med_ch_ms.iter().sum::<f64>() / n;
    let avg_bas = med_bas_ms.iter().sum::<f64>() / n;
    let avg_k4 = med_k4_ms.iter().sum::<f64>() / n;
    let avg_ig = med_ig_ms.iter().sum::<f64>() / n;

    println!(
        "\n  >>> RUST VERIFIER SUMMARY: {}/{} BIT-EXACT PASS + {}/{} FORGERIES REJECTED <<<",
        ver_pass, vecs.len(), forg_rej, forg_tot
    );
    println!(
        "  >>> MEAN MEDIAN VERIFY = {:.2} ms (64-step Ferrari={:.2} ms | O_5 bases+Weil={:.2} ms | \
         80-step 4D-Kani={:.2} ms | Igusa j123={:.3} ms) <<<",
        avg_tot, avg_ch, avg_bas, avg_k4, avg_ig
    );
    println!(
        "  >>> SPEEDUP VS TRACK I 6-BLOCK RUST VERIFY (28.17 ms): {:.2}x FASTER! <<<",
        28.17 / avg_tot
    );

    // ------------------------------------------------------------------------
    // 2. NATIVE RUST SIGNER CORE BENCHMARK ON REAL 151-BIT P151_C5 IDEALS
    // ------------------------------------------------------------------------
    println!("\n[2] Native Rust Signer Core Benchmarks on Real 151-Bit P151_C5 Ideals (ZERO external crates):");
    let sb = run_native_rust_signer_core_bench(
        P151_DEC,
        &BENCH_H_J,
        BENCH_DEN_J,
        BENCH_NORM_J,
        &BENCH_H_OPK,
        BENCH_DEN_OPK,
    );
    println!(
        "  - Exact 8D Integer LLL + short q_resp + prime q_aux (e=80, q_resp~{:.1}b, q_aux_rat={}b, {} cands): {:.3} ms",
        sb.q_resp_bits, sb.q_aux_rat_bits, sb.n_cands, sb.lll_short_resp_us / 1000.0
    );
    println!(
        "  - Exact Left O_pk-Ideal I_aux Construction (Tonelli-Shanks + 8x8 HNF): {:.3} ms",
        sb.i_aux_build_us / 1000.0
    );
    println!(
        "  - Exact O_5[i]-Cornacchia (Qlapoti sum-of-2-squares in O_5^+): {:.3} ms",
        sb.cornacchia_o5i_us / 1000.0
    );
    println!(
        "  - Exact 148-step 4D-Kani Balanced-Tree Theta Kernel (push 7 pts, Fp151C5_2): {:.3} ms",
        sb.kani4d_148_step_us / 1000.0
    );
    let est_2x_kani = 2.0 * (sb.kani4d_148_step_us / 1000.0);
    let est_full_sign_core = (sb.lll_short_resp_us + sb.i_aux_build_us) / 1000.0
        + 2.0 * (sb.cornacchia_o5i_us / 1000.0)
        + 3.0 * (sb.kani4d_148_step_us / 1000.0) // 1x commit IsogenyToIdeal + 2x (kres_ch, kres_aux)
        + avg_bas // canonical O_5 bases on X_ch & X_aux
        + avg_ch; // 64-step challenge walk
    println!(
        "  >>> MEASURED NATIVE RUST SIGN PIPELINE SUM (8D LLL + I_aux + 2x Cornacchia + 3x 148-step 4D-Kani + 64-step Ch + O_5 Bases): ~{:.2} ms (2x Kani4D = {:.2} ms)! <<<",
        est_full_sign_core, est_2x_kani
    );
}
