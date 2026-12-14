//! Track Z20 Comprehensive Verification, Benchmark, Z18 F1/F2 Audit, & Live `dudect` Suite!
//!
//! Usage:
//!   z20-ct-audit --all              (runs Stress 50+50, Z18 F1/F2 N=250 audit, and full dudect suite)
//!   z20-ct-audit --stress [--n 50]  (N fresh keys/msgs on P208_C3 & P251_C5, Cold+Warm Verify, exact timings)
//!   z20-ct-audit --z18 [--n 250]    (Track Z18 F1 max_bs<=16 & F2 nu_ratio Welch t-test audit)
//!   z20-ct-audit --dudect           (Live Welch t-test BEFORE VT vs AFTER CT on wired HumbertSign+ML-DSA kernels)

#![forbid(unsafe_code)]

use core::hint::black_box;
use std::time::Instant;

use humbert_hybrid_sdk::humbert_core::ct_bigint::{
    ct_cipolla_sqrt_given_t, ct_cornacchia_gauss_divstep, ct_modinv_divstep, CtI, CtMont320, CtU,
    CtU384, CtU768,
};
use humbert_hybrid_sdk::humbert_core::ct_e0::{ct_e0_montgomery_ladder, CtEcPt};
use humbert_hybrid_sdk::humbert_core::ct_lattice::{
    build_ct_klein_gpv_precomp, ct_annihilator_ideal_of_a0_point_64, ct_fixed_lll_4d_bi,
    ct_fixed_lll_dim_2phase, ct_hnf_z8_crt_combine_bi, ct_hnf_z8_crt_pow2_prime_bi,
    ct_hnf_z8_pow2_bi, ct_klein_gpv_single_attempt, ct_q_gram_entry_2x, CtGpvRng, CtPrimeRref8,
};
use humbert_hybrid_sdk::humbert_core::dudect::{
    fisher_yates_classes, run_dudect_interleaved, DudectReport,
};
use humbert_hybrid_sdk::humbert_core::field_trait::FieldExt2;
use humbert_hybrid_sdk::humbert_core::fp4_limb::{Fp251, Fp251_2};
use humbert_hybrid_sdk::humbert_core::o5_signer_core::{
    fp_stage1_lll_8d, hnf_z8, o0_to_2x, q_gram_entry_2x, q_mul_2x, tonelli_shanks, x2_to_o0, Vec8,
    BI, O5,
};
use humbert_hybrid_sdk::humbert_core::quat_o5::{
    find_top_odd_nus_in_ideal, lat_conj_pow2_ct, lat_mul_pow2_ct, right_order_of_2pow_ideal_ct,
    AuxpPrecomp, ShakeRng,
};
use humbert_hybrid_sdk::humbert_core::{p208, p251};
use humbert_hybrid_sdk::humbert_v4::{self, HumbertCtx, HumbertProfile, HumbertVerifyCtx};
use humbert_hybrid_sdk::hybrid::{self, HybridCtx, HybridProfile};
use humbert_hybrid_sdk::mldsa44;

fn xorshift64(st: &mut u64) -> u64 {
    let mut x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    x
}

fn rand_bi_bits(st: &mut u64, bits: usize) -> BI {
    let n_words = (bits + 63) / 64;
    let mut out = BI::zero();
    for w in (0..n_words).rev() {
        let mut v = xorshift64(st);
        if w == n_words - 1 {
            let rem = bits - 64 * w;
            if rem < 64 {
                v &= (1u64 << rem) - 1;
            }
        }
        out = out.shl(64).add(&BI::from_u64(v));
    }
    out
}

fn rand_prime_mod4(st: &mut u64, bits: usize, mod4: u64) -> BI {
    loop {
        let mut x = rand_bi_bits(st, bits);
        x = x.add(&BI::pow2(bits - 1));
        if x.d.is_empty() {
            continue;
        }
        let lo = x.d[0];
        let diff = (mod4.wrapping_sub(lo & 3)) & 3;
        x = x.add(&BI::from_u64(diff));
        if x.bit_len() == bits && x.is_probable_prime() {
            return x;
        }
    }
}

fn stats_summary(vals: &[f64]) -> (f64, f64, f64, f64) {
    let mut s = vals.to_vec();
    s.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = s.len();
    let mean = s.iter().sum::<f64>() / (n as f64);
    let med = if n % 2 == 1 {
        s[n / 2]
    } else {
        0.5 * (s[n / 2 - 1] + s[n / 2])
    };
    let min = s[0];
    let max = s[n - 1];
    (med, mean, min, max)
}

fn welch_t_two_sample(a: &[f64], b: &[f64]) -> (f64, f64, f64, f64, f64) {
    let na = a.len() as f64;
    let nb = b.len() as f64;
    let ma = a.iter().sum::<f64>() / na;
    let mb = b.iter().sum::<f64>() / nb;
    let va = a.iter().map(|x| (x - ma) * (x - ma)).sum::<f64>() / (na - 1.0);
    let vb = b.iter().map(|x| (x - mb) * (x - mb)).sum::<f64>() / (nb - 1.0);
    let se = (va / na + vb / nb).sqrt();
    let t = if se == 0.0 { 0.0 } else { (ma - mb) / se };
    (ma, va.sqrt(), mb, vb.sqrt(), t)
}

// ============================================================================
// PART A: 50+50 End-to-End Stress Test (Both Profiles, Single-Threaded Timings)
// ============================================================================

fn run_stress_profile(prof: HybridProfile, n_keys: usize) {
    println!("\n================================================================================");
    println!(
        "PART A — E2E Stress & Single-Thread Latency Benchmark: {} (N={} fresh keys/msgs)",
        prof.name(),
        n_keys
    );
    println!("================================================================================");
    let ctx = HybridCtx::new(prof);
    let vctx = ctx.verify_ctx();

    let mut kg_ms = Vec::with_capacity(n_keys);
    let mut commit_ms = Vec::with_capacity(n_keys);
    let mut online_ms = Vec::with_capacity(n_keys);
    let mut full_ms = Vec::with_capacity(n_keys);
    let mut mldsa_sign_ms = Vec::with_capacity(n_keys);
    let mut ch_ms = Vec::with_capacity(n_keys);
    let mut lll_ms = Vec::with_capacity(n_keys);
    let mut qlap_ms = Vec::with_capacity(n_keys);
    let mut kani_ms = Vec::with_capacity(n_keys);
    let mut basis_ms = Vec::with_capacity(n_keys);
    let mut vcold_ms = Vec::with_capacity(n_keys);
    let mut vwarm_ms = Vec::with_capacity(n_keys);
    let mut max_bs_all = Vec::with_capacity(n_keys);
    let mut aux_nu_all = Vec::with_capacity(n_keys);
    let mut q_tr_all = Vec::with_capacity(n_keys);

    let mut cold_ok = 0usize;
    let mut warm_ok = 0usize;
    let mut com_tries_1 = 0usize;
    let mut aux_tries_1 = 0usize;
    let mut bs_gt_16 = 0usize;
    let mut e_com_obs = 0usize;

    let exp_pk = hybrid::hybrid_pk_wire_bytes(prof);
    let exp_sig = hybrid::hybrid_sig_wire_bytes(prof);
    let exp_h_pk = prof.pk_bytes();
    let exp_h_sig = prof.sig_bytes();

    for i in 0..n_keys {
        let mut seed = [0u8; 32];
        let mut nonce = [0u8; 32];
        let mut mldsa_rnd = [0u8; 32];
        seed[0..8].copy_from_slice(&((i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)).to_le_bytes());
        seed[8..16].copy_from_slice(&(prof as u64).to_le_bytes());
        nonce[0..8].copy_from_slice(&((i as u64 + 1001).wrapping_mul(0xbf58_476d_1ce4_e5b9)).to_le_bytes());
        mldsa_rnd[0..8].copy_from_slice(&((i as u64 + 2001).wrapping_mul(0x94d0_49bb_1331_11eb)).to_le_bytes());
        let msg = format!("Track Z20 stress test {} key #{} unbiased 2-step CT signer", prof.name(), i);
        let dctx = b"track-z20-stress";

        let (pk_wire, sk, kt) = hybrid::keygen(&ctx, &seed);
        assert_eq!(pk_wire.len(), exp_pk);
        assert_eq!(sk.humbert_sk.pk_wire.len(), exp_h_pk);
        kg_ms.push(kt.total_ms);

        // Offline precompute + online sign
        let t_c0 = Instant::now();
        let com = hybrid::precompute_commitment(&ctx, &nonce);
        let c_ms = t_c0.elapsed().as_secs_f64() * 1e3;

        let (sig_wire, st) = hybrid::sign_online(&ctx, &sk, &com, msg.as_bytes(), dctx, &mldsa_rnd)
            .expect("sign_online must succeed");
        assert_eq!(sig_wire.len(), exp_sig);
        assert_eq!(sig_wire.len() - hybrid::HEADER_BYTES - mldsa44::SIG_BYTES, exp_h_sig);

        commit_ms.push(c_ms);
        online_ms.push(st.total_ms);
        full_ms.push(c_ms + st.total_ms);
        mldsa_sign_ms.push(st.mldsa_ms);
        ch_ms.push(st.humbert.ch_i2i_ms);
        lll_ms.push(st.humbert.lll_gpv_ms);
        qlap_ms.push(st.humbert.brahma_qlap_ms);
        kani_ms.push(st.humbert.kani4d_2x_ms);
        basis_ms.push(st.humbert.basis_m_fver_ms);
        max_bs_all.push(st.humbert.max_bs_ratio);
        aux_nu_all.push(st.humbert.aux_nu_ratio);
        q_tr_all.push(st.humbert.q_resp_tr_bits);
        e_com_obs = st.humbert.e_com;

        if st.humbert.com_tries == 1 {
            com_tries_1 += 1;
        }
        if st.humbert.aux_tries == 1 {
            aux_tries_1 += 1;
        }
        if st.humbert.max_bs_ratio > 16.0 {
            bs_gt_16 += 1;
        }

        // Cold Verify
        let vc = hybrid::verify_cold(&vctx, &pk_wire, msg.as_bytes(), dctx, &sig_wire);
        if let Ok(vt) = vc {
            cold_ok += 1;
            vcold_ms.push(vt.total_ms);
        }

        // Warm Verify
        let prep = hybrid::prepare_pk(&vctx, &pk_wire).expect("prepare_pk");
        let vw = hybrid::verify_warm(&vctx, &prep, msg.as_bytes(), dctx, &sig_wire);
        if let Ok(vt) = vw {
            warm_ok += 1;
            vwarm_ms.push(vt.total_ms);
        }
    }

    assert_eq!(cold_ok, n_keys, "Cold verify failures on {}!", prof.name());
    assert_eq!(warm_ok, n_keys, "Warm verify failures on {}!", prof.name());

    let (kg_med, kg_mean, _, _) = stats_summary(&kg_ms);
    let (co_med, co_mean, _, _) = stats_summary(&commit_ms);
    let (on_med, on_mean, _, _) = stats_summary(&online_ms);
    let (fu_med, fu_mean, _, _) = stats_summary(&full_ms);
    let (ms_med, _, _, _) = stats_summary(&mldsa_sign_ms);
    let (ch_med, _, _, _) = stats_summary(&ch_ms);
    let (ll_med, _, _, _) = stats_summary(&lll_ms);
    let (ql_med, _, _, _) = stats_summary(&qlap_ms);
    let (ka_med, _, _, _) = stats_summary(&kani_ms);
    let (ba_med, _, _, _) = stats_summary(&basis_ms);
    let (vc_med, vc_mean, _, _) = stats_summary(&vcold_ms);
    let (vw_med, vw_mean, _, _) = stats_summary(&vwarm_ms);
    let (bs_med, bs_mean, bs_min, bs_max) = stats_summary(&max_bs_all);
    let (nu_med, nu_mean, nu_min, nu_max) = stats_summary(&aux_nu_all);
    let (qt_med, _, qt_min, qt_max) = stats_summary(&q_tr_all);

    println!(
        "Wire sizes (0 extra bytes!): Humbert pk={} B, sig={} B | Hybrid pk={} B, sig={} B | e_sk=e_com={}, e_ver={}",
        exp_h_pk, exp_h_sig, exp_pk, exp_sig, e_com_obs, prof.e_ver()
    );
    println!(
        "Verification: Cold = {}/{} PASS | Warm = {}/{} PASS",
        cold_ok, n_keys, warm_ok, n_keys
    );
    println!(
        "Unbiased / F1 / F2 checks: com_tries==1: {}/{} | aux_tries==1: {}/{} | max_bs>16.0: {}/{} (med={:.3}, mean={:.3}, range=[{:.3}, {:.3}])",
        com_tries_1, n_keys, aux_tries_1, n_keys, bs_gt_16, n_keys, bs_med, bs_mean, bs_min, bs_max
    );
    println!(
        "Distributions: aux_nu_ratio med={:.4} mean={:.4} [{:.4}, {:.4}] | q_resp_tr_bits med={:.2} [{:.2}, {:.2}]",
        nu_med, nu_mean, nu_min, nu_max, qt_med, qt_min, qt_max
    );
    println!("Single-Thread Apple M4 Pro Latencies (median / mean):");
    println!("  KeyGen (2-step + Z17 guard)  : {:7.2} ms / {:7.2} ms", kg_med, kg_mean);
    println!("  Offline Commit (2-step unb.) : {:7.2} ms / {:7.2} ms", co_med, co_mean);
    println!("  Online Sign (Hybrid total)   : {:7.2} ms / {:7.2} ms  (ML-DSA-44: {:.2} ms)", on_med, on_mean, ms_med);
    println!(
        "    Online stages (median)     : ch_i2i={:.2} | CT_LLL+GPV={:.2} | Qlapoti={:.2} | 2xKani={:.2} | Basis+M+Fver={:.2} ms",
        ch_med, ll_med, ql_med, ka_med, ba_med
    );
    println!("  Full Cold Sign (Off + On)    : {:7.2} ms / {:7.2} ms", fu_med, fu_mean);
    println!("  Cold Verify (with Z19 guard) : {:7.2} ms / {:7.2} ms", vc_med, vc_mean);
    println!("  Warm Verify (with Z19 guard) : {:7.2} ms / {:7.2} ms", vw_med, vw_mean);
}

// ============================================================================
// PART B: Track Z18 Finding F1 & F2 Statistical Audit (N = 250 P208_C3 sigs)
// ============================================================================

fn run_z18_f1_f2_audit(n_sigs: usize) {
    println!("\n================================================================================");
    println!(
        "PART B — Track Z18 Finding F1 & F2 Statistical Audit (P208_C3, N={} sigs + N={} unfiltered controls)",
        n_sigs, n_sigs
    );
    println!("================================================================================");

    let t0 = Instant::now();
    let hctx = HumbertCtx::new(HumbertProfile::P208C3);
    let hvctx = HumbertVerifyCtx::new(HumbertProfile::P208C3);
    let (_, hsk) = humbert_v4::keygen(&hctx, &[0x18u8; 32]);

    // Parallelize across up to 8 threads for fast N=250 statistical collection
    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get().min(8))
        .unwrap_or(4);
    let chunk_size = (n_sigs + n_threads - 1) / n_threads;

    let mut accepted_bs: Vec<f64> = Vec::with_capacity(n_sigs);
    let mut accepted_nu: Vec<f64> = Vec::with_capacity(n_sigs);
    let mut aux_tries_vec: Vec<usize> = Vec::with_capacity(n_sigs);
    let mut verify_ok = 0usize;

    std::thread::scope(|s| {
        let mut handles = Vec::new();
        for tid in 0..n_threads {
            let start = tid * chunk_size;
            let end = ((tid + 1) * chunk_size).min(n_sigs);
            if start >= end {
                continue;
            }
            let hctx_r = &hctx;
            let hvctx_r = &hvctx;
            let hsk_r = &hsk;
            handles.push(s.spawn(move || {
                let mut local = Vec::with_capacity(end - start);
                for idx in start..end {
                    let mut nonce = [0u8; 32];
                    nonce[0..8].copy_from_slice(&((idx as u64 + 777).wrapping_mul(0x9e37_79b9_7f4a_7c15)).to_le_bytes());
                    let msg = format!("Z18-F1-F2-audit-sig-{}", idx);
                    let (sig, rep) = humbert_v4::sign_full(hctx_r, hsk_r, msg.as_bytes(), &nonce)
                        .expect("sign_full");
                    let ok = humbert_v4::verify_cold(hvctx_r, &hsk_r.pk_wire, msg.as_bytes(), &sig).is_ok();
                    local.push((rep.max_bs_ratio, rep.aux_nu_ratio, rep.aux_tries, ok));
                }
                local
            }));
        }
        for h in handles {
            for (bs, nu, tries, ok) in h.join().unwrap() {
                accepted_bs.push(bs);
                accepted_nu.push(nu);
                aux_tries_vec.push(tries);
                if ok {
                    verify_ok += 1;
                }
            }
        }
    });

    // Independent unfiltered control distribution: sample N fresh ideals directly via AuxpPrecomp::sample
    // with ZERO Qlapoti solving or screening!
    let p_ctx = p208::e2e_rust_signer::SignerCtx::new();
    let sqrt_p = p_ctx.p_bi.to_f64().sqrt();
    let (sk_raw, _) = p208::e2e_rust_signer::keygen_rust(&p_ctx, &[0x28u8; 32]);
    let e_ch_ctrl = sk_raw.e_sk;
    let bar_h = lat_conj_pow2_ct(&sk_raw.i_sk, e_ch_ctrl);
    let o_ch = right_order_of_2pow_ideal_ct(&sk_raw.i_sk, &bar_h, e_ch_ctrl, &p_ctx.p_bi);
    // Pick a genuine random q_aux in the exact P208_C3 fixed trace band (~125-bit O_5 prime)
    let mut st = 0x55AA_33CC_1122_7788u64;
    let (q_aux_ctrl, q_rat_ctrl) = loop {
        let a = rand_bi_bits(&mut st, 124).add(&BI::pow2(124));
        let b = rand_bi_bits(&mut st, 123);
        let q = O5 { a, b };
        if !q.is_tot_pos() {
            continue;
        }
        let (qb, _) = q.balance_tot_pos();
        let nr = qb.norm();
        if nr.is_odd() && nr.is_probable_prime() && nr.gcd(&qb.b) == BI::one() {
            break (qb, nr);
        }
    };
    let norm_ctrl = O5 {
        a: q_aux_ctrl.a.shl(e_ch_ctrl),
        b: q_aux_ctrl.b.shl(e_ch_ctrl),
    };
    let auxp_ctrl = AuxpPrecomp::new(&sk_raw.i_sk, e_ch_ctrl, &o_ch, &q_aux_ctrl, &q_rat_ctrl)
        .expect("AuxpPrecomp control");

    let mut unfiltered_nu: Vec<f64> = Vec::with_capacity(n_sigs);
    std::thread::scope(|s| {
        let mut handles = Vec::new();
        for tid in 0..n_threads {
            let start = tid * chunk_size;
            let end = ((tid + 1) * chunk_size).min(n_sigs);
            if start >= end {
                continue;
            }
            let auxp_r = &auxp_ctrl;
            let norm_r = &norm_ctrl;
            let p_r = &p_ctx.p_bi;
            handles.push(s.spawn(move || {
                let mut seed = [0u8; 32];
                seed[0..8].copy_from_slice(&(tid as u64 + 9001).to_le_bytes());
                let mut rng = ShakeRng::new(b"Z18-Unfiltered-Control|", &seed);
                let mut out = Vec::with_capacity(end - start);
                for _ in start..end {
                    let h = auxp_r.sample(p_r, &mut rng).expect("ctrl sample");
                    let nus = find_top_odd_nus_in_ideal(&h, norm_r, p_r, 1, 1450);
                    let r = (nus[0].0.to_f64() * 0.5) / sqrt_p;
                    out.push(r);
                }
                out
            }));
        }
        for h in handles {
            unfiltered_nu.extend(h.join().unwrap());
        }
    });

    let bs_gt_16 = accepted_bs.iter().filter(|&&x| x > 16.0).count();
    let (bs_med, bs_mean, bs_min, bs_max) = stats_summary(&accepted_bs);
    let tries_eq_1 = aux_tries_vec.iter().filter(|&&t| t == 1).count();
    let max_tries = *aux_tries_vec.iter().max().unwrap_or(&0);
    let (ma, sa, mb, sb, t_welch) = welch_t_two_sample(&accepted_nu, &unfiltered_nu);

    println!("Completed {} signatures + {} unfiltered controls in {:.2} s (Verify: {}/{} PASS)",
        n_sigs, n_sigs, t0.elapsed().as_secs_f64(), verify_ok, n_sigs);
    println!(
        "  [F1 — 8D LLL Quality]    max_bs > 16.0: {}/{} ({:.2}%) | med={:.4} mean={:.4} min={:.4} max={:.4}  -> {}",
        bs_gt_16, n_sigs, 100.0 * (bs_gt_16 as f64) / (n_sigs as f64),
        bs_med, bs_mean, bs_min, bs_max,
        if bs_gt_16 == 0 { "FIXED (0% unreduced bases!)" } else { "UNFIXED!" }
    );
    println!(
        "  [F2 — Stage S4 Bias]     aux_tries == 1: {}/{} ({:.2}%, max_tries={})",
        tries_eq_1, n_sigs, 100.0 * (tries_eq_1 as f64) / (n_sigs as f64), max_tries
    );
    println!(
        "  [F2 — nu_ratio Welch t]  accepted mean={:.5} (sd={:.5}) vs unfiltered mean={:.5} (sd={:.5}) | t = {:+.3}  -> {}",
        ma, sa, mb, sb, t_welch,
        if t_welch.abs() < 2.5 { "UNBIASED PASS (|t| < 2.5, vs baseline t = -21.28!)" } else { "BIAS DETECTED!" }
    );
    assert_eq!(verify_ok, n_sigs);
    assert_eq!(bs_gt_16, 0, "Track Z18 F1 regression: found max_bs_ratio > 16.0!");
}

// ============================================================================
// PART C: Live `dudect` Welch t-Test Side-Channel Audit (VT Baseline vs CT)
// ============================================================================

fn vt_cornacchia_gauss(q: &BI) -> Option<(BI, BI)> {
    let qm1 = q.sub(&BI::one());
    let r = tonelli_shanks(&qm1, q)?;
    let (mut a, mut b) = (q.clone(), r);
    let lim = q.isqrt();
    while b.cmp_mag(&lim) == std::cmp::Ordering::Greater {
        let (_, rem) = a.div_rem_euclid(&b);
        a = b;
        b = rem;
    }
    let y2 = q.sub(&b.sqr());
    let y = y2.isqrt();
    if y.sqr() == y2 { Some((b, y)) } else { None }
}

fn run_dudect_suite() {
    println!("\n================================================================================");
    println!("PART C — Live `dudect` Side-Channel Audit on Wired Track Z20 Signer Kernels");
    println!("         (Fisher-Yates interleaved Welch t-test, threshold |t_crop95| < 4.5)");
    println!("================================================================================");

    let mut st = 0xD0DE_C720_CAFE_BABEu64;
    let p251_bi = BI::from_dec_str(Fp251_2::P_DEC);
    let p_ctx = p251::e2e_rust_signer::SignerCtx::new();
    let mut reports: Vec<(DudectReport, bool)> = Vec::new();

    // ------------------------------------------------------------------------
    // 1. 251-bit Secret Scalar Multiplication on E_0: VT ec_mul_bi vs CT Montgomery Ladder
    // ------------------------------------------------------------------------
    {
        let n = 2_000usize;
        let classes = fisher_yates_classes(n, 101);
        let g1_opt = p_ctx.surf.g1;
        let g1_ct = CtEcPt::from_option(g1_opt);

        let mut sc_bi = Vec::with_capacity(2 * n);
        let mut sc_u4 = Vec::with_capacity(2 * n);
        for &cls in &classes {
            if cls == 0 {
                // Sparse low-Hamming scalar (breaks VT double-and-add!)
                let s4 = [0x0000_0001u64, 0, 0, 1u64 << 40];
                let sb = BI::from_u64(s4[3]).shl(192).add(&BI::from_u64(s4[0]));
                sc_bi.push(sb);
                sc_u4.push(s4);
            } else {
                // Dense random 251-bit scalar
                let s4 = [
                    xorshift64(&mut st) | 0x5555_5555_5555_5555,
                    xorshift64(&mut st) | 0x5555_5555_5555_5555,
                    xorshift64(&mut st) | 0x5555_5555_5555_5555,
                    (xorshift64(&mut st) | 0x0555_5555_5555_5555) & ((1u64 << 59) - 1),
                ];
                let sb = BI::from_u64(s4[3]).shl(192)
                    .add(&BI::from_u64(s4[2]).shl(128))
                    .add(&BI::from_u64(s4[1]).shl(64))
                    .add(&BI::from_u64(s4[0]));
                sc_bi.push(sb);
                sc_u4.push(s4);
            }
        }
        let r_vt = run_dudect_interleaved("VT  ec_mul_bi (P251 E_0, sparse vs dense)", &classes, &sc_bi, 1, 50, |s| {
            p_ctx.surf.ec_mul_bi(s, g1_opt).map(|(x, _)| x.c0.limbs[0]).unwrap_or(0)
        });
        println!("{}", r_vt.format_row(false));
        reports.push((r_vt, false));

        let r_ct = run_dudect_interleaved("CT  ct_e0_montgomery_ladder (P251 E_0)", &classes, &sc_u4, 1, 50, |s| {
            let p = ct_e0_montgomery_ladder(*s, g1_ct);
            p.x.c0.limbs[0] ^ p.y.c0.limbs[0] ^ p.is_inf
        });
        println!("{}", r_ct.format_row(true));
        reports.push((r_ct, true));
    }

    // ------------------------------------------------------------------------
    // 2. Wired `Kani4DEngine::act_o0_on_basis` (CT E_0 ladder + complete CT add!)
    // ------------------------------------------------------------------------
    {
        let n = 600usize;
        let classes = fisher_yates_classes(n, 102);
        let mut inputs: Vec<Vec8> = Vec::with_capacity(2 * n);
        for &cls in &classes {
            if cls == 0 {
                // Sparse O_0 element (small coefficients)
                inputs.push([
                    BI::from_i64(2), BI::from_i64(0), BI::from_i64(0), BI::from_i64(0),
                    BI::from_i64(0), BI::from_i64(0), BI::from_i64(2), BI::from_i64(0),
                ]);
            } else {
                // Dense random 250-bit O_0 element (2x-coords)
                let u: Vec8 = core::array::from_fn(|_| rand_bi_bits(&mut st, 250));
                inputs.push(o0_to_2x(&u));
            }
        }
        let r_ct = run_dudect_interleaved("CT  Kani4DEngine::act_o0_on_basis (P251)", &classes, &inputs, 1, 20, |v| {
            let (p0, p1) = p_ctx.kani.act_o0_on_basis(&p_ctx.surf, v, 0);
            p0.map(|(x, _)| x.c0.limbs[0]).unwrap_or(0) ^ p1.map(|(x, _)| x.c0.limbs[0]).unwrap_or(0)
        });
        println!("{}", r_ct.format_row(true));
        reports.push((r_ct, true));
    }

    // ------------------------------------------------------------------------
    // 3. Mod-2^e 8x8 HNF (`e = 247` KeyGen): VT `hnf_z8` vs CT `ct_hnf_z8_pow2_bi`
    // ------------------------------------------------------------------------
    {
        let n = 1_000usize;
        let classes = fisher_yates_classes(n, 103);
        let e = 247usize;
        let pow2e = BI::pow2(e);
        let mut vt_in: Vec<Vec<Vec8>> = Vec::with_capacity(2 * n);
        let mut ct_in: Vec<Vec<Vec8>> = Vec::with_capacity(2 * n);
        for &cls in &classes {
            let rows: Vec<Vec8> = if cls == 0 {
                // Almost-diagonal / low-valuation rows (fast for VT HNF!)
                (0..8)
                    .map(|i| {
                        let mut r: Vec8 = core::array::from_fn(|_| BI::zero());
                        r[i] = BI::from_u64(3 + 2 * (i as u64));
                        r[(i + 1) & 7] = BI::from_u64(5);
                        r
                    })
                    .collect()
            } else {
                // Dense random 247-bit rows with variable 2-valuations
                (0..8)
                    .map(|_| {
                        let u: Vec8 = core::array::from_fn(|_| rand_bi_bits(&mut st, e));
                        let v2x = o0_to_2x(&u);
                        let mut e1: Vec8 = core::array::from_fn(|_| BI::zero());
                        e1[0] = BI::one();
                        let prod = q_mul_2x(&o0_to_2x(&e1), &v2x, &p251_bi);
                        x2_to_o0(&prod).unwrap_or(u)
                    })
                    .collect()
            };
            let mut vr = rows.clone();
            for i in 0..8 {
                let mut d: Vec8 = core::array::from_fn(|_| BI::zero());
                d[i] = pow2e.clone();
                vr.push(d);
            }
            vt_in.push(vr);
            ct_in.push(rows);
        }
        let r_vt = run_dudect_interleaved("VT  hnf_z8 (e=247, sparse vs dense)", &classes, &vt_in, 1, 30, |rows| {
            let h = hnf_z8(rows);
            h[7][7].d.as_slice().first().copied().unwrap_or(0)
        });
        println!("{}", r_vt.format_row(false));
        reports.push((r_vt, false));

        let r_ct = run_dudect_interleaved("CT  ct_hnf_z8_pow2_bi (e=247 KeyGen)", &classes, &ct_in, 1, 30, |rows| {
            let h = ct_hnf_z8_pow2_bi(rows, e);
            h[7][7].d.as_slice().first().copied().unwrap_or(0)
        });
        println!("{}", r_ct.format_row(true));
        reports.push((r_ct, true));
    }

    // ------------------------------------------------------------------------
    // 4. `ct_annihilator_ideal_of_a0_point_64` (Challenge IsogenyToIdeal)
    // ------------------------------------------------------------------------
    {
        let n = 2_000usize;
        let classes = fisher_yates_classes(n, 104);
        let mut inputs: Vec<[u64; 4]> = Vec::with_capacity(2 * n);
        for &cls in &classes {
            if cls == 0 {
                inputs.push([1, 0, 0, 0]); // sparse
            } else {
                inputs.push([xorshift64(&mut st) | 1, xorshift64(&mut st), xorshift64(&mut st), xorshift64(&mut st)]);
            }
        }
        let r_ct = run_dudect_interleaved("CT  ct_annihilator_ideal_of_a0_point_64", &classes, &inputs, 1, 50, |c| {
            let h = ct_annihilator_ideal_of_a0_point_64(&p_ctx.kani.o0_mats_64, *c);
            h[7][7].d.as_slice().first().copied().unwrap_or(0)
        });
        println!("{}", r_ct.format_row(true));
        reports.push((r_ct, true));
    }

    // ------------------------------------------------------------------------
    // 5. `ct_hnf_z8_crt_combine_bi` (`h_inter = J_ch_0 cap I_com_1`)
    // ------------------------------------------------------------------------
    {
        let n = 1_000usize;
        let classes = fisher_yates_classes(n, 105);
        let odd_m = rand_prime_mod4(&mut st, 250, 1);
        let mut inputs: Vec<([Vec8; 8], [Vec8; 8])> = Vec::with_capacity(2 * n);
        let id8: [Vec8; 8] = core::array::from_fn(|i| {
            let mut r: Vec8 = core::array::from_fn(|_| BI::zero());
            r[i] = BI::one();
            r
        });
        for &cls in &classes {
            if cls == 0 {
                inputs.push((id8.clone(), id8.clone()));
            } else {
                let mut h2 = id8.clone();
                let mut ho = id8.clone();
                for i in 4..8 {
                    h2[i][i] = BI::pow2(64);
                    ho[i][i] = odd_m.clone();
                    for j in 0..4 {
                        h2[j][i] = rand_bi_bits(&mut st, 64);
                        ho[j][i] = rand_bi_bits(&mut st, 249);
                    }
                }
                inputs.push((h2, ho));
            }
        }
        let r_ct = run_dudect_interleaved("CT  ct_hnf_z8_crt_combine_bi (h_inter)", &classes, &inputs, 1, 20, |(h2, ho)| {
            let h = ct_hnf_z8_crt_combine_bi(h2, 64, ho, &odd_m, 250);
            h[0][7].d.as_slice().first().copied().unwrap_or(0)
        });
        println!("{}", r_ct.format_row(true));
        reports.push((r_ct, true));
    }

    // ------------------------------------------------------------------------
    // 6. `CtPrimeRref8::push_row_raw + ct_hnf_z8_crt_pow2_prime_bi` (`AuxpPrecomp`)
    // ------------------------------------------------------------------------
    {
        let n = 500usize;
        let classes = fisher_yates_classes(n, 106);
        let q_rat = rand_prime_mod4(&mut st, 290, 1);
        let q_u5 = CtU::<5>::from_bi_nonneg(&q_rat).limbs;
        let h_ch: [Vec8; 8] = core::array::from_fn(|i| {
            let mut r: Vec8 = core::array::from_fn(|_| BI::zero());
            r[i] = if i < 4 { BI::one() } else { BI::pow2(268) };
            r
        });
        let mut inputs: Vec<[[[u64; 5]; 8]; 6]> = Vec::with_capacity(2 * n);
        for &cls in &classes {
            let mut rows = [[[0u64; 5]; 8]; 6];
            if cls == 0 {
                // Identity-like rows (all pivots hit immediately in cols 0..5)
                for r in 0..6 {
                    rows[r][r][0] = 1;
                }
            } else {
                // Dense random rows mod q_rat (pivots in different cols / full reduction)
                for r in 0..6 {
                    for c in 0..8 {
                        rows[r][c] = CtU::<5>::from_bi_nonneg(&rand_bi_bits(&mut st, 289)).limbs;
                    }
                }
            }
            inputs.push(rows);
        }
        let r_ct = run_dudect_interleaved("CT  CtPrimeRref8 + CRT HNF (AuxpPrecomp)", &classes, &inputs, 1, 20, |rows| {
            let mut rref = CtPrimeRref8::new(&q_u5, 290);
            for row in rows {
                rref.push_row_raw(row);
            }
            let out = ct_hnf_z8_crt_pow2_prime_bi(&h_ch, 268, &rref);
            out.map(|h| h[0][7].d.as_slice().first().copied().unwrap_or(0)).unwrap_or(0)
        });
        println!("{}", r_ct.format_row(true));
        reports.push((r_ct, true));
    }

    // ------------------------------------------------------------------------
    // 7. Bernstein–Yang `divstep` Gaussian Cornacchia vs VT Cornacchia (251b)
    // ------------------------------------------------------------------------
    {
        let n = 1_500usize;
        let classes = fisher_yates_classes(n, 107);
        let q_fixed = rand_prime_mod4(&mut st, 250, 1);
        let r_fixed = tonelli_shanks(&q_fixed.sub(&BI::one()), &q_fixed).unwrap();
        let qf_ct = CtU768::from_bi_nonneg(&q_fixed);
        let rf_ct = CtU768::from_bi_nonneg(&r_fixed);

        // Pre-generate 64 random 250-bit primes == 1 mod 4 for Class 1
        let mut rand_pool = Vec::with_capacity(64);
        for _ in 0..64 {
            let q = rand_prime_mod4(&mut st, 250, 1);
            let r = tonelli_shanks(&q.sub(&BI::one()), &q).unwrap();
            let qc = CtU768::from_bi_nonneg(&q);
            let rc = CtU768::from_bi_nonneg(&r);
            rand_pool.push((q, qc, rc));
        }
        let mut vt_in = Vec::with_capacity(2 * n);
        let mut ct_in = Vec::with_capacity(2 * n);
        for (idx, &cls) in classes.iter().enumerate() {
            if cls == 0 {
                vt_in.push(q_fixed.clone());
                ct_in.push((qf_ct, rf_ct));
            } else {
                let p = &rand_pool[idx % rand_pool.len()];
                vt_in.push(p.0.clone());
                ct_in.push((p.1, p.2));
            }
        }
        let r_vt = run_dudect_interleaved("VT  cornacchia_gauss (250b prime)", &classes, &vt_in, 1, 30, |q| {
            vt_cornacchia_gauss(q).map(|(x, _)| x.d.as_slice().first().copied().unwrap_or(0)).unwrap_or(0)
        });
        println!("{}", r_vt.format_row(false));
        reports.push((r_vt, false));

        let r_ct = run_dudect_interleaved("CT  ct_cornacchia_gauss_divstep (250b)", &classes, &ct_in, 1, 30, |(q, r)| {
            let (x, y, ok) = ct_cornacchia_gauss_divstep(q, r, 250);
            x.limbs[0] ^ y.limbs[0] ^ ok
        });
        println!("{}", r_ct.format_row(true));
        reports.push((r_ct, true));
    }

    // ------------------------------------------------------------------------
    // 8. Bernstein–Yang `ct_modinv_divstep` (295b) vs VT `BI::mod_inv`
    // ------------------------------------------------------------------------
    {
        let n = 2_000usize;
        let classes = fisher_yates_classes(n, 108);
        let q = rand_prime_mod4(&mut st, 295, 1);
        let q_ct = CtU384::from_bi_nonneg(&q);
        let mut vt_in = Vec::with_capacity(2 * n);
        let mut ct_in = Vec::with_capacity(2 * n);
        for &cls in &classes {
            if cls == 0 {
                vt_in.push(BI::from_u64(3));
                ct_in.push(CtU384::from_u64(3));
            } else {
                let x = rand_bi_bits(&mut st, 294).add(&BI::one());
                ct_in.push(CtU384::from_bi_nonneg(&x));
                vt_in.push(x);
            }
        }
        let r_vt = run_dudect_interleaved("VT  BI::mod_inv (295b, small vs rand)", &classes, &vt_in, 4, 50, |x| {
            x.mod_inv(&q).and_then(|v| v.d.as_slice().first().copied()).unwrap_or(0)
        });
        println!("{}", r_vt.format_row(false));
        reports.push((r_vt, false));

        let r_ct = run_dudect_interleaved("CT  ct_modinv_divstep (295b CtU384)", &classes, &ct_in, 4, 50, |x| {
            let (inv, ok) = ct_modinv_divstep(x, &q_ct, 295);
            inv.limbs[0] ^ ok
        });
        println!("{}", r_ct.format_row(true));
        reports.push((r_ct, true));
    }

    // ------------------------------------------------------------------------
    // 9. Constant-Time Cipolla Sqrt (`ct_cipolla_sqrt_given_t`) vs VT Tonelli–Shanks
    // ------------------------------------------------------------------------
    {
        let n = 2_000usize;
        let classes = fisher_yates_classes(n, 109);
        // Prime with high 2-adicity q - 1 = 2^24 * k so Tonelli-Shanks has secret-dependent inner loop!
        let q = loop {
            let k = rand_bi_bits(&mut st, 266).add(&BI::pow2(265));
            let cand = k.shl(24).add(&BI::one());
            if cand.is_probable_prime() {
                break cand;
            }
        };
        let q5 = CtU::<5>::from_bi_nonneg(&q).limbs;
        let ctx_m = CtMont320::new(&q5);
        let q_bits = q.bit_len();
        // Precompute valid (a, t) pairs for Class 0 (a = 1^2) and Class 1 (random QRs)
        let find_t = |a_raw: &[u64; 5], seed: &mut u64| -> [u64; 5] {
            let a_m = ctx_m.to_mont(a_raw);
            let mut exp_leg = q5;
            exp_leg[0] -= 1;
            // shift right by 1
            for i in 0..4 {
                exp_leg[i] = (exp_leg[i] >> 1) | (exp_leg[i + 1] << 63);
            }
            exp_leg[4] >>= 1;
            let one_m = ctx_m.to_mont(&[1, 0, 0, 0, 0]);
            loop {
                let t_raw = [xorshift64(seed) | 1, xorshift64(seed), 0, 0, 0];
                let t_m = ctx_m.to_mont(&t_raw);
                let disc = ctx_m.sub(&ctx_m.sqr(&t_m), &a_m);
                let leg = ctx_m.pow_ct(&disc, &exp_leg, q_bits);
                if leg != one_m && leg != [0; 5] {
                    return t_raw;
                }
            }
        };
        let a0_bi = BI::one();
        let a0_raw = [1u64, 0, 0, 0, 0];
        let t0_raw = find_t(&a0_raw, &mut st);
        let mut pool_qr = Vec::with_capacity(32);
        for _ in 0..32 {
            let r = rand_bi_bits(&mut st, 280).add(&BI::from_u64(2));
            let a = r.sqr().rem_pos(&q);
            let a_raw = CtU::<5>::from_bi_nonneg(&a).limbs;
            let t_raw = find_t(&a_raw, &mut st);
            pool_qr.push((a, a_raw, t_raw));
        }
        let mut vt_in = Vec::with_capacity(2 * n);
        let mut ct_in = Vec::with_capacity(2 * n);
        for (i, &cls) in classes.iter().enumerate() {
            if cls == 0 {
                vt_in.push(a0_bi.clone());
                ct_in.push((a0_raw, t0_raw));
            } else {
                let p = &pool_qr[i % pool_qr.len()];
                vt_in.push(p.0.clone());
                ct_in.push((p.1, p.2));
            }
        }
        let r_vt = run_dudect_interleaved("VT  tonelli_shanks (290b, 2^24|(q-1))", &classes, &vt_in, 1, 30, |a| {
            tonelli_shanks(a, &q).and_then(|v| v.d.as_slice().first().copied()).unwrap_or(0)
        });
        println!("{}", r_vt.format_row(false));
        reports.push((r_vt, false));

        let r_ct = run_dudect_interleaved("CT  ct_cipolla_sqrt_given_t (290b Mont)", &classes, &ct_in, 1, 30, |(a, t)| {
            let (s, ok) = ct_cipolla_sqrt_given_t(&ctx_m, a, t, q_bits);
            s[0] ^ ok
        });
        println!("{}", r_ct.format_row(true));
        reports.push((r_ct, true));
    }

    // ------------------------------------------------------------------------
    // 10. Branchless `Fp251_2::ct_sqrt` (pure F_p QR vs non-QR F_{p^2} element)
    // ------------------------------------------------------------------------
    {
        let n = 4_000usize;
        let classes = fisher_yates_classes(n, 110);
        let mut inputs = Vec::with_capacity(2 * n);
        for &cls in &classes {
            if cls == 0 {
                // Pure F_p element (c1 == 0)
                inputs.push(Fp251_2 { c0: Fp251::from_u64(xorshift64(&mut st) | 1), c1: Fp251::ZERO });
            } else {
                // Full F_{p^2} element (c1 != 0)
                let a = Fp251_2 {
                    c0: Fp251::from_u64(xorshift64(&mut st) | 1),
                    c1: Fp251::from_u64(xorshift64(&mut st) | 1),
                };
                inputs.push(a.sqr());
            }
        }
        let r_ct = run_dudect_interleaved("CT  Fp251_2::ct_sqrt (F_p vs full F_p2)", &classes, &inputs, 2, 100, |x| {
            let (s, ok) = x.ct_sqrt();
            s.c0.limbs[0] ^ s.c1.limbs[0] ^ ok
        });
        println!("{}", r_ct.format_row(true));
        reports.push((r_ct, true));
    }

    // ------------------------------------------------------------------------
    // 11. Constant-Time 4D LLL (`ct_fixed_lll_4d_bi`, 280b split O_5 prime)
    // ------------------------------------------------------------------------
    {
        let n = 400usize;
        let classes = fisher_yates_classes(n, 111);
        let mut inputs: Vec<[[BI; 4]; 4]> = Vec::with_capacity(2 * n);
        let id4: [[BI; 4]; 4] = [
            [BI::one(), BI::zero(), BI::zero(), BI::zero()],
            [BI::zero(), BI::one(), BI::zero(), BI::zero()],
            [BI::zero(), BI::zero(), BI::one(), BI::zero()],
            [BI::zero(), BI::zero(), BI::zero(), BI::one()],
        ];
        // Generate 8 real 280-bit split O_5 prime lattices for Class 1
        let mut rand_b4 = Vec::new();
        while rand_b4.len() < 8 {
            let a = rand_bi_bits(&mut st, 140).add(&BI::pow2(140));
            let b = rand_bi_bits(&mut st, 139);
            let z = O5 { a, b };
            if !z.is_tot_pos() { continue; }
            let q = z.norm();
            if q.is_odd() && (q.d[0] & 3) == 1 && q.is_probable_prime() {
                let (zb, _) = z.balance_tot_pos();
                let nz = zb.norm();
                let iq = tonelli_shanks(&nz.sub(&BI::one()), &nz).unwrap();
                rand_b4.push([
                    [zb.a.clone(), zb.b.clone(), BI::zero(), BI::zero()],
                    [zb.b.clone(), zb.a.sub(&zb.b), BI::zero(), BI::zero()],
                    [iq.clone(), BI::zero(), BI::one(), BI::zero()],
                    [BI::zero(), iq, BI::zero(), BI::one()],
                ]);
            }
        }
        for (i, &cls) in classes.iter().enumerate() {
            if cls == 0 {
                inputs.push(id4.clone());
            } else {
                inputs.push(rand_b4[i % rand_b4.len()].clone());
            }
        }
        let r_ct = run_dudect_interleaved("CT  ct_fixed_lll_4d_bi (I_4 vs 280b O_5)", &classes, &inputs, 1, 10, |b| {
            let r = ct_fixed_lll_4d_bi(b.clone());
            r[0][0].d.as_slice().first().copied().unwrap_or(0)
        });
        println!("{}", r_ct.format_row(true));
        reports.push((r_ct, true));
    }

    // ------------------------------------------------------------------------
    // 12. Constant-Time 8D LLL (`ct_fixed_lll_dim_2phase`) vs VT `fp_stage1_lll_8d`
    // ------------------------------------------------------------------------
    {
        let n = 300usize;
        let classes = fisher_yates_classes(n, 112);
        let p_ct20 = CtI::<20>::from_bi(&p251_bi);
        // Class 0: already reduced basis (O_0 identity!); Class 1: real 247-bit skewed ideal!
        let id_vecs: [Vec8; 8] = core::array::from_fn(|i| {
            let mut r: Vec8 = core::array::from_fn(|_| BI::zero());
            r[i] = BI::one();
            o0_to_2x(&r)
        });
        let id_g: [[BI; 8]; 8] = core::array::from_fn(|i| {
            core::array::from_fn(|j| q_gram_entry_2x(&id_vecs[i], &id_vecs[j], &p251_bi))
        });
        let id_bct: [[CtI<20>; 8]; 8] = core::array::from_fn(|i| core::array::from_fn(|j| CtI::<20>::from_bi(&id_vecs[i][j])));
        let id_gct: [[CtI<20>; 8]; 8] = core::array::from_fn(|i| core::array::from_fn(|j| ct_q_gram_entry_2x(&id_bct[i], &id_bct[j], &p_ct20)));

        let mut sk_pool = Vec::with_capacity(8);
        for k in 0..8usize {
            let mut h: [Vec8; 8] = core::array::from_fn(|_| core::array::from_fn(|_| BI::zero()));
            let e = 247usize;
            for i in 0..4 {
                h[i][i] = BI::one();
                for j in 4..8 {
                    h[i][j] = rand_bi_bits(&mut st, e);
                }
            }
            for i in 4..8 {
                h[i][i] = BI::pow2(e);
            }
            let _ = k;
            let vecs: [Vec8; 8] = core::array::from_fn(|i| o0_to_2x(&h[i]));
            let g: [[BI; 8]; 8] = core::array::from_fn(|i| {
                core::array::from_fn(|j| q_gram_entry_2x(&vecs[i], &vecs[j], &p251_bi))
            });
            let bct: [[CtI<20>; 8]; 8] = core::array::from_fn(|i| core::array::from_fn(|j| CtI::<20>::from_bi(&vecs[i][j])));
            let gct: [[CtI<20>; 8]; 8] = core::array::from_fn(|i| core::array::from_fn(|j| ct_q_gram_entry_2x(&bct[i], &bct[j], &p_ct20)));
            sk_pool.push((vecs, g, bct, gct));
        }

        let mut vt_in = Vec::with_capacity(2 * n);
        let mut ct_in = Vec::with_capacity(2 * n);
        for (i, &cls) in classes.iter().enumerate() {
            if cls == 0 {
                vt_in.push((id_vecs.clone(), id_g.clone()));
                ct_in.push((id_bct, id_gct));
            } else {
                let p = &sk_pool[i % sk_pool.len()];
                vt_in.push((p.0.clone(), p.1.clone()));
                ct_in.push((p.2, p.3));
            }
        }
        let r_vt = run_dudect_interleaved("VT  fp_stage1_lll_8d (O_0 vs 247b ideal)", &classes, &vt_in, 1, 10, |(v, g)| {
            let (red, _) = fp_stage1_lll_8d(v.clone(), g.clone());
            red[0][0].d.as_slice().first().copied().unwrap_or(0)
        });
        println!("{}", r_vt.format_row(false));
        reports.push((r_vt, false));

        let r_ct = run_dudect_interleaved("CT  ct_fixed_lll_dim_2phase (247b 8D)", &classes, &ct_in, 1, 10, |(b, g)| {
            let (br, _, _, _) = ct_fixed_lll_dim_2phase::<20, 8>(*b, *g, 14, 42, 8, 8, 890);
            br[0][0].limbs[0]
        });
        println!("{}", r_ct.format_row(true));
        reports.push((r_ct, true));
    }

    // ------------------------------------------------------------------------
    // 13. Constant-Time Klein-GPV Single Attempt (Real Key1 vs Key2 Connecting Ideals!)
    // ------------------------------------------------------------------------
    {
        let n = 5_000usize;
        let classes = fisher_yates_classes(n, 113);
        let (sk1, _) = p251::e2e_rust_signer::keygen_rust(&p_ctx, &[0x11u8; 32]);
        let (sk2, _) = p251::e2e_rust_signer::keygen_rust(&p_ctx, &[0x22u8; 32]);
        let bar1 = lat_conj_pow2_ct(&sk1.i_sk, sk1.e_sk);
        let bar2 = lat_conj_pow2_ct(&sk2.i_sk, sk2.e_sk);
        let j1 = lat_mul_pow2_ct(&bar1, &(sk2.i_sk.clone(), BI::one()), sk1.e_sk + sk2.e_sk, &p251_bi);
        let j2 = lat_mul_pow2_ct(&bar2, &(sk1.i_sk.clone(), BI::one()), sk1.e_sk + sk2.e_sk, &p251_bi);
        let norm_j = O5::of_bi(BI::pow2(sk1.e_sk + sk2.e_sk));
        let pre1 = build_ct_klein_gpv_precomp(&j1.0, &j1.1, &norm_j, 147, &p251_bi).expect("pre1");
        let pre2 = build_ct_klein_gpv_precomp(&j2.0, &j2.1, &norm_j, 147, &p251_bi).expect("pre2");

        let mut inputs: Vec<(u8, [u8; 32])> = Vec::with_capacity(2 * n);
        for (i, &cls) in classes.iter().enumerate() {
            let mut s = [0u8; 32];
            s[0..8].copy_from_slice(&(i as u64).to_le_bytes());
            inputs.push((cls, s));
        }
        let r_ct = run_dudect_interleaved("CT  ct_klein_gpv_single_attempt (K1 vs K2)", &classes, &inputs, 2, 100, |(cls, seed)| {
            let mut rng = CtGpvRng::new(seed);
            let pre = if *cls == 0 { &pre1 } else { &pre2 };
            let out = ct_klein_gpv_single_attempt(pre, &mut rng);
            out.v[0].limbs[0] ^ out.q_a.limbs[0] ^ out.alg_ok_mask
        });
        println!("{}", r_ct.format_row(true));
        reports.push((r_ct, true));
    }

    // ------------------------------------------------------------------------
    // 14. ML-DSA-44 Branchless `poly_chknorm_centered + decompose + make_hint`
    // ------------------------------------------------------------------------
    {
        let n = 10_000usize;
        let classes = fisher_yates_classes(n, 114);
        let mut inputs: Vec<mldsa44::Poly> = Vec::with_capacity(2 * n);
        for &cls in &classes {
            let mut poly = [0i32; mldsa44::N];
            for c in poly.iter_mut() {
                *c = ((xorshift64(&mut st) % 100_000) as i32) - 50_000;
            }
            if cls == 0 {
                // Early norm violation at index 0 (would trigger immediate early exit in naive loop!)
                poly[0] = mldsa44::GAMMA1 - 1;
            }
            inputs.push(poly);
        }
        let r_ct = run_dudect_interleaved("CT  mldsa44 chknorm+decompose+make_hint", &classes, &inputs, 8, 200, |p| {
            let bad = mldsa44::poly_chknorm_centered(p, mldsa44::GAMMA1 - mldsa44::BETA) as u64;
            let mut acc = bad;
            for i in 0..mldsa44::N {
                let (hi, lo) = mldsa44::decompose(p[i]);
                let h = mldsa44::make_hint(lo, hi) as u64;
                acc ^= (hi as u64) ^ (lo as u64) ^ h;
            }
            black_box(acc)
        });
        println!("{}", r_ct.format_row(true));
        reports.push((r_ct, true));
    }

    let ct_total = reports.iter().filter(|(_, is_ct)| *is_ct).count();
    let ct_pass = reports.iter().filter(|(r, is_ct)| *is_ct && r.passed_ct()).count();
    let vt_total = reports.iter().filter(|(_, is_ct)| !*is_ct).count();
    let vt_detected = reports.iter().filter(|(r, is_ct)| !*is_ct && r.t_crop95.abs() >= 4.5).count();
    println!("--------------------------------------------------------------------------------");
    println!(
        "dudect SUMMARY: CT kernels PASS = {}/{} (|t_crop95| < 4.5) | VT baselines leak detected = {}/{}",
        ct_pass, ct_total, vt_detected, vt_total
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut do_stress = false;
    let mut do_z18 = false;
    let mut do_dudect = false;
    let mut stress_n = 50usize;
    let mut z18_n = 250usize;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--all" => {
                do_stress = true;
                do_z18 = true;
                do_dudect = true;
            }
            "--stress" => do_stress = true,
            "--z18" => do_z18 = true,
            "--dudect" => do_dudect = true,
            "--stress-n" if i + 1 < args.len() => {
                stress_n = args[i + 1].parse().unwrap_or(50);
                i += 1;
            }
            "--z18-n" if i + 1 < args.len() => {
                z18_n = args[i + 1].parse().unwrap_or(250);
                i += 1;
            }
            _ => {}
        }
        i += 1;
    }
    if !do_stress && !do_z18 && !do_dudect {
        do_stress = true;
        do_z18 = true;
        do_dudect = true;
    }

    println!("Track Z20 — Full CT + Unbiased 2-Step `HumbertSign-2D v4` / `HybridSign-v2` Audit");
    if do_stress {
        run_stress_profile(HybridProfile::P208C3, stress_n);
        run_stress_profile(HybridProfile::P251C5, stress_n);
    }
    if do_z18 {
        run_z18_f1_f2_audit(z18_n);
    }
    if do_dudect {
        run_dudect_suite();
    }
}
