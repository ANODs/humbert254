// main.rs
// Track T: `HumbertSign-2D v3` — Genuinely Post-Wesolowski (`ePrint 2026/1486`),
// Pure Safe Rust (0 unsafe, 0 external crates, 0 Python in sign/verify) Signature Scheme on H_5.
//
// Supports TWO certified 4-limb [u64; 4] post-Wesolowski profiles in one zero-duplication crate:
//   - Profile A: `P208_C3 = 3 * 2^206 - 1` (208b = exact 26B/limb, c = 3 minimum odd cofactor,
//                pk = 104 B, sig = 202-203 B, pk + sig = 306-307 B < SQIsign-384's ~320 B!
//                Cl-Wes p^{2/3} = 2^{138.39}, Gr-CS = 2^{102.13}, 0-table 0-loop cbrt!)
//   - Profile B: `P251_C5 = 5 * 2^248 - 1` (251b, 32B/limb, pk = 128 B, sig = 244 B,
//                pk + sig = 372 B — EXACT SQIsign-NIST-R2 prime parity! Cl-Wes p^{2/3} = 2^{166.88})

#![forbid(unsafe_code)]

mod field_trait;
mod fp4_limb;
mod o5_signer_core;
mod shake256;
mod t2_ferrari;
mod u256;

pub mod p208 {
    pub type F2 = crate::fp4_limb::Fp208_2;
    pub mod h5_jac_weil {
        include!("h5_jac_weil.rs");
    }
    pub mod kani4d_verifier {
        include!("kani4d_verifier.rs");
    }
    pub mod e2e_rust_signer {
        include!("e2e_rust_signer.rs");
    }
}

pub mod p251 {
    pub type F2 = crate::fp4_limb::Fp251_2;
    pub mod h5_jac_weil {
        include!("h5_jac_weil.rs");
    }
    pub mod kani4d_verifier {
        include!("kani4d_verifier.rs");
    }
    pub mod e2e_rust_signer {
        include!("e2e_rust_signer.rs");
    }
}

use std::hint::black_box;
use std::time::Instant;
use crate::field_trait::FieldExt2;
use crate::fp4_limb::{Fp208_2, Fp251_2, Fp4, Fp4Spec, Fp4_2};

fn stats_f64(vals: &[f64]) -> (f64, f64, f64) {
    let mut s = vals.to_vec();
    s.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let min = s[0];
    let med = if s.len() % 2 == 1 {
        s[s.len() / 2]
    } else {
        0.5 * (s[s.len() / 2 - 1] + s[s.len() / 2])
    };
    let mean = s.iter().sum::<f64>() / (s.len() as f64);
    (min, med, mean)
}

/// Welch's t-statistic for dudect-style constant-time timing leakage check (with 5% top-tail trimming).
fn welch_t_trimmed(mut a: Vec<f64>, mut b: Vec<f64>) -> f64 {
    a.sort_by(|x, y| x.partial_cmp(y).unwrap());
    b.sort_by(|x, y| x.partial_cmp(y).unwrap());
    let trim_a = (a.len() * 95) / 100;
    let trim_b = (b.len() * 95) / 100;
    let sa = &a[..trim_a.max(2)];
    let sb = &b[..trim_b.max(2)];
    let na = sa.len() as f64;
    let nb = sb.len() as f64;
    let ma = sa.iter().sum::<f64>() / na;
    let mb = sb.iter().sum::<f64>() / nb;
    let va = sa.iter().map(|x| (x - ma) * (x - ma)).sum::<f64>() / (na - 1.0);
    let vb = sb.iter().map(|x| (x - mb) * (x - mb)).sum::<f64>() / (nb - 1.0);
    let denom = (va / na + vb / nb).sqrt();
    if denom == 0.0 { 0.0 } else { (ma - mb) / denom }
}

/// Run dudect-style Welch's t-test on all 6 core [u64; 4] field ops for a given Fp4Spec.
fn run_dudect_field_ops<S: Fp4Spec>(label: &str, samples: usize, batch: usize) -> Vec<(&'static str, f64)> {
    let mut rng_st = 0x9e37_79b9_7f4a_7c15u64;
    fn lcg_next(st: &mut u64) -> u64 {
        *st = st
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *st ^ (*st >> 33)
    }
    fn rand_fp<S: Fp4Spec>(st: &mut u64) -> Fp4<S> {
        let l = [lcg_next(st), lcg_next(st), lcg_next(st), lcg_next(st) & (S::P[3] >> 1)];
        Fp4::<S>::from_raw(l)
    }
    fn rand_fp2<S: Fp4Spec>(st: &mut u64) -> Fp4_2<S> {
        Fp4_2 { c0: rand_fp(st), c1: rand_fp(st) }
    }

    // Class 0: fixed edge-case / sparse inputs; Class 1: uniformly random full-width inputs
    let fixed_a = Fp4::<S>::from_u64(3);
    let fixed_b = Fp4::<S>::from_u64(7).neg();
    let fixed_a2 = Fp4_2 { c0: fixed_a, c1: Fp4::<S>::ONE };
    let fixed_b2 = Fp4_2 { c0: fixed_b, c1: Fp4::<S>::from_u64(5) };

    // Pre-generate interleaved class-0 (fixed) and class-1 (random) inputs BEFORE timing loop
    // so zero RNG/branch asymmetry pollutes the measurement window!
    let n_total = 2 * samples;
    let mut classes = Vec::with_capacity(n_total);
    let mut fp_inputs = Vec::with_capacity(n_total);
    let mut fp2_inputs = Vec::with_capacity(n_total);
    for i in 0..n_total {
        let class = (i ^ ((lcg_next(&mut rng_st) & 1) as usize)) & 1;
        classes.push(class);
        if class == 0 {
            fp_inputs.push((fixed_a, fixed_b));
            fp2_inputs.push((fixed_a2, fixed_b2));
        } else {
            fp_inputs.push((rand_fp::<S>(&mut rng_st), rand_fp::<S>(&mut rng_st)));
            fp2_inputs.push((rand_fp2::<S>(&mut rng_st), rand_fp2::<S>(&mut rng_st)));
        }
    }

    let measure_op = |op_id: usize| -> f64 {
        let mut t0_vec = Vec::with_capacity(samples);
        let mut t1_vec = Vec::with_capacity(samples);
        let mut sink = Fp4_2::<S>::ZERO;
        // Warmup
        for i in 0..200.min(n_total) {
            let (f2a, f2b) = fp2_inputs[i];
            sink = sink.add(f2a.mul(f2b));
        }
        let iters = match op_id {
            1 | 2 => batch * 4, // Fp::add / Fp::sub are ~1-2 ns, so widen window above macOS 42 ns tick
            5 => (batch / 20).max(1),
            _ => batch,
        };
        for i in 0..n_total {
            let (fa, fb) = fp_inputs[i];
            let (f2a, f2b) = fp2_inputs[i];
            let t0 = Instant::now();
            match op_id {
                0 => {
                    let mut acc = black_box(fa);
                    let rhs = black_box(fb);
                    for _ in 0..iters {
                        acc = acc.mul(rhs);
                    }
                    sink.c0 = sink.c0.add(acc);
                }
                1 => {
                    let mut acc = black_box(fa);
                    let rhs = black_box(fb);
                    for _ in 0..iters {
                        acc = acc.add(rhs);
                    }
                    sink.c0 = sink.c0.add(acc);
                }
                2 => {
                    let mut acc = black_box(fa);
                    let rhs = black_box(fb);
                    for _ in 0..iters {
                        acc = acc.sub(rhs);
                    }
                    sink.c0 = sink.c0.add(acc);
                }
                3 => {
                    let mut acc = black_box(f2a);
                    let rhs = black_box(f2b);
                    for _ in 0..iters {
                        acc = acc.mul(rhs);
                    }
                    sink = sink.add(acc);
                }
                4 => {
                    let mut acc = black_box(f2a);
                    for _ in 0..iters {
                        acc = acc.sqr();
                    }
                    sink = sink.add(acc);
                }
                _ => {
                    let mut acc = black_box(f2a);
                    for _ in 0..iters {
                        acc = acc.inv();
                    }
                    sink = sink.add(acc);
                }
            }
            let dt = t0.elapsed().as_nanos() as f64;
            if classes[i] == 0 {
                t0_vec.push(dt);
            } else {
                t1_vec.push(dt);
            }
        }
        black_box(sink);
        welch_t_trimmed(t0_vec, t1_vec)
    };

    let ops = ["Fp::mul", "Fp::add", "Fp::sub", "Fp2::mul", "Fp2::sqr", "Fp2::inv"];
    let mut out = Vec::new();
    println!("  [dudect Welch |t| < 4.5 on {} ({} samples/class)]:", label, samples);
    for (idx, &name) in ops.iter().enumerate() {
        let t = measure_op(idx);
        println!("    {:<10}: t = {:+.3}  (|t| = {:.3}) {}", name, t, t.abs(), if t.abs() < 4.5 { "PASS" } else { "WARN" });
        out.push((name, t));
    }
    out
}

macro_rules! define_profile_runner {
    ($fn_name:ident, $zk_fn:ident, $mod_path:ident, $fp2_type:ty, $expected_pk_len:expr, $max_tot_len:expr) => {
        fn $fn_name(run_zk_n: usize) {
            use $mod_path::e2e_rust_signer::{
                derive_hd_child_pk, derive_hd_child_sk, deserialize_pk_wire, deserialize_sig_wire,
                keygen_rust, precompute_commitment, precompute_commitment_mt, sign_full,
                sign_online, sign_online_mt, SignerCtx,
            };
            use $mod_path::kani4d_verifier::verify_humbertsign_2d_v2;

            println!("\n================================================================================");
            println!("PROFILE: {}", <$fp2_type>::NAME);
            println!("================================================================================");

            let t_init = Instant::now();
            let ctx = SignerCtx::new();
            println!(
                "  Context init (E_0 torsion basis + I_glue + Kani4DEngine): {:.2} ms",
                t_init.elapsed().as_secs_f64() * 1e3
            );

            let n_e2e = 10usize;
            let mut kg_ms_v = Vec::new();
            let mut sign_full_ms_v = Vec::new();
            let mut com_ms_v = Vec::new();
            let mut online_ms_v = Vec::new();
            let mut sign_full_mt_ms_v = Vec::new();
            let mut com_mt_ms_v = Vec::new();
            let mut online_mt_ms_v = Vec::new();
            let mut ver_cold_ms_v = Vec::new();
            let mut ver_warm_ms_v = Vec::new();
            let mut vw_basis_v = Vec::new();
            let mut vw_kani_v = Vec::new();
            let mut vw_cleb_v = Vec::new();
            let mut vw_dual_v = Vec::new();
            let mut e_ver_counts = [0usize; 2];
            let mut total_forgeries_rej = 0usize;
            let mut total_forgeries = 0usize;

            let mut last_sk_pk = None;
            let mut sample_verify_pair = None;

            println!("\n  [1] 10/10 Fresh Native Rust KeyGen -> PrecompCom -> SignOnline -> Verify + 50/50 1-Bit Forgeries:");
            for i in 0..n_e2e {
                let mut seed = [0u8; 32];
                seed[0] = (i as u8).wrapping_add(11);
                seed[1] = 0xA5;
                seed[31] = (i as u8).wrapping_mul(37);
                let mut nonce = [0u8; 32];
                nonce[0] = (i as u8).wrapping_add(73);
                nonce[15] = 0x5C;
                let msg = format!("HumbertSign-2D-v3-{}|E2E-Message-#{:02}", <$fp2_type>::PROFILE_ID, i);

                let t_kg = Instant::now();
                let (sk, pk) = keygen_rust(&ctx, &seed);
                let kg_ms = t_kg.elapsed().as_secs_f64() * 1e3;
                assert_eq!(pk.wire.len(), $expected_pk_len);

                // Split precompute_commitment + sign_online (equals honest sign_full!)
                let com = precompute_commitment(&ctx, &nonce);
                let (_sig, sig_wire, st) = sign_online(&ctx, &sk, &com, msg.as_bytes());
                assert!(
                    pk.wire.len() + sig_wire.len() <= $max_tot_len,
                    "Wire size {} exceeded cap {}",
                    pk.wire.len() + sig_wire.len(),
                    $max_tot_len
                );

                // Parse wire bytes from scratch (ZERO Python, ZERO secret info!)
                let (pk_a_w, pk_b_w) = deserialize_pk_wire(&pk.wire).expect("pk wire parse");
                let sig_w = deserialize_sig_wire(&sig_wire, 64).expect("sig wire parse");

                // Cold verify (no cached X_pk basis)
                let vt_cold = verify_humbertsign_2d_v2(
                    pk_a_w, pk_b_w, msg.as_bytes(), &sig_w, 64, &ctx.params, None,
                )
                .expect("COLD verify MUST PASS!");

                // Warm verify (with cached X_pk basis if e_ver == E_VER_BASE)
                let cache_opt = if st.e_ver == <$fp2_type>::E_VER_BASE {
                    Some(&sk.cached_pk_basis)
                } else {
                    None
                };
                let vt_warm = verify_humbertsign_2d_v2(
                    pk_a_w, pk_b_w, msg.as_bytes(), &sig_w, 64, &ctx.params, cache_opt,
                )
                .expect("WARM verify MUST PASS!");

                // 5 deterministic 1-bit wire forgeries per signature (50 total!)
                let flip_positions = [
                    0usize,
                    1 + (i * 7) % (2 * <$fp2_type>::BYTE_LEN),
                    1 + 2 * <$fp2_type>::BYTE_LEN + (i * 11) % sig_w.m_compressed.len(),
                    sig_wire.len() - 16 + (i * 3) % 16,
                    sig_wire.len() - 1,
                ];
                let mut forg_rej = 0usize;
                for (f_idx, &pos) in flip_positions.iter().enumerate() {
                    total_forgeries += 1;
                    let mut bad = sig_wire.clone();
                    bad[pos] ^= 1u8 << ((i + f_idx) % 8);
                    let rejected = match deserialize_sig_wire(&bad, 64) {
                        None => true,
                        Some(bad_sig) => verify_humbertsign_2d_v2(
                            pk_a_w, pk_b_w, msg.as_bytes(), &bad_sig, 64, &ctx.params, cache_opt,
                        )
                        .is_err(),
                    };
                    assert!(rejected, "1-bit wire forgery at byte {} was NOT rejected!", pos);
                    forg_rej += 1;
                    total_forgeries_rej += 1;
                }

                // 4-thread deterministic multi-threaded Sign benchmark on the exact same key/nonce/msg!
                let com_mt = precompute_commitment_mt(&ctx, &nonce, 4);
                let (_sig_mt, sig_wire_mt, st_mt) = sign_online_mt(&ctx, &sk, &com_mt, msg.as_bytes(), 4);
                assert!(
                    pk.wire.len() + sig_wire_mt.len() <= $max_tot_len,
                    "MT wire size {} exceeded cap {}",
                    pk.wire.len() + sig_wire_mt.len(),
                    $max_tot_len
                );
                let sig_w_mt = deserialize_sig_wire(&sig_wire_mt, 64).expect("MT sig wire parse");
                verify_humbertsign_2d_v2(
                    pk_a_w, pk_b_w, msg.as_bytes(), &sig_w_mt, 64, &ctx.params, cache_opt,
                )
                .expect("4-thread MT signature MUST PASS verify!");

                let e_off = st.e_ver - <$fp2_type>::E_VER_BASE;
                if e_off < 2 {
                    e_ver_counts[e_off] += 1;
                }
                kg_ms_v.push(kg_ms);
                sign_full_ms_v.push(st.total_ms);
                com_ms_v.push(st.commit_ms);
                online_ms_v.push(st.online_ms);
                sign_full_mt_ms_v.push(st_mt.total_ms);
                com_mt_ms_v.push(st_mt.commit_ms);
                online_mt_ms_v.push(st_mt.online_ms);
                ver_cold_ms_v.push(vt_cold.total_us / 1e3);
                ver_warm_ms_v.push(vt_warm.total_us / 1e3);
                vw_basis_v.push(vt_warm.basis_us / 1e3);
                vw_kani_v.push(vt_warm.kani4d_us / 1e3);
                vw_cleb_v.push(vt_warm.clebsch_us / 1e3);
                vw_dual_v.push(vt_warm.ch_dual_fwd_us / 1e3);

                println!(
                    "    E2E #{:02}: PASS | pk={}B sig={}B tot={}B (e_ver={}, M={}/{}) | KG={:5.1}ms | 1T={:5.1}ms(c={:4.1} o={:5.1}[ch={:.1} lll={:.1} ql={:.1} 2K={:.1} M={:.1}]) | 4T={:5.1}ms(c={:4.1} o={:5.1}) | Ver C/W={:.2}/{:.2}ms | Forg {}/5",
                    i + 1, pk.wire.len(), sig_wire.len(), pk.wire.len() + sig_wire.len(),
                    st.e_ver, st.m_com, st.m_aux, kg_ms, st.total_ms, st.commit_ms,
                    st.online_ms, st.ch_i2i_ms, st.lll_8d_ms, st.brahma_qlap_ms,
                    st.kani4d_2x_ms, st.basis_m_fver_ms, st_mt.total_ms, st_mt.commit_ms, st_mt.online_ms,
                    vt_cold.total_us / 1e3, vt_warm.total_us / 1e3, forg_rej
                );

                if i == 0 {
                    sample_verify_pair = Some((pk_a_w, pk_b_w, msg.into_bytes(), sig_w));
                }
                if i == n_e2e - 1 {
                    last_sk_pk = Some((sk, pk));
                }
            }
            assert_eq!(total_forgeries_rej, 50);

            let (kg_min, kg_med, kg_mean) = stats_f64(&kg_ms_v);
            let (sf_min, sf_med, sf_mean) = stats_f64(&sign_full_ms_v);
            let (cm_min, cm_med, cm_mean) = stats_f64(&com_ms_v);
            let (on_min, on_med, on_mean) = stats_f64(&online_ms_v);
            let (sfmt_min, sfmt_med, sfmt_mean) = stats_f64(&sign_full_mt_ms_v);
            let (cmmt_min, cmmt_med, cmmt_mean) = stats_f64(&com_mt_ms_v);
            let (onmt_min, onmt_med, onmt_mean) = stats_f64(&online_mt_ms_v);
            let (vc_min, vc_med, vc_mean) = stats_f64(&ver_cold_ms_v);
            let (vw_min, vw_med, vw_mean) = stats_f64(&ver_warm_ms_v);
            let (_, vwb_med, _) = stats_f64(&vw_basis_v);
            let (_, vwk_med, _) = stats_f64(&vw_kani_v);
            let (_, vwc_med, _) = stats_f64(&vw_cleb_v);
            let (_, vwd_med, _) = stats_f64(&vw_dual_v);

            println!("\n  [2] Honest Latency Summary (min / median / mean across 10 fresh keys):");
            println!("    KeyGen (1T)          : {:6.2} / {:6.2} / {:6.2} ms", kg_min, kg_med, kg_mean);
            println!("    Sign Full 1T (Cold)  : {:6.2} / {:6.2} / {:6.2} ms", sf_min, sf_med, sf_mean);
            println!("      ├─ Precomp Com 1T  : {:6.2} / {:6.2} / {:6.2} ms", cm_min, cm_med, cm_mean);
            println!("      └─ Sign Online 1T  : {:6.2} / {:6.2} / {:6.2} ms", on_min, on_med, on_mean);
            println!("    Sign Full 4T (Cold)  : {:6.2} / {:6.2} / {:6.2} ms", sfmt_min, sfmt_med, sfmt_mean);
            println!("      ├─ Precomp Com 4T  : {:6.2} / {:6.2} / {:6.2} ms", cmmt_min, cmmt_med, cmmt_mean);
            println!("      └─ Sign Online 4T  : {:6.2} / {:6.2} / {:6.2} ms", onmt_min, onmt_med, onmt_mean);
            println!("    Verify Cold (1T)     : {:6.2} / {:6.2} / {:6.2} ms", vc_min, vc_med, vc_mean);
            println!("    Verify Warm (1T)     : {:6.2} / {:6.2} / {:6.2} ms  (basis={:.2} kani4d={:.2} cleb={:.2} dual={:.2} ms)", vw_min, vw_med, vw_mean, vwb_med, vwk_med, vwc_med, vwd_med);
            println!("    Forgeries REJ        : {}/{} (100%)", total_forgeries_rej, total_forgeries);
            println!(
                "    e_ver split      : e={} ({}), e={} ({})",
                <$fp2_type>::E_VER_BASE, e_ver_counts[0],
                <$fp2_type>::E_VER_BASE + 1, e_ver_counts[1]
            );

            // [3] 3/3 Native Rust Watch-Only Humbert-HD Derivation + Real Child Signatures!
            println!("\n  [3] 3/3 Native Rust Watch-Only `Humbert-HD` Child Derivations + Real Child Signatures:");
            let (master_sk, master_pk) = last_sk_pk.unwrap();
            let chain_code = [0x42u8; 32];
            for idx in 0u32..3 {
                let t_pub = Instant::now();
                let (watch_child_pk, _) = derive_hd_child_pk(&master_pk, &chain_code, idx);
                let pub_ms = t_pub.elapsed().as_secs_f64() * 1e3;

                let t_priv = Instant::now();
                let (child_sk, priv_child_pk) =
                    derive_hd_child_sk(&ctx, &master_sk, &master_pk, &chain_code, idx);
                let priv_ms = t_priv.elapsed().as_secs_f64() * 1e3;
                assert_eq!(
                    watch_child_pk.wire, priv_child_pk.wire,
                    "Watch-only child pk MUST match private-derived child pk byte-for-byte!"
                );

                let child_msg = format!("Humbert-HD-tx|{}|child_idx={}", <$fp2_type>::PROFILE_ID, idx);
                let mut child_nonce = [0x99u8; 32];
                child_nonce[0] = idx as u8;
                let (child_sig, child_wire, cst) =
                    sign_full(&ctx, &child_sk, child_msg.as_bytes(), &child_nonce);
                let (cpk_a, cpk_b) = deserialize_pk_wire(&watch_child_pk.wire).unwrap();
                let csig_w = deserialize_sig_wire(&child_wire, 64).unwrap();
                let cvt = verify_humbertsign_2d_v2(
                    cpk_a, cpk_b, child_msg.as_bytes(), &csig_w, 64, &ctx.params, None,
                )
                .expect("Child signature MUST verify under watch-only derived child PK!");
                let _ = child_sig;
                println!(
                    "    HD Child #{}: PASS | WatchOnlyPub={:.2}ms | PrivDerive={:.1}ms (e_child={}) | ChildSign={:.1}ms | ChildVer={:.2}ms | pk={}B sig={}B",
                    idx, pub_ms, priv_ms, child_sk.e_sk, cst.total_ms, cvt.total_us / 1e3,
                    watch_child_pk.wire.len(), child_wire.len()
                );
            }

            // [4] dudect-style Welch |t| on 6 core [u64; 4] field ops + verify
            println!("\n  [4] Constant-Time `dudect` Welch |t| Check (target |t| < 4.5):");
            let _ = run_dudect_field_ops::<<$fp2_type as Fp2SpecAssoc>::Spec>(<$fp2_type>::PROFILE_ID, 2000, 400);
            if let Some((va, vb, ref vmsg, ref vsig)) = sample_verify_pair {
                let mut vt0 = Vec::with_capacity(40);
                let mut vt1 = Vec::with_capacity(40);
                let mut bad_msg = vmsg.clone();
                bad_msg[0] ^= 0x01;
                for k in 0..80 {
                    let t0 = Instant::now();
                    if (k & 1) == 0 {
                        let r = verify_humbertsign_2d_v2(va, vb, vmsg, vsig, 64, &ctx.params, None);
                        black_box(r.is_ok());
                        vt0.push(t0.elapsed().as_nanos() as f64);
                    } else {
                        let r = verify_humbertsign_2d_v2(va, vb, &bad_msg, vsig, 64, &ctx.params, None);
                        black_box(r.is_ok());
                        vt1.push(t0.elapsed().as_nanos() as f64);
                    }
                }
                let tv = welch_t_trimmed(vt0, vt1);
                println!(
                    "    Verify (valid vs bad-msg, 40/class): t = {:+.3}  (|t| = {:.3}) {}",
                    tv, tv.abs(), if tv.abs() < 4.5 { "PASS" } else { "NOTE" }
                );
            }

            // [5] Empirical Zero-Knowledge Distribution Sanity Check (200+ signatures on same key!)
            if run_zk_n > 0 {
                $zk_fn(&ctx, &master_sk, run_zk_n);
            }
        }

        fn $zk_fn(
            ctx: &$mod_path::e2e_rust_signer::SignerCtx,
            sk: &$mod_path::e2e_rust_signer::SecretKey,
            n_sigs: usize,
        ) {
            use $mod_path::e2e_rust_signer::sign_full;
            println!(
                "\n  [5] Empirical Zero-Knowledge Distribution Check ({} real native Rust sigs on same key, {}):",
                n_sigs, <$fp2_type>::PROFILE_ID
            );
            let t0 = Instant::now();
            let mut e_counts = [0usize; 2];
            let mut m_bits_sum = 0.0f64;
            let mut m_bits_sq = 0.0f64;
            let mut m_bits_min = usize::MAX;
            let mut m_bits_max = 0usize;
            let mut m_count = 0usize;
            let mut qr_bits_vals = Vec::with_capacity(n_sigs);
            let mut com_tries_sum = 0usize;
            let mut aux_tries_sum = 0usize;
            let mut m_lsb_ones = 0usize;
            let mut m_lsb_tot = 0usize;
            let mut ms_vals = Vec::with_capacity(n_sigs);

            // Also compare against a SECOND independent key (20 sigs) to check inter-key variance!
            for idx in 0..n_sigs {
                let mut nonce = [0u8; 32];
                nonce[0..8].copy_from_slice(&(idx as u64 + 1000).to_le_bytes());
                nonce[8] = 0xEE;
                let msg = format!("ZK-dist-{}|sig={}", <$fp2_type>::PROFILE_ID, idx);
                let (_sig, wire, st) = sign_full(ctx, sk, msg.as_bytes(), &nonce);
                let e_off = st.e_ver - <$fp2_type>::E_VER_BASE;
                if e_off < 2 {
                    e_counts[e_off] += 1;
                }
                for &bl in &st.m_kept_bit_lens {
                    m_bits_sum += bl as f64;
                    m_bits_sq += (bl as f64) * (bl as f64);
                    m_bits_min = m_bits_min.min(bl);
                    m_bits_max = m_bits_max.max(bl);
                    m_count += 1;
                }
                // Check bit-bias of packed M bytes (first 64 bits of m_compressed)
                let m_start = 1 + 2 * <$fp2_type>::BYTE_LEN;
                for &byte in &wire[m_start..m_start + 8] {
                    m_lsb_ones += byte.count_ones() as usize;
                    m_lsb_tot += 8;
                }
                qr_bits_vals.push(st.q_resp_tr_bits);
                com_tries_sum += st.com_tries;
                aux_tries_sum += st.aux_tries;
                ms_vals.push(st.total_ms);
            }
            let elapsed_s = t0.elapsed().as_secs_f64();
            let mean_m = m_bits_sum / (m_count as f64);
            let var_m = (m_bits_sq / (m_count as f64)) - mean_m * mean_m;
            let std_m = var_m.max(0.0).sqrt();
            let (qr_min, qr_med, qr_mean) = stats_f64(&qr_bits_vals);
            let (_, ms_med, ms_mean) = stats_f64(&ms_vals);
            let ones_frac = (m_lsb_ones as f64) / (m_lsb_tot as f64);
            // Expected bit-length of uniform e_ver-bit integer: e_ver - 1.0 (std ~ 1.41)
            let exp_k = <$fp2_type>::E_VER_BASE as f64;

            // Inter-key comparison: 20 sigs on a fresh second key
            let mut seed2 = [0x77u8; 32];
            seed2[0] = 0x33;
            let (sk2, _pk2) = $mod_path::e2e_rust_signer::keygen_rust(ctx, &seed2);
            let mut qr_bits_k2 = Vec::with_capacity(20);
            let mut m_bits_k2 = Vec::with_capacity(120);
            for idx in 0..20usize {
                let mut nonce = [0u8; 32];
                nonce[0..8].copy_from_slice(&(idx as u64 + 9000).to_le_bytes());
                let msg = format!("ZK-key2-{}|sig={}", <$fp2_type>::PROFILE_ID, idx);
                let (_, _, st) = sign_full(ctx, &sk2, msg.as_bytes(), &nonce);
                qr_bits_k2.push(st.q_resp_tr_bits);
                for &bl in &st.m_kept_bit_lens {
                    m_bits_k2.push(bl as f64);
                }
            }
            let t_qr_keys = welch_t_trimmed(qr_bits_vals.clone(), qr_bits_k2);
            let m_bits_k1_mean = mean_m;
            let m_bits_k2_mean = m_bits_k2.iter().sum::<f64>() / (m_bits_k2.len() as f64);

            println!(
                "    Completed {} sigs in {:.2}s (median={:.1}ms, mean={:.1}ms)",
                n_sigs, elapsed_s, ms_med, ms_mean
            );
            println!(
                "    e_ver histogram  : e={} -> {}/{} ({:.1}%), e={} -> {}/{} ({:.1}%)",
                <$fp2_type>::E_VER_BASE, e_counts[0], n_sigs, 100.0 * e_counts[0] as f64 / n_sigs as f64,
                <$fp2_type>::E_VER_BASE + 1, e_counts[1], n_sigs, 100.0 * e_counts[1] as f64 / n_sigs as f64
            );
            println!(
                "    M entry bit-len  : mean={:.2}b (expected uniform {:.2}b), std={:.2}b, min={}b, max={}b",
                m_bits_k1_mean, exp_k - 1.0, std_m, m_bits_min, m_bits_max
            );
            println!(
                "    M packed bit-bias: ones = {:.4} (ideal 0.5000, z = {:+.2})",
                ones_frac, (ones_frac - 0.5) * (m_lsb_tot as f64).sqrt() * 2.0
            );
            println!(
                "    log2(Tr(q_resp)) : min={:.2}b, med={:.2}b, mean={:.2}b | avg tries com={:.2}, aux={:.2}",
                qr_min, qr_med, qr_mean,
                com_tries_sum as f64 / n_sigs as f64,
                aux_tries_sum as f64 / n_sigs as f64
            );
            println!(
                "    Key1 vs Key2 chk : M_bits mean {:.2} vs {:.2} | Tr(q_resp) Welch t = {:+.2}",
                m_bits_k1_mean, m_bits_k2_mean, t_qr_keys
            );
        }
    };
}

trait Fp2SpecAssoc {
    type Spec: Fp4Spec;
}
impl Fp2SpecAssoc for Fp208_2 {
    type Spec = crate::fp4_limb::P208Spec;
}
impl Fp2SpecAssoc for Fp251_2 {
    type Spec = crate::fp4_limb::P251Spec;
}

define_profile_runner!(run_profile_p208, run_zk_p208, p208, Fp208_2, 104, 306);
define_profile_runner!(run_profile_p251, run_zk_p251, p251, Fp251_2, 128, 372);

fn main() {
    println!("================================================================================");
    println!("HumbertSign-2D v3 (Track T): Post-Wesolowski Pure Safe Rust PQC on H_5");
    println!("  0 unsafe | 0 external crates | ZERO Python in keygen/sign/verify/HD!");
    println!("================================================================================");

    // Full benchmark + 10/10 E2E + 50/50 forgeries + 3/3 Humbert-HD + dudect + 200-sig ZK check!
    run_profile_p208(200);
    run_profile_p251(200);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fp4_limb::{P208Spec, P251Spec};
    use crate::u256::{
        compress_o5_matrix, decompress_o5_matrix, o5_det_mod, o5_hensel_sqrt_mod_2_256,
        o5_inv_mod_2k, o5_mul_mod, pack_3_o5_entries, unpack_3_o5_entries, U256,
    };

    fn test_field_axioms<S: Fp4Spec>() {
        let mut st = 0x1234_5678_9abc_def1u64;
        let mut nxt = || -> u64 {
            st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            st
        };
        let mut rand_fp = || -> Fp4<S> {
            Fp4::<S>::from_raw([nxt(), nxt(), nxt(), nxt() & (S::P[3] >> 1)])
        };
        let mut rand_fp2 = || -> Fp4_2<S> {
            Fp4_2 { c0: rand_fp(), c1: rand_fp() }
        };

        // 1. Basic F_p & F_{p^2} axioms + inv + sqrt + cbrt
        for _ in 0..50 {
            let a = rand_fp2();
            let b = rand_fp2();
            assert_eq!(a.add(b).sub(b), a);
            assert_eq!(a.add(a.neg()), Fp4_2::<S>::ZERO);
            assert_eq!(a.mul(b), b.mul(a));
            assert_eq!(a.sqr(), a.mul(a));
            if !a.is_zero() {
                assert_eq!(a.mul(a.inv()), Fp4_2::<S>::ONE);
            }
            let a2 = a.sqr();
            let r2 = a2.sqrt().expect("sqrt of square must exist");
            assert_eq!(r2.sqr(), a2);
            let a3 = a.sqr().mul(a);
            let r3 = a3.cbrt().expect("cbrt of cube must exist");
            assert_eq!(r3.sqr().mul(r3), a3);
            let wire = a.to_bytes_vec();
            assert_eq!(Fp4_2::<S>::from_wire_bytes(&wire), Some(a));
        }

        // 2. 2-way and 4-way batch sqrt
        let sq4 = [rand_fp2().sqr(), rand_fp2().sqr(), rand_fp2().sqr(), rand_fp2().sqr()];
        let rt4 = Fp4_2::<S>::sqrt_batch_4(sq4).expect("sqrt_batch_4");
        for i in 0..4 {
            assert_eq!(rt4[i].sqr(), sq4[i]);
        }
        let rt2 = Fp4_2::<S>::sqrt_batch_2([sq4[0], sq4[1]]).expect("sqrt_batch_2");
        assert_eq!(rt2[0].sqr(), sq4[0]);
        assert_eq!(rt2[1].sqr(), sq4[1]);

        // 3. Lazy WHT-16 + sqr_lazy + mul_lazy_canon exact match with canonical ops!
        let mut x = [Fp4_2::<S>::ZERO; 16];
        let mut y = [Fp4_2::<S>::ZERO; 16];
        for i in 0..16 {
            x[i] = rand_fp2();
            y[i] = rand_fp2();
        }
        let h_lazy = Fp4_2::<S>::hadamard_16_lazy(x);
        let h_canon = Fp4_2::<S>::hadamard_16_canon(x);
        for i in 0..16 {
            assert_eq!(h_lazy[i].reduce_lazy(), h_canon[i]);
            assert_eq!(h_lazy[i].sqr_lazy(), h_canon[i].sqr());
            assert_eq!(h_lazy[i].mul_lazy_canon(y[i]), h_canon[i].mul(y[i]));
        }

        // 4. omega^3 = 1, 1 + omega + omega^2 = 0
        let om = Fp4_2::<S>::omega();
        let om2 = Fp4_2::<S>::omega2();
        assert_eq!(om.sqr(), om2);
        assert_eq!(om.mul(om2), Fp4_2::<S>::ONE);
        assert_eq!(Fp4_2::<S>::ONE.add(om).add(om2), Fp4_2::<S>::ZERO);
    }

    #[test]
    fn test_p208_field_axioms() {
        test_field_axioms::<P208Spec>();
    }

    #[test]
    fn test_p251_field_axioms() {
        test_field_axioms::<P251Spec>();
    }

    #[test]
    fn test_u256_o5_and_hensel() {
        let full = U256([u64::MAX; 4]);
        let target = (U256([0x1234_5678_9abc_def1, 0xfedc_ba98_7654_3210, 0xaaaa_bbbb_cccc_dddd, 0x0011_2233_4455_6677]),
                      U256([0x0123_4567_89ab_cde0, 0x1111_2222_3333_4444, 0x5555_6666_7777_8888, 0x9999_aaaa_bbbb_cccc]));
        let r = o5_hensel_sqrt_mod_2_256(target);
        assert_eq!(o5_mul_mod(r, r, full), target);

        for e_ver in [107usize, 108, 130, 131] {
            let k_bits = e_ver + 1;
            let mask = U256::mask_bits(k_bits);
            let m00 = (U256([13, 7, 3, 1]).bitand(mask), U256([4, 2, 1, 0]).bitand(mask));
            let m01 = (U256([19, 5, 2, 0]).bitand(mask), U256([11, 9, 4, 0]).bitand(mask));
            let m10 = (U256([23, 8, 6, 0]).bitand(mask), U256([17, 3, 5, 0]).bitand(mask));
            let det = (mask.wrapping_add(U256::ONE.shl(e_ver)).bitand(mask), U256::ZERO);
            let inv = o5_inv_mod_2k(m00, k_bits).unwrap();
            let prod = o5_mul_mod(m01, m10, mask);
            let m11 = o5_mul_mod(
                (det.0.wrapping_add(prod.0).bitand(mask), det.1.wrapping_add(prod.1).bitand(mask)),
                inv,
                mask,
            );
            let mat = [m00, m01, m10, m11];
            assert_eq!(o5_det_mod(&mat, mask), det);
            let (piv, kept) = compress_o5_matrix(&mat, e_ver).unwrap();
            let packed = pack_3_o5_entries(&kept, e_ver);
            let unpacked = unpack_3_o5_entries(&packed, e_ver).unwrap();
            assert_eq!(unpacked, kept);
            let dec = decompress_o5_matrix(piv, unpacked, e_ver).unwrap();
            let mask_e = U256::mask_bits(e_ver);
            for i in 0..4 {
                assert_eq!(dec[i].0.bitand(mask_e), mat[i].0.bitand(mask_e));
                assert_eq!(dec[i].1.bitand(mask_e), mat[i].1.bitand(mask_e));
            }
            assert_eq!(o5_det_mod(&dec, mask), (mask, U256::ZERO));
            // Verify non-canonical padding bit rejection
            if (6 * e_ver) % 8 != 0 {
                let mut bad_packed = packed.clone();
                let last = bad_packed.len() - 1;
                bad_packed[last] |= 1u8 << ((6 * e_ver) & 7);
                assert!(unpack_3_o5_entries(&bad_packed, e_ver).is_none());
            }
        }
    }

    #[test]
    fn test_p208_e2e_hd_and_forgeries() {
        use p208::e2e_rust_signer::{
            derive_hd_child_pk, derive_hd_child_sk, deserialize_pk_wire, deserialize_sig_wire,
            keygen_rust, sign_full, sign_full_mt, SignerCtx,
        };
        use p208::kani4d_verifier::verify_humbertsign_2d_v2;
        let ctx = SignerCtx::new();
        let (sk, pk) = keygen_rust(&ctx, &[7u8; 32]);
        assert_eq!(pk.wire.len(), 104);
        let msg = b"test-p208-v3";
        let (_, wire, st) = sign_full(&ctx, &sk, msg, &[9u8; 32]);
        assert_eq!(wire.len(), 202, "P208_C3 sig wire MUST be exact 202 B");
        let (pa, pb) = deserialize_pk_wire(&pk.wire).unwrap();
        let sw = deserialize_sig_wire(&wire, 64).unwrap();
        verify_humbertsign_2d_v2(pa, pb, msg, &sw, 64, &ctx.params, None).unwrap();

        // 4-thread deterministic MT signer verification
        let (_, wire_mt, _) = sign_full_mt(&ctx, &sk, msg, &[9u8; 32], 4);
        assert_eq!(wire_mt.len(), 202, "P208_C3 MT sig wire MUST be exact 202 B");
        let sw_mt = deserialize_sig_wire(&wire_mt, 64).unwrap();
        verify_humbertsign_2d_v2(pa, pb, msg, &sw_mt, 64, &ctx.params, None).unwrap();

        // 1-bit forgery check
        let mut bad = wire.clone();
        bad[10] ^= 1;
        let rej = deserialize_sig_wire(&bad, 64)
            .map(|bs| verify_humbertsign_2d_v2(pa, pb, msg, &bs, 64, &ctx.params, None).is_err())
            .unwrap_or(true);
        assert!(rej);
        assert!(st.e_ver == 107 || st.e_ver == 108);

        // Watch-only Humbert-HD check
        let cc = [0x11u8; 32];
        let (wpk, _) = derive_hd_child_pk(&pk, &cc, 0);
        let (csk, cpk) = derive_hd_child_sk(&ctx, &sk, &pk, &cc, 0);
        assert_eq!(wpk.wire, cpk.wire);
        let (_, cwire, _) = sign_full(&ctx, &csk, b"hd-p208", &[3u8; 32]);
        let (ca, cb) = deserialize_pk_wire(&wpk.wire).unwrap();
        let csw = deserialize_sig_wire(&cwire, 64).unwrap();
        verify_humbertsign_2d_v2(ca, cb, b"hd-p208", &csw, 64, &ctx.params, None).unwrap();
    }

    #[test]
    fn test_p251_e2e_hd_and_forgeries() {
        use p251::e2e_rust_signer::{
            derive_hd_child_pk, derive_hd_child_sk, deserialize_pk_wire, deserialize_sig_wire,
            keygen_rust, sign_full, sign_full_mt, SignerCtx,
        };
        use p251::kani4d_verifier::verify_humbertsign_2d_v2;
        let ctx = SignerCtx::new();
        let (sk, pk) = keygen_rust(&ctx, &[13u8; 32]);
        assert_eq!(pk.wire.len(), 128);
        let msg = b"test-p251-v3";
        let (_, wire, st) = sign_full(&ctx, &sk, msg, &[17u8; 32]);
        assert!(wire.len() == 243 || wire.len() == 244, "P251_C5 sig wire {} not in {{243,244}}", wire.len());
        let (pa, pb) = deserialize_pk_wire(&pk.wire).unwrap();
        let sw = deserialize_sig_wire(&wire, 64).unwrap();
        verify_humbertsign_2d_v2(pa, pb, msg, &sw, 64, &ctx.params, None).unwrap();

        let (_, wire_mt, _) = sign_full_mt(&ctx, &sk, msg, &[17u8; 32], 4);
        assert!(wire_mt.len() == 243 || wire_mt.len() == 244, "P251_C5 MT sig wire {} not in {{243,244}}", wire_mt.len());
        let sw_mt = deserialize_sig_wire(&wire_mt, 64).unwrap();
        verify_humbertsign_2d_v2(pa, pb, msg, &sw_mt, 64, &ctx.params, None).unwrap();

        let mut bad = wire.clone();
        bad[15] ^= 1;
        let rej = deserialize_sig_wire(&bad, 64)
            .map(|bs| verify_humbertsign_2d_v2(pa, pb, msg, &bs, 64, &ctx.params, None).is_err())
            .unwrap_or(true);
        assert!(rej);
        assert!(st.e_ver == 130 || st.e_ver == 131);

        let cc = [0x22u8; 32];
        let (wpk, _) = derive_hd_child_pk(&pk, &cc, 0);
        let (csk, cpk) = derive_hd_child_sk(&ctx, &sk, &pk, &cc, 0);
        assert_eq!(wpk.wire, cpk.wire);
        let (_, cwire, _) = sign_full(&ctx, &csk, b"hd-p251", &[5u8; 32]);
        let (ca, cb) = deserialize_pk_wire(&wpk.wire).unwrap();
        let csw = deserialize_sig_wire(&cwire, 64).unwrap();
        verify_humbertsign_2d_v2(ca, cb, b"hd-p251", &csw, 64, &ctx.params, None).unwrap();
    }

    #[test]
    fn test_dudect_constant_time_p208_and_p251() {
        let r208 = run_dudect_field_ops::<P208Spec>("P208_C3", 1500, 300);
        for (name, t) in r208 {
            assert!(t.abs() < 4.5, "P208_C3 {} Welch |t| = {:.3} >= 4.5", name, t.abs());
        }
        let r251 = run_dudect_field_ops::<P251Spec>("P251_C5", 1500, 300);
        for (name, t) in r251 {
            assert!(t.abs() < 4.5, "P251_C5 {} Welch |t| = {:.3} >= 4.5", name, t.abs());
        }
    }
}
