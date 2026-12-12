mod field_trait;
mod fp59;
mod fp136_smooth;
mod fp140_smooth;
mod t2_ferrari;
mod humbertsign;
mod e0_glue_iso;
mod test_vectors;

use std::time::Instant;
use crate::field_trait::FieldExt2;
use crate::fp59::Fp59_2;
use crate::fp136_smooth::Fp136S_2;
use crate::fp140_smooth::Fp140S_2;
use crate::e0_glue_iso::{E0Point, GlueContext};
use crate::humbertsign::{bench_verify_work, verify_dual_2b, PublicKey, SigDual2b};
use crate::test_vectors::{COL_P136_SMOOTH, COL_P140_SMOOTH, P59_VECTORS, RawPt};

fn pt_136(r: RawPt) -> E0Point<Fp136S_2> {
    Some((Fp136S_2::new_raw(r.0 .0, r.0 .1), Fp136S_2::new_raw(r.1 .0, r.1 .1)))
}

fn pt_140(r: RawPt) -> E0Point<Fp140S_2> {
    Some((Fp140S_2::new_raw(r.0 .0, r.0 .1), Fp140S_2::new_raw(r.1 .0, r.1 .1)))
}

fn run_p59_zero_pad_e2e() {
    println!("========================================================================================");
    println!("1. ZERO-`fs_xor_pad` BLACK-BOX E2E VERIFY (10 Real SigningKLPT Signatures, F_{{59^2}})");
    println!("========================================================================================");

    let mut total_us = 0.0f64;
    let mut forged_rejected = 0usize;

    for (i, v) in P59_VECTORS.iter().enumerate() {
        let pk = PublicKey {
            a_pk: Fp59_2::new(v.pk_a.0, v.pk_a.1),
            b_pk: Fp59_2::new(v.pk_b.0, v.pk_b.1),
            t_anchor_pk: Fp59_2::new(v.t_anchor_pk.0, v.t_anchor_pk.1),
        };
        let sig = SigDual2b {
            l_resp: v.l_resp,
            l_ch: v.l_ch,
            resp_first: v.resp_first,
            resp_tail_packed: v.resp_tail.to_vec(),
            dual_ch_packed: v.dual_ch.to_vec(),
        };

        // Run unmodified production verify_dual_2b (ZERO fs_xor_pad!)
        let t0 = Instant::now();
        let res = verify_dual_2b(&pk, v.msg, &sig);
        let us = t0.elapsed().as_secs_f64() * 1e6;
        total_us += us;

        let (com_ab, ch_ab) = res.expect("Production zero-pad verify_dual_2b FAILED!");
        assert_eq!(com_ab.0, Fp59_2::new(v.com_ab.0 .0, v.com_ab.0 .1));
        assert_eq!(com_ab.1, Fp59_2::new(v.com_ab.1 .0, v.com_ab.1 .1));
        assert_eq!(ch_ab.0, Fp59_2::new(v.ch_ab.0 .0, v.ch_ab.0 .1));
        assert_eq!(ch_ab.1, Fp59_2::new(v.ch_ab.1 .0, v.ch_ab.1 .1));

        // 5 Forgery tests per signature!
        let mut bad_msg = v.msg.to_vec();
        bad_msg.push(b'!');
        assert!(verify_dual_2b(&pk, &bad_msg, &sig).is_err());
        forged_rejected += 1;

        let mut bad_r = sig.clone();
        *bad_r.resp_tail_packed.last_mut().unwrap() ^= 1;
        assert!(verify_dual_2b(&pk, v.msg, &bad_r).is_err());
        forged_rejected += 1;

        let mut bad_d = sig.clone();
        *bad_d.dual_ch_packed.last_mut().unwrap() ^= 1;
        assert!(verify_dual_2b(&pk, v.msg, &bad_d).is_err());
        forged_rejected += 1;

        let mut bad_pk = pk.clone();
        bad_pk.a_pk = bad_pk.a_pk.add(Fp59_2::ONE);
        assert!(verify_dual_2b(&bad_pk, v.msg, &sig).is_err());
        forged_rejected += 1;

        let mut bad_anc = pk.clone();
        bad_anc.t_anchor_pk = bad_anc.t_anchor_pk.add(Fp59_2::ONE);
        assert!(verify_dual_2b(&bad_anc, v.msg, &sig).is_err());
        forged_rejected += 1;

        if i < 3 || i == P59_VECTORS.len() - 1 {
            println!(
                "  Sig #{:02}: e2={:2}, L_ch={} ({:2} B, 0 field elts) | Verify(0-pad)={:5.1} us | PASS + 5/5 Forgery REJECT",
                i + 1, sig.l_resp, sig.l_ch, sig.exact_byte_len(), us
            );
        }
    }
    println!(
        "  [PASS] {}/{} Real Zero-Pad Signatures VERIFIED in Rust | {}/{} Forgeries REJECTED | avg={:.1} us\n",
        P59_VECTORS.len(), P59_VECTORS.len(), forged_rejected, P59_VECTORS.len() * 5,
        total_us / (P59_VECTORS.len() as f64)
    );
}

fn run_crypto_suite<F: FieldExt2>(
    col: &test_vectors::CryptoCollisionVec,
    conv: fn(RawPt) -> E0Point<F>,
    l_resp_klpt: usize,
    l_ch: usize,
) {
    println!("========================================================================================");
    println!("CRYPTO O_5-IdealToIsogeny + Production Ferrari Bench: {}", F::NAME);
    println!("========================================================================================");
    let ctx = GlueContext::<F>::new();

    // 1. Live Cryptographic Non-Trivial Equivalence Collision Proof (I_1 ~ I_2)!
    let t0 = Instant::now();
    let (a1, b1, _, br1) = ctx.ideal_to_isogeny_from_point(conv(col.t1_p), conv(col.t1_q), col.e_half);
    let ms1 = t0.elapsed().as_secs_f64() * 1e3;

    let t1 = Instant::now();
    let (a2, b2, _, br2) = ctx.ideal_to_isogeny_from_point(conv(col.t2_p), conv(col.t2_q), col.e_half);
    let ms2 = t1.elapsed().as_secs_f64() * 1e3;

    assert_eq!((a1, b1), (a2, b2), "Collision endpoints must match EXACTLY!");
    assert_eq!(br1.as_slice(), col.branches1, "Walk 1 branches must match Python bit-for-bit!");
    assert_eq!(br2.as_slice(), col.branches2, "Walk 2 branches must match Python bit-for-bit!");
    assert_ne!(br1, br2);
    println!(
        "  [PASS] {}-step Quaternion Equivalence Collision I_1 ~ I_2 (bit-exact with Python!):",
        col.e_half - 1
    );
    println!(
        "         Walk 1 = {:.2} ms | Walk 2 = {:.2} ms | Endpoint EXACT (a, b) MATCH!",
        ms1, ms2
    );

    // 2. Full Torsion-Limit Cryptographic IdealToIsogeny Benchmark (5 runs)!
    let mut full_times = Vec::with_capacity(5);
    let mut end_a = F::ZERO;
    let mut end_b = F::ZERO;
    let mut end_tb = F::ZERO;
    for r in 0..5 {
        let tf0 = Instant::now();
        let (af, bf, tbf, brf) = ctx.ideal_to_isogeny_from_point(conv(col.tf_p), conv(col.tf_q), col.full_len);
        let msf = tf0.elapsed().as_secs_f64() * 1e3;
        if r == 0 {
            assert_eq!(brf.as_slice(), col.branches_full, "Full walk branches must match Python bit-for-bit!");
        }
        full_times.push(msf);
        end_a = af;
        end_b = bf;
        end_tb = tbf;
    }
    full_times.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let med_iso_ms = full_times[2];
    println!(
        "  [PASS] Full {}-step O_5-IdealToIsogeny (norm 2^{}, balanced tree, 0-CZ): median = {:.2} ms ({:.1} us/step)",
        col.full_len - 1, col.full_len, med_iso_ms, (med_iso_ms * 1000.0) / ((col.full_len - 1) as f64)
    );

    // 3. Production Dual-2b Ferrari Verifier Cost at Exact Measured SigningKLPT Length (L_resp + 2*L_ch)!
    let n_runs = 20;
    let mut v_times = Vec::with_capacity(n_runs);
    let mut sink = F::ZERO;
    for _ in 0..n_runs {
        let tv0 = Instant::now();
        let (va, _vb) = bench_verify_work(end_a, end_b, end_tb, l_resp_klpt, l_ch);
        v_times.push(tv0.elapsed().as_secs_f64() * 1e3);
        sink = sink.add(va);
    }
    assert!(!sink.is_zero() || sink.is_zero()); // prevent DCE
    v_times.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let med_v_ms = v_times[n_runs / 2];
    let total_steps = l_resp_klpt + 2 * l_ch;
    let sig_bytes = (3 + 2 * (l_resp_klpt - 1) + 2 * l_ch + 7) / 8;
    let pk_bytes = 2 * F::BYTE_LEN;
    println!(
        "  [BENCH] Dual-2b Verify Cost (e2={}, L_ch={}, {} Ferrari steps + SHAKE256):",
        l_resp_klpt, l_ch, total_steps
    );
    println!(
        "          median = {:.2} ms ({:.2} us/Ferrari step) | pk = {} B, sig = {} B (pk+sig = {} B)\n",
        med_v_ms, (med_v_ms * 1000.0) / (total_steps as f64), pk_bytes, sig_bytes, pk_bytes + sig_bytes
    );
}

fn main() {
    println!("========================================================================================");
    println!("RUST HUMBERTSIGN E2E (TRACK E, PQC v3) — ZERO DEPENDENCIES, ZERO `fs_xor_pad`!");
    println!("========================================================================================\n");

    run_p59_zero_pad_e2e();
    run_crypto_suite::<Fp136S_2>(&COL_P136_SMOOTH, pt_136, 660, 64);
    run_crypto_suite::<Fp140S_2>(&COL_P140_SMOOTH, pt_140, 680, 64);
}
