#![forbid(unsafe_code)]

mod keccak;
mod humbert_core;

use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

use humbert_core::p208::e2e_rust_signer::{
    eval_cusp_o0_response, extract_secret_key_bases, keygen_rust, sign_full, sign_full_audit_v3,
    sign_full_audit_v4, CuspResponseRow, SecretKey, SigAuditRecord, SignerCtx,
};
use humbert_core::p208::h5_jac_weil::build_canonical_o5_basis;
use humbert_core::field_trait::FieldExt2;
use humbert_core::fp4_limb::Fp208_2;
use keccak::shake256_fixed;

fn derive_nonce(tag: &[u8], idx: u32) -> [u8; 32] {
    let mut buf = Vec::with_capacity(tag.len() + 4);
    buf.extend_from_slice(tag);
    buf.extend_from_slice(&idx.to_le_bytes());
    shake256_fixed::<32>(&buf)
}

fn make_msg(idx: u32) -> Vec<u8> {
    format!("msg_{}", idx).into_bytes()
}

fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0xf) as usize] as char);
    }
    s
}

fn serialize_record_824(r: &SigAuditRecord) -> [u8; 824] {
    let mut buf = [0u8; 824];
    let mut off = 0usize;
    let mut put = |src: &[u8]| {
        buf[off..off + src.len()].copy_from_slice(src);
        off += src.len();
    };
    put(&r.sig_idx.to_le_bytes());
    put(&(r.wire.len() as u16).to_le_bytes());
    put(&r.e_ver.to_le_bytes());
    put(&r.e_ch.to_le_bytes());
    put(&[
        r.hdr,
        r.piv,
        r.ch_factor,
        r.orient_idx,
        r.dual_step0_is4,
        r.strip_m,
        r.sign_restarts,
        if r.verify_ok { 1u8 } else { 0u8 },
        r.q_resp_a_mod16,
        r.q_resp_b_mod16,
    ]);
    put(&r.com_tries.to_le_bytes());
    put(&r.aux_tries.to_le_bytes());
    put(&r.gpv_tries.to_le_bytes());
    put(&r.com_rej_cap.to_le_bytes());
    put(&r.com_rej_qlap.to_le_bytes());
    put(&r.aux_rej_cap.to_le_bytes());
    put(&r.aux_rej_qlap.to_le_bytes());
    let fscalars = [
        r.nu_ratio_com,
        r.nu_ratio_com_raw_first,
        r.nu_ratio_aux,
        r.nu_ratio_aux_raw_first,
        r.nu_ratio_ch,
        r.q_resp_tr_over_sqrtp,
        r.q_resp_tr_bits,
        r.q_resp_norm_over_p,
        r.q_resp_norm_bits,
        r.q_resp_wedge_u,
        r.max_bstar_sq_over_sqrtp,
        r.total_ms,
    ];
    for v in fscalars {
        put(&v.to_le_bytes());
    }
    for v in r.gamma_ortho_8d {
        put(&v.to_le_bytes());
    }
    for v in r.gamma_z_8d {
        put(&v.to_le_bytes());
    }
    for v in r.m_decompressed_lo64 {
        put(&v.to_le_bytes());
    }
    for v in r.m_decompressed_norm_f64 {
        put(&v.to_le_bytes());
    }
    let mut wire_pad = [0u8; 216];
    let wlen = r.wire.len().min(216);
    wire_pad[..wlen].copy_from_slice(&r.wire[..wlen]);
    put(&wire_pad);
    put(&r.com_ab_bytes);
    put(&r.ch_ab_bytes);
    assert_eq!(off, 824);
    buf
}

fn serialize_cusp_224(r: &CuspResponseRow) -> [u8; 224] {
    let mut buf = [0u8; 224];
    let mut off = 0usize;
    let mut put = |src: &[u8]| {
        buf[off..off + src.len()].copy_from_slice(src);
        off += src.len();
    };
    put(&r.idx.to_le_bytes());
    put(&[if r.v3_ok { 1u8 } else { 0u8 }, if r.v4_ok { 1u8 } else { 0u8 }]);
    put(&r.v3_e_ver.to_le_bytes());
    put(&r.v4_gpv_tries.to_le_bytes());
    put(&0u32.to_le_bytes());
    let fs = [
        r.v3_tr_over_sqrtp,
        r.v3_tr_bits,
        r.v3_norm_over_p,
        r.v3_norm_bits,
        r.v3_wedge_u,
        r.v4_tr_over_sqrtp,
        r.v4_tr_bits,
        r.v4_norm_over_p,
        r.v4_norm_bits,
        r.v4_wedge_u,
    ];
    for v in fs {
        put(&v.to_le_bytes());
    }
    for v in r.v3_gamma_ortho_8d {
        put(&v.to_le_bytes());
    }
    for v in r.v4_gamma_ortho_8d {
        put(&v.to_le_bytes());
    }
    assert_eq!(off, 224);
    buf
}

fn fmt_f64_arr8(a: &[f64; 8]) -> String {
    let parts: Vec<String> = a.iter().map(|v| format!("{:.16e}", v)).collect();
    format!("[{}]", parts.join(", "))
}

fn fmt_f64_mat8(m: &[[f64; 8]; 8]) -> String {
    let rows: Vec<String> = m.iter().map(fmt_f64_arr8).collect();
    format!("[\n      {}\n    ]", rows.join(",\n      "))
}

fn write_records_bin(path: &PathBuf, recs: &[SigAuditRecord]) {
    let f = File::create(path).expect("create bin file");
    let mut w = BufWriter::new(f);
    for r in recs {
        w.write_all(&serialize_record_824(r)).expect("write record");
    }
    w.flush().expect("flush");
}

fn run_v4_dataset(
    label: &str,
    ctx: &SignerCtx,
    sk: &SecretKey,
    nonce_tag: &[u8],
    n: usize,
    n_threads: usize,
) -> (Vec<SigAuditRecord>, f64, usize, usize) {
    let t0 = Instant::now();
    let next_idx = AtomicUsize::new(0);
    let done_cnt = AtomicUsize::new(0);
    let results: Mutex<Vec<Option<SigAuditRecord>>> = Mutex::new(vec![None; n]);
    let report_step = (n / 10).max(1);

    std::thread::scope(|s| {
        for _ in 0..n_threads {
            s.spawn(|| {
                loop {
                    let i = next_idx.fetch_add(1, Ordering::Relaxed);
                    if i >= n {
                        break;
                    }
                    let msg = make_msg(i as u32);
                    let nonce = derive_nonce(nonce_tag, i as u32);
                    let rec = sign_full_audit_v4(ctx, sk, &msg, &nonce, i as u32, true);
                    {
                        let mut guard = results.lock().unwrap();
                        guard[i] = Some(rec);
                    }
                    let d = done_cnt.fetch_add(1, Ordering::Relaxed) + 1;
                    if d % report_step == 0 || d == n {
                        let el = t0.elapsed().as_secs_f64();
                        eprintln!(
                            "[{}] {:5}/{:5} ({:6.1}s, {:5.1} sig/s)",
                            label,
                            d,
                            n,
                            el,
                            (d as f64) / el.max(1e-6)
                        );
                    }
                }
            });
        }
    });

    let elapsed = t0.elapsed().as_secs_f64();
    let out: Vec<SigAuditRecord> = results
        .into_inner()
        .unwrap()
        .into_iter()
        .map(|o| o.unwrap())
        .collect();
    let n_ver_ok = out.iter().filter(|r| r.verify_ok).count();
    let n_restarts: usize = out.iter().map(|r| r.sign_restarts as usize).sum();
    (out, elapsed, n_ver_ok, n_restarts)
}

fn run_v3_dataset(
    label: &str,
    ctx: &SignerCtx,
    sk: &SecretKey,
    nonce_tag: &[u8],
    n: usize,
    n_threads: usize,
    capture_hch: bool,
) -> (Vec<SigAuditRecord>, Vec<Option<([humbert_core::o5_signer_core::Vec8; 8], usize)>>, f64) {
    let t0 = Instant::now();
    let bpk_107 = build_canonical_o5_basis(sk.pk_a, sk.pk_b, 107, &ctx.params)
        .expect("bpk 107");
    let bpk_108 = build_canonical_o5_basis(sk.pk_a, sk.pk_b, 108, &ctx.params)
        .expect("bpk 108");
    let next_idx = AtomicUsize::new(0);
    let done_cnt = AtomicUsize::new(0);
    let results: Mutex<Vec<Option<SigAuditRecord>>> = Mutex::new(vec![None; n]);
    let hch_list: Mutex<Vec<Option<([humbert_core::o5_signer_core::Vec8; 8], usize)>>> =
        Mutex::new(vec![None; n]);
    let report_step = (n / 5).max(1);

    std::thread::scope(|s| {
        for _ in 0..n_threads {
            s.spawn(|| {
                loop {
                    let i = next_idx.fetch_add(1, Ordering::Relaxed);
                    if i >= n {
                        break;
                    }
                    let msg = make_msg(i as u32);
                    let nonce = derive_nonce(nonce_tag, i as u32);
                    let (rec, h_ch, e_ch) =
                        sign_full_audit_v3(ctx, sk, &bpk_107, &bpk_108, &msg, &nonce, i as u32);
                    {
                        let mut guard = results.lock().unwrap();
                        guard[i] = Some(rec);
                    }
                    if capture_hch {
                        let mut hg = hch_list.lock().unwrap();
                        hg[i] = Some((h_ch, e_ch));
                    }
                    let d = done_cnt.fetch_add(1, Ordering::Relaxed) + 1;
                    if d % report_step == 0 || d == n {
                        let el = t0.elapsed().as_secs_f64();
                        eprintln!(
                            "[{}] {:5}/{:5} ({:6.1}s, {:5.1} sig/s)",
                            label,
                            d,
                            n,
                            el,
                            (d as f64) / el.max(1e-6)
                        );
                    }
                }
            });
        }
    });

    let elapsed = t0.elapsed().as_secs_f64();
    let out: Vec<SigAuditRecord> = results
        .into_inner()
        .unwrap()
        .into_iter()
        .map(|o| o.unwrap())
        .collect();
    let hchs = hch_list.into_inner().unwrap();
    (out, hchs, elapsed)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut out_dir = PathBuf::from("../output");
    let mut n_a: usize = 10_000;
    let mut n_b: usize = 2_000;
    let mut n_c: usize = 1_000;
    let mut n_threads: usize = std::thread::available_parallelism()
        .map(|v| v.get())
        .unwrap_or(8);
    let mut selftest_only = false;

    let mut idx = 1;
    while idx < args.len() {
        match args[idx].as_str() {
            "--out-dir" => {
                idx += 1;
                out_dir = PathBuf::from(&args[idx]);
            }
            "--n-a" => {
                idx += 1;
                n_a = args[idx].parse().expect("parse n-a");
            }
            "--n-b" => {
                idx += 1;
                n_b = args[idx].parse().expect("parse n-b");
            }
            "--n-c" => {
                idx += 1;
                n_c = args[idx].parse().expect("parse n-c");
            }
            "--threads" => {
                idx += 1;
                n_threads = args[idx].parse().expect("parse threads");
            }
            "--selftest-only" => {
                selftest_only = true;
            }
            other => {
                panic!("Unknown arg: {}", other);
            }
        }
        idx += 1;
    }

    fs::create_dir_all(&out_dir).expect("create out_dir");
    eprintln!("=== Track Z18 Rust HumbertSign-2D v4 (P208_C3) Red-Team Sampler ===");
    eprintln!(
        "Config: n_a={}, n_b={}, n_c={}, threads={}, out_dir={}",
        n_a,
        n_b,
        n_c,
        n_threads,
        out_dir.display()
    );

    let t_init = Instant::now();
    let ctx = SignerCtx::new();
    let seed_sk1 = [0x11u8; 32];
    let seed_sk2 = [0x22u8; 32];
    let (sk1, pk1) = keygen_rust(&ctx, &seed_sk1);
    let (sk2, pk2) = keygen_rust(&ctx, &seed_sk2);
    eprintln!(
        "Initialized SignerCtx + SK_1 + SK_2 in {:.2}s (pk1={}..{}, pk2={}..{})",
        t_init.elapsed().as_secs_f64(),
        hex_encode(&pk1.wire[..6]),
        hex_encode(&pk1.wire[pk1.wire.len() - 4..]),
        hex_encode(&pk2.wire[..6]),
        hex_encode(&pk2.wire[pk2.wire.len() - 4..]),
    );

    // 1. Strict bit-exact parity self-test between unmodified `sign_full` and `sign_full_audit_v4`
    eprintln!("Running bit-exact parity self-test (5 signatures)...");
    let t_st = Instant::now();
    for i in 0..5u32 {
        let msg = make_msg(i);
        let nonce = derive_nonce(b"Z18-ParitySelfTest|", i);
        let (_s_orig, w_orig, _t_orig) = sign_full(&ctx, &sk1, &msg, &nonce);
        let rec = sign_full_audit_v4(&ctx, &sk1, &msg, &nonce, i, true);
        assert_eq!(w_orig.len(), 215, "P208_C3 v4 sig must be 215 bytes");
        assert_eq!(
            w_orig, rec.wire,
            "Audit wrapper MUST produce bit-identical 215-byte wire signature to unmodified sign_full!"
        );
        assert!(rec.verify_ok, "Stateless verifier must accept sig {}", i);
        assert_eq!(rec.e_ver, 125, "v4 must lock e_ver == 125");
        let n_sq: f64 = rec.gamma_ortho_8d.iter().map(|v| v * v).sum();
        let rel_err = (n_sq - rec.q_resp_tr_over_sqrtp).abs() / rec.q_resp_tr_over_sqrtp;
        assert!(rel_err < 1e-10, "Isometry error too large: {}", rel_err);
    }
    eprintln!(
        "PASS: 5/5 bit-identical parity + stateless verify + 8D isometry (<1e-10) in {:.2}s ({:.1} ms/sig 1T)",
        t_st.elapsed().as_secs_f64(),
        (t_st.elapsed().as_secs_f64() * 1000.0) / 10.0
    );

    // Extract secret key 8D LLL basis vectors (I_sk and O_sk) for Nguyen-Regev alignment test
    let ((sk1_isk_dirs, sk1_isk_nsq), (sk1_osk_dirs, sk1_osk_nsq)) =
        extract_secret_key_bases(&ctx, &sk1);
    let ((sk2_isk_dirs, sk2_isk_nsq), (sk2_osk_dirs, sk2_osk_nsq)) =
        extract_secret_key_bases(&ctx, &sk2);

    let keys_meta_json = format!(
        r#"{{
  "profile": "P208_C3",
  "p_dec": "{}",
  "e_com": {},
  "e_ver_v4": {},
  "nu_ratio_cap": {:.6},
  "c_gs_nist64": 131072.0,
  "s_fac_renyi64": 1.1998605167205122,
  "s_over_p14": {:.16e},
  "sk1": {{
    "seed_hex": "{}",
    "pk_wire_hex": "{}",
    "e_sk": {},
    "i_sk_lll_unit_dirs": {},
    "i_sk_lll_norms_sq_over_sqrtp": {},
    "o_sk_lll_unit_dirs": {},
    "o_sk_lll_norms_sq_over_sqrtp": {}
  }},
  "sk2": {{
    "seed_hex": "{}",
    "pk_wire_hex": "{}",
    "e_sk": {},
    "i_sk_lll_unit_dirs": {},
    "i_sk_lll_norms_sq_over_sqrtp": {},
    "o_sk_lll_unit_dirs": {},
    "o_sk_lll_norms_sq_over_sqrtp": {}
  }}
}}
"#,
        Fp208_2::P_DEC,
        Fp208_2::E_COM,
        Fp208_2::E_VER_BASE,
        Fp208_2::NU_RATIO_CAP,
        1.199_860_516_720_512_2f64 * (131_072.0f64).sqrt(),
        hex_encode(&seed_sk1),
        hex_encode(&pk1.wire),
        sk1.e_sk,
        fmt_f64_mat8(&sk1_isk_dirs),
        fmt_f64_arr8(&sk1_isk_nsq),
        fmt_f64_mat8(&sk1_osk_dirs),
        fmt_f64_arr8(&sk1_osk_nsq),
        hex_encode(&seed_sk2),
        hex_encode(&pk2.wire),
        sk2.e_sk,
        fmt_f64_mat8(&sk2_isk_dirs),
        fmt_f64_arr8(&sk2_isk_nsq),
        fmt_f64_mat8(&sk2_osk_dirs),
        fmt_f64_arr8(&sk2_osk_nsq),
    );
    fs::write(out_dir.join("keys_meta.json"), keys_meta_json).expect("write keys_meta.json");

    if selftest_only {
        eprintln!("--selftest-only complete.");
        return;
    }

    // 2. Dataset A: n_a real compiled Rust v4 signatures under SK_1
    let (recs_a, el_a, ver_a, rest_a) =
        run_v4_dataset("Dataset A (v4 SK_1)", &ctx, &sk1, b"Z18-Nonce-A-SK1|", n_a, n_threads);
    assert_eq!(ver_a, n_a, "All Dataset A signatures must verify!");
    write_records_bin(&out_dir.join("dataset_a_v4_sk1.bin"), &recs_a);

    // 3. Dataset B: n_b real compiled Rust v4 signatures under SK_2
    let (recs_b, el_b, ver_b, rest_b) =
        run_v4_dataset("Dataset B (v4 SK_2)", &ctx, &sk2, b"Z18-Nonce-B-SK2|", n_b, n_threads);
    assert_eq!(ver_b, n_b, "All Dataset B signatures must verify!");
    write_records_bin(&out_dir.join("dataset_b_v4_sk2.bin"), &recs_b);

    // 4. Dataset C1: n_c real compiled Rust v3 (plain LLL) signatures under SK_1
    let (recs_c1, hchs_c1, el_c1) =
        run_v3_dataset("Dataset C1 (v3 SK_1)", &ctx, &sk1, b"Z18-Nonce-C1-SK1|", n_c, n_threads, true);
    write_records_bin(&out_dir.join("dataset_c1_v3_sk1.bin"), &recs_c1);

    // 5. Dataset C2: n_c real compiled Rust v3 (plain LLL) signatures under SK_2
    let (recs_c2, _hchs_c2, el_c2) =
        run_v3_dataset("Dataset C2 (v3 SK_2)", &ctx, &sk2, b"Z18-Nonce-C2-SK2|", n_c, n_threads, false);
    write_records_bin(&out_dir.join("dataset_c2_v3_sk2.bin"), &recs_c2);

    // 6. Dataset D: Track Z1 Extreme Cusp Key O_0 positive control on the n_c real challenge ideals
    let t_d0 = Instant::now();
    let cusp_next = AtomicUsize::new(0);
    let cusp_rows: Mutex<Vec<Option<CuspResponseRow>>> = Mutex::new(vec![None; n_c]);
    std::thread::scope(|s| {
        for _ in 0..n_threads {
            s.spawn(|| {
                loop {
                    let i = cusp_next.fetch_add(1, Ordering::Relaxed);
                    if i >= n_c {
                        break;
                    }
                    let (ref h_ch, e_ch) = hchs_c1[i].as_ref().unwrap();
                    let gseed = derive_nonce(b"Z18-CuspO0-GPV|", i as u32);
                    let row = eval_cusp_o0_response(&ctx, h_ch, *e_ch, &gseed, i as u32);
                    let mut guard = cusp_rows.lock().unwrap();
                    guard[i] = Some(row);
                }
            });
        }
    });
    let el_d = t_d0.elapsed().as_secs_f64();
    let cusp_out: Vec<CuspResponseRow> = cusp_rows
        .into_inner()
        .unwrap()
        .into_iter()
        .map(|o| o.unwrap())
        .collect();
    let cusp_v3_ok = cusp_out.iter().filter(|r| r.v3_ok).count();
    let cusp_v4_ok = cusp_out.iter().filter(|r| r.v4_ok).count();
    {
        let f = File::create(out_dir.join("dataset_d_cusp_o0.bin")).expect("create cusp bin");
        let mut w = BufWriter::new(f);
        for r in &cusp_out {
            w.write_all(&serialize_cusp_224(r)).expect("write cusp");
        }
        w.flush().expect("flush cusp");
    }
    eprintln!(
        "[Dataset D (O_0 cusp)] {}/{} v3_ok, {}/{} v4_ok in {:.2}s",
        cusp_v3_ok, n_c, cusp_v4_ok, n_c, el_d
    );

    let summary_json = format!(
        r#"{{
  "profile": "P208_C3",
  "threads": {},
  "record_bytes": 824,
  "cusp_row_bytes": 224,
  "parity_selftest_passed": true,
  "dataset_a_v4_sk1": {{
    "count": {},
    "verified_ok": {},
    "sign_restarts": {},
    "wall_secs": {:.3},
    "sigs_per_sec": {:.3}
  }},
  "dataset_b_v4_sk2": {{
    "count": {},
    "verified_ok": {},
    "sign_restarts": {},
    "wall_secs": {:.3},
    "sigs_per_sec": {:.3}
  }},
  "dataset_c1_v3_sk1": {{
    "count": {},
    "wall_secs": {:.3},
    "sigs_per_sec": {:.3}
  }},
  "dataset_c2_v3_sk2": {{
    "count": {},
    "wall_secs": {:.3},
    "sigs_per_sec": {:.3}
  }},
  "dataset_d_cusp_o0": {{
    "count": {},
    "v3_ok": {},
    "v4_ok": {},
    "wall_secs": {:.3}
  }},
  "total_wall_secs": {:.3}
}}
"#,
        n_threads,
        n_a, ver_a, rest_a, el_a, (n_a as f64) / el_a.max(1e-6),
        n_b, ver_b, rest_b, el_b, (n_b as f64) / el_b.max(1e-6),
        n_c, el_c1, (n_c as f64) / el_c1.max(1e-6),
        n_c, el_c2, (n_c as f64) / el_c2.max(1e-6),
        n_c, cusp_v3_ok, cusp_v4_ok, el_d,
        el_a + el_b + el_c1 + el_c2 + el_d
    );
    fs::write(out_dir.join("generation_summary.json"), summary_json)
        .expect("write generation_summary.json");
    eprintln!("=== ALL DATASETS GENERATED SUCCESSFULLY ===");
}
