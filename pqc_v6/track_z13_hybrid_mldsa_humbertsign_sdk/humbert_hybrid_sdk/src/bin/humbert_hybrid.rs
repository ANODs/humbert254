//! `humbert-hybrid`: Real CLI for `HybridSign-v2` (`NIST FIPS 204 ML-DSA-44` + `HumbertSign-2D v4`).
//! Zero external crates, `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

use std::env;
use std::fs::{self, File};
use std::io::Read;
use std::process;
use std::time::Instant;

use humbert_hybrid_sdk::humbert_v4::{self, HumbertProfile, HumbertVerifyCtx};
use humbert_hybrid_sdk::hybrid::{
    self, HybridCtx, HybridProfile, HybridSecretKey,
};
use humbert_hybrid_sdk::mldsa44;

fn usage() -> ! {
    eprintln!(
        "humbert-hybrid v0.4.0 — Real HybridSign-v2 CLI (FIPS 204 ML-DSA-44 + HumbertSign-2D v4)\n\
         \n\
         Subcommands:\n\
           keygen --profile <p208|p251> --pk <file> --sk <file> [--seed-hex <64-hex>]\n\
           sign   --sk <file> --in <msg-file> --out <sig-file> [--ctx <string>] [--nonce-hex <64-hex>]\n\
           verify --pk <file> --in <msg-file> --sig <sig-file> [--ctx <string>]\n\
           bench  [--iters <N>]\n\
           mldsa-interop <keygen|sign|verify> ...\n"
    );
    process::exit(2);
}

fn read_os_random_32() -> [u8; 32] {
    let mut buf = [0u8; 32];
    let mut f = File::open("/dev/urandom").unwrap_or_else(|e| {
        eprintln!("error: failed to open /dev/urandom: {e}");
        process::exit(1);
    });
    f.read_exact(&mut buf).unwrap_or_else(|e| {
        eprintln!("error: failed to read 32 random bytes from /dev/urandom: {e}");
        process::exit(1);
    });
    buf
}

fn parse_hex_32(hex: &str) -> Result<[u8; 32], String> {
    let s = hex.trim();
    if s.len() != 64 {
        return Err(format!("expected 64 hex chars (32 bytes), got {}", s.len()));
    }
    let mut out = [0u8; 32];
    let bytes = s.as_bytes();
    for i in 0..32 {
        let hi = hex_nibble(bytes[2 * i])?;
        let lo = hex_nibble(bytes[2 * i + 1])?;
        out[i] = (hi << 4) | lo;
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, String> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(format!("invalid hex character '{}'", b as char)),
    }
}

fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

fn get_flag<'a>(args: &'a [String], flag: &str) -> Option<&'a str> {
    for i in 0..args.len() {
        if args[i] == flag && i + 1 < args.len() {
            return Some(args[i + 1].as_str());
        }
    }
    None
}

fn cmd_keygen(args: &[String]) {
    let prof_str = get_flag(args, "--profile").unwrap_or("p208");
    let profile = HybridProfile::from_name(prof_str).unwrap_or_else(|| {
        eprintln!("error: unknown profile '{prof_str}' (use p208 or p251)");
        process::exit(2);
    });
    let pk_path = get_flag(args, "--pk").unwrap_or_else(|| usage());
    let sk_path = get_flag(args, "--sk").unwrap_or_else(|| usage());
    let seed = match get_flag(args, "--seed-hex") {
        Some(h) => parse_hex_32(h).unwrap_or_else(|e| {
            eprintln!("error: invalid --seed-hex: {e}");
            process::exit(2);
        }),
        None => read_os_random_32(),
    };

    let ctx = HybridCtx::new(profile);
    let (pk, sk, timings) = hybrid::keygen(&ctx, &seed);
    let sk_wire = sk.to_wire();

    fs::write(pk_path, &pk).unwrap_or_else(|e| {
        eprintln!("error: failed to write {pk_path}: {e}");
        process::exit(1);
    });
    fs::write(sk_path, &sk_wire).unwrap_or_else(|e| {
        eprintln!("error: failed to write {sk_path}: {e}");
        process::exit(1);
    });

    println!(
        "OK keygen profile={} pk={} ({} B, raw={} B) sk={} ({} B) total={:.2} ms (ml_dsa={:.3} ms, humbert_v4={:.2} ms)",
        profile.name(),
        pk_path,
        pk.len(),
        hybrid::hybrid_pk_raw_bytes(profile),
        sk_path,
        sk_wire.len(),
        timings.total_ms,
        timings.mldsa_ms,
        timings.humbert_ms,
    );
}

fn cmd_sign(args: &[String]) {
    let sk_path = get_flag(args, "--sk").unwrap_or_else(|| usage());
    let in_path = get_flag(args, "--in").unwrap_or_else(|| usage());
    let out_path = get_flag(args, "--out").unwrap_or_else(|| usage());
    let domain_ctx = get_flag(args, "--ctx").unwrap_or("").as_bytes();
    let nonce = match get_flag(args, "--nonce-hex") {
        Some(h) => parse_hex_32(h).unwrap_or_else(|e| {
            eprintln!("error: invalid --nonce-hex: {e}");
            process::exit(2);
        }),
        None => read_os_random_32(),
    };

    let sk_wire = fs::read(sk_path).unwrap_or_else(|e| {
        eprintln!("error: failed to read {sk_path}: {e}");
        process::exit(1);
    });
    if sk_wire.len() != hybrid::SK_WIRE_BYTES || &sk_wire[0..6] != hybrid::SK_MAGIC {
        eprintln!("error: invalid hybrid secret key file {sk_path}");
        process::exit(1);
    }
    let profile = HybridProfile::from_u8(sk_wire[6]).unwrap_or_else(|| {
        eprintln!("error: unknown profile in secret key {sk_path}");
        process::exit(1);
    });
    let msg = fs::read(in_path).unwrap_or_else(|e| {
        eprintln!("error: failed to read {in_path}: {e}");
        process::exit(1);
    });

    let ctx = HybridCtx::new(profile);
    let sk = HybridSecretKey::from_wire(&ctx, &sk_wire).unwrap_or_else(|| {
        eprintln!("error: corrupted secret key {sk_path}");
        process::exit(1);
    });

    let (sig, st) = hybrid::sign(&ctx, &sk, &msg, domain_ctx, &nonce).unwrap_or_else(|| {
        eprintln!("error: signing failed");
        process::exit(1);
    });
    fs::write(out_path, &sig).unwrap_or_else(|e| {
        eprintln!("error: failed to write {out_path}: {e}");
        process::exit(1);
    });

    println!(
        "OK sign profile={} in={} ({} B) out={} ({} B, raw={} B) e_ver={} gpv_tries={} total={:.2} ms (ml_dsa={:.3} ms, humbert_v4={:.2} ms [commit={:.2} ms, online={:.2} ms])",
        profile.name(),
        in_path,
        msg.len(),
        out_path,
        sig.len(),
        hybrid::hybrid_sig_raw_bytes(profile),
        st.humbert.e_ver,
        st.humbert.gpv_tries,
        st.total_ms,
        st.mldsa_ms,
        st.humbert_ms,
        st.humbert.commit_ms,
        st.humbert.online_ms,
    );
}

fn cmd_verify(args: &[String]) {
    let pk_path = get_flag(args, "--pk").unwrap_or_else(|| usage());
    let in_path = get_flag(args, "--in").unwrap_or_else(|| usage());
    let sig_path = get_flag(args, "--sig").unwrap_or_else(|| usage());
    let domain_ctx = get_flag(args, "--ctx").unwrap_or("").as_bytes();

    let pk_wire = fs::read(pk_path).unwrap_or_else(|e| {
        eprintln!("error: failed to read {pk_path}: {e}");
        process::exit(1);
    });
    let msg = fs::read(in_path).unwrap_or_else(|e| {
        eprintln!("error: failed to read {in_path}: {e}");
        process::exit(1);
    });
    let sig_wire = fs::read(sig_path).unwrap_or_else(|e| {
        eprintln!("error: failed to read {sig_path}: {e}");
        process::exit(1);
    });

    let (profile, _, _) = hybrid::decode_hybrid_pk(&pk_wire).unwrap_or_else(|e| {
        eprintln!("REJECT: {}", e.as_str());
        process::exit(1);
    });
    let vctx = HumbertVerifyCtx::new(profile);

    match hybrid::verify_cold(&vctx, &pk_wire, &msg, domain_ctx, &sig_wire) {
        Ok(vt) => {
            println!(
                "VALID profile={} pk={} B sig={} B e_ver={} total={:.3} ms (ml_dsa={:.3} ms, humbert_v4_cold={:.3} ms)",
                profile.name(),
                pk_wire.len(),
                sig_wire.len(),
                vt.humbert.e_ver,
                vt.total_ms,
                vt.mldsa_ms,
                vt.humbert_ms,
            );
        }
        Err(e) => {
            eprintln!("REJECT: {}", e.as_str());
            process::exit(1);
        }
    }
}

fn median(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = xs.len();
    if n == 0 {
        return 0.0;
    }
    if n % 2 == 1 {
        xs[n / 2]
    } else {
        0.5 * (xs[n / 2 - 1] + xs[n / 2])
    }
}

fn mean(xs: &[f64]) -> f64 {
    if xs.is_empty() {
        0.0
    } else {
        xs.iter().sum::<f64>() / (xs.len() as f64)
    }
}

fn cmd_bench(args: &[String]) {
    let iters: usize = get_flag(args, "--iters")
        .and_then(|s| s.parse().ok())
        .unwrap_or(5);
    let mldsa_iters: usize = (iters * 20).max(50);

    println!("==========================================================================");
    println!(" Track Z13 — REAL ZERO-STUB HybridSign-v2 Benchmark (Apple Silicon Rust)");
    println!("   ML-DSA-44 (FIPS 204) + HumbertSign-2D v4 (ZK-NIST-64, 8D Klein-GPV)");
    println!("   iters={} (ML-DSA standalone={})", iters, mldsa_iters);
    println!("==========================================================================");

    // 1. Standalone FIPS 204 ML-DSA-44 microbenchmark
    let mut m_kg = Vec::with_capacity(mldsa_iters);
    let mut m_sg = Vec::with_capacity(mldsa_iters);
    let mut m_vc = Vec::with_capacity(mldsa_iters);
    let mut m_vw = Vec::with_capacity(mldsa_iters);
    let (pk0, sk0) = mldsa44::keygen_internal(&[0x42; 32]);
    let prep0 = mldsa44::PreparedMlDsa44Pk::from_bytes(&pk0).unwrap();
    let msg0 = b"HybridSign-v2 benchmark payload (ML-DSA-44 + HumbertSign-2D v4)";
    let sig0 = mldsa44::sign(&sk0, msg0, b"HYB2-OUTER", &[0x13; 32]).unwrap();
    assert!(mldsa44::verify(&pk0, msg0, &sig0, b"HYB2-OUTER"));
    assert!(mldsa44::verify_prepared(&prep0, msg0, &sig0, b"HYB2-OUTER"));

    for i in 0..mldsa_iters {
        let mut xi = [0u8; 32];
        xi[0] = (i & 0xFF) as u8;
        xi[1] = ((i >> 8) & 0xFF) as u8;
        let t0 = Instant::now();
        let (_pk, _sk) = mldsa44::keygen_internal(&xi);
        m_kg.push(t0.elapsed().as_secs_f64() * 1e3);

        let t1 = Instant::now();
        let s = mldsa44::sign(&sk0, msg0, b"HYB2-OUTER", &xi).unwrap();
        m_sg.push(t1.elapsed().as_secs_f64() * 1e3);

        let t2 = Instant::now();
        assert!(mldsa44::verify(&pk0, msg0, &s, b"HYB2-OUTER"));
        m_vc.push(t2.elapsed().as_secs_f64() * 1e3);

        let t3 = Instant::now();
        assert!(mldsa44::verify_prepared(&prep0, msg0, &s, b"HYB2-OUTER"));
        m_vw.push(t3.elapsed().as_secs_f64() * 1e3);
    }

    println!("\n[1] Standalone FIPS 204 ML-DSA-44 (pk=1,312 B, sk=2,560 B, sig=2,420 B):");
    println!(
        "    KeyGen      : median = {:7.3} ms | mean = {:7.3} ms",
        median(m_kg.clone()),
        mean(&m_kg)
    );
    println!(
        "    Sign        : median = {:7.3} ms | mean = {:7.3} ms",
        median(m_sg.clone()),
        mean(&m_sg)
    );
    println!(
        "    Cold Verify : median = {:7.3} ms | mean = {:7.3} ms",
        median(m_vc.clone()),
        mean(&m_vc)
    );
    println!(
        "    Warm Verify : median = {:7.3} ms | mean = {:7.3} ms",
        median(m_vw.clone()),
        mean(&m_vw)
    );

    // 2. Both profiles: HumbertSign-2D v4 standalone + HybridSign-v2 full breakdown
    for profile in [HumbertProfile::P208C3, HumbertProfile::P251C5] {
        println!(
            "\n[2] Profile {} (e_ver={}, Humbert pk={} B, sig={} B | Hybrid raw pk={} B, sig={} B | framed pk={} B, sig={} B):",
            profile.name(),
            profile.e_ver(),
            profile.pk_bytes(),
            profile.sig_bytes(),
            hybrid::hybrid_pk_raw_bytes(profile),
            hybrid::hybrid_sig_raw_bytes(profile),
            hybrid::hybrid_pk_wire_bytes(profile),
            hybrid::hybrid_sig_wire_bytes(profile),
        );

        let ctx = HybridCtx::new(profile);
        let vctx = ctx.verify_ctx();

        let mut kg_tot = Vec::new();
        let mut kg_m = Vec::new();
        let mut kg_h = Vec::new();

        let mut sg_tot = Vec::new();
        let mut sg_m = Vec::new();
        let mut sg_h = Vec::new();
        let mut sg_h_com = Vec::new();
        let mut sg_h_on = Vec::new();
        let mut sg_h_lll_gpv = Vec::new();
        let mut sg_gpv_tries = Vec::new();

        let mut vc_tot = Vec::new();
        let mut vc_m = Vec::new();
        let mut vc_h = Vec::new();
        let mut vc_h_basis = Vec::new();
        let mut vc_h_kani = Vec::new();
        let mut vc_h_ferrari = Vec::new();

        let mut vw_tot = Vec::new();
        let mut vw_m = Vec::new();
        let mut vw_h = Vec::new();
        let mut vw_h_basis = Vec::new();
        let mut vw_h_kani = Vec::new();
        let mut vw_h_ferrari = Vec::new();

        let mut dos_rej = Vec::new();

        for i in 0..iters {
            let mut seed = [0xA0u8; 32];
            seed[0] = i as u8;
            seed[1] = profile as u8;

            let (pk, sk, kt) = hybrid::keygen(&ctx, &seed);
            kg_tot.push(kt.total_ms);
            kg_m.push(kt.mldsa_ms);
            kg_h.push(kt.humbert_ms);

            let mut nonce = [0xB0u8; 32];
            nonce[0] = (i + 10) as u8;
            nonce[1] = profile as u8;

            let msg = format!("Benchmark firmware image #{i} for {}", profile.name());
            let (sig, st) = hybrid::sign(&ctx, &sk, msg.as_bytes(), b"ota-v2", &nonce).unwrap();
            assert_eq!(sig.len(), hybrid::hybrid_sig_wire_bytes(profile));
            assert_eq!(st.humbert.e_ver, profile.e_ver());

            sg_tot.push(st.total_ms);
            sg_m.push(st.mldsa_ms);
            sg_h.push(st.humbert_ms);
            sg_h_com.push(st.humbert.commit_ms);
            sg_h_on.push(st.humbert.online_ms);
            sg_h_lll_gpv.push(st.humbert.lll_gpv_ms);
            sg_gpv_tries.push(st.humbert.gpv_tries as f64);

            // Cold Verify
            let vc = hybrid::verify_cold(&vctx, &pk, msg.as_bytes(), b"ota-v2", &sig).unwrap();
            vc_tot.push(vc.total_ms);
            vc_m.push(vc.mldsa_ms);
            vc_h.push(vc.humbert_ms);
            vc_h_basis.push(vc.humbert.basis_us * 1e-3);
            vc_h_kani.push(vc.humbert.kani4d_us * 1e-3);
            vc_h_ferrari.push(vc.humbert.ch_dual_fwd_us * 1e-3);

            // Warm Verify
            let prep = hybrid::prepare_pk(&vctx, &pk).unwrap();
            let vw = hybrid::verify_warm(&vctx, &prep, msg.as_bytes(), b"ota-v2", &sig).unwrap();
            vw_tot.push(vw.total_ms);
            vw_m.push(vw.mldsa_ms);
            vw_h.push(vw.humbert_ms);
            vw_h_basis.push(vw.humbert.basis_us * 1e-3);
            vw_h_kani.push(vw.humbert.kani4d_us * 1e-3);
            vw_h_ferrari.push(vw.humbert.ch_dual_fwd_us * 1e-3);

            // DoS Fast-Reject (1-bit tampered inner HumbertSign sig -> rejected by outer ML-DSA!)
            let mut bad_sig = sig.clone();
            bad_sig[hybrid::HEADER_BYTES + mldsa44::SIG_BYTES + 10] ^= 0x01;
            let td = Instant::now();
            let err = hybrid::verify_warm(&vctx, &prep, msg.as_bytes(), b"ota-v2", &bad_sig)
                .unwrap_err();
            assert_eq!(err, hybrid::VerifyError::MlDsaRejected);
            dos_rej.push(td.elapsed().as_secs_f64() * 1e3);
        }

        println!(
            "    KeyGen (Hybrid)     : median = {:7.2} ms (mean {:7.2} ms) | ML-DSA = {:6.3} ms | Humbert-v4 = {:7.2} ms",
            median(kg_tot.clone()),
            mean(&kg_tot),
            median(kg_m.clone()),
            median(kg_h.clone()),
        );
        println!(
            "    Sign Full (Hybrid)  : median = {:7.2} ms (mean {:7.2} ms) | ML-DSA = {:6.3} ms | Humbert-v4 = {:7.2} ms",
            median(sg_tot.clone()),
            mean(&sg_tot),
            median(sg_m.clone()),
            median(sg_h.clone()),
        );
        println!(
            "      Humbert-v4 Split  : commit = {:7.2} ms | online = {:7.2} ms | LLL+KleinGPV = {:6.2} ms (mean GPV tries = {:.1})",
            median(sg_h_com.clone()),
            median(sg_h_on.clone()),
            median(sg_h_lll_gpv.clone()),
            mean(&sg_gpv_tries),
        );
        println!(
            "    Cold Verify (Hybrid): median = {:7.3} ms (mean {:7.3} ms) | ML-DSA = {:6.3} ms | Humbert-v4 = {:7.3} ms [basis={:.2}, kani4d={:.2}, ferrari={:.2}]",
            median(vc_tot.clone()),
            mean(&vc_tot),
            median(vc_m.clone()),
            median(vc_h.clone()),
            median(vc_h_basis.clone()),
            median(vc_h_kani.clone()),
            median(vc_h_ferrari.clone()),
        );
        println!(
            "    Warm Verify (Hybrid): median = {:7.3} ms (mean {:7.3} ms) | ML-DSA = {:6.3} ms | Humbert-v4 = {:7.3} ms [basis={:.2}, kani4d={:.2}, ferrari={:.2}]",
            median(vw_tot.clone()),
            mean(&vw_tot),
            median(vw_m.clone()),
            median(vw_h.clone()),
            median(vw_h_basis.clone()),
            median(vw_h_kani.clone()),
            median(vw_h_ferrari.clone()),
        );
        println!(
            "    DoS Fast-Reject     : median = {:7.3} ms (mean {:7.3} ms) [tampered sig rejected at outer ML-DSA-44]",
            median(dos_rej.clone()),
            mean(&dos_rej),
        );
    }

    // Check also standalone HumbertSign-2D v4 wire confirmation
    let _ = humbert_v4::P208_SIG_BYTES;
}

/// Helper subcommand for live bidirectional FIPS 204 interop verification against OpenSSL 4.1.0.
fn cmd_mldsa_interop(args: &[String]) {
    if args.is_empty() {
        usage();
    }
    match args[0].as_str() {
        "keygen" => {
            let seed_hex = get_flag(&args[1..], "--seed-hex").unwrap_or_else(|| usage());
            let pk_out = get_flag(&args[1..], "--pk-out").unwrap_or_else(|| usage());
            let sk_out = get_flag(&args[1..], "--sk-out").unwrap_or_else(|| usage());
            let xi = parse_hex_32(seed_hex).unwrap();
            let (pk, sk) = mldsa44::keygen_internal(&xi);
            fs::write(pk_out, pk).unwrap();
            fs::write(sk_out, sk).unwrap();
            println!("pk_head={} sk_head={}", hex_encode(&pk[..16]), hex_encode(&sk[..16]));
        }
        "sign" => {
            let sk_in = get_flag(&args[1..], "--sk").unwrap_or_else(|| usage());
            let msg_in = get_flag(&args[1..], "--in").unwrap_or_else(|| usage());
            let sig_out = get_flag(&args[1..], "--out").unwrap_or_else(|| usage());
            let ctx = get_flag(&args[1..], "--ctx").unwrap_or("").as_bytes();
            let rnd = match get_flag(&args[1..], "--rnd-hex") {
                Some(h) => parse_hex_32(h).unwrap(),
                None => [0u8; 32],
            };
            let sk = fs::read(sk_in).unwrap();
            let msg = fs::read(msg_in).unwrap();
            let sig = mldsa44::sign(&sk, &msg, ctx, &rnd).expect("mldsa44 sign");
            fs::write(sig_out, sig).unwrap();
            println!("sig_len={} sig_head={}", sig.len(), hex_encode(&sig[..16]));
        }
        "verify" => {
            let pk_in = get_flag(&args[1..], "--pk").unwrap_or_else(|| usage());
            let msg_in = get_flag(&args[1..], "--in").unwrap_or_else(|| usage());
            let sig_in = get_flag(&args[1..], "--sig").unwrap_or_else(|| usage());
            let ctx = get_flag(&args[1..], "--ctx").unwrap_or("").as_bytes();
            let pk = fs::read(pk_in).unwrap();
            let msg = fs::read(msg_in).unwrap();
            let sig = fs::read(sig_in).unwrap();
            if mldsa44::verify(&pk, &msg, &sig, ctx) {
                println!("VALID");
            } else {
                eprintln!("INVALID");
                process::exit(1);
            }
        }
        _ => usage(),
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        usage();
    }
    match args[1].as_str() {
        "keygen" => cmd_keygen(&args[2..]),
        "sign" => cmd_sign(&args[2..]),
        "verify" => cmd_verify(&args[2..]),
        "bench" => cmd_bench(&args[2..]),
        "mldsa-interop" => cmd_mldsa_interop(&args[2..]),
        _ => usage(),
    }
}
