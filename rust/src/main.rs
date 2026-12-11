use humbert254::fp127::Fp127;
use humbert254::kummer::proj_eq;
use humbert254::params::{
    humbert254_curve, HUMBERT254_C, HUMBERT254_GLV_BITS, HUMBERT254_LAMBDA, HUMBERT254_Q,
    HUMBERT254_Q_BITS,
};
use humbert254::scalar::{Sha256, U256};
use std::hint::black_box;
use std::time::Instant;

fn main() {
    println!("=========================================================================");
    println!("  Humbert254: Certified Twist-Secure Genus-2 RM Cryptographic Benchmark");
    println!("  Prime: p = 2^127 - {} (127-bit Crandall, p == 4 mod 5, p == 1 mod 4)", HUMBERT254_C);
    println!("  Curve: X_{{a,b}}, a = 247/250, b = 84669/100000 (Aut = {{+/-1}})");
    println!("  Order: N = 16 * q (251-bit prime), Twist: N' = 16 * q' (250-bit prime)");
    println!("  GLV:   degree-3 cubic M(k), {}-bit Babai half-scalars, 100% CT", HUMBERT254_GLV_BITS);
    println!("=========================================================================");

    let curve = humbert254_curve();
    let g = curve.base_g;

    // 1. Live mathematical verification on certified curve
    assert!(curve.on_kummer_can(g));
    assert!(proj_eq(curve.ladder_1d_ct(g, HUMBERT254_Q, HUMBERT254_Q_BITS), curve.o_can));
    assert!(proj_eq(
        curve.phi_can(g),
        curve.ladder_1d_ct(g, HUMBERT254_LAMBDA, HUMBERT254_Q_BITS)
    ));

    // Verify 500 random 251-bit scalars: 1D CT == 2D GLV CT
    let mut seed = [0x77u8; 32];
    for i in 0..500u32 {
        let mut h = Sha256::new();
        h.update(&seed);
        h.update(&i.to_le_bytes());
        seed = h.finalize();
        let k = U256::from_le_bytes(seed).rem_mod(HUMBERT254_Q);
        if k == U256::ZERO { continue; }
        let p1 = curve.ladder_1d_ct(g, k, HUMBERT254_Q_BITS);
        let p2 = curve.scalarmul_glv_ct(g, k, HUMBERT254_GLV_BITS);
        assert!(proj_eq(p1, p2), "Mismatch at scalar {i}");
    }
    println!("[VERIFY] 500/500 random 251-bit scalars: 1D CT == 2D GLV CT (100% PASS)");

    // Verify full X-Humbert254 DH & qDSA-Humbert254 Sign/Verify
    let alice = curve.keygen([0x11u8; 32], HUMBERT254_GLV_BITS);
    let bob = curve.keygen([0x22u8; 32], HUMBERT254_GLV_BITS);
    let ss1 = curve.diffie_hellman(alice.secret, bob.public, HUMBERT254_GLV_BITS).unwrap();
    let ss2 = curve.diffie_hellman(bob.secret, alice.public, HUMBERT254_GLV_BITS).unwrap();
    assert_eq!(ss1, ss2);
    let msg = b"Humbert254 certified constant-time genus-2 RM signature benchmark";
    let sig = curve.qdsa_sign(&alice, msg, HUMBERT254_GLV_BITS);
    assert!(curve.qdsa_verify(alice.public, msg, sig, HUMBERT254_GLV_BITS));
    println!("[VERIFY] X-Humbert254 DH + qDSA-Humbert254 Sign/Verify: 100% PASS");

    // 2. Microbenchmarks (Fp127<14420319>)
    let n_fp = 1_000_000u32;
    let mut a = Fp127::<HUMBERT254_C>::from_u64(3);
    let step = curve.phi;
    let t0 = Instant::now();
    for _ in 0..n_fp {
        a = black_box(a).mul(black_box(step));
    }
    let dt_mul = t0.elapsed().as_nanos() as f64 / (n_fp as f64);

    let mut s = a;
    let t1 = Instant::now();
    for _ in 0..n_fp {
        s = black_box(s).sqr();
    }
    let dt_sqr = t1.elapsed().as_nanos() as f64 / (n_fp as f64);

    let n_inv = 20_000u32;
    let mut iv = s;
    let t2 = Instant::now();
    for _ in 0..n_inv {
        iv = black_box(iv).inv();
    }
    let dt_inv = t2.elapsed().as_nanos() as f64 / (n_inv as f64);
    black_box((a, s, iv));
    println!("[BENCH Fp127] mul: {dt_mul:.2} ns | sqr: {dt_sqr:.2} ns | inv: {dt_inv:.1} ns");

    // 3. Direct cubic phi_cf & Babai decomposition
    let k_g = curve.can_to_cf(g);
    let n_phi = 500_000u32;
    let mut kp = k_g;
    let t_phi = Instant::now();
    for _ in 0..n_phi {
        kp = curve.phi_cf(black_box(kp));
    }
    let dt_phi = t_phi.elapsed().as_nanos() as f64 / (n_phi as f64);
    black_box(kp);

    let k_test = U256::from_le_bytes(seed).rem_mod(HUMBERT254_Q);
    let n_bab = 1_000_000u32;
    let t_bab = Instant::now();
    let mut acc_b = 0u128;
    for _ in 0..n_bab {
        let (k0, k1) = curve.glv.decompose(black_box(k_test));
        acc_b ^= k0.mag ^ k1.mag;
    }
    let dt_bab = t_bab.elapsed().as_nanos() as f64 / (n_bab as f64);
    black_box(acc_b);
    println!("[BENCH RM]    direct cubic phi_cf: {dt_phi:.1} ns | CT Babai decompose: {dt_bab:.1} ns");

    // 4. Full scalar multiplication & protocol benchmarks (5,000 runs)
    let runs = 5_000u32;
    let p_var = curve.scalarmul_base_glv_ct(k_test, HUMBERT254_GLV_BITS);

    let t_1d = Instant::now();
    let mut r1 = p_var;
    for _ in 0..runs {
        r1 = curve.ladder_1d_ct(black_box(p_var), black_box(k_test), HUMBERT254_Q_BITS);
    }
    let dt_1d = t_1d.elapsed().as_nanos() as f64 / (runs as f64) / 1000.0;

    let t_2df = Instant::now();
    let mut r2 = p_var;
    for _ in 0..runs {
        r2 = curve.scalarmul_base_glv_ct(black_box(k_test), HUMBERT254_GLV_BITS);
    }
    let dt_2df = t_2df.elapsed().as_nanos() as f64 / (runs as f64) / 1000.0;

    let t_2dv = Instant::now();
    let mut r3 = p_var;
    for _ in 0..runs {
        r3 = curve.scalarmul_glv_ct(black_box(p_var), black_box(k_test), HUMBERT254_GLV_BITS);
    }
    let dt_2dv = t_2dv.elapsed().as_nanos() as f64 / (runs as f64) / 1000.0;

    // Full end-to-end X-Humbert254 DH (including decompress + GLV + compress + SHA256)
    let runs_proto = 2_000u32;
    let t_dh = Instant::now();
    let mut dh_out = [0u8; 32];
    for _ in 0..runs_proto {
        dh_out = curve.diffie_hellman(black_box(alice.secret), black_box(bob.public), HUMBERT254_GLV_BITS).unwrap();
    }
    let dt_dh = t_dh.elapsed().as_nanos() as f64 / (runs_proto as f64) / 1000.0;

    // Full end-to-end qDSA Sign & Verify (purely on Kummer!)
    let t_sign = Instant::now();
    let mut sig_out = [0u8; 64];
    for _ in 0..runs_proto {
        sig_out = curve.qdsa_sign(black_box(&alice), black_box(msg), HUMBERT254_GLV_BITS);
    }
    let dt_sign = t_sign.elapsed().as_nanos() as f64 / (runs_proto as f64) / 1000.0;

    let t_ver = Instant::now();
    let mut ok_acc = true;
    for _ in 0..runs_proto {
        ok_acc &= curve.qdsa_verify(black_box(alice.public), black_box(msg), black_box(sig_out), HUMBERT254_GLV_BITS);
    }
    let dt_ver = t_ver.elapsed().as_nanos() as f64 / (runs_proto as f64) / 1000.0;
    assert!(ok_acc);
    black_box((r1, r2, r3, dh_out, sig_out));

    println!("-------------------------------------------------------------------------");
    println!("[BENCH 5000]  1D 251-bit Var-Base CT:     {dt_1d:6.2} us  ({:.0} op/s)", 1e6 / dt_1d);
    println!("[BENCH 5000]  2D GLV 125-bit Fixed CT:    {dt_2df:6.2} us  ({:.0} op/s)  [vs 1D: {:.2}x]", 1e6 / dt_2df, dt_1d / dt_2df);
    println!("[BENCH 5000]  2D GLV 125-bit Var CT:      {dt_2dv:6.2} us  ({:.0} op/s)  [vs 1D: {:.2}x]", 1e6 / dt_2dv, dt_1d / dt_2dv);
    println!("[BENCH 2000]  X-Humbert254 DH (full API): {dt_dh:6.2} us  ({:.0} op/s)", 1e6 / dt_dh);
    println!("[BENCH 2000]  qDSA-Humbert254 Sign:       {dt_sign:6.2} us  ({:.0} op/s)", 1e6 / dt_sign);
    println!("[BENCH 2000]  qDSA-Humbert254 Verify:     {dt_ver:6.2} us  ({:.0} op/s)", 1e6 / dt_ver);
    println!("-------------------------------------------------------------------------");
}
