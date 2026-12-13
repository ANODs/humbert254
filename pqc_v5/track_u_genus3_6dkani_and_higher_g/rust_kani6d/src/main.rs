#![allow(dead_code)]
mod field_trait;
mod fp_models;
mod h7_frame;
mod kani6d;
mod theta3_pure;

use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use field_trait::FieldExt2;
use fp_models::{Fp2P130, Fp2P192, Fp2P194};
use kani6d::{norm_proj64, run_generic_6d_kani_p7_pure, theta6_double_fast, wht64};
use theta3_pure::{build_det_basis_full_p7, norm_p8};

#[derive(Clone, Debug)]
enum JsonVal {
    Str(String),
    Int(u128),
    Float(f64),
    Arr(Vec<JsonVal>),
    Obj(HashMap<String, JsonVal>),
}

impl JsonVal {
    fn as_obj(&self) -> &HashMap<String, JsonVal> {
        match self {
            JsonVal::Obj(m) => m,
            _ => panic!("expected json object"),
        }
    }
    fn as_arr(&self) -> &[JsonVal] {
        match self {
            JsonVal::Arr(a) => a,
            _ => panic!("expected json array"),
        }
    }
    fn as_str(&self) -> &str {
        match self {
            JsonVal::Str(s) => s,
            _ => panic!("expected json string"),
        }
    }
    fn as_u128(&self) -> u128 {
        match self {
            JsonVal::Int(v) => *v,
            _ => panic!("expected json integer"),
        }
    }
    fn as_f64(&self) -> f64 {
        match self {
            JsonVal::Float(v) => *v,
            JsonVal::Int(v) => *v as f64,
            _ => panic!("expected json number"),
        }
    }
}

struct JsonParser<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\n' | b'\r' | b'\t') {
            self.i += 1;
        }
    }
    fn parse_str(&mut self) -> String {
        assert_eq!(self.b[self.i], b'"');
        self.i += 1;
        let start = self.i;
        while self.b[self.i] != b'"' {
            if self.b[self.i] == b'\\' {
                self.i += 2;
            } else {
                self.i += 1;
            }
        }
        let s = std::str::from_utf8(&self.b[start..self.i]).unwrap().to_string();
        self.i += 1;
        s
    }
    fn parse_val(&mut self) -> JsonVal {
        self.skip_ws();
        match self.b[self.i] {
            b'"' => JsonVal::Str(self.parse_str()),
            b'{' => {
                self.i += 1;
                let mut map = HashMap::new();
                loop {
                    self.skip_ws();
                    if self.b[self.i] == b'}' {
                        self.i += 1;
                        break;
                    }
                    let k = self.parse_str();
                    self.skip_ws();
                    assert_eq!(self.b[self.i], b':');
                    self.i += 1;
                    let v = self.parse_val();
                    map.insert(k, v);
                    self.skip_ws();
                    if self.b[self.i] == b',' {
                        self.i += 1;
                    }
                }
                JsonVal::Obj(map)
            }
            b'[' => {
                self.i += 1;
                let mut arr = Vec::new();
                loop {
                    self.skip_ws();
                    if self.b[self.i] == b']' {
                        self.i += 1;
                        break;
                    }
                    arr.push(self.parse_val());
                    self.skip_ws();
                    if self.b[self.i] == b',' {
                        self.i += 1;
                    }
                }
                JsonVal::Arr(arr)
            }
            b'0'..=b'9' | b'-' => {
                let start = self.i;
                let mut is_float = false;
                while self.i < self.b.len() && (self.b[self.i].is_ascii_digit() || matches!(self.b[self.i], b'.' | b'-' | b'e' | b'E' | b'+')) {
                    if matches!(self.b[self.i], b'.' | b'e' | b'E') {
                        is_float = true;
                    }
                    self.i += 1;
                }
                let s = std::str::from_utf8(&self.b[start..self.i]).unwrap();
                if is_float {
                    JsonVal::Float(s.parse::<f64>().unwrap())
                } else {
                    JsonVal::Int(s.parse::<u128>().unwrap())
                }
            }
            c => panic!("unexpected json char {}", c as char),
        }
    }
}

fn hex_to_bytes(h: &str) -> Vec<u8> {
    assert_eq!(h.len() % 2, 0);
    (0..h.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&h[i..i + 2], 16).unwrap())
        .collect()
}

fn parse_p8<F: FieldExt2>(val: &JsonVal) -> [F; 8] {
    let arr = val.as_arr();
    assert_eq!(arr.len(), 8);
    let mut out = [F::ZERO; 8];
    for i in 0..8 {
        let pair = arr[i].as_arr();
        let re = hex_to_bytes(pair[0].as_str());
        let im = hex_to_bytes(pair[1].as_str());
        out[i] = F::from_le_bytes(&re, &im);
    }
    norm_p8(out)
}

fn parse_m6(val: &JsonVal) -> [[u128; 6]; 6] {
    let rows = val.as_arr();
    assert_eq!(rows.len(), 6);
    let mut out = [[0u128; 6]; 6];
    for r in 0..6 {
        let cols = rows[r].as_arr();
        for c in 0..6 {
            out[r][c] = cols[c].as_u128();
        }
    }
    out
}

struct BenchStats {
    key: String,
    p_bits: u128,
    limbs: usize,
    e_ver: usize,
    n_van: usize,
    glue_steps: usize,
    basis_match: bool,
    codomain_match: bool,
    u_ch_match: bool,
    null_lead_match: bool,
    rust_basis_2x_ms: f64,
    rust_kani6d_ms: f64,
    rust_full_verify_ms: f64,
    prof_ms: [f64; 6],
    py_basis_2x_ms: f64,
    py_kani6d_ms: f64,
}

fn run_verified_benchmark<F: FieldExt2>(
    key: &str,
    limbs: usize,
    entry: &HashMap<String, JsonVal>,
    iters_basis: usize,
    iters_kani: usize,
) -> BenchStats {
    let p_bits = entry["p_bits"].as_u128();
    let e_ver = entry["e_ver"].as_u128() as usize;
    let ch_factor = entry["ch_factor"].as_u128() as usize;
    let u_pk: [F; 8] = parse_p8(&entry["u_pk"]);
    let u_auxp: [F; 8] = parse_p8(&entry["u_auxp"]);
    let m_mat = parse_m6(&entry["M_mat"]);
    let exp_c1: [F; 8] = parse_p8(&entry["th_c1"]);
    let exp_c2: [F; 8] = parse_p8(&entry["th_c2"]);
    let exp_uch: [F; 8] = parse_p8(&entry["u_ch_aligned"]);
    let py_basis_1x_ms = entry["py_basis_1x_ms"].as_f64();
    let py_kani6d_ms = entry["py_kani6d_ms"].as_f64();

    let ctx_pk_top6_arr = entry["ctx_pk_top6"].as_arr();
    let ctx_ap_top6_arr = entry["ctx_ap_top6"].as_arr();
    let exp_pk_top: Vec<[F; 8]> = ctx_pk_top6_arr.iter().map(parse_p8).collect();
    let exp_ap_top: Vec<[F; 8]> = ctx_ap_top6_arr.iter().map(parse_p8).collect();

    // 1. Cross-verify basis construction & 6D-Kani bit-for-bit against Python!
    let t_b0 = Instant::now();
    let mut ctx_pk = build_det_basis_full_p7(u_pk, e_ver + 1);
    let mut ctx_ap = build_det_basis_full_p7(u_auxp, e_ver + 1);
    let mut basis_dt = t_b0.elapsed().as_secs_f64() * 1000.0;
    for _ in 1..iters_basis {
        let tb = Instant::now();
        ctx_pk = build_det_basis_full_p7(u_pk, e_ver + 1);
        ctx_ap = build_det_basis_full_p7(u_auxp, e_ver + 1);
        basis_dt = basis_dt.min(tb.elapsed().as_secs_f64() * 1000.0);
    }

    let basis_match = (0..6).all(|c| {
        ctx_pk.lvl_sums.last().unwrap()[1usize << c] == exp_pk_top[c]
            && ctx_ap.lvl_sums.last().unwrap()[1usize << c] == exp_ap_top[c]
    });

    // Warm run + timed runs for 6D-Kani P^63 core (including WHT-64, F_2 solve, WHT-4096 split, Sp_12 & align)
    let mut res = run_generic_6d_kani_p7_pure(&ctx_pk, &ctx_ap, &m_mat, e_ver, ch_factor);
    let mut best_kani_ms = f64::INFINITY;
    for _ in 0..iters_kani {
        let tk = Instant::now();
        res = run_generic_6d_kani_p7_pure(&ctx_pk, &ctx_ap, &m_mat, e_ver, ch_factor);
        best_kani_ms = best_kani_ms.min(tk.elapsed().as_secs_f64() * 1000.0);
    }

    let codomain_match = res.th_c1 == exp_c1 && res.th_c2 == exp_c2;
    let u_ch_match = res.u_ch_aligned == Some(exp_uch);
    let null_lead_arr = entry["null_final_lead_hex"].as_arr();
    let null_lead_match = (0..8).all(|i| {
        let pair = null_lead_arr[i].as_arr();
        let f_exp = F::from_le_bytes(&hex_to_bytes(pair[0].as_str()), &hex_to_bytes(pair[1].as_str()));
        res.null_final[i] == f_exp
    });

    BenchStats {
        key: key.to_string(),
        p_bits,
        limbs,
        e_ver,
        n_van: res.n_van,
        glue_steps: res.glue_steps,
        basis_match,
        codomain_match,
        u_ch_match,
        null_lead_match,
        rust_basis_2x_ms: basis_dt,
        rust_kani6d_ms: best_kani_ms,
        rust_full_verify_ms: basis_dt + best_kani_ms,
        prof_ms: res.prof_ms,
        py_basis_2x_ms: 2.0 * py_basis_1x_ms,
        py_kani6d_ms,
    }
}

fn bench_p192_c69_wht64_core(e_ver: usize, iters: usize) -> f64 {
    // Microbenchmark of [u64; 3] P192_C69 WHT-64 + batch_inv_128 + theta6_double_fast loop cost
    // over e_ver balanced-tree steps (~6.5 doublings/step avg, ~6 squarings+WHT64 generic step).
    let mut null_c = [Fp2P192::ONE; 64];
    for i in 0..64 {
        null_c[i] = Fp2P192::from_le_bytes(&[(i as u8).wrapping_mul(17).wrapping_add(3); 24], &[((i as u8) ^ 0x5a).wrapping_add(1); 24]);
    }
    null_c = norm_proj64(null_c);
    let mut pts = [null_c; 6];
    let mut best_ms = f64::INFINITY;
    for _ in 0..iters {
        let t0 = Instant::now();
        let mut s_acc = null_c;
        for _step in 0..e_ver {
            let mut sq = [Fp2P192::ZERO; 64];
            for i in 0..64 {
                sq[i] = s_acc[i].sqr();
            }
            let a_cur = wht64(sq);
            let mut both = [Fp2P192::ZERO; 128];
            both[..64].copy_from_slice(&a_cur);
            both[64..].copy_from_slice(&s_acc);
            let inv128 = Fp2P192::batch_inv(&both);
            let mut ia = [Fp2P192::ZERO; 64];
            let mut inull = [Fp2P192::ZERO; 64];
            ia.copy_from_slice(&inv128[..64]);
            inull.copy_from_slice(&inv128[64..]);
            for pt in pts.iter_mut() {
                // ~5 doublings + 2 WHT64/sqr ops avg per balanced-tree step
                *pt = theta6_double_fast(&inull, &ia, pt);
                *pt = theta6_double_fast(&inull, &ia, pt);
                let _ = wht64(*pt);
            }
            let tmp = theta6_double_fast(&inull, &ia, &pts[0]);
            s_acc = norm_proj64(tmp);
        }
        std::hint::black_box(s_acc);
        best_ms = best_ms.min(t0.elapsed().as_secs_f64() * 1000.0);
    }
    best_ms
}

fn main() {
    let base_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent().unwrap().to_path_buf();
    let vec_path = base_dir.join("output").join("kani6d_vectors_p130_p192.json");
    let raw = fs::read_to_string(&vec_path).expect("read kani6d_vectors_p130_p192.json");
    let root = JsonParser { b: raw.as_bytes(), i: 0 }.parse_val();
    let map = root.as_obj();

    println!("=======================================================================================");
    println!("ZERO-DEP RUST 6D-KANI P^63 (WHT-64, Lazy/CIOS Mont, Balanced Tree) BENCH & CROSS-CHECK");
    println!("=======================================================================================");

    let mut stats_list = Vec::new();
    if let Some(v130) = map.get("P130_C11") {
        let s = run_verified_benchmark::<Fp2P130>("P130_C11", 3, v130.as_obj(), 2, 5);
        assert!(s.basis_match && s.codomain_match && s.u_ch_match && s.null_lead_match && s.n_van == 784);
        stats_list.push(s);
    }
    if let Some(v194) = map.get("P194_C19") {
        let s = run_verified_benchmark::<Fp2P194>("P194_C19", 4, v194.as_obj(), 2, 3);
        assert!(s.basis_match && s.codomain_match && s.u_ch_match && s.null_lead_match && s.n_van == 784);
        stats_list.push(s);
    }

    for s in &stats_list {
        println!(
            "\n[{}] {}b ([u64; {}]), e_ver={}, glue_steps={}",
            s.key, s.p_bits, s.limbs, s.e_ver, s.glue_steps
        );
        println!(
            "  Bit-for-bit Python match: basis={} codomain(th1,th2)={} u_ch={} null_lead={} n_van={}/2080",
            s.basis_match, s.codomain_match, s.u_ch_match, s.null_lead_match, s.n_van
        );
        println!(
            "  Rust (release) : 6D-Kani={:.2} ms [k1={:.2}, glue={:.2}, init={:.2}, tree={:.2}, split={:.2}, align={:.2}] | Basis(2x)={:.2} ms | Full={:.2} ms",
            s.rust_kani6d_ms, s.prof_ms[0], s.prof_ms[1], s.prof_ms[2], s.prof_ms[3], s.prof_ms[4], s.prof_ms[5],
            s.rust_basis_2x_ms, s.rust_full_verify_ms
        );
        println!(
            "  Python (ref)   : 6D-Kani={:.1} ms ({:.0}x speedup) | Basis(2x)={:.1} ms ({:.0}x speedup)",
            s.py_kani6d_ms, s.py_kani6d_ms / s.rust_kani6d_ms,
            s.py_basis_2x_ms, s.py_basis_2x_ms / s.rust_basis_2x_ms
        );
    }

    let p192_core_ms = bench_p192_c69_wht64_core(98, 5);
    println!(
        "\n[P192_C69] 192b ([u64; 3], synthetic 98-step WHT-64+batch_inv loop): {:.2} ms",
        p192_core_ms
    );

    let out_path = base_dir.join("output").join("rust_kani6d_bench.json");
    let mut json_entries = Vec::new();
    for s in &stats_list {
        json_entries.push(format!(
            "  \"{}\": {{\n    \"p_bits\": {},\n    \"limbs\": {},\n    \"e_ver\": {},\n    \"n_van\": {},\n    \"glue_steps\": {},\n    \"basis_match\": {},\n    \"codomain_match\": {},\n    \"u_ch_match\": {},\n    \"null_lead_match\": {},\n    \"rust_basis_2x_ms\": {:.3},\n    \"rust_kani6d_ms\": {:.3},\n    \"rust_kani6d_prof_ms\": {{ \"k1\": {:.3}, \"glue\": {:.3}, \"init_push\": {:.3}, \"tree\": {:.3}, \"split\": {:.3}, \"align\": {:.3} }},\n    \"rust_full_verify_ms\": {:.3},\n    \"py_basis_2x_ms\": {:.2},\n    \"py_kani6d_ms\": {:.2}\n  }}",
            s.key, s.p_bits, s.limbs, s.e_ver, s.n_van, s.glue_steps,
            s.basis_match, s.codomain_match, s.u_ch_match, s.null_lead_match,
            s.rust_basis_2x_ms, s.rust_kani6d_ms,
            s.prof_ms[0], s.prof_ms[1], s.prof_ms[2], s.prof_ms[3], s.prof_ms[4], s.prof_ms[5],
            s.rust_full_verify_ms,
            s.py_basis_2x_ms, s.py_kani6d_ms
        ));
    }
    json_entries.push(format!(
        "  \"P192_C69_synth_core\": {{\n    \"p_bits\": 192,\n    \"limbs\": 3,\n    \"e_ver\": 98,\n    \"rust_wht64_loop_ms\": {:.3}\n  }}",
        p192_core_ms
    ));
    let json_body = format!("{{\n{}\n}}\n", json_entries.join(",\n"));
    fs::write(&out_path, json_body).expect("write rust_kani6d_bench.json");
    println!("\nSaved benchmark JSON -> {}", out_path.display());
}
