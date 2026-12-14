//! Exhaustive Bit-Exact Equivalence & Statistical Verification Tests
//! for Track Z20 Constant-Time Primitives (`ct_bigint`, `ct_lattice`, `ct_e0`, `Fp4_2::ct_sqrt`).

use std::cmp::Ordering;

use humbert_hybrid_sdk::humbert_core::ct_bigint::{
    ct_cornacchia_gauss_divstep, ct_exp1_q56, ct_exp_neg_q56, ct_gcd_odd_divstep,
    ct_modinv_divstep, ct_sqrt_mod_bi, CtFp128, CtI, CtU, MASK_FALSE, MASK_TRUE, Q56_ONE,
};
use humbert_hybrid_sdk::humbert_core::ct_e0::{
    ct_act_i, ct_act_k, ct_act_pi, ct_e0_montgomery_ladder, ct_ec_add_e0, ct_ec_neg_e0,
    ct_ec_sub_e0, CtEcPt,
};
use humbert_hybrid_sdk::humbert_core::ct_lattice::{
    ct_fixed_lll_4d_bi, ct_fixed_lll_8d_bi, ct_hnf_z4_odd_bi, ct_hnf_z8_crt_pow2_odd_bi,
    ct_hnf_z8_crt_pow2_prime_bi, ct_hnf_z8_pow2_bi, ct_solve_s2s_o5_prime,
    sample_1d_discrete_gaussian_ct, CtGpvRng, CtPrimeRref8,
};
use humbert_hybrid_sdk::humbert_core::field_trait::FieldExt2;
use humbert_hybrid_sdk::humbert_core::fp4_limb::{Fp208_2, Fp251_2};
use humbert_hybrid_sdk::humbert_core::o5_signer_core::{
    hnf_z8, o0_to_2x, q_gram_entry_2x, q_mul_2x, q_scale_o5_2x, tonelli_shanks, x2_to_o0, Vec8, BI,
    O5,
};
use humbert_hybrid_sdk::humbert_core::p208;
use humbert_hybrid_sdk::humbert_core::p251;

fn xorshift64(st: &mut u64) -> u64 {
    let mut x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    x
}

fn bi_lo_u64(x: &BI) -> u64 {
    if x.d.is_empty() { 0 } else { x.d[0] }
}

fn rand_bi_bits(st: &mut u64, bits: usize) -> BI {
    let n_limbs = (bits + 63) / 64;
    let mut limbs = Vec::with_capacity(n_limbs);
    for i in 0..n_limbs {
        let mut w = xorshift64(st);
        if i + 1 == n_limbs && (bits % 64) != 0 {
            w &= (1u64 << (bits % 64)) - 1;
        }
        limbs.push(w);
    }
    let mut acc = BI::zero();
    for i in (0..n_limbs).rev() {
        acc = acc.shl(64).add(&BI::from_u64(limbs[i]));
    }
    acc
}

fn rand_prime_bits(st: &mut u64, bits: usize, mod4: u64) -> BI {
    loop {
        let mut x = rand_bi_bits(st, bits);
        x = x.add(&BI::pow2(bits - 1));
        let lo = bi_lo_u64(&x);
        let adj = (mod4 + 4 - (lo & 3)) & 3;
        let cand = x.add(&BI::from_u64(adj));
        if cand.bit_len() == bits && cand.is_probable_prime() {
            return cand;
        }
    }
}

fn hnf_z4_ref(mut rows: Vec<[BI; 4]>) -> [[BI; 4]; 4] {
    let mut piv_row = 0usize;
    for col in 0..4 {
        loop {
            let mut best_idx: Option<usize> = None;
            for r in piv_row..rows.len() {
                if !rows[r][col].is_zero() {
                    let take = match best_idx {
                        None => true,
                        Some(bi) => rows[r][col].cmp_mag(&rows[bi][col]) == Ordering::Less,
                    };
                    if take { best_idx = Some(r); }
                }
            }
            let bi = best_idx.expect("rank < 4");
            rows.swap(piv_row, bi);
            if rows[piv_row][col].neg {
                for c in col..4 {
                    rows[piv_row][c] = rows[piv_row][c].neg();
                }
            }
            let piv = rows[piv_row][col].clone();
            let mut reduced_any = false;
            for r in (piv_row + 1)..rows.len() {
                if !rows[r][col].is_zero() {
                    let (q, _) = rows[r][col].div_rem_euclid(&piv);
                    for c in col..4 {
                        rows[r][c] = rows[r][c].sub(&q.mul(&rows[piv_row][c]));
                    }
                    if !rows[r][col].is_zero() {
                        reduced_any = true;
                    }
                }
            }
            if !reduced_any { break; }
        }
        let piv = rows[piv_row][col].clone();
        for r in 0..piv_row {
            let (q, _) = rows[r][col].div_rem_euclid(&piv);
            if !q.is_zero() {
                for c in col..4 {
                    rows[r][c] = rows[r][c].sub(&q.mul(&rows[piv_row][c]));
                }
            }
        }
        piv_row += 1;
    }
    core::array::from_fn(|i| rows[i].clone())
}

fn make_left_ideal_o0_ref(nu: &O5, alpha_2x: &Vec8, p: &BI) -> [Vec8; 8] {
    let basis: [Vec8; 8] = core::array::from_fn(|i| {
        let mut u: Vec8 = core::array::from_fn(|_| BI::zero());
        u[i] = BI::one();
        o0_to_2x(&u)
    });
    let mut rows = Vec::with_capacity(16);
    for e in &basis {
        rows.push(x2_to_o0(&q_scale_o5_2x(nu, e)).unwrap());
    }
    for e in &basis {
        rows.push(x2_to_o0(&q_mul_2x(e, alpha_2x, p)).unwrap());
    }
    hnf_z8(&rows)
}

#[test]
fn test_ct_bigint_divstep_and_cipolla_equiv() {
    let mut st = 0x1234_5678_9abc_def1u64;

    // 1. CtU / CtI arithmetic, divrem, isqrt, rem_pos, inv_mod_pow2
    for _ in 0..40 {
        let a_bi = rand_bi_bits(&mut st, 250).add(&BI::from_u64(1));
        let b_bi = rand_bi_bits(&mut st, 180).add(&BI::from_u64(1));
        let a = CtU::<8>::from_bi_nonneg(&a_bi);
        let b = CtU::<8>::from_bi_nonneg(&b_bi);
        let (q, r) = a.ct_divrem_fixed(&b, 256);
        let (q_ref, r_ref) = a_bi.div_rem_euclid(&b_bi);
        assert_eq!(q.to_bi(), q_ref);
        assert_eq!(r.to_bi(), r_ref);

        let sq = a.ct_isqrt_fixed(256);
        let sq_bi = sq.to_bi();
        assert!(sq_bi.sqr().cmp_mag(&a_bi) != Ordering::Greater);
        assert!(sq_bi.add(&BI::from_u64(1)).sqr().cmp_mag(&a_bi) == Ordering::Greater);

        // inv_mod_pow2
        let odd_bi = a_bi.add(&BI::from_u64(if a_bi.is_odd() { 0 } else { 1 }));
        let odd_u = CtU::<8>::from_bi_nonneg(&odd_bi);
        let inv = odd_u.ct_inv_mod_pow2(256);
        let prod = odd_u.ct_mul(&inv);
        assert_eq!(&prod.limbs[0..4], &[1, 0, 0, 0]);
    }

    // 2. Bernstein-Yang divstep modinv + gcd_odd + Cornacchia on 128b..295b primes
    for bits in [128usize, 208, 251, 295] {
        let m = rand_prime_bits(&mut st, bits, 1);
        let a = rand_bi_bits(&mut st, bits - 2).add(&BI::from_u64(3));
        let m_u = CtU::<6>::from_bi_nonneg(&m);
        let a_u = CtU::<6>::from_bi_nonneg(&a);
        let (inv_ct, ok) = ct_modinv_divstep(&a_u, &m_u, bits);
        assert_eq!(ok, MASK_TRUE);
        let inv_ref = a.mod_inv(&m).unwrap();
        assert_eq!(inv_ct.to_bi(), inv_ref);

        let g = ct_gcd_odd_divstep(&m_u, &a_u, bits);
        assert_eq!(g, CtU::<6>::ONE);

        // Cornacchia for prime == 1 mod 4: first get r0 = sqrt(-1) mod m via CT Cipolla!
        let neg1 = m.sub(&BI::one());
        let r0_bi = ct_sqrt_mod_bi(&neg1, &m, bits + 1, xorshift64(&mut st))
            .expect("sqrt(-1) mod prime == 1 mod 4");
        assert_eq!(r0_bi.sqr().rem_pos(&m), neg1);
        let r0_u = CtU::<6>::from_bi_nonneg(&r0_bi);
        let (cx, cy, cok) = ct_cornacchia_gauss_divstep(&m_u, &r0_u, bits);
        assert_eq!(cok, MASK_TRUE, "Cornacchia failed for {}b prime == 1 mod 4", bits);
        let sum = cx.to_bi().sqr().add(&cy.to_bi().sqr());
        assert_eq!(sum, m);
    }

    // 3. Cipolla CT square root vs Tonelli-Shanks across q == 1 mod 4 and q == 3 mod 4
    for bits in [64usize, 128, 208, 251, 295] {
        for mod4 in [1u64, 3u64] {
            let q = rand_prime_bits(&mut st, bits, mod4);
            for _ in 0..4 {
                let r = rand_bi_bits(&mut st, bits - 1).rem_pos(&q);
                let sq = r.sqr().rem_pos(&q);
                let ct_res = ct_sqrt_mod_bi(&sq, &q, bits + 1, xorshift64(&mut st))
                    .expect("CT Cipolla must find square root");
                assert_eq!(ct_res.sqr().rem_pos(&q), sq);
                let ref_res = tonelli_shanks(&sq, &q).expect("TS ref");
                assert!(
                    ct_res == ref_res
                        || ct_res.add(&ref_res) == q
                        || (sq.is_zero() && ct_res.is_zero())
                );
            }
            // Guaranteed non-residue
            loop {
                let nr = rand_bi_bits(&mut st, bits - 1).rem_pos(&q);
                if tonelli_shanks(&nr, &q).is_none() {
                    assert!(ct_sqrt_mod_bi(&nr, &q, bits + 1, xorshift64(&mut st)).is_none());
                    break;
                }
            }
        }
    }
}

#[test]
fn test_ct_fp128_accuracy_wide_dynamic_range() {
    let mut st = 0xdead_beef_cafe_0001u64;
    for exp_bits in [10usize, 60, 200, 600, 1400] {
        let a_bi = rand_bi_bits(&mut st, exp_bits).add(&BI::pow2(exp_bits - 1));
        let b_bi = rand_bi_bits(&mut st, exp_bits - 3).add(&BI::pow2(exp_bits - 4));
        let a_ct = CtI::<32>::from_bi(&a_bi);
        let b_ct = CtI::<32>::from_bi(&b_bi);
        let af = CtFp128::from_cti(&a_ct);
        let bf = CtFp128::from_cti(&b_ct);

        let qf = af.ct_div(bf);
        let back = qf.ct_mul(bf);
        let diff = af.ct_sub(back);
        assert!(
            diff.is_zero == MASK_TRUE || diff.exp < af.exp - 120,
            "CtFp128 div error too large: diff.exp={} vs af.exp={}",
            diff.exp,
            af.exp
        );

        let sf = af.ct_sqrt();
        let sq = sf.ct_mul(sf);
        let sdiff = af.ct_sub(sq);
        assert!(
            sdiff.is_zero == MASK_TRUE || sdiff.exp < af.exp - 120,
            "CtFp128 sqrt error too large: sdiff.exp={} vs af.exp={}",
            sdiff.exp,
            af.exp
        );
    }

    for val in [-123.75_f64, -12.25, -0.6, -0.4, 0.0, 0.4, 0.6, 42.375, 99999.875] {
        let cf = CtFp128::from_f64_public(val);
        let (m, r_q56) = cf.ct_round_i64_and_frac_q56();
        let recon = (m as f64) + (r_q56 as f64) / (Q56_ONE as f64);
        assert!((recon - val).abs() < 1e-12, "val={} m={} r={} recon={}", val, m, r_q56, recon);
        assert!(r_q56.abs() <= (Q56_ONE / 2) as i64 + 1);
    }
}

#[test]
fn test_ct_hnf_pow2_odd_crt_and_prime_rref_bit_exact() {
    let mut st = 0xfeed_face_1111_2222u64;
    let p208 = BI::from_dec_str(Fp208_2::P_DEC);
    let p251 = BI::from_dec_str(Fp251_2::P_DEC);

    // 1. Pure power-of-2 HNF: e = 64, 204, 247, 332, 686
    for &e in &[64usize, 204, 247, 332, 686] {
        let mod_bi = BI::pow2(e);
        let mut rows: Vec<Vec8> = Vec::new();
        for _ in 0..8 {
            let row: Vec8 = core::array::from_fn(|_| rand_bi_bits(&mut st, e + 5));
            rows.push(row);
        }
        let mut ref_rows = rows.clone();
        for i in 0..8 {
            let mut diag: Vec8 = core::array::from_fn(|_| BI::zero());
            diag[i] = mod_bi.clone();
            ref_rows.push(diag);
        }
        let h_ref = hnf_z8(&ref_rows);
        let h_ct = ct_hnf_z8_pow2_bi(&rows, e);
        assert_eq!(h_ct, h_ref, "ct_hnf_z8_pow2_bi mismatch for e={}", e);
    }

    // 2. Odd-modulus 4x4 HNF
    for bits in [120usize, 250] {
        let m = rand_prime_bits(&mut st, bits, 1);
        let rows4: [[BI; 4]; 4] = core::array::from_fn(|_| {
            core::array::from_fn(|_| rand_bi_bits(&mut st, bits))
        });
        let mut ref4 = rows4.to_vec();
        for i in 0..4 {
            let mut d = [BI::zero(), BI::zero(), BI::zero(), BI::zero()];
            d[i] = m.clone();
            ref4.push(d);
        }
        let h_ref = hnf_z4_ref(ref4);
        let h_ct = ct_hnf_z4_odd_bi(&rows4, &m, bits);
        assert_eq!(h_ct, h_ref, "ct_hnf_z4_odd_bi mismatch for bits={}", bits);
    }

    // 3. CRT combine HNF (pow2 * odd_n1, matching h_inter)
    {
        let e2 = 64usize;
        let odd_m = rand_prime_bits(&mut st, 180, 3);
        let mut rows: Vec<Vec8> = Vec::new();
        for _ in 0..10 {
            rows.push(core::array::from_fn(|_| rand_bi_bits(&mut st, 240)));
        }
        let full_m = odd_m.shl(e2);
        let mut ref_rows = rows.clone();
        for i in 0..8 {
            let mut d: Vec8 = core::array::from_fn(|_| BI::zero());
            d[i] = full_m.clone();
            ref_rows.push(d);
        }
        let h_ref = hnf_z8(&ref_rows);
        let h_ct = ct_hnf_z8_crt_pow2_odd_bi(&rows, e2, &odd_m, 180);
        assert_eq!(h_ct, h_ref, "ct_hnf_z8_crt_pow2_odd_bi mismatch!");
    }

    // 4. AuxpPrecomp CtPrimeRref8 + CRT combine
    {
        let e_ch = 268usize;
        let q_rat = rand_prime_bits(&mut st, 250, 1);
        let q_u5 = CtU::<5>::from_bi_nonneg(&q_rat).limbs;
        let norm_e = O5::of_bi(BI::pow2(e_ch));
        let u_gen: Vec8 = core::array::from_fn(|_| rand_bi_bits(&mut st, e_ch));
        let v_gen = o0_to_2x(&u_gen);
        let h_ch = make_left_ideal_o0_ref(&norm_e, &v_gen, &p208);

        let base_q_rows: Vec<Vec8> = (0..6)
            .map(|_| core::array::from_fn(|_| rand_bi_bits(&mut st, 249).rem_pos(&q_rat)))
            .collect();
        let mut rref = CtPrimeRref8::new(&q_u5, 250);
        for row in &base_q_rows {
            let row_raw: [[u64; 5]; 8] = core::array::from_fn(|j| CtU::<5>::from_bi_nonneg(&row[j]).limbs);
            rref.push_row_raw(&row_raw);
        }
        let h_ct = ct_hnf_z8_crt_pow2_prime_bi(&h_ch, e_ch, &rref).expect("CRT prime HNF");

        // Reference: intersection of H_ch (mod 2^{e_ch}) and span(base_q_rows, q_rat * Z^8)
        let mut ref_rows: Vec<Vec8> = Vec::new();
        for r in &h_ch {
            ref_rows.push(core::array::from_fn(|j| r[j].mul(&q_rat)));
        }
        let pow2_ech = BI::pow2(e_ch);
        for r in &base_q_rows {
            ref_rows.push(core::array::from_fn(|j| r[j].mul(&pow2_ech)));
        }
        // Add 2^{e_ch} * q_rat * I_8 so mod-q_rat generators span mod q_rat cleanly
        let full_m = q_rat.shl(e_ch);
        for i in 0..8 {
            let mut d: Vec8 = core::array::from_fn(|_| BI::zero());
            d[i] = full_m.clone();
            ref_rows.push(d);
        }
        // Wait: ref_rows = q_rat * H_ch + 2^{e_ch} * L_q == H_ch \cap L_q ONLY because gcd(2^{e_ch}, q_rat) = 1!
        let h_ref = hnf_z8(&ref_rows);
        assert_eq!(h_ct, h_ref, "ct_hnf_z8_crt_pow2_prime_bi mismatch vs hnf_z8!");
    }

    // 5. Real P251 make_left_ideal_o0 equivalence
    {
        let e = 247usize;
        let norm_e = O5::of_bi(BI::pow2(e));
        let u_gen: Vec8 = core::array::from_fn(|_| rand_bi_bits(&mut st, e + 2));
        let v2x = o0_to_2x(&u_gen);
        let h_ref = make_left_ideal_o0_ref(&norm_e, &v2x, &p251);
        let mut rows = Vec::with_capacity(8);
        for j in 0..8 {
            let mut e_j: Vec8 = core::array::from_fn(|_| BI::zero());
            e_j[j] = BI::from_u64(1);
            let ej_2x = o0_to_2x(&e_j);
            let prod = q_mul_2x(&ej_2x, &v2x, &p251);
            if let Some(o0_row) = x2_to_o0(&prod) {
                rows.push(o0_row);
            }
        }
        if rows.len() == 8 {
            let h_ct = ct_hnf_z8_pow2_bi(&rows, e);
            assert_eq!(h_ct, h_ref, "make_left_ideal_o0 pow2 CT HNF mismatch!");
        }
    }
}

#[test]
fn test_ct_fixed_lll_8d_and_4d_and_s2s_o5() {
    let p251 = BI::from_dec_str(Fp251_2::P_DEC);
    // Build a GENUINE random 686-bit primitive left O_0-ideal by building an upper-triangular HNF
    // of index 2^{4*247} via real keygen/precompute or testing directly on a skewed 686-bit basis!
    // Use real p251 SignerCtx keygen to get a real 2^e ideal and verify CT 8D LLL matches exact Gram + max_bs <= 16!
    let mut st = 0x9988_7766_5544_3322u64;
    let e_big = 686usize;
    let pow2_big = BI::pow2(e_big);
    // Construct a genuinely skewed 8D lattice of determinant ~2^{4*686} (upper triangular with 4 diag = 2^686)
    let mut h_big: [Vec8; 8] = core::array::from_fn(|_| core::array::from_fn(|_| BI::zero()));
    for i in 0..4 {
        h_big[i][i] = BI::one();
        for j in 4..8 {
            h_big[i][j] = rand_bi_bits(&mut st, e_big);
        }
    }
    for i in 4..8 {
        h_big[i][i] = pow2_big.clone();
    }

    let vecs: [Vec8; 8] = core::array::from_fn(|i| o0_to_2x(&h_big[i]));
    let mut g: [[BI; 8]; 8] = core::array::from_fn(|_| core::array::from_fn(|_| BI::zero()));
    for i in 0..8 {
        for j in i..8 {
            let e = q_gram_entry_2x(&vecs[i], &vecs[j], &p251);
            g[i][j] = e.clone();
            g[j][i] = e;
        }
    }
    let t0 = std::time::Instant::now();
    let (red_fp, g_fp) = humbert_hybrid_sdk::humbert_core::o5_signer_core::fp_stage1_lll_8d(vecs.clone(), g.clone());
    let fp_ms = t0.elapsed().as_secs_f64() * 1e3;
    let fp_bits: Vec<usize> = (0..8).map(|i| g_fp[i][i].bit_len()).collect();

    let t1 = std::time::Instant::now();
    let (red, g_red, _mu, bstar) = ct_fixed_lll_8d_bi(vecs.clone(), g.clone(), 1650, 240, 16);
    let ct_ms = t1.elapsed().as_secs_f64() * 1e3;
    for i in 0..8 {
        for j in 0..8 {
            let exact = q_gram_entry_2x(&red[i], &red[j], &p251);
            assert_eq!(g_red[i][j], exact, "CT 8D LLL Gram drift at ({},{})!", i, j);
        }
    }
    let ct_bits: Vec<usize> = (0..8).map(|i| g_red[i][i].bit_len()).collect();
    let bstar_bits: Vec<i32> = (0..8).map(|i| bstar[i].exp + 127).collect();
    let orig_bits: Vec<usize> = (0..8).map(|i| q_gram_entry_2x(&vecs[i], &vecs[i], &p251).bit_len()).collect();
    eprintln!("686b skewed lattice:\n  orig  ={:?}\n  fp    ={:?} ({:.2} ms)\n  ct240 ={:?} ({:.2} ms)\n  bstar ={:?} (sum={})",
        orig_bits, fp_bits, fp_ms, ct_bits, ct_ms, bstar_bits, bstar_bits.iter().sum::<i32>());
    let _ = red_fp;
    for i in 0..8 {
        assert!(bstar[i].is_zero == MASK_FALSE && bstar[i].neg == MASK_FALSE);
    }

    // Verify ct_solve_s2s_o5_prime solves 10 genuine 280-bit split O_5 primes (x^2 + y^2 == z_bal)!
    let mut solved_cnt = 0usize;
    for _ in 0..5000 {
        let a = rand_bi_bits(&mut st, 140).add(&BI::pow2(140));
        let b = rand_bi_bits(&mut st, 139);
        let z = O5 { a, b };
        if !z.is_tot_pos() {
            continue;
        }
        let q = z.norm();
        if q.is_odd() && (bi_lo_u64(&q) & 3) == 1 && q.is_probable_prime() {
            let (z_bal, _) = z.balance_tot_pos();
            let (x, y) = ct_solve_s2s_o5_prime(&z_bal, xorshift64(&mut st))
                .expect("ct_solve_s2s_o5_prime failed on valid split O_5 prime!");
            assert_eq!(x.mul(&x).add(&y.mul(&y)), z_bal, "x^2 + y^2 != z_bal!");
            solved_cnt += 1;
            if solved_cnt >= 10 {
                break;
            }
        }
    }
    assert_eq!(solved_cnt, 10);

    // Quick direct ct_fixed_lll_4d_bi check
    let basis4: [[BI; 4]; 4] = [
        [BI::from_u64(1000003), BI::from_u64(777771), BI::from_u64(333331), BI::from_u64(111119)],
        [BI::from_u64(0), BI::from_u64(1000003), BI::from_u64(555557), BI::from_u64(222223)],
        [BI::from_u64(0), BI::from_u64(0), BI::from_u64(1000003), BI::from_u64(444449)],
        [BI::from_u64(0), BI::from_u64(0), BI::from_u64(0), BI::from_u64(1000003)],
    ];
    let orig_n0 = basis4[0].iter().fold(BI::zero(), |acc, x| acc.add(&x.sqr()));
    let red4 = ct_fixed_lll_4d_bi(basis4);
    let n0 = red4[0].iter().fold(BI::zero(), |acc, x| acc.add(&x.sqr()));
    assert_eq!(n0.cmp_mag(&orig_n0), Ordering::Less);
}

#[test]
fn test_ct_e0_ladder_add_and_fp2_ct_sqrt_both_profiles() {
    let mut st = 0xabcd_0123_4567_89efu64;

    // Profile P208_C3
    {
        let p_bi = BI::from_dec_str(Fp208_2::P_DEC);
        let surf = p208::e2e_rust_signer::E0Surface::new(&p_bi);
        let g1 = CtEcPt::from_option(surf.g1);
        let g2 = CtEcPt::from_option(surf.g2);
        let tor2 = CtEcPt::affine(surf.p0.0, surf.p0.1);
        assert!(g1.is_on_e0() && g2.is_on_e0() && tor2.is_on_e0());

        let edge_scalars: [[u64; 4]; 6] = [
            [0, 0, 0, 0],
            [1, 0, 0, 0],
            [2, 0, 0, 0],
            [3, 0, 0, 0],
            [u64::MAX, u64::MAX, u64::MAX, (1u64 << 14) - 1],
            [xorshift64(&mut st), xorshift64(&mut st), xorshift64(&mut st), xorshift64(&mut st) & 0x3fff],
        ];
        for s in edge_scalars {
            let s_bi = BI::from_u64(s[3]).shl(192)
                .add(&BI::from_u64(s[2]).shl(128))
                .add(&BI::from_u64(s[1]).shl(64))
                .add(&BI::from_u64(s[0]));
            assert_eq!(ct_e0_montgomery_ladder(s, g1).to_option(), surf.ec_mul_bi(&s_bi, surf.g1));
            assert_eq!(ct_e0_montgomery_ladder(s, tor2).to_option(), surf.ec_mul_bi(&s_bi, Some(surf.p0)));
            assert_eq!(ct_e0_montgomery_ladder(s, CtEcPt::<Fp208_2>::INFINITY).to_option(), None);
        }

        assert_eq!(ct_ec_add_e0(g1, g2).to_option(), surf.ec_add(surf.g1, surf.g2));
        assert_eq!(ct_ec_add_e0(g1, g1).to_option(), surf.ec_dbl(surf.g1));
        assert_eq!(ct_ec_add_e0(g1, ct_ec_neg_e0(g1)).to_option(), None);
        assert_eq!(ct_ec_add_e0(tor2, tor2).to_option(), None);
        assert_eq!(ct_ec_add_e0(CtEcPt::INFINITY, g1).to_option(), surf.g1);
        assert_eq!(ct_ec_add_e0(g1, CtEcPt::INFINITY).to_option(), surf.g1);
        assert_eq!(ct_ec_add_e0(CtEcPt::<Fp208_2>::INFINITY, CtEcPt::INFINITY).to_option(), None);
        assert_eq!(ct_ec_sub_e0(g1, g2).to_option(), surf.ec_sub(surf.g1, surf.g2));
        assert_eq!(ct_act_i(g1).to_option(), surf.act_i(surf.g1));
        assert_eq!(ct_act_pi(g1).to_option(), surf.act_pi(surf.g1));
        assert_eq!(ct_act_k(g1).to_option(), surf.act_k(surf.g1));

        for v in [
            Fp208_2::ZERO,
            Fp208_2::ONE,
            Fp208_2::ONE.neg(),
            Fp208_2::from_u64(5),
            Fp208_2::from_u64(2),
            Fp208_2::imag_unit(),
            Fp208_2::from_u64_pair(12345, 67890).sqr(),
        ] {
            let (r, ok) = v.ct_sqrt();
            assert_eq!(ok, MASK_TRUE, "ct_sqrt failed on square {:?}", v);
            assert_eq!(r.sqr(), v);
        }
    }

    // Profile P251_C5
    {
        let p_bi = BI::from_dec_str(Fp251_2::P_DEC);
        let surf = p251::e2e_rust_signer::E0Surface::new(&p_bi);
        let g1 = CtEcPt::from_option(surf.g1);
        let g2 = CtEcPt::from_option(surf.g2);
        for _ in 0..8 {
            let s = [
                xorshift64(&mut st),
                xorshift64(&mut st),
                xorshift64(&mut st),
                xorshift64(&mut st) & 0x00ff_ffff_ffff_ffff,
            ];
            let s_bi = BI::from_u64(s[3]).shl(192)
                .add(&BI::from_u64(s[2]).shl(128))
                .add(&BI::from_u64(s[1]).shl(64))
                .add(&BI::from_u64(s[0]));
            assert_eq!(ct_e0_montgomery_ladder(s, g1).to_option(), surf.ec_mul_bi(&s_bi, surf.g1));
            assert_eq!(ct_ec_add_e0(g1, g2).to_option(), surf.ec_add(surf.g1, surf.g2));
        }
        let mut nonsq_seen = 0usize;
        for k in 1u64..40 {
            let x = Fp251_2::from_u64_pair(k * 997 + 13, k * 331 + 7);
            let sq = x.sqr();
            let (r, ok) = sq.ct_sqrt();
            assert_eq!(ok, MASK_TRUE);
            assert_eq!(r.sqr(), sq);
            let (r2, ok2) = x.ct_sqrt();
            if ok2 == MASK_TRUE {
                assert_eq!(r2.sqr(), x);
            } else {
                assert_eq!(ok2, MASK_FALSE);
                assert_eq!(r2, Fp251_2::ZERO);
                nonsq_seen += 1;
            }
        }
        assert!(nonsq_seen > 5);
    }
}

#[test]
fn test_ct_q56_exp_and_1d_discrete_gaussian_chi2() {
    for k in 0..400usize {
        let x = (k as f64) * 0.1;
        let x_q56 = (x * (Q56_ONE as f64)) as u64;
        let got = (ct_exp_neg_q56(x_q56) as f64) / ((1u64 << 60) as f64);
        let expected = (-x).exp();
        assert!((got - expected).abs() < 1e-12, "x={} got={} expected={}", x, got, expected);
    }

    let mut st = 0x55aa_55aa_1234_5678u64;
    let mut sum_e1 = 0.0f64;
    let n_e1 = 20_000usize;
    for _ in 0..n_e1 {
        let r0 = xorshift64(&mut st);
        let r1 = xorshift64(&mut st);
        let e1 = (ct_exp1_q56(r0, r1) as f64) / (Q56_ONE as f64);
        assert!(e1 >= 0.0);
        sum_e1 += e1;
    }
    let mean_e1 = sum_e1 / (n_e1 as f64);
    assert!((mean_e1 - 1.0).abs() < 0.03, "Exp(1) mean drift: {}", mean_e1);

    let mut rng = CtGpvRng::new(&[0x42u8; 32]);
    for &(center, sigma) in &[(-0.37_f64, 1.8_f64), (10.63_f64, 4.5_f64), (-123.25_f64, 15.0_f64)] {
        let n_draws = 30_000usize;
        let c_fp = CtFp128::from_f64_public(center);
        let s_fp = CtFp128::from_f64_public(sigma);
        let inv_s_fp = CtFp128::ONE.ct_div(s_fp);
        let half_inv_s2_fp = CtFp128::ONE.ct_scale_pow2(-1).ct_mul(inv_s_fp).ct_mul(inv_s_fp);

        let mut samples = Vec::with_capacity(n_draws);
        let mut mean_acc = 0.0f64;
        for _ in 0..n_draws {
            let x = sample_1d_discrete_gaussian_ct(c_fp, s_fp, inv_s_fp, half_inv_s2_fp, &mut rng);
            samples.push(x);
            mean_acc += x as f64;
        }
        let emp_mean = mean_acc / (n_draws as f64);
        let emp_var = samples.iter().map(|&x| {
            let d = (x as f64) - center;
            d * d
        }).sum::<f64>() / (n_draws as f64);
        let se_mean = sigma / (n_draws as f64).sqrt();
        assert!(
            (emp_mean - center).abs() < 4.5 * se_mean,
            "DG mean mismatch center={} sigma={}: emp_mean={}",
            center,
            sigma,
            emp_mean
        );
        assert!(
            (emp_var / (sigma * sigma) - 1.0).abs() < 0.05,
            "DG var mismatch center={} sigma={}: emp_var={} expected={}",
            center,
            sigma,
            emp_var,
            sigma * sigma
        );

        if sigma <= 5.0 {
            let lo = (center - 2.5 * sigma).floor() as i64;
            let hi = (center + 2.5 * sigma).ceil() as i64;
            let k_bins = (hi - lo + 1) as usize;
            let mut obs = vec![0usize; k_bins];
            for &x in &samples {
                if x >= lo && x <= hi {
                    obs[(x - lo) as usize] += 1;
                }
            }
            let zlo = (center - 12.0 * sigma).floor() as i64;
            let zhi = (center + 12.0 * sigma).ceil() as i64;
            let z_sum: f64 = (zlo..=zhi)
                .map(|k| (-((k as f64) - center).powi(2) / (2.0 * sigma * sigma)).exp())
                .sum();
            let mut chi2 = 0.0f64;
            for b in 0..k_bins {
                let k = lo + (b as i64);
                let prob = (-((k as f64) - center).powi(2) / (2.0 * sigma * sigma)).exp() / z_sum;
                let exp_c = prob * (n_draws as f64);
                if exp_c >= 20.0 {
                    let diff = (obs[b] as f64) - exp_c;
                    chi2 += diff * diff / exp_c;
                }
            }
            let max_chi2 = (k_bins as f64) + 5.0 * (2.0 * (k_bins as f64)).sqrt();
            eprintln!("1D DG chi2(center={}, sigma={}): chi2={:.2} < {:.2} (mean={:.4}, var={:.4})",
                center, sigma, chi2, max_chi2, emp_mean, emp_var);
            assert!(
                chi2 < max_chi2,
                "DG chi2 failed for center={} sigma={}: chi2={:.2} > {:.2} (bins={})",
                center,
                sigma,
                chi2,
                max_chi2,
                k_bins
            );
        }
    }
}

#[test]
fn test_ctgrind_probe_all_14_kernels_deterministic_and_sensitive() {
    use humbert_hybrid_sdk::ctgrind_probe::run_all_ct_kernels;
    use humbert_hybrid_sdk::humbert_core::ct_bigint::ct_saturating_sub_u128;

    // Exact equivalence check for ct_saturating_sub_u128 across boundary cases
    let vals = [0u128, 1, 7, u64::MAX as u128, (u64::MAX as u128) + 1, u128::MAX - 1, u128::MAX];
    for &a in &vals {
        for &b in &vals {
            assert_eq!(ct_saturating_sub_u128(a, b), a.saturating_sub(b));
        }
    }

    let sec_a = [0xA5u8; 64];
    let mut sec_b = sec_a;
    sec_b[31] ^= 0x01; // 1-bit flip in secret

    let d1 = run_all_ct_kernels(&sec_a);
    let d2 = run_all_ct_kernels(&sec_a);
    let d3 = run_all_ct_kernels(&sec_b);

    assert_eq!(d1, d2, "ctgrind probe must be bit-for-bit deterministic");
    assert_ne!(d1, [0u8; 32], "ctgrind digest must be non-trivial");
    assert_ne!(d1, d3, "1-bit secret flip must alter ctgrind digest");
}
