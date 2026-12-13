//! Research-only Z11 West adapter. No secret-dependent scheduling is added to verification.
//! Both field lengths and the mode are supplied by the surrounding frame.
//! The short mode keeps *all* ranks, allowing exactly one high zero byte to be omitted.
#![forbid(unsafe_code)]
use rust_humbert7sign_e2e::{
    field::{FieldExt2, Fp2P130C11, Fp2P194C19},
    o7_basis::{decompress_o7_matrix, o7_mul_2k},
    protocol::{
        JsonVal, PreparedPk, VerifyOutcome, WireFormat, parse_json, parse_z10_e0_witness,
        prepare_pk_from_wire, sign_from_z10_witness, verify_z11_expanded,
    },
    sha256::canon_vid_h7_sha256,
    wire::{BigUint as B, pack_body_z8, pack_hdr_z3, unpack_body_z8, unpack_hdr_z3, z8_point_size},
};
use std::{cmp::Ordering, collections::HashMap, sync::OnceLock, time::Instant};

type Mat = [[u128; 3]; 4];
type Kept = [[u128; 3]; 3];
const LEN: usize = 43;
fn f8(x: [u128; 3]) -> u8 {
    ((x[0] & 1) | ((x[1] & 1) << 1) | ((x[2] & 1) << 2)) as u8
}
fn mul8(a: u8, b: u8) -> u8 {
    let v = |x: u8| {
        [
            (x & 1) as u128,
            ((x >> 1) & 1) as u128,
            ((x >> 2) & 1) as u128,
        ]
    };
    f8(o7_mul_2k(v(a), v(b), 1))
}
fn table() -> &'static Vec<[u8; 4]> {
    static TABLE: OnceLock<Vec<[u8; 4]>> = OnceLock::new();
    TABLE.get_or_init(|| {
        let mut t = Vec::new();
        for a in 0..8 {
            for b in 0..8 {
                for c in 0..8 {
                    for d in 0..8 {
                        if mul8(a, d) ^ mul8(b, c) == 1 {
                            t.push([a, b, c, d]);
                        }
                    }
                }
            }
        }
        assert_eq!(t.len(), 504);
        t
    })
}
fn pivot(row: [u8; 4]) -> Option<(usize, usize, usize)> {
    let j = (0..4).rev().find(|&j| row[j] != 0)?;
    Some((j, 3 - j, row[j].trailing_zeros() as usize))
}
fn p2(bit: usize) -> B {
    let mut n = B::zero();
    n.set_bit(bit);
    n
}
fn mcard(e: usize) -> B {
    B::from_u64(252).mul(&p2(9 * (e - 1)))
}
fn ccard() -> B {
    B::from_u64(9).mul(&p2(3 * (LEN - 1)))
}
fn bound<F: FieldExt2>() -> B {
    B::bound_128_p6(&B::from_limbs(F::prime_limbs_vec()))
}
fn sbound<F: FieldExt2>(e: usize) -> B {
    bound::<F>()
        .mul(&mcard(e))
        .mul(&ccard())
        .mul(&B::from_u64(2))
}
fn width(b: &B) -> usize {
    b.sub_checked(&B::from_u64(1))
        .unwrap()
        .bit_len()
        .div_ceil(8)
}
fn rank(mut m: Mat, e: usize) -> Option<B> {
    let mask = (1u128 << e) - 1;
    let ad = o7_mul_2k(m[0], m[3], e);
    let bc = o7_mul_2k(m[1], m[2], e);
    for r in 0..3 {
        if ad[r].wrapping_sub(bc[r]) & mask != if r == 0 { mask } else { 0 } {
            return None;
        }
    }
    let row = m.map(f8);
    let idx = table().binary_search(&row).ok()?;
    let (j, drop, star) = pivot(row)?;
    if m[j][star] & 2 != 0 {
        for x in m.iter_mut().flatten() {
            *x = x.wrapping_neg() & mask;
        }
    }
    let mut z = B::zero();
    let mut pos = 0;
    for i in 0..4 {
        if i == drop {
            continue;
        }
        for r in 0..3 {
            let from = if i == j && r == star { 2 } else { 1 };
            for b in from..e {
                if (m[i][r] >> b) & 1 != 0 {
                    z.set_bit(pos);
                }
                pos += 1;
            }
        }
    }
    Some(z.add(&p2(pos).mul(&B::from_u64(idx as u64))))
}
fn unrank(v: &B, e: usize) -> Option<(u8, Kept)> {
    if v.cmp_val(&mcard(e)) != Ordering::Less {
        return None;
    }
    let n = 9 * (e - 1) - 1;
    let mut index = 0;
    for k in 0..9 {
        index |= (v.get_bit(n + k) as usize) << k;
    }
    let row = *table().get(index)?;
    let (j, drop, star) = pivot(row)?;
    let mut kept = [[0u128; 3]; 3];
    let (mut pos, mut ii) = (0, 0);
    for i in 0..4 {
        if i == drop {
            continue;
        }
        for r in 0..3 {
            let from = if i == j && r == star { 2 } else { 1 };
            let mut x = ((row[i] >> r) & 1) as u128;
            for k in from..e {
                x |= (v.get_bit(pos) as u128) << k;
                pos += 1;
            }
            kept[ii][r] = x;
        }
        ii += 1;
    }
    Some((drop as u8, kept))
}
// External length framing, either Z11 fixed width or one canonical byte less.
fn pack(n: &B, limit: &B, short: bool) -> Option<Vec<u8>> {
    if n.cmp_val(limit) != Ordering::Less {
        return None;
    }
    let w = width(limit);
    let shrink = short && n.bit_len() <= 8 * (w - 1);
    n.to_le_bytes_fixed(w - usize::from(shrink)).ok()
}
fn unpack(buf: &[u8], limit: &B, short: bool) -> Option<B> {
    let w = width(limit);
    if buf.len() != w && !(short && buf.len() == w - 1) {
        return None;
    }
    let x = B::from_le_bytes(buf);
    if pack(&x, limit, short)?.as_slice() != buf {
        return None;
    }
    Some(x)
}
fn path_to_rank(path: &[u8]) -> Option<B> {
    if path.len() != LEN || path[0] >= 9 {
        return None;
    }
    let mut x = B::from_u64(path[0] as u64);
    for &step in &path[1..] {
        if step >= 8 {
            return None;
        }
        x = x.mul(&B::from_u64(8)).add(&B::from_u64(step as u64));
    }
    Some(x)
}
fn rank_to_path(x: &B) -> Option<[u8; LEN]> {
    if x.cmp_val(&ccard()) != Ordering::Less {
        return None;
    }
    let mut path = [0u8; LEN];
    for i in 0..LEN {
        for k in 0..if i == 0 { 4 } else { 3 } {
            path[i] |= (x.get_bit(3 * (LEN - 1 - i) + k) as u8) << k;
        }
    }
    Some(path)
}
// Recode a valid Z8 pair. Decode the old body, then quotient the lift and the sign.
fn encode<F: FieldExt2>(
    pk: &[u8],
    sig: &[u8],
    base: usize,
    short: bool,
) -> Option<(Vec<u8>, Vec<u8>)> {
    let w = z8_point_size::<F>();
    let pk = pack(&unpack(pk, &bound::<F>(), false)?, &bound::<F>(), short)?;
    let aux = unpack(sig.get(..w)?, &bound::<F>(), false)?;
    let (off, piv, u2, _, _) = unpack_hdr_z3(*sig.get(w)?);
    let e = base + off as usize;
    let (_, a, path) = unpack_body_z8(e, LEN, &sig[w..]).ok()?;
    let kept: Kept = std::array::from_fn(|i| std::array::from_fn(|r| a[3 * i + r]));
    let m = decompress_o7_matrix(piv, u2, &kept, e)?;
    let v = rank(m, e)?;
    let mut n = aux
        .mul(&mcard(e))
        .add(&v)
        .mul(&ccard())
        .add(&path_to_rank(&path)?);
    n.shl1_add_bit(off as u64);
    Some((pk, pack(&n, &sbound::<F>(e), short)?))
}
fn expand_pk<F: FieldExt2>(pk: &[u8], short: bool) -> Option<Vec<u8>> {
    unpack(pk, &bound::<F>(), short)?
        .to_le_bytes_fixed(z8_point_size::<F>())
        .ok()
}
fn expand_sig<F: FieldExt2>(sig: &[u8], base: usize, short: bool) -> Option<(Vec<u8>, usize)> {
    let off = *sig.first()? & 1;
    let e = base + off as usize;
    let n = unpack(sig, &sbound::<F>(e), short)?;
    let (a, _) = n.div_rem(&B::from_u64(2));
    let (b, c) = a.div_rem(&ccard());
    let (aux, v) = b.div_rem(&mcard(e));
    let path = rank_to_path(&c)?;
    let (piv, kept) = unrank(&v, e)?;
    let m9: [u128; 9] = std::array::from_fn(|i| kept[i / 3][i % 3]);
    let hdr = pack_hdr_z3(off, piv, 0, 0, (path[0] == 8) as u8).ok()?;
    let body = pack_body_z8(e, hdr, &m9, &path).ok()?;
    let mut z = aux.to_le_bytes_fixed(z8_point_size::<F>()).ok()?;
    let pos = z.len();
    z.extend(body);
    Some((z, pos))
}
// Reuse a single Kani split for both factor candidates.
struct Cache<F: FieldExt2> {
    expanded: Vec<u8>,
    key: PreparedPk<F>,
}
fn verify<F: FieldExt2>(
    pk: &[u8],
    sig: &[u8],
    msg: &[u8],
    base: usize,
    short: bool,
    cache: Option<&Cache<F>>,
) -> Option<(VerifyOutcome<F>, u8)> {
    let p = expand_pk::<F>(pk, short)?;
    let (z, _) = expand_sig::<F>(sig, base, short)?;
    if cache.is_some_and(|c| c.expanded != p) {
        return None;
    }
    verify_z11_expanded::<F>(
        WireFormat::Z8Tier3,
        base,
        LEN,
        &p,
        &z,
        msg,
        cache.map(|c| &c.key),
    )
    .ok()
}
fn codec_tests<F: FieldExt2>(base: usize) {
    let one = B::from_u64(1);
    let mut tested = 0;
    for e in [base, base + 1] {
        let n = 9 * (e - 1) - 1;
        for i in 0..504 {
            for tail in [B::zero(), p2(n).sub_checked(&one).unwrap()] {
                let v = p2(n).mul(&B::from_u64(i)).add(&tail);
                let (piv, kept) = unrank(&v, e).unwrap();
                let m = decompress_o7_matrix(piv, 0, &kept, e).unwrap();
                assert_eq!(rank(m, e), Some(v.clone()));
                assert_eq!(rank(m.map(|a| a.map(u128::wrapping_neg)), e), Some(v));
                tested += 1;
            }
        }
        assert!(unrank(&mcard(e), e).is_none());
        for limit in [bound::<F>(), sbound::<F>(e)] {
            let q = p2(8 * (width(&limit) - 1));
            for x in [
                B::zero(),
                q.sub_checked(&one).unwrap(),
                q,
                limit.sub_checked(&one).unwrap(),
            ] {
                for short in [false, true] {
                    let bytes = pack(&x, &limit, short).unwrap();
                    assert_eq!(unpack(&bytes, &limit, short), Some(x.clone()));
                }
            }
            assert!(pack(&limit, &limit, true).is_none());
            assert!(unpack(&vec![0u8; width(&limit)], &limit, true).is_none());
        }
    }
    for path in [
        [0; LEN],
        std::array::from_fn(|i| if i == 0 { 8 } else { 7 }),
    ] {
        assert_eq!(rank_to_path(&path_to_rank(&path).unwrap()), Some(path));
    }
    println!(
        "CHECK matrix_ranks={tested} sign_equivalence=ok length_boundaries=ok path_boundaries=ok"
    );
}
fn run<F: FieldExt2>(name: &str, entry: &HashMap<String, JsonVal>) {
    let w = parse_z10_e0_witness::<F>(entry);
    let base = w.e_ver_base;
    assert_eq!(w.l_ch, LEN);
    codec_tests::<F>(base);
    let signed = sign_from_z10_witness(&w).unwrap();
    let mut pairs = Vec::new();
    for short in [false, true] {
        let (p, s) = encode::<F>(&signed.pk_z8_tier3, &signed.sig_z8_tier3, base, short).unwrap();
        let pp = expand_pk::<F>(&p, short).unwrap();
        let (ss, _) = expand_sig::<F>(&s, base, short).unwrap();
        assert_eq!(pp, signed.pk_z8_tier3);
        assert_eq!(
            encode::<F>(&pp, &ss, base, short),
            Some((p.clone(), s.clone()))
        );
        let label = if short { "compact" } else { "fixed" };
        println!(
            "WIRE {name} mode={label} base={base} e={} pk={} sig={} total={} pk_tag={} aux_tag={}",
            w.e_ver,
            p.len(),
            s.len(),
            p.len() + s.len(),
            signed.pk_tier3_tag,
            signed.aux_tier3_tag
        );
        let hex = |v: &[u8]| v.iter().map(|b| format!("{b:02x}")).collect::<String>();
        println!("KAT {name} {label} {} {} {}", hex(&w.msg), hex(&p), hex(&s));
        pairs.push((short, label, p, s));
    }
    let (key, _, _, _) =
        prepare_pk_from_wire::<F>(WireFormat::Z8Tier3, &signed.pk_z8_tier3, w.e_ver).unwrap();
    let cache = Cache {
        expanded: signed.pk_z8_tier3,
        key,
    };
    for _ in 0..5 {
        for (short, label, p, s) in &pairs {
            for warm in [false, true] {
                let clock = Instant::now();
                let (result, factor) =
                    verify::<F>(p, s, &w.msg, base, *short, warm.then_some(&cache))
                        .expect("full SHA-256 verification");
                let elapsed = clock.elapsed().as_secs_f64() * 1000.;
                assert_eq!(result.n_van, 784);
                assert_eq!(result.u_pk, w.u_pk);
                assert_eq!(canon_vid_h7_sha256(&result.u_ch_aligned), Some(w.vid_ch));
                assert_eq!(
                    canon_vid_h7_sha256(&result.u_com.unwrap()),
                    canon_vid_h7_sha256(&w.u_com)
                );
                let mode = if warm { "warm" } else { "cold" };
                println!("SAMPLE {name} {label}_{mode} {elapsed:.6} factor={factor} n_van=784");
            }
        }
    }
}
// Test-vector replay in a fresh process. No witness files or signing routines are needed.
fn replay_file(path: &str) {
    use rust_humbert7sign_e2e::protocol::hex_to_bytes;
    let data = std::fs::read_to_string(path).unwrap();
    let mut verified = std::collections::BTreeSet::new();
    for line in data.lines() {
        let v: Vec<_> = line.split_whitespace().collect();
        assert_eq!(v.len(), 6);
        assert_eq!(v[0], "KAT");
        let (msg, pk, sig) = (hex_to_bytes(v[3]), hex_to_bytes(v[4]), hex_to_bytes(v[5]));
        let short = match v[2] {
            "fixed" => false,
            "compact" => true,
            _ => panic!("unknown test mode"),
        };
        let factor = match v[1] {
            "P130_C11" => {
                verify::<Fp2P130C11>(&pk, &sig, &msg, 67, short, None)
                    .unwrap()
                    .1
            }
            "P194_C19" => {
                verify::<Fp2P194C19>(&pk, &sig, &msg, 98, short, None)
                    .unwrap()
                    .1
            }
            _ => panic!("unknown test profile"),
        };
        assert!(verified.insert((v[1], v[2])));
        println!(
            "VERIFIED {} {} pk={} sig={} factor={factor}",
            v[1],
            v[2],
            pk.len(),
            sig.len()
        );
    }
    assert_eq!(verified.len(), 4);
}
fn main() {
    if let Some(path) = std::env::args().nth(1) {
        return replay_file(&path);
    }
    let raw = std::fs::read_to_string("output/z10_sha256_vectors.json").unwrap();
    let j = parse_json(&raw);
    let a = j.as_obj();
    run::<Fp2P130C11>("P130_C11", a["P130_C11"].as_obj());
    run::<Fp2P194C19>("P194_C19", a["P194_C19"].as_obj());
    println!("Z11 replay OK");
}
