use crate::field_trait::FieldExt2;
use crate::t2_ferrari::{
    deflate_quintic, ferrari_sorted_branches, insert_sorted5, r5_coeffs, solve_quartic_ferrari,
    t2_step_with_back,
};

// ============================================================================
// Minimal Zero-Dependency FIPS-202 SHAKE256 (Keccak-f[1600], rate = 136 B)
// ============================================================================
const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

const RHO: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];

const PI: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

fn keccak_f1600(st: &mut [u64; 25]) {
    for &rc in &RC {
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20];
        }
        for x in 0..5 {
            let t = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in (0..25).step_by(5) {
                st[y + x] ^= t;
            }
        }
        let mut cur = st[1];
        for i in 0..24 {
            let j = PI[i];
            let tmp = st[j];
            st[j] = cur.rotate_left(RHO[i]);
            cur = tmp;
        }
        for y in (0..25).step_by(5) {
            let t = [st[y], st[y + 1], st[y + 2], st[y + 3], st[y + 4]];
            for x in 0..5 {
                st[y + x] = t[x] ^ ((!t[(x + 1) % 5]) & t[(x + 2) % 5]);
            }
        }
        st[0] ^= rc;
    }
}

pub fn shake256(input: &[u8], out_len: usize) -> Vec<u8> {
    const RATE: usize = 136;
    let mut st = [0u64; 25];
    let mut block = [0u8; RATE];
    let mut pos = 0usize;

    for &b in input {
        block[pos] = b;
        pos += 1;
        if pos == RATE {
            for i in 0..(RATE / 8) {
                st[i] ^= u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap());
            }
            keccak_f1600(&mut st);
            pos = 0;
        }
    }
    block[pos..].fill(0);
    block[pos] ^= 0x1F;
    block[RATE - 1] ^= 0x80;
    for i in 0..(RATE / 8) {
        st[i] ^= u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap());
    }
    keccak_f1600(&mut st);

    let mut out = Vec::with_capacity(out_len);
    while out.len() < out_len {
        for i in 0..(RATE / 8) {
            let bytes = st[i].to_le_bytes();
            for &b in &bytes {
                if out.len() < out_len {
                    out.push(b);
                }
            }
        }
        if out.len() < out_len {
            keccak_f1600(&mut st);
        }
    }
    out
}

#[allow(dead_code)]
pub fn pack_2bit(branches: &[u8]) -> Vec<u8> {
    let nbytes = (branches.len() + 3) / 4;
    let mut out = vec![0u8; nbytes];
    for (i, &b) in branches.iter().enumerate() {
        out[i >> 2] |= (b & 3) << ((i & 3) * 2);
    }
    out
}

#[inline(always)]
pub fn unpack_2bit(packed: &[u8], idx: usize) -> usize {
    ((packed[idx >> 2] >> ((idx & 3) * 2)) & 3) as usize
}

#[derive(Clone, Debug)]
pub struct PublicKey<F: FieldExt2> {
    pub a_pk: F,
    pub b_pk: F,
    pub t_anchor_pk: F,
}

impl<F: FieldExt2> PublicKey<F> {
    pub fn ab_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(2 * F::BYTE_LEN);
        out.extend_from_slice(&self.a_pk.to_bytes_vec());
        out.extend_from_slice(&self.b_pk.to_bytes_vec());
        out
    }
}

/// Ultra-compact Dual-2b Signature (ZERO field elements in signature!).
#[derive(Clone, Debug)]
pub struct SigDual2b {
    pub l_resp: usize,
    pub l_ch: usize,
    pub resp_first: u8,
    pub resp_tail_packed: Vec<u8>,
    pub dual_ch_packed: Vec<u8>,
}

impl SigDual2b {
    pub fn exact_bit_len(&self) -> usize {
        3 + 2 * (self.l_resp - 1) + 2 * self.l_ch
    }
    pub fn exact_byte_len(&self) -> usize {
        (self.exact_bit_len() + 7) / 8
    }
}

/// Pure Unmodified FIPS-202 SHAKE256 Fiat-Shamir Challenge Stream (ZERO fs_xor_pad!).
pub fn fiat_shamir_challenge<F: FieldExt2>(
    pk: &PublicKey<F>,
    com_a: F,
    com_b: F,
    msg: &[u8],
    l_ch: usize,
) -> Vec<u8> {
    let mut buf = Vec::with_capacity(16 + 4 * F::BYTE_LEN + msg.len());
    buf.extend_from_slice(b"HumbertSign-v2|");
    buf.extend_from_slice(&pk.ab_bytes());
    buf.extend_from_slice(&com_a.to_bytes_vec());
    buf.extend_from_slice(&com_b.to_bytes_vec());
    buf.extend_from_slice(msg);
    shake256(&buf, l_ch)
}

/// PRODUCTION Dual-2b Verifier — ZERO `fs_xor_pad` parameter anywhere!
/// Returns `Ok((X_com, X_ch))` iff the signature is 100% valid under real SHAKE256 Fiat-Shamir!
pub fn verify_dual_2b<F: FieldExt2>(
    pk: &PublicKey<F>,
    msg: &[u8],
    sig: &SigDual2b,
) -> Result<((F, F), (F, F)), &'static str> {
    if sig.l_resp < 2 || sig.l_ch < 2 || sig.resp_first >= 5 {
        return Err("invalid signature parameters");
    }

    // 0. Verify pk anchor root R_5(t_anchor_pk; a_pk, b_pk) == 0 (0 CZ!)
    let r5_pk = r5_coeffs(pk.a_pk, pk.b_pk);
    let (q4_pk, rem_pk) = deflate_quintic(&r5_pk, pk.t_anchor_pk);
    if !rem_pk.is_zero() {
        return Err("invalid pk anchor root");
    }
    let r4_pk = solve_quartic_ferrari(q4_pk).ok_or("Ferrari failed at pk")?;
    let r5_sorted_pk = insert_sorted5(r4_pk, pk.t_anchor_pk);

    // 1. Walk X_pk --(resp_bits)--> X_ch (L_resp Ferrari steps)
    let t0 = r5_sorted_pk[sig.resp_first as usize];
    let (mut a, mut b, mut t_back) = t2_step_with_back(pk.a_pk, pk.b_pk, t0)
        .ok_or("degenerate resp step 0")?;

    for step in 0..(sig.l_resp - 1) {
        let roots = ferrari_sorted_branches(a, b, t_back).ok_or("Ferrari failed in resp walk")?;
        let br = unpack_2bit(&sig.resp_tail_packed, step);
        let (an, bn, tbn) = t2_step_with_back(a, b, roots[br]).ok_or("degenerate resp step")?;
        a = an;
        b = bn;
        t_back = tbn;
    }
    let ch_ab = (a, b);

    // 2. Walk X_ch --(dual_ch_bits, non-backtracking from t_back_resp!)--> X_com (L_ch Ferrari steps)
    let mut rev_expected: Vec<(F, F, F, F, F)> = Vec::with_capacity(sig.l_ch);
    for step in 0..sig.l_ch {
        let roots = ferrari_sorted_branches(a, b, t_back).ok_or("Ferrari failed in dual_ch walk")?;
        let br = unpack_2bit(&sig.dual_ch_packed, step);
        let (an, bn, tbn) = t2_step_with_back(a, b, roots[br]).ok_or("degenerate dual_ch step")?;
        rev_expected.push((an, bn, tbn, a, b));
        a = an;
        b = bn;
        t_back = tbn;
    }
    let com_ab = (a, b);
    let t_fwd_0 = t_back;

    // 3. Recompute REAL Fiat-Shamir challenge stream via SHAKE256 (ZERO fs_xor_pad!)
    let raw_c = fiat_shamir_challenge(pk, com_ab.0, com_ab.1, msg, sig.l_ch);

    // 4. Forward challenge verification X_com --(c)--> X'_ch (L_ch Ferrari steps, 0 CZ!)
    let r5_com = r5_coeffs(com_ab.0, com_ab.1);
    let (q4_com, rem_com) = deflate_quintic(&r5_com, t_fwd_0);
    if !rem_com.is_zero() {
        return Err("invalid t_fwd_0 at X_com");
    }
    let r4_com = solve_quartic_ferrari(q4_com).ok_or("Ferrari failed at X_com")?;
    let r5_sorted_com = insert_sorted5(r4_com, t_fwd_0);
    let t_ch_0 = r5_sorted_com[(raw_c[0] % 5) as usize];
    let exp0 = rev_expected[sig.l_ch - 1];
    if t_ch_0 != exp0.2 {
        return Err("Fiat-Shamir challenge step 0 mismatch");
    }
    let (mut fa, mut fb, mut ftb) = t2_step_with_back(com_ab.0, com_ab.1, t_ch_0)
        .ok_or("degenerate fwd challenge step 0")?;
    if fa != exp0.3 || fb != exp0.4 {
        return Err("forward challenge vertex 0 mismatch");
    }

    for step in 1..sig.l_ch {
        let exp = rev_expected[sig.l_ch - 1 - step];
        if fa != exp.0 || fb != exp.1 {
            return Err("forward challenge vertex mismatch");
        }
        let roots = ferrari_sorted_branches(fa, fb, ftb).ok_or("Ferrari failed in fwd challenge")?;
        let t_f = roots[(raw_c[step] & 3) as usize];
        if t_f != exp.2 {
            return Err("Fiat-Shamir challenge branch mismatch");
        }
        let (an, bn, tbn) = t2_step_with_back(fa, fb, t_f).ok_or("degenerate fwd challenge step")?;
        fa = an;
        fb = bn;
        ftb = tbn;
    }

    if (fa, fb) != ch_ab {
        return Err("final X'_ch != X_ch mismatch");
    }
    Ok((com_ab, ch_ab))
}

/// Measure exact production Dual-2b verifier work (L_resp + 2*L_ch Ferrari steps + SHAKE256)
/// on a genuine non-backtracking walk on H_5(F_{p^2}) for cryptographic primes.
pub fn bench_verify_work<F: FieldExt2>(a0: F, b0: F, tb0: F, l_resp: usize, l_ch: usize) -> (F, F) {
    let mut a = a0;
    let mut b = b0;
    let mut tb = tb0;
    let total = l_resp + 2 * l_ch;
    for step in 0..total {
        let roots = ferrari_sorted_branches(a, b, tb).expect("Ferrari bench");
        let (an, bn, tbn) = t2_step_with_back(a, b, roots[step & 3]).expect("t2 step bench");
        a = an;
        b = bn;
        tb = tbn;
    }
    let _c = shake256(&a.to_bytes_vec(), l_ch);
    (a, b)
}
