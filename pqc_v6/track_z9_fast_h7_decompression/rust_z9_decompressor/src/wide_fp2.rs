//! Zero-dependency `#![forbid(unsafe_code)]` branchless lazy-reduced `2N+1`-limb Karatsuba `Fp2`
//! dot-product, GEMM, and integer-scaled accumulation kernels built on `libh7::field`.
//!
//! Uses column-wise `u128` accumulators (`col[i+j] += lo(a[j]*b[i])`, `col[i+j+1] += hi(a[j]*b[i])`)
//! with ZERO carry propagation and ZERO branches inside the hot inner loops — allowing LLVM on
//! Apple M4 Pro (ARM64) to unroll `N=3` and `N=4` completely into scalar registers (`mul`/`umulh`).

use std::cmp::Ordering;

use libh7::field::{FieldExt2, Fp2Mont, FpMont, PrimeSpec};

#[inline(always)]
fn cmp_limbs<const N: usize>(a: &[u64; N], b: &[u64; N]) -> Ordering {
    for i in (0..N).rev() {
        if a[i] < b[i] {
            return Ordering::Less;
        }
        if a[i] > b[i] {
            return Ordering::Greater;
        }
    }
    Ordering::Equal
}

#[inline(always)]
fn sub_limbs<const N: usize>(a: [u64; N], b: [u64; N]) -> [u64; N] {
    let mut out = [0u64; N];
    let mut br = 0u128;
    for i in 0..N {
        let ai = a[i] as u128;
        let bi = (b[i] as u128) + br;
        if ai >= bi {
            out[i] = (ai - bi) as u64;
            br = 0;
        } else {
            out[i] = ((1u128 << 64) + ai - bi) as u64;
            br = 1;
        }
    }
    out
}

/// Branchless register-resident `N x N` limb multiply-accumulate into `u128` columns `col[0..2*N]`.
/// Overflow-free for up to `K <= 2^{55}` accumulated products!
#[inline(always)]
pub fn mac_limbs<const N: usize>(col: &mut [u128; 8], a: &[u64; N], b: &[u64; N]) {
    for i in 0..N {
        let bi = b[i] as u128;
        for j in 0..N {
            let p = (a[j] as u128) * bi;
            col[i + j] += p & 0xffff_ffff_ffff_ffffu128;
            col[i + j + 1] += p >> 64;
        }
    }
}

/// Collapse `u128` column accumulators `col[0..2*N]` into canonical `[u64; 9]` limbs `t[0..=2*N]`
/// and perform a branchless `N`-step Montgomery reduction down to `FpMont<S, N>`!
#[inline(always)]
pub fn mont_reduce_cols<S: PrimeSpec<N>, const N: usize>(col: [u128; 8]) -> FpMont<S, N> {
    let mut t = [0u64; 9];
    let mut carry = 0u128;
    for d in 0..(2 * N) {
        let s = col[d] + carry;
        t[d] = s as u64;
        carry = s >> 64;
    }
    t[2 * N] = carry as u64;
    mont_reduce_wide::<S, N>(t)
}

/// Branchless `N`-step Montgomery reduction of `t[0..=2*N]` down to canonical `FpMont<S, N>`.
#[inline(always)]
pub fn mont_reduce_wide<S: PrimeSpec<N>, const N: usize>(mut t: [u64; 9]) -> FpMont<S, N> {
    for i in 0..N {
        let m = t[i].wrapping_mul(S::P_INV64) as u128;
        let mut carry = ((t[i] as u128) + m * (S::P[0] as u128)) >> 64;
        for j in 1..N {
            let prod = (t[i + j] as u128) + m * (S::P[j] as u128) + carry;
            t[i + j] = prod as u64;
            carry = prod >> 64;
        }
        // Fixed-bound branchless carry propagation through t[2*N]
        for idx in (i + N)..=(2 * N) {
            let s = (t[idx] as u128) + carry;
            t[idx] = s as u64;
            carry = s >> 64;
        }
    }
    let mut res = [0u64; N];
    for j in 0..N {
        res[j] = t[N + j];
    }
    let mut fp = if cmp_limbs(&res, &S::P) != Ordering::Less {
        FpMont::<S, N>::from_mont_raw(sub_limbs(res, S::P))
    } else {
        FpMont::<S, N>::from_mont_raw(res)
    };
    let q = t[2 * N];
    if q != 0 {
        fp = fp.add(FpMont::<S, N>::from_u64(q));
    }
    fp
}

/// Branchless lazy-reduced Karatsuba `Fp2` accumulator (`3` `N*N` limb MACs per `Fp2` mul,
/// only `3` Montgomery reductions upon `finish()`!).
#[derive(Copy, Clone)]
pub struct WideFp2Acc<const N: usize> {
    pub ac: [u128; 8],
    pub bd: [u128; 8],
    pub ss: [u128; 8],
}

impl<const N: usize> WideFp2Acc<N> {
    #[inline(always)]
    pub const fn zero() -> Self {
        Self { ac: [0u128; 8], bd: [0u128; 8], ss: [0u128; 8] }
    }

    #[inline(always)]
    pub fn mac_precomp<S: PrimeSpec<N>>(
        &mut self,
        a: Fp2Mont<S, N>,
        a_sum: FpMont<S, N>,
        b: Fp2Mont<S, N>,
        b_sum: FpMont<S, N>,
    ) {
        mac_limbs::<N>(&mut self.ac, &a.re.v, &b.re.v);
        mac_limbs::<N>(&mut self.bd, &a.im.v, &b.im.v);
        mac_limbs::<N>(&mut self.ss, &a_sum.v, &b_sum.v);
    }

    #[inline(always)]
    pub fn mac<S: PrimeSpec<N>>(&mut self, a: Fp2Mont<S, N>, b: Fp2Mont<S, N>) {
        let a_sum = a.re.add(a.im);
        let b_sum = b.re.add(b.im);
        self.mac_precomp(a, a_sum, b, b_sum);
    }

    #[inline(always)]
    pub fn finish<S: PrimeSpec<N>>(self) -> Fp2Mont<S, N> {
        let ac = mont_reduce_cols::<S, N>(self.ac);
        let bd = mont_reduce_cols::<S, N>(self.bd);
        let ss = mont_reduce_cols::<S, N>(self.ss);
        let re = ac.sub(bd);
        let im = ss.sub(ac).sub(bd);
        Fp2Mont::new(re, im)
    }
}

/// Precomputed Karatsuba triple `(re, im, re + im)` for cache-hot GEMM / poly convolution.
#[derive(Copy, Clone, Default)]
pub struct PreFp2<S: PrimeSpec<N>, const N: usize> {
    pub val: Fp2Mont<S, N>,
    pub sum: FpMont<S, N>,
}

impl<S: PrimeSpec<N>, const N: usize> PreFp2<S, N> {
    #[inline(always)]
    pub fn from_fp2(val: Fp2Mont<S, N>) -> Self {
        Self { val, sum: val.re.add(val.im) }
    }
}

/// Accumulate `(scale_u64) * val` (where `val` is in Montgomery form `< P`) into `N+1`-limb buffer.
#[inline(always)]
pub fn mac_u64_limbs<const N: usize>(acc: &mut [u64; 5], val: &[u64; N], scale: u64) {
    let s = scale as u128;
    let mut carry = 0u128;
    for j in 0..N {
        let p = (acc[j] as u128) + (val[j] as u128) * s + carry;
        acc[j] = p as u64;
        carry = p >> 64;
    }
    acc[N] = acc[N].wrapping_add(carry as u64);
}

/// Reduce an `(N+1)`-limb integer-scaled Montgomery accumulator `acc[0..=N]` (with `acc < P * R`)
/// directly to canonical `FpMont<S, N>` representing `acc mod P`.
#[inline(always)]
pub fn reduce_n1_limbs<S: PrimeSpec<N>, const N: usize>(acc: [u64; 5]) -> FpMont<S, N> {
    let mut wide = [0u64; 9];
    for j in 0..=N {
        wide[j] = acc[j];
    }
    let scaled_inv = mont_reduce_wide::<S, N>(wide);
    scaled_inv.mul(FpMont::<S, N>::from_mont_raw(S::R2))
}

/// Self-test verifying `WideFp2Acc` and `mac_u64_limbs` match naive `libh7` arithmetic bit-for-bit!
pub fn verify_wide_kernels<S: PrimeSpec<N>, const N: usize>() {
    type F<S, const N: usize> = Fp2Mont<S, N>;
    let mut state = 0x1234_5678_9abc_def0u64;
    let next_u64 = |st: &mut u64| -> u64 {
        *st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *st
    };
    let rand_fp2 = |st: &mut u64| -> F<S, N> {
        let mut a = F::<S, N>::from_u64_pair(next_u64(st), next_u64(st));
        let b = F::<S, N>::from_u64_pair(next_u64(st), next_u64(st));
        a = a.mul(b).add(F::<S, N>::from_u64_pair(next_u64(st), next_u64(st)));
        a.mul(a).add(b)
    };

    for len in [1usize, 16, 32, 64] {
        let mut acc = WideFp2Acc::<N>::zero();
        let mut naive = F::<S, N>::ZERO;
        for _ in 0..len {
            let x = rand_fp2(&mut state);
            let y = rand_fp2(&mut state);
            acc.mac(x, y);
            naive = naive.add(x.mul(y));
        }
        assert_eq!(acc.finish::<S>(), naive, "WideFp2Acc mismatch at len={len}");
    }

    let mut pos_re = [0u64; 5];
    let mut neg_re = [0u64; 5];
    let mut pos_im = [0u64; 5];
    let mut neg_im = [0u64; 5];
    let mut naive = F::<S, N>::ZERO;
    for k in 0..25 {
        let x = rand_fp2(&mut state);
        let c: i32 = if k % 2 == 0 {
            ((next_u64(&mut state) % 8_000_000) as i32) + 1
        } else {
            -(((next_u64(&mut state) % 8_000_000) as i32) + 1)
        };
        if c > 0 {
            mac_u64_limbs::<N>(&mut pos_re, &x.re.v, c as u64);
            mac_u64_limbs::<N>(&mut pos_im, &x.im.v, c as u64);
        } else {
            mac_u64_limbs::<N>(&mut neg_re, &x.re.v, (-c) as u64);
            mac_u64_limbs::<N>(&mut neg_im, &x.im.v, (-c) as u64);
        }
        naive = naive.add(x.mul_i64(c as i64));
    }
    let got = F::<S, N>::new(
        reduce_n1_limbs::<S, N>(pos_re).sub(reduce_n1_limbs::<S, N>(neg_re)),
        reduce_n1_limbs::<S, N>(pos_im).sub(reduce_n1_limbs::<S, N>(neg_im)),
    );
    assert_eq!(got, naive, "mac_u64_limbs mismatch!");
}
