use std::cmp::Ordering;
use crate::field_trait::FieldExt2;

pub trait PrimeSpec<const N: usize>: Copy + Clone + DebugEq {
    const P: [u64; N];
    const R1: [u64; N];
    const R2: [u64; N];
    const INV2: [u64; N];
    const SQRT_EXP: [u64; N]; // (P + 1) / 4
    const INV_EXP: [u64; N];  // P - 2
    const BYTE_LEN: usize;
}

pub trait DebugEq: Copy + Clone + std::fmt::Debug + PartialEq + Eq + std::hash::Hash + Default {}
impl<T: Copy + Clone + std::fmt::Debug + PartialEq + Eq + std::hash::Hash + Default> DebugEq for T {}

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
fn add_limbs<const N: usize>(a: [u64; N], b: [u64; N]) -> ([u64; N], bool) {
    let mut out = [0u64; N];
    let mut c = 0u64;
    for i in 0..N {
        let s = (a[i] as u128) + (b[i] as u128) + (c as u128);
        out[i] = s as u64;
        c = (s >> 64) as u64;
    }
    (out, c != 0)
}

#[inline(always)]
fn sub_limbs<const N: usize>(a: [u64; N], b: [u64; N]) -> ([u64; N], bool) {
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
    (out, br != 0)
}

/// Montgomery field F_p with R = 2^{64*N} for primes P with P[0] == u64::MAX (-P^{-1} = 1 mod 2^64).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct FpMont<S: PrimeSpec<N>, const N: usize> {
    pub v: [u64; N],
    pub _ph: std::marker::PhantomData<S>,
}

impl<S: PrimeSpec<N>, const N: usize> Default for FpMont<S, N> {
    fn default() -> Self {
        Self::ZERO
    }
}

impl<S: PrimeSpec<N>, const N: usize> FpMont<S, N> {
    pub const ZERO: Self = Self { v: [0u64; N], _ph: std::marker::PhantomData };
    pub const ONE: Self = Self { v: S::R1, _ph: std::marker::PhantomData };

    #[inline(always)]
    fn from_raw(v: [u64; N]) -> Self {
        Self { v, _ph: std::marker::PhantomData }
    }

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        self.v.iter().all(|&x| x == 0)
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        let (s, c) = add_limbs(self.v, rhs.v);
        if c || cmp_limbs(&s, &S::P) != Ordering::Less {
            Self::from_raw(sub_limbs(s, S::P).0)
        } else {
            Self::from_raw(s)
        }
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        let (d, br) = sub_limbs(self.v, rhs.v);
        if br {
            Self::from_raw(add_limbs(d, S::P).0)
        } else {
            Self::from_raw(d)
        }
    }

    #[inline(always)]
    pub fn neg(self) -> Self {
        if self.is_zero() {
            self
        } else {
            Self::from_raw(sub_limbs(S::P, self.v).0)
        }
    }

    #[inline(always)]
    pub fn double(self) -> Self {
        self.add(self)
    }

    #[inline(always)]
    fn mont_reduce(mut t: [u64; 9], two_n: usize) -> Self {
        // Requires N <= 4 and S::P[0] == u64::MAX
        debug_assert!(two_n == 2 * N);
        for i in 0..N {
            let m = t[i];
            let mut carry = m as u128; // t[i] + m*(2^64-1) = m * 2^64
            for j in 1..N {
                let s = (t[i + j] as u128) + (m as u128) * (S::P[j] as u128) + carry;
                t[i + j] = s as u64;
                carry = s >> 64;
            }
            let mut k = i + N;
            while carry != 0 && k <= two_n {
                let s = (t[k] as u128) + carry;
                t[k] = s as u64;
                carry = s >> 64;
                k += 1;
            }
        }
        let mut res = [0u64; N];
        for i in 0..N {
            res[i] = t[N + i];
        }
        let top = t[two_n] != 0;
        if top || cmp_limbs(&res, &S::P) != Ordering::Less {
            Self::from_raw(sub_limbs(res, S::P).0)
        } else {
            Self::from_raw(res)
        }
    }

    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let mut t = [0u64; 9];
        for i in 0..N {
            let mut carry = 0u128;
            let ai = self.v[i] as u128;
            for j in 0..N {
                let s = (t[i + j] as u128) + ai * (rhs.v[j] as u128) + carry;
                t[i + j] = s as u64;
                carry = s >> 64;
            }
            t[i + N] = carry as u64;
        }
        Self::mont_reduce(t, 2 * N)
    }

    #[inline(always)]
    pub fn sqr(self) -> Self {
        self.mul(self)
    }

    pub fn from_u64(v: u64) -> Self {
        let mut limbs = [0u64; N];
        limbs[0] = v;
        Self::from_raw(limbs).mul(Self::from_raw(S::R2))
    }

    pub fn from_le_bytes(b: &[u8]) -> Self {
        let mut limbs = [0u64; N];
        for (i, &byte) in b.iter().enumerate() {
            limbs[i / 8] |= (byte as u64) << (8 * (i % 8));
        }
        Self::from_raw(limbs).mul(Self::from_raw(S::R2))
    }

    pub fn to_std(self) -> [u64; N] {
        let mut t = [0u64; 9];
        for i in 0..N {
            t[i] = self.v[i];
        }
        Self::mont_reduce(t, 2 * N).v
    }

    pub fn to_le_hex(self) -> String {
        let std_v = self.to_std();
        let mut out = String::with_capacity(S::BYTE_LEN * 2);
        for i in 0..S::BYTE_LEN {
            let byte = ((std_v[i / 8] >> (8 * (i % 8))) & 0xff) as u8;
            use std::fmt::Write;
            let _ = write!(&mut out, "{:02x}", byte);
        }
        out
    }

    pub fn pow_limbs(self, exp: &[u64; N]) -> Self {
        let mut tbl = [Self::ONE; 16];
        tbl[1] = self;
        for i in 2..16 {
            tbl[i] = tbl[i - 1].mul(self);
        }
        let mut started = false;
        let mut acc = Self::ONE;
        for limb_idx in (0..N).rev() {
            let limb = exp[limb_idx];
            for shift in (0..64).step_by(4).rev() {
                let nib = ((limb >> shift) & 0xf) as usize;
                if started {
                    acc = acc.sqr().sqr().sqr().sqr();
                    if nib != 0 {
                        acc = acc.mul(tbl[nib]);
                    }
                } else if nib != 0 {
                    acc = tbl[nib];
                    started = true;
                }
            }
        }
        acc
    }

    #[inline]
    pub fn inv(self) -> Self {
        self.pow_limbs(&S::INV_EXP)
    }

    #[inline]
    pub fn sqrt_p3mod4(self) -> Option<Self> {
        let r = self.pow_limbs(&S::SQRT_EXP);
        if r.sqr() == self {
            Some(r)
        } else {
            None
        }
    }

    pub fn cmp_std(self, rhs: Self) -> Ordering {
        cmp_limbs(&self.to_std(), &rhs.to_std())
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct Fp2Mont<S: PrimeSpec<N>, const N: usize> {
    pub re: FpMont<S, N>,
    pub im: FpMont<S, N>,
}

impl<S: PrimeSpec<N>, const N: usize> FieldExt2 for Fp2Mont<S, N> {
    const ZERO: Self = Self { re: FpMont::ZERO, im: FpMont::ZERO };
    const ONE: Self = Self { re: FpMont::ONE, im: FpMont::ZERO };
    const BYTE_LEN: usize = S::BYTE_LEN;

    #[inline(always)]
    fn imag_unit() -> Self {
        Self { re: FpMont::ZERO, im: FpMont::ONE }
    }

    #[inline(always)]
    fn inv2() -> Self {
        Self { re: FpMont::from_raw(S::INV2), im: FpMont::ZERO }
    }

    #[inline(always)]
    fn is_zero(self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }

    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self { re: self.re.add(rhs.re), im: self.im.add(rhs.im) }
    }

    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self { re: self.re.sub(rhs.re), im: self.im.sub(rhs.im) }
    }

    #[inline(always)]
    fn neg(self) -> Self {
        Self { re: self.re.neg(), im: self.im.neg() }
    }

    #[inline(always)]
    fn mul_imag(self) -> Self {
        Self { re: self.im.neg(), im: self.re }
    }

    #[inline(always)]
    fn mul_neg_imag(self) -> Self {
        Self { re: self.im, im: self.re.neg() }
    }

    #[inline(always)]
    fn double(self) -> Self {
        Self { re: self.re.double(), im: self.im.double() }
    }

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        // Karatsuba: v0=a0*b0, v1=a1*b1, re=v0-v1, im=(a0+a1)(b0+b1)-v0-v1
        let v0 = self.re.mul(rhs.re);
        let v1 = self.im.mul(rhs.im);
        let re = v0.sub(v1);
        let s = self.re.add(self.im).mul(rhs.re.add(rhs.im));
        let im = s.sub(v0).sub(v1);
        Self { re, im }
    }

    #[inline(always)]
    fn sqr(self) -> Self {
        // Complex squaring: (a + i b)^2 = (a+b)(a-b) + i*(2ab) -> 2 Fp muls!
        let apb = self.re.add(self.im);
        let amb = self.re.sub(self.im);
        let re = apb.mul(amb);
        let im = self.re.mul(self.im).double();
        Self { re, im }
    }

    #[inline]
    fn mul_i64(self, k: i64) -> Self {
        if k == 0 {
            return Self::ZERO;
        }
        let abs_k = FpMont::<S, N>::from_u64(k.unsigned_abs());
        let p = Self { re: self.re.mul(abs_k), im: self.im.mul(abs_k) };
        if k < 0 { p.neg() } else { p }
    }

    #[inline]
    fn inv(self) -> Self {
        let norm_inv = self.re.sqr().add(self.im.sqr()).inv();
        Self { re: self.re.mul(norm_inv), im: self.im.neg().mul(norm_inv) }
    }

    fn sqrt(self) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        if self.im.is_zero() {
            if let Some(x) = self.re.sqrt_p3mod4() {
                let res = Self { re: x, im: FpMont::ZERO };
                let neg = res.neg();
                return Some(if res.cmp_canonical(neg) != Ordering::Greater { res } else { neg });
            } else {
                let y = self.re.neg().sqrt_p3mod4()?;
                let res = Self { re: FpMont::ZERO, im: y };
                let neg = res.neg();
                return Some(if res.cmp_canonical(neg) != Ordering::Greater { res } else { neg });
            }
        }
        let nrm = self.re.sqr().add(self.im.sqr());
        let d = nrm.sqrt_p3mod4()?;
        let inv2 = FpMont::from_raw(S::INV2);
        let t1 = self.re.add(d).mul(inv2);
        let x = if let Some(rx) = t1.sqrt_p3mod4() {
            rx
        } else {
            let t2 = self.re.sub(d).mul(inv2);
            t2.sqrt_p3mod4()?
        };
        let y = self.im.mul(inv2).mul(x.inv());
        let res = Self { re: x, im: y };
        let neg = res.neg();
        Some(if res.cmp_canonical(neg) != Ordering::Greater { res } else { neg })
    }

    fn cmp_canonical(self, rhs: Self) -> Ordering {
        match self.re.cmp_std(rhs.re) {
            Ordering::Equal => self.im.cmp_std(rhs.im),
            ord => ord,
        }
    }

    fn from_le_bytes(re: &[u8], im: &[u8]) -> Self {
        Self {
            re: FpMont::from_le_bytes(re),
            im: FpMont::from_le_bytes(im),
        }
    }

    fn to_le_hex(self) -> [String; 2] {
        [self.re.to_le_hex(), self.im.to_le_hex()]
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct SpecP130;
impl PrimeSpec<3> for SpecP130 {
    const P: [u64; 3] = [0xffff_ffff_ffff_ffff, 0xbfff_ffff_ffff_ffff, 0x0000_0000_0000_0002];
    const R1: [u64; 3] = [0x5d17_45d1_745d_1745, 0x4000_0000_0000_0000, 0x0000_0000_0000_0002];
    const R2: [u64; 3] = [0xc087_67ab_5f34_e47e, 0xb91f_bc4c_2a50_658d, 0x0000_0000_0000_0002];
    const INV2: [u64; 3] = [0x2e8b_a2e8_ba2e_8ba2, 0x8000_0000_0000_0000, 0x0000_0000_0000_0002];
    const SQRT_EXP: [u64; 3] = [0x0000_0000_0000_0000, 0xb000_0000_0000_0000, 0x0000_0000_0000_0000];
    const INV_EXP: [u64; 3] = [0xffff_ffff_ffff_fffd, 0xbfff_ffff_ffff_ffff, 0x0000_0000_0000_0002];
    const BYTE_LEN: usize = 17;
}
pub type Fp2P130 = Fp2Mont<SpecP130, 3>;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct SpecP192;
impl PrimeSpec<3> for SpecP192 {
    const P: [u64; 3] = [0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff, 0x89ff_ffff_ffff_ffff];
    const R1: [u64; 3] = [0x0000_0000_0000_0001, 0x0000_0000_0000_0000, 0x7600_0000_0000_0000];
    const R2: [u64; 3] = [0x1dae_6076_b981_dae9, 0x76b9_81da_e607_6b98, 0x40e6_076b_981d_ae60];
    const INV2: [u64; 3] = [0x0000_0000_0000_0000, 0x0000_0000_0000_0000, 0x8000_0000_0000_0000];
    const SQRT_EXP: [u64; 3] = [0x0000_0000_0000_0000, 0x0000_0000_0000_0000, 0x2280_0000_0000_0000];
    const INV_EXP: [u64; 3] = [0xffff_ffff_ffff_fffd, 0xffff_ffff_ffff_ffff, 0x89ff_ffff_ffff_ffff];
    const BYTE_LEN: usize = 24;
}
pub type Fp2P192 = Fp2Mont<SpecP192, 3>;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct SpecP194;
impl PrimeSpec<4> for SpecP194 {
    const P: [u64; 4] = [0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff, 0x5fff_ffff_ffff_ffff, 0x0000_0000_0000_0002];
    const R1: [u64; 4] = [0x6bca_1af2_86bc_a1af, 0x0000_0000_0000_0000, 0x6000_0000_0000_0000, 0x0000_0000_0000_0000];
    const R2: [u64; 4] = [0xa53a_dbd5_7397_0c0e, 0xcf11_ba81_104f_6c7f, 0x6f28_6bca_1af2_86bc, 0x0000_0000_0000_0000];
    const INV2: [u64; 4] = [0x35e5_0d79_435e_50d7, 0x0000_0000_0000_0000, 0x6000_0000_0000_0000, 0x0000_0000_0000_0001];
    const SQRT_EXP: [u64; 4] = [0x0000_0000_0000_0000, 0x0000_0000_0000_0000, 0x9800_0000_0000_0000, 0x0000_0000_0000_0000];
    const INV_EXP: [u64; 4] = [0xffff_ffff_ffff_fffd, 0xffff_ffff_ffff_ffff, 0x5fff_ffff_ffff_ffff, 0x0000_0000_0000_0002];
    const BYTE_LEN: usize = 25;
}
pub type Fp2P194 = Fp2Mont<SpecP194, 4>;

#[cfg(test)]
mod tests {
    use super::*;

    fn test_field_ops<F: FieldExt2>() {
        let a = F::from_le_bytes(&[7u8; 32][..F::BYTE_LEN], &[11u8; 32][..F::BYTE_LEN]);
        let b = F::from_le_bytes(&[19u8; 32][..F::BYTE_LEN], &[29u8; 32][..F::BYTE_LEN]);
        assert_eq!(a.mul(a.inv()), F::ONE);
        assert_eq!(b.mul(b.inv()), F::ONE);
        assert_eq!(F::inv2().double(), F::ONE);
        let sq = a.sqr();
        let rt = sq.sqrt().expect("sqrt must exist");
        assert_eq!(rt.sqr(), sq);
        let invs = F::batch_inv(&[a, b, a.add(b)]);
        assert_eq!(invs[0].mul(a), F::ONE);
        assert_eq!(invs[1].mul(b), F::ONE);
        assert_eq!(invs[2].mul(a.add(b)), F::ONE);
    }

    #[test]
    fn test_all_three_fields() {
        test_field_ops::<Fp2P130>();
        test_field_ops::<Fp2P192>();
        test_field_ops::<Fp2P194>();
    }
}
