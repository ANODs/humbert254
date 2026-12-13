//! Generic zero-dependency CIOS Montgomery prime fields `FpMont<S, N>` and
//! quadratic extensions `Fp2Mont<S, N> = F_p[i]/(i^2 + 1)` for `p == 3 (mod 4)`.

use std::cmp::Ordering;
use std::fmt::{Debug, Write};
use std::hash::Hash;
use std::marker::PhantomData;

/// Marker trait for prime-field specification tags.
pub trait DebugEq: Copy + Clone + Debug + PartialEq + Eq + Hash + Default {}
impl<T: Copy + Clone + Debug + PartialEq + Eq + Hash + Default> DebugEq for T {}

/// Static specification of an odd prime `P` with `P == 3 (mod 4)` fitting in `N` 64-bit limbs.
pub trait PrimeSpec<const N: usize>: DebugEq {
    /// Little-endian limbs of `p`.
    const P: [u64; N];
    /// `-p^{-1} mod 2^64` (so `P[0].wrapping_mul(P_INV64) == u64::MAX`).
    const P_INV64: u64;
    /// Montgomery representation of `1`, i.e. `R mod p` where `R = 2^(64*N)`.
    const R1: [u64; N];
    /// `R^2 mod p` for conversion into Montgomery form.
    const R2: [u64; N];
    /// Montgomery representation of `2^{-1} mod p`.
    const INV2: [u64; N];
    /// `(p - 1) / 2` in standard (non-Montgomery) representation, for canonical square-root sign.
    const HALF: [u64; N];
    /// `(p + 1) / 4` in standard representation (exponent for `sqrt` when `p == 3 mod 4`).
    const SQRT_EXP: [u64; N];
    /// `p - 2` in standard representation (Fermat inversion exponent).
    const INV_EXP: [u64; N];
    /// Encoded byte length `ceil(bit_len(p) / 8)`.
    const BYTE_LEN: usize;
}

/// Quadratic extension field `F_{p^2} = F_p[i] / (i^2 + 1)` for `p == 3 (mod 4)`.
pub trait FieldExt2: Copy + Clone + Debug + PartialEq + Eq + Hash + Default {
    const ZERO: Self;
    const ONE: Self;
    const BYTE_LEN: usize;

    fn imag_unit() -> Self;
    fn inv2() -> Self;
    fn is_zero(self) -> bool;

    fn add(self, rhs: Self) -> Self;
    fn sub(self, rhs: Self) -> Self;
    fn neg(self) -> Self;
    fn mul_imag(self) -> Self;
    fn mul_neg_imag(self) -> Self;
    fn double(self) -> Self;
    fn mul(self, rhs: Self) -> Self;
    fn sqr(self) -> Self;
    fn mul_i64(self, k: i64) -> Self;
    fn inv(self) -> Self;
    fn sqrt(self) -> Option<Self>;

    /// Multiply by `i^(q mod 4)` using zero multiplications.
    #[inline(always)]
    fn mul_phase(self, q: u8) -> Self {
        match q & 3 {
            0 => self,
            1 => self.mul_imag(),
            2 => self.neg(),
            _ => self.mul_neg_imag(),
        }
    }

    /// Fast multiplication by small degree-10 polynomial coefficients `{1, 2, -2, 6}`.
    #[inline(always)]
    fn mul_small_h7(self, c: i8) -> Self {
        match c {
            1 => self,
            2 => self.double(),
            -2 => self.double().neg(),
            6 => {
                let d = self.double();
                d.add(self).double()
            }
            _ => self.mul_i64(c as i64),
        }
    }

    /// Montgomery's trick batch inversion over `F_{p^2}`.
    fn batch_inv(vals: &[Self]) -> Vec<Self> {
        let n = vals.len();
        if n == 0 {
            return Vec::new();
        }
        let mut prod = vec![Self::ONE; n];
        prod[0] = vals[0];
        for i in 1..n {
            prod[i] = prod[i - 1].mul(vals[i]);
        }
        let mut inv_all = prod[n - 1].inv();
        let mut out = vec![Self::ZERO; n];
        for i in (1..n).rev() {
            out[i] = inv_all.mul(prod[i - 1]);
            inv_all = inv_all.mul(vals[i]);
        }
        out[0] = inv_all;
        out
    }

    /// Batch projective normalization + square root of an 8-tuple `u_sq` in `P^7`,
    /// normalizing the first nonzero entry to `1` and batch-inverting all `F_p` denominators.
    fn batch_sqrt_p7(u_sq: &[Self; 8]) -> Option<[Self; 8]> {
        let lead = (0..8).find(|&a| !u_sq[a].is_zero())?;
        let inv_l = u_sq[lead].inv();
        let mut r = [Self::ZERO; 8];
        for a in 0..8 {
            if a == lead {
                r[a] = Self::ONE;
            } else if !u_sq[a].is_zero() {
                r[a] = u_sq[a].mul(inv_l).sqrt()?;
            }
        }
        Some(r)
    }

    fn cmp_canonical(self, rhs: Self) -> Ordering;
    fn conj(self) -> Self;
    fn norm_fp_is_qr(self) -> bool;
    fn pow_limbs_slice(self, exp: &[u64]) -> Self;
    fn from_u64_pair(re: u64, im: u64) -> Self;
    fn from_le_bytes(re: &[u8], im: &[u8]) -> Self;
    fn from_le_bytes_strict(re: &[u8], im: &[u8]) -> Option<Self>;
    fn to_le_bytes(self) -> Vec<u8>;
    fn to_le_hex(self) -> [String; 2];
    fn to_std_limbs_vec(self) -> (Vec<u64>, Vec<u64>);
    fn from_std_limbs_slice(re: &[u64], im: &[u64]) -> Option<Self>;
    fn prime_limbs_vec() -> Vec<u64>;
}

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

/// Generic CIOS Montgomery prime field element in `F_p` (`N <= 4` limbs).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct FpMont<S: PrimeSpec<N>, const N: usize> {
    pub v: [u64; N],
    pub _ph: PhantomData<S>,
}

impl<S: PrimeSpec<N>, const N: usize> Default for FpMont<S, N> {
    fn default() -> Self {
        Self::ZERO
    }
}

impl<S: PrimeSpec<N>, const N: usize> FpMont<S, N> {
    pub const ZERO: Self = Self { v: [0u64; N], _ph: PhantomData };
    pub const ONE: Self = Self { v: S::R1, _ph: PhantomData };
    pub const INV2: Self = Self { v: S::INV2, _ph: PhantomData };

    /// Construct directly from raw Montgomery-form limbs.
    #[inline(always)]
    pub const fn from_mont_raw(v: [u64; N]) -> Self {
        Self { v, _ph: PhantomData }
    }

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        let mut acc = 0u64;
        for i in 0..N {
            acc |= self.v[i];
        }
        acc == 0
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        let (s, c) = add_limbs(self.v, rhs.v);
        if c || cmp_limbs(&s, &S::P) != Ordering::Less {
            Self::from_mont_raw(sub_limbs(s, S::P).0)
        } else {
            Self::from_mont_raw(s)
        }
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        let (d, br) = sub_limbs(self.v, rhs.v);
        if br {
            Self::from_mont_raw(add_limbs(d, S::P).0)
        } else {
            Self::from_mont_raw(d)
        }
    }

    #[inline(always)]
    pub fn neg(self) -> Self {
        if self.is_zero() {
            self
        } else {
            Self::from_mont_raw(sub_limbs(S::P, self.v).0)
        }
    }

    #[inline(always)]
    pub fn double(self) -> Self {
        self.add(self)
    }

    /// CIOS Montgomery multiplication supporting any odd modulus `P` (`N <= 4`).
    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        debug_assert!(N <= 4);
        let mut t = [0u64; 6];
        for i in 0..N {
            let bi = rhs.v[i] as u128;
            let mut carry = 0u128;
            for j in 0..N {
                let prod = (self.v[j] as u128) * bi + (t[j] as u128) + carry;
                t[j] = prod as u64;
                carry = prod >> 64;
            }
            let sum = (t[N] as u128) + carry;
            t[N] = sum as u64;
            t[N + 1] = (sum >> 64) as u64;

            let m = t[0].wrapping_mul(S::P_INV64) as u128;
            let mut carry = ((t[0] as u128) + m * (S::P[0] as u128)) >> 64;
            for j in 1..N {
                let prod = (t[j] as u128) + m * (S::P[j] as u128) + carry;
                t[j - 1] = prod as u64;
                carry = prod >> 64;
            }
            let s_top = (t[N] as u128) + carry;
            t[N - 1] = s_top as u64;
            t[N] = t[N + 1] + ((s_top >> 64) as u64);
            t[N + 1] = 0;
        }
        let mut res = [0u64; N];
        for j in 0..N {
            res[j] = t[j];
        }
        if t[N] != 0 || cmp_limbs(&res, &S::P) != Ordering::Less {
            Self::from_mont_raw(sub_limbs(res, S::P).0)
        } else {
            Self::from_mont_raw(res)
        }
    }

    #[inline(always)]
    pub fn sqr(self) -> Self {
        self.mul(self)
    }

    pub fn from_u64(v: u64) -> Self {
        let mut limbs = [0u64; N];
        limbs[0] = v;
        // Reduce first if N == 1 and v >= P[0]
        if N == 1 && limbs[0] >= S::P[0] {
            limbs[0] %= S::P[0];
        }
        Self::from_mont_raw(limbs).mul(Self::from_mont_raw(S::R2))
    }

    pub fn from_le_bytes(b: &[u8]) -> Self {
        let mut limbs = [0u64; N];
        for (i, &byte) in b.iter().enumerate() {
            if i / 8 < N {
                limbs[i / 8] |= (byte as u64) << (8 * (i % 8));
            }
        }
        Self::from_mont_raw(limbs).mul(Self::from_mont_raw(S::R2))
    }

    /// Strict canonical construction from little-endian standard limbs (`< P`).
    #[inline]
    pub fn from_std_strict(limbs: [u64; N]) -> Option<Self> {
        if cmp_limbs(&limbs, &S::P) != Ordering::Less {
            return None;
        }
        Some(Self::from_mont_raw(limbs).mul(Self::from_mont_raw(S::R2)))
    }

    /// Strict canonical decoding from exact `S::BYTE_LEN` little-endian bytes (`< P`).
    pub fn from_le_bytes_strict(b: &[u8]) -> Option<Self> {
        if b.len() != S::BYTE_LEN {
            return None;
        }
        let mut limbs = [0u64; N];
        for (i, &byte) in b.iter().enumerate() {
            if i / 8 >= N {
                if byte != 0 {
                    return None;
                }
            } else {
                limbs[i / 8] |= (byte as u64) << (8 * (i % 8));
            }
        }
        Self::from_std_strict(limbs)
    }

    /// Serialize canonical standard value `< P` into exact `S::BYTE_LEN` little-endian bytes.
    pub fn to_le_bytes(self) -> Vec<u8> {
        let std_v = self.to_std();
        let mut out = Vec::with_capacity(S::BYTE_LEN);
        for i in 0..S::BYTE_LEN {
            let byte = ((std_v[i / 8] >> (8 * (i % 8))) & 0xff) as u8;
            out.push(byte);
        }
        out
    }

    /// Test whether `self` is zero or a quadratic residue in `F_p` via Euler criterion `x^((p-1)/2) == 1`.
    #[inline]
    pub fn is_qr_or_zero(self) -> bool {
        if self.is_zero() {
            return true;
        }
        self.pow_limbs(&S::HALF) == Self::ONE
    }

    /// Convert from Montgomery form back to standard canonical limbs `< P`.
    #[inline]
    pub fn to_std(self) -> [u64; N] {
        let mut one_std = [0u64; N];
        one_std[0] = 1;
        self.mul(Self::from_mont_raw(one_std)).v
    }

    pub fn to_le_hex(self) -> String {
        let std_v = self.to_std();
        let mut out = String::with_capacity(S::BYTE_LEN * 2);
        for i in 0..S::BYTE_LEN {
            let byte = ((std_v[i / 8] >> (8 * (i % 8))) & 0xff) as u8;
            let _ = write!(&mut out, "{:02x}", byte);
        }
        out
    }

    /// MSB-first exact bit-length binary exponentiation (zero wasted leading squarings).
    pub fn pow_limbs(self, exp: &[u64; N]) -> Self {
        let mut acc = Self::ONE;
        let mut started = false;
        for limb_idx in (0..N).rev() {
            let e = exp[limb_idx];
            if !started && e == 0 {
                continue;
            }
            let top_bit = if started { 63 } else { 63 - e.leading_zeros() as usize };
            for bit in (0..=top_bit).rev() {
                if started {
                    acc = acc.sqr();
                }
                if ((e >> bit) & 1) != 0 {
                    acc = if started { acc.mul(self) } else { self };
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

    /// Canonical square root in `F_p` (`p == 3 mod 4`), returning the representative `<= (p-1)/2`.
    #[inline]
    pub fn sqrt_canon(self) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        let r = self.pow_limbs(&S::SQRT_EXP);
        if r.sqr() != self {
            return None;
        }
        if cmp_limbs(&r.to_std(), &S::HALF) == Ordering::Greater {
            Some(r.neg())
        } else {
            Some(r)
        }
    }

    #[inline]
    pub fn cmp_std(self, rhs: Self) -> Ordering {
        cmp_limbs(&self.to_std(), &rhs.to_std())
    }
}

/// Quadratic extension element `re + i * im` in `F_{p^2} = F_p[i] / (i^2 + 1)`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct Fp2Mont<S: PrimeSpec<N>, const N: usize> {
    pub re: FpMont<S, N>,
    pub im: FpMont<S, N>,
}

impl<S: PrimeSpec<N>, const N: usize> Fp2Mont<S, N> {
    #[inline(always)]
    pub const fn new(re: FpMont<S, N>, im: FpMont<S, N>) -> Self {
        Self { re, im }
    }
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
        Self { re: FpMont::INV2, im: FpMont::ZERO }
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
        // Karatsuba: 3 F_p multiplications
        let v0 = self.re.mul(rhs.re);
        let v1 = self.im.mul(rhs.im);
        let re = v0.sub(v1);
        let s = self.re.add(self.im).mul(rhs.re.add(rhs.im));
        let im = s.sub(v0).sub(v1);
        Self { re, im }
    }

    #[inline(always)]
    fn sqr(self) -> Self {
        // Complex squaring: 2 F_p multiplications
        let re = self.re.add(self.im).mul(self.re.sub(self.im));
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
            if let Some(x) = self.re.sqrt_canon() {
                let res = Self { re: x, im: FpMont::ZERO };
                let neg = res.neg();
                return Some(if res.cmp_canonical(neg) != Ordering::Greater { res } else { neg });
            } else {
                let y = self.re.neg().sqrt_canon()?;
                let res = Self { re: FpMont::ZERO, im: y };
                let neg = res.neg();
                return Some(if res.cmp_canonical(neg) != Ordering::Greater { res } else { neg });
            }
        }
        let nrm = self.re.sqr().add(self.im.sqr());
        let d = nrm.sqrt_canon()?;
        let t1 = self.re.add(d).mul(FpMont::INV2);
        let x = if let Some(rx) = t1.sqrt_canon() {
            rx
        } else {
            let t2 = self.re.sub(d).mul(FpMont::INV2);
            t2.sqrt_canon()?
        };
        if x.is_zero() {
            let y = self.re.neg().sqrt_canon()?;
            let res = Self { re: FpMont::ZERO, im: y };
            let neg = res.neg();
            return Some(if res.cmp_canonical(neg) != Ordering::Greater { res } else { neg });
        }
        let y = self.im.mul(x.double().inv());
        let res = Self { re: x, im: y };
        let neg = res.neg();
        Some(if res.cmp_canonical(neg) != Ordering::Greater { res } else { neg })
    }

    /// Specialized Montgomery batch-inversion projective square root over `F_{p^2}`:
    /// reduces up to 7 `F_p` inversions to a single `F_p` inversion.
    fn batch_sqrt_p7(u_sq: &[Self; 8]) -> Option<[Self; 8]> {
        let lead = (0..8).find(|&a| !u_sq[a].is_zero())?;
        let inv_l = u_sq[lead].inv();
        let mut r = [Self::ZERO; 8];
        let mut need_idx = [0usize; 8];
        let mut need_num = [FpMont::<S, N>::ZERO; 8];
        let mut need_den = [FpMont::<S, N>::ZERO; 8];
        let mut n_inv = 0usize;

        for a in 0..8 {
            if a == lead {
                r[a] = Self::ONE;
            } else if !u_sq[a].is_zero() {
                let z = u_sq[a].mul(inv_l);
                if z.im.is_zero() {
                    r[a] = z.sqrt()?;
                } else {
                    let nrm = z.re.sqr().add(z.im.sqr());
                    let d = nrm.sqrt_canon()?;
                    let u_re = match z.re.add(d).mul(FpMont::INV2).sqrt_canon() {
                        Some(val) => val,
                        None => z.re.sub(d).mul(FpMont::INV2).sqrt_canon()?,
                    };
                    if u_re.is_zero() {
                        r[a] = Self { re: FpMont::ZERO, im: z.re.neg().sqrt_canon()? };
                    } else {
                        r[a].re = u_re;
                        need_idx[n_inv] = a;
                        need_num[n_inv] = z.im;
                        need_den[n_inv] = u_re.double();
                        n_inv += 1;
                    }
                }
            }
        }
        if n_inv > 0 {
            let mut pref = [FpMont::<S, N>::ONE; 8];
            pref[0] = need_den[0];
            for k in 1..n_inv {
                pref[k] = pref[k - 1].mul(need_den[k]);
            }
            let mut inv_all = pref[n_inv - 1].inv();
            for k in (1..n_inv).rev() {
                let inv_k = inv_all.mul(pref[k - 1]);
                r[need_idx[k]].im = need_num[k].mul(inv_k);
                inv_all = inv_all.mul(need_den[k]);
            }
            r[need_idx[0]].im = need_num[0].mul(inv_all);
        }
        Some(r)
    }

    fn cmp_canonical(self, rhs: Self) -> Ordering {
        match self.re.cmp_std(rhs.re) {
            Ordering::Equal => self.im.cmp_std(rhs.im),
            ord => ord,
        }
    }

    #[inline(always)]
    fn conj(self) -> Self {
        Self { re: self.re, im: self.im.neg() }
    }

    #[inline]
    fn norm_fp_is_qr(self) -> bool {
        if self.is_zero() {
            return true;
        }
        let nrm = self.re.sqr().add(self.im.sqr());
        nrm.is_qr_or_zero()
    }

    fn pow_limbs_slice(self, exp: &[u64]) -> Self {
        let mut acc = Self::ONE;
        let mut started = false;
        for &e in exp.iter().rev() {
            if !started && e == 0 {
                continue;
            }
            let top_bit = if started { 63 } else { 63 - e.leading_zeros() as usize };
            for bit in (0..=top_bit).rev() {
                if started {
                    acc = acc.sqr();
                }
                if ((e >> bit) & 1) != 0 {
                    acc = if started { acc.mul(self) } else { self };
                    started = true;
                }
            }
        }
        acc
    }

    fn from_u64_pair(re: u64, im: u64) -> Self {
        Self { re: FpMont::from_u64(re), im: FpMont::from_u64(im) }
    }

    fn from_le_bytes(re: &[u8], im: &[u8]) -> Self {
        Self { re: FpMont::from_le_bytes(re), im: FpMont::from_le_bytes(im) }
    }

    fn from_le_bytes_strict(re: &[u8], im: &[u8]) -> Option<Self> {
        Some(Self {
            re: FpMont::from_le_bytes_strict(re)?,
            im: FpMont::from_le_bytes_strict(im)?,
        })
    }

    fn to_le_bytes(self) -> Vec<u8> {
        let mut out = Vec::with_capacity(2 * S::BYTE_LEN);
        out.extend_from_slice(&self.re.to_le_bytes());
        out.extend_from_slice(&self.im.to_le_bytes());
        out
    }

    fn to_le_hex(self) -> [String; 2] {
        [self.re.to_le_hex(), self.im.to_le_hex()]
    }

    fn to_std_limbs_vec(self) -> (Vec<u64>, Vec<u64>) {
        (self.re.to_std().to_vec(), self.im.to_std().to_vec())
    }

    fn from_std_limbs_slice(re: &[u64], im: &[u64]) -> Option<Self> {
        if re.iter().skip(N).any(|&x| x != 0) || im.iter().skip(N).any(|&x| x != 0) {
            return None;
        }
        let mut r_arr = [0u64; N];
        let mut i_arr = [0u64; N];
        for k in 0..N {
            if k < re.len() {
                r_arr[k] = re[k];
            }
            if k < im.len() {
                i_arr[k] = im[k];
            }
        }
        Some(Self {
            re: FpMont::from_std_strict(r_arr)?,
            im: FpMont::from_std_strict(i_arr)?,
        })
    }

    fn prime_limbs_vec() -> Vec<u64> {
        S::P.to_vec()
    }
}

// ============================================================================
// Built-in Cryptographic & Control Prime Specifications
// ============================================================================

/// Small control prime `p = 83 == 27 (mod 28)` (1 limb).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct SpecP83;
impl PrimeSpec<1> for SpecP83 {
    const P: [u64; 1] = [0x0000_0000_0000_0053];
    const P_INV64: u64 = 0x5c87_b5f9_d4d1_bc25;
    const R1: [u64; 1] = [0x0000_0000_0000_0024];
    const R2: [u64; 1] = [0x0000_0000_0000_0033];
    const INV2: [u64; 1] = [0x0000_0000_0000_0012];
    const HALF: [u64; 1] = [0x0000_0000_0000_0029];
    const SQRT_EXP: [u64; 1] = [0x0000_0000_0000_0015];
    const INV_EXP: [u64; 1] = [0x0000_0000_0000_0051];
    const BYTE_LEN: usize = 1;
}
pub type Fp2P83 = Fp2Mont<SpecP83, 1>;
pub const P83_RSEED_MONT: FpMont<SpecP83, 1> = FpMont::from_mont_raw([0x0000_0000_0000_000f]);

/// Small control prime `p = 131 == 3 (mod 4)` (1 limb).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct SpecP131;
impl PrimeSpec<1> for SpecP131 {
    const P: [u64; 1] = [0x0000_0000_0000_0083];
    const P_INV64: u64 = 0xfc17_734c_36b7_b1d5;
    const R1: [u64; 1] = [0x0000_0000_0000_0041];
    const R2: [u64; 1] = [0x0000_0000_0000_0021];
    const INV2: [u64; 1] = [0x0000_0000_0000_0062];
    const HALF: [u64; 1] = [0x0000_0000_0000_0041];
    const SQRT_EXP: [u64; 1] = [0x0000_0000_0000_0021];
    const INV_EXP: [u64; 1] = [0x0000_0000_0000_0081];
    const BYTE_LEN: usize = 1;
}
pub type Fp2P131 = Fp2Mont<SpecP131, 1>;

/// Grover-128 walk prime `p = 2^87 + 243 == 27 (mod 28)` (2 limbs).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct SpecP88Walk;
impl PrimeSpec<2> for SpecP88Walk {
    const P: [u64; 2] = [0x0000_0000_0000_00f3, 0x0000_0000_0080_0000];
    const P_INV64: u64 = 0x9bea_ee17_2d4c_e7c5;
    const R1: [u64; 2] = [0xfffe_1a00_0000_00f3, 0x0000_0000_007f_ffff];
    const R2: [u64; 2] = [0xffff_ffff_fff9_28b1, 0x0000_0000_0023_ffff];
    const INV2: [u64; 2] = [0xffff_0d00_0000_00f3, 0x0000_0000_007f_ffff];
    const HALF: [u64; 2] = [0x0000_0000_0000_0079, 0x0000_0000_0040_0000];
    const SQRT_EXP: [u64; 2] = [0x0000_0000_0000_003d, 0x0000_0000_0020_0000];
    const INV_EXP: [u64; 2] = [0x0000_0000_0000_00f1, 0x0000_0000_0080_0000];
    const BYTE_LEN: usize = 11;
}
pub type Fp2P88Walk = Fp2Mont<SpecP88Walk, 2>;
pub const P88_RSEED_MONT: FpMont<SpecP88Walk, 2> =
    FpMont::from_mont_raw([0xc856_54d2_8a9b_1097, 0x0000_0000_0070_c37f]);

/// Tani-128 walk prime `p = 2^129 + 75 == 27 (mod 28)` (3 limbs).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct SpecP130Walk;
impl PrimeSpec<3> for SpecP130Walk {
    const P: [u64; 3] = [0x0000_0000_0000_004b, 0x0000_0000_0000_0000, 0x0000_0000_0000_0002];
    const P_INV64: u64 = 0xd036_9d03_69d0_369d;
    const R1: [u64; 3] = [0x8000_0000_0000_004b, 0xffff_ffff_ffff_ffda, 0x0000_0000_0000_0001];
    const R2: [u64; 3] = [0xffff_ffff_ffff_320b, 0x3fff_ffff_ffff_ffff, 0x0000_0000_0000_0000];
    const INV2: [u64; 3] = [0x4000_0000_0000_004b, 0xffff_ffff_ffff_ffed, 0x0000_0000_0000_0001];
    const HALF: [u64; 3] = [0x0000_0000_0000_0025, 0x0000_0000_0000_0000, 0x0000_0000_0000_0001];
    const SQRT_EXP: [u64; 3] = [0x0000_0000_0000_0013, 0x8000_0000_0000_0000, 0x0000_0000_0000_0000];
    const INV_EXP: [u64; 3] = [0x0000_0000_0000_0049, 0x0000_0000_0000_0000, 0x0000_0000_0000_0002];
    const BYTE_LEN: usize = 17;
}
pub type Fp2P130Walk = Fp2Mont<SpecP130Walk, 3>;
pub const P130_RSEED_MONT: FpMont<SpecP130Walk, 3> =
    FpMont::from_mont_raw([0x14d8_0dc6_8546_5e3f, 0xe759_374a_c05c_a1f8, 0x0000_0000_0000_0000]);

/// 6D-Kani prime `P130_C11 = 11 * 2^126 - 1` (130-bit, 3 limbs).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct SpecP130C11;
impl PrimeSpec<3> for SpecP130C11 {
    const P: [u64; 3] = [0xffff_ffff_ffff_ffff, 0xbfff_ffff_ffff_ffff, 0x0000_0000_0000_0002];
    const P_INV64: u64 = 0x0000_0000_0000_0001;
    const R1: [u64; 3] = [0x5d17_45d1_745d_1745, 0x4000_0000_0000_0000, 0x0000_0000_0000_0002];
    const R2: [u64; 3] = [0xc087_67ab_5f34_e47e, 0xb91f_bc4c_2a50_658d, 0x0000_0000_0000_0002];
    const INV2: [u64; 3] = [0x2e8b_a2e8_ba2e_8ba2, 0x8000_0000_0000_0000, 0x0000_0000_0000_0002];
    const HALF: [u64; 3] = [0xffff_ffff_ffff_ffff, 0x5fff_ffff_ffff_ffff, 0x0000_0000_0000_0001];
    const SQRT_EXP: [u64; 3] = [0x0000_0000_0000_0000, 0xb000_0000_0000_0000, 0x0000_0000_0000_0000];
    const INV_EXP: [u64; 3] = [0xffff_ffff_ffff_fffd, 0xbfff_ffff_ffff_ffff, 0x0000_0000_0000_0002];
    const BYTE_LEN: usize = 17;
}
pub type Fp2P130C11 = Fp2Mont<SpecP130C11, 3>;

/// 6D-Kani prime `P192_C69 = 138 * 2^184 - 1` (192-bit, 3 limbs).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct SpecP192C69;
impl PrimeSpec<3> for SpecP192C69 {
    const P: [u64; 3] = [0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff, 0x89ff_ffff_ffff_ffff];
    const P_INV64: u64 = 0x0000_0000_0000_0001;
    const R1: [u64; 3] = [0x0000_0000_0000_0001, 0x0000_0000_0000_0000, 0x7600_0000_0000_0000];
    const R2: [u64; 3] = [0x1dae_6076_b981_dae9, 0x76b9_81da_e607_6b98, 0x40e6_076b_981d_ae60];
    const INV2: [u64; 3] = [0x0000_0000_0000_0000, 0x0000_0000_0000_0000, 0x8000_0000_0000_0000];
    const HALF: [u64; 3] = [0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff, 0x44ff_ffff_ffff_ffff];
    const SQRT_EXP: [u64; 3] = [0x0000_0000_0000_0000, 0x0000_0000_0000_0000, 0x2280_0000_0000_0000];
    const INV_EXP: [u64; 3] = [0xffff_ffff_ffff_fffd, 0xffff_ffff_ffff_ffff, 0x89ff_ffff_ffff_ffff];
    const BYTE_LEN: usize = 24;
}
pub type Fp2P192C69 = Fp2Mont<SpecP192C69, 3>;

/// 6D-Kani prime `P194_C19 = 19 * 2^189 - 1` (194-bit, 4 limbs).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct SpecP194C19;
impl PrimeSpec<4> for SpecP194C19 {
    const P: [u64; 4] = [
        0xffff_ffff_ffff_ffff,
        0xffff_ffff_ffff_ffff,
        0x5fff_ffff_ffff_ffff,
        0x0000_0000_0000_0002,
    ];
    const P_INV64: u64 = 0x0000_0000_0000_0001;
    const R1: [u64; 4] = [
        0x6bca_1af2_86bc_a1af,
        0x0000_0000_0000_0000,
        0x6000_0000_0000_0000,
        0x0000_0000_0000_0000,
    ];
    const R2: [u64; 4] = [
        0xa53a_dbd5_7397_0c0e,
        0xcf11_ba81_104f_6c7f,
        0x6f28_6bca_1af2_86bc,
        0x0000_0000_0000_0000,
    ];
    const INV2: [u64; 4] = [
        0x35e5_0d79_435e_50d7,
        0x0000_0000_0000_0000,
        0x6000_0000_0000_0000,
        0x0000_0000_0000_0001,
    ];
    const HALF: [u64; 4] = [
        0xffff_ffff_ffff_ffff,
        0xffff_ffff_ffff_ffff,
        0x2fff_ffff_ffff_ffff,
        0x0000_0000_0000_0001,
    ];
    const SQRT_EXP: [u64; 4] = [
        0x0000_0000_0000_0000,
        0x0000_0000_0000_0000,
        0x9800_0000_0000_0000,
        0x0000_0000_0000_0000,
    ];
    const INV_EXP: [u64; 4] = [
        0xffff_ffff_ffff_fffd,
        0xffff_ffff_ffff_ffff,
        0x5fff_ffff_ffff_ffff,
        0x0000_0000_0000_0002,
    ];
    const BYTE_LEN: usize = 25;
}
pub type Fp2P194C19 = Fp2Mont<SpecP194C19, 4>;

#[cfg(test)]
mod tests {
    use super::*;

    fn verify_field<F: FieldExt2>() {
        let a = F::from_u64_pair(7, 11);
        let b = F::from_u64_pair(19, 29);
        assert_eq!(a.mul(a.inv()), F::ONE);
        assert_eq!(b.mul(b.inv()), F::ONE);
        assert_eq!(F::inv2().double(), F::ONE);
        assert_eq!(a.mul_imag().mul_imag(), a.neg());
        assert_eq!(a.mul_phase(1).mul_phase(3), a);
        assert_eq!(a.sqr(), a.mul(a));
        let sq = a.sqr();
        let rt = sq.sqrt().expect("sqrt of square must exist");
        assert_eq!(rt.sqr(), sq);
        let invs = F::batch_inv(&[a, b, a.add(b)]);
        assert_eq!(invs[0].mul(a), F::ONE);
        assert_eq!(invs[1].mul(b), F::ONE);
        assert_eq!(invs[2].mul(a.add(b)), F::ONE);
        let mut pts = [F::ZERO; 8];
        for i in 0..8 {
            let x = F::from_u64_pair((i as u64) + 3, (2 * i as u64) + 5);
            pts[i] = x.sqr();
        }
        let rts = F::batch_sqrt_p7(&pts).expect("batch_sqrt_p7 must succeed");
        let inv0 = pts[0].inv();
        for i in 0..8 {
            assert_eq!(rts[i].sqr(), pts[i].mul(inv0));
        }
    }

    #[test]
    fn test_all_builtin_fields() {
        verify_field::<Fp2P83>();
        verify_field::<Fp2P131>();
        verify_field::<Fp2P88Walk>();
        verify_field::<Fp2P130Walk>();
        verify_field::<Fp2P130C11>();
        verify_field::<Fp2P192C69>();
        verify_field::<Fp2P194C19>();
    }
}
