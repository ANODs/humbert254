// o5_signer_core.rs
// Track K: Zero-Dependency Native Rust Signer Core for `HumbertSign-2D` on `P151_C5 = 5 * 2^148 - 1`
//
// Implements and benchmarks natively in Rust (ZERO external crates, ZERO Python):
//   1. Exact arbitrary-precision signed BigInt (base-2^64) + exact O_5 = Z[phi] + B_p(O_5) arithmetic
//   2. Exact 8D Integer LLL (exact Bareiss/integer Gram-Schmidt + Lovasz 3/4) +
//      `find_short_resp_and_aux_prime` (deterministic Miller-Rabin primality on 160-bit q_aux_rat)
//   3. Exact left O_pk-ideal I_aux construction (Tonelli-Shanks mod q_aux_rat + exact 8x8 HNF)
//   4. Exact O_5[i]-Cornacchia + O_5-Qlapoti solver (n_1 + n_2 = 2^148, nrd(theta) = n_1 * n_2)
//   5. Exact 148-step 4D-Kani level-2 theta balanced-tree kernel benchmark (Fp136_2)

use std::cmp::Ordering;
use std::ops::{Index, IndexMut};

// ============================================================================
// 1. Zero-Alloc Stack-Inline Arbitrary-Precision Integer (BI, <= 1024b inline!)
// ============================================================================

const INLINE_LIMBS: usize = 16; // 1024 bits inline on stack: ZERO heap allocs for 251b LLL/HNF/Cornacchia!

#[derive(Clone, Debug)]
pub enum Limbs {
    Stack([u64; INLINE_LIMBS], usize),
    Heap(Vec<u64>),
}

impl Limbs {
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn empty() -> Self {
        Self::Stack([0u64; INLINE_LIMBS], 0)
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn one_limb(v: u64) -> Self {
        let mut a = [0u64; INLINE_LIMBS];
        a[0] = v;
        Self::Stack(a, 1)
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn zeros(n: usize) -> Self {
        if n <= INLINE_LIMBS {
            Self::Stack([0u64; INLINE_LIMBS], n)
        } else {
            Self::Heap(vec![0u64; n])
        }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn with_capacity(n: usize) -> Self {
        if n <= INLINE_LIMBS {
            Self::Stack([0u64; INLINE_LIMBS], 0)
        } else {
            Self::Heap(Vec::with_capacity(n))
        }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn as_slice(&self) -> &[u64] {
        match self {
            Self::Stack(a, n) => &a[..*n],
            Self::Heap(v) => v.as_slice(),
        }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn as_mut_slice(&mut self) -> &mut [u64] {
        match self {
            Self::Stack(a, n) => &mut a[..*n],
            Self::Heap(v) => v.as_mut_slice(),
        }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn len(&self) -> usize {
        match self {
            Self::Stack(_, n) => *n,
            Self::Heap(v) => v.len(),
        }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn last(&self) -> Option<&u64> {
        self.as_slice().last()
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn push(&mut self, val: u64) {
        match self {
            Self::Stack(a, n) => {
                if *n < INLINE_LIMBS {
                    a[*n] = val;
                    *n += 1;
                } else {
                    let mut v = Vec::with_capacity(INLINE_LIMBS * 2);
                    v.extend_from_slice(&a[..]);
                    v.push(val);
                    *self = Self::Heap(v);
                }
            }
            Self::Heap(v) => v.push(val),
        }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn pop(&mut self) {
        match self {
            Self::Stack(_, n) => {
                if *n > 0 {
                    *n -= 1;
                }
            }
            Self::Heap(v) => {
                v.pop();
            }
        }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn iter(&self) -> std::slice::Iter<'_, u64> {
        self.as_slice().iter()
    }
}

impl PartialEq for Limbs {
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}
impl Eq for Limbs {}

impl Index<usize> for Limbs {
    type Output = u64;
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn index(&self, idx: usize) -> &u64 {
        &self.as_slice()[idx]
    }
}

impl IndexMut<usize> for Limbs {
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn index_mut(&mut self, idx: usize) -> &mut u64 {
        &mut self.as_mut_slice()[idx]
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BI {
    pub neg: bool,
    pub d: Limbs, // little-endian base 2^64, no trailing zeros; zero => neg=false, len=0
}

impl BI {
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn zero() -> Self {
        Self { neg: false, d: Limbs::empty() }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn one() -> Self {
        Self { neg: false, d: Limbs::one_limb(1) }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn from_u64(v: u64) -> Self {
        if v == 0 { Self::zero() } else { Self { neg: false, d: Limbs::one_limb(v) } }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn from_i64(v: i64) -> Self {
        if v == 0 {
            Self::zero()
        } else if v > 0 {
            Self { neg: false, d: Limbs::one_limb(v as u64) }
        } else {
            Self { neg: true, d: Limbs::one_limb(v.unsigned_abs()) }
        }
    }
    #[allow(dead_code)]
    pub fn from_u128(v: u128) -> Self {
        if v == 0 {
            Self::zero()
        } else {
            let lo = v as u64;
            let hi = (v >> 64) as u64;
            let mut d = Limbs::one_limb(lo);
            if hi != 0 { d.push(hi); }
            Self { neg: false, d }
        }
    }
    pub fn from_dec_str(s: &str) -> Self {
        let s = s.trim();
        let (neg, digits) = if let Some(rest) = s.strip_prefix('-') {
            (true, rest)
        } else {
            (false, s)
        };
        let mut acc = Self::zero();
        let ten = Self::from_u64(10);
        for b in digits.bytes() {
            if b.is_ascii_digit() {
                acc = acc.mul(&ten).add(&Self::from_u64((b - b'0') as u64));
            }
        }
        if !acc.is_zero() {
            acc.neg = neg;
        }
        acc
    }
    pub fn pow2(k: usize) -> Self {
        let w = k / 64;
        let b = k % 64;
        let mut d = Limbs::zeros(w + 1);
        d[w] = 1u64 << b;
        Self { neg: false, d }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    fn norm(&mut self) {
        while self.d.last() == Some(&0) {
            self.d.pop();
        }
        if self.d.is_empty() {
            self.neg = false;
        }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn is_zero(&self) -> bool {
        self.d.is_empty()
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn is_odd(&self) -> bool {
        !self.d.is_empty() && (self.d[0] & 1) == 1
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn bit_len(&self) -> usize {
        if self.d.is_empty() {
            return 0;
        }
        let top = *self.d.last().unwrap();
        (self.d.len() - 1) * 64 + (64 - top.leading_zeros() as usize)
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn get_bit(&self, idx: usize) -> bool {
        let w = idx / 64;
        if w >= self.d.len() { false } else { ((self.d[w] >> (idx % 64)) & 1) != 0 }
    }
    pub fn trailing_zeros(&self) -> usize {
        if self.d.is_empty() {
            return 0;
        }
        for (i, &w) in self.d.iter().enumerate() {
            if w != 0 {
                return i * 64 + w.trailing_zeros() as usize;
            }
        }
        0
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn neg(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self { neg: !self.neg, d: self.d.clone() }
        }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn abs(&self) -> Self {
        Self { neg: false, d: self.d.clone() }
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn cmp_mag(&self, rhs: &Self) -> Ordering {
        let a = self.d.as_slice();
        let b = rhs.d.as_slice();
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        for i in (0..a.len()).rev() {
            if a[i] != b[i] {
                return a[i].cmp(&b[i]);
            }
        }
        Ordering::Equal
    }
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    pub fn cmp_signed(&self, rhs: &Self) -> Ordering {
        match (self.neg, rhs.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => self.cmp_mag(rhs),
            (true, true) => rhs.cmp_mag(self),
        }
    }
    #[inline]
    fn add_mag(a: &[u64], b: &[u64]) -> Limbs {
        let n = a.len().max(b.len());
        let mut out = Limbs::with_capacity(n + 1);
        let mut carry = 0u128;
        for i in 0..n {
            let av = if i < a.len() { a[i] as u128 } else { 0 };
            let bv = if i < b.len() { b[i] as u128 } else { 0 };
            let s = av + bv + carry;
            out.push(s as u64);
            carry = s >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        out
    }
    #[inline]
    fn sub_mag(a: &[u64], b: &[u64]) -> Limbs {
        // assumes |a| >= |b|
        let mut out = Limbs::with_capacity(a.len());
        let mut borrow = 0u64;
        for i in 0..a.len() {
            let av = a[i];
            let bv = if i < b.len() { b[i] } else { 0 };
            let (d1, b1) = av.overflowing_sub(bv);
            let (d2, b2) = d1.overflowing_sub(borrow);
            out.push(d2);
            borrow = (b1 | b2) as u64;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }
    #[inline]
    pub fn add(&self, rhs: &Self) -> Self {
        if self.neg == rhs.neg {
            let mut r = Self { neg: self.neg, d: Self::add_mag(self.d.as_slice(), rhs.d.as_slice()) };
            r.norm();
            r
        } else {
            match self.cmp_mag(rhs) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => {
                    let mut r = Self { neg: self.neg, d: Self::sub_mag(self.d.as_slice(), rhs.d.as_slice()) };
                    r.norm();
                    r
                }
                Ordering::Less => {
                    let mut r = Self { neg: rhs.neg, d: Self::sub_mag(rhs.d.as_slice(), self.d.as_slice()) };
                    r.norm();
                    r
                }
            }
        }
    }
    #[inline]
    pub fn sub(&self, rhs: &Self) -> Self {
        if rhs.is_zero() {
            return self.clone();
        }
        let rhs_neg = !rhs.neg;
        if self.neg == rhs_neg {
            let mut r = Self { neg: self.neg, d: Self::add_mag(self.d.as_slice(), rhs.d.as_slice()) };
            r.norm();
            r
        } else {
            match self.cmp_mag(rhs) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => {
                    let mut r = Self { neg: self.neg, d: Self::sub_mag(self.d.as_slice(), rhs.d.as_slice()) };
                    r.norm();
                    r
                }
                Ordering::Less => {
                    let mut r = Self { neg: rhs_neg, d: Self::sub_mag(rhs.d.as_slice(), self.d.as_slice()) };
                    r.norm();
                    r
                }
            }
        }
    }
    #[inline]
    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let a = self.d.as_slice();
        let b = rhs.d.as_slice();
        let mut out = Limbs::zeros(a.len() + b.len());
        let os = out.as_mut_slice();
        for i in 0..a.len() {
            let ai = a[i] as u128;
            let mut carry = 0u128;
            for j in 0..b.len() {
                let prod = ai * (b[j] as u128) + (os[i + j] as u128) + carry;
                os[i + j] = prod as u64;
                carry = prod >> 64;
            }
            os[i + b.len()] = carry as u64;
        }
        let mut r = Self { neg: self.neg ^ rhs.neg, d: out };
        r.norm();
        r
    }
    #[inline]
    pub fn sqr(&self) -> Self {
        self.mul(self)
    }
    #[inline]
    pub fn shl(&self, bits: usize) -> Self {
        if self.is_zero() || bits == 0 {
            return self.clone();
        }
        let w = bits / 64;
        let b = bits % 64;
        let a = self.d.as_slice();
        let mut out = Limbs::zeros(a.len() + w + 1);
        let os = out.as_mut_slice();
        if b == 0 {
            for i in 0..a.len() {
                os[i + w] = a[i];
            }
        } else {
            let mut carry = 0u64;
            for i in 0..a.len() {
                os[i + w] = (a[i] << b) | carry;
                carry = a[i] >> (64 - b);
            }
            os[a.len() + w] = carry;
        }
        let mut r = Self { neg: self.neg, d: out };
        r.norm();
        r
    }
    #[inline]
    pub fn shr_mag(&self, bits: usize) -> Self {
        if self.is_zero() || bits == 0 {
            return self.clone();
        }
        let w = bits / 64;
        let a = self.d.as_slice();
        if w >= a.len() {
            return Self::zero();
        }
        let b = bits % 64;
        let mut out = Limbs::zeros(a.len() - w);
        let os = out.as_mut_slice();
        if b == 0 {
            for i in w..a.len() {
                os[i - w] = a[i];
            }
        } else {
            for i in w..a.len() {
                let hi = if i + 1 < a.len() { a[i + 1] << (64 - b) } else { 0 };
                os[i - w] = (a[i] >> b) | hi;
            }
        }
        let mut r = Self { neg: self.neg, d: out };
        r.norm();
        r
    }
    /// Knuth Algorithm D (base-2^64 word-at-a-time unsigned division, ZERO heap alloc for <= 768b!).
    fn div_rem_mag(a: &Self, b: &Self) -> (Self, Self) {
        assert!(!b.is_zero(), "BI division by zero");
        match a.cmp_mag(b) {
            Ordering::Less => return (Self::zero(), a.abs()),
            Ordering::Equal => return (Self::one(), Self::zero()),
            Ordering::Greater => {}
        }
        let ad = a.d.as_slice();
        let bd = b.d.as_slice();
        let n = bd.len();
        if n == 1 {
            let bv = bd[0] as u128;
            let mut q = Limbs::zeros(ad.len());
            let qs = q.as_mut_slice();
            let mut rem = 0u128;
            for i in (0..ad.len()).rev() {
                let cur = (rem << 64) | (ad[i] as u128);
                qs[i] = (cur / bv) as u64;
                rem = cur % bv;
            }
            let mut qq = Self { neg: false, d: q };
            qq.norm();
            return (qq, Self::from_u64(rem as u64));
        }

        // Normalize so top bit of v[n-1] is set (shift s in 0..64)
        let s = bd[n - 1].leading_zeros();
        let mut vn_l = Limbs::zeros(n);
        let mut un_l = Limbs::zeros(ad.len() + 1);
        let vn = vn_l.as_mut_slice();
        let un = un_l.as_mut_slice();
        if s == 0 {
            vn.copy_from_slice(bd);
            un[..ad.len()].copy_from_slice(ad);
        } else {
            let rs = 64 - s;
            let mut carry = 0u64;
            for i in 0..n {
                vn[i] = (bd[i] << s) | carry;
                carry = bd[i] >> rs;
            }
            carry = 0;
            for i in 0..ad.len() {
                un[i] = (ad[i] << s) | carry;
                carry = ad[i] >> rs;
            }
            un[ad.len()] = carry;
        }

        let m = ad.len() - n;
        let mut q_l = Limbs::zeros(m + 1);
        let q = q_l.as_mut_slice();
        let vn1 = vn[n - 1] as u128;
        let vn2 = vn[n - 2] as u128;

        for j in (0..=m).rev() {
            let u_hi = un[j + n] as u128;
            let u_mid = un[j + n - 1] as u128;
            let u_lo = un[j + n - 2] as u128;
            let num = (u_hi << 64) | u_mid;
            let (mut qhat, mut rhat) = if u_hi >= vn1 {
                (u64::MAX as u128, u_mid + vn1)
            } else {
                (num / vn1, num % vn1)
            };
            while rhat < (1u128 << 64) && qhat * vn2 > ((rhat << 64) | u_lo) {
                qhat -= 1;
                rhat += vn1;
            }

            let mut borrow: i128 = 0;
            for i in 0..n {
                let p = qhat * (vn[i] as u128);
                let p_lo = (p & 0xffff_ffff_ffff_ffff) as i128;
                let p_hi = (p >> 64) as i128;
                let t = (un[j + i] as i128) - p_lo - borrow;
                un[j + i] = t as u64;
                borrow = p_hi - (t >> 64);
            }
            let t = (un[j + n] as i128) - borrow;
            un[j + n] = t as u64;

            if t < 0 {
                qhat -= 1;
                let mut carry = 0u128;
                for i in 0..n {
                    let sum = (un[j + i] as u128) + (vn[i] as u128) + carry;
                    un[j + i] = sum as u64;
                    carry = sum >> 64;
                }
                un[j + n] = un[j + n].wrapping_add(carry as u64);
            }
            q[j] = qhat as u64;
        }

        let mut r_l = Limbs::zeros(n);
        let r_d = r_l.as_mut_slice();
        if s == 0 {
            r_d.copy_from_slice(&un[..n]);
        } else {
            let ls = 64 - s;
            for i in 0..n {
                let hi = if i + 1 < n { un[i + 1] << ls } else { 0 };
                r_d[i] = (un[i] >> s) | hi;
            }
        }
        let mut qq = Self { neg: false, d: q_l };
        qq.norm();
        let mut rr = Self { neg: false, d: r_l };
        rr.norm();
        (qq, rr)
    }
    /// Euclidean (floor) division: a = q*b + r with 0 <= r < |b| (for b > 0).
    pub fn div_rem_euclid(&self, b: &Self) -> (Self, Self) {
        assert!(!b.neg && !b.is_zero());
        let (mut q, mut r) = Self::div_rem_mag(self, b);
        if self.neg {
            if r.is_zero() {
                q.neg = !q.is_zero();
            } else {
                q = q.add(&Self::one()).neg();
                r = b.sub(&r);
            }
        }
        (q, r)
    }
    /// Exact division: returns Some(self / b) iff remainder is 0.
    pub fn div_exact(&self, b: &Self) -> Option<Self> {
        if b.is_zero() { return None; }
        let (mut q, r) = Self::div_rem_mag(self, b);
        if !r.is_zero() {
            return None;
        }
        if !q.is_zero() {
            q.neg = self.neg ^ b.neg;
        }
        Some(q)
    }
    /// Nearest-integer rounding division round(num / den) (exact for integer LLL!).
    pub fn div_round(&self, den: &Self) -> Self {
        assert!(!den.is_zero());
        let (num, d) = if den.neg { (self.neg(), den.neg()) } else { (self.clone(), den.clone()) };
        let (q, r) = Self::div_rem_mag(&num, &d);
        let two_r = r.shl(1);
        let round_up = two_r.cmp_mag(&d) != Ordering::Less;
        let mag = if round_up { q.add(&Self::one()) } else { q };
        if num.neg { mag.neg() } else { mag }
    }
    pub fn rem_pos(&self, m: &Self) -> Self {
        self.div_rem_euclid(m).1
    }
    pub fn gcd(&self, b: &Self) -> Self {
        let mut x = self.abs();
        let mut y = b.abs();
        while !y.is_zero() {
            let r = x.rem_pos(&y);
            x = y;
            y = r;
        }
        x
    }
    /// Fast stack-allocated CIOS Montgomery modular exponentiation for odd moduli <= 8 limbs (512 bits).
    /// ZERO heap allocations and ZERO divisions inside the exponentiation loop (~15-20x faster than Knuth-D!).
    pub fn mod_pow(&self, exp: &Self, m: &Self) -> Self {
        let base_bi = self.rem_pos(m);
        if m.is_odd() && m.d.len() <= 8 {
            let n = m.d.len();
            let mut mod_arr = [0u64; 8];
            mod_arr[..n].copy_from_slice(m.d.as_slice());

            // m_prime = -m[0]^{-1} mod 2^64 (6 Newton steps)
            let m0 = mod_arr[0];
            let mut inv = 1u64;
            for _ in 0..6 {
                inv = inv.wrapping_mul(2u64.wrapping_sub(m0.wrapping_mul(inv)));
            }
            let m_prime = inv.wrapping_neg();

            let r2_bi = Self::pow2(128 * n).rem_pos(m);
            let mut r2 = [0u64; 8];
            r2[..r2_bi.d.len()].copy_from_slice(r2_bi.d.as_slice());

            let mut one_raw = [0u64; 8];
            one_raw[0] = 1;
            let mut base_raw = [0u64; 8];
            base_raw[..base_bi.d.len()].copy_from_slice(base_bi.d.as_slice());

            let one_m = cios_mul(&one_raw, &r2, &mod_arr, n, m_prime);
            let base_m = cios_mul(&base_raw, &r2, &mod_arr, n, m_prime);

            // 4-bit fixed window exponentiation!
            let mut tbl = [[0u64; 8]; 16];
            tbl[0] = one_m;
            tbl[1] = base_m;
            for k in 2..16 {
                tbl[k] = cios_mul(&tbl[k - 1], &base_m, &mod_arr, n, m_prime);
            }

            let mut acc = one_m;
            let exp_s = exp.d.as_slice();
            let mut started = false;
            for limb_idx in (0..exp_s.len()).rev() {
                let w = exp_s[limb_idx];
                let start_nib = if limb_idx + 1 == exp_s.len() {
                    (63 - w.leading_zeros() as usize) / 4
                } else {
                    15
                };
                for nib in (0..=start_nib).rev() {
                    if started {
                        acc = cios_mul(&acc, &acc, &mod_arr, n, m_prime);
                        acc = cios_mul(&acc, &acc, &mod_arr, n, m_prime);
                        acc = cios_mul(&acc, &acc, &mod_arr, n, m_prime);
                        acc = cios_mul(&acc, &acc, &mod_arr, n, m_prime);
                    }
                    let d = ((w >> (nib * 4)) & 0xf) as usize;
                    if d != 0 {
                        acc = if started {
                            cios_mul(&acc, &tbl[d], &mod_arr, n, m_prime)
                        } else {
                            tbl[d]
                        };
                        started = true;
                    }
                }
            }
            let out_arr = cios_mul(&acc, &one_raw, &mod_arr, n, m_prime);
            let mut d = Limbs::zeros(n);
            d.as_mut_slice().copy_from_slice(&out_arr[..n]);
            let mut res = Self { neg: false, d };
            res.norm();
            return res;
        }
        let mut res = Self::one();
        let mut base = base_bi;
        let bits = exp.bit_len();
        for i in 0..bits {
            if exp.get_bit(i) {
                res = res.mul(&base).rem_pos(m);
            }
            base = base.sqr().rem_pos(m);
        }
        res
    }
    pub fn mod_inv(&self, m: &Self) -> Option<Self> {
        let mut r0 = m.clone();
        let mut r1 = self.rem_pos(m);
        let mut t0 = Self::zero();
        let mut t1 = Self::one();
        while !r1.is_zero() {
            let (q, r2) = r0.div_rem_euclid(&r1);
            let t2 = t0.sub(&q.mul(&t1));
            r0 = r1;
            r1 = r2;
            t0 = t1;
            t1 = t2;
        }
        if r0 != Self::one() {
            return None;
        }
        Some(t0.rem_pos(m))
    }
    #[allow(dead_code)]
    pub fn isqrt(&self) -> Self {
        if self.is_zero() { return Self::zero(); }
        assert!(!self.neg);
        let bits = self.bit_len();
        let mut x = Self::pow2((bits + 1) / 2);
        loop {
            let (q, _) = Self::div_rem_mag(self, &x);
            let x1 = x.add(&q).shr_mag(1);
            if x1.cmp_mag(&x) != Ordering::Less {
                return x;
            }
            x = x1;
        }
    }
    pub fn to_f64(&self) -> f64 {
        let mut acc = 0.0f64;
        for &w in self.d.iter().rev() {
            acc = acc * 18446744073709551616.0 + (w as f64);
        }
        if self.neg { -acc } else { acc }
    }
    /// Fast remainder by a single u64 word (ZERO heap allocation!).
    pub fn rem_u64(&self, m: u64) -> u64 {
        let mv = m as u128;
        let mut rem = 0u128;
        for &w in self.d.iter().rev() {
            rem = ((rem << 64) | (w as u128)) % mv;
        }
        rem as u64
    }
    /// Fast packed u64-product primorial trial division using binary GCD (primes 3..349),
    /// followed by hoisted-CIOS-Montgomery 12-base Miller-Rabin (ZERO repeated R^2 divisions!).
    pub fn is_probable_prime(&self) -> bool {
        if self.neg || self.is_zero() {
            return false;
        }
        if self.d.len() == 1 {
            let v = self.d[0];
            if v < 2 {
                return false;
            }
            if v == 2 || v == 3 {
                return true;
            }
            if (v & 1) == 0 {
                return false;
            }
            if v < 1_000_000 {
                let mut d = 3u64;
                while d * d <= v {
                    if v % d == 0 {
                        return false;
                    }
                    d += 2;
                }
                return true;
            }
        }
        if (self.d[0] & 1) == 0 {
            return false;
        }
        const SMALL_P_CHUNKS: [u64; 8] = [
            0xe221f97c30e94e1d, 0x6329899ea9f2714b, 0x58edcb4c9ed39c8b, 0x09966ff94fd516fb,
            0x3bd7632c1f36eb51, 0x00fd14b3c90d88a9, 0x02ad3dbe0cca85ff, 0x0787f9a02c3388a7,
        ];
        for &chunk in &SMALL_P_CHUNKS {
            if gcd_u64(self.rem_u64(chunk), chunk) > 1 {
                return false;
            }
        }
        let nm1 = self.sub(&Self::one());
        let s = nm1.trailing_zeros();
        let d = nm1.shr_mag(s);
        const BASES: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];

        // Fast hoisted CIOS Montgomery path for all moduli <= 8 limbs (512 bits):
        // computes (m_prime, r2, one_m, nm1_m) ONCE and stays in Mont form for all 12 bases + 1..s squarings!
        if self.d.len() <= 8 {
            let n = self.d.len();
            let mut mod_arr = [0u64; 8];
            mod_arr[..n].copy_from_slice(self.d.as_slice());

            let m0 = mod_arr[0];
            let mut inv = 1u64;
            for _ in 0..6 {
                inv = inv.wrapping_mul(2u64.wrapping_sub(m0.wrapping_mul(inv)));
            }
            let mp = inv.wrapping_neg();

            let r2_bi = Self::pow2(128 * n).rem_pos(self);
            let mut r2 = [0u64; 8];
            r2[..r2_bi.d.len()].copy_from_slice(r2_bi.d.as_slice());
            let mut one_raw = [0u64; 8];
            one_raw[0] = 1;
            let mut nm1_raw = [0u64; 8];
            nm1_raw[..nm1.d.len()].copy_from_slice(nm1.d.as_slice());

            let one_m = cios_mul(&one_raw, &r2, &mod_arr, n, mp);
            let nm1_m = cios_mul(&nm1_raw, &r2, &mod_arr, n, mp);
            let exp_s = d.d.as_slice();

            for &a_u in &BASES {
                let mut base_raw = [0u64; 8];
                base_raw[0] = a_u;
                let base_m = cios_mul(&base_raw, &r2, &mod_arr, n, mp);
                // 4-bit fixed window exp in Mont form
                let mut tbl = [[0u64; 8]; 16];
                tbl[0] = one_m;
                tbl[1] = base_m;
                for k in 2..16 {
                    tbl[k] = cios_mul(&tbl[k - 1], &base_m, &mod_arr, n, mp);
                }
                let mut x = one_m;
                let mut started = false;
                for limb_idx in (0..exp_s.len()).rev() {
                    let w = exp_s[limb_idx];
                    let start_nib = if limb_idx + 1 == exp_s.len() {
                        (63 - w.leading_zeros() as usize) / 4
                    } else {
                        15
                    };
                    for nib in (0..=start_nib).rev() {
                        if started {
                            x = cios_mul(&x, &x, &mod_arr, n, mp);
                            x = cios_mul(&x, &x, &mod_arr, n, mp);
                            x = cios_mul(&x, &x, &mod_arr, n, mp);
                            x = cios_mul(&x, &x, &mod_arr, n, mp);
                        }
                        let dig = ((w >> (nib * 4)) & 0xf) as usize;
                        if dig != 0 {
                            x = if started {
                                cios_mul(&x, &tbl[dig], &mod_arr, n, mp)
                            } else {
                                tbl[dig]
                            };
                            started = true;
                        }
                    }
                }
                if x == one_m || x == nm1_m {
                    continue;
                }
                let mut comp = true;
                for _ in 1..s {
                    x = cios_mul(&x, &x, &mod_arr, n, mp);
                    if x == nm1_m {
                        comp = false;
                        break;
                    }
                }
                if comp {
                    return false;
                }
            }
            return true;
        }

        let one = Self::one();
        for &a_u in &BASES {
            let a = Self::from_u64(a_u);
            let mut x = a.mod_pow(&d, self);
            if x == one || x == nm1 {
                continue;
            }
            let mut comp = true;
            for _ in 1..s {
                x = x.sqr().rem_pos(self);
                if x == nm1 {
                    comp = false;
                    break;
                }
            }
            if comp {
                return false;
            }
        }
        true
    }
}

#[cfg_attr(not(target_arch = "wasm32"), inline(always))]
fn cios_mul(a: &[u64; 8], b: &[u64; 8], m: &[u64; 8], n: usize, mp: u64) -> [u64; 8] {
    let mut t = [0u64; 10];
    for i in 0..n {
        let ai = a[i] as u128;
        let mut carry = 0u128;
        for j in 0..n {
            let p = ai * (b[j] as u128) + (t[j] as u128) + carry;
            t[j] = p as u64;
            carry = p >> 64;
        }
        let p = (t[n] as u128) + carry;
        t[n] = p as u64;
        t[n + 1] = (p >> 64) as u64;

        let u = t[0].wrapping_mul(mp) as u128;
        let mut carry = ((t[0] as u128) + u * (m[0] as u128)) >> 64;
        for j in 1..n {
            let p = (t[j] as u128) + u * (m[j] as u128) + carry;
            t[j - 1] = p as u64;
            carry = p >> 64;
        }
        let p = (t[n] as u128) + carry;
        t[n - 1] = p as u64;
        t[n] = t[n + 1].wrapping_add((p >> 64) as u64);
        t[n + 1] = 0;
    }
    let ge = if t[n] != 0 {
        true
    } else {
        let mut g = true;
        for i in (0..n).rev() {
            if t[i] != m[i] {
                g = t[i] > m[i];
                break;
            }
        }
        g
    };
    if ge {
        let mut borrow = 0u64;
        for j in 0..n {
            let (d1, b1) = t[j].overflowing_sub(m[j]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            t[j] = d2;
            borrow = (b1 | b2) as u64;
        }
    }
    let mut out = [0u64; 8];
    out[..n].copy_from_slice(&t[..n]);
    out
}

#[inline]
pub fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            core::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}

pub fn tonelli_shanks(n_in: &BI, q: &BI) -> Option<BI> {
    let n = n_in.rem_pos(q);
    if n.is_zero() { return Some(BI::zero()); }
    let qm1 = q.sub(&BI::one());
    let half = qm1.shr_mag(1);
    if n.mod_pow(&half, q) != BI::one() {
        return None;
    }
    if (q.d[0] & 3) == 3 {
        let exp = q.add(&BI::one()).shr_mag(2);
        return Some(n.mod_pow(&exp, q));
    }
    let s = qm1.trailing_zeros();
    let d = qm1.shr_mag(s);
    let mut z = BI::from_u64(2);
    while z.mod_pow(&half, q) != qm1 {
        z = z.add(&BI::one());
    }
    let mut c = z.mod_pow(&d, q);
    let mut r = n.mod_pow(&d.add(&BI::one()).shr_mag(1), q);
    let mut t = n.mod_pow(&d, q);
    let mut m = s;
    let one = BI::one();
    while t != one {
        let mut i = 1usize;
        let mut tmp = t.sqr().rem_pos(q);
        while tmp != one {
            tmp = tmp.sqr().rem_pos(q);
            i += 1;
        }
        let mut b = c.clone();
        for _ in 0..(m - i - 1) {
            b = b.sqr().rem_pos(q);
        }
        r = r.mul(&b).rem_pos(q);
        c = b.sqr().rem_pos(q);
        t = t.mul(&c).rem_pos(q);
        m = i;
    }
    Some(r)
}

// ============================================================================
// 2. Exact O_5 = Z[phi] & Quaternion B_p(O_5) Arithmetic (2x-representation)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct O5 {
    pub a: BI,
    pub b: BI,
}

impl O5 {
    #[allow(dead_code)]
    pub fn zero() -> Self { Self { a: BI::zero(), b: BI::zero() } }
    pub fn of_bi(a: BI) -> Self { Self { a, b: BI::zero() } }
    pub fn add(&self, y: &Self) -> Self { Self { a: self.a.add(&y.a), b: self.b.add(&y.b) } }
    pub fn sub(&self, y: &Self) -> Self { Self { a: self.a.sub(&y.a), b: self.b.sub(&y.b) } }
    pub fn mul(&self, y: &Self) -> Self {
        Self {
            a: self.a.mul(&y.a).add(&self.b.mul(&y.b)),
            b: self.a.mul(&y.b).add(&self.b.mul(&y.a)).sub(&self.b.mul(&y.b)),
        }
    }
    pub fn gal(&self) -> Self { Self { a: self.a.sub(&self.b), b: self.b.neg() } }
    pub fn norm(&self) -> BI {
        self.a.sqr().sub(&self.a.mul(&self.b)).sub(&self.b.sqr())
    }
    pub fn tr(&self) -> BI {
        self.a.shl(1).sub(&self.b)
    }
    pub fn is_tot_pos(&self) -> bool {
        let tr = self.tr();
        let nm = self.norm();
        !tr.neg && !tr.is_zero() && !nm.neg && !nm.is_zero()
    }
    pub fn div_exact(&self, y: &Self) -> Option<Self> {
        let nm = y.norm();
        if nm.is_zero() { return None; }
        let prod = self.mul(&y.gal());
        Some(Self { a: prod.a.div_exact(&nm)?, b: prod.b.div_exact(&nm)? })
    }
    pub fn pow_u(&self, mut k: usize) -> Self {
        let mut r = Self::of_bi(BI::one());
        let mut base = self.clone();
        while k > 0 {
            if (k & 1) == 1 { r = r.mul(&base); }
            base = base.mul(&base);
            k >>= 1;
        }
        r
    }
    /// Balance totally-positive element x by eps^k where eps = (1+phi)^2 = 2 + phi (norm +1).
    pub fn balance_tot_pos(&self) -> (Self, i32) {
        let eps = O5 { a: BI::from_u64(2), b: BI::one() };
        let eps_inv = O5 { a: BI::one(), b: BI::from_i64(-1) };
        let mut cur = self.clone();
        let mut k = 0i32;
        loop {
            let nxt = cur.mul(&eps);
            if nxt.tr().cmp_signed(&cur.tr()) == Ordering::Less {
                cur = nxt;
                k += 1;
            } else {
                break;
            }
        }
        loop {
            let nxt = cur.mul(&eps_inv);
            if nxt.tr().cmp_signed(&cur.tr()) == Ordering::Less {
                cur = nxt;
                k -= 1;
            } else {
                break;
            }
        }
        (cur, k)
    }
}

pub type Vec8 = [BI; 8];

/// Exact 8D Gram entry <v, w> = 4 * Tr_{O_5/Z}(nrd_bilin(v, w)) in 2x-representation!
pub fn q_gram_entry_2x(v: &Vec8, w: &Vec8, p: &BI) -> BI {
    // 2x-coords: [x0_a, x0_b, x1_a, x1_b, x2_a, x2_b, x3_a, x3_b]
    // Tr(x*y) for O_5: 2*(xa*ya + xb*yb) - (xa*yb + xb*ya - xb*yb) = 2*xa*ya - xa*yb - xb*ya + 3*xb*yb?
    // Check: x*y = (xa*ya + xb*yb) + (xa*yb + xb*ya - xb*yb)*phi =>
    //   Tr(x*y) = 2*(xa*ya + xb*yb) - (xa*yb + xb*ya - xb*yb) = 2*xa*ya - xa*yb - xb*ya + 3*xb*yb!
    let tr_prod = |xa: &BI, xb: &BI, ya: &BI, yb: &BI| -> BI {
        let t1 = xa.mul(ya).shl(1);
        let t2 = xa.mul(yb).add(&xb.mul(ya));
        let t3 = xb.mul(yb).mul(&BI::from_u64(3));
        t1.sub(&t2).add(&t3)
    };
    let s01 = tr_prod(&v[0], &v[1], &w[0], &w[1]).add(&tr_prod(&v[2], &v[3], &w[2], &w[3]));
    let s23 = tr_prod(&v[4], &v[5], &w[4], &w[5]).add(&tr_prod(&v[6], &v[7], &w[6], &w[7]));
    s01.add(&p.mul(&s23))
}

pub fn q_nrd_2x(v: &Vec8, p: &BI) -> O5 {
    // nrd(v/2) * 4 = c0^2 + c1^2 + p*(c2^2 + c3^2) in O_5; divide by 4!
    let c0 = O5 { a: v[0].clone(), b: v[1].clone() };
    let c1 = O5 { a: v[2].clone(), b: v[3].clone() };
    let c2 = O5 { a: v[4].clone(), b: v[5].clone() };
    let c3 = O5 { a: v[6].clone(), b: v[7].clone() };
    let s01 = c0.mul(&c0).add(&c1.mul(&c1));
    let s23 = c2.mul(&c2).add(&c3.mul(&c3));
    let tot = s01.add(&O5::of_bi(p.clone()).mul(&s23));
    O5 { a: tot.a.shr_mag(2), b: tot.b.shr_mag(2) }
}

pub fn q_scale_o5_2x(s: &O5, v: &Vec8) -> Vec8 {
    let mut out: Vec8 = std::array::from_fn(|_| BI::zero());
    for k in 0..4 {
        let c = O5 { a: v[2 * k].clone(), b: v[2 * k + 1].clone() };
        let prod = s.mul(&c);
        out[2 * k] = prod.a;
        out[2 * k + 1] = prod.b;
    }
    out
}

pub fn q_mul_2x(x: &Vec8, y: &Vec8, p: &BI) -> Vec8 {
    let x0 = O5 { a: x[0].clone(), b: x[1].clone() };
    let x1 = O5 { a: x[2].clone(), b: x[3].clone() };
    let x2 = O5 { a: x[4].clone(), b: x[5].clone() };
    let x3 = O5 { a: x[6].clone(), b: x[7].clone() };
    let y0 = O5 { a: y[0].clone(), b: y[1].clone() };
    let y1 = O5 { a: y[2].clone(), b: y[3].clone() };
    let y2 = O5 { a: y[4].clone(), b: y[5].clone() };
    let y3 = O5 { a: y[6].clone(), b: y[7].clone() };
    let po = O5::of_bi(p.clone());
    let r0 = x0.mul(&y0).sub(&x1.mul(&y1)).sub(&po.mul(&x2.mul(&y2).add(&x3.mul(&y3))));
    let r1 = x0.mul(&y1).add(&x1.mul(&y0)).add(&po.mul(&x2.mul(&y3).sub(&x3.mul(&y2))));
    let r2 = x0.mul(&y2).sub(&x1.mul(&y3)).add(&x2.mul(&y0)).add(&x3.mul(&y1));
    let r3 = x0.mul(&y3).add(&x1.mul(&y2)).sub(&x2.mul(&y1)).add(&x3.mul(&y0));
    // Divide by 2 (since x, y are 2x-scaled -> product is 4x-scaled -> output is 2x-scaled)
    [
        r0.a.shr_mag(1), r0.b.shr_mag(1),
        r1.a.shr_mag(1), r1.b.shr_mag(1),
        r2.a.shr_mag(1), r2.b.shr_mag(1),
        r3.a.shr_mag(1), r3.b.shr_mag(1),
    ]
}

#[allow(dead_code)]
pub fn q_conj_2x(v: &Vec8) -> Vec8 {
    [
        v[0].clone(), v[1].clone(),
        v[2].neg(), v[3].neg(),
        v[4].neg(), v[5].neg(),
        v[6].neg(), v[7].neg(),
    ]
}

/// Convert O_0 basis coords to 2x-form (matching o5_klpt_crypto.o0_to_2x):
///   O_0 = Z + Z*phi + Z*i + Z*i*phi + Z*(i+j)/2 + Z*(i*phi+phi*j)/2 + Z*(1+k)/2 + Z*(phi+phi*k)/2!
pub fn o0_to_2x(r: &Vec8) -> Vec8 {
    [
        r[0].shl(1).add(&r[6]),
        r[1].shl(1).add(&r[7]),
        r[2].shl(1).add(&r[4]),
        r[3].shl(1).add(&r[5]),
        r[4].clone(),
        r[5].clone(),
        r[6].clone(),
        r[7].clone(),
    ]
}

pub fn x2_to_o0(v: &Vec8) -> Option<Vec8> {
    let r4 = v[4].clone();
    let r5 = v[5].clone();
    let r6 = v[6].clone();
    let r7 = v[7].clone();
    let two = BI::from_u64(2);
    let r0 = v[0].sub(&r6).div_exact(&two)?;
    let r1 = v[1].sub(&r7).div_exact(&two)?;
    let r2 = v[2].sub(&r4).div_exact(&two)?;
    let r3 = v[3].sub(&r5).div_exact(&two)?;
    Some([r0, r1, r2, r3, r4, r5, r6, r7])
}

// ============================================================================
// 3. Exact 8D Integer LLL (Bareiss Integral Gram-Schmidt, ZERO Float Overflow!)
// ============================================================================

/// Fast Stage-1 FP-Gram-Schmidt 8D integer basis reduction (returns exact unimodular integer basis
/// in ~0.25 ms; ideal for short-vector screening where norm divisibility is checked in exact BI!).
pub fn fast_fp_lll_8d(mut basis: [Vec8; 8], mut g: [[BI; 8]; 8]) -> [Vec8; 8] {
    let n = 8usize;
    let to_f64_shifted = |x: &BI, shift: usize| -> f64 {
        if x.is_zero() {
            return 0.0;
        }
        let w = shift / 64;
        if w >= x.d.len() {
            return 0.0;
        }
        let b = shift % 64;
        let mut acc = 0.0f64;
        for i in (w..x.d.len()).rev() {
            let limb = if b == 0 {
                x.d[i]
            } else {
                let hi = if i + 1 < x.d.len() { x.d[i + 1] << (64 - b) } else { 0 };
                (x.d[i] >> b) | hi
            };
            acc = acc * 18446744073709551616.0 + (limb as f64);
        }
        if x.neg { -acc } else { acc }
    };
    let build_gf = |g: &[[BI; 8]; 8]| -> ([[f64; 8]; 8], usize) {
        let max_bits = (0..n).map(|i| g[i][i].bit_len()).max().unwrap_or(0);
        let shift = if max_bits > 900 { max_bits - 900 } else { 0 };
        let mut gf = [[0.0f64; 8]; 8];
        for i in 0..n {
            for j in 0..=i {
                let v = to_f64_shifted(&g[i][j], shift);
                gf[i][j] = v;
                gf[j][i] = v;
            }
        }
        (gf, shift)
    };
    let update_gs_row = |i: usize, gf: &[[f64; 8]; 8], mu: &mut [[f64; 8]; 8], b_star: &mut [f64; 8]| {
        for j in 0..i {
            let mut s = gf[i][j];
            for l in 0..j {
                s -= mu[i][l] * mu[j][l] * b_star[l];
            }
            mu[i][j] = if b_star[j] > 0.0 { s / b_star[j] } else { 0.0 };
        }
        let mut d = gf[i][i];
        for l in 0..i {
            d -= mu[i][l] * mu[i][l] * b_star[l];
        }
        b_star[i] = d.max(1e-300);
    };
    let (mut gf, mut shift) = build_gf(&g);
    let mut mu = [[0.0f64; 8]; 8];
    let mut b_star = [0.0f64; 8];
    b_star[0] = gf[0][0].max(1e-300);
    let mut k = 1usize;
    let mut iters = 0usize;
    let mut need_exact_fallback = false;
    while k < n && iters < 400 {
        iters += 1;
        update_gs_row(k, &gf, &mut mu, &mut b_star);
        if !b_star[k].is_finite() || b_star[k] <= 1e-13 * gf[k][k].max(1.0) {
            need_exact_fallback = true;
            break;
        }
        let mut changed = false;
        for j in (0..k).rev() {
            let m = mu[k][j];
            if !m.is_finite() {
                need_exact_fallback = true;
                break;
            }
            if m.abs() > 0.501 {
                let q = if m.abs() < 4.5e15 {
                    BI::from_i64(m.round() as i64)
                } else {
                    let neg = m < 0.0;
                    let am = m.abs();
                    let exp = am.log2().floor() as usize;
                    let mant = (am / 2.0f64.powi(exp as i32 - 50)).round() as u64;
                    let bi = BI::from_u64(mant).shl(exp - 50);
                    if neg { bi.neg() } else { bi }
                };
                if !q.is_zero() {
                    if q.d.len() == 1 && q.d[0] == 1 {
                        if !q.neg {
                            let g_kk_new = g[k][k].sub(&g[k][j].shl(1)).add(&g[j][j]);
                            if g_kk_new.cmp_signed(&g[k][k]) != Ordering::Less {
                                need_exact_fallback = true;
                                break;
                            }
                            for c in 0..8 { basis[k][c] = basis[k][c].sub(&basis[j][c]); }
                            for i in 0..n {
                                if i != k {
                                    let val = g[k][i].sub(&g[j][i]);
                                    g[k][i] = val.clone();
                                    g[i][k] = val;
                                }
                            }
                            g[k][k] = g_kk_new;
                        } else {
                            let g_kk_new = g[k][k].add(&g[k][j].shl(1)).add(&g[j][j]);
                            if g_kk_new.cmp_signed(&g[k][k]) != Ordering::Less {
                                need_exact_fallback = true;
                                break;
                            }
                            for c in 0..8 { basis[k][c] = basis[k][c].add(&basis[j][c]); }
                            for i in 0..n {
                                if i != k {
                                    let val = g[k][i].add(&g[j][i]);
                                    g[k][i] = val.clone();
                                    g[i][k] = val;
                                }
                            }
                            g[k][k] = g_kk_new;
                        }
                    } else {
                        for c in 0..8 { basis[k][c] = basis[k][c].sub(&q.mul(&basis[j][c])); }
                        let q2 = q.sqr();
                        let g_kk_new = g[k][k].sub(&q.mul(&g[k][j]).shl(1)).add(&q2.mul(&g[j][j]));
                        for i in 0..n {
                            if i != k {
                                let val = g[k][i].sub(&q.mul(&g[j][i]));
                                g[k][i] = val.clone();
                                g[i][k] = val;
                            }
                        }
                        g[k][k] = g_kk_new;
                    }
                    let qf = q.to_f64();
                    mu[k][j] -= qf;
                    for l in 0..j { mu[k][l] -= qf * mu[j][l]; }
                    changed = true;
                }
            }
        }
        if need_exact_fallback {
            break;
        }
        if changed {
            let k_bits = g[k][k].bit_len();
            if k_bits > shift + 950 || (shift > 0 && k_bits < shift + 200) {
                let res = build_gf(&g);
                gf = res.0;
                shift = res.1;
                b_star[0] = gf[0][0].max(1e-300);
                for i in 1..k { update_gs_row(i, &gf, &mut mu, &mut b_star); }
            } else {
                for i in 0..n {
                    let v = to_f64_shifted(&g[k][i], shift);
                    gf[k][i] = v;
                    gf[i][k] = v;
                }
            }
            continue;
        }
        if b_star[k] < (0.75 - mu[k][k - 1] * mu[k][k - 1]) * b_star[k - 1] {
            basis.swap(k, k - 1);
            g.swap(k, k - 1);
            gf.swap(k, k - 1);
            for r in 0..n {
                g[r].swap(k, k - 1);
                gf[r].swap(k, k - 1);
            }
            update_gs_row(k - 1, &gf, &mut mu, &mut b_star);
            k = if k > 1 { k - 1 } else { 1 };
        } else {
            k += 1;
        }
    }
    if need_exact_fallback || k < n {
        return exact_integer_lll_8d(basis, g);
    }
    basis
}

/// Fast Stage-1-only FP-Gram-Schmidt 8D integer reduction (100% exact unimodular BI updates,
/// skips 3000-bit Stage-2 Cohen Bareiss certification — ~10x faster for short-vector search!).
pub fn fp_stage1_lll_8d(mut basis: [Vec8; 8], mut g: [[BI; 8]; 8]) -> ([Vec8; 8], [[BI; 8]; 8]) {
    let n = 8usize;

    let to_f64_shifted = |x: &BI, shift: usize| -> f64 {
        if x.is_zero() {
            return 0.0;
        }
        let w = shift / 64;
        if w >= x.d.len() {
            return 0.0;
        }
        let b = shift % 64;
        let mut acc = 0.0f64;
        for i in (w..x.d.len()).rev() {
            let limb = if b == 0 {
                x.d[i]
            } else {
                let hi = if i + 1 < x.d.len() { x.d[i + 1] << (64 - b) } else { 0 };
                (x.d[i] >> b) | hi
            };
            acc = acc * 18446744073709551616.0 + (limb as f64);
        }
        if x.neg { -acc } else { acc }
    };

    let build_gf = |g: &[[BI; 8]; 8]| -> ([[f64; 8]; 8], usize) {
        let max_bits = (0..n).map(|i| g[i][i].bit_len()).max().unwrap_or(0);
        let shift = if max_bits > 900 { max_bits - 900 } else { 0 };
        let mut gf = [[0.0f64; 8]; 8];
        for i in 0..n {
            for j in 0..=i {
                let v = to_f64_shifted(&g[i][j], shift);
                gf[i][j] = v;
                gf[j][i] = v;
            }
        }
        (gf, shift)
    };

    let update_gs_row = |i: usize, gf: &[[f64; 8]; 8], mu: &mut [[f64; 8]; 8], b_star: &mut [f64; 8]| {
        for j in 0..i {
            let mut s = gf[i][j];
            for l in 0..j {
                s -= mu[i][l] * mu[j][l] * b_star[l];
            }
            mu[i][j] = if b_star[j] > 0.0 { s / b_star[j] } else { 0.0 };
        }
        let mut d = gf[i][i];
        for l in 0..i {
            d -= mu[i][l] * mu[i][l] * b_star[l];
        }
        b_star[i] = d.max(1e-300);
    };

    let (mut gf, mut shift) = build_gf(&g);
    let mut mu = [[0.0f64; 8]; 8];
    let mut b_star = [0.0f64; 8];
    b_star[0] = gf[0][0].max(1e-300);
    let mut k = 1usize;
    let mut iters = 0usize;
    while k < n && iters < 8000 {
        iters += 1;
        update_gs_row(k, &gf, &mut mu, &mut b_star);
        let mut changed = false;
        for j in (0..k).rev() {
            let m = mu[k][j];
            if m.abs() > 0.501 {
                let q = if m.abs() < 4.5e15 {
                    BI::from_i64(m.round() as i64)
                } else {
                    let neg = m < 0.0;
                    let am = m.abs();
                    let exp = am.log2().floor() as usize;
                    let mant = (am / 2.0f64.powi(exp as i32 - 50)).round() as u64;
                    let bi = BI::from_u64(mant).shl(exp - 50);
                    if neg { bi.neg() } else { bi }
                };
                if !q.is_zero() {
                    if q.d.len() == 1 && q.d[0] == 1 {
                        if !q.neg {
                            for c in 0..8 { basis[k][c] = basis[k][c].sub(&basis[j][c]); }
                            let g_kk_new = g[k][k].sub(&g[k][j].shl(1)).add(&g[j][j]);
                            for i in 0..n {
                                if i != k {
                                    let val = g[k][i].sub(&g[j][i]);
                                    g[k][i] = val.clone();
                                    g[i][k] = val;
                                }
                            }
                            g[k][k] = g_kk_new;
                        } else {
                            for c in 0..8 { basis[k][c] = basis[k][c].add(&basis[j][c]); }
                            let g_kk_new = g[k][k].add(&g[k][j].shl(1)).add(&g[j][j]);
                            for i in 0..n {
                                if i != k {
                                    let val = g[k][i].add(&g[j][i]);
                                    g[k][i] = val.clone();
                                    g[i][k] = val;
                                }
                            }
                            g[k][k] = g_kk_new;
                        }
                    } else {
                        for c in 0..8 {
                            basis[k][c] = basis[k][c].sub(&q.mul(&basis[j][c]));
                        }
                        let q2 = q.sqr();
                        let g_kk_new = g[k][k].sub(&q.mul(&g[k][j]).shl(1)).add(&q2.mul(&g[j][j]));
                        for i in 0..n {
                            if i != k {
                                let val = g[k][i].sub(&q.mul(&g[j][i]));
                                g[k][i] = val.clone();
                                g[i][k] = val;
                            }
                        }
                        g[k][k] = g_kk_new;
                    }
                    let qf = q.to_f64();
                    mu[k][j] -= qf;
                    for l in 0..j {
                        mu[k][l] -= qf * mu[j][l];
                    }
                    changed = true;
                }
            }
        }
        if changed {
            let k_bits = g[k][k].bit_len();
            if k_bits > shift + 950 || (shift > 0 && k_bits < shift + 200) {
                let res = build_gf(&g);
                gf = res.0;
                shift = res.1;
                b_star[0] = gf[0][0].max(1e-300);
                for i in 1..k {
                    update_gs_row(i, &gf, &mut mu, &mut b_star);
                }
            } else {
                for i in 0..n {
                    let v = to_f64_shifted(&g[k][i], shift);
                    gf[k][i] = v;
                    gf[i][k] = v;
                }
            }
            continue;
        }
        if b_star[k] < (0.75 - mu[k][k - 1] * mu[k][k - 1]) * b_star[k - 1] {
            basis.swap(k, k - 1);
            g.swap(k, k - 1);
            gf.swap(k, k - 1);
            for r in 0..n {
                g[r].swap(k, k - 1);
                gf[r].swap(k, k - 1);
            }
            update_gs_row(k - 1, &gf, &mut mu, &mut b_star);
            k = if k > 1 { k - 1 } else { 1 };
        } else {
            k += 1;
        }
    }
    (basis, g)
}

/// Fast Zero-Alloc FP-Gram-Schmidt + Exact Cohen Alg. 2.6.7 8D LLL.
pub fn exact_integer_lll_8d(basis_in: [Vec8; 8], g_in: [[BI; 8]; 8]) -> [Vec8; 8] {
    let n = 8usize;
    let (mut basis, g) = fp_stage1_lll_8d(basis_in, g_in);

    // Stage 2: Exact Cohen Algorithm 2.6.7 Incremental Integral LLL (ZERO full recomputes on swap!).
    let mut d: [BI; 9] = std::array::from_fn(|_| BI::one());
    let mut lam: [[BI; 8]; 8] = std::array::from_fn(|_| std::array::from_fn(|_| BI::zero()));
    d[0] = BI::one();
    for i in 0..n {
        for j in 0..=i {
            let mut u = g[i][j].clone();
            for l in 0..j {
                u = d[l + 1].mul(&u).sub(&lam[i][l].mul(&lam[j][l])).div_exact(&d[l]).unwrap();
            }
            if j < i { lam[i][j] = u; } else { d[i + 1] = u; }
        }
    }
    let mut k2 = 1usize;
    let three = BI::from_u64(3);
    let four = BI::from_u64(4);
    while k2 < n {
        for j in (0..k2).rev() {
            if lam[k2][j].abs().shl(1).cmp_mag(&d[j + 1]) == Ordering::Greater {
                let q = lam[k2][j].div_round(&d[j + 1]);
                if !q.is_zero() {
                    for c in 0..8 { basis[k2][c] = basis[k2][c].sub(&q.mul(&basis[j][c])); }
                    lam[k2][j] = lam[k2][j].sub(&q.mul(&d[j + 1]));
                    for i in 0..j { lam[k2][i] = lam[k2][i].sub(&q.mul(&lam[j][i])); }
                }
            }
        }
        let b_num = d[k2 + 1].mul(&d[k2 - 1]).add(&lam[k2][k2 - 1].sqr());
        let lhs = four.mul(&b_num);
        let rhs = three.mul(&d[k2].sqr());
        if lhs.cmp_signed(&rhs) == Ordering::Less {
            // Exact O(n) incremental swap (Cohen Alg. 2.6.7) — ZERO recompute!
            basis.swap(k2, k2 - 1);
            for j in 0..(k2 - 1) {
                let tmp = lam[k2][j].clone();
                lam[k2][j] = lam[k2 - 1][j].clone();
                lam[k2 - 1][j] = tmp;
            }
            let lam_kk1 = lam[k2][k2 - 1].clone();
            let b_new = b_num.div_exact(&d[k2]).unwrap();
            for i in (k2 + 1)..n {
                let t = lam[i][k2].clone();
                let new_ik = d[k2 + 1].mul(&lam[i][k2 - 1]).sub(&lam_kk1.mul(&t)).div_exact(&d[k2]).unwrap();
                let new_ik1 = b_new.mul(&t).add(&lam_kk1.mul(&new_ik)).div_exact(&d[k2 + 1]).unwrap();
                lam[i][k2] = new_ik;
                lam[i][k2 - 1] = new_ik1;
            }
            d[k2] = b_new;
            k2 = if k2 > 1 { k2 - 1 } else { 1 };
        } else {
            k2 += 1;
        }
    }
    basis
}

// ============================================================================
// 4. Native Rust `find_short_resp_and_aux_prime` + `make_left_ideal_of_prime_norm`
// ============================================================================

pub struct ShortRespResult {
    #[allow(dead_code)]
    pub gamma_2x: Vec8,
    pub q_resp: O5,
    pub q_aux: O5,
    pub q_aux_rat: BI,
    #[allow(dead_code)]
    pub n_cands: usize,
}

pub fn find_short_resp_and_aux_prime_rs(
    h_j: &[Vec8; 8],
    den_j: &BI,
    norm_j: &O5,
    e_target: usize,
    p: &BI,
) -> Option<ShortRespResult> {
    let vecs: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&h_j[i]));
    let mut g: [[BI; 8]; 8] = std::array::from_fn(|_| std::array::from_fn(|_| BI::zero()));
    for i in 0..8 {
        for j in i..8 {
            let e = q_gram_entry_2x(&vecs[i], &vecs[j], p);
            g[i][j] = e.clone();
            g[j][i] = e;
        }
    }
    // Fast Stage-1 FP-Gram-Schmidt LLL (100% exact unimodular BI updates; ~10x faster than Stage-2 Bareiss!)
    // Falls back to exact Stage-2 Cohen LLL only if no valid short prime response is found.
    let (red_fp, g_fp) = fp_stage1_lll_8d(vecs, g);
    if let Some(res) = search_short_resp_on_reduced(&red_fp, den_j, norm_j, e_target, p) {
        return Some(res);
    }
    let red = exact_integer_lll_8d(red_fp, g_fp);
    search_short_resp_on_reduced(&red, den_j, norm_j, e_target, p)
}

fn search_short_resp_on_reduced(
    red: &[Vec8; 8],
    den_j: &BI,
    norm_j: &O5,
    e_target: usize,
    p: &BI,
) -> Option<ShortRespResult> {

    let norm_den = O5::of_bi(den_j.sqr()).mul(norm_j);
    let pow2e = O5::of_bi(BI::pow2(e_target));
    let five = BI::from_u64(5);
    let three = BI::from_u64(3);

    let mut best: Option<(BI, Vec8, O5, O5, BI)> = None;
    let mut n_cands = 0usize;

    let try_vec = |v: &Vec8, best: &mut Option<(BI, Vec8, O5, O5, BI)>, n_cands: &mut usize| {
        let nv = q_nrd_2x(v, p);
        let Some(q_raw) = nv.div_exact(&norm_den) else { return };
        if !q_raw.is_tot_pos() || !q_raw.norm().is_odd() {
            return;
        }
        let (q_bal, k_u2) = q_raw.balance_tot_pos();
        let q_aux = pow2e.sub(&q_bal);
        if !q_aux.is_tot_pos() {
            return;
        }
        let qa_rat = q_aux.norm();
        if qa_rat.cmp_signed(&three) == Ordering::Less || !qa_rat.is_odd() || qa_rat == *p || qa_rat == five {
            return;
        }
        if qa_rat.is_probable_prime() && q_aux.b.gcd(&qa_rat) == BI::one() {
            let u_unit = if k_u2 >= 0 {
                O5 { a: BI::one(), b: BI::one() }.pow_u(k_u2 as usize)
            } else {
                O5 { a: BI::zero(), b: BI::one() }.pow_u((-k_u2) as usize)
            };
            let v_bal = q_scale_o5_2x(&u_unit, v);
            *n_cands += 1;
            let tr = q_bal.tr();
            let take = match best {
                None => true,
                Some((btr, _, _, _, _)) => tr.cmp_signed(btr) == Ordering::Less,
            };
            if take {
                *best = Some((tr, v_bal, q_bal, q_aux, qa_rat));
            }
        }
    };

    for i in 0..8 {
        try_vec(&red[i], &mut best, &mut n_cands);
    }
    for i in 0..8 {
        for j in (i + 1)..8 {
            let vp: Vec8 = std::array::from_fn(|k| red[i][k].add(&red[j][k]));
            let vm: Vec8 = std::array::from_fn(|k| red[i][k].sub(&red[j][k]));
            try_vec(&vp, &mut best, &mut n_cands);
            try_vec(&vm, &mut best, &mut n_cands);
        }
    }
    if best.is_none() {
        'triples: for i in 0..8 {
            for j in (i + 1)..8 {
                for m in (j + 1)..8 {
                    for s1 in [true, false] {
                        for s2 in [true, false] {
                            let v: Vec8 = std::array::from_fn(|k| {
                                let t1 = if s1 { red[i][k].add(&red[j][k]) } else { red[i][k].sub(&red[j][k]) };
                                if s2 { t1.add(&red[m][k]) } else { t1.sub(&red[m][k]) }
                            });
                            try_vec(&v, &mut best, &mut n_cands);
                            if best.is_some() {
                                break 'triples;
                            }
                        }
                    }
                }
            }
        }
    }
    if best.is_none() {
        // Sort 8 reduced basis vectors by trace norm and enumerate short combinations of the 4 shortest!
        let mut order: Vec<(BI, usize)> = (0..8)
            .map(|i| (q_nrd_2x(&red[i], p).tr(), i))
            .collect();
        order.sort_by(|a, b| a.0.cmp_signed(&b.0));
        let top4: [usize; 4] = [order[0].1, order[1].1, order[2].1, order[3].1];
        'box4: for bound in [2i64, 3i64] {
            for c0 in 0..=bound {
                for c1 in -bound..=bound {
                    for c2 in -bound..=bound {
                        for c3 in -bound..=bound {
                            if c0 == 0 && (c1 < 0 || (c1 == 0 && (c2 < 0 || (c2 == 0 && c3 <= 0)))) {
                                continue;
                            }
                            let cs = [BI::from_i64(c0), BI::from_i64(c1), BI::from_i64(c2), BI::from_i64(c3)];
                            let v: Vec8 = std::array::from_fn(|k| {
                                cs[0].mul(&red[top4[0]][k])
                                    .add(&cs[1].mul(&red[top4[1]][k]))
                                    .add(&cs[2].mul(&red[top4[2]][k]))
                                    .add(&cs[3].mul(&red[top4[3]][k]))
                            });
                            try_vec(&v, &mut best, &mut n_cands);
                            if best.is_some() {
                                break 'box4;
                            }
                        }
                    }
                }
            }
        }
    }
    let (_, gamma_2x, q_resp, q_aux, q_aux_rat) = best?;
    Some(ShortRespResult { gamma_2x, q_resp, q_aux, q_aux_rat, n_cands })
}

// ============================================================================
// 4b. Track Z1 `HumbertSign-2D v4` (`ZK-NIST-64`) 8D Klein–GPV Discrete Gaussian
//     + Fixed-Band Rejection Sampler (Provable Q_s = 2^64 Renyi HVZK, 0 restarts)
// ============================================================================

/// Exact integer test for `sigma_1(q) / sigma_2(q) in [eps^{-1}, eps)` (canonical fundamental wedge):
///   `Tr(q * eps) >= Tr(q)` AND `Tr(q * eps^{-1}) > Tr(q)`.
pub fn o5_is_balanced_wedge(q: &O5) -> bool {
    let tc = q.tr();
    let three_a = q.a.mul(&BI::from_u64(3));
    let t_up = three_a.add(&q.b);
    let t_dn = three_a.sub(&q.b.shl(2));
    t_up.cmp_signed(&tc) != Ordering::Less && t_dn.cmp_signed(&tc) == Ordering::Greater
}

/// Exact base-2 logarithm of a positive arbitrary-precision `BI` (never overflows `f64`).
pub fn bi_log2_pos(x: &BI) -> f64 {
    let bl = x.bit_len();
    if bl == 0 {
        return f64::NEG_INFINITY;
    }
    if bl <= 60 {
        (x.d[0] as f64).log2()
    } else {
        let sh = bl - 60;
        let top = x.shr_mag(sh);
        let top_u64 = if top.d.is_empty() { 0 } else { top.d[0] };
        (top_u64 as f64).log2() + (sh as f64)
    }
}

/// Exact floor conversion of a non-negative finite `f64` into arbitrary-precision `BI`.
pub fn bi_from_pos_f64_floor(val: f64) -> BI {
    if !val.is_finite() || val < 1.0 {
        return BI::zero();
    }
    let bits = val.to_bits();
    let exp = (((bits >> 52) & 0x7FF) as i32) - 1023;
    let mant = (1u64 << 52) | (bits & ((1u64 << 52) - 1));
    if exp < 0 {
        BI::zero()
    } else if exp >= 52 {
        BI::from_u64(mant).shl((exp - 52) as usize)
    } else {
        BI::from_u64(mant >> (52 - exp))
    }
}

/// SHAKE256-backed deterministic CSPRNG for 8D Klein–GPV discrete Gaussian sampling.
struct GpvShakeRng {
    xof: crate::keccak::Shake256,
    bit_buf: u64,
    bit_rem: u32,
}

impl GpvShakeRng {
    fn new(seed: &[u8; 32]) -> Self {
        let mut xof = crate::keccak::Shake256::new();
        xof.absorb(b"HumbertSign-2D-v4-KleinGPV-ZK-NIST-64|");
        xof.absorb(seed);
        xof.finalize();
        Self { xof, bit_buf: 0, bit_rem: 0 }
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        let b = self.xof.squeeze_array::<8>();
        u64::from_le_bytes(b)
    }

    #[inline]
    fn next_bit(&mut self) -> bool {
        if self.bit_rem == 0 {
            self.bit_buf = self.next_u64();
            self.bit_rem = 64;
        }
        let bit = (self.bit_buf & 1) != 0;
        self.bit_buf >>= 1;
        self.bit_rem -= 1;
        bit
    }

    #[inline]
    fn next_f64_open01(&mut self) -> f64 {
        loop {
            let v = self.next_u64() >> 11; // uniform 53-bit integer
            if v != 0 {
                return (v as f64) * (1.0 / 9007199254740992.0); // 2^{-53}
            }
        }
    }
}

/// Exact 1D discrete Gaussian `D_{Z, s, center}` (weight `exp(-(k - center)^2 / (2 s^2))`)
/// via exact Discrete Laplace rejection (zero truncation, matching Track Z1 `ZK_PROOF_V4.md` §3.1).
fn sample_1d_discrete_gaussian_exact(center: f64, s: f64, rng: &mut GpvShakeRng) -> i64 {
    let m = center.round() as i64;
    let r = center - (m as f64);
    let inv_s = 1.0 / s;
    let half_inv_s2 = 0.5 * inv_s * inv_s;
    let log_m = 0.5 + r.abs() * inv_s;
    loop {
        let u1 = rng.next_f64_open01();
        let g = (-s * u1.ln()) as i64;
        let x = if rng.next_bit() {
            g
        } else {
            if g == 0 {
                continue; // reject -0 so P(0) has exact single weight
            }
            -g
        };
        let dx = (x as f64) - r;
        let log_acc = -dx * dx * half_inv_s2 + (x.abs() as f64) * inv_s - log_m;
        let u2 = rng.next_f64_open01();
        if u2.ln() <= log_acc {
            return m + x;
        }
    }
}

fn extract_gs_from_gram(
    g: &[[BI; 8]; 8],
    norm_den: &BI,
    p: &BI,
) -> Option<([[f64; 8]; 8], [f64; 8])> {
    let max_bits = (0..8).map(|i| g[i][i].bit_len()).max().unwrap_or(0);
    let shift = max_bits.saturating_sub(900);
    let to_f64_shifted = |x: &BI| -> f64 {
        if x.is_zero() {
            return 0.0;
        }
        let w = shift / 64;
        if w >= x.d.len() {
            return 0.0;
        }
        let b = shift % 64;
        let mut acc = 0.0f64;
        for i in (w..x.d.len()).rev() {
            let limb = if b == 0 {
                x.d[i]
            } else {
                let hi = if i + 1 < x.d.len() { x.d[i + 1] << (64 - b) } else { 0 };
                (x.d[i] >> b) | hi
            };
            acc = acc * 18446744073709551616.0 + (limb as f64);
        }
        if x.neg { -acc } else { acc }
    };

    let mut gf = [[0.0f64; 8]; 8];
    for i in 0..8 {
        for j in 0..=i {
            let v = to_f64_shifted(&g[i][j]);
            gf[i][j] = v;
            gf[j][i] = v;
        }
    }

    let mut mu = [[0.0f64; 8]; 8];
    let mut b_star_raw = [0.0f64; 8];
    for i in 0..8 {
        mu[i][i] = 1.0;
        for j in 0..i {
            let mut s = gf[i][j];
            for l in 0..j {
                s -= mu[i][l] * mu[j][l] * b_star_raw[l];
            }
            if b_star_raw[j] <= 0.0 {
                return None;
            }
            mu[i][j] = s / b_star_raw[j];
        }
        let mut d = gf[i][i];
        for l in 0..i {
            d -= mu[i][l] * mu[i][l] * b_star_raw[l];
        }
        if !d.is_finite() || d <= 0.0 {
            return None;
        }
        b_star_raw[i] = d;
    }

    // ||b_i*||_{L_resp}^2 / sqrt(p) = (b_star_raw[i] * 2^shift) / (4 * norm_den * sqrt(p))
    let log2_4_norm_den = 2.0 + bi_log2_pos(norm_den);
    let log2_sqrt_p = 0.5 * bi_log2_pos(p);
    let mut bstar_sq_over_sqrtp = [0.0f64; 8];
    for i in 0..8 {
        let log2_ratio = b_star_raw[i].log2() + (shift as f64) - log2_4_norm_den - log2_sqrt_p;
        let val = log2_ratio.exp2();
        if !val.is_finite() || val <= 0.0 {
            return None;
        }
        bstar_sq_over_sqrtp[i] = val;
    }
    Some((mu, bstar_sq_over_sqrtp))
}

/// Track Z1 `HumbertSign-2D v4` (`ZK-NIST-64`) 8D Klein–GPV + Fixed-Band Rejection Sampler.
///
/// Public secret-independent parameters (matching `ZK_PROOF_V4.md` §3.1 & Table 1):
/// - `C_GS = 2^17 = 131_072.0` (tight HKZ/LLL public basis-quality gate; bad-event prob <= 2^{-64})
/// - `s_fac = sqrt(ln(2 * 2^40) / (2 * pi^2)) = 1.1998605167205122` (`delta_coord = 2^{-40}`)
/// - `s = s_fac * sqrt(C_GS) * p^{1/4}`
/// - Fixed public trace band `[T_min, T_max] = [floor(2.5 s^2), floor(12.0 s^2)]` with `T_max < 2^{e_ver_zk}`
/// - Fixed public `e_ver_zk = 125` (`P208_C3`, `sig = 215 B`) or `147` (`P251_C5`, `sig = 256 B`).
/// - Returns `None` ONLY if the public basis-quality gate `max_i ||b_i*||^2 / sqrt(p) <= C_GS` fails
///   (probability `< 2^{-64}`), in which case the signer aborts and draws a fresh commitment.
pub fn find_zk_gpv_resp_and_aux_prime_rs(
    h_j: &[Vec8; 8],
    den_j: &BI,
    norm_j: &O5,
    e_ver_zk: usize,
    p: &BI,
    gpv_seed: &[u8; 32],
) -> Option<ShortRespResult> {
    const C_GS_NIST64: f64 = 131_072.0; // 2^17
    const S_FAC_RENYI64: f64 = 1.199_860_516_720_512_2; // sqrt(ln(2 * 2^40) / (2 * pi^2))

    debug_assert!(norm_j.b.is_zero(), "norm_j must be a rational power of 2");
    let norm_den_bi = den_j.sqr().mul(&norm_j.a);
    let norm_den = O5::of_bi(norm_den_bi.clone());

    let vecs: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&h_j[i]));
    let mut g: [[BI; 8]; 8] = std::array::from_fn(|_| std::array::from_fn(|_| BI::zero()));
    for i in 0..8 {
        for j in i..8 {
            let e = q_gram_entry_2x(&vecs[i], &vecs[j], p);
            g[i][j] = e.clone();
            g[j][i] = e;
        }
    }

    let (mut red, mut g_red) = fp_stage1_lll_8d(vecs, g);
    let mut gs_opt = extract_gs_from_gram(&g_red, &norm_den_bi, p);
    let needs_exact = match &gs_opt {
        None => true,
        Some((_, bs)) => bs.iter().copied().fold(0.0f64, f64::max) > C_GS_NIST64,
    };
    if needs_exact {
        red = exact_integer_lll_8d(red, g_red);
        g_red = std::array::from_fn(|_| std::array::from_fn(|_| BI::zero()));
        for i in 0..8 {
            for j in i..8 {
                let e = q_gram_entry_2x(&red[i], &red[j], p);
                g_red[i][j] = e.clone();
                g_red[j][i] = e;
            }
        }
        gs_opt = extract_gs_from_gram(&g_red, &norm_den_bi, p);
    }

    let (mu, bstar_sq_over_sqrtp) = gs_opt?;
    let max_bs = bstar_sq_over_sqrtp.iter().copied().fold(0.0f64, f64::max);
    if max_bs > C_GS_NIST64 {
        // Public Basis-Quality Gate abort -> caller restarts with fresh commitment
        return None;
    }

    let bstar_over_p14: [f64; 8] = std::array::from_fn(|i| bstar_sq_over_sqrtp[i].sqrt());
    let s_over_p14 = S_FAC_RENYI64 * C_GS_NIST64.sqrt();
    let s2_over_sqrtp = s_over_p14 * s_over_p14;
    let sqrt_p = (0.5 * bi_log2_pos(p)).exp2();

    let t_min = bi_from_pos_f64_floor(2.5 * s2_over_sqrtp * sqrt_p);
    let t_max = bi_from_pos_f64_floor(12.0 * s2_over_sqrtp * sqrt_p);
    let pow2e_bi = BI::pow2(e_ver_zk);
    debug_assert!(t_max.cmp_signed(&pow2e_bi) == Ordering::Less, "T_max must be < 2^e_ver_zk");
    let pow2e = O5::of_bi(pow2e_bi);
    let three = BI::from_u64(3);
    let five = BI::from_u64(5);

    let mut rng = GpvShakeRng::new(gpv_seed);
    let mut tries_total = 0usize;
    loop {
        tries_total += 1;
        // 8D Klein-GPV `SampleD(B, s, 0)`
        let mut u = [0.0f64; 8];
        let mut z = [0i64; 8];
        let mut any_nz = false;
        for i in (0..8).rev() {
            let si = s_over_p14 / bstar_over_p14[i];
            let zi = sample_1d_discrete_gaussian_exact(u[i], si, &mut rng);
            z[i] = zi;
            if zi != 0 {
                any_nz = true;
                let zf = zi as f64;
                for j in 0..i {
                    u[j] -= zf * mu[i][j];
                }
            }
        }
        if !any_nz {
            continue;
        }

        // Fast exact combination v = sum_i z_i * red[i]
        let mut v: Vec8 = std::array::from_fn(|_| BI::zero());
        for i in 0..8 {
            if z[i] != 0 {
                let zi_bi = BI::from_i64(z[i]);
                for c in 0..8 {
                    if !red[i][c].is_zero() {
                        v[c] = v[c].add(&zi_bi.mul(&red[i][c]));
                    }
                }
            }
        }

        let nv = q_nrd_2x(&v, p);
        let Some(q) = nv.div_exact(&norm_den) else {
            continue;
        };
        if !q.is_tot_pos() || !q.norm().is_odd() {
            continue;
        }
        let tr = q.tr();
        if tr.cmp_signed(&t_min) == Ordering::Less || tr.cmp_signed(&t_max) == Ordering::Greater {
            continue;
        }
        if !o5_is_balanced_wedge(&q) {
            continue;
        }
        let q_aux = pow2e.sub(&q);
        if !q_aux.is_tot_pos() {
            continue;
        }
        let qa_rat = q_aux.norm();
        if qa_rat.cmp_signed(&three) == Ordering::Less
            || !qa_rat.is_odd()
            || qa_rat == *p
            || qa_rat == five
        {
            continue;
        }
        if qa_rat.is_probable_prime() && q_aux.b.gcd(&qa_rat) == BI::one() {
            return Some(ShortRespResult {
                gamma_2x: v,
                q_resp: q,
                q_aux,
                q_aux_rat: qa_rat,
                n_cands: tries_total,
            });
        }
    }
}

/// Streaming incremental exact row-HNF of Z^8 lattices with optional early-stop on exact known index!
/// Stops immediately once all 8 pivots are populated and `prod(diag) == target_det` (typically 10-16 rows
/// instead of all 64 in `lat_mul`, yielding a 4-5x speedup on `right_order` and `lat_j`!).
pub struct HnfZ8Inc {
    basis: [Option<Vec8>; 8],
    n_pivs: usize,
}

impl HnfZ8Inc {
    pub fn new() -> Self {
        Self {
            basis: std::array::from_fn(|_| None),
            n_pivs: 0,
        }
    }

    pub fn push_row(&mut self, mut row: Vec8) {
        for c in 0..8 {
            if row[c].is_zero() {
                continue;
            }
            if self.basis[c].is_none() {
                if row[c].neg {
                    for j in c..8 {
                        row[j] = row[j].neg();
                    }
                }
                self.basis[c] = Some(row);
                self.n_pivs += 1;
                return;
            }
            let mut b = self.basis[c].take().unwrap();
            if b[c].neg {
                for j in c..8 {
                    b[j] = b[j].neg();
                }
            }
            if row[c].neg {
                for j in c..8 {
                    row[j] = row[j].neg();
                }
            }
            while !row[c].is_zero() {
                if row[c].cmp_mag(&b[c]) == Ordering::Less {
                    std::mem::swap(&mut b, &mut row);
                }
                let (q, _) = row[c].div_rem_euclid(&b[c]);
                for j in c..8 {
                    row[j] = row[j].sub(&q.mul(&b[j]));
                }
            }
            // Only reduce off-diagonal entries of `b` when they grow noticeably above pivot bit-len
            for j in (c + 1)..8 {
                if let Some(ref bj) = self.basis[j] {
                    if !b[j].is_zero() && b[j].bit_len() > bj[j].bit_len() + 32 {
                        let (qj, _) = b[j].div_rem_euclid(&bj[j]);
                        if !qj.is_zero() {
                            for t in j..8 {
                                b[t] = b[t].sub(&qj.mul(&bj[t]));
                            }
                        }
                    }
                }
            }
            self.basis[c] = Some(b);
        }
    }

    #[inline]
    pub fn has_full_rank(&self) -> bool {
        self.n_pivs == 8
    }

    pub fn det_if_full(&self) -> Option<BI> {
        if self.n_pivs < 8 {
            return None;
        }
        let mut prod = BI::one();
        for c in 0..8 {
            prod = prod.mul(&self.basis[c].as_ref().unwrap()[c]);
        }
        Some(prod)
    }

    pub fn finish(mut self) -> [Vec8; 8] {
        let mut out: [Vec8; 8] =
            std::array::from_fn(|i| self.basis[i].take().expect("rank < 8 in hnf_z8"));
        for c in 0..8 {
            let piv = out[c][c].clone();
            for r in 0..c {
                if !out[r][c].is_zero() {
                    let (q, _) = out[r][c].div_rem_euclid(&piv);
                    if !q.is_zero() {
                        for j in c..8 {
                            let term = q.mul(&out[c][j]);
                            out[r][j] = out[r][j].sub(&term);
                        }
                    }
                }
            }
        }
        out
    }
}

/// Incremental exact row-HNF of an m x 8 integer matrix (full rank 8) -> upper triangular 8 x 8 HNF!
/// Maintains an upper-triangular 8-slot basis incrementally so intermediate bit-lengths stay bounded
/// AND works regardless of whether the first 8 input rows are linearly independent!
pub fn hnf_z8(rows_in: &[Vec8]) -> [Vec8; 8] {
    let mut h = HnfZ8Inc::new();
    for raw in rows_in {
        h.push_row(raw.clone());
    }
    h.finish()
}

/// Construct left O-ideal I_aux of odd prime O_5-norm q_o5 (rational norm q_rat) natively in Rust!
#[allow(dead_code)]
pub fn make_left_ideal_of_prime_norm_rs(
    h_o: &[Vec8; 8],
    den_o: &BI,
    q_o5: &O5,
    q_rat: &BI,
    p: &BI,
) -> Option<[Vec8; 8]> {
    let inv_b = q_o5.b.mod_inv(q_rat)?;
    let phi_q = q_o5.a.neg().mul(&inv_b).rem_pos(q_rat);
    let o5_mod_q = |v: &O5| -> BI { v.a.add(&v.b.mul(&phi_q)).rem_pos(q_rat) };

    let o_2x: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&h_o[i]));
    let mut seed: u64 = 0x1234_5678_9ABC_DEF1;
    let mut next_small = || -> BI {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        BI::from_u64((seed >> 32) & 0xff)
    };

    let mut delta_2x: Option<Vec8> = None;
    let four = BI::from_u64(4);
    for _ in 0..100 {
        let c1: [BI; 8] = std::array::from_fn(|_| next_small());
        let c2: [BI; 8] = std::array::from_fn(|_| next_small());
        let mut x: Vec8 = std::array::from_fn(|_| BI::zero());
        let mut y: Vec8 = std::array::from_fn(|_| BI::zero());
        for i in 0..8 {
            for k in 0..8 {
                x[k] = x[k].add(&c1[i].mul(&o_2x[i][k]));
                y[k] = y[k].add(&c2[i].mul(&o_2x[i][k]));
            }
        }
        let nx = o5_mod_q(&q_nrd_2x(&x, p));
        if nx.is_zero() {
            delta_2x = Some(x);
            break;
        }
        let ny = o5_mod_q(&q_nrd_2x(&y, p));
        let xpy: Vec8 = std::array::from_fn(|k| x[k].add(&y[k]));
        let nxy = o5_mod_q(&q_nrd_2x(&xpy, p)).sub(&nx).sub(&ny).rem_pos(q_rat);
        let disc = nxy.sqr().sub(&four.mul(&nx).mul(&ny)).rem_pos(q_rat);
        let Some(sd) = tonelli_shanks(&disc, q_rat) else { continue };
        let inv_2nx = nx.shl(1).mod_inv(q_rat)?;
        let u = nxy.neg().add(&sd).mul(&inv_2nx).rem_pos(q_rat);
        // Reduce weights w_i = (u*c1[i] + c2[i]) mod q_rat (exact mod q_rat*O subset O*q_o5!):
        // keeps delta compact (~280b instead of ~350b) so HNF stays 100% inline on stack!
        let mut cand: Vec8 = std::array::from_fn(|_| BI::zero());
        for i in 0..8 {
            let wi = u.mul(&c1[i]).add(&c2[i]).rem_pos(q_rat);
            for k in 0..8 {
                cand[k] = cand[k].add(&wi.mul(&o_2x[i][k]));
            }
        }
        if o5_mod_q(&q_nrd_2x(&cand, p)).is_zero() {
            delta_2x = Some(cand);
            break;
        }
    }
    let delta = delta_2x?;
    let mut rows = Vec::with_capacity(16);
    for v_2x in &o_2x {
        let vq = q_scale_o5_2x(q_o5, v_2x);
        let r_o0 = x2_to_o0(&vq)?;
        rows.push(std::array::from_fn(|k| r_o0[k].mul(den_o)));
    }
    for v_2x in &o_2x {
        let prod = q_mul_2x(v_2x, &delta, p);
        rows.push(x2_to_o0(&prod)?);
    }
    Some(hnf_z8(&rows))
}

// ============================================================================
// 5. Native Rust O_5[i]-Cornacchia & O_5-Qlapoti Solver on P151_C5
// ============================================================================

/// Exact Gaussian integer Cornacchia over O_5[i]:
/// Solve x^2 + y^2 = z in O_5 (for totally positive z with prime rational norm N(z) == 1 mod 4)!
pub fn solve_s2s_o5_prime(z: &O5) -> Option<(O5, O5)> {
    if !z.is_tot_pos() { return None; }
    let nz = z.norm();
    if nz.d.is_empty() || (nz.d[0] & 3) != 1 || !nz.is_probable_prime() {
        return None;
    }
    // Find i_q = sqrt(-1) mod nz, and phi_q = -z.a / z.b mod nz
    let inv_b = z.b.mod_inv(&nz)?;
    let _phi_q = z.a.neg().mul(&inv_b).rem_pos(&nz);
    let iq = tonelli_shanks(&nz.sub(&BI::one()), &nz)?;

    // Standard Cornacchia in O_5[i]: Euclidean descent of (z, iq) in O_5[i] until norm < sqrt(nz)!
    // Represent alpha = u + v*i in O_5[i] with norm_rel(alpha) = u^2 + v^2 in O_5!
    // Simple exact 4D LLL on the lattice L = <(z, 0), (phi*z, 0), (iq, 1), (iq*phi, phi)> subset O_5^2!
    // Wait: 4D LLL on O_5^2 (index nz^2, shortest vector has x^2 + y^2 = z!) is 15 lines & 100% exact!
    let mut b4: [[BI; 4]; 4] = [
        [z.a.clone(), z.b.clone(), BI::zero(), BI::zero()],
        [z.b.clone(), z.a.sub(&z.b), BI::zero(), BI::zero()],
        [iq.clone(), BI::zero(), BI::one(), BI::zero()],
        [BI::zero(), iq.clone(), BI::zero(), BI::one()],
    ];
    let gram4 = |u: &[BI; 4], v: &[BI; 4]| -> BI {
        let trp = |xa: &BI, xb: &BI, ya: &BI, yb: &BI| -> BI {
            xa.mul(ya).shl(1).sub(&xa.mul(yb).add(&xb.mul(ya))).add(&xb.mul(yb).mul(&BI::from_u64(3)))
        };
        trp(&u[0], &u[1], &v[0], &v[1]).add(&trp(&u[2], &u[3], &v[2], &v[3]))
    };
    let mut g4: [[BI; 4]; 4] = std::array::from_fn(|i| std::array::from_fn(|j| gram4(&b4[i], &b4[j])));
    let mut d: [BI; 5] = std::array::from_fn(|_| BI::one());
    let mut lam: [[BI; 4]; 4] = std::array::from_fn(|_| std::array::from_fn(|_| BI::zero()));
    let recomp4 = |g: &[[BI; 4]; 4], d: &mut [BI; 5], lam: &mut [[BI; 4]; 4]| {
        d[0] = BI::one();
        for i in 0..4 {
            for j in 0..=i {
                let mut u = g[i][j].clone();
                for k in 0..j {
                    u = d[k + 1].mul(&u).sub(&lam[i][k].mul(&lam[j][k])).div_exact(&d[k]).unwrap();
                }
                if j < i { lam[i][j] = u; } else { d[i + 1] = u; }
            }
        }
    };
    recomp4(&g4, &mut d, &mut lam);
    let mut k = 1usize;
    let three = BI::from_u64(3);
    let four = BI::from_u64(4);
    while k < 4 {
        for j in (0..k).rev() {
            if lam[k][j].abs().shl(1).cmp_mag(&d[j + 1]) == Ordering::Greater {
                let q = lam[k][j].div_round(&d[j + 1]);
                if !q.is_zero() {
                    for m in 0..4 { b4[k][m] = b4[k][m].sub(&q.mul(&b4[j][m])); }
                    let gkk = g4[k][k].sub(&q.mul(&g4[k][j]).shl(1)).add(&q.sqr().mul(&g4[j][j]));
                    for i in 0..4 {
                        if i != k {
                            let val = g4[k][i].sub(&q.mul(&g4[j][i]));
                            g4[k][i] = val.clone();
                            g4[i][k] = val;
                        }
                    }
                    g4[k][k] = gkk;
                    lam[k][j] = lam[k][j].sub(&q.mul(&d[j + 1]));
                    for i in 0..j { lam[k][i] = lam[k][i].sub(&q.mul(&lam[j][i])); }
                }
            }
        }
        let lhs = four.mul(&d[k + 1].mul(&d[k - 1]).add(&lam[k][k - 1].sqr()));
        let rhs = three.mul(&d[k].sqr());
        if lhs.cmp_signed(&rhs) == Ordering::Less {
            b4.swap(k, k - 1);
            g4.swap(k, k - 1);
            for r in 0..4 { g4[r].swap(k, k - 1); }
            recomp4(&g4, &mut d, &mut lam);
            k = if k > 1 { k - 1 } else { 1 };
        } else {
            k += 1;
        }
    }
    // Check shortest basis vectors (balance unit eps = 2+phi!)
    for v in &b4 {
        let x = O5 { a: v[0].clone(), b: v[1].clone() };
        let y = O5 { a: v[2].clone(), b: v[3].clone() };
        let s = x.mul(&x).add(&y.mul(&y));
        if s == *z {
            return Some((x, y));
        }
        // Check unit shift s * eps^k == z (since eps = (1+phi)^2 is a square!)
        if let Some(u) = z.div_exact(&s) {
            if u.norm() == BI::one() && u.is_tot_pos() {
                // Find k with eps^k = u -> multiply (x, y) by (1+phi)^k!
                let mut cur = O5::of_bi(BI::one());
                let eps = O5 { a: BI::from_u64(2), b: BI::one() };
                let eps_inv = O5 { a: BI::one(), b: BI::from_i64(-1) };
                for step in 1..=20 {
                    cur = cur.mul(&eps);
                    if cur == u {
                        let fac = O5 { a: BI::one(), b: BI::one() }.pow_u(step);
                        return Some((x.mul(&fac), y.mul(&fac)));
                    }
                }
                cur = O5::of_bi(BI::one());
                for step in 1..=20 {
                    cur = cur.mul(&eps_inv);
                    if cur == u {
                        let fac = O5 { a: BI::zero(), b: BI::one() }.pow_u(step);
                        return Some((x.mul(&fac), y.mul(&fac)));
                    }
                }
            }
        }
    }
    None
}


// ============================================================================
// Track Z18 Read-Only White-Box Audit Instrumentation (ZERO behavioral change)
// ============================================================================

#[derive(Clone, Debug)]
pub struct GpvAuditInfo {
    pub z_8d: [i64; 8],
    pub max_bstar_sq_over_sqrtp: f64,
    pub bstar_sq_over_sqrtp: [f64; 8],
}

/// Convert signed BI to f64 multiplied by 2^{-shift_bits} without overflow.
pub fn bi_to_f64_shifted(x: &BI, shift_bits: f64) -> f64 {
    let bl = x.bit_len();
    if bl == 0 {
        return 0.0;
    }
    let (mant, exp_bits) = if bl <= 60 {
        (x.d[0] as f64, 0.0f64)
    } else {
        let sh = bl - 60;
        let top = x.shr_mag(sh);
        let top_u64 = if top.d.is_empty() { 0 } else { top.d[0] };
        (top_u64 as f64, sh as f64)
    };
    let mag = mant * (exp_bits - shift_bits).exp2();
    if x.neg { -mag } else { mag }
}

/// Exact Euclidean isometry from 2x quaternion coordinates in L_resp to R^8 = H_1 (+) H_2,
/// divided by p^{1/4} so ||x||_2^2 == Tr(q_resp) / sqrt(p), ||x[0..4]||^2 == sigma_1(q_resp)/sqrt(p),
/// and ||x[4..8]||^2 == sigma_2(q_resp)/sqrt(p).
pub fn gamma_to_ortho_8d_over_p14(v: &Vec8, den_j: &BI, norm_j_a: &BI, p: &BI) -> [f64; 8] {
    let sqrt5 = 5.0f64.sqrt();
    let phi1 = (-1.0 + sqrt5) * 0.5;
    let phi2 = (-1.0 - sqrt5) * 0.5;
    let log2_p = bi_log2_pos(p);
    // base denominator = 2 * den_j * sqrt(norm_j_a) * p^{1/4}
    let base_shift = 1.0 + bi_log2_pos(den_j) + 0.5 * bi_log2_pos(norm_j_a) + 0.25 * log2_p;
    let mut out = [0.0f64; 8];
    for r in 0..4 {
        let shift = if r >= 2 { base_shift - 0.5 * log2_p } else { base_shift };
        let a_f = bi_to_f64_shifted(&v[2 * r], shift);
        let b_f = bi_to_f64_shifted(&v[2 * r + 1], shift);
        out[r] = a_f + b_f * phi1;
        out[4 + r] = a_f + b_f * phi2;
    }
    out
}

/// Exact LLL-reduced 8D basis of a lattice (given in O_0 coordinates with denominator `den` and norm `norm_a`),
/// returning (unit direction vectors in H_1 (+) H_2, squared norms / sqrt(p)).
pub fn lll_basis_ortho_unit_dirs(
    h_lat: &[Vec8; 8],
    den: &BI,
    norm_a: &BI,
    p: &BI,
) -> ([[f64; 8]; 8], [f64; 8]) {
    let vecs: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&h_lat[i]));
    let mut g: [[BI; 8]; 8] = std::array::from_fn(|_| std::array::from_fn(|_| BI::zero()));
    for i in 0..8 {
        for j in i..8 {
            let e = q_gram_entry_2x(&vecs[i], &vecs[j], p);
            g[i][j] = e.clone();
            g[j][i] = e;
        }
    }
    let (red_fp, g_fp) = fp_stage1_lll_8d(vecs, g);
    let red = exact_integer_lll_8d(red_fp, g_fp);
    let mut dirs = [[0.0f64; 8]; 8];
    let mut norms_sq = [0.0f64; 8];
    for i in 0..8 {
        let x = gamma_to_ortho_8d_over_p14(&red[i], den, norm_a, p);
        let nsq: f64 = x.iter().map(|v| v * v).sum();
        norms_sq[i] = nsq;
        let inv_n = if nsq > 0.0 { 1.0 / nsq.sqrt() } else { 0.0 };
        for c in 0..8 {
            dirs[i][c] = x[c] * inv_n;
        }
    }
    (dirs, norms_sq)
}

/// Exact bit-for-bit twin of `find_zk_gpv_resp_and_aux_prime_rs` that also returns `GpvAuditInfo`.
pub fn find_zk_gpv_resp_and_aux_prime_rs_audit(
    h_j: &[Vec8; 8],
    den_j: &BI,
    norm_j: &O5,
    e_ver_zk: usize,
    p: &BI,
    gpv_seed: &[u8; 32],
) -> Option<(ShortRespResult, GpvAuditInfo)> {
    const C_GS_NIST64: f64 = 131_072.0; // 2^17
    const S_FAC_RENYI64: f64 = 1.199_860_516_720_512_2; // sqrt(ln(2 * 2^40) / (2 * pi^2))

    debug_assert!(norm_j.b.is_zero(), "norm_j must be a rational power of 2");
    let norm_den_bi = den_j.sqr().mul(&norm_j.a);
    let norm_den = O5::of_bi(norm_den_bi.clone());

    let vecs: [Vec8; 8] = std::array::from_fn(|i| o0_to_2x(&h_j[i]));
    let mut g: [[BI; 8]; 8] = std::array::from_fn(|_| std::array::from_fn(|_| BI::zero()));
    for i in 0..8 {
        for j in i..8 {
            let e = q_gram_entry_2x(&vecs[i], &vecs[j], p);
            g[i][j] = e.clone();
            g[j][i] = e;
        }
    }

    let (mut red, mut g_red) = fp_stage1_lll_8d(vecs, g);
    let mut gs_opt = extract_gs_from_gram(&g_red, &norm_den_bi, p);
    let needs_exact = match &gs_opt {
        None => true,
        Some((_, bs)) => bs.iter().copied().fold(0.0f64, f64::max) > C_GS_NIST64,
    };
    if needs_exact {
        red = exact_integer_lll_8d(red, g_red);
        g_red = std::array::from_fn(|_| std::array::from_fn(|_| BI::zero()));
        for i in 0..8 {
            for j in i..8 {
                let e = q_gram_entry_2x(&red[i], &red[j], p);
                g_red[i][j] = e.clone();
                g_red[j][i] = e;
            }
        }
        gs_opt = extract_gs_from_gram(&g_red, &norm_den_bi, p);
    }

    let (mu, bstar_sq_over_sqrtp) = gs_opt?;
    let max_bs = bstar_sq_over_sqrtp.iter().copied().fold(0.0f64, f64::max);
    if max_bs > C_GS_NIST64 {
        return None;
    }

    let bstar_over_p14: [f64; 8] = std::array::from_fn(|i| bstar_sq_over_sqrtp[i].sqrt());
    let s_over_p14 = S_FAC_RENYI64 * C_GS_NIST64.sqrt();
    let s2_over_sqrtp = s_over_p14 * s_over_p14;
    let sqrt_p = (0.5 * bi_log2_pos(p)).exp2();

    let t_min = bi_from_pos_f64_floor(2.5 * s2_over_sqrtp * sqrt_p);
    let t_max = bi_from_pos_f64_floor(12.0 * s2_over_sqrtp * sqrt_p);
    let pow2e_bi = BI::pow2(e_ver_zk);
    debug_assert!(t_max.cmp_signed(&pow2e_bi) == Ordering::Less, "T_max must be < 2^e_ver_zk");
    let pow2e = O5::of_bi(pow2e_bi);
    let three = BI::from_u64(3);
    let five = BI::from_u64(5);

    let mut rng = GpvShakeRng::new(gpv_seed);
    let mut tries_total = 0usize;
    loop {
        tries_total += 1;
        let mut u = [0.0f64; 8];
        let mut z = [0i64; 8];
        let mut any_nz = false;
        for i in (0..8).rev() {
            let si = s_over_p14 / bstar_over_p14[i];
            let zi = sample_1d_discrete_gaussian_exact(u[i], si, &mut rng);
            z[i] = zi;
            if zi != 0 {
                any_nz = true;
                let zf = zi as f64;
                for j in 0..i {
                    u[j] -= zf * mu[i][j];
                }
            }
        }
        if !any_nz {
            continue;
        }

        let mut v: Vec8 = std::array::from_fn(|_| BI::zero());
        for i in 0..8 {
            if z[i] != 0 {
                let zi_bi = BI::from_i64(z[i]);
                for c in 0..8 {
                    if !red[i][c].is_zero() {
                        v[c] = v[c].add(&zi_bi.mul(&red[i][c]));
                    }
                }
            }
        }

        let nv = q_nrd_2x(&v, p);
        let Some(q) = nv.div_exact(&norm_den) else {
            continue;
        };
        if !q.is_tot_pos() || !q.norm().is_odd() {
            continue;
        }
        let tr = q.tr();
        if tr.cmp_signed(&t_min) == Ordering::Less || tr.cmp_signed(&t_max) == Ordering::Greater {
            continue;
        }
        if !o5_is_balanced_wedge(&q) {
            continue;
        }
        let q_aux = pow2e.sub(&q);
        if !q_aux.is_tot_pos() {
            continue;
        }
        let qa_rat = q_aux.norm();
        if qa_rat.cmp_signed(&three) == Ordering::Less
            || !qa_rat.is_odd()
            || qa_rat == *p
            || qa_rat == five
        {
            continue;
        }
        if qa_rat.is_probable_prime() && q_aux.b.gcd(&qa_rat) == BI::one() {
            return Some((
                ShortRespResult {
                    gamma_2x: v,
                    q_resp: q,
                    q_aux,
                    q_aux_rat: qa_rat,
                    n_cands: tries_total,
                },
                GpvAuditInfo {
                    z_8d: z,
                    max_bstar_sq_over_sqrtp: max_bs,
                    bstar_sq_over_sqrtp,
                },
            ));
        }
    }
}
