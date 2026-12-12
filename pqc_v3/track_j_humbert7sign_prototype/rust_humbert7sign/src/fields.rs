// Zero-dependency PrimeField & Fp2 = Fp[i] arithmetic for p == 27 (mod 28):
//   - Fp83  (small prime p = 83, for zero-pad black-box E2E verification)
//   - Fp88  (2-limb CIOS Montgomery, p88 = 2^87 + 243, Grover-128)
//   - Fp130 (3-limb CIOS Montgomery, p130 = 2^129 + 75, Tani-128)

use core::cmp::Ordering;

pub trait PrimeField: Copy + Clone + PartialEq + Eq {
    const NAME: &'static str;
    const FP_BYTES: usize;
    const ZERO: Self;
    const ONE: Self;
    const INV2: Self;
    const RSEED: Self;

    fn is_zero(self) -> bool;
    fn add(self, rhs: Self) -> Self;
    fn sub(self, rhs: Self) -> Self;
    fn neg(self) -> Self;
    fn mul(self, rhs: Self) -> Self;
    fn sqr(self) -> Self;
    fn inv(self) -> Self;
    fn sqrt_canon(self) -> Option<Self>;
    fn cmp_canon(self, rhs: Self) -> Ordering;
    fn write_le_bytes(self, out: &mut Vec<u8>);
}

// =========================================================================
// 1. Small Prime Fp83 (p = 83 == 27 mod 28)
// =========================================================================
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Fp83(pub u64);

const P83: u64 = 83;

impl Fp83 {
    pub const fn new(x: u64) -> Self {
        Fp83(x % P83)
    }

    fn pow(self, mut e: u64) -> Self {
        let mut res = 1u64;
        let mut base = self.0;
        while e > 0 {
            if (e & 1) != 0 {
                res = (res * base) % P83;
            }
            base = (base * base) % P83;
            e >>= 1;
        }
        Fp83(res)
    }
}

impl PrimeField for Fp83 {
    const NAME: &'static str = "p83 (7-bit zero-pad E2E)";
    const FP_BYTES: usize = 1;
    const ZERO: Self = Fp83(0);
    const ONE: Self = Fp83(1);
    const INV2: Self = Fp83(42);
    // sqrt(7) mod 83 = 31 (31^2 = 961 = 11*83 + 48? Check: 38^2 = 1444 = 17*83 + 33;
    // 25^2 = 625 = 7*83 + 44; 10^2=100=17; 7^21 mod 83: 39^2 = 1521 = 18*83 + 27; 23^2 = 529 = 6*83+31;
    // 32^2 = 1024 = 12*83+28; 27^2 = 729 = 8*83+65; 17^2 = 289 = 3*83+40; 36^2 = 1296 = 15*83+51;
    // 28^2 = 784 = 9*83+37; 19^2 = 361 = 4*83+29; 13^2 = 169 = 2*83+3; 29^2 = 841 = 10*83+11;
    // 40^2 = 1600 = 19*83+23; 18^2 = 324 = 3*83+75; 41^2 = 1681 = 20*83+21; 21^2 = 441 = 5*83+26;
    // 35^2 = 1225 = 14*83+63; 30^2 = 900 = 10*83+70; 24^2 = 576 = 6*83+78; 15^2 = 225 = 2*83+59;
    // 14^2 = 196 = 2*83+30; 37^2 = 1369 = 16*83+41; 34^2 = 1156 = 13*83+77; 12^2 = 144 = 61;
    // 22^2 = 484 = 5*83+69; 16^2 = 256 = 3*83+7!! s7 = 16! (3 - 16)/2 = -13 * 42 = 70*42 = 2940 = 35*83 + 35!)
    const RSEED: Self = Fp83(35);

    #[inline(always)] fn is_zero(self) -> bool { self.0 == 0 }
    #[inline(always)] fn add(self, r: Self) -> Self { let s = self.0 + r.0; Fp83(if s >= P83 { s - P83 } else { s }) }
    #[inline(always)] fn sub(self, r: Self) -> Self { Fp83(if self.0 >= r.0 { self.0 - r.0 } else { self.0 + P83 - r.0 }) }
    #[inline(always)] fn neg(self) -> Self { if self.0 == 0 { self } else { Fp83(P83 - self.0) } }
    #[inline(always)] fn mul(self, r: Self) -> Self { Fp83((self.0 * r.0) % P83) }
    #[inline(always)] fn sqr(self) -> Self { Fp83((self.0 * self.0) % P83) }
    #[inline(always)] fn inv(self) -> Self { self.pow(P83 - 2) }
    #[inline(always)]
    fn sqrt_canon(self) -> Option<Self> {
        if self.0 == 0 { return Some(Self::ZERO); }
        let r = self.pow((P83 + 1) / 4);
        if r.sqr() != self { return None; }
        Some(if r.0 > P83 / 2 { r.neg() } else { r })
    }
    #[inline(always)] fn cmp_canon(self, r: Self) -> Ordering { self.0.cmp(&r.0) }
    #[inline(always)] fn write_le_bytes(self, out: &mut Vec<u8>) { out.push(self.0 as u8); }
}

// =========================================================================
// 2. 2-Limb CIOS Montgomery Fp88 (p88 = 2^87 + 243 == 27 mod 28, Grover-128)
// =========================================================================
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Fp88(pub [u64; 2]);

const P88: [u64; 2]          = [0x00000000000000f3u64, 0x0000000000800000u64];
const P88_INV64: u64         = 0x9beaee172d4ce7c5u64;
const P88_R1: [u64; 2]       = [0xfffe1a00000000f3u64, 0x00000000007fffffu64];
const P88_HALF: [u64; 2]     = [0x0000000000000079u64, 0x0000000000400000u64];
const P88_INV2: [u64; 2]     = [0xffff0d00000000f3u64, 0x00000000007fffffu64];
const P88_SQRT_EXP: [u64; 2] = [0x000000000000003du64, 0x0000000000200000u64];
const P88_INV_EXP: [u64; 2]  = [0x00000000000000f1u64, 0x0000000000800000u64];
const P88_RSEED: [u64; 2]    = [0xc85654d28a9b1097u64, 0x000000000070c37fu64];

#[inline(always)]
fn cmp2(a: [u64; 2], b: [u64; 2]) -> Ordering {
    if a[1] != b[1] { return a[1].cmp(&b[1]); }
    a[0].cmp(&b[0])
}

#[inline(always)]
fn sub2_raw(a: [u64; 2], b: [u64; 2]) -> ([u64; 2], bool) {
    let (d0, br0) = a[0].overflowing_sub(b[0]);
    let (d1a, br1a) = a[1].overflowing_sub(b[1]);
    let (d1, br1b) = d1a.overflowing_sub(br0 as u64);
    ([d0, d1], br1a | br1b)
}

#[inline(always)]
fn add2_raw(a: [u64; 2], b: [u64; 2]) -> ([u64; 2], bool) {
    let (s0, c0) = a[0].overflowing_add(b[0]);
    let (s1a, c1a) = a[1].overflowing_add(b[1]);
    let (s1, c1b) = s1a.overflowing_add(c0 as u64);
    ([s0, s1], c1a | c1b)
}

impl Fp88 {
    #[inline(always)]
    pub fn to_canon(self) -> [u64; 2] { self.mul(Fp88([1, 0])).0 }

    fn pow(self, exp: [u64; 2]) -> Self {
        let mut res = Self::ONE;
        let mut started = false;
        for limb in (0..2).rev() {
            let e = exp[limb];
            for bit in (0..64).rev() {
                if started { res = res.sqr(); }
                if ((e >> bit) & 1) != 0 {
                    res = if started { res.mul(self) } else { self };
                    started = true;
                }
            }
        }
        res
    }
}

impl PrimeField for Fp88 {
    const NAME: &'static str = "P88_H7 = 2^87 + 243 (88-bit Grover-128)";
    const FP_BYTES: usize = 11;
    const ZERO: Self = Fp88([0, 0]);
    const ONE: Self = Fp88(P88_R1);
    const INV2: Self = Fp88(P88_INV2);
    const RSEED: Self = Fp88(P88_RSEED);

    #[inline(always)] fn is_zero(self) -> bool { self.0[0] == 0 && self.0[1] == 0 }
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        let (s, c) = add2_raw(self.0, rhs.0);
        if c || cmp2(s, P88) != Ordering::Less { Fp88(sub2_raw(s, P88).0) } else { Fp88(s) }
    }
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        let (d, br) = sub2_raw(self.0, rhs.0);
        if br { Fp88(add2_raw(d, P88).0) } else { Fp88(d) }
    }
    #[inline(always)]
    fn neg(self) -> Self {
        if self.is_zero() { self } else { Fp88(sub2_raw(P88, self.0).0) }
    }
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;
        let mut t = [0u64; 4];
        for i in 0..2 {
            let mut carry = 0u128;
            for j in 0..2 {
                let prod = (a[j] as u128) * (b[i] as u128) + (t[j] as u128) + carry;
                t[j] = prod as u64;
                carry = prod >> 64;
            }
            let sum = (t[2] as u128) + carry;
            t[2] = sum as u64;
            t[3] = (sum >> 64) as u64;

            let m = t[0].wrapping_mul(P88_INV64);
            let carry = ((t[0] as u128) + (m as u128) * (P88[0] as u128)) >> 64;
            let prod1 = (t[1] as u128) + (m as u128) * (P88[1] as u128) + carry;
            t[0] = prod1 as u64;
            let carry = prod1 >> 64;
            let s2 = (t[2] as u128) + carry;
            t[1] = s2 as u64;
            t[2] = t[3] + ((s2 >> 64) as u64);
            t[3] = 0;
        }
        let res = [t[0], t[1]];
        if t[2] != 0 || cmp2(res, P88) != Ordering::Less {
            Fp88(sub2_raw(res, P88).0)
        } else {
            Fp88(res)
        }
    }
    #[inline(always)] fn sqr(self) -> Self { self.mul(self) }
    fn inv(self) -> Self { self.pow(P88_INV_EXP) }
    fn sqrt_canon(self) -> Option<Self> {
        if self.is_zero() { return Some(Self::ZERO); }
        let r = self.pow(P88_SQRT_EXP);
        if r.sqr() != self { return None; }
        let rc = r.to_canon();
        if cmp2(rc, P88_HALF) == Ordering::Greater { Some(r.neg()) } else { Some(r) }
    }
    #[inline(always)] fn cmp_canon(self, rhs: Self) -> Ordering { cmp2(self.to_canon(), rhs.to_canon()) }
    fn write_le_bytes(self, out: &mut Vec<u8>) {
        let c = self.to_canon();
        out.extend_from_slice(&c[0].to_le_bytes());
        out.extend_from_slice(&c[1].to_le_bytes()[..3]);
    }
}

// =========================================================================
// 3. 3-Limb CIOS Montgomery Fp130 (p130 = 2^129 + 75 == 27 mod 28, Tani-128)
// =========================================================================
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Fp130(pub [u64; 3]);

const P130: [u64; 3]          = [0x000000000000004bu64, 0x0000000000000000u64, 0x0000000000000002u64];
const P130_INV64: u64         = 0xd0369d0369d0369du64;
const P130_R1: [u64; 3]       = [0x800000000000004bu64, 0xffffffffffffffdau64, 0x0000000000000001u64];
const P130_HALF: [u64; 3]     = [0x0000000000000025u64, 0x0000000000000000u64, 0x0000000000000001u64];
const P130_INV2: [u64; 3]     = [0x400000000000004bu64, 0xffffffffffffffedu64, 0x0000000000000001u64];
const P130_SQRT_EXP: [u64; 3] = [0x0000000000000013u64, 0x8000000000000000u64, 0x0000000000000000u64];
const P130_INV_EXP: [u64; 3]  = [0x0000000000000049u64, 0x0000000000000000u64, 0x0000000000000002u64];
const P130_RSEED: [u64; 3]    = [0x14d80dc685465e3fu64, 0xe759374ac05ca1f8u64, 0x0000000000000000u64];

#[inline(always)]
fn cmp3(a: [u64; 3], b: [u64; 3]) -> Ordering {
    if a[2] != b[2] { return a[2].cmp(&b[2]); }
    if a[1] != b[1] { return a[1].cmp(&b[1]); }
    a[0].cmp(&b[0])
}

#[inline(always)]
fn sub3_raw(a: [u64; 3], b: [u64; 3]) -> ([u64; 3], bool) {
    let (d0, br0) = a[0].overflowing_sub(b[0]);
    let (d1a, br1a) = a[1].overflowing_sub(b[1]);
    let (d1, br1b) = d1a.overflowing_sub(br0 as u64);
    let br1 = br1a | br1b;
    let (d2a, br2a) = a[2].overflowing_sub(b[2]);
    let (d2, br2b) = d2a.overflowing_sub(br1 as u64);
    ([d0, d1, d2], br2a | br2b)
}

#[inline(always)]
fn add3_raw(a: [u64; 3], b: [u64; 3]) -> ([u64; 3], bool) {
    let (s0, c0) = a[0].overflowing_add(b[0]);
    let (s1a, c1a) = a[1].overflowing_add(b[1]);
    let (s1, c1b) = s1a.overflowing_add(c0 as u64);
    let c1 = c1a | c1b;
    let (s2a, c2a) = a[2].overflowing_add(b[2]);
    let (s2, c2b) = s2a.overflowing_add(c1 as u64);
    ([s0, s1, s2], c2a | c2b)
}

impl Fp130 {
    #[inline(always)]
    pub fn to_canon(self) -> [u64; 3] { self.mul(Fp130([1, 0, 0])).0 }

    fn pow(self, exp: [u64; 3]) -> Self {
        let mut res = Self::ONE;
        let mut started = false;
        for limb in (0..3).rev() {
            let e = exp[limb];
            for bit in (0..64).rev() {
                if started { res = res.sqr(); }
                if ((e >> bit) & 1) != 0 {
                    res = if started { res.mul(self) } else { self };
                    started = true;
                }
            }
        }
        res
    }
}

impl PrimeField for Fp130 {
    const NAME: &'static str = "P130_H7 = 2^129 + 75 (130-bit Tani-128)";
    const FP_BYTES: usize = 17;
    const ZERO: Self = Fp130([0, 0, 0]);
    const ONE: Self = Fp130(P130_R1);
    const INV2: Self = Fp130(P130_INV2);
    const RSEED: Self = Fp130(P130_RSEED);

    #[inline(always)] fn is_zero(self) -> bool { self.0[0] == 0 && self.0[1] == 0 && self.0[2] == 0 }
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        let (s, c) = add3_raw(self.0, rhs.0);
        if c || cmp3(s, P130) != Ordering::Less { Fp130(sub3_raw(s, P130).0) } else { Fp130(s) }
    }
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        let (d, br) = sub3_raw(self.0, rhs.0);
        if br { Fp130(add3_raw(d, P130).0) } else { Fp130(d) }
    }
    #[inline(always)]
    fn neg(self) -> Self {
        if self.is_zero() { self } else { Fp130(sub3_raw(P130, self.0).0) }
    }
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;
        let mut t = [0u64; 5];
        for i in 0..3 {
            let mut carry = 0u128;
            for j in 0..3 {
                let prod = (a[j] as u128) * (b[i] as u128) + (t[j] as u128) + carry;
                t[j] = prod as u64;
                carry = prod >> 64;
            }
            let sum = (t[3] as u128) + carry;
            t[3] = sum as u64;
            t[4] = (sum >> 64) as u64;

            let m = t[0].wrapping_mul(P130_INV64);
            let mut carry = ((t[0] as u128) + (m as u128) * (P130[0] as u128)) >> 64;
            for j in 1..3 {
                let prod = (t[j] as u128) + (m as u128) * (P130[j] as u128) + carry;
                t[j - 1] = prod as u64;
                carry = prod >> 64;
            }
            let s3 = (t[3] as u128) + carry;
            t[2] = s3 as u64;
            t[3] = t[4] + ((s3 >> 64) as u64);
            t[4] = 0;
        }
        let res = [t[0], t[1], t[2]];
        if t[3] != 0 || cmp3(res, P130) != Ordering::Less {
            Fp130(sub3_raw(res, P130).0)
        } else {
            Fp130(res)
        }
    }
    #[inline(always)] fn sqr(self) -> Self { self.mul(self) }
    fn inv(self) -> Self { self.pow(P130_INV_EXP) }
    fn sqrt_canon(self) -> Option<Self> {
        if self.is_zero() { return Some(Self::ZERO); }
        let r = self.pow(P130_SQRT_EXP);
        if r.sqr() != self { return None; }
        let rc = r.to_canon();
        if cmp3(rc, P130_HALF) == Ordering::Greater { Some(r.neg()) } else { Some(r) }
    }
    #[inline(always)] fn cmp_canon(self, rhs: Self) -> Ordering { cmp3(self.to_canon(), rhs.to_canon()) }
    fn write_le_bytes(self, out: &mut Vec<u8>) {
        let c = self.to_canon();
        out.extend_from_slice(&c[0].to_le_bytes());
        out.extend_from_slice(&c[1].to_le_bytes());
        out.push(c[2] as u8);
    }
}

// =========================================================================
// 4. Generic Quadratic Extension Fp2 = Fp[i] (i^2 = -1)
// =========================================================================
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Fp2<F: PrimeField> {
    pub re: F,
    pub im: F,
}

impl<F: PrimeField> Fp2<F> {
    pub const ZERO: Self = Fp2 { re: F::ZERO, im: F::ZERO };
    pub const ONE: Self = Fp2 { re: F::ONE, im: F::ZERO };

    #[inline(always)] pub fn is_zero(self) -> bool { self.re.is_zero() && self.im.is_zero() }
    #[inline(always)] pub fn add(self, r: Self) -> Self { Fp2 { re: self.re.add(r.re), im: self.im.add(r.im) } }
    #[inline(always)] pub fn sub(self, r: Self) -> Self { Fp2 { re: self.re.sub(r.re), im: self.im.sub(r.im) } }
    #[inline(always)] pub fn neg(self) -> Self { Fp2 { re: self.re.neg(), im: self.im.neg() } }
    #[inline(always)] pub fn double(self) -> Self { self.add(self) }

    #[inline(always)]
    pub fn mul_phase(self, q: u8) -> Self {
        match q & 3 {
            0 => self,
            1 => Fp2 { re: self.im.neg(), im: self.re },
            2 => self.neg(),
            _ => Fp2 { re: self.im, im: self.re.neg() },
        }
    }

    #[inline(always)]
    pub fn mul(self, r: Self) -> Self {
        let aa = self.re.mul(r.re);
        let bb = self.im.mul(r.im);
        let ab = self.re.add(self.im).mul(r.re.add(r.im));
        Fp2 { re: aa.sub(bb), im: ab.sub(aa).sub(bb) }
    }

    #[inline(always)]
    pub fn sqr(self) -> Self {
        let re = self.re.add(self.im).mul(self.re.sub(self.im));
        let t = self.re.mul(self.im);
        Fp2 { re, im: t.add(t) }
    }

    #[inline(always)]
    pub fn mul_small_coeff(self, c: i8) -> Self {
        match c {
            1 => self,
            2 => self.double(),
            -2 => self.double().neg(),
            6 => {
                let d = self.double();
                d.add(self).double()
            }
            _ => unreachable!(),
        }
    }

    #[inline(always)]
    pub fn inv(self) -> Option<Self> {
        let nrm = self.re.sqr().add(self.im.sqr());
        if nrm.is_zero() { return None; }
        let inv_n = nrm.inv();
        Some(Fp2 { re: self.re.mul(inv_n), im: self.im.neg().mul(inv_n) })
    }

    pub fn sqrt_canon(self) -> Option<Self> {
        if self.is_zero() { return Some(Self::ZERO); }
        if self.im.is_zero() {
            if let Some(r) = self.re.sqrt_canon() {
                return Some(Fp2 { re: r, im: F::ZERO });
            }
            let r = self.re.neg().sqrt_canon()?;
            return Some(Fp2 { re: F::ZERO, im: r });
        }
        let nrm = self.re.sqr().add(self.im.sqr());
        let delta = nrm.sqrt_canon()?;
        let u = match self.re.add(delta).mul(F::INV2).sqrt_canon() {
            Some(val) => val,
            None => self.re.sub(delta).mul(F::INV2).sqrt_canon()?,
        };
        if u.is_zero() {
            let v = self.re.neg().sqrt_canon()?;
            return Some(Fp2 { re: F::ZERO, im: v });
        }
        let v = self.im.mul(u.add(u).inv());
        Some(Fp2 { re: u, im: v })
    }

    #[inline(always)]
    pub fn cmp_canon(self, rhs: Self) -> Ordering {
        match self.re.cmp_canon(rhs.re) {
            Ordering::Equal => self.im.cmp_canon(rhs.im),
            ord => ord,
        }
    }

    #[inline(always)]
    pub fn write_le_bytes(self, out: &mut Vec<u8>) {
        self.re.write_le_bytes(out);
        self.im.write_le_bytes(out);
    }
}
