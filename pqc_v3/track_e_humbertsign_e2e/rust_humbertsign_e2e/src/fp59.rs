use std::cmp::Ordering;
use crate::field_trait::FieldExt2;

pub const P59: u64 = 59;

/// Exact quadratic extension field F_{59^2} = F_59[i]/(i^2 + 1).
/// Since 59 == 3 (mod 4) and 59^2 - 1 = 3480 = 3 * 1160 (1160 == 2 mod 3),
/// cube roots are 0-loop: r = a^387 satisfies r^3 = a^1161 = a * a^1160 = a!
#[allow(non_camel_case_types)]
#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Fp59_2 {
    pub c0: u64,
    pub c1: u64,
}

#[inline(always)]
fn mod59(x: u64) -> u64 {
    x % P59
}

#[inline(always)]
fn pow_mod59(mut base: u64, mut exp: u64) -> u64 {
    let mut res = 1u64;
    base %= P59;
    while exp > 0 {
        if (exp & 1) != 0 {
            res = (res * base) % P59;
        }
        base = (base * base) % P59;
        exp >>= 1;
    }
    res
}

impl Fp59_2 {
    #[inline(always)]
    pub const fn new(c0: u64, c1: u64) -> Self {
        Self { c0: c0 % P59, c1: c1 % P59 }
    }

    pub fn pow_u64(self, mut exp: u64) -> Self {
        let mut res = Self::ONE;
        let mut base = self;
        while exp > 0 {
            if (exp & 1) != 0 {
                res = res.mul(base);
            }
            base = base.sqr();
            exp >>= 1;
        }
        res
    }
}

impl FieldExt2 for Fp59_2 {
    const ZERO: Self = Self { c0: 0, c1: 0 };
    const ONE: Self = Self { c0: 1, c1: 0 };
    const NAME: &'static str = "P59 (F_{59^2}, 50-vertex real E2E)";
    const BYTE_LEN: usize = 2;

    #[inline(always)]
    fn from_u64(v: u64) -> Self {
        Self { c0: v % P59, c1: 0 }
    }
    #[inline(always)]
    fn imag_unit() -> Self {
        Self { c0: 0, c1: 1 }
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        self.c0 == 0 && self.c1 == 0
    }
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self { c0: mod59(self.c0 + rhs.c0), c1: mod59(self.c1 + rhs.c1) }
    }
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self { c0: mod59(self.c0 + P59 - rhs.c0), c1: mod59(self.c1 + P59 - rhs.c1) }
    }
    #[inline(always)]
    fn neg(self) -> Self {
        Self { c0: if self.c0 == 0 { 0 } else { P59 - self.c0 }, c1: if self.c1 == 0 { 0 } else { P59 - self.c1 } }
    }
    #[inline(always)]
    fn double(self) -> Self {
        self.add(self)
    }
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let a = self.c0 * rhs.c0;
        let b = self.c1 * rhs.c1;
        let c0 = (a + P59 * P59 - b) % P59;
        let c1 = (self.c0 * rhs.c1 + self.c1 * rhs.c0) % P59;
        Self { c0, c1 }
    }
    #[inline(always)]
    fn sqr(self) -> Self {
        self.mul(self)
    }
    #[inline(always)]
    fn mul_i64(self, k: i64) -> Self {
        let km = k.rem_euclid(P59 as i64) as u64;
        Self { c0: (self.c0 * km) % P59, c1: (self.c1 * km) % P59 }
    }
    #[inline(always)]
    fn inv(self) -> Self {
        let n = (self.c0 * self.c0 + self.c1 * self.c1) % P59;
        let in_ = pow_mod59(n, P59 - 2);
        Self { c0: (self.c0 * in_) % P59, c1: ((P59 - self.c1) * in_) % P59 }
    }
    #[inline(always)]
    fn frob(self) -> Self {
        Self { c0: self.c0, c1: if self.c1 == 0 { 0 } else { P59 - self.c1 } }
    }

    fn sqrt(self) -> Option<Self> {
        if self.c1 == 0 {
            if self.c0 == 0 {
                return Some(Self::ZERO);
            }
            let x = pow_mod59(self.c0, (P59 + 1) / 4);
            if (x * x) % P59 == self.c0 {
                return Some(Self { c0: x, c1: 0 });
            } else {
                return Some(Self { c0: 0, c1: x });
            }
        }
        let n = (self.c0 * self.c0 + self.c1 * self.c1) % P59;
        let r = pow_mod59(n, (P59 + 1) / 4);
        if (r * r) % P59 != n {
            return None;
        }
        let inv2 = (P59 + 1) / 2;
        let mut u = ((self.c0 + r) * inv2) % P59;
        if u == 0 {
            u = ((self.c0 + P59 - r) * inv2) % P59;
        }
        let v = pow_mod59(u, (P59 - 3) / 4);
        let x = (u * v) % P59;
        if (x * x) % P59 == u {
            let y = (self.c1 * inv2 % P59) * v % P59;
            Some(Self { c0: x, c1: y })
        } else {
            let x2 = ((P59 - self.c1) * inv2 % P59) * v % P59;
            Some(Self { c0: x2, c1: x })
        }
    }

    fn cbrt(self) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        let r = self.pow_u64(387);
        if r.sqr().mul(r) == self {
            Some(r)
        } else {
            None
        }
    }

    fn omega() -> Self {
        // (-1 + sqrt(-3))/2 mod 59: 3 is QR? 3^29 = 1 mod 59, sqrt(3) = 11 (11^2 = 121 = 3 mod 59)!
        //Wait: -3 = 56 mod 59 -> sqrt(56) = 11*i!
        // (-1 + 11*i) / 2 = (58*30, 11*30) = (29, 35) mod 59!
        // Check: (29 + 35i)^2 = 841 - 1225 + 2030i = -384 + 2030i = 29 + 24i = omega^2!
        Self { c0: 29, c1: 35 }
    }
    fn omega2() -> Self {
        Self { c0: 29, c1: 24 }
    }
    fn inv2() -> Self { Self { c0: 30, c1: 0 } }
    fn inv3() -> Self { Self { c0: 20, c1: 0 } }
    fn inv4() -> Self { Self { c0: 15, c1: 0 } }
    fn inv27() -> Self { Self { c0: 35, c1: 0 } }

    #[inline(always)]
    fn cmp_canonical(self, rhs: Self) -> Ordering {
        self.c0.cmp(&rhs.c0).then_with(|| self.c1.cmp(&rhs.c1))
    }

    fn to_bytes_vec(self) -> Vec<u8> {
        vec![self.c0 as u8, self.c1 as u8]
    }
}
