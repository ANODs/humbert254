use std::cmp::Ordering;
use std::fmt::Debug;
use std::hash::Hash;

/// Quadratic extension field F_{p^2} = F_p[i] / (i^2 + 1) for p == 3 (mod 4).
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

    fn batch_inv(vals: &[Self]) -> Vec<Self> {
        let n = vals.len();
        if n == 0 {
            return vec![];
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

    fn cmp_canonical(self, rhs: Self) -> Ordering;
    fn from_le_bytes(re: &[u8], im: &[u8]) -> Self;
    fn to_le_hex(self) -> [String; 2];
}
