//! Level-(2,4) theta-null defining equations of the genus-3 Hilbert modular threefold
//! `H_7 subset P^7`:
//! - Exact 49-term pure-integer `C_7`-invariant degree-10 polynomial `P_0(u)` and Galois
//!   conjugates `P_1, P_2`, giving `F_1 = P_0 - P_1`, `F_2 = P_1 - P_2`, and with the
//!   exact integer involution `S_0 = P_G H_8` (`S_0^2 = 8 I_8`), `F_3 = F_1(S_0 u)`,
//!   `F_4 = F_2(S_0 u)`.
//! - Fast `H_7`-membership tests (`check_4eq`, `check_full10`) and `36` even theta-null squares.
//! - Exact `O(1)` WHT-16 sign-resolution `(2,2,2)`-isogeny step `step_h7` over generic `FieldExt2`.

use crate::field::{FieldExt2, Fp2Mont, FpMont, PrimeSpec};

/// Unit 7-cycle permutation `U_alpha` (`z -> alpha^2 z`, order 7, fixes index 0).
pub const PERM_ALPHA: [usize; 8] = [0, 2, 4, 6, 5, 7, 1, 3];

/// Galois 3-cycle permutation `U_gal` (`(z_1, z_2, z_3) -> (z_2, z_3, z_1)`, order 3).
pub const PERM_GAL: [usize; 8] = [0, 3, 4, 7, 6, 5, 2, 1];

/// Inverse-different Gram permutation `P_G` in the integer involution `S_0 = P_G H_8`.
pub const PERM_G: [usize; 8] = [0, 3, 5, 6, 2, 1, 7, 4];

/// Translation phase exponents `a^T B_b a (mod 4)` for `b in 0..8` (`B_b = G(c_0 + c_1 A + c_2 A^2)`).
pub const PHASE_TABLE: [[u8; 8]; 8] = [
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 2, 1, 2, 3, 2, 1],
    [0, 3, 1, 0, 2, 3, 3, 0],
    [0, 0, 3, 1, 0, 2, 1, 1],
    [0, 2, 2, 2, 3, 1, 1, 1],
    [0, 3, 0, 3, 1, 0, 3, 2],
    [0, 1, 3, 2, 1, 0, 0, 1],
    [0, 2, 1, 3, 3, 3, 2, 2],
];

/// Exact 49-term integer polynomial `P_0(u)` with precomputed 4-bit sign-parity masks
/// `(e_3, e_5, e_6, e_7) mod 2` for the `O(1)` WHT-16 sign solver.
pub const P0_TERMS: [([(usize, usize); 6], i8, usize); 49] = [
    ([(0, 3), (1, 3), (4, 1), (5, 1), (6, 2), (0, 0)], 2, 2),
    ([(0, 3), (1, 2), (2, 3), (5, 1), (7, 1), (0, 0)], 2, 10),
    ([(0, 3), (1, 1), (2, 1), (3, 3), (7, 2), (0, 0)], 2, 1),
    ([(0, 3), (1, 1), (5, 2), (6, 1), (7, 3), (0, 0)], 2, 12),
    ([(0, 3), (2, 2), (3, 1), (4, 3), (7, 1), (0, 0)], 2, 9),
    ([(0, 3), (2, 1), (3, 2), (4, 1), (6, 3), (0, 0)], 2, 4),
    ([(0, 3), (3, 1), (4, 2), (5, 3), (6, 1), (0, 0)], 2, 7),
    ([(0, 2), (1, 4), (5, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (1, 4), (7, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (1, 3), (3, 1), (4, 2), (5, 1), (7, 1)], 2, 11),
    ([(0, 2), (1, 2), (2, 1), (3, 3), (4, 1), (5, 1)], 2, 3),
    ([(0, 2), (1, 1), (2, 1), (3, 2), (5, 3), (6, 1)], 2, 6),
    ([(0, 2), (1, 1), (2, 1), (4, 1), (6, 2), (7, 3)], 2, 8),
    ([(0, 2), (1, 1), (3, 1), (4, 3), (6, 1), (7, 2)], 2, 5),
    ([(0, 2), (2, 4), (3, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (2, 4), (7, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (2, 3), (3, 1), (5, 2), (6, 1), (7, 1)], 2, 13),
    ([(0, 2), (2, 2), (4, 1), (5, 1), (6, 3), (7, 1)], 2, 14),
    ([(0, 2), (3, 4), (4, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (4, 4), (6, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (5, 4), (6, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 1), (1, 5), (4, 1), (5, 1), (7, 2), (0, 0)], -2, 2),
    ([(0, 1), (1, 4), (2, 1), (4, 1), (5, 2), (6, 1)], -2, 4),
    ([(0, 1), (1, 3), (2, 2), (4, 3), (5, 1), (0, 0)], 2, 2),
    ([(0, 1), (1, 3), (2, 1), (3, 3), (6, 2), (0, 0)], 2, 1),
    ([(0, 1), (1, 2), (2, 3), (4, 1), (6, 3), (0, 0)], 2, 4),
    ([(0, 1), (1, 2), (3, 1), (5, 5), (6, 1), (0, 0)], -2, 7),
    ([(0, 1), (1, 2), (3, 1), (5, 1), (6, 1), (7, 4)], -2, 7),
    ([(0, 1), (1, 1), (2, 4), (4, 1), (5, 1), (7, 2)], -2, 2),
    ([(0, 1), (1, 1), (2, 2), (3, 4), (6, 1), (7, 1)], -2, 12),
    ([(0, 1), (1, 1), (2, 2), (6, 1), (7, 5), (0, 0)], -2, 12),
    ([(0, 1), (1, 1), (2, 1), (3, 5), (4, 2), (0, 0)], -2, 1),
    ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (6, 4)], -2, 1),
    ([(0, 1), (1, 1), (3, 2), (6, 3), (7, 3), (0, 0)], 2, 12),
    ([(0, 1), (2, 5), (3, 2), (5, 1), (7, 1), (0, 0)], -2, 10),
    ([(0, 1), (2, 3), (4, 2), (5, 3), (7, 1), (0, 0)], 2, 10),
    ([(0, 1), (2, 1), (3, 2), (4, 4), (5, 1), (7, 1)], -2, 10),
    ([(0, 1), (2, 1), (4, 1), (5, 2), (6, 5), (0, 0)], -2, 4),
    ([(0, 1), (3, 3), (5, 3), (6, 1), (7, 2), (0, 0)], 2, 7),
    ([(0, 1), (3, 1), (4, 5), (6, 2), (7, 1), (0, 0)], -2, 9),
    ([(0, 1), (3, 1), (4, 3), (5, 2), (7, 3), (0, 0)], 2, 9),
    ([(0, 1), (3, 1), (4, 1), (5, 4), (6, 2), (7, 1)], -2, 9),
    ([(1, 3), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2)], 6, 5),
    ([(1, 2), (2, 2), (4, 1), (5, 1), (6, 1), (7, 3)], 6, 14),
    ([(1, 2), (2, 1), (3, 1), (4, 1), (5, 3), (6, 2)], 6, 3),
    ([(1, 1), (2, 3), (3, 2), (5, 1), (6, 1), (7, 2)], 6, 6),
    ([(1, 1), (2, 2), (3, 3), (4, 2), (5, 1), (7, 1)], 6, 11),
    ([(1, 1), (2, 1), (3, 2), (4, 3), (6, 2), (7, 1)], 6, 8),
    ([(2, 1), (3, 1), (4, 2), (5, 2), (6, 3), (7, 1)], 6, 13),
];

/// Exact 49-term Galois conjugate `P_1(u) = P_0(u o PERM_GAL)`.
pub const P1_TERMS: [([(usize, usize); 6], i8, usize); 49] = [
    ([(0, 3), (1, 3), (2, 1), (3, 1), (5, 2), (0, 0)], 2, 1),
    ([(0, 3), (1, 2), (3, 1), (4, 1), (7, 3), (0, 0)], 2, 9),
    ([(0, 3), (1, 1), (3, 2), (4, 3), (5, 1), (0, 0)], 2, 2),
    ([(0, 3), (1, 1), (4, 2), (6, 3), (7, 1), (0, 0)], 2, 12),
    ([(0, 3), (2, 3), (4, 1), (6, 1), (7, 2), (0, 0)], 2, 4),
    ([(0, 3), (2, 2), (3, 3), (5, 1), (6, 1), (0, 0)], 2, 7),
    ([(0, 3), (2, 1), (5, 3), (6, 2), (7, 1), (0, 0)], 2, 10),
    ([(0, 2), (1, 4), (3, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (1, 4), (4, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (1, 3), (2, 2), (3, 1), (4, 1), (6, 1)], 2, 5),
    ([(0, 2), (1, 2), (2, 1), (3, 1), (6, 3), (7, 1)], 2, 13),
    ([(0, 2), (1, 1), (2, 3), (4, 2), (5, 1), (6, 1)], 2, 6),
    ([(0, 2), (1, 1), (2, 1), (4, 3), (5, 2), (7, 1)], 2, 8),
    ([(0, 2), (1, 1), (3, 3), (5, 1), (6, 2), (7, 1)], 2, 11),
    ([(0, 2), (2, 4), (5, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (2, 4), (6, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (2, 1), (3, 1), (4, 1), (5, 3), (7, 2)], 2, 3),
    ([(0, 2), (3, 4), (5, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (3, 2), (4, 1), (5, 1), (6, 1), (7, 3)], 2, 14),
    ([(0, 2), (4, 4), (7, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (6, 4), (7, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 1), (1, 5), (2, 1), (3, 1), (4, 2), (0, 0)], -2, 1),
    ([(0, 1), (1, 4), (2, 1), (3, 2), (5, 1), (7, 1)], -2, 10),
    ([(0, 1), (1, 3), (2, 3), (3, 1), (7, 2), (0, 0)], 2, 1),
    ([(0, 1), (1, 3), (5, 2), (6, 3), (7, 1), (0, 0)], 2, 12),
    ([(0, 1), (1, 2), (2, 1), (5, 3), (7, 3), (0, 0)], 2, 10),
    ([(0, 1), (1, 2), (3, 5), (5, 1), (6, 1), (0, 0)], -2, 7),
    ([(0, 1), (1, 2), (3, 1), (4, 4), (5, 1), (6, 1)], -2, 7),
    ([(0, 1), (1, 1), (2, 2), (5, 4), (6, 1), (7, 1)], -2, 12),
    ([(0, 1), (1, 1), (2, 2), (6, 5), (7, 1), (0, 0)], -2, 12),
    ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (7, 4)], -2, 1),
    ([(0, 1), (1, 1), (4, 5), (5, 1), (7, 2), (0, 0)], -2, 2),
    ([(0, 1), (1, 1), (4, 3), (5, 3), (6, 2), (0, 0)], 2, 2),
    ([(0, 1), (1, 1), (4, 1), (5, 1), (6, 4), (7, 2)], -2, 2),
    ([(0, 1), (2, 5), (4, 1), (5, 2), (6, 1), (0, 0)], -2, 4),
    ([(0, 1), (2, 4), (3, 1), (4, 1), (6, 2), (7, 1)], -2, 9),
    ([(0, 1), (2, 3), (3, 2), (4, 3), (6, 1), (0, 0)], 2, 4),
    ([(0, 1), (2, 2), (3, 3), (4, 1), (7, 3), (0, 0)], 2, 9),
    ([(0, 1), (2, 1), (3, 4), (4, 1), (5, 2), (6, 1)], -2, 4),
    ([(0, 1), (2, 1), (3, 2), (5, 5), (7, 1), (0, 0)], -2, 10),
    ([(0, 1), (3, 3), (4, 2), (5, 1), (6, 3), (0, 0)], 2, 7),
    ([(0, 1), (3, 1), (4, 1), (6, 2), (7, 5), (0, 0)], -2, 9),
    ([(1, 3), (2, 1), (3, 2), (4, 2), (5, 1), (6, 1)], 6, 6),
    ([(1, 2), (2, 1), (3, 3), (5, 2), (6, 1), (7, 1)], 6, 13),
    ([(1, 2), (2, 1), (3, 1), (4, 3), (5, 1), (7, 2)], 6, 3),
    ([(1, 1), (2, 3), (4, 1), (5, 2), (6, 2), (7, 1)], 6, 8),
    ([(1, 1), (2, 2), (3, 1), (4, 1), (6, 3), (7, 2)], 6, 5),
    ([(1, 1), (3, 1), (4, 2), (5, 1), (6, 2), (7, 3)], 6, 11),
    ([(2, 2), (3, 2), (4, 1), (5, 3), (6, 1), (7, 1)], 6, 14),
];

/// Exact 49-term Galois conjugate `P_2(u) = P_1(u o PERM_GAL)`.
pub const P2_TERMS: [([(usize, usize); 6], i8, usize); 49] = [
    ([(0, 3), (1, 3), (3, 2), (6, 1), (7, 1), (0, 0)], 2, 12),
    ([(0, 3), (1, 2), (2, 1), (4, 3), (6, 1), (0, 0)], 2, 4),
    ([(0, 3), (1, 1), (2, 3), (3, 1), (6, 2), (0, 0)], 2, 1),
    ([(0, 3), (1, 1), (2, 2), (4, 1), (5, 3), (0, 0)], 2, 2),
    ([(0, 3), (2, 1), (4, 2), (5, 1), (7, 3), (0, 0)], 2, 10),
    ([(0, 3), (3, 3), (4, 1), (5, 2), (7, 1), (0, 0)], 2, 9),
    ([(0, 3), (3, 1), (5, 1), (6, 3), (7, 2), (0, 0)], 2, 7),
    ([(0, 2), (1, 4), (2, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (1, 4), (6, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (1, 3), (2, 1), (5, 1), (6, 1), (7, 2)], 2, 6),
    ([(0, 2), (1, 2), (4, 1), (5, 3), (6, 1), (7, 1)], 2, 14),
    ([(0, 2), (1, 1), (2, 3), (3, 2), (4, 1), (7, 1)], 2, 8),
    ([(0, 2), (1, 1), (2, 2), (3, 1), (5, 1), (7, 3)], 2, 11),
    ([(0, 2), (1, 1), (3, 1), (4, 1), (5, 2), (6, 3)], 2, 5),
    ([(0, 2), (2, 4), (4, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (2, 1), (3, 3), (4, 2), (6, 1), (7, 1)], 2, 13),
    ([(0, 2), (2, 1), (3, 1), (4, 3), (5, 1), (6, 2)], 2, 3),
    ([(0, 2), (3, 4), (6, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (3, 4), (7, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (4, 4), (5, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 2), (5, 4), (7, 4), (0, 0), (0, 0), (0, 0)], 1, 0),
    ([(0, 1), (1, 5), (2, 2), (6, 1), (7, 1), (0, 0)], -2, 12),
    ([(0, 1), (1, 4), (3, 1), (4, 1), (6, 2), (7, 1)], -2, 9),
    ([(0, 1), (1, 3), (3, 2), (4, 1), (5, 3), (0, 0)], 2, 2),
    ([(0, 1), (1, 3), (4, 2), (6, 1), (7, 3), (0, 0)], 2, 12),
    ([(0, 1), (1, 2), (2, 4), (3, 1), (5, 1), (6, 1)], -2, 7),
    ([(0, 1), (1, 2), (3, 3), (4, 3), (7, 1), (0, 0)], 2, 9),
    ([(0, 1), (1, 2), (3, 1), (5, 1), (6, 5), (0, 0)], -2, 7),
    ([(0, 1), (1, 1), (2, 5), (3, 1), (4, 2), (0, 0)], -2, 1),
    ([(0, 1), (1, 1), (2, 3), (3, 3), (5, 2), (0, 0)], 2, 1),
    ([(0, 1), (1, 1), (2, 2), (4, 4), (6, 1), (7, 1)], -2, 12),
    ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 4)], -2, 1),
    ([(0, 1), (1, 1), (3, 4), (4, 1), (5, 1), (7, 2)], -2, 2),
    ([(0, 1), (1, 1), (4, 1), (5, 5), (7, 2), (0, 0)], -2, 2),
    ([(0, 1), (2, 3), (5, 1), (6, 2), (7, 3), (0, 0)], 2, 10),
    ([(0, 1), (2, 2), (3, 1), (5, 3), (6, 3), (0, 0)], 2, 7),
    ([(0, 1), (2, 1), (3, 2), (5, 1), (6, 4), (7, 1)], -2, 10),
    ([(0, 1), (2, 1), (3, 2), (5, 1), (7, 5), (0, 0)], -2, 10),
    ([(0, 1), (2, 1), (4, 5), (5, 2), (6, 1), (0, 0)], -2, 4),
    ([(0, 1), (2, 1), (4, 3), (6, 3), (7, 2), (0, 0)], 2, 4),
    ([(0, 1), (2, 1), (4, 1), (5, 2), (6, 1), (7, 4)], -2, 4),
    ([(0, 1), (3, 5), (4, 1), (6, 2), (7, 1), (0, 0)], -2, 9),
    ([(1, 3), (2, 2), (3, 1), (5, 1), (6, 2), (7, 1)], 6, 11),
    ([(1, 2), (2, 3), (3, 1), (4, 2), (6, 1), (7, 1)], 6, 13),
    ([(1, 2), (3, 2), (4, 1), (5, 1), (6, 3), (7, 1)], 6, 14),
    ([(1, 1), (2, 2), (3, 1), (4, 3), (5, 2), (6, 1)], 6, 5),
    ([(1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (7, 3)], 6, 8),
    ([(1, 1), (2, 1), (4, 2), (5, 3), (6, 1), (7, 2)], 6, 6),
    ([(2, 1), (3, 3), (4, 1), (5, 1), (6, 2), (7, 2)], 6, 3),
];

/// 8-point Walsh-Hadamard transform `H_8`.
#[inline(always)]
pub fn wht8<F: FieldExt2>(mut a: [F; 8]) -> [F; 8] {
    for step in [1usize, 2, 4] {
        for i in (0..8).step_by(2 * step) {
            for j in i..(i + step) {
                let u = a[j];
                let v = a[j + step];
                a[j] = u.add(v);
                a[j + step] = u.sub(v);
            }
        }
    }
    a
}

/// 16-point Walsh-Hadamard transform `H_16` (used for `O(1)` sign resolution).
#[inline(always)]
pub fn wht16<F: FieldExt2>(mut a: [F; 16]) -> [F; 16] {
    for step in [1usize, 2, 4, 8] {
        for i in (0..16).step_by(2 * step) {
            for j in i..(i + step) {
                let u = a[j];
                let v = a[j + step];
                a[j] = u.add(v);
                a[j + step] = u.sub(v);
            }
        }
    }
    a
}

/// Exact integer inversion operator `S_0 = P_G H_8` (`S_0^2 = 8 I_8`).
#[inline(always)]
pub fn apply_s0<F: FieldExt2>(u: &[F; 8]) -> [F; 8] {
    let hu = wht8(*u);
    let mut su = [F::ZERO; 8];
    for i in 0..8 {
        su[i] = hu[PERM_G[i]];
    }
    su
}

/// Apply diagonal translation phase twist `T_b` (`b in 0..8`).
#[inline(always)]
pub fn apply_phase_twist<F: FieldExt2>(u: &[F; 8], b: usize) -> [F; 8] {
    let ph = &PHASE_TABLE[b & 7];
    let mut out = [F::ZERO; 8];
    for a in 0..8 {
        out[a] = u[a].mul_phase(ph[a]);
    }
    out
}

/// Apply a coordinate permutation `perm` (`out[i] = u[perm[i]]`).
#[inline(always)]
pub fn apply_perm8<F: FieldExt2>(u: &[F; 8], perm: &[usize; 8]) -> [F; 8] {
    let mut out = [F::ZERO; 8];
    for i in 0..8 {
        out[i] = u[perm[i]];
    }
    out
}

/// Non-panicking projective normalization of a `P^7` point (returns `None` on zero vector).
#[inline]
pub fn norm_p8_checked<F: FieldExt2>(pt: [F; 8]) -> Option<[F; 8]> {
    let lead = (0..8).find(|&i| !pt[i].is_zero())?;
    if pt[lead] == F::ONE {
        return Some(pt);
    }
    let inv_l = pt[lead].inv();
    let mut out = [F::ZERO; 8];
    for i in lead..8 {
        out[i] = pt[i].mul(inv_l);
    }
    out[lead] = F::ONE;
    Some(out)
}

/// Projective normalization of a `P^7` point (first nonzero coordinate scaled to `1`).
#[inline]
pub fn norm_p8<F: FieldExt2>(pt: [F; 8]) -> [F; 8] {
    norm_p8_checked(pt).expect("Zero P^7 point")
}

/// Exact projective equality in `P^7` without inversions.
pub fn proj_eq8<F: FieldExt2>(a: &[F; 8], b: &[F; 8]) -> bool {
    let mut lead = None;
    for i in 0..8 {
        if !a[i].is_zero() || !b[i].is_zero() {
            if a[i].is_zero() || b[i].is_zero() {
                return false;
            }
            lead = Some(i);
            break;
        }
    }
    let Some(l) = lead else { return true };
    for i in (l + 1)..8 {
        if a[i].mul(b[l]) != b[i].mul(a[l]) {
            return false;
        }
    }
    true
}

/// Evaluate `[P_0(u), P_1(u), P_2(u)]` at `u in P^7(F)`.
pub fn eval_p012<F: FieldExt2>(u: &[F; 8]) -> [F; 3] {
    let mut pows = [[F::ONE; 6]; 8];
    for k in 0..8 {
        pows[k][1] = u[k];
        pows[k][2] = u[k].sqr();
        pows[k][3] = pows[k][2].mul(u[k]);
        pows[k][4] = pows[k][2].sqr();
        pows[k][5] = pows[k][4].mul(u[k]);
    }
    let eval_t = |terms: &[([(usize, usize); 6], i8, usize); 49]| -> F {
        let mut tot = F::ZERO;
        for &(pairs, c, _) in terms.iter() {
            let mut prod = pows[pairs[0].0][pairs[0].1];
            for k in 1..6 {
                if pairs[k].1 > 0 {
                    prod = prod.mul(pows[pairs[k].0][pairs[k].1]);
                }
            }
            tot = tot.add(prod.mul_small_h7(c));
        }
        tot
    };
    [eval_t(&P0_TERMS), eval_t(&P1_TERMS), eval_t(&P2_TERMS)]
}

/// Evaluate the four codimension-4 defining equations `[F_1(u), F_2(u), F_3(u), F_4(u)]`:
/// `F_1 = P_0 - P_1`, `F_2 = P_1 - P_2`, `F_3 = F_1(S_0 u)`, `F_4 = F_2(S_0 u)`.
pub fn eval_f1234<F: FieldExt2>(u: &[F; 8]) -> [F; 4] {
    let v = eval_p012(u);
    let su = apply_s0(u);
    let w = eval_p012(&su);
    [v[0].sub(v[1]), v[1].sub(v[2]), w[0].sub(w[1]), w[1].sub(w[2])]
}

/// Fast 4-equation `H_7`-membership test: `F_1 = F_2 = F_3 = F_4 = 0`.
pub fn check_4eq<F: FieldExt2>(u: &[F; 8]) -> bool {
    let v = eval_p012(u);
    if v[0] != v[1] || v[1] != v[2] {
        return false;
    }
    let su = apply_s0(u);
    let w = eval_p012(&su);
    w[0] == w[1] && w[1] == w[2]
}

/// Full 10-equation `H_7`-membership test (`I, S_0, S_0 T_1, S_0 T_alpha, S_0 T_{alpha^2}`),
/// eliminating all 7 extraneous Galois 3-planes `Pi_gal^{(k)}`.
pub fn check_full10<F: FieldExt2>(u: &[F; 8]) -> bool {
    if !check_4eq(u) {
        return false;
    }
    for b_idx in [1usize, 2, 4] {
        let tu = apply_phase_twist(u, b_idx);
        let stu = apply_s0(&tu);
        let w = eval_p012(&stu);
        if w[0] != w[1] || w[1] != w[2] {
            return false;
        }
    }
    true
}

/// Evaluate all 36 even genus-3 theta-null squares `theta[eps/2; eps'/2](0, tau)^2`
/// via the Riemann duplication identity `sum_c (-1)^{c . eps'} u_c u_{c xor eps}`.
pub fn eval_36_even_theta_sq<F: FieldExt2>(u: &[F; 8]) -> [F; 36] {
    let mut out = [F::ZERO; 36];
    let mut idx = 0usize;
    for eps in 0..8usize {
        let mut prod = [F::ZERO; 8];
        for c in 0..8usize {
            prod[c] = u[c].mul(u[c ^ eps]);
        }
        let h = wht8(prod);
        for eps_p in 0..8usize {
            if ((eps & eps_p).count_ones() & 1) == 0 {
                out[idx] = h[eps_p];
                idx += 1;
            }
        }
    }
    debug_assert_eq!(idx, 36);
    out
}

/// Count vanishing even theta-nulls (`0` on smooth plane quartics, `9` on `E^3`).
pub fn count_vanishing_even_thetas<F: FieldExt2>(u: &[F; 8]) -> usize {
    eval_36_even_theta_sq(u).iter().filter(|x| x.is_zero()).count()
}

/// Rational cubic curve `gamma(t) = [1, t, t^2, t, t^2, t^3, t^2, t]` parametrizing the
/// split Humbert diagonal `{E^3} subset H_7` over every field.
pub fn gamma_curve<F: FieldExt2>(t: F) -> [F; 8] {
    let t2 = t.sqr();
    let t3 = t2.mul(t);
    [F::ONE, t, t2, t, t2, t3, t2, t]
}

/// Deterministic superspecial seed `gamma(t_{sqrt(-7)})` for `p == 27 (mod 28)` given
/// `r_seed = (3 - sqrt(7))/2 in F_p`, exiting to a smooth plane quartic in 2 steps (`b = 2, 3`).
pub fn superspecial_smooth_seed_from_rseed<S: PrimeSpec<N>, const N: usize>(
    r_seed: FpMont<S, N>,
) -> [Fp2Mont<S, N>; 8] {
    let t = Fp2Mont::new(r_seed, r_seed);
    let u0 = gamma_curve(t);
    debug_assert!(check_4eq(&u0));
    let u1 = step_h7(&u0, 2, true).expect("step-0 exit from E_{sqrt(-7)}^3");
    step_h7(&u1, 3, true).expect("step-1 exit to smooth plane quartic")
}

/// Exact `O(1)` WHT-16 sign-resolution `(2,2,2)`-isogeny step `tau -> (tau + B_b)/2` (`b in 0..8`).
///
/// Modding out the 8-element linear sign group `T_2 subset G_{H_7}` fixes `s_0=s_1=s_2=s_4=+1`,
/// leaving 16 sign masks on `(u'_3, u'_5, u'_6, u'_7)` evaluated simultaneously via two 16-point
/// Walsh-Hadamard transforms with zero extra multiplications.
fn step_h7_impl<F: FieldExt2>(
    u: &[F; 8],
    b: usize,
    full_filter: bool,
    skip_full10_if_unique: bool,
) -> Option<[F; 8]> {
    let u_til = apply_phase_twist(u, b);
    let hu = wht8(u_til);
    let mut hu_sq = [F::ZERO; 8];
    for a in 0..8 {
        hu_sq[a] = hu[a].sqr();
    }
    let u_next_sq = wht8(hu_sq);
    let r = F::batch_sqrt_p7(&u_next_sq)?;

    let mut pows = [[F::ONE; 6]; 8];
    for k in 0..8 {
        pows[k][1] = r[k];
        pows[k][2] = r[k].sqr();
        pows[k][3] = pows[k][2].mul(r[k]);
        pows[k][4] = pows[k][2].sqr();
        pows[k][5] = pows[k][4].mul(r[k]);
    }

    let mut a0 = [F::ZERO; 16];
    let mut a1 = [F::ZERO; 16];
    let mut a2 = [F::ZERO; 16];
    for &(pairs, c, mask) in P0_TERMS.iter() {
        let mut prod = pows[pairs[0].0][pairs[0].1];
        for k in 1..6 {
            if pairs[k].1 > 0 {
                prod = prod.mul(pows[pairs[k].0][pairs[k].1]);
            }
        }
        a0[mask] = a0[mask].add(prod.mul_small_h7(c));
    }
    for &(pairs, c, mask) in P1_TERMS.iter() {
        let mut prod = pows[pairs[0].0][pairs[0].1];
        for k in 1..6 {
            if pairs[k].1 > 0 {
                prod = prod.mul(pows[pairs[k].0][pairs[k].1]);
            }
        }
        a1[mask] = a1[mask].add(prod.mul_small_h7(c));
    }
    for &(pairs, c, mask) in P2_TERMS.iter() {
        let mut prod = pows[pairs[0].0][pairs[0].1];
        for k in 1..6 {
            if pairs[k].1 > 0 {
                prod = prod.mul(pows[pairs[k].0][pairs[k].1]);
            }
        }
        a2[mask] = a2[mask].add(prod.mul_small_h7(c));
    }

    let mut d01 = [F::ZERO; 16];
    let mut d12 = [F::ZERO; 16];
    for k in 0..16 {
        d01[k] = a0[k].sub(a1[k]);
        d12[k] = a1[k].sub(a2[k]);
    }
    let v01 = wht16(d01);
    let v12 = wht16(d12);

    let mut hits = [0usize; 16];
    let mut n_hits = 0usize;
    for s in 0..16usize {
        if v01[s].is_zero() && v12[s].is_zero() {
            hits[n_hits] = s;
            n_hits += 1;
        }
    }
    for &s in &hits[..n_hits] {
        let mut cand = r;
        if (s & 1) != 0 {
            cand[3] = cand[3].neg();
        }
        if (s & 2) != 0 {
            cand[5] = cand[5].neg();
        }
        if (s & 4) != 0 {
            cand[6] = cand[6].neg();
        }
        if (s & 8) != 0 {
            cand[7] = cand[7].neg();
        }
        if !full_filter || (skip_full10_if_unique && n_hits == 1) || check_full10(&cand) {
            return Some(cand);
        }
    }
    None
}

pub fn step_h7<F: FieldExt2>(u: &[F; 8], b: usize, full_filter: bool) -> Option<[F; 8]> {
    step_h7_impl(u, b, full_filter, false)
}

/// Dual backtracking `(2,2,2)`-isogeny step `L_infinity` (`tau -> 2*tau`) via `S_0 o step(0) o S_0`.
pub fn step_h7_dual<F: FieldExt2>(u: &[F; 8], full_filter: bool) -> Option<[F; 8]> {
    let su = apply_s0(u);
    let nxt = step_h7(&su, 0, full_filter)?;
    Some(norm_p8(apply_s0(&nxt)))
}

/// All 9 outgoing `(2,2,2)`-isogeny steps on `H_7` (`b9 in 0..8` via `step_h7(u, b9)`,
/// `b9 == 8` via `step_h7(S_0(u), 0)`), matching Track U/Z3's `step_h7_first9_o7i` bit-for-bit.
/// On smooth points with a unique `P_0=P_1=P_2` WHT-16 sign root, skips redundant `check_full10`.
pub fn step_h7_first9<F: FieldExt2>(u: &[F; 8], b9: usize) -> Option<[F; 8]> {
    if b9 < 8 {
        step_h7_impl(u, b9, true, true).map(norm_p8)
    } else if b9 == 8 {
        let su = apply_s0(u);
        step_h7_impl(&su, 0, true, true).map(norm_p8)
    } else {
        None
    }
}

/// Push a `P^7` point `v_p` through `step_h7_first9(u_cur, b9) -> u_next` given pre-inverted `inv_unext`.
#[inline]
pub fn step_h7_push_fast<F: FieldExt2>(
    v_p: &[F; 8],
    b9: usize,
    inv_unext: &[F; 8],
) -> Option<[F; 8]> {
    let (base, b) = if b9 == 8 {
        (apply_s0(v_p), 0usize)
    } else {
        (*v_p, b9)
    };
    let twisted = apply_phase_twist(&base, b);
    let h1 = wht8(twisted);
    let mut sq = [F::ZERO; 8];
    for a in 0..8 {
        sq[a] = h1[a].sqr();
    }
    let yp = wht8(sq);
    let mut out = [F::ZERO; 8];
    for a in 0..8 {
        out[a] = yp[a].mul(inv_unext[a]);
    }
    norm_p8_checked(out)
}

// Homogeneous degree two. Keep zero rejection at each step.
#[inline]
pub(crate) fn step_h7_push_raw_checked<F: FieldExt2>(
    v_p: &[F; 8],
    b9: usize,
    inv_unext: &[F; 8],
) -> Option<[F; 8]> {
    let (base, b) = if b9 == 8 {
        (apply_s0(v_p), 0usize)
    } else {
        (*v_p, b9)
    };
    let twisted = apply_phase_twist(&base, b);
    let h1 = wht8(twisted);
    let mut sq = [F::ZERO; 8];
    for a in 0..8 {
        sq[a] = h1[a].sqr();
    }
    let yp = wht8(sq);
    let mut out = [F::ZERO; 8];
    for a in 0..8 {
        out[a] = yp[a].mul(inv_unext[a]);
    }
    out.iter().any(|x| !x.is_zero()).then_some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{
        Fp2P130Walk, Fp2P83, Fp2P88Walk, P130_RSEED_MONT, P83_RSEED_MONT, P88_RSEED_MONT,
    };

    #[test]
    fn test_p012_symmetries_s0_and_gamma_curve() {
        // Test C_7-invariance of P_0, C_3-cycling P_0 -> P_1 -> P_2, and S_0^2 = 8 I_8
        let mut u = [Fp2P83::ZERO; 8];
        for i in 0..8 {
            u[i] = Fp2P83::from_u64_pair((i as u64) * 3 + 2, (i as u64) * 5 + 1);
        }
        let p_u = eval_p012(&u);
        let u_alpha = apply_perm8(&u, &PERM_ALPHA);
        assert_eq!(eval_p012(&u_alpha)[0], p_u[0], "P_0 must be C_7-invariant");

        let u_gal = apply_perm8(&u, &PERM_GAL);
        let p_gal = eval_p012(&u_gal);
        assert_eq!(p_gal[0], p_u[1]);
        assert_eq!(p_gal[1], p_u[2]);
        assert_eq!(p_gal[2], p_u[0]);

        let s2u = apply_s0(&apply_s0(&u));
        for i in 0..8 {
            assert_eq!(s2u[i], u[i].mul_i64(8), "S_0^2 must equal 8 I_8");
        }

        // Humbert diagonal gamma(t) lies on H_7 and has 9 vanishing even theta-nulls
        let t = Fp2P83::new(P83_RSEED_MONT, P83_RSEED_MONT);
        let g = gamma_curve(t);
        assert!(check_full10(&g));
        assert_eq!(count_vanishing_even_thetas(&g), 9);

        // Smooth plane quartic exit after 2 steps
        let u_smooth = superspecial_smooth_seed_from_rseed(P83_RSEED_MONT);
        assert!(check_full10(&u_smooth));
        assert_eq!(count_vanishing_even_thetas(&u_smooth), 0);

        // Dual backtracking involution L_inf o L_b: 2 * ((tau + B_b)/2) = tau + B_b = T_b(tau).
        // Verify BOTH the Sp_6(Z)-invariant theta_e^8 vertex digest AND exact projective match
        // to T_b(u_smooth) up to XOR shift c in S_0 T_2 S_0 and linear sign l in T_2!
        let inv_sorted_th8 = |u: &[Fp2P83; 8]| -> Vec<Fp2P83> {
            let th2 = eval_36_even_theta_sq(u);
            let mut th8: Vec<Fp2P83> = th2.iter().map(|x| x.sqr().sqr()).collect();
            let sum = th8.iter().copied().fold(Fp2P83::ZERO, |a, b| a.add(b));
            let inv_s = sum.inv();
            for x in th8.iter_mut() {
                *x = x.mul(inv_s);
            }
            th8.sort_by(|a, b| a.cmp_canonical(*b));
            th8
        };
        let dig_smooth = inv_sorted_th8(&u_smooth);
        for b in 0..8 {
            let u1 = step_h7(&u_smooth, b, false).expect("step b");
            assert!(check_full10(&u1));
            let u_back = step_h7_dual(&u1, false).expect("dual step");
            assert!(check_full10(&u_back));
            assert_eq!(
                inv_sorted_th8(&u_back),
                dig_smooth,
                "dual backtracking theta_e^8 digest mismatch for b={b}"
            );
            let target = apply_phase_twist(&u_smooth, b);
            let mut matched = false;
            'search: for c_xor in 0..8usize {
                for l_lin in 0..8usize {
                    let mut cand = [Fp2P83::ZERO; 8];
                    for a in 0..8usize {
                        let v = u_back[a ^ c_xor];
                        cand[a] = if ((a & l_lin).count_ones() & 1) != 0 { v.neg() } else { v };
                    }
                    if proj_eq8(&cand, &target) {
                        matched = true;
                        break 'search;
                    }
                }
            }
            assert!(matched, "dual backtracking projective T_b match failed for b={b}");
        }
    }

    #[test]
    fn test_golden_vectors_p88_and_p130_bit_exact() {
        // Track F golden vector 1: p88 (88-bit Grover-128, 86 steps = 258 bits)
        let mut u88: [Fp2P88Walk; 8] = superspecial_smooth_seed_from_rseed(P88_RSEED_MONT);
        assert_eq!(count_vanishing_even_thetas(&u88), 0);
        for i in 0..86usize {
            u88 = step_h7(&u88, (i * 5 + 3) & 7, false).expect("p88 step");
        }
        assert!(check_full10(&u88));
        assert_eq!(u88[1].re.to_std(), [0x592d_df53_60b5_887d, 0x0000_0000_002d_aa8a]);
        assert_eq!(u88[1].im.to_std(), [0x564c_af77_d7fe_6b02, 0x0000_0000_0055_f0c8]);

        // Track F golden vector 2: p130 (130-bit Tani-128, 128 steps = 384 bits)
        let mut u130: [Fp2P130Walk; 8] = superspecial_smooth_seed_from_rseed(P130_RSEED_MONT);
        assert_eq!(count_vanishing_even_thetas(&u130), 0);
        for i in 0..128usize {
            u130 = step_h7(&u130, (i * 5 + 3) & 7, false).expect("p130 step");
        }
        assert!(check_full10(&u130));
        assert_eq!(
            u130[1].re.to_std(),
            [0x143d_e86e_f127_209c, 0x24d5_0928_bb1b_de83, 0x0000_0000_0000_0000]
        );
        assert_eq!(
            u130[1].im.to_std(),
            [0x729e_9277_6cf2_3301, 0xb27c_4bb2_b05d_3752, 0x0000_0000_0000_0001]
        );
    }
}
