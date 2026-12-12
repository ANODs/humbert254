// Exact H_7 Genus-3 Cubic-RM Engine:
//   - Degree-10 defining equations P_0 = P_1 = P_2 & S-dual (4 codim-4 equations)
//   - Fast Montgomery batch-inversion + O(1) WHT-16 3-bit/step (2,2,2)-isogeny step
//   - Exact 8-WHT Sp_6(Z)-invariant canonical vertex digest I(u) (36 even theta_e^8)
//   - Exact bijective Bruhat decomposition of G_{H_7} = G_RM x| C_3 (order 96,768 = 3 * 32,256)

use crate::fields::{Fp2, PrimeField};
use crate::shake256::shake256_32;

pub const G_RM_ORDER: u32 = 32_256;
pub const G_H7_ORDER: u32 = 96_768;

const PERM_G: [usize; 8] = [0, 3, 5, 6, 2, 1, 7, 4];

const PERM_ALPHA_POW: [[usize; 8]; 7] = [
    [0, 1, 2, 3, 4, 5, 6, 7],
    [0, 2, 4, 6, 5, 7, 1, 3],
    [0, 4, 5, 1, 7, 3, 2, 6],
    [0, 5, 7, 2, 3, 6, 4, 1],
    [0, 7, 3, 4, 6, 1, 5, 2],
    [0, 3, 6, 5, 1, 2, 7, 4],
    [0, 6, 1, 7, 2, 4, 3, 5],
];

const PERM_GAL_POW: [[usize; 8]; 3] = [
    [0, 1, 2, 3, 4, 5, 6, 7],
    [0, 3, 4, 7, 6, 5, 2, 1],
    [0, 7, 6, 1, 2, 5, 4, 3],
];

const PHASE_TABLE: [[u8; 8]; 8] = [
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 2, 1, 2, 3, 2, 1],
    [0, 3, 1, 0, 2, 3, 3, 0],
    [0, 0, 3, 1, 0, 2, 1, 1],
    [0, 2, 2, 2, 3, 1, 1, 1],
    [0, 3, 0, 3, 1, 0, 3, 2],
    [0, 1, 3, 2, 1, 0, 0, 1],
    [0, 2, 1, 3, 3, 3, 2, 2],
];

// All 36 even genus-3 theta characteristics (e_int, epsp_int) with popcount(e & epsp) even
const EVEN_CHAR_INTS: [(usize, usize); 36] = [
    (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7),
    (1, 0), (1, 2), (1, 4), (1, 6),
    (2, 0), (2, 1), (2, 4), (2, 5),
    (3, 0), (3, 3), (3, 4), (3, 7),
    (4, 0), (4, 1), (4, 2), (4, 3),
    (5, 0), (5, 2), (5, 5), (5, 7),
    (6, 0), (6, 1), (6, 6), (6, 7),
    (7, 0), (7, 3), (7, 5), (7, 6),
];

const P0_TERMS: [([(usize, usize); 6], i8, usize); 49] = [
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

const P1_TERMS: [([(usize, usize); 6], i8, usize); 49] = [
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

const P2_TERMS: [([(usize, usize); 6], i8, usize); 49] = [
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

#[inline(always)]
pub fn wht8<F: PrimeField>(mut a: [Fp2<F>; 8]) -> [Fp2<F>; 8] {
    for &step in &[1usize, 2, 4] {
        let mut i = 0;
        while i < 8 {
            for j in i..(i + step) {
                let u = a[j];
                let v = a[j + step];
                a[j] = u.add(v);
                a[j + step] = u.sub(v);
            }
            i += 2 * step;
        }
    }
    a
}

#[inline(always)]
pub fn wht16<F: PrimeField>(mut a: [Fp2<F>; 16]) -> [Fp2<F>; 16] {
    for &step in &[1usize, 2, 4, 8] {
        let mut i = 0;
        while i < 16 {
            for j in i..(i + step) {
                let u = a[j];
                let v = a[j + step];
                a[j] = u.add(v);
                a[j + step] = u.sub(v);
            }
            i += 2 * step;
        }
    }
    a
}

#[inline(always)]
pub fn apply_s<F: PrimeField>(u: &[Fp2<F>; 8]) -> [Fp2<F>; 8] {
    let hu = wht8(*u);
    let mut out = [Fp2::<F>::ZERO; 8];
    for i in 0..8 {
        out[i] = hu[PERM_G[i]];
    }
    out
}

#[inline(always)]
pub fn apply_t64<F: PrimeField>(u: &[Fp2<F>; 8], b6: usize) -> [Fp2<F>; 8] {
    let ph_lo = &PHASE_TABLE[b6 & 7];
    let ph_hi = &PHASE_TABLE[(b6 >> 3) & 7];
    let mut out = [Fp2::<F>::ZERO; 8];
    for a in 0..8 {
        out[a] = u[a].mul_phase((ph_lo[a] + 2 * ph_hi[a]) & 3);
    }
    out
}

#[inline(always)]
pub fn apply_g_h7<F: PrimeField>(u: &[Fp2<F>; 8], g_id: u32) -> [Fp2<F>; 8] {
    debug_assert!(g_id < G_H7_ORDER);
    let gal_idx = (g_id / G_RM_ORDER) as usize;
    let rm_id = (g_id % G_RM_ORDER) as usize;

    let mut v = *u;
    if gal_idx != 0 {
        let pg = &PERM_GAL_POW[gal_idx];
        let mut tmp = [Fp2::<F>::ZERO; 8];
        for i in 0..8 { tmp[i] = v[pg[i]]; }
        v = tmp;
    }

    if rm_id < 28_672 {
        let r = rm_id >> 12;
        let b2 = (rm_id >> 6) & 63;
        let b1 = rm_id & 63;
        if r != 0 {
            let pa = &PERM_ALPHA_POW[r];
            let mut tmp = [Fp2::<F>::ZERO; 8];
            for i in 0..8 { tmp[i] = v[pa[i]]; }
            v = tmp;
        }
        v = apply_t64(&v, b2);
        v = apply_s(&v);
        apply_t64(&v, b1)
    } else {
        let k = rm_id - 28_672;
        let r = k >> 9;
        let b1 = (k >> 3) & 63;
        let d = k & 7;
        if r != 0 {
            let pa = &PERM_ALPHA_POW[r];
            let mut tmp = [Fp2::<F>::ZERO; 8];
            for i in 0..8 { tmp[i] = v[pa[i]]; }
            v = tmp;
        }
        v = apply_t64(&v, b1);
        v = apply_s(&v);
        v = apply_t64(&v, d << 3);
        apply_s(&v)
    }
}

pub fn proj_norm<F: PrimeField>(u: &[Fp2<F>; 8]) -> Option<[Fp2<F>; 8]> {
    let mut lead = 0usize;
    while lead < 8 && u[lead].is_zero() {
        lead += 1;
    }
    if lead == 8 {
        return None;
    }
    let inv_l = u[lead].inv()?;
    let mut out = [Fp2::<F>::ZERO; 8];
    for i in 0..8 {
        out[i] = u[i].mul(inv_l);
    }
    Some(out)
}

pub fn eval_p012<F: PrimeField>(u: &[Fp2<F>; 8]) -> (Fp2<F>, Fp2<F>, Fp2<F>) {
    let mut pows = [[Fp2::<F>::ONE; 6]; 8];
    for k in 0..8 {
        pows[k][1] = u[k];
        pows[k][2] = u[k].sqr();
        pows[k][3] = pows[k][2].mul(u[k]);
        pows[k][4] = pows[k][2].sqr();
        pows[k][5] = pows[k][4].mul(u[k]);
    }
    let eval_t = |terms: &[([(usize, usize); 6], i8, usize); 49]| -> Fp2<F> {
        let mut tot = Fp2::<F>::ZERO;
        for &(pairs, c, _) in terms.iter() {
            let mut prod = pows[pairs[0].0][pairs[0].1];
            for k in 1..6 {
                if pairs[k].1 > 0 {
                    prod = prod.mul(pows[pairs[k].0][pairs[k].1]);
                }
            }
            tot = tot.add(prod.mul_small_coeff(c));
        }
        tot
    };
    (eval_t(&P0_TERMS), eval_t(&P1_TERMS), eval_t(&P2_TERMS))
}

pub fn check_4eq<F: PrimeField>(u: &[Fp2<F>; 8]) -> bool {
    if u.iter().all(|x| x.is_zero()) {
        return false;
    }
    let (v0, v1, v2) = eval_p012(u);
    if v0 != v1 || v1 != v2 {
        return false;
    }
    let su = apply_s(u);
    let (w0, w1, w2) = eval_p012(&su);
    w0 == w1 && w1 == w2
}

#[inline(never)]
pub fn step_h7<F: PrimeField>(u: &[Fp2<F>; 8], b: usize, full_filter: bool) -> Option<[Fp2<F>; 8]> {
    let mut u_til = [Fp2::<F>::ZERO; 8];
    let ph = &PHASE_TABLE[b];
    for a in 0..8 {
        u_til[a] = u[a].mul_phase(ph[a]);
    }
    let hu = wht8(u_til);
    let mut hu_sq = [Fp2::<F>::ZERO; 8];
    for a in 0..8 {
        hu_sq[a] = hu[a].sqr();
    }
    let u_next_sq = wht8(hu_sq);

    let mut lead = 0usize;
    while lead < 8 && u_next_sq[lead].is_zero() {
        lead += 1;
    }
    if lead == 8 {
        return None;
    }
    let inv_l = u_next_sq[lead].inv()?;
    let mut r = [Fp2::<F>::ZERO; 8];
    let mut need_inv_idx = [0usize; 8];
    let mut need_inv_num = [F::ZERO; 8];
    let mut need_inv_den = [F::ZERO; 8];
    let mut n_inv = 0usize;

    for a in 0..8 {
        if a == lead {
            r[a] = Fp2::<F>::ONE;
        } else if !u_next_sq[a].is_zero() {
            let z = u_next_sq[a].mul(inv_l);
            if z.im.is_zero() {
                r[a] = z.sqrt_canon()?;
            } else {
                let nrm = z.re.sqr().add(z.im.sqr());
                let delta = nrm.sqrt_canon()?;
                let u_re = match z.re.add(delta).mul(F::INV2).sqrt_canon() {
                    Some(val) => val,
                    None => z.re.sub(delta).mul(F::INV2).sqrt_canon()?,
                };
                if u_re.is_zero() {
                    r[a] = Fp2 { re: F::ZERO, im: z.re.neg().sqrt_canon()? };
                } else {
                    r[a].re = u_re;
                    need_inv_idx[n_inv] = a;
                    need_inv_num[n_inv] = z.im;
                    need_inv_den[n_inv] = u_re.add(u_re);
                    n_inv += 1;
                }
            }
        }
    }
    if n_inv > 0 {
        let mut pref = [F::ONE; 8];
        pref[0] = need_inv_den[0];
        for k in 1..n_inv {
            pref[k] = pref[k - 1].mul(need_inv_den[k]);
        }
        let mut inv_all = pref[n_inv - 1].inv();
        for k in (1..n_inv).rev() {
            let inv_k = inv_all.mul(pref[k - 1]);
            r[need_inv_idx[k]].im = need_inv_num[k].mul(inv_k);
            inv_all = inv_all.mul(need_inv_den[k]);
        }
        r[need_inv_idx[0]].im = need_inv_num[0].mul(inv_all);
    }

    let mut pows = [[Fp2::<F>::ONE; 6]; 8];
    for k in 0..8 {
        pows[k][1] = r[k];
        pows[k][2] = r[k].sqr();
        pows[k][3] = pows[k][2].mul(r[k]);
        pows[k][4] = pows[k][2].sqr();
        pows[k][5] = pows[k][4].mul(r[k]);
    }

    let mut a0 = [Fp2::<F>::ZERO; 16];
    let mut a1 = [Fp2::<F>::ZERO; 16];
    let mut a2 = [Fp2::<F>::ZERO; 16];
    for &(pairs, c, mask) in P0_TERMS.iter() {
        let mut prod = pows[pairs[0].0][pairs[0].1];
        for k in 1..6 { if pairs[k].1 > 0 { prod = prod.mul(pows[pairs[k].0][pairs[k].1]); } }
        a0[mask] = a0[mask].add(prod.mul_small_coeff(c));
    }
    for &(pairs, c, mask) in P1_TERMS.iter() {
        let mut prod = pows[pairs[0].0][pairs[0].1];
        for k in 1..6 { if pairs[k].1 > 0 { prod = prod.mul(pows[pairs[k].0][pairs[k].1]); } }
        a1[mask] = a1[mask].add(prod.mul_small_coeff(c));
    }
    for &(pairs, c, mask) in P2_TERMS.iter() {
        let mut prod = pows[pairs[0].0][pairs[0].1];
        for k in 1..6 { if pairs[k].1 > 0 { prod = prod.mul(pows[pairs[k].0][pairs[k].1]); } }
        a2[mask] = a2[mask].add(prod.mul_small_coeff(c));
    }

    let mut d01 = [Fp2::<F>::ZERO; 16];
    let mut d12 = [Fp2::<F>::ZERO; 16];
    for k in 0..16 {
        d01[k] = a0[k].sub(a1[k]);
        d12[k] = a1[k].sub(a2[k]);
    }
    let v01 = wht16(d01);
    let v12 = wht16(d12);

    for s in 0..16usize {
        if v01[s].is_zero() && v12[s].is_zero() {
            let mut cand = r;
            if (s & 1) != 0 { cand[3] = cand[3].neg(); }
            if (s & 2) != 0 { cand[5] = cand[5].neg(); }
            if (s & 4) != 0 { cand[6] = cand[6].neg(); }
            if (s & 8) != 0 { cand[7] = cand[7].neg(); }
            if !full_filter || check_4eq(&cand) {
                return Some(cand);
            }
        }
    }
    None
}

pub fn step_h7_first9<F: PrimeField>(u: &[Fp2<F>; 8], b9: usize) -> Option<[Fp2<F>; 8]> {
    if b9 < 8 {
        step_h7(u, b9, false)
    } else if b9 == 8 {
        let su = apply_s(u);
        step_h7(&su, 0, false)
    } else {
        None
    }
}

/// Exact Sp_6(Z)-invariant (hence full G_{H_7}-invariant) 32-byte canonical vertex ID!
/// Bit-for-bit identical to Python `canonical_vertex_id(F, u)`.
pub fn canonical_vertex_id<F: PrimeField>(u: &[Fp2<F>; 8]) -> Option<[u8; 32]> {
    let mut w_rows = [[Fp2::<F>::ZERO; 8]; 8];
    for e_int in 0..8 {
        let mut prod_row = [Fp2::<F>::ZERO; 8];
        for c in 0..8 {
            prod_row[c] = u[c].mul(u[c ^ e_int]);
        }
        w_rows[e_int] = wht8(prod_row);
    }
    let mut th8 = [Fp2::<F>::ZERO; 36];
    let mut s1 = Fp2::<F>::ZERO;
    for (idx, &(e_int, epsp_int)) in EVEN_CHAR_INTS.iter().enumerate() {
        let t2 = w_rows[e_int][epsp_int];
        let t8 = t2.sqr().sqr();
        th8[idx] = t8;
        s1 = s1.add(t8);
    }
    let inv_s = if !s1.is_zero() {
        s1.inv()?
    } else {
        let mut min_nz: Option<Fp2<F>> = None;
        for &x in &th8 {
            if !x.is_zero() {
                min_nz = match min_nz {
                    None => Some(x),
                    Some(cur) => Some(if x.cmp_canon(cur) == core::cmp::Ordering::Less { x } else { cur }),
                };
            }
        }
        min_nz?.inv()?
    };
    let mut norm_th8 = [Fp2::<F>::ZERO; 36];
    for i in 0..36 {
        norm_th8[i] = th8[i].mul(inv_s);
    }
    norm_th8.sort_by(|a, b| a.cmp_canon(*b));

    let mut buf = Vec::with_capacity(7 + 36 * 2 * F::FP_BYTES);
    buf.extend_from_slice(b"H7-VID|");
    for x in &norm_th8 {
        x.write_le_bytes(&mut buf);
    }
    Some(shake256_32(&buf))
}

pub fn make_seed<F: PrimeField>() -> [Fp2<F>; 8] {
    let t = Fp2 { re: F::RSEED, im: F::RSEED };
    let t2 = t.sqr();
    let t3 = t2.mul(t);
    let u0 = [Fp2::<F>::ONE, t, t2, t, t2, t3, t2, t];
    assert!(check_4eq(&u0));
    let u1 = step_h7(&u0, 2, true).expect("seed step 1 failed");
    step_h7(&u1, 3, true).expect("seed step 2 failed")
}
