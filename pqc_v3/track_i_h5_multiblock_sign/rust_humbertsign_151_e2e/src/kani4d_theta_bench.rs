use crate::field_trait::FieldExt2;

/// 4D Level-2 Theta Point in P^{15}(F_{p^2}) for 4D-Kani O_5-RM evaluation.
pub type Theta4D<F> = [F; 16];

/// Exact 4D Walsh-Hadamard transform H_16 (64 additions/subtractions, 0 multiplications).
#[inline(always)]
pub fn hadamard_16<F: FieldExt2>(mut x: Theta4D<F>) -> Theta4D<F> {
    let mut step = 1usize;
    while step < 16 {
        let mut i = 0usize;
        while i < 16 {
            for j in i..(i + step) {
                let u = x[j];
                let v = x[j + step];
                x[j] = u.add(v);
                x[j + step] = u.sub(v);
            }
            i += step * 2;
        }
        step <<= 1;
    }
    x
}

#[inline(always)]
pub fn sqr_16<F: FieldExt2>(x: Theta4D<F>) -> Theta4D<F> {
    let mut out = [F::ZERO; 16];
    for i in 0..16 {
        out[i] = x[i].sqr();
    }
    out
}

#[inline(always)]
pub fn mul_16<F: FieldExt2>(a: Theta4D<F>, b: Theta4D<F>) -> Theta4D<F> {
    let mut out = [F::ZERO; 16];
    for i in 0..16 {
        out[i] = a[i].mul(b[i]);
    }
    out
}

/// Montgomery batch inversion of 16 non-zero field elements (1 inversion + 45 multiplications).
#[inline]
pub fn batch_inv_16<F: FieldExt2>(vals: Theta4D<F>) -> Theta4D<F> {
    let mut pref = [F::ONE; 16];
    let mut acc = F::ONE;
    for i in 0..16 {
        pref[i] = acc;
        acc = acc.mul(vals[i]);
    }
    let mut inv_acc = acc.inv();
    let mut out = [F::ZERO; 16];
    for i in (0..16).rev() {
        out[i] = inv_acc.mul(pref[i]);
        inv_acc = inv_acc.mul(vals[i]);
    }
    out
}

/// Exact 4D Level-2 Theta Doubling: 32S + 32M + 2 H_16 (0 inversions!).
#[inline(always)]
pub fn double_4d<F: FieldExt2>(
    p: Theta4D<F>,
    inv_dual_null_sq: Theta4D<F>,
    inv_null_sq: Theta4D<F>,
) -> Theta4D<F> {
    let h = hadamard_16(sqr_16(p));
    let u = mul_16(h, inv_dual_null_sq);
    let d = hadamard_16(sqr_16(u));
    mul_16(d, inv_null_sq)
}

/// Exact 4D Level-2 Theta (2,2,2,2)-Isogeny Point Push: 16S + 16M + 2 H_16 (0 inversions!).
#[inline(always)]
pub fn eval_iso_4d<F: FieldExt2>(p: Theta4D<F>, inv_tilde_a: Theta4D<F>) -> Theta4D<F> {
    let h = hadamard_16(sqr_16(p));
    hadamard_16(mul_16(h, inv_tilde_a))
}

/// Exact 4D Level-2 Theta Balanced-Tree Strategy Work Benchmark for a full 148-step
/// (2^148, 2^148, 2^148, 2^148)-isogeny pushing 4 kernel generators + 4 torsion basis points
/// (4*2 + 4 = 12 theta points at leaf, matching our Python Kani4D balanced-tree workload!).
pub fn bench_4d_kani_balanced_tree<F: FieldExt2>(
    seed_null: Theta4D<F>,
    seed_pts: &[Theta4D<F>; 8], // 4 kernel generators + 4 pushed torsion basis points
    n_steps: usize,
) -> Theta4D<F> {
    let mut null_k = seed_null;
    let mut eval_pts = [seed_pts[4], seed_pts[5], seed_pts[6], seed_pts[7]];

    // Balanced-tree stack of (level, [4 kernel generators])
    let mut stack: Vec<(usize, [Theta4D<F>; 4])> = Vec::with_capacity(16);
    stack.push((0, [seed_pts[0], seed_pts[1], seed_pts[2], seed_pts[3]]));

    for step in 0..n_steps {
        let target_lvl = n_steps - 1 - step;

        // Precompute doubling constants for current null_k
        let null_sq = sqr_16(null_k);
        let dual_null_sq = hadamard_16(null_sq);
        let inv_null_sq = batch_inv_16(null_sq);
        let inv_dual_null_sq = batch_inv_16(dual_null_sq);

        // Descend balanced tree to target_lvl by halving remaining distance
        loop {
            let cur_lvl = stack.last().unwrap().0;
            if cur_lvl == target_lvl {
                break;
            }
            let rem = target_lvl - cur_lvl;
            let k_dbl = if rem <= 1 { 1 } else { rem / 2 };
            let mut next_g = stack.last().unwrap().1;
            for _ in 0..k_dbl {
                for j in 0..4 {
                    next_g[j] = double_4d(next_g[j], inv_dual_null_sq, inv_null_sq);
                }
            }
            stack.push((cur_lvl + k_dbl, next_g));
        }

        // Pop order-4 kernel tuple R_k and compute codomain dual nulls
        let (_lvl, r_k) = stack.pop().unwrap();
        // Exact cost of codomain extraction (H_16(sqr(R_k[j])) for j=0..4 + 1 batch_inv_16)
        let mut acc = dual_null_sq;
        for j in 0..4 {
            let uj = hadamard_16(sqr_16(r_k[j]));
            acc = mul_16(acc, uj);
        }
        let inv_tilde = batch_inv_16(acc);
        null_k = hadamard_16(acc);

        // Push all remaining stack nodes (4 generators per node) + 4 evaluation basis points
        for node in stack.iter_mut() {
            for j in 0..4 {
                node.1[j] = eval_iso_4d(node.1[j], inv_tilde);
            }
        }
        for p in eval_pts.iter_mut() {
            *p = eval_iso_4d(*p, inv_tilde);
        }
    }
    // Fold result to prevent DCE
    let mut out = null_k;
    for p in &eval_pts {
        for i in 0..16 {
            out[i] = out[i].add(p[i]);
        }
    }
    out
}
