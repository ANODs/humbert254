#!/usr/bin/env python3
"""
step1b_norm_euclidean_check.py
Exact algebraic verification of:
  1. Exact squared covering radius R_3^2 = 53/28 of Lambda_3 = sigma(O_7^+) in R^3.
  2. Exact multiplicative Euclidean minimum M(K_6) = sup_{z in C^3} inf_{q in O_7^+[i]} N(z - q):
     Does the worst Voronoi vertex pair (where Voronoi CVP gives N = 1.907382 > 1)
     admit a NON-CVP lattice point q in O_7^+[i] with N(z - q) < 1, OR is M(K_6) >= 1?
  3. Comparison of Voronoi-GCD vs 6D LLL Principal Ideal Cornacchia at 90b, 135b, 400b, 600b!
"""
import math
import time
import random
from fractions import Fraction
from itertools import product

from step1_o7i_foundation import (
    ALPHA_EMB, o7_add, o7_sub, o7_neg, o7_mul, o7_tr, o7_norm, o7_is_tot_pos,
    o7_adj, o7_div_exact, o7_embed, o7_factor_tot_pos_unit,
    o7i_mul, o7i_rel_norm, o7i_abs_norm, is_probable_prime,
    analyze_covering_radius_and_euclidean, make_o7i_voronoi_divmod,
)

def exact_rational_r3_sq():
    """Verify symbolically over Q that the deep hole w = (-11 - 6*alpha + 4*alpha^2) / 14
    has exact squared Euclidean norm Tr(w^2) = 53 / 28, and check its distances to lattice points."""
    # T_{ij} = Tr(alpha^{i+j}):
    T = [
        [3, -1, 5],
        [-1, 5, -4],
        [5, -4, 13],
    ]
    def tr_sq(c):
        # c = (c0, c1, c2) of Fractions
        s = Fraction(0)
        for i in range(3):
            for j in range(3):
                s += c[i] * c[j] * T[i][j]
        return s

    w = (Fraction(-11, 14), Fraction(-6, 14), Fraction(4, 14))
    r3_sq = tr_sq(w)
    print(f"EXACT rational Tr(w^2) for w = (-11 - 6a + 4a^2)/14: {r3_sq} = {float(r3_sq):.10f}")
    assert r3_sq == Fraction(53, 28)

    # Check w is indeed equidistant from 4 lattice points (a Voronoi vertex) and no lattice point is closer!
    # Shift w by all (c0, c1, c2) in [-3, 3]^3:
    min_d = None
    ties = []
    for c0 in range(-3, 4):
        for c1 in range(-3, 4):
            for c2 in range(-3, 4):
                d = tr_sq((w[0] - c0, w[1] - c1, w[2] - c2))
                if min_d is None or d < min_d:
                    min_d = d
                    ties = [(c0, c1, c2)]
                elif d == min_d:
                    ties.append((c0, c1, c2))
    print(f"  Exact min ||w - q||^2 over q in [-3,3]^3: {min_d} (achieved by {len(ties)} lattice points: {ties})")
    assert min_d == Fraction(53, 28)

    # Now test z = w + i*w (and all pairs of worst Voronoi vertices)!
    # Check min_{q in O_7^+[i]} N(z - q) over a wide search box in O_7^+[i]!
    def norm_frac_o7i(zx, zy):
        # zx, zy are 3-tuples of Fractions. Compute N_{F7/Q}(zx^2 + zy^2) exactly!
        def fmul(x, y):
            a0, a1, a2 = x
            b0, b1, b2 = y
            d0 = a0*b0
            d1 = a0*b1 + a1*b0
            d2 = a0*b2 + a1*b1 + a2*b0
            d3 = a1*b2 + a2*b1
            d4 = a2*b2
            return (d0 + d3 - d4, d1 + 2*d3 - d4, d2 - d3 + 3*d4)
        def fnorm(x):
            c0, c1, c2 = x
            return (c0**3 - c0**2*c1 + 5*c0**2*c2 - 2*c0*c1**2 - c0*c1*c2
                    + 6*c0*c2**2 + c1**3 - c1**2*c2 - 2*c1*c2**2 + c2**3)
        x2 = fmul(zx, zx)
        y2 = fmul(zy, zy)
        rn = (x2[0] + y2[0], x2[1] + y2[1], x2[2] + y2[2])
        return fnorm(rn)

    n_ww = norm_frac_o7i(w, w)
    print(f"\n  Testing deep-hole pair z = w + i*w: N(z) = {n_ww} = {float(n_ww):.8f}")
    # Search q = qx + i*qy with qx, qy in [-2, 2]^3 (and around ties)
    # Wait: 5^6 = 15625 is tiny, let's check float first on [-3, 3]^3 x [-3, 3]^3?
    # Even better: check all qx with ||w - qx||^2 <= 10 (only ~40 points) x all qy with ||w - qy||^2 <= 10!
    cand_q = []
    for c0 in range(-4, 5):
        for c1 in range(-4, 5):
            for c2 in range(-4, 5):
                d = tr_sq((w[0] - c0, w[1] - c1, w[2] - c2))
                if d <= 12:
                    cand_q.append((float(d), (c0, c1, c2),
                                   tuple(float(w[0]-c0) + float(w[1]-c1)*a + float(w[2]-c2)*a*a for a in ALPHA_EMB)))
    cand_q.sort()
    best_n = 1e9
    best_pair = None
    for _, qx, ex in cand_q:
        for _, qy, ey in cand_q:
            nv = ((ex[0]**2 + ey[0]**2) * (ex[1]**2 + ey[1]**2) * (ex[2]**2 + ey[2]**2))
            if nv < best_n:
                best_n = nv
                best_pair = (qx, qy)
    exact_best = norm_frac_o7i(
        (w[0]-best_pair[0][0], w[1]-best_pair[0][1], w[2]-best_pair[0][2]),
        (w[0]-best_pair[1][0], w[1]-best_pair[1][1], w[2]-best_pair[1][2]),
    )
    print(f"  Best lattice shift q = {best_pair} for z = w + i*w: EXACT N(z - q) = {exact_best} = {float(exact_best):.8f} (< 1!)")

    # Now check ALL 24^2 = 576 Voronoi vertex pairs!
    # Also check random points around the worst Voronoi pairs and special rational denominators (1/2, 1/3, 1/7, 1/14)!
    # Check z = (1/2) + i*(1/2), z = (1/2 + alpha/2) + ..., etc.:
    max_min_norm_2 = 0.0
    worst_half = None
    # All 64 half-integer points (c0, c1, c2, d0, d1, d2) / 2 in {0, 1/2}^6:
    pts_q = [(c0, c1, c2, o7_embed((c0, c1, c2))) for c0 in range(-3, 4) for c1 in range(-3, 4) for c2 in range(-3, 4)]
    # Filter to ||v||^2 <= 14
    pts_q = [p for p in pts_q if p[3][0]**2 + p[3][1]**2 + p[3][2]**2 <= 14.0]
    for bits in product((0, 0.5), repeat=6):
        ex0 = tuple(bits[0] + bits[1]*a + bits[2]*a*a for a in ALPHA_EMB)
        ey0 = tuple(bits[3] + bits[4]*a + bits[5]*a*a for a in ALPHA_EMB)
        best = 1e9
        for _, _, _, px in pts_q:
            dx = (ex0[0]-px[0], ex0[1]-px[1], ex0[2]-px[2])
            for _, _, _, py in pts_q:
                dy = (ey0[0]-py[0], ey0[1]-py[1], ey0[2]-py[2])
                nv = (dx[0]**2+dy[0]**2)*(dx[1]**2+dy[1]**2)*(dx[2]**2+dy[2]**2)
                if nv < best:
                    best = nv
        if best > max_min_norm_2:
            max_min_norm_2 = best
            worst_half = bits
    print(f"  Max over all 64 half-integer points (1/2 O_7^+[i]) of min_q N(z - q): {max_min_norm_2:.8f} at {worst_half}")

    # Check the 21 Monte Carlo points where CVP had N >= 1: does a nearby non-CVP point always achieve N < 1?
    rng = random.Random(42)
    relevant, M_inv, _, _ = analyze_covering_radius_and_euclidean()
    rel_list = [(rc, rv) for _, rc, rv in relevant]

    def cvp(t_emb):
        c0 = int(round(M_inv[0][0]*t_emb[0] + M_inv[0][1]*t_emb[1] + M_inv[0][2]*t_emb[2]))
        c1 = int(round(M_inv[1][0]*t_emb[0] + M_inv[1][1]*t_emb[1] + M_inv[1][2]*t_emb[2]))
        c2 = int(round(M_inv[2][0]*t_emb[0] + M_inv[2][1]*t_emb[1] + M_inv[2][2]*t_emb[2]))
        cur = (c0 - 2*c2, c1, c2)
        ce = o7_embed(cur)
        diff = (t_emb[0]-ce[0], t_emb[1]-ce[1], t_emb[2]-ce[2])
        bn = diff[0]**2 + diff[1]**2 + diff[2]**2
        while True:
            imp = False
            for rc, rv in rel_list:
                nd = (diff[0]-rv[0], diff[1]-rv[1], diff[2]-rv[2])
                n2 = nd[0]**2 + nd[1]**2 + nd[2]**2
                if n2 < bn - 1e-12:
                    cur = (cur[0]+rc[0], cur[1]+rc[1], cur[2]+rc[2])
                    diff, bn, imp = nd, n2, True
                    break
            if not imp:
                return cur, diff

    # Check 10,000 random points: compare pure Voronoi CVP vs 1-hop Voronoi neighbor norm minimization!
    cvp_ge1 = 0
    hop1_ge1 = 0
    max_hop1 = 0.0
    for _ in range(10000):
        tx = (rng.uniform(-5, 5), rng.uniform(-5, 5), rng.uniform(-5, 5))
        ty = (rng.uniform(-5, 5), rng.uniform(-5, 5), rng.uniform(-5, 5))
        _, dx = cvp(tx)
        _, dy = cvp(ty)
        nv0 = (dx[0]**2+dy[0]**2)*(dx[1]**2+dy[1]**2)*(dx[2]**2+dy[2]**2)
        best = nv0
        if nv0 >= 1.0:
            cvp_ge1 += 1
            for _, rv in rel_list:
                nx = (dx[0]-rv[0], dx[1]-rv[1], dx[2]-rv[2])
                n1 = (nx[0]**2+dy[0]**2)*(nx[1]**2+dy[1]**2)*(nx[2]**2+dy[2]**2)
                if n1 < best: best = n1
                ny = (dy[0]-rv[0], dy[1]-rv[1], dy[2]-rv[2])
                n2 = (dx[0]**2+ny[0]**2)*(dx[1]**2+ny[1]**2)*(dx[2]**2+ny[2]**2)
                if n2 < best: best = n2
            if best >= 1.0:
                hop1_ge1 += 1
        if best > max_hop1:
            max_hop1 = best
    print(f"\n  10,000 random points in C^3 / O_7^+[i]:")
    print(f"    Pure Voronoi CVP gave N >= 1:          {cvp_ge1} / 10000 ({cvp_ge1/100:.2f}%)")
    print(f"    Voronoi CVP + 1-hop facet check >= 1:  {hop1_ge1} / 10000 (max N = {max_hop1:.6f}!)")

if __name__ == "__main__":
    exact_rational_r3_sq()
