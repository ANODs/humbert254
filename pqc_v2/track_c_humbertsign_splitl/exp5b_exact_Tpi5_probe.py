#!/usr/bin/env python3
"""
exp5b_exact_Tpi5_probe.py
High-precision (50-digit mpmath) probe of the EXACT algebraic degree of T_{pi_5} (degree 5, 6-regular)
on H_5 in rational coordinates (w, Z) where:
  w = b / a^2
  Z = Delta_E(a, b) / a^5 = 27 - 45*w + 20*w^2 - w^3 * s
Also checks a 1D slice (e.g. fixed w or z1=z2) to determine the exact bidegree rapidly!
"""
import mpmath as mp
import numpy as np
from exp3_hilbert_correspondences import ws_from_z
from exp3b_test_pi5_pi11 import t_pi5_neighbors

mp.mp.dps = 50

def sample_well_scaled(n_pts=45):
    pts = []
    # Use Im(z1), Im(z2) in [0.55, 1.05] so w, Z are O(1) and well-conditioned!
    for k in range(n_pts * 2):
        if len(pts) >= n_pts:
            break
        r1 = mp.mpf(((k * 17 + 5) % 97) - 48) / 110
        i1 = mp.mpf('0.58') + mp.mpf((k * 31 + 7) % 89) / 180
        r2 = mp.mpf(((k * 43 + 11) % 101) - 50) / 110
        i2 = mp.mpf('0.62') + mp.mpf((k * 53 + 13) % 83) / 170
        z1 = mp.mpc(r1, i1)
        z2 = mp.mpc(r2, i2)
        w0, s0, a0, b0, err0 = ws_from_z(z1, z2, N=7)
        if err0 > mp.mpf('1e-30'):
            continue
        Z0 = 27 - 45*w0 + 20*w0*w0 - (w0**3)*s0
        if abs(w0) > 5 or abs(Z0) > 20 or abs(w0) < 0.05:
            continue
        nbrs = []
        ok = True
        for u1, u2 in t_pi5_neighbors(z1, z2):
            wp, sp, ap, bp, ep = ws_from_z(u1, u2, N=7)
            if ep > mp.mpf('1e-30'):
                ok = False
                break
            Zp = 27 - 45*wp + 20*wp*wp - (wp**3)*sp
            nbrs.append((wp, Zp))
        if ok:
            pts.append((w0, Z0, nbrs))
    return pts

def test_fit_highprec(pts, target_fn, deg_num, deg_den):
    mon_p = [(i, j) for d in range(deg_num + 1) for i in range(d + 1) for j in [d - i]]
    mon_q = [(i, j) for d in range(deg_den + 1) for i in range(d + 1) for j in [d - i]]
    n_cols = len(mon_p) + len(mon_q)
    if len(pts) < n_cols + 2:
        return None, n_cols
    # Solve homogeneous system on first n_cols - 1 rows (fixing last coeff = 1) using mpmath!
    # Check residual on the remaining held-out validation points!
    n_eq = n_cols - 1
    A = mp.matrix(n_eq, n_eq)
    rhs = mp.matrix(n_eq, 1)
    for row_idx in range(n_eq):
        w0, Z0, nbrs = pts[row_idx]
        y = target_fn(w0, Z0, nbrs)
        vals = [(w0**i) * (Z0**j) for i, j in mon_p] + [-y * (w0**i) * (Z0**j) for i, j in mon_q]
        for c in range(n_eq):
            A[row_idx, c] = vals[c]
        rhs[row_idx, 0] = -vals[n_eq]
    try:
        sol = mp.lu_solve(A, rhs)
    except ZeroDivisionError:
        return mp.mpf('1'), n_cols
    # Evaluate on held-out points
    max_rel_err = mp.mpf('0')
    for row_idx in range(n_eq, min(len(pts), n_eq + 5)):
        w0, Z0, nbrs = pts[row_idx]
        y = target_fn(w0, Z0, nbrs)
        num = sum(sol[k, 0] * (w0**i) * (Z0**j) for k, (i, j) in enumerate(mon_p))
        den = sum(sol[len(mon_p) + k, 0] * (w0**i) * (Z0**j) for k, (i, j) in enumerate(mon_q[:-1])) \
              + (w0**mon_q[-1][0]) * (Z0**mon_q[-1][1])
        pred = num / den
        rel = abs(pred - y) / (abs(y) + 1)
        if rel > max_rel_err:
            max_rel_err = rel
    return max_rel_err, n_cols

if __name__ == "__main__":
    print("Sampling 50 well-scaled 30+-digit points...")
    pts = sample_well_scaled(50)
    print(f"Got {len(pts)} points. Sample |w|={[round(abs(p[0]),2) for p in pts[:5]]}, |Z|={[round(abs(p[1]),2) for p in pts[:5]]}")

    # Test 1: Check if sum(w') is low-degree rational in (w, Z)
    print("\nTesting held-out relative error for sum(w') = P(w,Z)/Q(w,Z):")
    for d in range(1, 6):
        err, nc = test_fit_highprec(pts, lambda w, Z, ns: sum(r[0] for r in ns), d, d)
        if err is not None:
            print(f"  deg ({d},{d}) [cols={nc}]: held-out rel err = {mp.nstr(err, 6)}")

    # Test 2: Check on Gundlach's u = (3 - 8w)/(9 - 4w), v = Z/(9-4w)^2? Wait: same function field,
    # test if sum(1/(9-4w')) or sum(w'/(...)) has EVEN LOWER degree!
    # Also test what degree T_2 has in (w, Z) as a calibration!
    print("\nTesting held-out relative error for sum(Z'/(9-4w')^2) in (w, Z):")
    for d in range(1, 6):
        err, nc = test_fit_highprec(pts, lambda w, Z, ns: sum(r[1]/(9-4*r[0])**2 for r in ns), d, d)
        if err is not None:
            print(f"  deg ({d},{d}) [cols={nc}]: held-out rel err = {mp.nstr(err, 6)}")

    # Test 3: Check 1D slice z1 = z2 = z (modular curve F_1, rational parametrized by a single parameter t!)
    # On z1 = z2, f0^2 = b^3 => (5a^2 - 4b)^2 = b^3 => (5 - 4w)^2 = a^2 * w^3 => a = (5-4w)/w^(3/2)!
    # Let u = sqrt(w), then w = u^2, a = (5 - 4u^2)/u^3, b = (5 - 4u^2)^2 / u^4!
    # Wait: let's check what degree sum(w') has as a rational function of u on z1 = z2!
    print("\nSampling 30 points on the 1D diagonal z1 = z2 (parametrized by u = sqrt(w)):")
    pts_1d = []
    for k in range(35):
        z = mp.mpc(mp.mpf((k * 19 % 89) - 44) / 110, mp.mpf('0.65') + mp.mpf((k * 29) % 79) / 140)
        w0, s0, a0, b0, err0 = ws_from_z(z, z, N=7)
        if err0 > mp.mpf('1e-28'):
            continue
        # Signed u = (5 - 4w) / (a * w) = sqrt(w)
        u0 = (5 - 4*w0) / (a0 * w0)
        nbrs = [ws_from_z(u1, u2, N=7)[0] for u1, u2 in t_pi5_neighbors(z, z)]
        pts_1d.append((u0, sum(nbrs), w0))
    print(f"Got {len(pts_1d)} 1D points.")
    for d in range(1, 14):
        n_cols = 2 * (d + 1)
        if len(pts_1d) < n_cols + 2:
            break
        n_eq = n_cols - 1
        A = mp.matrix(n_eq, n_eq)
        rhs = mp.matrix(n_eq, 1)
        for r in range(n_eq):
            u0, y, _ = pts_1d[r]
            vals = [u0**i for i in range(d + 1)] + [-y * (u0**i) for i in range(d + 1)]
            for c in range(n_eq):
                A[r, c] = vals[c]
            rhs[r, 0] = -vals[n_eq]
        sol = mp.lu_solve(A, rhs)
        u0, y, _ = pts_1d[n_eq]
        num = sum(sol[i, 0] * (u0**i) for i in range(d + 1))
        den = sum(sol[d + 1 + i, 0] * (u0**i) for i in range(d)) + (u0**d)
        rel = abs(num / den - y) / (abs(y) + 1)
        print(f"  1D deg ({d},{d}) in u=sqrt(w): held-out rel err = {mp.nstr(rel, 6)}")
        if rel < mp.mpf('1e-15'):
            print("  >>> EXACT RATIONAL FIT FOUND ON 1D SLICE! <<<")
            break
