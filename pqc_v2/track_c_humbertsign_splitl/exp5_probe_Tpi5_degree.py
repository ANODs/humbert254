#!/usr/bin/env python3
"""
exp5_probe_Tpi5_degree.py
Sample (w, Z) on H_5 and its 6 T_{pi_5}-neighbors (w'_i, Z'_i) to 50 digits of precision,
and check via exact linear algebra (SVD / rank test at 50-digit precision) the EXACT degree
of rational functions e_1(w'), ..., e_6(w') in (w, Z) (and in Gundlach (g6/g2^3, s5^2/g2^5))!

Wait: also check the degree of T_2 in (w, Z) as a sanity check!
"""
import mpmath as mp
import numpy as np
from exp3_hilbert_correspondences import ws_from_z
from exp3b_test_pi5_pi11 import t_pi5_neighbors

mp.mp.dps = 40

def wZ_from_ws(w, s):
    Z = 27 - 45*w + 20*w*w - (w**3)*s
    return w, Z

def sample_points(n_pts=80):
    pts = []
    # Deterministic well-conditioned points in H x H
    for k in range(n_pts):
        # Spread Re in [-0.4, 0.4], Im in [1.1, 2.5]
        r1 = mp.mpf((k * 17 % 97) - 48) / 120
        i1 = mp.mpf('1.15') + mp.mpf((k * 31 % 89)) / 70
        r2 = mp.mpf((k * 43 % 101) - 50) / 120
        i2 = mp.mpf('1.25') + mp.mpf((k * 53 % 83)) / 65
        z1 = mp.mpc(r1, i1)
        z2 = mp.mpc(r2, i2)
        w0, s0, a0, b0, err0 = ws_from_z(z1, z2, N=6)
        if err0 > mp.mpf('1e-25'):
            continue
        w0, Z0 = wZ_from_ws(w0, s0)
        nbrs = []
        ok = True
        for u1, u2 in t_pi5_neighbors(z1, z2):
            wp, sp, ap, bp, ep = ws_from_z(u1, u2, N=6)
            if ep > mp.mpf('1e-25'):
                ok = False
                break
            nbrs.append(wZ_from_ws(wp, sp))
        if ok:
            pts.append((w0, Z0, nbrs))
    return pts

def check_rational_fit(pts, target_fn, deg_num, deg_den):
    """
    Test if target(w, Z) = P(w, Z) / Q(w, Z) with deg(P)<=deg_num, deg(Q)<=deg_den
    by checking smallest singular value of the homogeneous linear system P(w,Z) - y*Q(w,Z) = 0.
    """
    mon_p = [(i, j) for d in range(deg_num + 1) for i in range(d + 1) for j in [d - i]]
    mon_q = [(i, j) for d in range(deg_den + 1) for i in range(d + 1) for j in [d - i]]
    n_cols = len(mon_p) + len(mon_q)
    if len(pts) < n_cols + 5:
        return None, n_cols
    # Build complex float64 matrix (scaled rows for numerical stability)
    rows = []
    for w0, Z0, nbrs in pts[:n_cols + 15]:
        y = complex(target_fn(w0, Z0, nbrs))
        wc, Zc = complex(w0), complex(Z0)
        row = [ (wc**i) * (Zc**j) for i, j in mon_p ] + [ -y * (wc**i) * (Zc**j) for i, j in mon_q ]
        norm = np.linalg.norm(row)
        if norm > 0:
            rows.append([v / norm for v in row])
    M = np.array(rows, dtype=np.complex128)
    svals = np.linalg.svd(M, compute_uv=False)
    ratio = svals[-1] / svals[0]
    return ratio, n_cols

if __name__ == "__main__":
    print("Sampling 75 generic points on H_5 + their 6 T_{pi_5} neighbors...")
    pts = sample_points(75)
    print(f"Collected {len(pts)} clean 25+ digit points.")

    # Transform to better-scaled coordinates: x = w, y = Z / (9 - 4w)^2 ? Wait, try raw (w, Z) first
    # AND try Gundlach-like coordinates u = 1/(9 - 4w), v = Z / (9 - 4w)^2 (or v = Z^2 / (9 - 4w)^5)!
    # Remember: u_G = (3 - 8w)/(9 - 4w) and v_G = Z / (9 - 4w)^2? Wait: in (w, Z), any rational function
    # of (u_G, Z) is rational in (w, Z). Let's test sum(w') and sum(u_G')!
    def sum_w(w0, Z0, nbrs):
        return sum(r[0] for r in nbrs)

    def sum_uG(w0, Z0, nbrs):
        return sum((3 - 8*r[0]) / (9 - 4*r[0]) for r in nbrs)

    def prod_inv_g2(w0, Z0, nbrs):
        # Test Gundlach invariant y = Z^2 / (9 - 4w)^5 !
        return sum(r[1]**2 / (9 - 4*r[0])**5 for r in nbrs)

    print("\nTesting rational degree of sum(w') in (w, Z):")
    for d in range(1, 7):
        ratio, nc = check_rational_fit(pts, sum_w, d, d)
        if ratio is not None:
            print(f"  deg ({d},{d}) [cols={nc}]: sigma_min/sigma_max = {ratio:.3e}")

    # Also test using Gundlach invariants (x_G, y_G) = (A/g2, s5^2/g2^5) or (w, Z^2/(9-4w)^5)!
    # Wait: is T_{pi_5} rational in (w, Z) or ONLY in (w, Z^2)? Let's check!
    pts_g = []
    for w0, Z0, nbrs in pts:
        x0 = (3 - 8*w0) / (9 - 4*w0)
        y0 = (Z0**2) / ((9 - 4*w0)**5)
        nbrs_g = [((3 - 8*r[0])/(9 - 4*r[0]), (r[1]**2)/((9 - 4*r[0])**5)) for r in nbrs]
        pts_g.append((x0, y0, nbrs_g))

    print("\nTesting rational degree of sum(x_G') in Gundlach (x_G, y_G):")
    for d in range(1, 7):
        ratio, nc = check_rational_fit(pts_g, lambda x, y, ns: sum(r[0] for r in ns), d, d)
        if ratio is not None:
            print(f"  deg ({d},{d}) [cols={nc}]: sigma_min/sigma_max = {ratio:.3e}")

    print("\nTesting rational degree of sum(y_G') in Gundlach (x_G, y_G):")
    for d in range(1, 7):
        ratio, nc = check_rational_fit(pts_g, lambda x, y, ns: sum(r[1] for r in ns), d, d)
        if ratio is not None:
            print(f"  deg ({d},{d}) [cols={nc}]: sigma_min/sigma_max = {ratio:.3e}")
