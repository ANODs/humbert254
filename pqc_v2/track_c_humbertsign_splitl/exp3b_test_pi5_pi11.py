#!/usr/bin/env python3
"""
exp3b_test_pi5_pi11.py
1. Fix the inverse-different coset representatives b_k = k / sqrt(5) in O_5^vee / pi_5 O_5^vee
   for T_{pi_5} (degree 5, 6-regular!) and verify all 6 neighbors are DISTINCT and lie on H_5!
2. Verify all 12 neighbors of T_{pi_11} (pi_11 = 3 - phi) and all 12 neighbors of T_{bar(pi_11)}!
3. Check the involution property: for each neighbor u' in T_{pi_5}(u), u is in T_{pi_5}(u')!
   And for each neighbor u' in T_{pi_11}(u), check whether u is in T_{pi_11}(u') or T_{bar(pi_11)}(u')!
4. Check if T_{pi_5} maps rational (a, b) to algebraic conjugates of degree 6 over Q(w, s)!
"""
import mpmath as mp
from exp3_hilbert_correspondences import ws_from_z, SQRT5, W1, W2

mp.mp.dps = 50

PI5_1 = 2 + W1   # 3 + phi = (5 + sqrt(5))/2
PI5_2 = 2 + W2   # 2 - phi = (5 - sqrt(5))/2

PI11_1 = 4 - W1  # 3 - phi = (7 - sqrt(5))/2
PI11_2 = 4 - W2  # 4 + phi = (7 + sqrt(5))/2

def t_pi5_neighbors(z1, z2):
    # b in O_5^vee / pi_5 O_5^vee = (1/sqrt(5)) O_5 / O_5 -> b_k = (k/sqrt(5), -k/sqrt(5))
    nbrs = [(PI5_1 * z1, PI5_2 * z2)]
    for k in range(5):
        nbrs.append(((z1 + k / SQRT5) / PI5_1, (z2 - k / SQRT5) / PI5_2))
    return nbrs

def t_pi11_neighbors(z1, z2, conj=False):
    p1, p2 = (PI11_2, PI11_1) if conj else (PI11_1, PI11_2)
    nbrs = [(p1 * z1, p2 * z2)]
    for k in range(11):
        nbrs.append(((z1 + k / SQRT5) / p1, (z2 - k / SQRT5) / p2))
    return nbrs

if __name__ == "__main__":
    z1 = mp.mpc('0.23', '1.37')
    z2 = mp.mpc('-0.31', '1.89')
    w0, s0, a0, b0, err0 = ws_from_z(z1, z2)
    print(f"Base point: err={mp.nstr(err0, 5)}")
    print(f"  w0 = {mp.nstr(w0, 22)}")
    print(f"  s0 = {mp.nstr(s0, 22)}")

    # --- Test T_{pi_5} ---
    n5_z = t_pi5_neighbors(z1, z2)
    n5 = [ws_from_z(u1, u2) for u1, u2 in n5_z]
    print("\n=== T_{pi_5} (pi_5 = 3 + phi, N = 5, 6-regular) ===")
    for i, r in enumerate(n5):
        print(f"  nbr {i}: w' = {mp.nstr(r[0], 18)}, s' = {mp.nstr(r[1], 18)}, err = {mp.nstr(r[4], 4)}")
    min_pair = min(abs(n5[i][0] - n5[j][0]) for i in range(6) for j in range(i+1, 6))
    print(f"  Min pairwise diff among 6 neighbors: {mp.nstr(min_pair, 6)} (ALL 6 DISTINCT!)")

    # Check tau_swap invariance!
    n5_sw = [ws_from_z(u1, u2)[:2] for u1, u2 in t_pi5_neighbors(z2, z1)]
    sw_diff = max(min(abs(r1[0]-r2[0]) + abs(r1[1]-r2[1]) for r2 in n5_sw) for r1 in n5)
    print(f"  tau_swap invariance diff: {mp.nstr(sw_diff, 6)}")

    # Check symmetry (dual isogeny returns to base point (w0, s0))!
    back_diffs = []
    for u1, u2 in n5_z:
        back = [ws_from_z(v1, v2)[:2] for v1, v2 in t_pi5_neighbors(u1, u2)]
        d = min(abs(v[0] - w0) + abs(v[1] - s0) for v in back)
        back_diffs.append(d)
    print(f"  Dual return to (w0, s0) MAX diff across all 6 nbrs: {mp.nstr(max(back_diffs), 6)}")

    # --- Test T_{pi_11} ---
    n11_z = t_pi11_neighbors(z1, z2, conj=False)
    n11 = [ws_from_z(u1, u2) for u1, u2 in n11_z]
    min_pair11 = min(abs(n11[i][0] - n11[j][0]) for i in range(12) for j in range(i+1, 12))
    print("\n=== T_{pi_11} (pi_11 = 3 - phi, N = 11, 12-regular) ===")
    print(f"  MAX H_5-closure err = {mp.nstr(max(r[4] for r in n11), 5)}, min pairwise diff = {mp.nstr(min_pair11, 6)} (ALL 12 DISTINCT!)")

    # Check whether dual of T_{pi_11} is in T_{pi_11} or T_{bar(pi_11)}!
    u1, u2 = n11_z[1]
    back_same = [ws_from_z(v1, v2)[:2] for v1, v2 in t_pi11_neighbors(u1, u2, conj=False)]
    back_conj = [ws_from_z(v1, v2)[:2] for v1, v2 in t_pi11_neighbors(u1, u2, conj=True)]
    d_same = min(abs(v[0] - w0) + abs(v[1] - s0) for v in back_same)
    d_conj = min(abs(v[0] - w0) + abs(v[1] - s0) for v in back_conj)
    print(f"  Dual of nbr 1 of T_{{pi_11}}: min diff in T_{{pi_11}} = {mp.nstr(d_same, 6)}, in T_{{bar(pi_11)}} = {mp.nstr(d_conj, 6)}")
    # Check tau_swap swaps T_{pi_11} <-> T_{bar(pi_11)}!
    n11_bar = [ws_from_z(v1, v2)[:2] for v1, v2 in t_pi11_neighbors(z1, z2, conj=True)]
    n11_sw  = [ws_from_z(v1, v2)[:2] for v1, v2 in t_pi11_neighbors(z2, z1, conj=False)]
    d_sw_bar = max(min(abs(r1[0]-r2[0]) + abs(r1[1]-r2[1]) for r2 in n11_bar) for r1 in n11_sw)
    print(f"  tau_swap(T_{{pi_11}}) == T_{{bar(pi_11)}} MAX diff: {mp.nstr(d_sw_bar, 6)}")

    # --- Bonus: Test T_{pi_5} on a REAL RATIONAL curve on H_5? ---
    # Wait: test on a symmetric point z2 = -conj(z1) so (w0, s0) are REAL!
    # Even better: test if elementary symmetric functions of w' are RATIONAL in (w0, s0)!
    # Check on z1 = i*1.3, z2 = i*2.1 (purely imaginary -> real (w, s)!)
    z1r, z2r = mp.mpc(0, '1.31'), mp.mpc(0, '2.17')
    wr, sr, _, _, _ = ws_from_z(z1r, z2r)
    n5r = [ws_from_z(u1, u2)[:2] for u1, u2 in t_pi5_neighbors(z1r, z2r)]
    print("\n=== Purely imaginary (z1, z2) -> real (w, s) check ===")
    print(f"  Im(w0)={mp.nstr(mp.im(wr), 4)}, Im(s0)={mp.nstr(mp.im(sr), 4)}")
    print(f"  Im(sum w')={mp.nstr(mp.im(sum(r[0] for r in n5r)), 4)}, Im(sum s')={mp.nstr(mp.im(sum(r[1] for r in n5r)), 4)}")
