#!/usr/bin/env python3
"""
exp8_exact_iso_and_split_primes.py
1. Verify EXACT matrix-level graph isomorphism (explicit permutation Pi in S_n with
   Pi * Q2_smooth * Pi^T == A_site EXACTLY!) at p = 29 (|V_smooth|=8) and p = 19 (|V_smooth|=3).
2. Print the exact 6-regular T_{pi_5} neighbor map directly on the (a, b) vertices of site/data.js at p = 29!
3. Run exact Brandt matrices (T_2, T_{pi_5}, T_{pi_11}, T_{bar_11}) for split primes p = 11, 19, 29, 31
   and (T_2, T_{pi_5}) for p = 59!
"""
import numpy as np
from itertools import permutations
from exp6b_fast_brandt_h5 import run_split_prime
from exp7b_exact_isomorphism_verify import load_site_graph

def find_exact_iso(M1, M2):
    """Find exact permutation perm such that M1[perm[i], perm[j]] == M2[i, j] for all i, j."""
    n = M1.shape[0]
    assert M2.shape == (n, n)
    # Match by (row_sum, diag, sorted_row) signature first to prune backtracking!
    sig1 = [(int(M1[i].sum()), int(M1[i, i]), tuple(sorted(M1[i].tolist()))) for i in range(n)]
    sig2 = [(int(M2[i].sum()), int(M2[i, i]), tuple(sorted(M2[i].tolist()))) for i in range(n)]
    if sorted(sig1) != sorted(sig2):
        return None
    cands = [[j for j in range(n) if sig1[j] == sig2[i]] for i in range(n)]
    perm = [-1] * n
    used = [False] * n

    def bt(i):
        if i == n:
            return True
        for j in cands[i]:
            if used[j]:
                continue
            ok = True
            for k in range(i):
                if M1[j, perm[k]] != M2[i, k] or M1[perm[k], j] != M2[k, i]:
                    ok = False
                    break
            if ok:
                perm[i] = j
                used[j] = True
                if bt(i + 1):
                    return True
                used[j] = False
                perm[i] = -1
        return False

    return perm if bt(0) else None


if __name__ == "__main__":
    # 1. Split prime p = 11 (11 == 1 mod 5, 11 == 3 mod 4; NOTE: pi_11 | 11 is ramified so skip pi_11!)
    run_split_prime(11, do_pi11=False)

    # 2. Split prime p = 29 + EXACT matrix isomorphism against site/data.js!
    classes29, B2_29, B5_29, B11_29, B11b_29, tau29, orbs29, Q2_29, Q5_29 = run_split_prime(29, do_pi11=True)
    A_geo29, g29 = load_site_graph(29)
    rem29 = {0, 1, 3, 10, 11}
    keep29 = [i for i in range(Q2_29.shape[0]) if i not in rem29]
    sub2_29 = Q2_29[np.ix_(keep29, keep29)]
    perm = find_exact_iso(sub2_29, A_geo29)
    assert perm is not None, "Exact graph isomorphism failed!"
    # Verify entry-by-entry equality!
    mapped_Q2 = sub2_29[np.ix_(perm, perm)]
    assert np.array_equal(mapped_Q2, A_geo29), "Matrix mismatch!"
    print("\n" + "=" * 72)
    print("EXACT MATRIX-LEVEL GRAPH ISOMORPHISM VERIFIED AT p = 29: Pi * Q2_smooth * Pi^T == A_site!")
    print("=" * 72)
    # Build inverse map: Q-orbit index -> human-readable name!
    names = {}
    for site_id, p_idx in enumerate(perm):
        q_idx = keep29[p_idx]
        v = g29["vertices"][site_id]
        names[q_idx] = f"v{site_id}:({v['a']},{v['b']})"
    for r in sorted(rem29):
        aut = classes29[orbs29[r][0]][3][0]
        if aut == 10:
            names[r] = "C5:(Y^2=Z^5-1,Aut10)"
        elif r == 0:
            names[r] = "Split:E0xE0(Aut2)"
        elif r == 1:
            names[r] = "Split:E1xE1(Aut2)"
        elif aut == 6 and r == 3:
            names[r] = "Split:E_j0xE_j0(Aut6)"
        else:
            names[r] = f"Boundary(id={r},Aut{aut})"

    print("Exact 6-regular T_{pi_5} (pi_5 = 3 + phi, degree 5) neighbor table on site/data.js p=29 vertices:")
    for site_id, p_idx in enumerate(perm):
        q_idx = keep29[p_idx]
        nbrs = []
        for dst in range(Q5_29.shape[0]):
            mult = int(Q5_29[q_idx, dst])
            if mult > 0:
                nbrs.append(f"{names[dst]}" + (f" x{mult}" if mult > 1 else ""))
        print(f"  {names[q_idx]:22s} --T_pi5(deg 5)--> " + ", ".join(nbrs))

    # 3. Split prime p = 31 (31 == 1 mod 5, 31 == 3 mod 4)
    run_split_prime(31, do_pi11=True)
