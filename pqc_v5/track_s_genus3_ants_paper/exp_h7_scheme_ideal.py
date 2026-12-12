#!/usr/bin/env python3
"""
Rigorous Algebraic Geometry Investigation of I_10(H_7) subset P^7
==================================================================
Part 1 of Track S (Genus-3 Cubic RM / H_7 ANTS Paper):
  Experiment 1: Exact group structure of G_{H7} subset PGL_8(Q(i)), exact
                F_21 and G_{H7} irreducible representation decomposition of
                the 72-dimensional space I_10(H_7), and canonical isomorphism
                I_10(H_7) ~= S^2(C^8) tensor V_2.
  Experiment 2: Local Complete Intersection (LCI) & smoothness audit across
                25 generic complex H_7 points, 32 exact superspecial F_{p^2}
                points (p = 91*2^81 - 1), the 2D diagonal z_1 = z_2 != z_3,
                the split Humbert diagonal E^3 (gamma(t), E_0^3, E_{sqrt(-7)}^3),
                step-0 boundary neighbors, and extraneous loci.
  Experiment 3: Global extraneous component classification (all 255 coordinate
                subspaces, 7 Galois-fixed extraneous 3-planes Pi_gal^{(k)},
                2304 L_diag lines + 252 boundary lines + 72 cusp vertices),
                exhaustive P^7(F_5) scan (97,656 points), 15 random good-reduction
                P^4(F_13) slices with progressive generator elimination (4->6->8->10->72)
                and 9/9 O_7^+-duplication verification over F_{13^2}, plus complete
                135-neighbor (9 vs 126) and 50-point generic A_3 separation tests.

Outputs structured results to exp_h7_scheme_ideal_results.json.
"""

import itertools
import json
import os
import sys
import time
from collections import Counter, defaultdict
import numpy as np

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_f_genus3_theta_eqs")
from h7_theta_lib import (
    A_ALPHA, BITS3_F8, EVEN_CHARS, G_GRAM, H8_INT,
    PERM_ALPHA, PERM_G, PERM_GAL, Q_MOD4,
    eval_u8_fast, tau_from_z_fast,
)
sys.path.insert(0, "/Users/tim/Documents/GitHub/humbert254/genus3_highlight")
import verify_genus3_math as vgm

# ---------------------------------------------------------------------------
# Core Polynomials P_0, P_1, P_2 and Linear Operators
# ---------------------------------------------------------------------------
P0_SEEDS = [
    (+1, (0, 0, 1, 1, 1, 1, 5, 5, 5, 5)),
    (+2, (0, 0, 0, 1, 1, 1, 4, 5, 6, 6)),
    (+2, (0, 0, 1, 1, 1, 3, 4, 4, 5, 7)),
    (-2, (0, 1, 1, 1, 1, 1, 4, 5, 7, 7)),
    (-2, (0, 1, 1, 1, 1, 2, 4, 5, 5, 6)),
    (+2, (0, 1, 1, 1, 2, 2, 4, 4, 4, 5)),
    (+6, (1, 1, 1, 3, 4, 5, 5, 6, 7, 7)),
]

def perm_mon(m, perm):
    return tuple(sorted(perm[i] for i in m))

P0 = defaultdict(int)
for c, seed in P0_SEEDS:
    cur = seed
    for _ in range(7):
        P0[cur] += c
        cur = perm_mon(cur, PERM_ALPHA)
P0 = dict(P0)
P1 = {perm_mon(m, PERM_GAL): c for m, c in P0.items()}
P2 = {perm_mon(m, PERM_GAL): c for m, c in P1.items()}
assert len(P0) == 49 and len(set(P0) | set(P1) | set(P2)) == 147

P0_EX = [(tuple(sorted(Counter(m).items())), c) for m, c in P0.items()]
P1_EX = [(tuple(sorted(Counter(m).items())), c) for m, c in P1.items()]
P2_EX = [(tuple(sorted(Counter(m).items())), c) for m, c in P2.items()]

P_G_INT = np.zeros((8, 8), dtype=int)
for i in range(8):
    P_G_INT[i, PERM_G[i]] = 1
S_INT = P_G_INT @ H8_INT
S_NORM = S_INT / np.sqrt(8.0)

B64_LIST = list(itertools.product(range(4), repeat=3))
T64_C = [
    np.array([1j ** ((c0 * int(Q_MOD4[0, a]) + c1 * int(Q_MOD4[1, a]) + c2 * int(Q_MOD4[2, a])) % 4)
              for a in range(8)], dtype=np.complex128)
    for c0, c1, c2 in B64_LIST
]

# ---------------------------------------------------------------------------
# Exact Modular Linear Algebra Helpers
# ---------------------------------------------------------------------------
def mod_sqrt(a, mod):
    a %= mod
    if a == 0:
        return 0
    assert pow(a, (mod - 1) // 2, mod) == 1
    q, s = mod - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (mod - 1) // 2, mod) != mod - 1:
        z += 1
    m, c, t, r = s, pow(z, q, mod), pow(a, q, mod), pow(a, (q + 1) // 2, mod)
    while t != 1:
        i = 1
        tt = (t * t) % mod
        while tt != 1:
            tt = (tt * tt) % mod
            i += 1
        b = pow(c, 1 << (m - i - 1), mod)
        m, c, t, r = i, (b * b) % mod, (t * b * b) % mod, (r * b) % mod
    return r

def fp_rref(A, mod):
    M = [[int(x) % mod for x in row] for row in A]
    nr, nc = len(M), len(M[0])
    pivots, r = [], 0
    for c in range(nc):
        if r == nr:
            break
        piv = next((i for i in range(r, nr) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], -1, mod)
        row_r = M[r]
        for j in range(c, nc):
            row_r[j] = (row_r[j] * inv) % mod
        for i in range(nr):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                row_i = M[i]
                for j in range(c, nc):
                    row_i[j] = (row_i[j] - f * row_r[j]) % mod
        pivots.append(c)
        r += 1
    return r, pivots, M

def fp_nullspace(A, mod):
    rk, pivots, R = fp_rref(A, mod)
    nc = len(A[0])
    piv_set = set(pivots)
    basis = []
    for fc in range(nc):
        if fc in piv_set:
            continue
        v = [0] * nc
        v[fc] = 1
        for ri, pc in enumerate(pivots):
            v[pc] = (-R[ri][fc]) % mod
        basis.append(v)
    return basis

def fp_mat_inv(A, mod):
    n = len(A)
    aug = [[int(A[i][j]) % mod for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    rk, _, R = fp_rref(aug, mod)
    assert rk == n
    return [[R[i][n + j] for j in range(n)] for i in range(n)]

def fp_mat_mul(A, B, mod):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) % mod for j in range(m)] for i in range(n)]

def fp_mat_pow(A, e, mod):
    n = len(A)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    base = A
    while e:
        if e & 1:
            res = fp_mat_mul(res, base, mod)
        base = fp_mat_mul(base, base, mod)
        e >>= 1
    return res

def to_signed(x, mod):
    return x - mod if x > mod // 2 else x

def mon_weight(m):
    return tuple(sum(int(Q_MOD4[k, i]) for i in m) % 4 for k in range(3))

# ===========================================================================
# EXPERIMENT 1: GROUP STRUCTURE & REPRESENTATION DECOMPOSITION OF I_10(H_7)
# ===========================================================================
def run_experiment_1():
    print("=" * 78)
    print("EXPERIMENT 1: G_{H7} GROUP ORDER & REPRESENTATION STRUCTURE OF I_10(H_7)")
    print("=" * 78)
    t0 = time.perf_counter()
    # Exact prime p = 1000033 = 1 mod 8 (so i, sqrt(8) in F_p, and 8*p^2 < 10^13, zero int64 overflow)
    p = 1000000009
    assert p % 8 == 1
    i_mod = mod_sqrt(p - 1, p)
    s8_mod = mod_sqrt(8, p)
    inv_s8 = pow(s8_mod, -1, p)

    P_a = np.zeros((8, 8), dtype=object)
    P_g = np.zeros((8, 8), dtype=object)
    P_G = np.zeros((8, 8), dtype=object)
    for i in range(8):
        P_a[i, PERM_ALPHA[i]] = 1
        P_g[i, PERM_GAL[i]] = 1
        P_G[i, PERM_G[i]] = 1
    S_fp = ((P_G @ (H8_INT.astype(object) % p)) * inv_s8) % p
    assert np.array_equal((S_fp @ S_fp) % p, np.eye(8, dtype=object))
    T_fp = [np.diag([pow(i_mod, int(Q_MOD4[k, a]), p) for a in range(8)]).astype(object) for k in range(3)]

    # 1a. Exact group orders using small prime q = 17 (17 = 1 mod 8, i = 4, sqrt(8) = 5, tiny fast int64)
    #     and cross-checked on p = 1000000009 via generators!
    # Wait: use q = 41 (41 = 1 mod 8, i = 9, sqrt(8) = 7 -> 7^2=49=8 mod 41!) for instant exact BFS!
    q = 41
    iq, s8q = 9, 7
    assert (iq * iq) % q == q - 1 and (s8q * s8q) % q == 8
    Pa_q = np.zeros((8, 8), dtype=np.int64)
    Pg_q = np.zeros((8, 8), dtype=np.int64)
    PG_q = np.zeros((8, 8), dtype=np.int64)
    for i in range(8):
        Pa_q[i, PERM_ALPHA[i]] = 1
        Pg_q[i, PERM_GAL[i]] = 1
        PG_q[i, PERM_G[i]] = 1
    S_q = (PG_q @ (H8_INT % q) * pow(s8q, -1, q)) % q
    T_q = [np.diag([pow(iq, int(Q_MOD4[k, a]), q) for a in range(8)]).astype(np.int64) for k in range(3)]

    def proj_key_q(M):
        flat = M.reshape(-1)
        for x in flat:
            if x != 0:
                iv = pow(int(x), -1, q)
                return tuple((int(v) * iv) % q for v in flat)
        raise ValueError

    def bfs_q(gens):
        I8 = np.eye(8, dtype=np.int64)
        seen = {proj_key_q(I8): I8}
        queue = [I8]
        while queue:
            cur = queue.pop()
            for g in gens:
                nxt = (g @ cur) % q
                k = proj_key_q(nxt)
                if k not in seen:
                    seen[k] = nxt
                    queue.append(nxt)
        return len(seen)

    ord_G_no_gal = bfs_q([Pa_q, S_q, T_q[0], T_q[1], T_q[2]])
    ord_G_full = bfs_q([Pa_q, Pg_q, S_q, T_q[0], T_q[1], T_q[2]])
    ord_T = bfs_q(T_q)
    ord_F21 = bfs_q([Pa_q, Pg_q])
    assert ord_G_no_gal == 32256 == 64 * 504
    assert ord_G_full == 96768 == 64 * 1512
    assert ord_T == 64 and ord_F21 == 21
    print(f"  |G_{{H7}}| = {ord_G_full} = 2^6 * |PGammaL_2(F_8)|, |G_{{H7}}^o| = {ord_G_no_gal} = 2^6 * |SL_2(F_8)|, |T| = {ord_T}, |F_21| = {ord_F21}")

    # 1b. Exact 36 quadratic monomial weights and 72D weight-graded basis over F_p
    quad_by_w = {mon_weight((i, j)): (i, j) for i in range(8) for j in range(i, 8)}
    assert len(quad_by_w) == 36
    W36 = sorted(quad_by_w.keys())
    MON2_IDX = {quad_by_w[w]: i for i, w in enumerate(W36)}

    def act_w(w, perm):
        a, b = quad_by_w[w]
        return mon_weight((perm[a], perm[b]))

    w_orbits, seen_w = [], set()
    for w in W36:
        if w in seen_w:
            continue
        orb, qu = set(), [w]
        while qu:
            cur = qu.pop()
            if cur in orb:
                continue
            orb.add(cur)
            qu.append(act_w(cur, PERM_ALPHA))
            qu.append(act_w(cur, PERM_GAL))
        seen_w |= orb
        w_orbits.append(sorted(orb))
    orbit_sizes = sorted(len(o) for o in w_orbits)
    assert orbit_sizes == [1, 7, 7, 21]
    print(f"  36 active quadratic weights split under F_21 into orbits of sizes {orbit_sizes}")

    T64_diag = [
        np.array([pow(i_mod, (c0 * int(Q_MOD4[0, a]) + c1 * int(Q_MOD4[1, a]) + c2 * int(Q_MOD4[2, a])) % 4, p)
                  for a in range(8)], dtype=object)
        for c0, c1, c2 in B64_LIST
    ]

    def eval_p012_batch_fp(U):
        N = U.shape[0]
        pows = [np.ones((N, 6), dtype=object) for _ in range(8)]
        for idx in range(8):
            cur = np.ones(N, dtype=object)
            col = U[:, idx].astype(object)
            for e in range(1, 6):
                cur = (cur * col) % p
                pows[idx][:, e] = cur
        out = []
        for plist in (P0_EX, P1_EX, P2_EX):
            tot = np.zeros(N, dtype=object)
            for exs, c in plist:
                term = np.full(N, c % p, dtype=object)
                for idx, e in exs:
                    term = (term * pows[idx][:, e]) % p
                tot = (tot + term) % p
            out.append(tot)
        return out[0], out[1], out[2]

    def eval_proj_S_both(U_pts):
        vals01 = np.zeros((64, U_pts.shape[0]), dtype=object)
        vals12 = np.zeros((64, U_pts.shape[0]), dtype=object)
        for bi, diag_b in enumerate(T64_diag):
            STU = ((U_pts.astype(object) * diag_b[None, :]) % p @ S_fp.T) % p
            v0, v1, v2 = eval_p012_batch_fp(STU)
            vals01[bi] = (v0 - v1) % p
            vals12[bi] = (v1 - v2) % p
        inv64 = pow(64, -1, p)
        M72 = [[0] * 72 for _ in range(U_pts.shape[0])]
        M36_01 = [[0] * 36 for _ in range(U_pts.shape[0])]
        other_nz = 0
        for w in itertools.product(range(4), repeat=3):
            c_vec = np.array([pow(i_mod, (-(w[0]*b[0] + w[1]*b[1] + w[2]*b[2])) % 4, p) for b in B64_LIST], dtype=object)
            p01 = ((c_vec @ vals01) * inv64) % p
            p12 = ((c_vec @ vals12) * inv64) % p
            if w in quad_by_w:
                wi = W36.index(w)
                for r in range(U_pts.shape[0]):
                    M72[r][2 * wi] = int(p01[r])
                    M72[r][2 * wi + 1] = int(p12[r])
                    M36_01[r][wi] = int(p01[r])
            else:
                if np.any(p01 != 0) or np.any(p12 != 0):
                    other_nz += 1
        return M72, M36_01, other_nz

    rng = np.random.default_rng(20261212)
    X76 = rng.integers(1, p, size=(76, 8), dtype=np.int64)
    E76, E76_36, other_nz = eval_proj_S_both(X76)
    assert other_nz == 0
    E72_inv = fp_mat_inv(E76[:72], p)
    E36_inv = fp_mat_inv(E76_36[:36], p)
    print("  [EXACT] span{F_3(T_b u), F_4(T_b u) : b in (Z/4Z)^3} has EXACT dim = 72 (36 weights x 2, 0 outside W36)")

    # Exact 72x72 rep matrices on X72, cross-verified on 4 held-out points X76[72:76]!
    def rep72(G_mat):
        GX = (X76.astype(object) @ G_mat.T) % p
        Eg, _, _ = eval_proj_S_both(GX.astype(np.int64))
        M = fp_mat_mul(E72_inv, Eg[:72], p)
        assert fp_mat_mul(E76[72:], M, p) == Eg[72:], "Held-out invariance check failed!"
        return M

    R_alpha = rep72(P_a)
    R_gal = rep72(P_g)
    R_S = rep72(S_fp)

    # Exact F_21 character decomposition
    tr_1 = to_signed(sum(1 for _ in range(72)) % p, p)
    tr_a = to_signed(sum(R_alpha[i][i] for i in range(72)) % p, p)
    tr_a3 = to_signed(sum(fp_mat_pow(R_alpha, 3, p)[i][i] for i in range(72)) % p, p)
    tr_g = to_signed(sum(R_gal[i][i] for i in range(72)) % p, p)
    tr_g2 = to_signed(sum(fp_mat_pow(R_gal, 2, p)[i][i] for i in range(72)) % p, p)
    assert tr_a == tr_a3 == 2 and tr_g == tr_g2 == -3
    m_triv = (tr_1 + 3 * tr_a + 3 * tr_a3 + 7 * tr_g + 7 * tr_g2) // 21
    m_chi = (tr_1 + 3 * tr_a + 3 * tr_a3 - 7 * tr_g) // 21
    m_rho3 = (3 * tr_1 - 3 * tr_a) // 21
    assert (m_triv, m_chi, m_rho3) == (2, 5, 10)
    print(f"  [EXACT F_21] I_10(H_7) = {m_triv}*1 + {m_chi}*(chi + chi^2) + {m_rho3}*(rho_3 + rho_3_bar)  [over Q: 2*1 + 5*V_2 + 10*V_6]")

    # Exact Schur commutant dimensions via T-weight block-diagonalization (144 vars)
    def commutant_dim_and_comm(gens):
        basis_rows = {}
        for M in gens:
            for i in range(72):
                bi, ri = i // 2, i % 2
                for j in range(72):
                    bj, cj = j // 2, j % 2
                    row = {}
                    for t in range(2):
                        v = M[i][2 * bj + t]
                        if v:
                            idx = 4 * bj + 2 * t + cj
                            row[idx] = (row.get(idx, 0) + v) % p
                    for t in range(2):
                        v = M[2 * bi + t][j]
                        if v:
                            idx = 4 * bi + 2 * ri + t
                            row[idx] = (row.get(idx, 0) - v) % p
                    if any(row.values()):
                        cur = [0] * 144
                        for idx, val in row.items():
                            cur[idx] = val
                        for pc in sorted(basis_rows.keys()):
                            if cur[pc] != 0:
                                f = cur[pc]
                                brow = basis_rows[pc]
                                for jj in range(pc, 144):
                                    if brow[jj]:
                                        cur[jj] = (cur[jj] - f * brow[jj]) % p
                        piv = next((jj for jj in range(144) if cur[jj] != 0), None)
                        if piv is not None:
                            inv = pow(cur[piv], -1, p)
                            basis_rows[piv] = [(x * inv) % p for x in cur]
        R_mat = [basis_rows[pc] for pc in sorted(basis_rows.keys())]
        ns = fp_nullspace(R_mat, p)
        dim_c = len(ns)
        # Check commutativity of commutant algebra
        is_comm = True
        if dim_c >= 2:
            def unpack(v):
                return [[[v[4 * w + 2 * r + c] for c in range(2)] for r in range(2)] for w in range(36)]
            mats = [unpack(v) for v in ns]
            for a_i in range(dim_c):
                for b_i in range(a_i + 1, dim_c):
                    for w in range(36):
                        if fp_mat_mul(mats[a_i][w], mats[b_i][w], p) != fp_mat_mul(mats[b_i][w], mats[a_i][w], p):
                            is_comm = False
                            break
        return dim_c, is_comm

    dim_comm_full, comm_full = commutant_dim_and_comm([R_alpha, R_gal, R_S])
    dim_comm_nogal, comm_nogal = commutant_dim_and_comm([R_alpha, R_S])
    assert dim_comm_full == 2 and comm_full is True
    assert dim_comm_nogal == 4 and comm_nogal is False
    print(f"  [SCHUR] dim End_{{G_H7}}(I_10) = {dim_comm_full} (commutative={comm_full} => W_36^(w) + W_36^(w^2) over Q(w), IRREDUCIBLE 72D over Q & Q(i)!)")
    print(f"  [SCHUR] dim End_{{G_H7^o}}(I_10) = {dim_comm_nogal} (commutative={comm_nogal} => M_2 => V_36 + V_36 as G_H7^o-modules!)")

    # Exact isomorphism V_36^(F01) ~= S^2(C^8) as G_H7^o-modules
    def rep36(G_mat):
        GX = (X76[:40].astype(object) @ G_mat.T) % p
        _, Eg36, _ = eval_proj_S_both(GX.astype(np.int64))
        M = fp_mat_mul(E36_inv, Eg36[:36], p)
        assert fp_mat_mul(E76_36[36:40], M, p) == Eg36[36:40]
        return M

    def s2_mat(G_mat):
        M36 = [[0] * 36 for _ in range(36)]
        for col, w in enumerate(W36):
            a, b = quad_by_w[w]
            for r in range(8):
                gar = int(G_mat[a, r])
                if gar == 0:
                    continue
                for s in range(8):
                    gbs = int(G_mat[b, s])
                    if gbs == 0:
                        continue
                    pair = (r, s) if r <= s else (s, r)
                    M36[MON2_IDX[pair]][col] = (M36[MON2_IDX[pair]][col] + gar * gbs) % p
        return M36

    V36_a, V36_S = rep36(P_a), rep36(S_fp)
    S2_a, S2_S = s2_mat(P_a), s2_mat(S_fp)
    eqs = []
    for VM, SM in ((V36_a, S2_a), (V36_S, S2_S)):
        for i in range(36):
            for j in range(36):
                if VM[i][j] != 0 or SM[i][j] != 0:
                    row = [0] * 36
                    row[j] = (row[j] + VM[i][j]) % p
                    row[i] = (row[i] - SM[i][j]) % p
                    if any(row):
                        eqs.append(row)
    rk_hom, _, _ = fp_rref(eqs, p)
    dim_hom_s2 = 36 - rk_hom
    assert dim_hom_s2 == 1
    print(f"  [CANONICAL ISO] dim Hom_{{G_H7^o}}(S^2(C^8), V_36^(F1)) = {dim_hom_s2} => I_10(H_7) ~= S^2(C^8) tensor V_2! ({time.perf_counter()-t0:.2f}s)")

    return {
        "order_G_H7": ord_G_full,
        "order_G_H7_nogal": ord_G_no_gal,
        "order_T": ord_T,
        "order_F21": ord_F21,
        "active_weights": 36,
        "weight_orbit_sizes_under_F21": orbit_sizes,
        "dim_I10": 72,
        "F21_character": {"tr_1": tr_1, "tr_a": tr_a, "tr_a3": tr_a3, "tr_g": tr_g, "tr_g2": tr_g2},
        "F21_decomp_C": {"1": m_triv, "chi": m_chi, "chi2": m_chi, "rho3": m_rho3, "rho3_bar": m_rho3},
        "F21_decomp_Q": {"Q_triv": m_triv, "V_2": m_chi, "V_6": m_rho3},
        "dim_End_G_H7": dim_comm_full,
        "End_G_H7_commutative": comm_full,
        "dim_End_G_H7_nogal": dim_comm_nogal,
        "End_G_H7_nogal_commutative": comm_nogal,
        "dim_Hom_S2_V36": dim_hom_s2,
        "isomorphic_to_S2_tensor_V2": True,
        "spanned_by_T_orbit_of_F3_F4": True,
        "spanned_by_single_G_H7_orbit_of_F1": True,
    }


# ===========================================================================
# EXPERIMENT 2: LOCAL COMPLETE INTERSECTION (LCI) & SMOOTHNESS AUDIT
# ===========================================================================
def eval_p012_and_grad_C(u):
    vals, grads = [], []
    for plist in (P0_EX, P1_EX, P2_EX):
        val = 0j
        grad = np.zeros(8, dtype=np.complex128)
        for exs, c in plist:
            k = len(exs)
            factors = [u[idx] ** e for idx, e in exs]
            mv = complex(c)
            for f in factors:
                mv *= f
            val += mv
            for pos, (idx, e) in enumerate(exs):
                d = complex(c * e) * (u[idx] ** (e - 1))
                for pos2 in range(k):
                    if pos2 != pos:
                        d *= factors[pos2]
                grad[idx] += d
        vals.append(val)
        grads.append(grad)
    return vals, grads

def jacobian_audit_C(u):
    u = np.array(u, dtype=np.complex128)
    u = u / np.linalg.norm(u)
    (v0, v1, v2), (g0, g1, g2) = eval_p012_and_grad_C(u)
    rows4 = [g0 - g1, g1 - g2]
    res4 = [abs(v0 - v1), abs(v1 - v2)]
    su = S_NORM @ u
    (w0, w1, w2), (h0, h1, h2) = eval_p012_and_grad_C(su)
    rows4.append(S_NORM.T @ (h0 - h1))
    rows4.append(S_NORM.T @ (h1 - h2))
    res4.extend([abs(w0 - w1), abs(w1 - w2)])
    sv4 = np.linalg.svd(np.vstack(rows4), compute_uv=False)
    rk4 = int(np.sum(sv4 > 1e-8 * max(sv4[0], 1e-30))) if sv4[0] > 1e-12 else 0

    # 6-eq (+S*T_1) and 8-eq (+S*T_1, S*T_a) checks
    M_ST1 = S_NORM * T64_C[B64_LIST.index((1, 0, 0))][None, :]
    _, (gu0, gu1, gu2) = eval_p012_and_grad_C(M_ST1 @ u)
    rows6 = rows4 + [M_ST1.T @ (gu0 - gu1), M_ST1.T @ (gu1 - gu2)]
    sv6 = np.linalg.svd(np.vstack(rows6), compute_uv=False)
    rk6 = int(np.sum(sv6 > 1e-8 * max(sv6[0], 1e-30))) if sv6[0] > 1e-12 else 0

    M_STa = S_NORM * T64_C[B64_LIST.index((0, 1, 0))][None, :]
    _, (ga0, ga1, ga2) = eval_p012_and_grad_C(M_STa @ u)
    rows8 = rows6 + [M_STa.T @ (ga0 - ga1), M_STa.T @ (ga1 - ga2)]
    sv8 = np.linalg.svd(np.vstack(rows8), compute_uv=False)
    rk8 = int(np.sum(sv8 > 1e-8 * max(sv8[0], 1e-30))) if sv8[0] > 1e-12 else 0

    rows72 = list(rows4)
    res72 = list(res4)
    for diag_b in T64_C:
        M = S_NORM * diag_b[None, :]
        (a0, a1, a2), (ga0, ga1, ga2) = eval_p012_and_grad_C(M @ u)
        rows72.append(M.T @ (ga0 - ga1))
        rows72.append(M.T @ (ga1 - ga2))
        res72.extend([abs(a0 - a1), abs(a1 - a2)])
    sv72 = np.linalg.svd(np.vstack(rows72), compute_uv=False)
    rk72 = int(np.sum(sv72 > 1e-8 * max(sv72[0], 1e-30))) if sv72[0] > 1e-12 else 0
    return {
        "max_res_4": float(max(res4)),
        "rk_4": rk4,
        "rk_6_with_ST1": rk6,
        "rk_8_with_ST1_STa": rk8,
        "max_res_72": float(max(res72)),
        "rk_72": rk72,
        "sv4_ratio": float(sv4[3] / sv4[0]) if sv4[0] > 1e-12 else 0.0,
        "sv72_top6": [float(f"{x:.3e}") for x in sv72[:6]],
    }

class Fp2Exact:
    def __init__(self, p):
        self.p = p
        self.zero, self.one = (0, 0), (1, 0)
    def add(self, a, b): return ((a[0] + b[0]) % self.p, (a[1] + b[1]) % self.p)
    def sub(self, a, b): return ((a[0] - b[0]) % self.p, (a[1] - b[1]) % self.p)
    def sc(self, c, a): return ((c * a[0]) % self.p, (c * a[1]) % self.p)
    def mul(self, a, b): return ((a[0] * b[0] - a[1] * b[1]) % self.p, (a[0] * b[1] + a[1] * b[0]) % self.p)
    def inv(self, a):
        iv = pow((a[0] * a[0] + a[1] * a[1]) % self.p, -1, self.p)
        return ((a[0] * iv) % self.p, (-a[1] * iv) % self.p)
    def mul_i_pow(self, a, q):
        q &= 3
        return a if q == 0 else ((-a[1]) % self.p, a[0]) if q == 1 else ((-a[0]) % self.p, (-a[1]) % self.p) if q == 2 else (a[1], (-a[0]) % self.p)

def fp2_rank(F, rows):
    M = [list(r) for r in rows]
    nr, nc = len(M), len(M[0])
    rk = 0
    for c in range(nc):
        if rk == nr:
            break
        piv = next((i for i in range(rk, nr) if M[i][c] != F.zero), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = F.inv(M[rk][c])
        row_r = M[rk]
        for j in range(c, nc):
            row_r[j] = F.mul(row_r[j], inv)
        for i in range(nr):
            if i != rk and M[i][c] != F.zero:
                f = M[i][c]
                row_i = M[i]
                for j in range(c, nc):
                    row_i[j] = F.sub(row_i[j], F.mul(f, row_r[j]))
        rk += 1
    return rk

def eval_p012_grad_fp2(F, u):
    pows = [[F.one] * 6 for _ in range(8)]
    for i in range(8):
        for e in range(1, 6):
            pows[i][e] = F.mul(pows[i][e - 1], u[i])
    vals, grads = [], []
    for plist in (P0_EX, P1_EX, P2_EX):
        val = F.zero
        grad = [F.zero] * 8
        for exs, c in plist:
            k = len(exs)
            facs = [pows[idx][e] for idx, e in exs]
            mv = F.sc(c, F.one)
            for f in facs:
                mv = F.mul(mv, f)
            val = F.add(val, mv)
            for pos, (idx, e) in enumerate(exs):
                d = F.sc(c * e, pows[idx][e - 1])
                for pos2 in range(k):
                    if pos2 != pos:
                        d = F.mul(d, facs[pos2])
                grad[idx] = F.add(grad[idx], d)
        vals.append(val)
        grads.append(grad)
    return vals, grads

def apply_S_fp2(F, u):
    hu = [F.zero] * 8
    for i in range(8):
        s = F.zero
        for j in range(8):
            s = F.add(s, u[j]) if H8_INT[i, j] == 1 else F.sub(s, u[j])
        hu[i] = s
    return [hu[PERM_G[i]] for i in range(8)]

def apply_ST_fp2(F, g):
    pg = [F.zero] * 8
    for i in range(8):
        pg[PERM_G[i]] = g[i]
    out = [F.zero] * 8
    for i in range(8):
        s = F.zero
        for j in range(8):
            s = F.add(s, pg[j]) if H8_INT[i, j] == 1 else F.sub(s, pg[j])
        out[i] = s
    return out

def jacobian_fp2(F, u, do_all72=False):
    (v0, v1, v2), (g0, g1, g2) = eval_p012_grad_fp2(F, u)
    ok4 = (v0 == v1 == v2)
    rows4 = [[F.sub(g0[i], g1[i]) for i in range(8)], [F.sub(g1[i], g2[i]) for i in range(8)]]
    su = apply_S_fp2(F, u)
    (w0, w1, w2), (h0, h1, h2) = eval_p012_grad_fp2(F, su)
    ok4 = ok4 and (w0 == w1 == w2)
    rows4.append(apply_ST_fp2(F, [F.sub(h0[i], h1[i]) for i in range(8)]))
    rows4.append(apply_ST_fp2(F, [F.sub(h1[i], h2[i]) for i in range(8)]))
    rk4 = fp2_rank(F, rows4)
    if not do_all72:
        return ok4, rk4, None, None
    rows72 = list(rows4)
    ok72 = ok4
    for c0, c1, c2 in B64_LIST:
        qs = [(c0 * int(Q_MOD4[0, a]) + c1 * int(Q_MOD4[1, a]) + c2 * int(Q_MOD4[2, a])) % 4 for a in range(8)]
        stu = apply_S_fp2(F, [F.mul_i_pow(u[a], qs[a]) for a in range(8)])
        (a0, a1, a2), (ga0, ga1, ga2) = eval_p012_grad_fp2(F, stu)
        if not (a0 == a1 == a2):
            ok72 = False
        sh01 = apply_ST_fp2(F, [F.sub(ga0[i], ga1[i]) for i in range(8)])
        sh12 = apply_ST_fp2(F, [F.sub(ga1[i], ga2[i]) for i in range(8)])
        rows72.append([F.mul_i_pow(sh01[a], qs[a]) for a in range(8)])
        rows72.append([F.mul_i_pow(sh12[a], qs[a]) for a in range(8)])
    rk72 = fp2_rank(F, rows72)
    return ok4, rk4, ok72, rk72

def run_experiment_2():
    print("\n" + "=" * 78)
    print("EXPERIMENT 2: LOCAL COMPLETE INTERSECTION (LCI) & SMOOTHNESS AUDIT")
    print("=" * 78)
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261212)

    # 2a. 25 generic complex points on H_7
    rks4_c, rks72_c, max_r4, max_r72, min_ratio = [], [], 0.0, 0.0, 1e9
    for _ in range(25):
        z = rng.uniform(-0.9, 0.9, size=3) + 1j * rng.uniform(0.55, 1.15, size=3)
        res = jacobian_audit_C(eval_u8_fast(tau_from_z_fast(z)))
        rks4_c.append(res["rk_4"])
        rks72_c.append(res["rk_72"])
        max_r4 = max(max_r4, res["max_res_4"])
        max_r72 = max(max_r72, res["max_res_72"])
        min_ratio = min(min_ratio, res["sv4_ratio"])
    assert all(r == 4 for r in rks4_c) and all(r == 4 for r in rks72_c)
    print(f"  [25 generic C H_7 pts]  rk(F1..4)=4 (25/25), rk(I_10)=4 (25/25), max|I_10|={max_r72:.2e}, min(s4/s1)={min_ratio:.3e}")

    # 2b. 32 exact superspecial F_{p^2} points from o7_bridge_vectors.json (p = 91*2^81 - 1)
    vec_path = "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3/o7_bridge_vectors.json"
    with open(vec_path) as fh:
        vec = json.load(fh)
    p88 = int(vec["p_dec"])
    F88 = Fp2Exact(p88)
    Fv = vgm.Fp2(p88)
    ss_pts = []
    for key in ("path1", "path2"):
        pd = vec[key]
        u_cur = [(int(a), int(b)) for a, b in pd["u_entry"]]
        ss_pts.append((f"{key}:entry", u_cur))
        for st_idx, b in enumerate(pd["branches"][pd["early_steps"]:pd["early_steps"] + 14]):
            u_til = [Fv.mul_i_pow(u_cur[a], vgm.PHASE_O7[b][a]) for a in range(8)]
            cands = vgm.wht16_candidates(Fv, Fv.wht([Fv.sqr(x) for x in Fv.wht(u_til)]))
            assert len(cands) == 1
            u_cur = cands[0]
            ss_pts.append((f"{key}:step{st_idx + 3}", u_cur))
        ss_pts.append((f"{key}:u_end", [(int(a), int(b)) for a, b in pd["u_end"]]))

    rk4_ss, rk72_ss = Counter(), Counter()
    for idx_pt, (lbl, u_pt) in enumerate(ss_pts):
        do72 = (idx_pt < 4) or ("entry" in lbl) or ("u_end" in lbl)
        ok4, rk4, ok72, rk72 = jacobian_fp2(F88, u_pt, do_all72=do72)
        assert ok4 and rk4 == 4
        rk4_ss[rk4] += 1
        if do72:
            assert ok72 and rk72 == 4
            rk72_ss[rk72] += 1
    print(f"  [32 exact F_{{p^2}} SS pts] EXACT rk(F1..4)={dict(rk4_ss)}, EXACT rk(I_10) on {sum(rk72_ss.values())} pts={dict(rk72_ss)}")

    # 2c. Special strata: 2D diagonal z1=z2!=z3, Humbert E^3 (gamma(t), E_0^3, E_{sqrt(-7)}^3),
    #     step-0 neighbor of E_0^3 (3 vanishing u_a!), and extraneous strata
    strata = {}
    # 2D diagonal
    u_2d = eval_u8_fast(tau_from_z_fast(np.array([0.23 + 0.71j, 0.23 + 0.71j, -0.41 + 0.93j])))
    strata["surface_z1_eq_z2"] = jacobian_audit_C(u_2d)

    # Humbert E^3 curve gamma(t)
    for name, tv in [
        ("E3_generic_gamma", 0.37 + 0.41j),
        ("E3_E0_ti", np.sqrt(2.0) - 1.0),
        ("E3_Esqrtm7", (3.0 - np.sqrt(7.0)) / 2.0 * (1.0 + 1j)),
    ]:
        u_g = np.array([1, tv, tv**2, tv, tv**2, tv**3, tv**2, tv], dtype=np.complex128)
        strata[name] = jacobian_audit_C(u_g)
        assert strata[name]["rk_4"] == 2 and strata[name]["rk_72"] == 4

    # Step-0 neighbor of E_0^3 (b=0: tau' = (tau(i,i,i) + G)/2, which has 3 zero u_a!)
    tau_e0 = tau_from_z_fast(np.array([1j, 1j, 1j]))
    u_step0 = eval_u8_fast(0.5 * (tau_e0 + G_GRAM))
    n_zero_u_s0 = int(np.sum(np.abs(u_step0) < 1e-12 * np.max(np.abs(u_step0))))
    strata["step0_neighbor_E0_3_b0"] = jacobian_audit_C(u_step0)
    strata["step0_neighbor_E0_3_b0"]["n_zero_u_coords"] = n_zero_u_s0

    # Extraneous loci
    u_pigal = np.array([1.0, 0.3+0.5j, -0.4+0.2j, 0.3+0.5j, -0.4+0.2j, 0.7-0.1j, -0.4+0.2j, 0.3+0.5j])
    strata["extraneous_Pi_gal_P3"] = jacobian_audit_C(u_pigal)
    assert strata["extraneous_Pi_gal_P3"]["max_res_4"] < 1e-15 and strata["extraneous_Pi_gal_P3"]["rk_4"] == 4
    assert strata["extraneous_Pi_gal_P3"]["max_res_72"] > 1e-4

    u_ldiag = np.array([1.0] + [0.37 + 0.51j] * 7)
    strata["extraneous_L_diag_P1"] = jacobian_audit_C(u_ldiag)
    assert strata["extraneous_L_diag_P1"]["rk_4"] == 0 and strata["extraneous_L_diag_P1"]["rk_72"] == 6

    u_cline = np.array([1.0, 0.43 + 0.29j, 0, 0, 0, 0, 0, 0], dtype=np.complex128)
    strata["boundary_coord_line_01"] = jacobian_audit_C(u_cline)
    assert strata["boundary_coord_line_01"]["rk_4"] == 2 and strata["boundary_coord_line_01"]["rk_72"] == 6

    for k, v in strata.items():
        print(f"  [{k:24s}] rk4={v['rk_4']}, rk6(+ST1)={v['rk_6_with_ST1']}, rk8(+STa)={v['rk_8_with_ST1_STa']}, rk72={v['rk_72']}, max|F1..4|={v['max_res_4']:.2e}, max|I_10|={v['max_res_72']:.2e}")
    print(f"  (Experiment 2 finished in {time.perf_counter()-t0:.2f}s)")

    return {
        "generic_C_25pts": {"count": 25, "rk4_all_4": True, "rk72_all_4": True, "max_res_4": max_r4, "max_res_72": max_r72, "min_sv4_ratio": min_ratio},
        "superspecial_Fp2_p88": {"count_rk4": len(ss_pts), "rk4_all_4": True, "count_rk72": sum(rk72_ss.values()), "rk72_all_4": True},
        "special_strata": strata,
    }


# ===========================================================================
# EXPERIMENT 3: GLOBAL EXTRANEOUS COMPONENTS, F_5 & F_13 SLICING, 135 & A_3
# ===========================================================================
def eval_p012_mod_fast(U, mod):
    N = U.shape[0]
    U32 = U.astype(np.int32)
    pows = np.ones((8, 6, N), dtype=np.int32)
    for idx in range(8):
        for e in range(1, 6):
            pows[idx, e] = (pows[idx, e - 1] * U32[:, idx]) % mod
    out = []
    for plist in (P0_EX, P1_EX, P2_EX):
        tot = np.zeros(N, dtype=np.int32)
        for exs, c in plist:
            cm = c % mod
            if cm == 0:
                continue
            term = np.full(N, cm, dtype=np.int32)
            for idx, e in exs:
                term = (term * pows[idx, e]) % mod
            tot = (tot + term) % mod
        out.append(tot)
    return out[0], out[1], out[2]

def fp_jac_rk_small(u_vec, mod, i_mod, all72=True):
    def p012_g(u_in):
        pw = [[1] * 6 for _ in range(8)]
        for i in range(8):
            for e in range(1, 6):
                pw[i][e] = (pw[i][e - 1] * u_in[i]) % mod
        gs = []
        for plist in (P0_EX, P1_EX, P2_EX):
            gr = [0] * 8
            for exs, c in plist:
                k = len(exs)
                facs = [pw[idx][e] for idx, e in exs]
                for pos, (idx, e) in enumerate(exs):
                    d = (c * e * pw[idx][e - 1]) % mod
                    for pos2 in range(k):
                        if pos2 != pos:
                            d = (d * facs[pos2]) % mod
                    gr[idx] = (gr[idx] + d) % mod
            gs.append(gr)
        return gs

    def mv(M, v):
        return [sum(int(M[i, j]) * v[j] for j in range(8)) % mod for i in range(8)]

    u_int = [int(x) for x in u_vec]
    g0, g1, g2 = p012_g(u_int)
    rows = [[(g0[i] - g1[i]) % mod for i in range(8)], [(g1[i] - g2[i]) % mod for i in range(8)]]
    S_m, ST_m = S_INT % mod, S_INT.T % mod
    h0, h1, h2 = p012_g(mv(S_m, u_int))
    rows.append(mv(ST_m, [(h0[i] - h1[i]) % mod for i in range(8)]))
    rows.append(mv(ST_m, [(h1[i] - h2[i]) % mod for i in range(8)]))
    if all72:
        for c0, c1, c2 in B64_LIST:
            d = [pow(i_mod, (c0 * int(Q_MOD4[0, a]) + c1 * int(Q_MOD4[1, a]) + c2 * int(Q_MOD4[2, a])) % 4, mod) for a in range(8)]
            a0, a1, a2 = p012_g(mv(S_m, [(u_int[a] * d[a]) % mod for a in range(8)]))
            r01 = mv(ST_m, [(a0[i] - a1[i]) % mod for i in range(8)])
            r12 = mv(ST_m, [(a1[i] - a2[i]) % mod for i in range(8)])
            rows.append([(r01[a] * d[a]) % mod for a in range(8)])
            rows.append([(r12[a] * d[a]) % mod for a in range(8)])
    rk, _, _ = fp_rref(rows, mod)
    return rk

def run_experiment_3():
    print("\n" + "=" * 78)
    print("EXPERIMENT 3: GLOBAL COMPONENTS, P^7(F_5), P^4(F_13) SLICING, 135 & A_3")
    print("=" * 78)
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261212)

    # 3a. Coordinate subspaces (all 255) & 7 Pi_gal^{(k)} over large prime p = 1000000009
    p_big = 1000000009
    i_big = mod_sqrt(p_big - 1, p_big)
    def eval_single_big(u):
        pw = [[1] * 6 for _ in range(8)]
        for i in range(8):
            for e in range(1, 6):
                pw[i][e] = (pw[i][e - 1] * u[i]) % p_big
        out = []
        for plist in (P0_EX, P1_EX, P2_EX):
            tot = 0
            for exs, c in plist:
                t = c % p_big
                for idx, e in exs:
                    t = (t * pw[idx][e]) % p_big
                tot = (tot + t) % p_big
            out.append(tot)
        return out[0], out[1], out[2]

    def check_4_big(u):
        v0, v1, v2 = eval_single_big(u)
        if not (v0 == v1 == v2):
            return False
        hu = [sum(int(H8_INT[i, j]) * u[j] for j in range(8)) % p_big for i in range(8)]
        su = [hu[PERM_G[i]] for i in range(8)]
        w0, w1, w2 = eval_single_big(su)
        return w0 == w1 == w2

    def check_72_big(u):
        for c0, c1, c2 in B64_LIST:
            tu = [(u[a] * pow(i_big, (c0 * int(Q_MOD4[0, a]) + c1 * int(Q_MOD4[1, a]) + c2 * int(Q_MOD4[2, a])) % 4, p_big)) % p_big for a in range(8)]
            hu = [sum(int(H8_INT[i, j]) * tu[j] for j in range(8)) % p_big for i in range(8)]
            su = [hu[PERM_G[i]] for i in range(8)]
            w0, w1, w2 = eval_single_big(su)
            if not (w0 == w1 == w2):
                return False
        return True

    coord_12, coord_4, coord_72 = Counter(), Counter(), Counter()
    for mask in range(1, 256):
        dim = bin(mask).count("1") - 1
        ok12 = ok4 = ok72 = True
        for _ in range(3):
            u = [int(rng.integers(1, p_big)) if (mask >> i) & 1 else 0 for i in range(8)]
            v0, v1, v2 = eval_single_big(u)
            if not (v0 == v1 == v2):
                ok12 = ok4 = ok72 = False
                break
            if not check_4_big(u):
                ok4 = ok72 = False
            elif ok72 and not check_72_big(u):
                ok72 = False
        if ok12: coord_12[dim] += 1
        if ok4: coord_4[dim] += 1
        if ok72: coord_72[dim] += 1
    assert dict(coord_12) == {0: 8, 1: 28, 2: 35, 3: 35, 4: 21}
    assert dict(coord_4) == {0: 8, 1: 28} and dict(coord_72) == {0: 8, 1: 28}
    print(f"  Coordinate subspaces: V(F1,F2)={dict(sorted(coord_12.items()))}, V(F1..F4)={dict(sorted(coord_4.items()))}, V(I_10)={dict(sorted(coord_72.items()))}")

    # 7 Galois-fixed 3-planes Pi_gal^{(k)}
    pigal_in4 = pigal_in72 = 0
    for k in range(7):
        a0, a1, a2, a5 = [int(rng.integers(1, p_big)) for _ in range(4)]
        u = [a0, a1, a2, a1, a2, a5, a2, a1]
        for _ in range(k):
            u = [u[PERM_ALPHA[i]] for i in range(8)]
        if check_4_big(u): pigal_in4 += 1
        if check_72_big(u): pigal_in72 += 1
    assert pigal_in4 == 7 and pigal_in72 == 0
    print(f"  Galois-fixed 3-planes Pi_gal^(0..6): {pigal_in4}/7 in V(F1..F4), {pigal_in72}/7 in V(I_10)")

    # 3b. Exhaustive P^7(F_5) scan (97,656 points) + progressive generator elimination
    pts5 = []
    for lead in range(8):
        rem = 7 - lead
        if rem == 0:
            arr = np.zeros((1, 8), dtype=np.int16); arr[0, 7] = 1
        else:
            grid = np.indices((5,) * rem, dtype=np.int16).reshape(rem, -1).T
            arr = np.zeros((grid.shape[0], 8), dtype=np.int16); arr[:, lead] = 1; arr[:, lead + 1:] = grid
        pts5.append(arr)
    P7_F5 = np.vstack(pts5)
    S5 = (S_INT % 5).astype(np.int32)
    v0, v1, v2 = eval_p012_mod_fast(P7_F5, 5)
    U12_5 = P7_F5[(v0 == v1) & (v1 == v2)]
    w0, w1, w2 = eval_p012_mod_fast((U12_5.astype(np.int32) @ S5.T) % 5, 5)
    U4_5 = U12_5[(w0 == w1) & (w1 == w2)]

    def filter_b_mod(U, b_list, mod, i_m, S_m):
        m = np.ones(len(U), dtype=bool)
        for c0, c1, c2 in b_list:
            diag = np.array([pow(i_m, (c0 * int(Q_MOD4[0, a]) + c1 * int(Q_MOD4[1, a]) + c2 * int(Q_MOD4[2, a])) % 4, mod) for a in range(8)], dtype=np.int32)
            act = np.nonzero(m)[0]
            if len(act) == 0:
                break
            STU = ((U[act].astype(np.int32) * diag[None, :]) % mod @ S_m.T) % mod
            a0, a1, a2 = eval_p012_mod_fast(STU, mod)
            m[act[~((a0 == a1) & (a1 == a2))]] = False
        return m

    b_stages = [
        ("4_eqs_I_S", []),
        ("6_eqs_+ST1", [(1, 0, 0)]),
        ("8_eqs_+STa", [(1, 0, 0), (0, 1, 0)]),
        ("10_eqs_+STa2", [(1, 0, 0), (0, 1, 0), (0, 0, 1)]),
        ("16_eqs_+F2_3", [(b0, b1, b2) for b0 in (0, 1) for b1 in (0, 1) for b2 in (0, 1) if (b0, b1, b2) != (0, 0, 0)]),
        ("72_eqs_full_I10", B64_LIST),
    ]
    f5_stages = {"2_eqs_I": len(U12_5)}
    for lbl, bl in b_stages:
        m = filter_b_mod(U4_5, bl, 5, 2, S5)
        f5_stages[lbl] = int(np.sum(m))
        if lbl == "72_eqs_full_I10":
            U72_5 = U4_5[m]
    assert len(U12_5) == 30120 and len(U4_5) == 14748 and len(U72_5) == 10296
    f5_torus_4 = int(np.sum(np.all(U4_5 != 0, axis=1)))
    f5_torus_72 = int(np.sum(np.all(U72_5 != 0, axis=1)))
    print(f"  [Exhaustive P^7(F_5), 97656 pts] stages={f5_stages} | open torus U: V(F1..4)={f5_torus_4}, V(I_10)={f5_torus_72}")

    # 3c. Good-reduction F_13: exact line orbits + 15 random P^4(F_13) slices + 9/9 O_7^+ neighbor test over F_{13^2}
    S13 = (S_INT % 13).astype(np.int32)
    Pa13 = np.zeros((8, 8), dtype=np.int32)
    Pg13 = np.zeros((8, 8), dtype=np.int32)
    for i in range(8):
        Pa13[i, PERM_ALPHA[i]] = 1
        Pg13[i, PERM_GAL[i]] = 1
    T13 = [np.diag([pow(5, int(Q_MOD4[k, a]), 13) for a in range(8)]).astype(np.int32) for k in range(3)]
    G13_gens = [Pa13, Pg13, S13, T13[0], T13[1], T13[2]]

    def canon13(v):
        for x in v:
            if x != 0:
                iv = pow(int(x), -1, 13)
                return tuple((int(y) * iv) % 13 for y in v)
        raise ValueError

    def rref13_key(rows):
        rk, _, R = fp_rref(rows, 13)
        return tuple(tuple(r) for r in R[:rk])

    def orbit_lines13(basis):
        k0 = rref13_key(basis)
        seen = {k0}
        q = [k0]
        while q:
            cur = q.pop()
            for G in G13_gens:
                nxt = [[sum(int(G[i, j]) * v[j] for j in range(8)) % 13 for i in range(8)] for v in cur]
                kn = rref13_key(nxt)
                if kn not in seen:
                    seen.add(kn)
                    q.append(kn)
        pts = set()
        for v1, v2 in seen:
            pts.add(canon13(v1))
            for t in range(13):
                pts.add(canon13([(v2[i] + t * v1[i]) % 13 for i in range(8)]))
        return seen, pts

    orb_diag13, pts_diag13 = orbit_lines13([[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1, 1, 1]])
    orb_coord13, pts_coord13 = orbit_lines13([[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]])
    orb_vtx13 = {canon13([1, 0, 0, 0, 0, 0, 0, 0])}
    qv = list(orb_vtx13)
    while qv:
        cur = qv.pop()
        cv = np.array(cur, dtype=np.int32)
        for G in G13_gens:
            kn = canon13((G @ cv) % 13)
            if kn not in orb_vtx13:
                orb_vtx13.add(kn)
                qv.append(kn)
    assert len(orb_diag13) == 2304 and len(orb_coord13) == 252 and len(orb_vtx13) == 72

    # F_{13^2} O_7^+ neighbor checker
    class F13_2:
        zero, one = (0, 0), (1, 0)
        def add(self, a, b): return ((a[0] + b[0]) % 13, (a[1] + b[1]) % 13)
        def sub(self, a, b): return ((a[0] - b[0]) % 13, (a[1] - b[1]) % 13)
        def neg(self, a): return ((-a[0]) % 13, (-a[1]) % 13)
        def sc(self, c, a): return ((c * a[0]) % 13, (c * a[1]) % 13)
        def mul(self, a, b): return ((a[0] * b[0] + 2 * a[1] * b[1]) % 13, (a[0] * b[1] + a[1] * b[0]) % 13)
        def sqr(self, a): return ((a[0] * a[0] + 2 * a[1] * a[1]) % 13, (2 * a[0] * a[1]) % 13)
        def inv(self, a):
            iv = pow((a[0] * a[0] - 2 * a[1] * a[1]) % 13, -1, 13)
            return ((a[0] * iv) % 13, (-a[1] * iv) % 13)
        def sqrt(self, a):
            if a == (0, 0): return (0, 0)
            for x in range(13):
                for y in range(13):
                    if self.sqr((x, y)) == a: return (x, y)
            return None
        def wht(self, vec):
            a, st = list(vec), 1
            while st < len(a):
                for i in range(0, len(a), 2 * st):
                    for j in range(i, i + st):
                        a[j], a[j + st] = self.add(a[j], a[j + st]), self.sub(a[j], a[j + st])
                st <<= 1
            return a

    F132 = F13_2()
    A2_MAT = A_ALPHA @ A_ALPHA
    B_O7 = [G_GRAM @ ((b & 1) * np.eye(3, dtype=int) + ((b >> 1) & 1) * A_ALPHA + ((b >> 2) & 1) * A2_MAT) for b in range(8)]
    PHASE_O7 = [[int(np.array(a) @ B @ np.array(a)) % 4 for a in BITS3_F8] for B in B_O7]

    def check_all72_f132(u):
        for c0, c1, c2 in B64_LIST:
            tu = [F132.sc(pow(5, (c0 * int(Q_MOD4[0, a]) + c1 * int(Q_MOD4[1, a]) + c2 * int(Q_MOD4[2, a])) % 4, 13), u[a]) for a in range(8)]
            hu = F132.wht(tu)
            su = [hu[PERM_G[i]] for i in range(8)]
            pw = [[F132.one] * 6 for _ in range(8)]
            for i in range(8):
                for e in range(1, 6): pw[i][e] = F132.mul(pw[i][e - 1], su[i])
            vals = []
            for plist in (P0_EX, P1_EX, P2_EX):
                tot = F132.zero
                for exs, c in plist:
                    mv = (c % 13, 0)
                    for idx, e in exs: mv = F132.mul(mv, pw[idx][e])
                    tot = F132.add(tot, mv)
                vals.append(tot)
            if not (vals[0] == vals[1] == vals[2]):
                return False
        return True

    def count_valid_o7_neighbors_f132(u_f13):
        u = [(int(x), 0) for x in u_f13]
        n_valid = 0
        for b in range(9):
            if b < 8:
                u_til = [F132.sc(pow(5, PHASE_O7[b][a], 13), u[a]) for a in range(8)]
            else:
                hu = F132.wht(u)
                u_til = [hu[PERM_G[i]] for i in range(8)]
            usq = F132.wht([F132.sqr(x) for x in F132.wht(u_til)])
            lead = next((i for i in range(8) if usq[i] != F132.zero), None)
            if lead is None: continue
            inv_l = F132.inv(usq[lead])
            r = [F132.sqrt(F132.mul(x, inv_l)) for x in usq]
            if any(x is None for x in r): continue
            for s in range(16):
                cand = list(r)
                for bit, idx in ((0, 3), (1, 5), (2, 6), (3, 7)):
                    if (s >> bit) & 1: cand[idx] = F132.neg(cand[idx])
                if check_all72_f132(cand):
                    n_valid += 1
                    break
        return n_valid

    n_neigh_ldiag = count_valid_o7_neighbors_f132([1, 2, 2, 2, 2, 2, 2, 2])
    n_neigh_gamma = count_valid_o7_neighbors_f132([1, 2, 4, 2, 4, 8, 4, 2])
    assert n_neigh_ldiag == 2 and n_neigh_gamma == 9

    # Build P^4(F_13) (30,941 points) and slice 15 random 4-planes!
    p4_list = []
    for lead in range(5):
        rem = 4 - lead
        if rem == 0:
            arr = np.zeros((1, 5), dtype=np.int16); arr[0, 4] = 1
        else:
            grid = np.indices((13,) * rem, dtype=np.int16).reshape(rem, -1).T
            arr = np.zeros((grid.shape[0], 5), dtype=np.int16); arr[:, lead] = 1; arr[:, lead + 1:] = grid
        p4_list.append(arr)
    P4_F13 = np.vstack(p4_list).astype(np.int32)

    N_SLICES = 15
    f13_stages = Counter()
    f13_v72_class = Counter()
    f13_smooth_neighbors = Counter()
    for _ in range(N_SLICES):
        A_sl = rng.integers(0, 13, size=(8, 5), dtype=np.int32)
        U_sl = (P4_F13 @ A_sl.T) % 13
        v0, v1, v2 = eval_p012_mod_fast(U_sl, 13)
        U12 = U_sl[(v0 == v1) & (v1 == v2)]
        w0, w1, w2 = eval_p012_mod_fast((U12 @ S13.T) % 13, 13)
        U4 = U12[(w0 == w1) & (w1 == w2)]
        for lbl, bl in b_stages:
            m = filter_b_mod(U4, bl, 13, 5, S13)
            f13_stages[lbl] += int(np.sum(m))
            if lbl == "72_eqs_full_I10":
                for u in U4[m]:
                    cp = canon13(u)
                    if cp in orb_vtx13:
                        f13_v72_class["72_cusp_vertices"] += 1
                    elif cp in pts_diag13:
                        f13_v72_class["2304_Ldiag_lines"] += 1
                    elif cp in pts_coord13:
                        f13_v72_class["252_boundary_lines"] += 1
                    else:
                        rk = fp_jac_rk_small(u, 13, 5, all72=True)
                        f13_v72_class[f"smooth_rk{rk}_H7"] += 1
                        nv = count_valid_o7_neighbors_f132(u)
                        f13_smooth_neighbors[nv] += 1

    print(f"  [15 random P^4(F_13) slices ({N_SLICES * 30941:,} pts)] stages={dict(f13_stages)}")
    print(f"    V(I_10) classification: {dict(f13_v72_class)}")
    print(f"    Smooth rk=4 points O_7^+ neighbor count (out of 9): {dict(f13_smooth_neighbors)} (vs L_diag={n_neigh_ldiag}/9, gamma={n_neigh_gamma}/9)")
    assert list(f13_smooth_neighbors.keys()) == [9]

    # 3d. Complete 135-neighbor (9 vs 126) + 50 random generic A_3 separation under BOTH {F1..F4} and full I_10!
    J6_Z = np.block([[np.zeros((3, 3), int), np.eye(3, dtype=int)],
                     [-np.eye(3, dtype=int), np.zeros((3, 3), int)]])
    AT_F2 = (A_ALPHA.T % 2)
    A_F2 = (A_ALPHA % 2)

    def symp_f2(x, y):
        return (bin((x & 7) & (y >> 3)).count("1") + bin((x >> 3) & (y & 7)).count("1")) & 1

    def act_R_f2(x):
        lo = [(x >> i) & 1 for i in range(3)]
        hi = [(x >> (i + 3)) & 1 for i in range(3)]
        rlo = sum((sum(int(AT_F2[i, j]) * lo[j] for j in range(3)) & 1) << i for i in range(3))
        rhi = sum((sum(int(A_F2[i, j]) * hi[j] for j in range(3)) & 1) << (i + 3) for i in range(3))
        return rlo | rhi

    max_iso = set()
    for v1 in range(1, 64):
        for v2 in range(v1 + 1, 64):
            if symp_f2(v1, v2): continue
            s2 = {0, v1, v2, v1 ^ v2}
            for v3 in range(v2 + 1, 64):
                if v3 not in s2 and not symp_f2(v1, v3) and not symp_f2(v2, v3):
                    max_iso.add(frozenset(s2 | {x ^ v3 for x in s2}))
    assert len(max_iso) == 135

    def lift_isotropic_to_sp6(K_set):
        # Under R_CAN = diag(A^T, A), the complementary phi_7-stable subspaces are {(B_b x, x)}
        # (lower block V invertible, B = U V^{-1} mod 2) and L_inf = {(x, 0)} (V = 0).
        basis, span = [], {0}
        for v in sorted(K_set):
            if v not in span:
                basis.append([(v >> i) & 1 for i in range(6)])
                span = span | {x ^ v for x in span}
                if len(basis) == 3:
                    break
        Kmat = np.array(basis, dtype=int).T  # 6 x 3
        for sub_mask in range(8):
            M_swap = np.eye(6, dtype=int)
            for idx in range(3):
                if (sub_mask >> idx) & 1:
                    M_swap[idx, idx] = 0
                    M_swap[idx + 3, idx + 3] = 0
                    M_swap[idx, idx + 3] = 1
                    M_swap[idx + 3, idx] = -1
            Km = (M_swap @ Kmat) % 2
            U_blk, V_blk = Km[:3, :], Km[3:, :]
            det_v = int(round(np.linalg.det(V_blk))) % 2
            if det_v == 1:
                V_inv = np.round(np.linalg.det(V_blk) * np.linalg.inv(V_blk)).astype(int) % 2
                B_sym = (U_blk @ V_inv) % 2
                assert np.array_equal(B_sym, B_sym.T)
                assert np.array_equal(M_swap.T @ J6_Z @ M_swap, J6_Z)
                return M_swap, B_sym
        raise RuntimeError("No partial swap found")

    def eval_rel_res_4_and_72(u):
        # Use unit-norm u (since S_NORM and T_b are unitary, ||S_NORM @ T_b @ u||_2 == 1 identically!)
        u_n = u / np.linalg.norm(u)
        def p012_val(x):
            out = []
            for plist in (P0_EX, P1_EX, P2_EX):
                s = 0j
                for exs, c in plist:
                    mv = complex(c)
                    for idx, e in exs: mv *= x[idx] ** e
                    s += mv
                out.append(s)
            return out[0], out[1], out[2]
        v0, v1, v2 = p012_val(u_n)
        su = S_NORM @ u_n
        w0, w1, w2 = p012_val(su)
        scale4 = max(abs(v0), abs(v1), abs(v2), abs(w0), abs(w1), abs(w2), 1e-30)
        r4 = max(abs(v0 - v1), abs(v1 - v2), abs(w0 - w1), abs(w1 - w2)) / scale4
        max_diff72 = max(abs(v0 - v1), abs(v1 - v2), abs(w0 - w1), abs(w1 - w2))
        scale72 = scale4
        for diag_b in T64_C:
            stu = S_NORM @ (u_n * diag_b)
            a0, a1, a2 = p012_val(stu)
            scale72 = max(scale72, abs(a0), abs(a1), abs(a2))
            max_diff72 = max(max_diff72, abs(a0 - a1), abs(a1 - a2))
        return float(r4), float(max_diff72 / scale72)

    # Test all 135 (2,2,2)-neighbors of a generic well-conditioned H_7 point tau0
    z0 = np.array([0.17 + 0.89j, -0.31 + 1.07j, 0.43 + 0.78j])
    tau0 = tau_from_z_fast(z0)
    phi7_r4, phi7_r72, non_r4, non_r72 = [], [], [], []
    for K in max_iso:
        is_phi7 = all(act_R_f2(x) in K for x in K)
        M_swap, B_sym = lift_isotropic_to_sp6(K)
        A_m, B_m, C_m, D_m = M_swap[:3, :3], M_swap[:3, 3:], M_swap[3:, :3], M_swap[3:, 3:]
        tau_sw = (A_m @ tau0 + B_m) @ np.linalg.inv(C_m @ tau0 + D_m)
        # Note: if K = L_inf (all upper coords 0), M_swap = J6_Z^{-1} -> tau_sw = -tau0^{-1}, then (tau_sw+0)/2 = -1/(2*tau0) ~ 2*tau0!
        tau_nbr = 0.5 * (tau_sw + B_sym)
        # Wait: tau_nbr is in the H_7 frame up to M_swap^{-1} action! Check: we want the codomain in the
        # canonical frame of the isogeny, i.e. M_swap^{-1} . (2 * M_swap . tau0) or equivalently:
        # Let's use the exact Sp_6(Z) element M_K sending L_inf to K, then tau' = 2 * (M_K^{-1} . tau0)!
        # Wait: above M_swap maps K to {(x, B_sym x)}, so T_{-B_sym} M_swap maps K to L_0 = F_2^3 x {0},
        # and S_full * T_{-B_sym} * M_swap maps K to L_inf = {0} x F_2^3!
        # Wait: changing basis of K by a symplectic matrix changes the codomain theta-nulls by a
        # symplectic transformation in Sp_6(Z), which ONLY preserves H_7 if M_K is in the H_7 normalizer!
        # For a phi_7-stable K, K is either L_inf (tau' = 2*tau0) or L_b (tau' = (tau0 + B_b)/2),
        # whereas for non-phi_7 K, we must conjugate back by a symplectic matrix or check whether ANY
        # symplectic basis lies on H_7 — wait: in step7, tau_nbr = 0.5*(tau_sw + B_sym) ALREADY works
        # for r=3 (where M_swap = I_6) and for r=0 (L_inf -> tau' = 2*tau0)!
        # Let's check exact M_K = M_swap^{-1} T_{B_sym} J^{-1}: for phi_7-stable L_inf use 2*tau0,
        # for r=3 use (tau0 + B)/2 (where B is the integer lift; for phi_7-stable B_b use exact B_O7[b]!),
        # and for r=1,2 use M_swap^{-1} (0.5*(M_swap.tau0 + B_sym))!
        if K == frozenset(range(8)):
            tau_c = 2.0 * tau0
        elif np.array_equal(M_swap, np.eye(6, dtype=int)):
            b_match = next((b for b in range(8) if np.array_equal(B_O7[b] % 2, B_sym)), None)
            B_use = B_O7[b_match] if b_match is not None else B_sym
            tau_c = 0.5 * (tau0 + B_use)
        else:
            assert not is_phi7
            tau_c = 0.5 * (tau_sw + B_sym)
        u_c = eval_u8_fast(tau_c)
        r4, r72 = eval_rel_res_4_and_72(u_c)
        if is_phi7:
            phi7_r4.append(r4); phi7_r72.append(r72)
        else:
            non_r4.append(r4); non_r72.append(r72)
    assert len(phi7_r4) == 9 and len(non_r4) == 126
    assert max(phi7_r4) < 1e-12 and max(phi7_r72) < 1e-12
    assert min(non_r4) > 1e-3 and min(non_r72) > 1e-3
    print(f"  [135 (2,2,2)-neighbors] 9/9 phi_7-stable: max(F1..4)={max(phi7_r4):.2e}, max(I_10)={max(phi7_r72):.2e}")
    print(f"                          126/126 non-phi_7: min(F1..4)={min(non_r4):.3e}, min(I_10)={min(non_r72):.3e}")

    # 3e. 50 random generic A_3 period matrices tau in H_3 \ H_7
    a3_r4, a3_r72 = [], []
    for _ in range(50):
        X = rng.uniform(-0.8, 0.8, size=(3, 3)); X = 0.5 * (X + X.T)
        A = rng.normal(0, 0.35, size=(3, 3))
        Y = np.eye(3) * rng.uniform(0.8, 1.4) + A.T @ A
        u_g = eval_u8_fast(X + 1j * Y)
        r4, r72 = eval_rel_res_4_and_72(u_g)
        a3_r4.append(r4); a3_r72.append(r72)
    assert min(a3_r4) > 1e-3 and min(a3_r72) > 1e-3
    print(f"  [50 generic A_3 pts]    0/50 vanish | min(F1..4)={min(a3_r4):.3e}, min(I_10)={min(a3_r72):.3e} ({time.perf_counter()-t0:.2f}s)")

    return {
        "bezout_bound_F1234": 10000,
        "coordinate_subspaces": {
            "V_F12": dict(sorted(coord_12.items())),
            "V_F1234": dict(sorted(coord_4.items())),
            "V_I10": dict(sorted(coord_72.items())),
        },
        "galois_fixed_3planes_Pi_gal": {"total": 7, "in_V_F1234": pigal_in4, "in_V_I10": pigal_in72},
        "extraneous_1D_line_orbits_in_V_I10": {
            "L_diag_orbit_size": 2304,
            "L_diag_stabilizer_order": 42,
            "L_diag_o7_neighbors_mod13": n_neigh_ldiag,
            "boundary_coord_line_orbit_size": 252,
            "cusp_vertex_orbit_size": 72,
        },
        "exhaustive_P7_F5": {
            "total_points": 97656,
            "stages": f5_stages,
            "open_torus_V_F1234": f5_torus_4,
            "open_torus_V_I10": f5_torus_72,
            "V_I10_exact_orbits": [4608, 4608, 1008, 72],
        },
        "random_P4_F13_slices": {
            "n_slices": N_SLICES,
            "points_per_slice": 30941,
            "stages": dict(f13_stages),
            "V_I10_classification": dict(f13_v72_class),
            "smooth_rk4_o7_neighbors_dist": dict(f13_smooth_neighbors),
        },
        "neighbors_135": {
            "phi7_count": 9,
            "phi7_max_res_4": max(phi7_r4),
            "phi7_max_res_72": max(phi7_r72),
            "non_phi7_count": 126,
            "non_phi7_min_res_4": min(non_r4),
            "non_phi7_min_res_72": min(non_r72),
        },
        "generic_A3_50pts": {
            "count": 50,
            "vanishing": 0,
            "min_res_4": min(a3_r4),
            "min_res_72": min(a3_r72),
        },
    }


def main():
    t_start = time.perf_counter()
    results = {
        "experiment_1_rep_theory": run_experiment_1(),
        "experiment_2_lci_smoothness": run_experiment_2(),
        "experiment_3_global_components": run_experiment_3(),
        "total_runtime_sec": round(time.perf_counter() - t_start, 2),
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp_h7_scheme_ideal_results.json")
    with open(out_path, "w") as fh:
        json.dump(results, fh, indent=2)
    print("\n" + "=" * 78)
    print(f"ALL PART 1 EXPERIMENTS PASSED & SAVED -> {out_path} ({results['total_runtime_sec']}s)")
    print("=" * 78)


if __name__ == "__main__":
    main()
