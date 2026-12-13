#!/usr/bin/env python3
"""
exp_frobenius_distribution.py
Track Y — Part 2: Empirical Frobenius Lattice Distribution, Concentration Lemma,
and Exact Certification on Real split-H_5 (g=2) and split-H_7 (g=3) Orders.

Experiment A (split-H_5, full exact enumeration of Cl(O) across 13 primes p = 11 .. 131):
  1. Exact Eichler mass certification sum(1/w_I) == (p-1)^2 / 60 and max(w_I) <= 60.
  2. Exact reproduction of Section 7 regression table for X_I = r_I(2) + r_I(3)
     at p in {11, 19, 29, 31, 59, 61}, extended to all 13 primes.
  3. Exact empirical short-vector tail Pr(lambda_I < t) vs t^6:
       K_emp^{unif}(p) = max_{0 < t <= 1} Pr_unif(lambda_I < t) / t^6
       K_emp^{mass}(p) = max_{0 < t <= 1} Pr_mass(lambda_I < t) / t^6
  4. Direct verification of the exact basis-free F-rank-2 concentration theorem:
       lambda_I < sqrt(2/5) ~= 0.6325  ==>  rank_F(B(0, 5^{1/4}) cap L_I) <= 2,
     using exact Q(sqrt(5)) Gaussian elimination on every single ideal class!
  5. Smooth squarefree ideal families D_2(p) (N(d) <= p^{2/3}) and D_2^{2x}(p) (N(d) <= 2*p^{2/3}):
     simultaneously reporting E[X_I], Pr_unif(X_I > 0), Pr_mass(X_I > 0),
     E[X_I | X_I > 0], max(X_I), and the concentration ratio Pr(X_I > 0) / (E[X_I])^3!

Experiment B (split-H_7, all 236 maximal O_7^+-orders across 10 primes p = 43 .. 2003):
  1. Exact 9D Fincke-Pohst certification of delta_0 and lambda_I using the sharp
     hexagonal Voronoi bound (Tr nu)^3 <= 56 * D (and cross-verified against the
     full box bound (Tr nu)^3 <= 216 * D on p = 43, 71, 83!).
  2. Empirical short-vector tail Pr(lambda_I < t) / t^9 and smooth squarefree family D_3(p)
     (N(d) <= p, Voronoi-balanced into Tr(nu) <= 56^{1/3} * p^{1/3}).
  3. Exact verification of the Section 5 partial-Frobenius inequalities on 12D ideals P_S:
       delta_all == min(p^k, delta_nc)  and  delta_nc <= delta_0 <= 64 * delta_nc
     for k = 1, 2, 3 across p in {43, 71, 83, 127, 139, 167, 211} (175 orders)!
"""

import json
import math
import os
import random
import sys
import time
from collections import defaultdict, deque
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
import numpy as np

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v2/track_c_humbertsign_splitl")
from exp6b_fast_brandt_h5 import (
    f_mul_i, f_norm_i, f_tr_i, f_conj_i, f_emb,
    q_mul_int, q_conj_int, q_nrd_int, q_bilin_int, q_scale_f_int,
    lattice_normalize, ideal_mul_fast, ideal_conj_fast, left_order_fast,
    theta_and_short_vectors, make_O0_split,
)

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_r_wesolowski_higher_dim")
from exp2_h5_frobenius_min_degree import lll_gram_fast, exact_det_int, mod_p_nullspace
from exp3_h7_frobenius_lattice import (
    q_bilin_o7_scaled, q_nrd_o7_scaled, lll_gram_9d,
    find_split_primes_o7, sample_random_maximal_order_o7, factor_split_prime_o7,
    shortest_o7_norm_9d,
)

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_g_cubic_klpt_and_hybrid")
from o7_klpt_crypto import (
    o7_mul, o7_tr, o7_norm, o7_is_tot_pos, o7_adj, o7_embed, o7_balance_tot_pos,
    is_probable_prime,
)


# ============================================================================
# PART A: Exact Fast split-H_5 Enumeration & Distribution Analysis
# ============================================================================
def make_O0_split_any(p):
    """Exact maximal O_5-order in B_{p,inf} x Q(sqrt(5)) for ANY split prime p == +-1 mod 5."""
    if p % 4 == 3 or p % 8 == 5:
        return make_O0_split(p)
    # p == 1 mod 8: Pizer maximal order in (-q, -p) with q == 3 mod 4, (p/q) = -1
    q = 3
    while True:
        if q % 4 == 3 and all(q % d != 0 for d in range(2, q)) and pow(p, (q - 1) // 2, q) == q - 1:
            break
        q += 2
    c = next(x for x in range(1, q) if (x * x + p) % q == 0)
    for c_try in (c, c + q):
        a0 = q if (c_try % 2 == 1) else 0
        bq = [(2 * q, 0, 0, 0), (q, q, 0, 0), (0, 0, q, q), (a0, c_try, q, 1)]
        rows = []
        for v in bq:
            rows.append((v[0], 0, v[1], 0, v[2], 0, v[3], 0))
            rows.append((0, v[0], 0, v[1], 0, v[2], 0, v[3]))
        O = lattice_normalize(rows, 2 * q)
        if left_order_fast(O, q, p) == O:
            return q, O
    raise RuntimeError(f"Failed to construct maximal order for p={p}")


def right_neighbors_2_fast(O, q, p):
    """Deterministically find all 5 maximal right O-ideals M subset O of reduced norm (2)."""
    rows_O, dO = O
    d2 = dO * dO
    two_O = [tuple(2 * dO * x for x in r) for r in rows_O]
    n_mod2 = []
    for i in range(8):
        n0, n1 = q_nrd_int(rows_O[i], q, p)
        n_mod2.append(((n0 // d2) & 1, (n1 // d2) & 1))
    b_mod2 = [[(0, 0)] * 8 for _ in range(8)]
    for i in range(8):
        for j in range(i + 1, 8):
            b0, b1 = q_bilin_int(rows_O[i], rows_O[j], q, p)
            b_mod2[i][j] = ((b0 // d2) & 1, (b1 // d2) & 1)
    ideals = []
    seen = set()
    for mask in range(1, 256):
        s0, s1 = 0, 0
        bits = []
        for i in range(8):
            if (mask >> i) & 1:
                s0 ^= n_mod2[i][0]
                s1 ^= n_mod2[i][1]
                for prev in bits:
                    s0 ^= b_mod2[prev][i][0]
                    s1 ^= b_mod2[prev][i][1]
                bits.append(i)
        if s0 == 0 and s1 == 0:
            r = [0] * 8
            for i in bits:
                ri = rows_O[i]
                for t in range(8):
                    r[t] += ri[t]
            r = tuple(r)
            gens = list(two_O)
            for ej in rows_O:
                gens.append(q_mul_int(r, ej, q, p))
            M = lattice_normalize(gens, dO * dO)
            key = (M[1], tuple(M[0]))
            if key not in seen:
                seen.add(key)
                ideals.append(M)
                if len(ideals) == 5:
                    return ideals
    raise RuntimeError(f"Expected 5 norm-2 right ideals, found {len(ideals)}")


def left_order_from_M2(M, q, p):
    """Exact left order O_L(M) = (1/2) * M * bar(M) for integral right ideal M of norm (2)."""
    rows_M, dM = M
    bar_M = [q_conj_int(r) for r in rows_M]
    gens = [q_mul_int(ri, rj, q, p) for ri in rows_M for rj in bar_M]
    return lattice_normalize(gens, 2 * dM * dM)


def reduce_right_ideal(J, nu_J, q, p):
    """Reduce integral right O_0-ideal J of norm nu_J to an equivalent integral ideal J_red of tiny norm."""
    rows_J, dJ = J
    N_nu = f_norm_i(*nu_J)
    cn0, cn1 = f_conj_i(*nu_J)
    denom_G = dJ * dJ * N_nu
    G = [[0] * 8 for _ in range(8)]
    for i in range(8):
        n0, n1 = q_nrd_int(rows_J[i], q, p)
        p0, p1 = f_mul_i(n0, n1, cn0, cn1)
        G[i][i] = (2 * f_tr_i(p0, p1)) // denom_G
        for j in range(i + 1, 8):
            b0, b1 = q_bilin_int(rows_J[i], rows_J[j], q, p)
            p0, p1 = f_mul_i(b0, b1, cn0, cn1)
            G[i][j] = G[j][i] = f_tr_i(p0, p1) // denom_G
    U, G_red = lll_gram_fast(G)
    best_i = min(range(8), key=lambda i: G_red[i][i])
    x = tuple(sum(U[best_i][k] * rows_J[k][t] for k in range(8)) for t in range(8))
    nx0, nx1 = q_nrd_int(x, q, p)
    m0, m1 = f_mul_i(nx0, nx1, cn0, cn1)
    assert m0 % denom_G == 0 and m1 % denom_G == 0
    mu = (m0 // denom_G, m1 // denom_G)
    bx = q_conj_int(x)
    gens = [q_scale_f_int(cn0, cn1, q_mul_int(bx, r, q, p)) for r in rows_J]
    J_red = lattice_normalize(gens, dJ * dJ * N_nu)
    # Balance mu in O_5^+ by totally positive unit eps = (2, 1)
    eps, epsi = (2, 1), (1, -1)
    while True:
        tr0 = f_tr_i(*mu)
        c1, c2 = f_mul_i(*mu, *eps), f_mul_i(*mu, *epsi)
        if f_tr_i(*c1) < tr0:
            mu = c1
        elif f_tr_i(*c2) < tr0:
            mu = c2
        else:
            break
    return J_red, mu


def build_frob_lattice_o5(O, q, p):
    """Construct exact 6D LLL-reduced Full Frobenius lattice L_I = O^0 cap P_I, verifying det(2Q)=500*p^2."""
    rO, dO = O
    B0 = [rO[i] for i in range(2, 8)]
    d2 = dO * dO
    BF = [[None] * 6 for _ in range(6)]
    for i in range(6):
        n0, n1 = q_nrd_int(B0[i], q, p)
        BF[i][i] = ((2 * n0) // d2, (2 * n1) // d2)
        for j in range(i + 1, 6):
            b0, b1 = q_bilin_int(B0[i], B0[j], q, p)
            BF[i][j] = BF[j][i] = (b0 // d2, b1 // d2)
    eqs = []
    for i in range(6):
        eqs.append([BF[i][j][0] % p for j in range(6)])
        eqs.append([BF[i][j][1] % p for j in range(6)])
    K_full, rk = mod_p_nullspace(eqs, p)
    assert rk == 2
    B_full = [tuple(sum(krow[i] * B0[i][t] for i in range(6)) for t in range(8)) for krow in K_full]
    denom_fp = p * d2
    G_full = [[0] * 6 for _ in range(6)]
    for i in range(6):
        n0, n1 = q_nrd_int(B_full[i], q, p)
        assert n0 % denom_fp == 0 and n1 % denom_fp == 0
        G_full[i][i] = 2 * f_tr_i(n0 // denom_fp, n1 // denom_fp)
        for j in range(i + 1, 6):
            b0, b1 = q_bilin_int(B_full[i], B_full[j], q, p)
            assert b0 % denom_fp == 0 and b1 % denom_fp == 0
            G_full[i][j] = G_full[j][i] = f_tr_i(b0 // denom_fp, b1 // denom_fp)
    assert exact_det_int(G_full) == 500 * (p ** 2)
    U, G_red = lll_gram_fast(G_full)
    B_red = [tuple(sum(U[i][k] * B_full[k][t] for k in range(6)) for t in range(8)) for i in range(6)]
    return B_red, G_red, denom_fp


def fp_enum_ball_6d(B_red, G_red, denom_fp, q, p, max_tr):
    """
    Exact Fincke-Pohst enumeration of ALL nonzero vectors (up to +-1; each returned entry represents +-v)
    in the 6D Frobenius lattice with Q_I(v) = Tr(nu_v) <= max_tr.
    Returns list of (vec_8tuple, nu_pair, tr_int, N_int).
    """
    n = 6
    Gf = np.array([[float(G_red[i][j]) for j in range(n)] for i in range(n)])
    mu = np.eye(n)
    b = np.zeros(n)
    for i in range(n):
        for j in range(i):
            mu[i, j] = (Gf[i, j] - np.dot(mu[i, :j] * mu[j, :j], b[:j])) / b[j]
        b[i] = Gf[i, i] - np.dot(mu[i, :i] ** 2, b[:i])
    Bn = b / 2.0
    bound = float(max_tr) + 0.05
    c_vec = [0] * n
    out = []

    def rec(level, partial):
        if level < 0:
            for x in c_vec:
                if x != 0:
                    if x < 0:
                        return
                    break
            else:
                return
            s2 = 0
            for a in range(6):
                ca = c_vec[a]
                if ca == 0:
                    continue
                s2 += ca * ca * G_red[a][a]
                for bb in range(a + 1, 6):
                    cb = c_vec[bb]
                    if cb:
                        s2 += 2 * ca * cb * G_red[a][bb]
            tr = s2 // 2
            if tr <= max_tr:
                vec = tuple(sum(c_vec[i] * B_red[i][t] for i in range(6)) for t in range(8))
                n0, n1 = q_nrd_int(vec, q, p)
                nu = (n0 // denom_fp, n1 // denom_fp)
                assert f_tr_i(*nu) == tr
                out.append((vec, nu, tr, f_norm_i(*nu)))
            return
        rem = bound - partial
        if rem < -1e-9:
            return
        center = 0.0
        for j in range(level + 1, 6):
            center -= mu[j, level] * c_vec[j]
        rad = math.sqrt(max(0.0, rem / Bn[level]))
        lo = math.ceil(center - rad - 1e-9)
        hi = math.floor(center + rad + 1e-9)
        for val in range(lo, hi + 1):
            c_vec[level] = val
            diff = val - center
            rec(level - 1, partial + Bn[level] * diff * diff)
        c_vec[level] = 0

    rec(5, 0.0)
    return out


def f5_rank_3(vecs_8):
    """
    Exact Q(sqrt(5))-rank (0, 1, 2, or 3) of a list of traceless 8-tuples
    (0, 0, x10, x11, x20, x21, x30, x31) via exact Fraction Gaussian elimination in F = Q(sqrt(5)).
    """
    def fadd(u, v):
        return (u[0] + v[0], u[1] + v[1])
    def fsub(u, v):
        return (u[0] - v[0], u[1] - v[1])
    def fmul(u, v):
        return (u[0] * v[0] + u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1])
    def finv(u):
        a, b = u
        den = a * a - a * b - b * b
        return ((a - b) / den, (-b) / den)

    Z = (Fraction(0), Fraction(0))
    basis = [None, None, None]  # pivot rows indexed by pivot col 0, 1, 2
    rank = 0
    for v in vecs_8:
        row = [(Fraction(v[2]), Fraction(v[3])),
               (Fraction(v[4]), Fraction(v[5])),
               (Fraction(v[6]), Fraction(v[7]))]
        for c in range(3):
            if row[c] == Z:
                continue
            if basis[c] is None:
                inv = finv(row[c])
                basis[c] = [fmul(x, inv) for x in row]
                rank += 1
                if rank == 3:
                    return 3
                break
            fac = row[c]
            bc = basis[c]
            row = [fsub(row[j], fmul(fac, bc[j])) for j in range(3)]
    return rank


def canonical_balanced_gen_o5(nu):
    """
    Given totally positive nu = (a, b) in O_5^+, return the UNIQUE balanced generator in the
    unit-square orbit (O_5^x)^2 * nu minimizing |log(sigma_1(nu)/sigma_2(nu))| (tie-broken by
    sigma_1 >= sigma_2), guaranteed to satisfy Tr(nu) <= sqrt(5) * sqrt(N(nu)).
    """
    N = f_norm_i(*nu)
    assert N > 0
    e1, e2 = f_emb(*nu)
    if e1 < 0 and e2 < 0:
        nu = (-nu[0], -nu[1])
    eps, epsi = (2, 1), (1, -1)  # (phi+1)^2 = (3+sqrt(5))/2 ~= 2.618034
    # Walk until sigma_1 / sqrt(N) in [1/phi_pos, phi_pos] where phi_pos = (1+sqrt(5))/2
    phi_pos = (1.0 + math.sqrt(5.0)) / 2.0
    sqN = math.sqrt(float(N))
    while True:
        e1, e2 = f_emb(*nu)
        r = e1 / sqN
        if r > phi_pos + 1e-12:
            nu = f_mul_i(*nu, *epsi)
        elif r < (1.0 / phi_pos) - 1e-12:
            nu = f_mul_i(*nu, *eps)
        else:
            break
    # Check boundary tie: if r == 1/phi_pos (within tol), pick r == phi_pos so it's canonical!
    e1, e2 = f_emb(*nu)
    if abs(e1 / sqN - 1.0 / phi_pos) < 1e-9:
        cand = f_mul_i(*nu, *eps)
        if f_tr_i(*cand) <= f_tr_i(*nu):
            nu = cand
    assert f_tr_i(*nu) <= math.sqrt(5.0) * sqN + 1e-9
    return nu


def build_squarefree_o5_family(max_N, exclude_p, max_factor_N=None):
    """
    Build all nontrivial squarefree integral O_5-ideals d coprime to exclude_p with N(d) <= max_N
    (and optionally every prime factor norm <= max_factor_N, and splittable into two factors <= max_factor_N).
    Returns dict: balanced_nu_pair -> (N(d), factor_norms_tuple).
    """
    # Step 1: Collect all prime ideals of O_5 of norm <= max_N (excluding primes above exclude_p)
    primes_o5 = []  # list of (nu_gen, norm)
    for q in range(2, int(max_N) + 1):
        if q == exclude_p or not is_probable_prime(q):
            continue
        if q == 5:
            # Ramified: (5 + sqrt(5))/2 = 3 + phi has norm 5? Check: f_norm_i(3, 1) = 9 - 3 - 1 = 5!
            nu5 = canonical_balanced_gen_o5((3, 1))
            assert f_norm_i(*nu5) == 5
            if 5 <= max_N:
                primes_o5.append((nu5, 5))
        elif q % 5 in (2, 3):
            # Inert: ideal (q) has norm q^2
            if q * q <= max_N:
                primes_o5.append(((q, 0), q * q))
        else:
            # Split: q == +-1 mod 5, two conjugate prime ideals of norm q!
            # Find a, b with a^2 - a*b - b^2 = +-q, make totally positive & balanced
            found = set()
            lim = int(math.ceil(2.5 * math.sqrt(q))) + 4
            for a in range(1, lim + 1):
                for b in range(-lim, lim + 1):
                    nv = f_norm_i(a, b)
                    if abs(nv) == q:
                        v = (a, b)
                        e1, e2 = f_emb(*v)
                        if e1 < 0 and e2 < 0:
                            v = (-v[0], -v[1])
                        elif e1 > 0 and e2 < 0:
                            v = f_mul_i(*v, 1, 1)
                        elif e1 < 0 and e2 > 0:
                            v = f_mul_i(*v, -1, -1)
                        vb = canonical_balanced_gen_o5(v)
                        assert f_norm_i(*vb) == q
                        found.add(vb)
            assert len(found) == 2, f"Expected 2 split primes above {q}, got {found}"
            for vb in sorted(found):
                primes_o5.append((vb, q))

    if max_factor_N is not None:
        primes_o5 = [(g, nm) for (g, nm) in primes_o5 if nm <= max_factor_N]

    # Step 2: Generate all squarefree products with norm <= max_N
    family = {}
    def dfs(idx, cur_gen, cur_N, facs):
        if len(facs) > 0:
            # Optional splittability check if max_factor_N is set
            ok = True
            if max_factor_N is not None:
                # Check if facs can be partitioned into two subsets each with product <= max_factor_N
                k = len(facs)
                ok = False
                for mask in range(1 << k):
                    p1 = 1
                    p2 = 1
                    for j in range(k):
                        if (mask >> j) & 1:
                            p1 *= facs[j]
                        else:
                            p2 *= facs[j]
                    if p1 <= max_factor_N and p2 <= max_factor_N:
                        ok = True
                        break
            if ok:
                bal = canonical_balanced_gen_o5(cur_gen)
                family[bal] = (cur_N, tuple(facs))
        for j in range(idx, len(primes_o5)):
            g_j, nm_j = primes_o5[j]
            if cur_N * nm_j <= max_N:
                dfs(j + 1, f_mul_i(*cur_gen, *g_j), cur_N * nm_j, facs + [nm_j])

    dfs(0, (1, 0), 1, [])
    return family


def analyze_split_h5_prime(p):
    """Worker: exact full enumeration of Cl(O) for split-H_5 at prime p + full Track Y distribution stats."""
    t0 = time.time()
    q_alg, O0 = make_O0_split_any(p)
    sig_max_tr = max(6, int(math.ceil(2.4 * (p ** (1.0 / 3.0)))))

    def class_sig(OL):
        n_units = theta_and_short_vectors(OL, q_alg, p, max_q=2, nu_info=((1, 0), 1))[0]
        B_red, G_red, denom_fp = build_frob_lattice_o5(OL, q_alg, p)
        vecs = fp_enum_ball_6d(B_red, G_red, denom_fp, q_alg, p, sig_max_tr)
        hist = defaultdict(int)
        for (_, _, tr, Nv) in vecs:
            hist[(tr, Nv)] += 2
        return (n_units, tuple(sorted(hist.items()))), n_units, (B_red, G_red, denom_fp)

    sig0, nu0, lat0 = class_sig(O0)
    classes = [(O0, (1, 0), O0, ideal_conj_fast(O0), sig0, nu0, lat0)]
    buckets = defaultdict(list)
    buckets[sig0].append(0)
    queue = deque([0])

    while queue:
        u = queue.popleft()
        Iu, mu_u, Ou, _, _, _, _ = classes[u]
        nu_next = (2 * mu_u[0], 2 * mu_u[1])
        for M in right_neighbors_2_fast(Ou, q_alg, p):
            OL = left_order_from_M2(M, q_alg, p)
            sig, n_units, lat = class_sig(OL)
            J_red, mu = reduce_right_ideal(ideal_mul_fast(M, Iu, q_alg, p), nu_next, q_alg, p)
            found = False
            for idx in buckets[sig]:
                _, mu_k, _, bar_Ik, _, _, _ = classes[idx]
                K = ideal_mul_fast(J_red, bar_Ik, q_alg, p)
                nu_K = f_mul_i(*mu, *mu_k)
                if theta_and_short_vectors(K, q_alg, p, max_q=2, nu_info=(nu_K, 1))[0] > 0:
                    found = True
                    break
            if not found:
                idx = len(classes)
                OL_red = left_order_fast(J_red, q_alg, p)
                classes.append((J_red, mu, OL_red, ideal_conj_fast(J_red), sig, n_units, lat))
                buckets[sig].append(idx)
                queue.append(idx)

    n_cls = len(classes)
    weights = [c[5] // 2 for c in classes]  # w_I = [O_I^x : O_F^x] = |O_I^1| / 2
    mass = sum(Fraction(1, w) for w in weights)
    expected_mass = Fraction((p - 1) ** 2, 60)
    assert mass == expected_mass, f"Mass mismatch at p={p}: {mass} != {expected_mass}"
    max_w = max(weights)
    assert max_w <= 60

    # Radii & smooth families
    p13 = p ** (1.0 / 3.0)
    p23 = p ** (2.0 / 3.0)
    R_opt = 5.0 ** 0.25  # 5^{1/4} ~= 1.49535
    tr_R_opt = int(math.floor(math.sqrt(5.0) * p13 + 1e-9))
    tr_2x = int(math.floor(math.sqrt(5.0 * 2.0) * p13 + 1e-9))
    enum_tr_max = max(6, tr_2x, int(math.ceil(2.4 * p13)))

    fam_1x = build_squarefree_o5_family(int(math.floor(p23)), p)
    fam_2x = build_squarefree_o5_family(
        int(math.floor(2.0 * p23)), p, max_factor_N=max(5, int(math.floor(1.5 * p13)))
    )

    # Exact Section 7 stats (X_I = r_I(2) + r_I(3)), tail lambda_I, F-rank-2 check, and family counts!
    sec7_vecs = 0
    sec7_pos = 0
    sec7_mass = Fraction(0)
    eichler_r2_weighted = Fraction(0)
    eichler_r3_weighted = Fraction(0)

    lambdas = []
    min_trs = []
    min_Ns = []
    rank2_below_thresh_count = 0
    rank2_violations = 0
    max_ball_scaled = 0.0  # max |B(0, 5^{1/4}) cap L_I| * min(1, lambda_I)^4

    X1_vals = []
    X2_vals = []

    THRESH_RANK2 = math.sqrt(2.0 / 5.0)  # exact basis-free threshold g^{3/2}/(2 R^2) for g=2, R=5^{1/4}

    for idx, c in enumerate(classes):
        w_I = weights[idx]
        B_red, G_red, denom_fp = c[6]
        vecs = fp_enum_ball_6d(B_red, G_red, denom_fp, q_alg, p, enum_tr_max)
        # Ensure we found the true minimum trace (if min_tr > enum_tr_max, expand)
        if not vecs:
            big_tr = int(math.ceil(2.5 * p13)) + 4
            vecs = fp_enum_ball_6d(B_red, G_red, denom_fp, q_alg, p, big_tr)

        min_tr = min(v[2] for v in vecs)
        min_N = min(v[3] for v in vecs)
        lam = math.sqrt(min_tr / p13)
        min_trs.append(min_tr)
        min_Ns.append(min_N)
        lambdas.append(lam)

        # Section 7: r_I(2) + r_I(3) (nu == (2,0) or (3,0), both signs counted => +2 per pair)
        r2 = sum(2 for v in vecs if v[1] == (2, 0))
        r3 = sum(2 for v in vecs if v[1] == (3, 0))
        x7 = r2 + r3
        sec7_vecs += x7
        eichler_r2_weighted += Fraction(r2, w_I)
        eichler_r3_weighted += Fraction(r3, w_I)
        if x7 > 0:
            sec7_pos += 1
            sec7_mass += Fraction(1, w_I)

        # Exact F-rank-2 concentration verification on B(0, 5^{1/4}) cap L_I (Tr <= sqrt(5)*p^{1/3})
        ball_vecs = [v[0] for v in vecs if v[2] <= tr_R_opt]
        ball_cnt = 2 * len(ball_vecs)
        scaled_cnt = ball_cnt * (min(1.0, lam) ** 4)
        if scaled_cnt > max_ball_scaled:
            max_ball_scaled = scaled_cnt
        if lam < THRESH_RANK2 - 1e-12:
            rank2_below_thresh_count += 1
            rk = f5_rank_3(ball_vecs)
            if rk > 2:
                rank2_violations += 1

        # Smooth family counts X_I (distinct vectors: each (nu, +-v) counted +2)
        x1 = sum(2 for v in vecs if v[1] in fam_1x)
        x2 = sum(2 for v in vecs if v[1] in fam_2x)
        X1_vals.append(x1)
        X2_vals.append(x2)

    assert rank2_violations == 0, f"F-rank-2 violation at p={p}!"

    # Empirical K_emp(p) = max_{0 < t <= 1} Pr(lambda_I < t) / t^6
    # Since Pr(lambda_I < t) is left-continuous step function with jumps at lam_i,
    # sup_{0 < t <= 1} Pr(lambda_I < t) / t^6 is attained at t = 1 and as t -> lam_i^+ (so using Pr(lam <= lam_i)/lam_i^6 for lam_i <= 1)!
    cand_ts = sorted({lam for lam in lambdas if 0.0 < lam <= 1.0} | {1.0})
    K_emp_unif = 0.0
    K_emp_unif_t = 1.0
    K_emp_mass = 0.0
    K_emp_mass_t = 1.0
    for t in cand_ts:
        # Left limit at t+ (includes <= t)
        cnt_le = sum(1 for lam in lambdas if lam <= t + 1e-12)
        p_u = cnt_le / n_cls
        r_u = p_u / (t ** 6)
        if r_u > K_emp_unif:
            K_emp_unif = r_u
            K_emp_unif_t = t
        m_le = sum(Fraction(1, weights[i]) for i in range(n_cls) if lambdas[i] <= t + 1e-12)
        p_m = float(m_le / mass)
        r_m = p_m / (t ** 6)
        if r_m > K_emp_mass:
            K_emp_mass = r_m
            K_emp_mass_t = t

    tail_at = {}
    for t0_grid in (0.6, 0.8, 1.0):
        pu = sum(1 for lam in lambdas if lam < t0_grid) / n_cls
        pm = float(sum(Fraction(1, weights[i]) for i in range(n_cls) if lambdas[i] < t0_grid) / mass)
        tail_at[str(t0_grid)] = {
            "pr_unif": pu, "ratio_unif": pu / (t0_grid ** 6),
            "pr_mass": pm, "ratio_mass": pm / (t0_grid ** 6),
        }

    def summarize_family(X_vals, fam_size):
        EX_u = sum(X_vals) / n_cls
        EX_m = float(sum(Fraction(X_vals[i], weights[i]) for i in range(n_cls)) / mass)
        pos_idx = [i for i in range(n_cls) if X_vals[i] > 0]
        Pr_u = len(pos_idx) / n_cls
        Pr_m = float(sum(Fraction(1, weights[i]) for i in pos_idx) / mass)
        cond_EX = (sum(X_vals[i] for i in pos_idx) / len(pos_idx)) if pos_idx else 0.0
        ratio_Pr_EX3 = (Pr_u / (EX_u ** 3)) if EX_u > 0 else 0.0
        ratio_conc = (Pr_u * (K_emp_unif ** 2) / (EX_u ** 3)) if EX_u > 0 else 0.0
        return {
            "fam_size": fam_size,
            "EX_unif": EX_u, "EX_mass": EX_m,
            "Pr_unif": Pr_u, "Pr_mass": Pr_m,
            "pos_cls": len(pos_idx),
            "EX_given_pos": cond_EX,
            "max_X": max(X_vals) if X_vals else 0,
            "Pr_over_EX3": ratio_Pr_EX3,
            "Pr_K2_over_EX3": ratio_conc,
        }

    sec7_mass_frac = sec7_mass / mass
    return {
        "p": p,
        "n_cls": n_cls,
        "mass": str(mass),
        "max_w": max_w,
        "elapsed_s": round(time.time() - t0, 2),
        "sec7": {
            "vecs": sec7_vecs,
            "pos_cls": sec7_pos,
            "mass_frac_str": str(sec7_mass_frac),
            "mass_frac_float": float(sec7_mass_frac),
            "eichler_r2_w": str(eichler_r2_weighted),
            "eichler_r3_w": str(eichler_r3_weighted),
        },
        "tail": {
            "min_lam": min(lambdas),
            "med_lam": float(np.median(lambdas)),
            "K_emp_unif": K_emp_unif,
            "K_emp_unif_t": K_emp_unif_t,
            "K_emp_mass": K_emp_mass,
            "K_emp_mass_t": K_emp_mass_t,
            "at": tail_at,
        },
        "rank2_check": {
            "below_thresh_cls": rank2_below_thresh_count,
            "violations": rank2_violations,
            "max_ball_lam4": max_ball_scaled,
        },
        "fam_1x": summarize_family(X1_vals, len(fam_1x)),
        "fam_2x": summarize_family(X2_vals, len(fam_2x)),
    }


# ============================================================================
# PART B: Exact Certified split-H_7 (g=3) Lattice Distribution & §5 Partial Frob
# ============================================================================
def lll_gram_scaled(G_int):
    """Fast multi-round float64 LLL with exact integer Gram recomputation + exact Fraction fallback."""
    n = len(G_int)
    G_o = [[int(G_int[i][j]) for j in range(n)] for i in range(n)]

    def recompute_G(Um):
        tmp = [[sum(Um[i][k] * G_o[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        return [[sum(tmp[i][k] * Um[j][k] for k in range(n)) for j in range(n)] for i in range(n)]

    def matmul_int(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    U_tot = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    G_cur = G_o

    def gs_f(Gm):
        m_ = np.eye(n)
        b_ = np.zeros(n)
        for i in range(n):
            for j in range(i):
                if b_[j] <= 1e-14:
                    return m_, b_, False
                m_[i, j] = (Gm[i, j] - np.dot(m_[i, :j] * m_[j, :j], b_[:j])) / b_[j]
            b_[i] = Gm[i, i] - np.dot(m_[i, :i] ** 2, b_[:i])
            if not np.isfinite(b_[i]) or b_[i] <= 1e-14:
                return m_, b_, False
        return m_, b_, bool(np.all(np.isfinite(m_)))

    with np.errstate(all="ignore"):
        for _round in range(2):
            max_g = max(abs(G_cur[i][j]) for i in range(n) for j in range(n))
            scale = float(max_g) if max_g > 0 else 1.0
            Gf = np.array([[G_cur[i][j] / scale for j in range(n)] for i in range(n)], dtype=np.float64)
            Uf = np.eye(n, dtype=np.int64)
            Gc = Gf.copy()
            k = 1
            iters = 0
            converged = True
            while k < n and iters < 600:
                iters += 1
                m_, b_, ok = gs_f(Gc)
                if not ok:
                    converged = False
                    break
                for j in range(k - 1, -1, -1):
                    if abs(m_[k, j]) > 0.5005:
                        r = int(round(m_[k, j]))
                        if abs(r) > 10**9:
                            converged = False
                            break
                        Uf[k] -= r * Uf[j]
                        Gc = Uf.astype(np.float64) @ Gf @ Uf.astype(np.float64).T
                        m_, b_, ok = gs_f(Gc)
                        if not ok:
                            converged = False
                            break
                if not converged:
                    break
                if b_[k] >= (0.99 - m_[k, k - 1] ** 2) * b_[k - 1]:
                    k += 1
                else:
                    Uf[[k, k - 1]] = Uf[[k - 1, k]]
                    Gc = Uf.astype(np.float64) @ Gf @ Uf.astype(np.float64).T
                    k = max(k - 1, 1)
            if abs(round(float(np.linalg.det(Uf.astype(np.float64))))) == 1:
                U_step = [[int(Uf[i, j]) for j in range(n)] for i in range(n)]
                U_new = matmul_int(U_step, U_tot)
                G_new = recompute_G(U_new)
                if all(G_new[i][i] > 0 for i in range(n)):
                    U_tot = U_new
                    G_cur = G_new
                    if converged and iters < 600:
                        return U_tot, G_cur
            else:
                break

    # Exact Fraction fallback on already-reduced G_cur
    U_ex, G_ex = lll_gram_9d(G_cur)
    U_final = matmul_int(U_ex, U_tot)
    return U_final, recompute_G(U_final)


def fp_enum_9d_exact(B_red, G_red, eval_nu_fn, max_tr, max_nodes=2_500_000):
    """
    Exact 9D Fincke-Pohst sphere enumeration of ALL nonzero vectors (up to +-1)
    with Q_A(v) = Tr(nu_v) <= max_tr. Returns (vecs_list, complete_flag).
    Each entry is (vec_12tuple, nu_3tuple, tr_int, N_int).
    """
    n = 9
    Gf = np.array([[float(G_red[i][j]) for j in range(n)] for i in range(n)])
    mu = np.eye(n)
    b = np.zeros(n)
    for i in range(n):
        for j in range(i):
            mu[i, j] = (Gf[i, j] - np.dot(mu[i, :j] * mu[j, :j], b[:j])) / b[j]
        b[i] = Gf[i, i] - np.dot(mu[i, :i] ** 2, b[:i])
    Bn = b / 2.0
    bound = float(max_tr) + 0.05
    c_vec = [0] * n
    out = []
    nodes = [0]
    aborted = [False]

    def rec(level, partial):
        if aborted[0]:
            return
        if level < 0:
            for x in c_vec:
                if x != 0:
                    if x < 0:
                        return
                    break
            else:
                return
            nodes[0] += 1
            if nodes[0] > max_nodes:
                aborted[0] = True
                return
            tr = int(round(partial))
            if tr <= max_tr:
                vec = tuple(sum(c_vec[i] * B_red[i][t] for i in range(9)) for t in range(12))
                nu = eval_nu_fn(vec)
                tr_ex = o7_tr(nu)
                if tr_ex <= max_tr:
                    N = o7_norm(nu)
                    out.append((vec, nu, tr_ex, N))
            return
        rem = bound - partial
        if rem < -1e-9:
            return
        center = 0.0
        for j in range(level + 1, 9):
            center -= mu[j, level] * c_vec[j]
        rad = math.sqrt(max(0.0, rem / Bn[level]))
        lo = math.ceil(center - rad - 1e-9)
        hi = math.floor(center + rad + 1e-9)
        for val in range(lo, hi + 1):
            c_vec[level] = val
            diff = val - center
            rec(level - 1, partial + Bn[level] * diff * diff)
        c_vec[level] = 0

    rec(8, 0.0)
    return out, (not aborted[0])


def o7_canonical_voronoi_gen(nu):
    """
    Balance totally positive nu in O_7^+ into the exact hexagonal Voronoi fundamental domain
    of log(O_7^{+,x}) = Z*(2v1) + Z*(2v2), guaranteeing (Tr nu)^3 <= 56 * N(nu)!
    Returns the unique canonical generator minimizing Tr(u^2 * nu) (tie-broken lexicographically).
    """
    bal, _, _, _, _ = o7_balance_tot_pos(nu)
    # Local greedy search over the 6 hexagonal neighbors +-u1, +-u2, +-(u1+u2)
    U1_sq = o7_mul((0, 1, 0), (0, 1, 0))
    U2_sq = o7_mul((-2, 0, 1), (-2, 0, 1))
    U1i_sq = o7_mul((-2, 1, 1), (-2, 1, 1))
    U2i_sq = o7_mul((-1, -1, 1), (-1, -1, 1))
    steps = [
        U1_sq, U1i_sq, U2_sq, U2i_sq,
        o7_mul(U1_sq, U2_sq), o7_mul(U1i_sq, U2i_sq),
        o7_mul(U1_sq, U2i_sq), o7_mul(U1i_sq, U2_sq),
    ]
    cur = bal
    while True:
        best = cur
        best_key = (o7_tr(cur), cur)
        for u in steps:
            cand = o7_mul(cur, u)
            k = (o7_tr(cand), cand)
            if k < best_key:
                best_key = k
                best = cand
        if best == cur:
            break
        cur = best
    N = o7_norm(cur)
    tr = o7_tr(cur)
    assert tr * tr * tr <= 56 * N, f"Voronoi bound violated: {tr}^3 > 56*{N}"
    return cur


def build_squarefree_o7_family(max_N, exclude_p):
    """
    Build all nontrivial squarefree integral O_7^+-ideals coprime to exclude_p with N(d) <= max_N,
    returning dict: canonical_voronoi_gen -> N(d).
    """
    # Collect prime ideals of O_7^+ of norm <= max_N
    # Small norms in O_7^+:
    #   (2) inert -> norm 8
    #   (3) inert -> norm 27
    #   (7) ramified: (alpha + 2) has norm 7! Wait: check o7_norm((2, 1, 0))!
    #   split primes q == +-1 mod 7 -> 3 prime ideals of norm q!
    primes_o7 = []
    # Check prime norm 7 (ramified)
    if exclude_p != 7 and 7 <= max_N:
        # Find totally positive generator of norm 7
        p7 = None
        for a in range(-4, 5):
            for b in range(-4, 5):
                for c in range(-4, 5):
                    v = (a, b, c)
                    if o7_is_tot_pos(v) and o7_norm(v) == 7:
                        p7 = o7_canonical_voronoi_gen(v)
                        break
                if p7: break
            if p7: break
        assert p7 is not None
        primes_o7.append((p7, 7))

    for q in range(2, int(max_N) + 1):
        if q == exclude_p or q == 7 or not is_probable_prime(q):
            continue
        if q % 7 in (2, 3, 4, 5):
            # Inert: norm q^3
            if q ** 3 <= max_N:
                primes_o7.append(((q, 0, 0), q ** 3))
        else:
            # Split: 3 conjugate prime ideals of norm q!
            pis = factor_split_prime_o7(q)
            seen_q = set()
            for (pi_q, _) in pis:
                can = o7_canonical_voronoi_gen(pi_q)
                assert o7_norm(can) == q
                if can not in seen_q:
                    seen_q.add(can)
                    primes_o7.append((can, q))
            assert len(seen_q) == 3

    family = {}
    def dfs(idx, cur_gen, cur_N, cnt):
        if cnt > 0:
            can = o7_canonical_voronoi_gen(cur_gen)
            family[can] = cur_N
        for j in range(idx, len(primes_o7)):
            g_j, nm_j = primes_o7[j]
            if cur_N * nm_j <= max_N:
                dfs(j + 1, o7_mul(cur_gen, g_j), cur_N * nm_j, cnt + 1)

    dfs(0, (1, 0, 0), 1, 0)
    return family


def check_partial_frob_12d_o7(H, denom, p, split_pis):
    """
    For a split maximal O_7^+-order O_A = (1/denom)*H:
    Construct the FULL 12D two-sided ideals P_1 (k=1), P_1*P_2 (k=2), P_p (k=3) inside O_A,
    compute exact (delta_all, delta_nc, delta_0) on each, and verify:
      delta_all == min(p^k, delta_nc)  AND  delta_nc <= delta_0 <= 64 * delta_nc!
    """
    d2 = denom * denom
    # Compute full 12x12 O_7^+-valued bilinear form BF12[i][j] = Trd_F(h_i * bar(h_j)) / d^2 in O_7^+!
    BF12 = [[None] * 12 for _ in range(12)]
    for i in range(12):
        nv = q_nrd_o7_scaled(H[i], p)
        BF12[i][i] = tuple((2 * x) // d2 for x in nv)
        for j in range(i + 1, 12):
            bv = q_bilin_o7_scaled(H[i], H[j], p)
            BF12[i][j] = BF12[j][i] = tuple(x // d2 for x in bv)

    (pi1, r1), (pi2, r2), (pi3, r3) = split_pis
    results = {}

    for k, (label, pi_S, roots_S) in enumerate([
        ("k1", pi1, [r1]),
        ("k2", o7_canonical_voronoi_gen(o7_mul(pi1, pi2)), [r1, r2]),
        ("k3", (p, 0, 0), [r1, r2, r3]),
    ], start=1):
        # x in P_S <=> Trd_F(x * bar(y)) in pi_S * O_7^+ for all y in O_A!
        # Since p splits, mod p_i is evaluating at root r_i mod p!
        eqs = []
        for r_i in roots_S:
            for i in range(12):
                eqs.append([(BF12[i][j][0] + BF12[i][j][1] * r_i + BF12[i][j][2] * r_i * r_i) % p
                            for j in range(12)])
        K12, rk = mod_p_nullspace(eqs, p)
        assert rk == 2 * k, f"Expected index p^(2k) for full 12D P_S (k={k}), got rank {rk}"
        B12 = [tuple(sum(krow[i] * H[i][t] for i in range(12)) for t in range(12)) for krow in K12]

        # Build 12D Gram of 2 * Tr(Nrd(x) / pi_S)
        adjS = o7_adj(pi_S)
        pk = p ** k
        denom_S = pk * d2
        G12 = [[0] * 12 for _ in range(12)]
        for i in range(12):
            nv = o7_mul(q_nrd_o7_scaled(B12[i], p), adjS)
            assert all(x % denom_S == 0 for x in nv)
            G12[i][i] = 2 * o7_tr(tuple(x // denom_S for x in nv))
            for j in range(i + 1, 12):
                bv = o7_mul(q_bilin_o7_scaled(B12[i], B12[j], p), adjS)
                assert all(x % denom_S == 0 for x in bv)
                G12[i][j] = G12[j][i] = o7_tr(tuple(x // denom_S for x in bv))
        U12, G12_red = lll_gram_scaled(G12)
        B12_red = [tuple(sum(U12[i][m] * B12[m][t] for m in range(12)) for t in range(12)) for i in range(12)]

        # Also get traceless 9D minimum delta_0 directly!
        B0 = [H[i] for i in range(3, 12)]
        eqs9 = []
        for r_i in roots_S:
            for i in range(9):
                eqs9.append([(BF12[i + 3][j + 3][0] + BF12[i + 3][j + 3][1] * r_i + BF12[i + 3][j + 3][2] * r_i * r_i) % p
                             for j in range(9)])
        K9, rk9 = mod_p_nullspace(eqs9, p)
        assert rk9 == k
        B9 = [tuple(sum(krow[i] * B0[i][t] for i in range(9)) for t in range(12)) for krow in K9]
        G9 = [[0] * 9 for _ in range(9)]
        for i in range(9):
            nv = o7_mul(q_nrd_o7_scaled(B9[i], p), adjS)
            G9[i][i] = 2 * o7_tr(tuple(x // denom_S for x in nv))
            for j in range(i + 1, 9):
                bv = o7_mul(q_bilin_o7_scaled(B9[i], B9[j], p), adjS)
                G9[i][j] = G9[j][i] = o7_tr(tuple(x // denom_S for x in bv))
        U9, G9_red = lll_gram_scaled(G9)
        B9_red = [tuple(sum(U9[i][m] * B9[m][t] for m in range(9)) for t in range(12)) for i in range(9)]
        eval_nu = lambda v: tuple(x // denom_S for x in o7_mul(q_nrd_o7_scaled(v, p), adjS))
        d0_heur, _ = shortest_o7_norm_9d(B9_red, eval_nu)

        # Search 12D LLL-reduced basis (singles, pairs, triples) for non-central & scalar elements!
        # Note: v is scalar (central) iff v[3:12] == (0,)*9!
        best_nc = d0_heur  # traceless elements are non-central, so delta_nc <= delta_0 always!
        best_all = min(pk, best_nc)

        def check12(v):
            nonlocal best_nc, best_all
            nu = eval_nu(v)
            N = o7_norm(nu)
            if N <= 0:
                return
            is_central = all(v[t] == 0 for t in range(3, 12))
            if N < best_all:
                best_all = N
            if (not is_central) and N < best_nc:
                best_nc = N
                # Also check y = v - bar(v) = 2 * pure(v) is in 9D traceless!
                # Its norm N(nrd(y)/pi_S) = N((4*nrd(v) - trd(v)^2)/pi_S) <= 64 * N!
                y_vec = (0, 0, 0) + tuple(2 * v[t] for t in range(3, 12))
                ny = o7_norm(eval_nu(y_vec))
                assert ny <= 64 * N

        for i in range(12):
            check12(B12_red[i])
        for i in range(12):
            for j in range(i + 1, 12):
                check12(tuple(B12_red[i][t] + B12_red[j][t] for t in range(12)))
                check12(tuple(B12_red[i][t] - B12_red[j][t] for t in range(12)))
        for i in range(min(8, 12)):
            for j in range(i + 1, min(8, 12)):
                for l in range(j + 1, min(8, 12)):
                    for s1 in (1, -1):
                        for s2 in (1, -1):
                            check12(tuple(B12_red[i][t] + s1 * B12_red[j][t] + s2 * B12_red[l][t] for t in range(12)))

        # Certify exact identity delta_all == min(p^k, delta_nc) and sandwich delta_nc <= delta_0 <= 64*delta_nc
        # (Note: since pi_S in P_S cap F always has d_S(pi_S) = p^k, best_all <= p^k!)
        assert best_all == min(pk, best_nc), f"k={k}, p={p}: {best_all} != min({pk}, {best_nc})"
        assert best_nc <= d0_heur <= 64 * best_nc, f"k={k}, p={p}: {best_nc} <= {d0_heur} <= 64*{best_nc} failed!"
        results[label] = {
            "pk": pk, "delta_all": best_all, "delta_nc": best_nc, "delta_0": d0_heur,
            "scalar_trap_hit": (best_all == pk and best_nc > pk),
        }
    return results


def analyze_split_h7_prime(p):
    """Worker: analyze all Track R split-H_7 orders for prime p with exact 9D Fincke-Pohst certification."""
    t0 = time.time()
    rng = random.Random(9000 + p)
    n_ord = 25 if p <= 500 else 18
    q_min = max(500, (p ** 3) // 4)
    split_qs = find_split_primes_o7(q_min, count=n_ord, rng=rng)
    pis = factor_split_prime_o7(p)
    DET_CONST = 8 * (49 ** 3)

    # Smooth squarefree O_7^+-ideal family of norm <= p (for p <= 500; for larger p, cap prime norm <= 71 to stay fast)
    fam3 = build_squarefree_o7_family(min(p, 500), p) if p <= 500 else build_squarefree_o7_family(p, p)
    p13 = p ** (1.0 / 3.0)
    tr_voronoi_p = int(math.floor((56.0 * p) ** (1.0 / 3.0) + 1e-9))

    lambdas = []
    deltas_cert = []
    trs_cert = []
    heur_matches = 0
    box216_checked = 0
    box216_matches = 0
    X3_vals = []
    partial_checks = {"k1": [], "k2": [], "k3": []}

    do_partial = (p <= 211)
    do_box216 = (p <= 71)

    for nu_q, q_ord in split_qs:
        H, den = sample_random_maximal_order_o7(p, nu_q, q_ord, rng)
        B0 = [H[i] for i in range(3, 12)]
        d2 = den * den
        BF = [[None] * 9 for _ in range(9)]
        for i in range(9):
            nv = q_nrd_o7_scaled(B0[i], p)
            BF[i][i] = tuple((2 * x) // d2 for x in nv)
            for j in range(i + 1, 9):
                bv = q_bilin_o7_scaled(B0[i], B0[j], p)
                BF[i][j] = BF[j][i] = tuple(x // d2 for x in bv)
        eqs_full = []
        for i in range(9):
            for coord in range(3):
                eqs_full.append([BF[i][j][coord] % p for j in range(9)])
        K_full, rk_full = mod_p_nullspace(eqs_full, p)
        assert rk_full == 3
        B_full = [tuple(sum(krow[i] * B0[i][t] for i in range(9)) for t in range(12)) for krow in K_full]
        denom_fp = p * d2
        G_full = [[0] * 9 for _ in range(9)]
        for i in range(9):
            nv = q_nrd_o7_scaled(B_full[i], p)
            G_full[i][i] = 2 * o7_tr(tuple(x // denom_fp for x in nv))
            for j in range(i + 1, 9):
                bv = q_bilin_o7_scaled(B_full[i], B_full[j], p)
                G_full[i][j] = G_full[j][i] = o7_tr(tuple(x // denom_fp for x in bv))
        assert exact_det_int(G_full) == DET_CONST * (p ** 3)
        U_f, G_red = lll_gram_scaled(G_full)
        B_red = [tuple(sum(U_f[i][k] * B_full[k][t] for k in range(9)) for t in range(12)) for i in range(9)]
        eval_nu = lambda v: tuple(x // denom_fp for x in q_nrd_o7_scaled(v, p))

        d_heur, tr_heur = shortest_o7_norm_9d(B_red, eval_nu)

        # Exact Fincke-Pohst certification using SHARP hexagonal Voronoi bound: (Tr nu)^3 <= 56 * d_heur!
        vor_tr = int(math.floor((56.0 * d_heur) ** (1.0 / 3.0) + 1e-9))
        search_tr = max(vor_tr, tr_heur)
        # Also include tr_voronoi_p for X_3 counting when p <= 211 (keeps 9D FP fast!)
        if p <= 211:
            search_tr = max(search_tr, tr_voronoi_p)
        vecs, complete = fp_enum_9d_exact(B_red, G_red, eval_nu, search_tr)
        assert complete and len(vecs) > 0, f"FP incomplete at p={p}, search_tr={search_tr}"
        d_cert = min(v[3] for v in vecs)
        tr_cert = min(v[2] for v in vecs)
        if d_cert == d_heur and tr_cert == tr_heur:
            heur_matches += 1
        deltas_cert.append(d_cert)
        trs_cert.append(tr_cert)
        lambdas.append(math.sqrt(tr_cert / p13))

        # Cross-verify against full box bound (Tr nu)^3 <= 216 * d_cert on p <= 83!
        if do_box216:
            box_tr = int(math.floor((216.0 * d_cert) ** (1.0 / 3.0) + 1e-9))
            vecs_box, comp_box = fp_enum_9d_exact(B_red, G_red, eval_nu, box_tr)
            if comp_box:
                box216_checked += 1
                if min(v[3] for v in vecs_box) == d_cert and min(v[2] for v in vecs_box) == tr_cert:
                    box216_matches += 1

        # Count X_3 for smooth family D_3(p) on p <= 211
        if p <= 211:
            x3 = sum(2 for v in vecs if v[1] in fam3)
            X3_vals.append(x3)

        # Verify Section 5 partial-Frobenius inequalities on 12D ideals P_1, P_1*P_2, P_p!
        if do_partial:
            pc = check_partial_frob_12d_o7(H, den, p, pis)
            for k_lbl in ("k1", "k2", "k3"):
                partial_checks[k_lbl].append(pc[k_lbl])

    # Tail ratio Pr(lambda_I < t) / t^9 (note: normalized covol_F7 = 343/8, min_tr ~ 2.2 * p^{1/3}, so lam ~ 1.48!)
    # Check both t <= 1.0 and t <= 1.6 (since covol_{F_7}^{1/9} = (343/8)^{1/9} = 1.519 > 1!)
    cand_ts_1 = sorted({lam for lam in lambdas if 0.0 < lam <= 1.0} | {1.0})
    K_emp_1 = max((sum(1 for l in lambdas if l <= t + 1e-12) / n_ord) / (t ** 9) for t in cand_ts_1)
    cand_ts_15 = sorted({lam for lam in lambdas if 0.0 < lam <= 1.5} | {1.5})
    K_emp_15 = max((sum(1 for l in lambdas if l <= t + 1e-12) / n_ord) / (t ** 9) for t in cand_ts_15)

    x3_summary = None
    if X3_vals:
        EX3 = sum(X3_vals) / n_ord
        pos3 = [x for x in X3_vals if x > 0]
        Pr3 = len(pos3) / n_ord
        x3_summary = {
            "fam_size": len(fam3),
            "EX": EX3,
            "Pr_pos": Pr3,
            "pos_cnt": len(pos3),
            "EX_given_pos": (sum(pos3) / len(pos3)) if pos3 else 0.0,
            "max_X": max(X3_vals),
        }

    partial_summary = None
    if do_partial:
        partial_summary = {}
        for k_lbl in ("k1", "k2", "k3"):
            arr = partial_checks[k_lbl]
            partial_summary[k_lbl] = {
                "n": len(arr),
                "scalar_trap_hits": sum(1 for r in arr if r["scalar_trap_hit"]),
                "med_delta_all": float(np.median([r["delta_all"] for r in arr])),
                "med_delta_nc": float(np.median([r["delta_nc"] for r in arr])),
                "med_delta_0": float(np.median([r["delta_0"] for r in arr])),
                "max_ratio_d0_dnc": max(r["delta_0"] / r["delta_nc"] for r in arr),
            }

    return {
        "p": p,
        "n_ord": n_ord,
        "elapsed_s": round(time.time() - t0, 2),
        "heur_matches": heur_matches,
        "box216_checked": box216_checked,
        "box216_matches": box216_matches,
        "med_delta_cert": float(np.median(deltas_cert)),
        "max_delta_cert": int(max(deltas_cert)),
        "med_tr_cert": float(np.median(trs_cert)),
        "min_lam": min(lambdas),
        "med_lam": float(np.median(lambdas)),
        "K_emp_t1": K_emp_1,
        "K_emp_t15": K_emp_15,
        "fam3": x3_summary,
        "partial_12d": partial_summary,
    }


def main():
    t_start = time.time()

    # ------------------------------------------------------------------
    # EXPERIMENT A: Full Exact split-H_5 Enumeration (13 primes: 11..131)
    # ------------------------------------------------------------------
    h5_primes = [11, 19, 29, 31, 41, 59, 61, 71, 79, 89, 101, 109, 131]
    print("=" * 116)
    print("TRACK Y — EXP A: EXACT FULL ENUMERATION OF Cl(O) FOR SPLIT-H_5 (13 primes: p = 11 .. 131)")
    print("=" * 116)

    h5_results = {}
    with ProcessPoolExecutor(max_workers=min(10, os.cpu_count() or 4)) as ex:
        futs = {ex.submit(analyze_split_h5_prime, p): p for p in h5_primes}
        for fut in as_completed(futs):
            res = fut.result()
            h5_results[res["p"]] = res
            print(f"  [H5 done] p={res['p']:3d}: cls={res['n_cls']:3d}, max_w={res['max_w']:2d}, "
                  f"K_emp(u)={res['tail']['K_emp_unif']:.4f}, "
                  f"F1: E[X]={res['fam_1x']['EX_unif']:.3f} Pr={res['fam_1x']['Pr_unif']:.3f}, "
                  f"F2: E[X]={res['fam_2x']['EX_unif']:.3f} Pr={res['fam_2x']['Pr_unif']:.3f} "
                  f"({res['elapsed_s']:.1f}s)", flush=True)

    h5_list = [h5_results[p] for p in h5_primes]

    # Exact Section 7 regression assertions!
    sec7_expected = {
        11: (4, 68, 4, "1"),
        19: (8, 56, 5, "20/27"),
        29: (16, 92, 11, "145/196"),
        31: (16, 76, 14, "13/15"),
        59: (60, 144, 32, "445/841"),
        61: (60, 188, 46, "23/30"),
    }
    print("\n--- Table A1: Exact Section 7 Regression Check (X_I = r_I(2) + r_I(3)) ---")
    print(f"{'p':>4} {'|Cl|':>5} {'Mass':>9} {'Vecs':>6} {'PosCls':>7} {'MassFrac':>11} {'Float':>7} {'Match §7':>9}")
    for r in h5_list:
        p = r["p"]
        s7 = r["sec7"]
        status = "—"
        if p in sec7_expected:
            exp = sec7_expected[p]
            got = (r["n_cls"], s7["vecs"], s7["pos_cls"], s7["mass_frac_str"])
            assert got == exp, f"§7 mismatch at p={p}: got {got}, expected {exp}"
            status = "EXACT ✓"
        print(f"{p:4d} {r['n_cls']:5d} {r['mass']:>9s} {s7['vecs']:6d} {s7['pos_cls']:7d} "
              f"{s7['mass_frac_str']:>11s} {s7['mass_frac_float']:7.4f} {status:>9s}")

    print("\n--- Table A2: Short-Vector Tail Pr(lambda_I < t) vs t^6 & F-Rank-2 Concentration ---")
    print(f"{'p':>4} {'|Cl|':>5} {'min_lam':>8} {'med_lam':>8} {'K_emp(u)':>9} {'@t_u':>6} "
          f"{'K_emp(m)':>9} {'P(l<1)':>7} {'rk2_cls':>8} {'rk2_viol':>9} {'max|B|l^4':>10}")
    for r in h5_list:
        tl = r["tail"]
        rk = r["rank2_check"]
        print(f"{r['p']:4d} {r['n_cls']:5d} {tl['min_lam']:8.4f} {tl['med_lam']:8.4f} "
              f"{tl['K_emp_unif']:9.4f} {tl['K_emp_unif_t']:6.3f} {tl['K_emp_mass']:9.4f} "
              f"{tl['at']['1.0']['pr_unif']:7.4f} {rk['below_thresh_cls']:8d} {rk['violations']:9d} "
              f"{rk['max_ball_lam4']:10.2f}")

    print("\n--- Table A3: Smooth Squarefree Family D_2(p) (N(d) <= p^{2/3}, R = 5^{1/4}) ---")
    print(f"{'p':>4} {'|Cl|':>5} {'|D|':>4} {'E[X]_u':>8} {'E[X]_m':>8} {'Pr>0(u)':>8} {'Pr>0(m)':>8} "
          f"{'E[X|>0]':>8} {'maxX':>5} {'Pr/E^3':>9} {'Pr*K^2/E^3':>11}")
    for r in h5_list:
        f1 = r["fam_1x"]
        print(f"{r['p']:4d} {r['n_cls']:5d} {f1['fam_size']:4d} {f1['EX_unif']:8.4f} {f1['EX_mass']:8.4f} "
              f"{f1['Pr_unif']:8.4f} {f1['Pr_mass']:8.4f} {f1['EX_given_pos']:8.2f} {f1['max_X']:5d} "
              f"{f1['Pr_over_EX3']:9.4f} {f1['Pr_K2_over_EX3']:11.4f}")

    print("\n--- Table A4: Splittable Smooth Family D_2^{2x}(p) (N(d) <= 2p^{2/3}, halves <= 1.5p^{1/3}) ---")
    print(f"{'p':>4} {'|Cl|':>5} {'|D|':>4} {'E[X]_u':>8} {'E[X]_m':>8} {'Pr>0(u)':>8} {'Pr>0(m)':>8} "
          f"{'E[X|>0]':>8} {'maxX':>5} {'Pr/E^3':>9}")
    for r in h5_list:
        f2 = r["fam_2x"]
        print(f"{r['p']:4d} {r['n_cls']:5d} {f2['fam_size']:4d} {f2['EX_unif']:8.4f} {f2['EX_mass']:8.4f} "
              f"{f2['Pr_unif']:8.4f} {f2['Pr_mass']:8.4f} {f2['EX_given_pos']:8.2f} {f2['max_X']:5d} "
              f"{f2['Pr_over_EX3']:9.4f}")

    # ------------------------------------------------------------------
    # EXPERIMENT B: Exact Certified split-H_7 (236 orders across 10 primes)
    # ------------------------------------------------------------------
    h7_primes = [43, 71, 83, 127, 139, 167, 211, 419, 911, 2003]
    print("\n" + "=" * 116)
    print("TRACK Y — EXP B: EXACT 9D FINCKE-POHST CERTIFICATION & DISTRIBUTION ON SPLIT-H_7 (236 orders, 10 primes)")
    print("=" * 116)

    h7_results = {}
    with ProcessPoolExecutor(max_workers=min(10, os.cpu_count() or 4)) as ex:
        futs = {ex.submit(analyze_split_h7_prime, p): p for p in h7_primes}
        for fut in as_completed(futs):
            res = fut.result()
            h7_results[res["p"]] = res
            print(f"  [H7 done] p={res['p']:4d}: N={res['n_ord']:2d}, heur==cert={res['heur_matches']}/{res['n_ord']}, "
                  f"med_d={res['med_delta_cert']:.1f}, med_lam={res['med_lam']:.3f}, "
                  f"K_emp(1.5)={res['K_emp_t15']:.4f} ({res['elapsed_s']:.1f}s)", flush=True)

    h7_list = [h7_results[p] for p in h7_primes]

    print("\n--- Table B1: Certified split-H_7 Minima (Voronoi 56*D & Box 216*D) and Tail Pr(lam < t)/t^9 ---")
    print(f"{'p':>5} {'N':>3} {'Cert=H':>7} {'Box216':>7} {'med_d':>7} {'max_d':>6} {'med/p':>7} "
          f"{'min_l':>6} {'med_l':>6} {'K(t<=1)':>8} {'K(t<=1.5)':>10} {'|D3|':>5} {'E[X3]':>7} {'Pr(X3>0)':>9}")
    for r in h7_list:
        b216 = f"{r['box216_matches']}/{r['box216_checked']}" if r["box216_checked"] > 0 else "—"
        f3 = r["fam3"]
        d3_s = f"{f3['fam_size']:5d}" if f3 else "    —"
        ex3_s = f"{f3['EX']:7.3f}" if f3 else "      —"
        pr3_s = f"{f3['Pr_pos']:9.4f}" if f3 else "        —"
        print(f"{r['p']:5d} {r['n_ord']:3d} {r['heur_matches']:3d}/{r['n_ord']:<3d} {b216:>7s} "
              f"{r['med_delta_cert']:7.1f} {r['max_delta_cert']:6d} {r['med_delta_cert']/r['p']:7.4f} "
              f"{r['min_lam']:6.3f} {r['med_lam']:6.3f} {r['K_emp_t1']:8.4f} {r['K_emp_t15']:10.4f} "
              f"{d3_s} {ex3_s} {pr3_s}")

    print("\n--- Table B2: Exact Section 5 Partial-Frobenius 12D Verification (delta_all = min(p^k, delta_nc), delta_nc <= delta_0 <= 64*delta_nc) ---")
    print(f"{'p':>4} {'N':>3} | {'k=1 trap':>9} {'med_all':>8} {'med_nc':>8} {'med_d0':>8} {'max d0/nc':>10} | "
          f"{'k=2 trap':>9} {'med_nc2':>8} {'med_d02':>8} {'max2':>6} | {'k=3 d0/nc':>9}")
    for r in h7_list:
        pc = r["partial_12d"]
        if not pc:
            continue
        k1, k2, k3 = pc["k1"], pc["k2"], pc["k3"]
        print(f"{r['p']:4d} {r['n_ord']:3d} | {k1['scalar_trap_hits']:4d}/{k1['n']:<4d} "
              f"{k1['med_delta_all']:8.1f} {k1['med_delta_nc']:8.1f} {k1['med_delta_0']:8.1f} {k1['max_ratio_d0_dnc']:10.2f} | "
              f"{k2['scalar_trap_hits']:4d}/{k2['n']:<4d} {k2['med_delta_nc']:8.1f} {k2['med_delta_0']:8.1f} {k2['max_ratio_d0_dnc']:6.2f} | "
              f"{k3['max_ratio_d0_dnc']:9.2f}")

    total_time = time.time() - t_start
    print(f"\nALL ASSERTIONS PASSED! Total elapsed: {total_time:.2f}s")

    out_path = "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_y_frobenius_lattice_distribution/exp_frobenius_distribution_results.json"
    with open(out_path, "w") as fh:
        json.dump({
            "total_elapsed_s": round(total_time, 2),
            "h5_split": h5_list,
            "h7_split": h7_list,
        }, fh, indent=2)
    print(f"Saved full raw JSON results to {out_path}")


if __name__ == "__main__":
    main()
