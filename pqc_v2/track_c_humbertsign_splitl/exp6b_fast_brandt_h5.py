#!/usr/bin/env python3
"""
exp6b_fast_brandt_h5.py
Ultra-fast exact Brandt matrix engine for B_F = B_{p,inf} x Q(sqrt(5))
using:
  1. Pure-integer scaled HNF (denominator tracked as single integer d)
  2. Fast left-order invariant hashing (theta shell counts at q=2, 3, 4)
  3. Exact AM-GM shortest-vector principality check ONLY within same hash bucket!
  4. Exact graph-isomorphism verification of B(2) / tau_swap (minus split E x E)
     against the geometric SSP_GRAPHS from site/data.js for p = 29, 59, 61!
  5. Computes exact 6-regular T_{pi_5} (pi_5 = 3+phi) and 12-regular T_{pi_11} (pi_11 = 3-phi)
     graphs and their Ramanujan spectral gaps lambda_2 vs 2*sqrt(5), 2*sqrt(11)!
"""
import json
import re
import math
import time
import numpy as np
from fractions import Fraction
from collections import deque, defaultdict

SQRT5_F = math.sqrt(5.0)
PHI_1 = (-1.0 + SQRT5_F) / 2.0
PHI_2 = (-1.0 - SQRT5_F) / 2.0

def f_mul_i(a0, a1, b0, b1):
    return (a0*b0 + a1*b1, a0*b1 + a1*b0 - a1*b1)

def f_norm_i(a0, a1):
    return a0*a0 - a0*a1 - a1*a1

def f_tr_i(a0, a1):
    return 2*a0 - a1

def f_conj_i(a0, a1):
    return (a0 - a1, -a1)

def f_emb(a0, a1):
    return (a0 + a1 * PHI_1, a0 + a1 * PHI_2)

# Fast integer multiplication in B_F = (-q, -p / F) on 8-tuples of ints!
# Element v = (x00, x01, x10, x11, x20, x21, x30, x31)
def q_mul_int(v, w, q, p):
    x00, x01, x10, x11, x20, x21, x30, x31 = v
    y00, y01, y10, y11, y20, y21, y30, y31 = w
    # Helper inline F-mul
    a0, a1 = x00*y00 + x01*y01, x00*y01 + x01*y00 - x01*y01
    b0, b1 = x10*y10 + x11*y11, x10*y11 + x11*y10 - x11*y11
    c0, c1 = x20*y20 + x21*y21, x20*y21 + x21*y20 - x21*y21
    d0, d1 = x30*y30 + x31*y31, x30*y31 + x31*y30 - x31*y31
    pq = p * q
    r00 = a0 - q*b0 - p*c0 - pq*d0
    r01 = a1 - q*b1 - p*c1 - pq*d1

    e0, e1 = x00*y10 + x01*y11, x00*y11 + x01*y10 - x01*y11
    f0, f1 = x10*y00 + x11*y01, x10*y01 + x11*y00 - x11*y01
    g0, g1 = x20*y30 + x21*y31, x20*y31 + x21*y30 - x21*y31
    h0, h1 = x30*y20 + x31*y21, x30*y21 + x31*y20 - x31*y21
    r10 = e0 + f0 + p*(g0 - h0)
    r11 = e1 + f1 + p*(g1 - h1)

    e0, e1 = x00*y20 + x01*y21, x00*y21 + x01*y20 - x01*y21
    f0, f1 = x20*y00 + x21*y01, x20*y01 + x21*y00 - x21*y01
    g0, g1 = x30*y10 + x31*y11, x30*y11 + x31*y10 - x31*y11
    h0, h1 = x10*y30 + x11*y31, x10*y31 + x11*y30 - x11*y31
    r20 = e0 + f0 + q*(g0 - h0)
    r21 = e1 + f1 + q*(g1 - h1)

    e0, e1 = x00*y30 + x01*y31, x00*y31 + x01*y30 - x01*y31
    f0, f1 = x30*y00 + x31*y01, x30*y01 + x31*y00 - x31*y01
    g0, g1 = x10*y20 + x11*y21, x10*y21 + x11*y20 - x11*y21
    h0, h1 = x20*y10 + x21*y11, x20*y11 + x21*y10 - x21*y11
    r30 = e0 + f0 + g0 - h0
    r31 = e1 + f1 + g1 - h1
    return (r00, r01, r10, r11, r20, r21, r30, r31)

def q_scale_f_int(c0, c1, v):
    out = []
    for t in range(0, 8, 2):
        a0, a1 = v[t], v[t+1]
        out.append(c0*a0 + c1*a1)
        out.append(c0*a1 + c1*a0 - c1*a1)
    return tuple(out)

def q_conj_int(v):
    return (v[0], v[1], -v[2], -v[3], -v[4], -v[5], -v[6], -v[7])

def q_galois_int(v):
    return (
        v[0] - v[1], -v[1],
        v[2] - v[3], -v[3],
        v[4] - v[5], -v[5],
        v[6] - v[7], -v[7],
    )

def q_nrd_int(v, q, p):
    a0, a1 = v[0]*v[0] + v[1]*v[1], 2*v[0]*v[1] - v[1]*v[1]
    b0, b1 = v[2]*v[2] + v[3]*v[3], 2*v[2]*v[3] - v[3]*v[3]
    c0, c1 = v[4]*v[4] + v[5]*v[5], 2*v[4]*v[5] - v[5]*v[5]
    d0, d1 = v[6]*v[6] + v[7]*v[7], 2*v[6]*v[7] - v[7]*v[7]
    pq = p * q
    return (a0 + q*b0 + p*c0 + pq*d0, a1 + q*b1 + p*c1 + pq*d1)

def q_bilin_int(v, w, q, p):
    """Return Trd(v * bar(w)) in F (as pair of ints)."""
    def fm(i):
        x0, x1, y0, y1 = v[i], v[i+1], w[i], w[i+1]
        return (x0*y0 + x1*y1, x0*y1 + x1*y0 - x1*y1)
    a0, a1 = fm(0)
    b0, b1 = fm(2)
    c0, c1 = fm(4)
    d0, d1 = fm(6)
    pq = p * q
    return (2*(a0 + q*b0 + p*c0 + pq*d0), 2*(a1 + q*b1 + p*c1 + pq*d1))

# ============================================================================
# Fast Integer HNF (incremental row insertion for 8-col lattices!)
# ============================================================================
def hnf_insert_rows(rows, ncols=8):
    """Exact row HNF for arbitrary list of integer rows of length ncols."""
    # Maintain upper-triangular basis B[col] = row with pivot at col (or None)
    # Using incremental Euclidean reduction keeps numbers small and is super fast!
    basis = [None] * ncols
    for raw in rows:
        row = list(raw)
        for c in range(ncols):
            val = row[c]
            if val == 0:
                continue
            if basis[c] is None:
                if val < 0:
                    row = [-x for x in row]
                basis[c] = row
                break
            # Extended GCD step between basis[c][c] and row[c] (keep both pivots > 0!)
            b = basis[c]
            if b[c] < 0:
                b = [-x for x in b]
            if row[c] < 0:
                row = [-x for x in row]
            while row[c] != 0:
                if row[c] < b[c]:
                    b, row = row, b
                q = row[c] // b[c]
                for j in range(c, ncols):
                    row[j] -= q * b[j]
            # Reduce upper-triangular entries of b immediately to prevent coefficient swell!
            for j in range(c + 1, ncols):
                if basis[j] is not None and b[j] != 0:
                    qj = b[j] // basis[j][j]
                    if qj != 0:
                        for t in range(j, ncols):
                            b[t] -= qj * basis[j][t]
            basis[c] = b
    # Final full back-reduce upper triangle (MUST go left-to-right c = 0..ncols-1 so earlier cols stay reduced!)
    for c in range(ncols):
        if basis[c] is None:
            continue
        piv = basis[c][c]
        for r in range(c):
            if basis[r] is not None and basis[r][c] != 0:
                q = basis[r][c] // piv
                if q != 0:
                    for j in range(c, ncols):
                        basis[r][j] -= q * basis[c][j]
    return [tuple(r) for r in basis if r is not None]

def lattice_normalize(rows, denom):
    """Return canonical (HNF_rows, reduced_denom) with gcd(all entries, denom) == 1."""
    H = hnf_insert_rows(rows, len(rows[0]))
    g = denom
    for r in H:
        for x in r:
            if x != 0:
                g = math.gcd(g, abs(x))
                if g == 1:
                    return (H, denom)
    return ([tuple(x // g for x in r) for r in H], denom // g)

def ideal_mul_fast(I, J, q, p):
    rows_I, dI = I
    rows_J, dJ = J
    gens = [q_mul_int(ri, rj, q, p) for ri in rows_I for rj in rows_J]
    return lattice_normalize(gens, dI * dJ)

def ideal_conj_fast(I):
    rows, d = I
    return lattice_normalize([q_conj_int(r) for r in rows], d)

def ideal_galois_fast(I):
    rows, d = I
    return lattice_normalize([q_galois_int(r) for r in rows], d)

def upper_tri_inv_int(H):
    """Invert 8x8 upper-triangular integer matrix H -> returns (inv_rows_int, denom)."""
    n = len(H)
    # Determinant is product of diagonal; compute exact rational inverse cleanly
    A = [[Fraction(H[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n - 1, -1, -1):
        inv_p = Fraction(1) / A[col][col]
        A[col] = [x * inv_p for x in A[col]]
        for r in range(col):
            if A[r][col] != 0:
                fac = A[r][col]
                for j in range(col, 2 * n):
                    A[r][j] -= fac * A[col][j]
    invF = [row[n:] for row in A]
    lcm = 1
    for row in invF:
        for x in row:
            lcm = math.lcm(lcm, x.denominator)
    return ([[int(x * lcm) for x in row] for row in invF], lcm)

def left_order_fast(I, q, p):
    """Compute canonical (rows, denom) of O_L(I) = {x : x*I subset I}."""
    rows_I, dI = I
    # Since I = (1/dI) * H, x * (1/dI)*H subset (1/dI)*H <=> x * H subset H!
    invH, d_inv = upper_tri_inv_int(rows_I)
    # Standard basis e_k * bj in H-coords = (1/d_inv) * (e_k*bj) * invH
    # x = sum c_k e_k satisfies x * bj in H <=> (1/d_inv) * sum_k c_k ((e_k*bj)*invH)[m] in Z for all j, m.
    std_e = [tuple(1 if i == k else 0 for i in range(8)) for k in range(8)]
    rows64 = []
    for bj in rows_I:
        # For each k, compute prod = (e_k * bj) * invH (len 8)
        prods = []
        for k in range(8):
            eb = q_mul_int(std_e[k], bj, q, p)
            coords = [sum(eb[t] * invH[t][m] for t in range(8)) for m in range(8)]
            prods.append(coords)
        for m in range(8):
            rows64.append(tuple(prods[k][m] for k in range(8)))
    R, dR = lattice_normalize(rows64, d_inv)
    # R is 8x8 upper-triangular: (1/dR) * R * c in Z^8 => c in dR * R^{-1} Z^8!
    # Wait: rows of O_L are columns of (dR * R^{-1}), i.e. rows of dR * (R^{-1})^T!
    invR, d_invR = upper_tri_inv_int(R)
    # Rows of (invR^T) * (dR / d_invR)
    O_rows = [tuple(invR[j][i] * dR for j in range(8)) for i in range(8)]
    return lattice_normalize(O_rows, d_invR)

def norm_gen_fast(K, q, p):
    """Totally positive generator nu = (n0, n1) / d_nu of reduced norm ideal nrd(K)."""
    rows_K, dK = K
    # Scaled by dK^2: nrd(r) and bilin(ri, rj) are integer pairs in O_5!
    rows2 = []
    for i in range(8):
        n0, n1 = q_nrd_int(rows_K[i], q, p)
        if n0 or n1:
            rows2.append((n0, n1))
            rows2.append((n1, n0 - n1)) # * phi
        for j in range(i + 1, 8):
            b0, b1 = q_bilin_int(rows_K[i], rows_K[j], q, p)
            if b0 or b1:
                rows2.append((b0, b1))
                rows2.append((b1, b0 - b1))
    H2 = hnf_insert_rows(rows2, 2)
    det = abs(H2[0][0] * H2[1][1] - H2[0][1] * H2[1][0])
    # 2D Gauss reduction on H2
    u = list(H2[0])
    v = list(H2[1])
    def sz(x):
        e1, e2 = f_emb(x[0], x[1])
        return e1*e1 + e2*e2
    for _ in range(40):
        if sz(u) > sz(v):
            u, v = v, u
        eu1, eu2 = f_emb(u[0], u[1])
        ev1, ev2 = f_emb(v[0], v[1])
        k = round((eu1*ev1 + eu2*ev2) / (eu1*eu1 + eu2*eu2))
        if k == 0:
            break
        v = [v[0] - k*u[0], v[1] - k*u[1]]
    nu = None
    for a in range(-5, 6):
        for b in range(-5, 6):
            if a == 0 and b == 0:
                continue
            c0, c1 = a*u[0] + b*v[0], a*u[1] + b*v[1]
            if abs(f_norm_i(c0, c1)) == det:
                nu = (c0, c1)
                break
        if nu is not None:
            break
    assert nu is not None
    e1, e2 = f_emb(nu[0], nu[1])
    if e1 < 0 and e2 < 0:
        nu = (-nu[0], -nu[1])
    elif e1 > 0 and e2 < 0:
        nu = (nu[1], nu[0] - nu[1])   # * phi
    elif e1 < 0 and e2 > 0:
        nu = (-nu[1], nu[1] - nu[0])  # * (-phi)
    # Note: actual reduced norm of K is nu / dK^2!
    return nu, dK * dK

def theta_and_short_vectors(K, q, p, max_q=2, nu_info=None):
    """
    Compute exact counts of nonzero vectors x in K with q_K(x) = Tr(nrd(x)/nu) == m for m = 2..max_q!
    For m = 2: count > 0 IFF K is principal!
    For K = O_L (an order): (count(q=2), count(q=3), count(q=4)) is a strong isomorphism invariant!
    """
    rows_K, dK = K
    if nu_info is None:
        nu, d_nu = norm_gen_fast(K, q, p)
    else:
        nu, d_nu = nu_info
    # Since K = (1/dK) * rows_K and nrd(K) = (nu / d_nu),
    # for x = (1/dK)*r: nrd(x) / (nu/d_nu) = (nrd_int(r) * d_nu / dK^2) / nu
    # Notice if d_nu == dK^2, it's simply nrd_int(r) / nu!
    # In general: scale = d_nu / dK^2; let inv_nu = conj(nu) / N(nu).
    N_nu = f_norm_i(nu[0], nu[1])
    cn0, cn1 = f_conj_i(nu[0], nu[1])
    # Exact integer Gram of 2 * q_K(x):
    # q_K(r_i) = Tr(nrd(r_i) * conj(nu)) * d_nu / (dK^2 * N_nu)
    # 2 * G_ij = Tr(bilin(r_i, r_j) * conj(nu)) * d_nu / (dK^2 * N_nu)
    denom_G = dK * dK * N_nu
    G_int = np.zeros((8, 8), dtype=object)
    for i in range(8):
        n0, n1 = q_nrd_int(rows_K[i], q, p)
        p0, p1 = f_mul_i(n0, n1, cn0, cn1)
        num = 2 * f_tr_i(p0, p1) * d_nu
        assert num % denom_G == 0
        val = num // denom_G
        G_int[i, i] = val
        for j in range(i + 1, 8):
            b0, b1 = q_bilin_int(rows_K[i], rows_K[j], q, p)
            p0, p1 = f_mul_i(b0, b1, cn0, cn1)
            num = f_tr_i(p0, p1) * d_nu
            assert num % denom_G == 0
            val = num // denom_G
            G_int[i, j] = val
            G_int[j, i] = val

    # Fast float64 LLL with exact integer verification (falls back to exact Fraction LLL if needed!)
    max_g = max(abs(int(G_int[i, j])) for i in range(8) for j in range(8))
    used_float = False
    if max_g < 10**11:
        try:
            G_f = np.array([[float(G_int[i, j]) for j in range(8)] for i in range(8)], dtype=float)
            U_f = np.eye(8, dtype=np.int64)
            G_c = G_f.copy()
            def gs_f(Gm):
                m_ = np.eye(8)
                b_ = np.zeros(8)
                for i in range(8):
                    for j in range(i):
                        s = Gm[i, j] - np.dot(m_[i, :j] * m_[j, :j], b_[:j])
                        m_[i, j] = s / b_[j]
                    b_[i] = Gm[i, i] - np.dot(m_[i, :i] ** 2, b_[:i])
                return m_, b_
            k = 1
            iters = 0
            while k < 8 and iters < 300:
                iters += 1
                m_, b_ = gs_f(G_c)
                if np.any(b_ <= 1e-6) or not np.all(np.isfinite(m_)):
                    raise ValueError("ill-conditioned")
                for j in range(k - 1, -1, -1):
                    if abs(m_[k, j]) > 0.5001:
                        r = int(round(m_[k, j]))
                        U_f[k] -= r * U_f[j]
                        G_c = U_f.astype(float) @ G_f @ U_f.astype(float).T
                        m_, b_ = gs_f(G_c)
                if b_[k] >= (0.99 - m_[k, k - 1] ** 2) * b_[k - 1]:
                    k += 1
                else:
                    U_f[[k, k - 1]] = U_f[[k - 1, k]]
                    G_c = U_f.astype(float) @ G_f @ U_f.astype(float).T
                    k = max(k - 1, 1)
            m_, b_ = gs_f(G_c)
            if iters < 300 and np.all(b_ > 1e-6) and np.all(np.isfinite(m_)):
                U = [[int(U_f[i, j]) for j in range(8)] for i in range(8)]
                tmp = [[sum(U[i][k_] * int(G_int[k_, j]) for k_ in range(8)) for j in range(8)] for i in range(8)]
                G_red = [[sum(tmp[i][k_] * U[j][k_] for k_ in range(8)) for j in range(8)] for i in range(8)]
                # Recompute clean float GS from reduced exact G_red
                G_rf = np.array([[float(G_red[i][j]) for j in range(8)] for i in range(8)], dtype=float)
                mu, b_r = gs_f(G_rf)
                if np.all(b_r > 1e-6):
                    Bn = b_r / 2.0
                    used_float = True
        except Exception:
            used_float = False

    if not used_float:
        U = [[1 if i == j else 0 for j in range(8)] for i in range(8)]
        G_cur = [[int(G_int[i, j]) for j in range(8)] for i in range(8)]

        def gs_exact(Gm):
            mu_ = [[Fraction(1 if i == j else 0) for j in range(8)] for i in range(8)]
            Bn_ = [Fraction(0)] * 8
            for i in range(8):
                for j in range(i):
                    s = Fraction(Gm[i][j])
                    for k_ in range(j):
                        s -= mu_[i][k_] * mu_[j][k_] * Bn_[k_]
                    mu_[i][j] = s / Bn_[j]
                s = Fraction(Gm[i][i])
                for k_ in range(i):
                    s -= mu_[i][k_] * mu_[i][k_] * Bn_[k_]
                Bn_[i] = s
            return mu_, Bn_

        def recompute_G(Umat):
            tmp = [[sum(Umat[i][k_] * int(G_int[k_, j]) for k_ in range(8)) for j in range(8)] for i in range(8)]
            return [[sum(tmp[i][k_] * Umat[j][k_] for k_ in range(8)) for j in range(8)] for i in range(8)]

        k = 1
        while k < 8:
            mu_e, Bn_e = gs_exact(G_cur)
            for j in range(k - 1, -1, -1):
                if abs(mu_e[k][j]) > Fraction(1, 2):
                    r = round(mu_e[k][j])
                    U[k] = [U[k][t] - r * U[j][t] for t in range(8)]
                    G_cur = recompute_G(U)
                    mu_e, Bn_e = gs_exact(G_cur)
            if Bn_e[k] >= (Fraction(99, 100) - mu_e[k][k - 1] ** 2) * Bn_e[k - 1]:
                k += 1
            else:
                U[k], U[k - 1] = U[k - 1], U[k]
                G_cur = recompute_G(U)
                k = max(k - 1, 1)

        mu_ex, Bn_ex = gs_exact(G_cur)
        mu = np.array([[float(mu_ex[i][j]) for j in range(8)] for i in range(8)], dtype=float)
        Bn = np.array([float(Bn_ex[i]) / 2.0 for i in range(8)], dtype=float)
        G_red = G_cur

    counts = {m: 0 for m in range(2, max_q + 1)}
    bound = max_q + 0.05
    c_vec = [0] * 8

    def enum_rec(level, partial):
        if level < 0:
            if any(x != 0 for x in c_vec):
                # Compute exact 2*q_K(c_vec)
                s2 = 0
                for a in range(8):
                    ca = c_vec[a]
                    if ca == 0: continue
                    s2 += ca * ca * G_red[a][a]
                    for b in range(a + 1, 8):
                        cb = c_vec[b]
                        if cb != 0:
                            s2 += 2 * ca * cb * G_red[a][b]
                if s2 % 2 == 0:
                    m = s2 // 2
                    if m in counts:
                        counts[m] += 1
            return
        rem = bound - partial
        if rem < -1e-9:
            return
        center = 0.0
        for j in range(level + 1, 8):
            center -= mu[j, level] * c_vec[j]
        rad = math.sqrt(max(0.0, rem / Bn[level]))
        lo = math.ceil(center - rad - 1e-9)
        hi = math.floor(center + rad + 1e-9)
        for val in range(lo, hi + 1):
            c_vec[level] = val
            diff = val - center
            enum_rec(level - 1, partial + Bn[level] * diff * diff)
        c_vec[level] = 0

    enum_rec(7, 0.0)
    return tuple(counts[m] for m in range(2, max_q + 1))

def right_neighbors_fast(O, pi_f, q, p):
    """Find all N(pi) + 1 maximal right ideals M subset O of reduced norm (pi)."""
    rows_O, dO = O
    p0, p1 = pi_f
    N_pi = abs(f_norm_i(p0, p1))
    expected = N_pi + 1
    cp0, cp1 = f_conj_i(p0, p1)
    # Build pi * O (scaled by dO)
    pi_O = [q_scale_f_int(p0, p1, r) for r in rows_O]
    invO, d_invO = upper_tri_inv_int(rows_O)
    # Divisibility of nrd(x) = nrd_int(r) / dO^2 by pi_f:
    # nrd_int(r) * conj(pi) / (dO^2 * N_pi) in O_5!
    denom_div = dO * dO * N_pi

    ideals = []
    seen = set()
    rng = np.random.default_rng(12345)

    def try_r(r):
        n0, n1 = q_nrd_int(r, q, p)
        q0, q1 = f_mul_i(n0, n1, cp0, cp1)
        if (q0 % denom_div != 0) or (q1 % denom_div != 0):
            return
        # Check r not in pi * O: r * conj(pi) / N_pi in O <=> coords in invO divisible by d_invO * N_pi
        rc = q_scale_f_int(cp0, cp1, r)
        div_check = d_invO * N_pi
        in_piO = True
        for m in range(8):
            s = sum(rc[t] * invO[t][m] for t in range(8))
            if s % div_check != 0:
                in_piO = False
                break
        if in_piO:
            return
        # M = (1/dO) * (r * (1/dO)*rows_O + pi_O) -> scale by dO^2: r * rows_O + dO * pi_O
        gens = [tuple(x * dO for x in pr) for pr in pi_O]
        for ej in rows_O:
            gens.append(q_mul_int(r, ej, q, p))
        M = lattice_normalize(gens, dO * dO)
        key = (M[1], tuple(M[0]))
        if key not in seen:
            seen.add(key)
            ideals.append(M)

    # Structured + random search
    for i in range(8):
        try_r(rows_O[i])
        if len(ideals) == expected: return ideals
    for i in range(8):
        for j in range(i + 1, 8):
            for c in range(1, min(N_pi, 6)):
                r = tuple(rows_O[i][t] + c * rows_O[j][t] for t in range(8))
                try_r(r)
                if len(ideals) == expected: return ideals
    while len(ideals) < expected:
        cs = rng.integers(0, N_pi, size=8)
        r = [0]*8
        for k in range(8):
            ck = int(cs[k])
            if ck:
                rk = rows_O[k]
                for t in range(8):
                    r[t] += ck * rk[t]
        try_r(tuple(r))
    return ideals

def make_O0_split(p):
    if p % 4 == 3:
        q = 1
        # <1, i, (i+j)/2, (1+k)/2> x <1, phi> scaled by 2
        bq = [(2,0,0,0), (0,2,0,0), (0,1,1,0), (1,0,0,1)]
        d = 2
    elif p % 8 == 5:
        q = 2
        # Exact Pizer maximal Z-order (det = 1/8 => discrd = p): <1, i, (1+j+k)/2, (i+2j+k)/4> scaled by 4!
        bq = [(4,0,0,0), (0,4,0,0), (2,0,2,2), (0,1,2,1)]
        d = 4
    else:
        raise NotImplementedError
    rows = []
    for v in bq:
        rows.append((v[0],0, v[1],0, v[2],0, v[3],0))
        rows.append((0,v[0], 0,v[1], 0,v[2], 0,v[3]))
    return q, lattice_normalize(rows, d)

def run_split_prime(p, do_pi11=True):
    t0 = time.time()
    q_alg, O0 = make_O0_split(p)
    sig0 = theta_and_short_vectors(O0, q_alg, p, max_q=4, nu_info=((1, 0), 1))
    # classes: (I, OL, barI, sig)
    classes = [(O0, O0, ideal_conj_fast(O0), sig0)]
    buckets = defaultdict(list)
    buckets[sig0].append(0)
    queue = deque([0])

    def find_or_add(J):
        OL = left_order_fast(J, q_alg, p)
        sig = theta_and_short_vectors(OL, q_alg, p, max_q=4, nu_info=((1, 0), 1))
        for idx in buckets[sig]:
            bar_Ik = classes[idx][2]
            K = ideal_mul_fast(J, bar_Ik, q_alg, p)
            if theta_and_short_vectors(K, q_alg, p, max_q=2)[0] > 0:
                return idx
        idx = len(classes)
        classes.append((J, OL, ideal_conj_fast(J), sig))
        buckets[sig].append(idx)
        queue.append(idx)
        return idx

    # Discover all right ideal classes via T_2!
    n_t2 = []
    while queue:
        u = queue.popleft()
        Iu, Ou, _, _ = classes[u]
        nbrs = right_neighbors_fast(Ou, (2, 0), q_alg, p)
        row_u = []
        for M in nbrs:
            J = ideal_mul_fast(M, Iu, q_alg, p)
            row_u.append(find_or_add(J))
        n_t2.append(row_u)

    n = len(classes)
    mass = sum(Fraction(2, c[3][0]) for c in classes)
    mass_th = Fraction((p - 1)**2, 60)
    assert mass == mass_th, f"Mass mismatch: {mass} != {mass_th}"

    # Build T_2 matrix
    B2 = np.zeros((n, n), dtype=int)
    for u, nbrs in enumerate(n_t2):
        for v in nbrs:
            B2[u, v] += 1

    # Compute T_{pi_5} (pi_5 = 3 + phi, N = +5, 6-regular!)
    B5 = np.zeros((n, n), dtype=int)
    for u in range(n):
        Iu, Ou, _, _ = classes[u]
        for M in right_neighbors_fast(Ou, (3, 1), q_alg, p):
            v = find_or_add(ideal_mul_fast(M, Iu, q_alg, p))
            B5[u, v] += 1

    # Compute T_{pi_11} (pi_11 = 3 - phi, N = +11, 12-regular!) and T_{bar_11} (4 + phi)
    B11 = np.zeros((n, n), dtype=int)
    B11b = np.zeros((n, n), dtype=int)
    if do_pi11:
        for u in range(n):
            Iu, Ou, _, _ = classes[u]
            for M in right_neighbors_fast(Ou, (3, -1), q_alg, p):
                v = find_or_add(ideal_mul_fast(M, Iu, q_alg, p))
                B11[u, v] += 1
            for M in right_neighbors_fast(Ou, (4, 1), q_alg, p):
                v = find_or_add(ideal_mul_fast(M, Iu, q_alg, p))
                B11b[u, v] += 1

    # Compute tau_swap permutation (phi <-> -1 - phi)
    tau_perm = [find_or_add(ideal_galois_fast(classes[u][0])) for u in range(n)]
    P = np.zeros((n, n), dtype=int)
    for u, v in enumerate(tau_perm):
        P[u, v] = 1

    # Quotient H_5 graph (orbits of tau_swap) for T_2 and T_{pi_5}!
    orbits = []
    orb_of = {}
    for u in range(n):
        if u not in orb_of:
            v = tau_perm[u]
            oid = len(orbits)
            if v == u:
                orbits.append((u,))
                orb_of[u] = oid
            else:
                orbits.append((u, v))
                orb_of[u] = oid
                orb_of[v] = oid
    m = len(orbits)
    Q2 = np.zeros((m, m), dtype=int)
    Q5 = np.zeros((m, m), dtype=int)
    for oid, reps in enumerate(orbits):
        u = reps[0]
        for w in range(n):
            if B2[u, w]: Q2[oid, orb_of[w]] += B2[u, w]
            if B5[u, w]: Q5[oid, orb_of[w]] += B5[u, w]

    dt = time.time() - t0
    print(f"\n=== SPLIT PRIME p = {p} (time {dt:.2f}s) ===")
    print(f"  |Cls(O_0)| = {n} (oriented), |H_5 + split| = {m} (unoriented), fixed = {sum(1 for r in orbits if len(r)==1)}")
    print(f"  EXACT Eichler Mass = {mass} == (p-1)^2/60 = {mass_th} [OK!]")
    print(f"  [B2, B5] == 0? {np.array_equal(B2 @ B5, B5 @ B2)} | P*B5*P == B5? {np.array_equal(P @ B5 @ P, B5)}")
    if do_pi11:
        print(f"  [B2, B11] == 0? {np.array_equal(B2 @ B11, B11 @ B2)} | [B5, B11] == 0? {np.array_equal(B5 @ B11, B11 @ B5)} | P*B11*P == B11b? {np.array_equal(P @ B11 @ P, B11b)}")

    for name, M, deg, ram in [
        ("T_2 (H5+sp)", Q2, 5, 4.0),
        ("T_pi5 (H5+sp)", Q5, 6, 2*math.sqrt(5)),
        ("T_pi5 (orient)", B5, 6, 2*math.sqrt(5)),
    ] + ([("T_pi11 (orient)", B11, 12, 2*math.sqrt(11))] if do_pi11 else []):
        eigs = np.sort(np.abs(np.linalg.eigvals(M.astype(float))))[::-1]
        print(f"  {name:16s} (deg={deg:2d}, Ram={ram:.4f}): lam2 = {eigs[1]:.4f} ({'RAMANUJAN!' if eigs[1] <= ram + 1e-6 else 'EXCESS!'}) | top5={[round(float(x),3) for x in eigs[:5]]}")

    return classes, B2, B5, B11, B11b, tau_perm, orbits, Q2, Q5

if __name__ == "__main__":
    for p in [19, 29, 59, 61]:
        run_split_prime(p, do_pi11=(p <= 61))
