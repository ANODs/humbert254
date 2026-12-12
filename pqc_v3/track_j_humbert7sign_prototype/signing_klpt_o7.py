#!/usr/bin/env python3
"""
signing_klpt_o7.py
Deliverable J1 (Track J, PQC v3):
Full Two-Ideal Cubic `SigningKLPT` over Arbitrary Maximal O_7^+-Orders O_pk
in B_p = (-1, -p / F_7), where F_7 = Q(2*cos(2*pi/7)) and O_7^+ = Z[alpha]
(alpha^3 + alpha^2 - 2*alpha - 1 = 0).

Given:
  - Secret key left O_0-ideal I_sk  (norm N_sk,  right order O_pk  = O_R(I_sk))
  - Commitment left O_0-ideal I_com (norm N_com, right order O_com = O_R(I_com))
  - Challenge  left O_com-ideal I_ch (norm 2^{L_ch}, right order O_ch = O_R(I_ch))
  - Connecting (O_pk, O_ch)-ideal J = bar(I_sk) * I_com * I_ch (normalized)

Computes a strictly equivalent, PRIMITIVE, NON-BACKTRACKING (against hat(I_ch))
left O_pk-ideal I_resp ~ J of exact smooth norm 2^{e_2} (and coprime pi_7^{e_7})
that DOES NOT collapse through O_0, using:
  1. Equivalent prime-norm secret ideal I_tau ~ I_sk of norm nu_tau (q_tau = N(nu_tau) ~ p^{3/2}).
  2. Conjugation J' = alpha_tau * J * alpha_tau^{-1} (left O_pk'-ideal, O_pk' = O_R(I_tau)).
  3. 12D weighted exact integer LLL directly on nu_tau * J' = bar(I_tau) * (I_tau * J') subset O_0
     with exact positive-definite Gram form Tr_{F_7/Q}(adj(nu_tau)^2 * Trd(x * bar(y)))
     -> prime-norm equivalent left O_pk'-ideal L_1 ~ J' of norm nu_L (gcd(q_tau, q_L) = 1).
  4. Pullback L = O_0 * nu_L + I_tau * L_1 (left O_0-ideal of exact norm nu_L, index q_L^2).
  5. RepresentInteger_O7 -> gamma in O_0 of norm nu_L * M_1.
  6. Double-modulus Eichler constraints:
       - IdealModConstraint   mod nu_L:   gamma * (C_L*j   + D_L*k)   in L                 (mod nu_L   * O_0)
       - EichlerModConstraint mod nu_tau: gamma * (C_tau*j + D_tau*k) in O_0 cap O_R(I_tau)(mod nu_tau * O_0)
  7. 6D CRT Eichler-order StrongApproximation_O7 modulo N = nu_tau * nu_L (index Q^3 in Z^6)
     + 1-hop Voronoi & 6D LLL O_7^+[i]-Cornacchia -> mu of exact norm M_2 = 2^{e'} (or 7^{k_2}).
  8. Exact recovery: beta = gamma * mu in L cap (O_0 cap O_R(I_tau)) => beta in L_1,
     I'_resp = L_1 * (bar(beta) / nu_L), conjugated back to O_pk with explicit witness beta_resp in J!

100% pure Python (zero external dependencies) & zero algebraic shortcuts.
"""
import math
import time
import random
from fractions import Fraction
import sys

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_g_cubic_klpt_and_hybrid")
from o7_klpt_crypto import (
    o7_add, o7_sub, o7_neg, o7_mul, o7_scale, o7_tr, o7_norm,
    o7_is_tot_pos, o7_adj, o7_div_exact, o7_balance_tot_pos,
    _o7_tr_dot, is_probable_prime, sqrt_mod_prime, o7_alpha_mod_prime,
    solve_sum_two_squares_o7_try, exact_integer_lll,
    o0_to_2x, x2_to_o0, o7_quat_to_2x, q_mul_2x, q_conj_2x,
    q_scale_o7_2x, q_nrd_2x, q_gram_entry_2x, q_div_o7_exact_2x,
    hnf_z12, in_hnf_z12, hnf_index_12, O0_BASIS_2X,
    left_ideal_mul_right_elt, represent_integer_o7,
    solve_ideal_mod_constraint_o7, random_primitive_2power_ideal_o7,
    verify_maximal_order_gram,
)

# Certified Track F + Track J H_7 Primes (ALL p == 27 mod 28 => p == 3 mod 4 AND p == 6 mod 7!)
# Satisfy BOTH B_p = (-1, -p / F_7) maximal order O_0 AND Track F deterministic superspecial seed gamma(t_{sqrt(-7)})!
P88_H7  = (1 << 87)  + 243   # 88-bit Grover-128 (|V| ~ 2^255), exact Track F p88!
P130_H7 = (1 << 129) + 75    # 130-bit Tani-128  (|V| ~ 2^381), exact Track F p130!


# ============================================================================
# 1. Exact Fractional Lattice Arithmetic in B_p / F_7 (stored as (H_z12, den_int))
# ============================================================================
def _gcd_list(vals):
    g = 0
    for v in vals:
        g = math.gcd(g, abs(v))
        if g == 1:
            return 1
    return g


def lat_normalize(rows_z12, den):
    """Canonical (H_z12, den) in lowest terms with positive integer den."""
    assert den > 0
    H = hnf_z12(rows_z12)
    assert len(H) == 12, f"Expected rank 12 lattice, got {len(H)}"
    g = den
    for row in H:
        for x in row:
            g = math.gcd(g, abs(x))
            if g == 1:
                return (H, den)
    if g > 1:
        H = [tuple(x // g for x in row) for row in H]
        den //= g
    return (H, den)


def lat_contains(elem_o0, elem_den, lat):
    """True iff (elem_o0 / elem_den) lies in lat = (H, d)."""
    H, d = lat
    g = math.gcd(d, elem_den)
    m_e = d // g
    m_h = elem_den // g
    scaled = tuple(x * m_e for x in elem_o0)
    if m_h == 1:
        return in_hnf_z12(scaled, H)
    H_s = [tuple(x * m_h for x in row) for row in H]
    return in_hnf_z12(scaled, H_s)


def lat_subset(lat1, lat2):
    H1, d1 = lat1
    for row in H1:
        if not lat_contains(row, d1, lat2):
            return False
    return True


def lat_equal(lat1, lat2):
    return lat1[1] == lat2[1] and lat1[0] == lat2[0]


def lat_index(lat_big, lat_small):
    """Exact positive integer index [lat_big : lat_small] (rank 12 over Z)."""
    num = hnf_index_12(lat_small[0]) * (lat_big[1] ** 12)
    den = hnf_index_12(lat_big[0]) * (lat_small[1] ** 12)
    assert num % den == 0, f"Non-integer index: {num}/{den}"
    return num // den


def lat_scale_int(k, lat):
    H, d = lat
    g = math.gcd(k, d)
    k //= g
    d //= g
    if k == 1:
        return (H, d)
    return ([tuple(x * k for x in row) for row in H], d)


def lat_conj(lat):
    H, d = lat
    rows = [x2_to_o0(q_conj_2x(o0_to_2x(r))) for r in H]
    return lat_normalize(rows, d)


def lat_mul(lat1, lat2, p):
    H1, d1 = lat1
    H2, d2 = lat2
    v1 = [o0_to_2x(r) for r in H1]
    v2 = [o0_to_2x(r) for r in H2]
    rows = []
    for a in v1:
        for b in v2:
            rows.append(x2_to_o0(q_mul_2x(a, b, p)))
    return lat_normalize(rows, d1 * d2)


def lat_add(lat1, lat2):
    H1, d1 = lat1
    H2, d2 = lat2
    lcm = (d1 * d2) // math.gcd(d1, d2)
    m1 = lcm // d1
    m2 = lcm // d2
    rows = [tuple(x * m1 for x in r) for r in H1] + [tuple(x * m2 for x in r) for r in H2]
    return lat_normalize(rows, lcm)


def lat_mul_right_elt(lat, elt_2x, elt_den_o7, p):
    """Compute lat * (elt / elt_den_o7) where elt_2x in O_0 (2x-form) and elt_den_o7 in O_7^+."""
    H, d = lat
    q_den = o7_norm(elt_den_o7)
    adj_den = o7_adj(elt_den_o7)
    if q_den < 0:
        q_den = -q_den
        adj_den = o7_neg(adj_den)
    elt_scaled = q_scale_o7_2x(adj_den, elt_2x)
    rows = []
    for r in H:
        prod = q_mul_2x(o0_to_2x(r), elt_scaled, p)
        rows.append(x2_to_o0(prod))
    return lat_normalize(rows, d * q_den)


def lat_conj_by_elt(lat, alpha_2x, p):
    """Compute alpha * lat * alpha^{-1} = (alpha * lat * bar(alpha)) / nrd(alpha)."""
    nrd = q_nrd_2x(alpha_2x, p)
    q_n = o7_norm(nrd)
    adj_n = o7_adj(nrd)
    if q_n < 0:
        q_n = -q_n
        adj_n = o7_neg(adj_n)
    alpha_bar_s = q_scale_o7_2x(adj_n, q_conj_2x(alpha_2x))
    H, d = lat
    rows = []
    for r in H:
        v = q_mul_2x(alpha_2x, o0_to_2x(r), p)
        v = q_mul_2x(v, alpha_bar_s, p)
        rows.append(x2_to_o0(v))
    return lat_normalize(rows, d * q_n)


def right_order_of_o0_ideal(H_I, norm_I_o7, p):
    """Exact right order O_R(I) = (1 / norm_I) * bar(I) * I for an integral left O_0-ideal I."""
    lat_I = (H_I, 1)
    prod = lat_mul(lat_conj(lat_I), lat_I, p)
    one_2x = o7_quat_to_2x((1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0))
    return lat_mul_right_elt(prod, one_2x, norm_I_o7, p)


def verify_left_order_contains(O_lat, I_lat, p):
    HO, dO = O_lat
    HI, dI = I_lat
    vO = [o0_to_2x(r) for r in HO]
    vI = [o0_to_2x(r) for r in HI]
    denom = dO * dI
    for a in vO:
        for b in vI:
            prod = x2_to_o0(q_mul_2x(a, b, p))
            if not lat_contains(prod, denom, I_lat):
                return False
    return True


def verify_right_order_contains(I_lat, O_lat, p):
    HO, dO = O_lat
    HI, dI = I_lat
    vO = [o0_to_2x(r) for r in HO]
    vI = [o0_to_2x(r) for r in HI]
    denom = dO * dI
    for a in vI:
        for b in vO:
            prod = x2_to_o0(q_mul_2x(a, b, p))
            if not lat_contains(prod, denom, I_lat):
                return False
    return True


# ============================================================================
# 2. Equivalent Prime-Norm Ideal over O_0 (preferring q == 3 mod 4)
#    AND Weighted 12D Exact Integer LLL over O_pk' = O_R(I_tau)
# ============================================================================
def equiv_prime_ideal_o7_q3(H, norm_I, p):
    """Find prime-norm left O_0-ideal I_tau ~ I of norm nu_tau, preferring q_tau == 3 (mod 4)."""
    vecs_2x = [o0_to_2x(r) for r in H]
    G = [[0] * 12 for _ in range(12)]
    for i in range(12):
        for j in range(i, 12):
            val = q_gram_entry_2x(vecs_2x[i], vecs_2x[j], p)
            G[i][j] = val
            G[j][i] = val

    B_red = exact_integer_lll(H, G)
    red_2x = [o0_to_2x(r) for r in B_red]

    def check_alpha(a2x):
        nrd = q_nrd_2x(a2x, p)
        nu = o7_div_exact(nrd, norm_I)
        if nu is None or not o7_is_tot_pos(nu):
            return None
        q = o7_norm(nu)
        if q <= 13 or q == p or (q & 1) == 0:
            return None
        if not is_probable_prime(q):
            return None
        nu_bal, a, b, u, _ = o7_balance_tot_pos(nu)
        if a != 0 or b != 0:
            a2x = q_scale_o7_2x(u, a2x)
        return (nu_bal, q, a2x)

    candidates = []
    for i in range(12):
        res = check_alpha(red_2x[i])
        if res is not None:
            candidates.append(res)
    if sum(1 for c in candidates if (c[1] & 3) == 3) < 4:
        for i in range(12):
            for j in range(i + 1, 12):
                for sgn in (1, -1):
                    v = tuple(red_2x[i][t] + sgn * red_2x[j][t] for t in range(12))
                    res = check_alpha(v)
                    if res is not None:
                        candidates.append(res)
                        if sum(1 for c in candidates if (c[1] & 3) == 3) >= 4:
                            break
                if sum(1 for c in candidates if (c[1] & 3) == 3) >= 4:
                    break
            if sum(1 for c in candidates if (c[1] & 3) == 3) >= 4:
                break
    if not any((c[1] & 3) == 3 for c in candidates):
        rng = random.Random(7779)
        for trial in range(6000):
            bound = 2 if trial < 2000 else 3
            k_use = 8 if trial < 1500 else 12
            cs = [rng.randint(-bound, bound) for _ in range(k_use)]
            if not any(cs):
                continue
            v = [0] * 12
            for idx, c in enumerate(cs):
                if c:
                    ri = red_2x[idx]
                    for t in range(12):
                        v[t] += c * ri[t]
            res = check_alpha(tuple(v))
            if res is not None:
                candidates.append(res)
                if sum(1 for c in candidates if (c[1] & 3) == 3) >= 4:
                    break

    assert candidates, "Failed to find prime-norm I_tau ~ I_sk!"
    q3 = [c for c in candidates if (c[1] & 3) == 3]
    chosen = min(q3, key=lambda c: c[1]) if q3 else min(candidates, key=lambda c: c[1])
    nu_bal, q, alpha_2x = chosen
    H_prime = left_ideal_mul_right_elt(H, q_conj_2x(alpha_2x), norm_I, p)
    return H_prime, nu_bal, q, alpha_2x


def q_weighted_gram_2x_o7(v, w, weight_o7, p):
    """Exact integer positive-definite bilinear form Tr_{F_7/Q}(weight_o7 * Trd(x * bar(y)))
    for x = v/2, y = w/2 in O_0 and totally-positive weight_o7 in O_7^{++}.
    Since x, y in O_0, Trd(x*bar(y)) = (v0*w0 + v1*w1 + p*(v2*w2 + v3*w3))/2 in O_7^+!"""
    p0 = o7_mul(v[0:3], w[0:3])
    p1 = o7_mul(v[3:6], w[3:6])
    p2 = o7_mul(v[6:9], w[6:9])
    p3 = o7_mul(v[9:12], w[9:12])
    s0 = p0[0] + p1[0] + p * (p2[0] + p3[0])
    s1 = p0[1] + p1[1] + p * (p2[1] + p3[1])
    s2 = p0[2] + p1[2] + p * (p2[2] + p3[2])
    assert (s0 & 1) == 0 and (s1 & 1) == 0 and (s2 & 1) == 0
    trd_xy = (s0 >> 1, s1 >> 1, s2 >> 1)
    return _o7_tr_dot(weight_o7, trd_xy)


def equiv_prime_ideal_over_Opk_prime_o7(H_nutau_Jp, nu_tau, q_tau, norm_J, p):
    """
    12D Weighted Exact Integer LLL on nu_tau * J' subset O_0 using
      G(x, y) = Tr_{F_7/Q}(adj(nu_tau)^2 * Trd(x * bar(y)))
    (so G(x, x) = 2 * q_tau^2 * Tr_{F_7/Q}(N_red(x / nu_tau)) > 0!).
    Finds short a_scaled = nu_tau * alpha_1 in nu_tau * J' with prime norm nu_L (q_L != q_tau, p),
    preferring q_L == 3 (mod 4), balanced by O_7^+ units!
    """
    adj_nt = o7_adj(nu_tau)
    weight = o7_mul(adj_nt, adj_nt)
    assert o7_is_tot_pos(weight)

    vecs_2x = [o0_to_2x(r) for r in H_nutau_Jp]
    G = [[0] * 12 for _ in range(12)]
    for i in range(12):
        for j in range(i, 12):
            val = q_weighted_gram_2x_o7(vecs_2x[i], vecs_2x[j], weight, p)
            G[i][j] = val
            G[j][i] = val

    B_red = exact_integer_lll(H_nutau_Jp, G)
    red_2x = [o0_to_2x(r) for r in B_red]
    denom_o7 = o7_mul(o7_mul(nu_tau, nu_tau), norm_J)

    def check_cand(a2x):
        nrd = q_nrd_2x(a2x, p)
        nu_L = o7_div_exact(nrd, denom_o7)
        if nu_L is None or not o7_is_tot_pos(nu_L):
            return None
        q_L = o7_norm(nu_L)
        if q_L <= 13 or q_L == p or q_L == q_tau or (q_L & 1) == 0:
            return None
        if not is_probable_prime(q_L):
            return None
        nu_bal, a, b, u, _ = o7_balance_tot_pos(nu_L)
        if a != 0 or b != 0:
            a2x = q_scale_o7_2x(u, a2x)
        return (nu_bal, q_L, a2x)

    candidates = []
    for i in range(12):
        res = check_cand(red_2x[i])
        if res is not None:
            candidates.append(res)
    if sum(1 for c in candidates if (c[1] & 3) == 3) < 4:
        for i in range(12):
            for j in range(i + 1, 12):
                for sgn in (1, -1):
                    v = tuple(red_2x[i][t] + sgn * red_2x[j][t] for t in range(12))
                    res = check_cand(v)
                    if res is not None:
                        candidates.append(res)
                        if sum(1 for c in candidates if (c[1] & 3) == 3) >= 4:
                            break
                if sum(1 for c in candidates if (c[1] & 3) == 3) >= 4:
                    break
            if sum(1 for c in candidates if (c[1] & 3) == 3) >= 4:
                break
    if not any((c[1] & 3) == 3 for c in candidates):
        rng = random.Random(9993)
        for trial in range(8000):
            bound = 2 if trial < 2500 else 3
            k_use = 8 if trial < 1800 else 12
            cs = [rng.randint(-bound, bound) for _ in range(k_use)]
            if not any(cs):
                continue
            v = [0] * 12
            for idx, c in enumerate(cs):
                if c:
                    ri = red_2x[idx]
                    for t in range(12):
                        v[t] += c * ri[t]
            res = check_cand(tuple(v))
            if res is not None:
                candidates.append(res)
                if sum(1 for c in candidates if (c[1] & 3) == 3) >= 4:
                    break

    assert candidates, "Failed to find prime-norm L_1 ~ J' via weighted 12D LLL!"
    q3 = [c for c in candidates if (c[1] & 3) == 3]
    if q3:
        q3.sort(key=lambda c: c[1])
        return q3[0]
    candidates.sort(key=lambda c: c[1])
    return candidates[0]


# ============================================================================
# 3. EichlerModConstraint mod nu_tau over F_{q_tau} = O_7^+ / (nu_tau)
# ============================================================================
def solve_eichler_mod_constraint_o7(H_Itau, nu_tau, q_tau, gamma_2x, p):
    """
    Find (C_tau, D_tau) in F_{q_tau}^2 != (0, 0) such that
      I_tau * gamma * (C_tau*j + D_tau*k) subset I_tau (mod nu_tau * O_0),
    i.e., gamma * (C_tau*j + D_tau*k) lies in the Eichler order O_0 cap O_R(I_tau) mod nu_tau!
    """
    r_alpha = o7_alpha_mod_prime(nu_tau, q_tau)
    r_alpha2 = (r_alpha * r_alpha) % q_tau

    def o0_to_fq4(u):
        return [
            (u[0] + u[1] * r_alpha + u[2] * r_alpha2) % q_tau,
            (u[3] + u[4] * r_alpha + u[5] * r_alpha2) % q_tau,
            (u[6] + u[7] * r_alpha + u[8] * r_alpha2) % q_tau,
            (u[9] + u[10] * r_alpha + u[11] * r_alpha2) % q_tau,
        ]

    basis_V = []
    piv_cols = []
    lifts_2x = []
    for row in H_Itau:
        v = o0_to_fq4(row)
        for b_vec, pc in zip(basis_V, piv_cols):
            fac = v[pc]
            if fac:
                for k in range(4):
                    v[k] = (v[k] - fac * b_vec[k]) % q_tau
        pc = -1
        for k in range(4):
            if v[k] != 0:
                pc = k
                break
        if pc != -1:
            inv_p = pow(v[pc], -1, q_tau)
            v = [(x * inv_p) % q_tau for x in v]
            basis_V.append(v)
            piv_cols.append(pc)
            lifts_2x.append(o0_to_2x(row))
            if len(basis_V) == 2:
                break
    assert len(basis_V) == 2, f"Expected dim 2 for I_tau/(nu_tau*O_0), got {len(basis_V)}"

    def reduce_mod_V(vec):
        v = list(vec)
        for b_vec, pc in zip(basis_V, piv_cols):
            fac = v[pc]
            if fac:
                for k in range(4):
                    v[k] = (v[k] - fac * b_vec[k]) % q_tau
        return v

    j_2x = o7_quat_to_2x((0, 0, 0), (0, 0, 0), (1, 0, 0), (0, 0, 0))
    k_2x = o7_quat_to_2x((0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 0, 0))
    gj = q_mul_2x(gamma_2x, j_2x, p)
    gk = q_mul_2x(gamma_2x, k_2x, p)

    eqs = []
    for b_2x in lifts_2x:
        rj = reduce_mod_V(o0_to_fq4(x2_to_o0(q_mul_2x(b_2x, gj, p))))
        rk = reduce_mod_V(o0_to_fq4(x2_to_o0(q_mul_2x(b_2x, gk, p))))
        for idx in range(4):
            if rj[idx] != 0 or rk[idx] != 0:
                eqs.append((rj[idx], rk[idx]))

    if not eqs:
        C_tau, D_tau = 1, 0
    else:
        a0, b0 = eqs[0]
        C_tau = (-b0) % q_tau
        D_tau = a0 % q_tau
        for a, b in eqs:
            assert (a * C_tau + b * D_tau) % q_tau == 0, "Eichler system had rank 2!"

    # Direct Z^12 verification: I_tau * gamma * (C_tau*j + D_tau*k) subset I_tau!
    mu0_2x = o7_quat_to_2x((0, 0, 0), (0, 0, 0), (C_tau, 0, 0), (D_tau, 0, 0))
    gmu0 = q_mul_2x(gamma_2x, mu0_2x, p)
    for row in H_Itau:
        prod = x2_to_o0(q_mul_2x(o0_to_2x(row), gmu0, p))
        assert in_hnf_z12(prod, H_Itau), "Eichler constraint Z^12 check failed!"

    return C_tau, D_tau, r_alpha


# ============================================================================
# 4. Exact 6D Integer HNF & 6D CRT StrongApproximation_O7 mod N = nu_tau * nu_L
# ============================================================================
def hnf_z6(rows):
    ncols = 6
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
            for j in range(c + 1, ncols):
                if basis[j] is not None and b[j] != 0:
                    qj = b[j] // basis[j][j]
                    if qj != 0:
                        for t in range(j, ncols):
                            b[t] -= qj * basis[j][t]
            basis[c] = b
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


def crt2(r1, m1, r2, m2):
    inv = pow(m1, -1, m2)
    t = ((r2 - r1) * inv) % m2
    return r1 + m1 * t


def strong_approximation_o7_crt(
    nu_tau, q_tau, r_tau, C_tau, D_tau,
    nu_L, q_L, r_L, C_L, D_L,
    M2, p, max_search=8000
):
    """
    Find mu = (N*x1) + (N*y1)*i + Z*j + W*k in O_7^+[1,i,j,k] subset O_0 where N = nu_tau * nu_L,
    satisfying BOTH:
      (1) (Z, W) == lam_tau * (C_tau, D_tau) (mod nu_tau)
      (2) (Z, W) == lam_L   * (C_L,   D_L)   (mod nu_L)
      (3) N_red(mu) == M2 in O_7^+ EXACTLY!
    """
    n_tau = (p * (C_tau * C_tau + D_tau * D_tau)) % q_tau
    n_L = (p * (C_L * C_L + D_L * D_L)) % q_L
    if n_tau == 0 or n_L == 0:
        return None

    r_tau2 = (r_tau * r_tau) % q_tau
    r_L2 = (r_L * r_L) % q_L
    m2_tau = (M2[0] + M2[1] * r_tau + M2[2] * r_tau2) % q_tau
    m2_L = (M2[0] + M2[1] * r_L + M2[2] * r_L2) % q_L
    rhs_tau = (m2_tau * pow(n_tau, -1, q_tau)) % q_tau
    rhs_L = (m2_L * pow(n_L, -1, q_L)) % q_L

    lam_tau = sqrt_mod_prime(rhs_tau, q_tau)
    if lam_tau is None:
        return None
    lam_L = sqrt_mod_prime(rhs_L, q_L)
    if lam_L is None:
        return None

    Q = q_tau * q_L
    N_o7 = o7_mul(nu_tau, nu_L)
    Z0_int = crt2((lam_tau * C_tau) % q_tau, q_tau, (lam_L * C_L) % q_L, q_L)
    W0_int = crt2((lam_tau * D_tau) % q_tau, q_tau, (lam_L * D_L) % q_L, q_L)
    Z0 = (Z0_int, 0, 0)
    W0 = (W0_int, 0, 0)

    n_init = o7_add(o7_mul(Z0, Z0), o7_mul(W0, W0))
    diff = o7_sub(M2, o7_scale(p, n_init))
    RHS = o7_div_exact(diff, N_o7)
    assert RHS is not None, "N = nu_tau * nu_L must divide M2 - p*(Z0^2 + W0^2)!"

    def solve_lin_mod(q, r_a, r_a2):
        rhs_q = (RHS[0] + RHS[1] * r_a + RHS[2] * r_a2) % q
        A_q = (2 * p * Z0_int) % q
        B_q = (2 * p * W0_int) % q
        if A_q != 0:
            z1_p = (rhs_q * pow(A_q, -1, q)) % q
            w1_p = 0
        else:
            assert B_q != 0
            z1_p = 0
            w1_p = (rhs_q * pow(B_q, -1, q)) % q
        return z1_p, w1_p, (-B_q) % q, A_q

    z1_t, w1_t, vz_t, vw_t = solve_lin_mod(q_tau, r_tau, r_tau2)
    z1_l, w1_l, vz_l, vw_l = solve_lin_mod(q_L, r_L, r_L2)

    z1_init = crt2(z1_t, q_tau, z1_l, q_L)
    w1_init = crt2(w1_t, q_tau, w1_l, q_L)
    vz = crt2(vz_t, q_tau, vz_l, q_L)
    vw = crt2(vw_t, q_tau, vw_l, q_L)

    Z_init = o7_add(Z0, o7_scale(z1_init, N_o7))
    W_init = o7_add(W0, o7_scale(w1_init, N_o7))
    target_vec = Z_init + W_init

    N2_o7 = o7_mul(N_o7, N_o7)
    vzN = o7_scale(vz, N_o7)
    vwN = o7_scale(vw, N_o7)

    def mul_alpha_pair(v):
        return o7_mul((0, 1, 0), v[0:3]) + o7_mul((0, 1, 0), v[3:6])

    u1 = N2_o7 + (0, 0, 0)
    u2 = (0, 0, 0) + N2_o7
    u3 = vzN + vwN
    u1_a = mul_alpha_pair(u1); u1_a2 = mul_alpha_pair(u1_a)
    u2_a = mul_alpha_pair(u2); u2_a2 = mul_alpha_pair(u2_a)
    u3_a = mul_alpha_pair(u3); u3_a2 = mul_alpha_pair(u3_a)
    B6 = hnf_z6([u1, u1_a, u1_a2, u2, u2_a, u2_a2, u3, u3_a, u3_a2])
    assert len(B6) == 6
    idx6 = 1
    for i in range(6):
        idx6 *= B6[i][i]
    assert idx6 == Q * Q * Q, f"Expected L_ZW index Q^3, got {idx6} vs {Q**3}"

    def g6(v, w):
        return _o7_tr_dot(v[0:3], w[0:3]) + _o7_tr_dot(v[3:6], w[3:6])

    G6 = [[g6(B6[i], B6[j]) for j in range(6)] for i in range(6)]
    B6_red = exact_integer_lll(B6, G6)
    G6_red = [[g6(B6_red[i], B6_red[j]) for j in range(6)] for i in range(6)]

    # Exact 6x6 Fraction Gaussian elimination for Babai nearest-plane rounding
    A_mat = [[Fraction(G6_red[i][j]) for j in range(6)] + [Fraction(g6(target_vec, B6_red[i]))] for i in range(6)]
    for col in range(6):
        piv = col
        while A_mat[piv][col] == 0:
            piv += 1
        A_mat[col], A_mat[piv] = A_mat[piv], A_mat[col]
        inv_p = Fraction(1) / A_mat[col][col]
        for j in range(col, 7):
            A_mat[col][j] *= inv_p
        for r in range(6):
            if r != col and A_mat[r][col] != 0:
                fac = A_mat[r][col]
                for j in range(col, 7):
                    A_mat[r][j] -= fac * A_mat[col][j]
    c_round = [int(round(A_mat[i][6])) for i in range(6)]

    base = list(target_vec)
    for i in range(6):
        if c_round[i]:
            bi = B6_red[i]
            for t in range(6):
                base[t] -= c_round[i] * bi[t]
    base = tuple(base)

    def try_zw(vec):
        Z = vec[0:3]
        W = vec[3:6]
        zw = o7_add(o7_mul(Z, Z), o7_mul(W, W))
        rem = o7_sub(M2, o7_scale(p, zw))
        if not o7_is_tot_pos(rem):
            return None
        R = o7_div_exact(rem, N2_o7)
        assert R is not None, "N^2 must divide M2 - p*(Z^2 + W^2)!"
        sol = solve_sum_two_squares_o7_try(R)
        if sol is None:
            return None
        x1, y1 = sol
        mu_2x = o7_quat_to_2x(o7_mul(N_o7, x1), o7_mul(N_o7, y1), Z, W)
        assert q_nrd_2x(mu_2x, p) == M2
        return mu_2x

    res = try_zw(base)
    if res is not None:
        return res

    tried = 1
    for i in range(6):
        bi = B6_red[i]
        for sgn in (1, -1):
            vec = tuple(base[t] + sgn * bi[t] for t in range(6))
            res = try_zw(vec)
            if res is not None:
                return res
            tried += 1
    for i in range(6):
        bi = B6_red[i]
        for j in range(i + 1, 6):
            bj = B6_red[j]
            for s1 in (1, -1):
                for s2 in (1, -1):
                    vec = tuple(base[t] + s1 * bi[t] + s2 * bj[t] for t in range(6))
                    res = try_zw(vec)
                    if res is not None:
                        return res
                    tried += 1

    rng_sa = random.Random((Q ^ p) & 0xFFFFFFFF)
    zw0 = o7_add(o7_mul(base[0:3], base[0:3]), o7_mul(base[3:6], base[3:6]))
    base_pos = o7_is_tot_pos(o7_sub(M2, o7_scale(p, zw0)))
    budget = max_search if base_pos else min(max_search, 300)
    pos_hits = 1 if base_pos else 0
    while tried < budget:
        bound = 2 if tried < 1200 else 3
        cs = [rng_sa.randint(-bound, bound) for _ in range(6)]
        if not any(cs):
            continue
        vec = list(base)
        for i, c in enumerate(cs):
            if c:
                bi = B6_red[i]
                for t in range(6):
                    vec[t] += c * bi[t]
        vec_t = tuple(vec)
        Z, W = vec_t[0:3], vec_t[3:6]
        zw = o7_add(o7_mul(Z, Z), o7_mul(W, W))
        rem = o7_sub(M2, o7_scale(p, zw))
        tried += 1
        if not o7_is_tot_pos(rem):
            if tried == 200 and pos_hits == 0:
                return None
            continue
        pos_hits += 1
        R = o7_div_exact(rem, N2_o7)
        sol = solve_sum_two_squares_o7_try(R)
        if sol is not None:
            x1, y1 = sol
            mu_2x = o7_quat_to_2x(o7_mul(N_o7, x1), o7_mul(N_o7, y1), Z, W)
            assert q_nrd_2x(mu_2x, p) == M2
            return mu_2x
    return None


# ============================================================================
# 5. Full Two-Ideal Cubic `SigningKLPT` over Arbitrary O_pk in B_p / F_7
# ============================================================================
def signing_klpt_o7(
    H_sk, norm_sk,
    H_com, norm_com,
    lat_Ich, norm_ch,
    p,
    mode="power2",
    rng=None,
    margin_e1=14,
    margin_e2=18,
    fixed_e2=None,
    enforce_nonback_ch=True,
):
    if rng is None:
        rng = random.Random(20261212)
    t_start = time.perf_counter()

    O_pk = right_order_of_o0_ideal(H_sk, norm_sk, p)
    lat_Icc = lat_mul((H_com, 1), lat_Ich, p)
    assert lat_Icc[1] == 1, "I_com * I_ch must be integral in O_0!"
    norm_cc = o7_mul(norm_com, norm_ch)

    lat_barIsk = lat_conj((H_sk, 1))
    lat_J = lat_mul(lat_barIsk, lat_Icc, p)
    norm_J = o7_mul(norm_sk, norm_cc)
    while True:
        half_O_pk = lat_scale_int(2, O_pk)
        if lat_subset(lat_J, half_O_pk):
            lat_J = lat_normalize(lat_J[0], lat_J[1] * 2)
            norm_J = o7_div_exact(norm_J, (4, 0, 0))
            assert norm_J is not None
        else:
            break

    # Step 1: Equivalent prime-norm secret ideal I_tau ~ I_sk
    t0 = time.perf_counter()
    H_Itau, nu_tau, q_tau, alpha_tau_2x = equiv_prime_ideal_o7_q3(H_sk, norm_sk, p)
    t_lll1 = (time.perf_counter() - t0) * 1000.0

    # Step 2: Conjugate J -> J' = alpha_tau * J * alpha_tau^{-1}, form nu_tau * J' subset O_0
    t1 = time.perf_counter()
    lat_Jp = lat_conj_by_elt(lat_J, alpha_tau_2x, p)
    lat_Itau_Jp = lat_mul((H_Itau, 1), lat_Jp, p)
    assert lat_Itau_Jp[1] == 1, "I_tau * J' must be integral in O_0!"
    lat_nutau_Jp = lat_mul(lat_conj((H_Itau, 1)), lat_Itau_Jp, p)
    assert lat_nutau_Jp[1] == 1, "nu_tau * J' must be integral in O_0!"
    H_nutau_Jp = lat_nutau_Jp[0]

    # Weighted 12D LLL -> prime-norm equivalent left O_pk'-ideal L_1 ~ J' of norm nu_L
    nu_L, q_L, a1_scaled_2x = equiv_prime_ideal_over_Opk_prime_o7(H_nutau_Jp, nu_tau, q_tau, norm_J, p)
    t_lll2 = (time.perf_counter() - t1) * 1000.0

    denom_a1 = o7_mul(nu_tau, norm_J)
    lat_L1 = lat_mul_right_elt(lat_Jp, q_conj_2x(a1_scaled_2x), denom_a1, p)

    # Pullback L = O_0 * nu_L + I_tau * L_1 (left O_0-ideal of exact norm nu_L, index q_L^2)
    lat_Itau_L1 = lat_mul((H_Itau, 1), lat_L1, p)
    assert lat_Itau_L1[1] == 1, "I_tau * L_1 must be integral in O_0!"
    rows_L = [x2_to_o0(q_scale_o7_2x(nu_L, e)) for e in O0_BASIS_2X] + list(lat_Itau_L1[0])
    H_L = hnf_z12(rows_L)
    assert hnf_index_12(H_L) == q_L * q_L, f"Expected index q_L^2 for L, got {hnf_index_12(H_L)} vs {q_L*q_L}"

    log2_p = p.bit_length()
    log2_nuL = q_L.bit_length() / 3.0
    Q_bits = (q_tau * q_L).bit_length()

    t_rep_total = 0.0
    t_sa_total = 0.0

    lat_barIch = lat_conj(lat_Ich) if (enforce_nonback_ch and mode == "power2") else None
    two_Opk = lat_scale_int(2, O_pk)

    if mode == "power2":
        e1_base = max(4, int(math.ceil(log2_p - log2_nuL)) + margin_e1)
        # In 6D: L_ZW has index Q^3 => shortest vector ~ Q^{3/6} = Q^{1/2} => p*(Z^2+W^2) ~ p * Q!
        e_prime_base = int(math.ceil(log2_p + Q_bits)) + margin_e2

        for attempt in range(80):
            if fixed_e2 is not None:
                e1 = max(e1_base, fixed_e2 - e_prime_base - (attempt % 4))
                e_prime_list = [fixed_e2 - e1 + 2, fixed_e2 - e1, fixed_e2 - e1 + 4]
                if e_prime_list[1] < e_prime_base - 6:
                    e1 = e1_base
                    e_prime_list = [fixed_e2 - e1 + 2, fixed_e2 - e1, fixed_e2 - e1 + 4]
            else:
                e1 = e1_base + (attempt // 16) * 4
                e_prime_list = [e_prime_base + b for b in (0, 1, 2, 3, 6, 7, 10, 11)]

            M1 = o7_scale(1 << e1, nu_L)
            t_r = time.perf_counter()
            gamma_2x = represent_integer_o7(M1, p, rng)
            t_rep_total += (time.perf_counter() - t_r) * 1000.0
            if gamma_2x is None:
                continue

            C_L, D_L, r_L = solve_ideal_mod_constraint_o7(H_L, nu_L, q_L, gamma_2x, p)
            C_tau, D_tau, r_tau = solve_eichler_mod_constraint_o7(H_Itau, nu_tau, q_tau, gamma_2x, p)

            for e_prime in e_prime_list:
                M2 = (1 << e_prime, 0, 0)
                t_s = time.perf_counter()
                mu_2x = strong_approximation_o7_crt(
                    nu_tau, q_tau, r_tau, C_tau, D_tau,
                    nu_L, q_L, r_L, C_L, D_L,
                    M2, p,
                )
                t_sa_total += (time.perf_counter() - t_s) * 1000.0
                if mu_2x is None:
                    continue

                beta_2x = q_mul_2x(gamma_2x, mu_2x, p)
                assert in_hnf_z12(x2_to_o0(beta_2x), H_L), "beta not in L!"
                e2 = e1 + e_prime

                # Strip scalar factors of 2 inside L cap Eichler so I'_resp is strictly PRIMITIVE!
                while True:
                    if all((x & 1) == 0 for x in beta_2x):
                        half = tuple(x >> 1 for x in beta_2x)
                        half_o0 = x2_to_o0(half)
                        if half_o0 is not None and in_hnf_z12(half_o0, H_L):
                            if all(in_hnf_z12(x2_to_o0(q_mul_2x(o0_to_2x(r), half, p)), H_Itau) for r in H_Itau):
                                beta_2x = half
                                e2 -= 2
                                continue
                    break
                if fixed_e2 is not None and e2 != fixed_e2:
                    continue

                lat_Iresp_p = lat_mul_right_elt(lat_L1, q_conj_2x(beta_2x), nu_L, p)
                lat_Iresp = lat_conj_by_elt(lat_Iresp_p, q_conj_2x(alpha_tau_2x), p)

                nrd_atau = q_nrd_2x(alpha_tau_2x, p)
                den_tot = o7_mul(nrd_atau, o7_mul(nu_tau, nu_L))
                num_2x = q_mul_2x(
                    q_conj_2x(alpha_tau_2x),
                    q_mul_2x(beta_2x, q_mul_2x(a1_scaled_2x, alpha_tau_2x, p), p),
                    p,
                )
                q_dt = o7_norm(den_tot)
                adj_dt = o7_adj(den_tot)
                if q_dt < 0:
                    q_dt = -q_dt
                    adj_dt = o7_neg(adj_dt)
                num_scaled_o0 = x2_to_o0(q_scale_o7_2x(adj_dt, num_2x))
                g_b = math.gcd(q_dt, _gcd_list(num_scaled_o0))
                beta_resp_o0 = tuple(x // g_b for x in num_scaled_o0)
                beta_resp_den = q_dt // g_b

                if lat_subset(lat_Iresp, two_Opk):
                    continue

                if enforce_nonback_ch:
                    beta_resp_2x = o0_to_2x(beta_resp_o0)
                    lat_barIch_star = lat_conj_by_elt(lat_barIch, beta_resp_2x, p)
                    lat_comp = lat_mul(lat_Iresp, lat_barIch_star, p)
                    if lat_subset(lat_comp, two_Opk):
                        continue

                t_total = (time.perf_counter() - t_start) * 1000.0
                return {
                    "mode": "power2",
                    "O_pk": O_pk,
                    "lat_J": lat_J,
                    "norm_J": norm_J,
                    "lat_Iresp": lat_Iresp,
                    "beta_resp_o0": beta_resp_o0,
                    "beta_resp_den": beta_resp_den,
                    "e2": e2,
                    "e1": e1,
                    "e_prime": e_prime,
                    "nu_tau": nu_tau,
                    "q_tau": q_tau,
                    "nu_L": nu_L,
                    "q_L": q_L,
                    "timings": {
                        "lll_sk_ms": t_lll1,
                        "lll_J_ms": t_lll2,
                        "rep_ms": t_rep_total,
                        "sa_ms": t_sa_total,
                        "total_ms": t_total,
                    },
                }
        raise RuntimeError("signing_klpt_o7(power2) exceeded attempt budget!")

    elif mode == "pi7":
        log2_7 = math.log2(7.0)
        k1_base = max(2, int(math.ceil((log2_p - log2_nuL + margin_e1) / log2_7)))
        k2_base = max(2, int(math.ceil((log2_p + Q_bits + margin_e2) / log2_7)))

        for attempt in range(80):
            k1 = k1_base + (attempt // 16) * 2
            M1 = o7_scale(7 ** k1, nu_L)
            t_r = time.perf_counter()
            gamma_2x = represent_integer_o7(M1, p, rng)
            t_rep_total += (time.perf_counter() - t_r) * 1000.0
            if gamma_2x is None:
                continue

            C_L, D_L, r_L = solve_ideal_mod_constraint_o7(H_L, nu_L, q_L, gamma_2x, p)
            C_tau, D_tau, r_tau = solve_eichler_mod_constraint_o7(H_Itau, nu_tau, q_tau, gamma_2x, p)

            for bump in (0, 1, 2, 3, 4):
                k2 = k2_base + bump
                M2 = (7 ** k2, 0, 0)
                t_s = time.perf_counter()
                mu_2x = strong_approximation_o7_crt(
                    nu_tau, q_tau, r_tau, C_tau, D_tau,
                    nu_L, q_L, r_L, C_L, D_L,
                    M2, p,
                )
                t_sa_total += (time.perf_counter() - t_s) * 1000.0
                if mu_2x is None:
                    continue

                beta_2x = q_mul_2x(gamma_2x, mu_2x, p)
                assert in_hnf_z12(x2_to_o0(beta_2x), H_L)
                k_tot = k1 + k2
                e7 = 3 * k_tot
                while True:
                    cand = q_div_o7_exact_2x(beta_2x, (7, 0, 0))
                    if cand is not None and in_hnf_z12(x2_to_o0(cand), H_L):
                        if all(in_hnf_z12(x2_to_o0(q_mul_2x(o0_to_2x(r), cand, p)), H_Itau) for r in H_Itau):
                            beta_2x = cand
                            k_tot -= 2
                            e7 -= 6
                            continue
                    break

                lat_Iresp_p = lat_mul_right_elt(lat_L1, q_conj_2x(beta_2x), nu_L, p)
                lat_Iresp = lat_conj_by_elt(lat_Iresp_p, q_conj_2x(alpha_tau_2x), p)

                nrd_atau = q_nrd_2x(alpha_tau_2x, p)
                den_tot = o7_mul(nrd_atau, o7_mul(nu_tau, nu_L))
                num_2x = q_mul_2x(
                    q_conj_2x(alpha_tau_2x),
                    q_mul_2x(beta_2x, q_mul_2x(a1_scaled_2x, alpha_tau_2x, p), p),
                    p,
                )
                q_dt = o7_norm(den_tot)
                adj_dt = o7_adj(den_tot)
                if q_dt < 0:
                    q_dt = -q_dt
                    adj_dt = o7_neg(adj_dt)
                num_scaled_o0 = x2_to_o0(q_scale_o7_2x(adj_dt, num_2x))
                g_b = math.gcd(q_dt, _gcd_list(num_scaled_o0))
                beta_resp_o0 = tuple(x // g_b for x in num_scaled_o0)
                beta_resp_den = q_dt // g_b

                t_total = (time.perf_counter() - t_start) * 1000.0
                return {
                    "mode": "pi7",
                    "O_pk": O_pk,
                    "lat_J": lat_J,
                    "norm_J": norm_J,
                    "lat_Iresp": lat_Iresp,
                    "beta_resp_o0": beta_resp_o0,
                    "beta_resp_den": beta_resp_den,
                    "e7": e7,
                    "norm_7_pow": k_tot,
                    "nu_tau": nu_tau,
                    "q_tau": q_tau,
                    "nu_L": nu_L,
                    "q_L": q_L,
                    "timings": {
                        "lll_sk_ms": t_lll1,
                        "lll_J_ms": t_lll2,
                        "rep_ms": t_rep_total,
                        "sa_ms": t_sa_total,
                        "total_ms": t_total,
                    },
                }
        raise RuntimeError("signing_klpt_o7(pi7) exceeded attempt budget!")
    else:
        raise ValueError(f"Unknown mode {mode}")


# ============================================================================
# 6. Exhaustive 7-Check Exact Algebraic Verifier
# ============================================================================
def verify_signing_klpt_o7(H_sk, norm_sk, H_com, norm_com, lat_Ich, norm_ch, res, p):
    O_pk = res["O_pk"]
    lat_J = res["lat_J"]
    norm_J = res["norm_J"]
    lat_Iresp = res["lat_Iresp"]
    b_o0 = res["beta_resp_o0"]
    b_den = res["beta_resp_den"]
    b_2x = o0_to_2x(b_o0)

    # 1. I_resp is an integral left O_pk-ideal
    assert lat_subset(lat_Iresp, O_pk), "I_resp NOT integral in O_pk!"
    assert verify_left_order_contains(O_pk, lat_Iresp, p), "O_pk does NOT preserve I_resp on the left!"

    # 2. Witness beta_resp lies in J
    assert lat_contains(b_o0, b_den, lat_J), "beta_resp NOT in J!"

    # 3. Exact reduced norm nrd(beta_resp) == norm_J * M
    nrd_b_num = q_nrd_2x(b_2x, p)
    den2 = b_den * b_den
    assert nrd_b_num[0] % den2 == 0 and nrd_b_num[1] % den2 == 0 and nrd_b_num[2] % den2 == 0
    nrd_b = (nrd_b_num[0] // den2, nrd_b_num[1] // den2, nrd_b_num[2] // den2)

    if res["mode"] == "power2":
        e2 = res["e2"]
        M = (1 << e2, 0, 0)
        exp_index = 1 << (6 * e2)
    else:
        k7 = res["norm_7_pow"]
        M = (7 ** k7, 0, 0)
        exp_index = 7 ** (6 * k7)

    assert nrd_b == o7_mul(norm_J, M), "nrd(beta_resp) != N(J) * M!"

    # 4. Exact Z^12 index [O_pk : I_resp] == N_{F_7/Q}(M)^2
    idx = lat_index(O_pk, lat_Iresp)
    assert idx == exp_index, f"Index [O_pk : I_resp] = {idx} != {exp_index}!"

    # 5. Exact ideal equivalence I_resp == J * (bar(beta_resp) / norm_J)
    lat_recon = lat_mul_right_elt(lat_J, q_conj_2x(b_2x), o7_scale(b_den, norm_J), p)
    assert lat_equal(lat_recon, lat_Iresp), "I_resp != J * (bar(beta_resp) / N(J))!"

    # 6. Exact right order isomorphism O_R(I_resp) == beta_resp * O_ch * beta_resp^{-1}
    lat_Icc = lat_mul((H_com, 1), lat_Ich, p)
    O_ch = right_order_of_o0_ideal(lat_Icc[0], o7_mul(norm_com, norm_ch), p)
    O_ch_conj = lat_conj_by_elt(O_ch, b_2x, p)
    assert verify_right_order_contains(lat_Iresp, O_ch_conj, p), "Right order O_R(I_resp) != beta * O_ch * beta^{-1}!"

    # 7. Primitivity, Non-backtracking against hat(I_ch), & 0% Collapse through O_0!
    if res["mode"] == "power2":
        two_Opk = lat_scale_int(2, O_pk)
        assert not lat_subset(lat_Iresp, two_Opk), "I_resp is NOT primitive!"
        lat_barIch_star = lat_conj_by_elt(lat_conj(lat_Ich), b_2x, p)
        lat_comp = lat_mul(lat_Iresp, lat_barIch_star, p)
        assert not lat_subset(lat_comp, two_Opk), "I_resp BACKTRACKS against hat(I_ch)!"
        lat_barIsk = lat_conj((H_sk, 1))
        assert not lat_subset(lat_Iresp, lat_barIsk), "I_resp collapsed trivially through bar(I_sk) -> O_0!"
        same_first_step = lat_equal(lat_add(lat_Iresp, two_Opk), lat_add(lat_barIsk, two_Opk))
        return {"same_first_step_with_barIsk": same_first_step}
    return {"same_first_step_with_barIsk": False}


def make_random_instance_o7(e_sk, e_com, e_ch, p, rng):
    H_sk, norm_sk = random_primitive_2power_ideal_o7(e_sk, p, rng)
    H_cc, _ = random_primitive_2power_ideal_o7(e_com + e_ch, p, rng)
    norm_com = (1 << e_com, 0, 0)
    norm_ch = (1 << e_ch, 0, 0)
    rows_com = list(H_cc) + [
        tuple((1 << e_com) if j == i else 0 for j in range(12)) for i in range(12)
    ]
    H_com = hnf_z12(rows_com)
    assert hnf_index_12(H_com) == (1 << (6 * e_com))
    lat_Ich = lat_mul_right_elt(
        lat_mul(lat_conj((H_com, 1)), (H_cc, 1), p),
        o7_quat_to_2x((1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)),
        norm_com,
        p,
    )
    return H_sk, norm_sk, H_com, norm_com, lat_Ich, norm_ch


# ============================================================================
# 7. Main Benchmark & Certification Suite (Small Primes + P88_H7 + P130_H7)
# ============================================================================
def run_all_tests():
    print("=" * 92)
    print("DELIVERABLE J1: FULL TWO-IDEAL CUBIC `SigningKLPT` OVER ARBITRARY O_pk IN B_p / F_7")
    print("=" * 92)

    # Phase 1: Small Primes (p = 23, 31 [INERT] & 43, 83 [SPLIT, 83 == 27 mod 28 Track F seed!])
    print("\n--- PHASE 1: Small Primes (p = 23, 31 [INERT] & 43, 83 [SPLIT; 83 == 27 mod 28]) ---")
    for p, tag in [(23, "INERT"), (31, "INERT"), (43, "SPLIT"), (83, "SPLIT 27mod28")]:
        verify_maximal_order_gram(p)
        rng = random.Random(4000 + p)
        e2_list, e7_list = [], []
        first_matches = 0
        for _ in range(3):
            H_sk, n_sk, H_com, n_com, lat_Ich, n_ch = make_random_instance_o7(5, 5, 4, p, rng)
            res2 = signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, p, mode="power2", rng=rng, margin_e1=10, margin_e2=14)
            info = verify_signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, res2, p)
            if info["same_first_step_with_barIsk"]:
                first_matches += 1
            e2_list.append(res2["e2"])

            res7 = signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, p, mode="pi7", rng=rng, margin_e1=10, margin_e2=14)
            verify_signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, res7, p)
            e7_list.append(res7["e7"])
        print(f"  p={p:2d} [{tag:13s}]: 3/3 power2 (e2={e2_list}, 1st-step-hit-barIsk={first_matches}/3) "
              f"+ 3/3 coprime pi7 (e7={e7_list}) [100% VERIFIED!]")

    # Phase 2: Cryptographic 88-bit Grover-128 P88_H7 = 2^87 + 243 (6 random sigs + 2 fixed ZK + 2 coprime pi7!)
    print(f"\n--- PHASE 2: 88-bit Grover-128 P88_H7 = 2^87 + 243 ({P88_H7.bit_length()}b, mod28={P88_H7%28}) ---")
    assert is_probable_prime(P88_H7) and P88_H7 % 28 == 27
    verify_maximal_order_gram(P88_H7)
    rng88 = random.Random(2026121288)
    e2_88, t_88 = [], []
    same1_88 = 0
    for i in range(6):
        H_sk, n_sk, H_com, n_com, lat_Ich, n_ch = make_random_instance_o7(44, 44, 43, P88_H7, rng88)
        res = signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, P88_H7, mode="power2", rng=rng88, margin_e1=14, margin_e2=18)
        info = verify_signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, res, P88_H7)
        if info["same_first_step_with_barIsk"]:
            same1_88 += 1
        e2_88.append(res["e2"])
        tm = res["timings"]
        t_88.append(tm["total_ms"])
        print(f"  P88_H7 sig #{i+1:02d}: q_tau={res['q_tau'].bit_length():3d}b, q_L={res['q_L'].bit_length():3d}b | "
              f"e2={res['e2']:3d} ({res['e2']/88:.2f}*log2p) | "
              f"Sign={tm['total_ms']:6.1f} ms (LLL={tm['lll_sk_ms']+tm['lll_J_ms']:5.1f}, Rep={tm['rep_ms']:5.1f}, SA={tm['sa_ms']:5.1f}) [VERIFIED!]")

    avg_e2_88 = sum(e2_88) / len(e2_88)
    avg_t_88 = sum(t_88) / len(t_88)
    print(f"  [P88_H7 SUMMARY] 6/6 PASS | e2: min={min(e2_88)}, avg={avg_e2_88:.1f}, max={max(e2_88)} "
          f"({avg_e2_88/88:.2f}*log2p) | avg={avg_t_88:.1f} ms | 1st-step-align-barIsk={same1_88}/6 (expected ~11.1%)")

    target_fixed_88 = max(e2_88) + 12
    print(f"  [P88_H7 Fixed-Length ZK Check: target e2 == {target_fixed_88} (2 trials)]")
    for i in range(2):
        H_sk, n_sk, H_com, n_com, lat_Ich, n_ch = make_random_instance_o7(44, 44, 43, P88_H7, rng88)
        res = signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, P88_H7, mode="power2", rng=rng88,
                              margin_e1=14, margin_e2=18, fixed_e2=target_fixed_88)
        verify_signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, res, P88_H7)
        assert res["e2"] == target_fixed_88
        print(f"    Fixed-ZK #{i+1}: exact e2={res['e2']}, Sign={res['timings']['total_ms']:.1f} ms [VERIFIED!]")

    print("  [P88_H7 Coprime pi_7^{e7} Mode (2 trials)]")
    for i in range(2):
        H_sk, n_sk, H_com, n_com, lat_Ich, n_ch = make_random_instance_o7(44, 44, 43, P88_H7, rng88)
        res7 = signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, P88_H7, mode="pi7", rng=rng88, margin_e1=14, margin_e2=18)
        verify_signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, res7, P88_H7)
        print(f"    pi7 #{i+1}: e7={res7['e7']} (7^{res7['norm_7_pow']}), Sign={res7['timings']['total_ms']:.1f} ms [VERIFIED!]")

    # Phase 3: Cryptographic 130-bit Tani-128 P130_H7 = 2^129 + 75 (4 random sigs + 1 fixed ZK + 1 coprime pi7!)
    print(f"\n--- PHASE 3: 130-bit Tani-128 P130_H7 = 2^129 + 75 ({P130_H7.bit_length()}b, mod28={P130_H7%28}) ---")
    assert is_probable_prime(P130_H7) and P130_H7 % 28 == 27
    verify_maximal_order_gram(P130_H7)
    rng130 = random.Random(20261212130)
    e2_130, t_130 = [], []
    same1_130 = 0
    for i in range(4):
        H_sk, n_sk, H_com, n_com, lat_Ich, n_ch = make_random_instance_o7(65, 65, 43, P130_H7, rng130)
        res = signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, P130_H7, mode="power2", rng=rng130, margin_e1=14, margin_e2=18)
        info = verify_signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, res, P130_H7)
        if info["same_first_step_with_barIsk"]:
            same1_130 += 1
        e2_130.append(res["e2"])
        tm = res["timings"]
        t_130.append(tm["total_ms"])
        print(f"  P130_H7 sig #{i+1:02d}: q_tau={res['q_tau'].bit_length():3d}b, q_L={res['q_L'].bit_length():3d}b | "
              f"e2={res['e2']:3d} ({res['e2']/130:.2f}*log2p) | "
              f"Sign={tm['total_ms']:7.1f} ms (LLL={tm['lll_sk_ms']+tm['lll_J_ms']:6.1f}, Rep={tm['rep_ms']:5.1f}, SA={tm['sa_ms']:6.1f}) [VERIFIED!]")

    avg_e2_130 = sum(e2_130) / len(e2_130)
    avg_t_130 = sum(t_130) / len(t_130)
    print(f"  [P130_H7 SUMMARY] 4/4 PASS | e2: min={min(e2_130)}, avg={avg_e2_130:.1f}, max={max(e2_130)} "
          f"({avg_e2_130/130:.2f}*log2p) | avg={avg_t_130:.1f} ms | 1st-step-align-barIsk={same1_130}/4")

    target_fixed_130 = max(e2_130) + 12
    H_sk, n_sk, H_com, n_com, lat_Ich, n_ch = make_random_instance_o7(65, 65, 43, P130_H7, rng130)
    res_f130 = signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, P130_H7, mode="power2", rng=rng130,
                               margin_e1=14, margin_e2=18, fixed_e2=target_fixed_130)
    verify_signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, res_f130, P130_H7)
    assert res_f130["e2"] == target_fixed_130
    print(f"  [P130_H7 Fixed-ZK]: exact e2={res_f130['e2']}, Sign={res_f130['timings']['total_ms']:.1f} ms [VERIFIED!]")

    H_sk, n_sk, H_com, n_com, lat_Ich, n_ch = make_random_instance_o7(65, 65, 43, P130_H7, rng130)
    res7_130 = signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, P130_H7, mode="pi7", rng=rng130, margin_e1=14, margin_e2=18)
    verify_signing_klpt_o7(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, res7_130, P130_H7)
    print(f"  [P130_H7 Coprime pi7]: e7={res7_130['e7']} (7^{res7_130['norm_7_pow']}), Sign={res7_130['timings']['total_ms']:.1f} ms [VERIFIED!]")

    # Exact Dual-3b Signature Sizes (both Dual-3b-Canon L_ch=43 [0B tag] and Dual-3b-Fast L_ch=48 [15b G_RM tag]!)
    print("\n--- MEASURED TWO-IDEAL CUBIC `SigningKLPT` SIGNATURE SIZES (ZERO FIELD ELEMENTS IN SIG!) ---")
    for name, bits, e_avg, e_fix in [
        ("P88_H7  (Grover-128)", 88,  round(avg_e2_88),  target_fixed_88),
        ("P130_H7 (Tani-128)  ", 130, round(avg_e2_130), target_fixed_130),
    ]:
        fp2_b = 2 * math.ceil(bits / 8)
        pk_mod = 3 * fp2_b
        pk_th = 7 * fp2_b
        sig_c_avg = math.ceil((4 + 3 * (e_avg - 1) + 3 * 43) / 8)
        sig_c_fix = math.ceil((4 + 3 * (e_fix - 1) + 3 * 43) / 8)
        sig_f_avg = math.ceil((4 + 3 * (e_avg - 1) + 3 * 48 + 15) / 8)
        sig_f_fix = math.ceil((4 + 3 * (e_fix - 1) + 3 * 48 + 15) / 8)
        print(f"  {name}: pk={pk_mod}B(mod)/{pk_th}B(theta)")
        print(f"    Dual-3b-Canon (L_ch=43, 0b tag):  sig={sig_c_avg}B (avg e2={e_avg}) / {sig_c_fix}B (fixed ZK e2={e_fix})")
        print(f"    Dual-3b-Fast  (L_ch=48, 15b tag): sig={sig_f_avg}B (avg e2={e_avg}) / {sig_f_fix}B (fixed ZK e2={e_fix})")


if __name__ == "__main__":
    run_all_tests()
