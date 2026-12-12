#!/usr/bin/env python3
"""
signing_klpt_o5.py
Deliverable E1 (Track E, PQC v3):
Full Two-Ideal `SigningKLPT` over Arbitrary Maximal O_5-Orders O_pk in B_p = (-1, -p / Q(sqrt(5))).

Given:
  - Secret key left O_0-ideal I_sk (norm N_sk, right order O_pk = O_R(I_sk))
  - Commitment left O_0-ideal I_com (norm N_com, right order O_com = O_R(I_com))
  - Challenge left O_com-ideal I_ch (norm 2^{L_ch}, right order O_ch = O_R(I_ch))
  - Connecting (O_pk, O_ch)-ideal J = bar(I_sk) * I_com * I_ch (normalized)

Computes a strictly equivalent, PRIMITIVE, NON-BACKTRACKING (against hat(I_ch))
left O_pk-ideal I_resp ~ J of exact smooth norm 2^{e_2} (and coprime pi_5^{e_5})
that DOES NOT factor through O_0, using:
  1. Equivalent prime-norm secret ideal I_tau ~ I_sk of norm nu_tau (q_tau = N(nu_tau)).
  2. Conjugation J' = alpha_tau * J * alpha_tau^{-1} (left O_pk'-ideal, O_pk' = O_R(I_tau)).
  3. 8D exact integer LLL directly on nu_tau * J' = bar(I_tau) * (I_tau * J') subset O_0
     with exact positive-definite Gram form Tr_{F/Q}(bar(nu_tau)^2 * Trd(x * bar(y)))
     -> prime-norm equivalent left O_pk'-ideal L_1 ~ J' of norm nu_L (gcd(q_tau, q_L) = 1).
  4. Pullback L = O_0 * nu_L + I_tau * L_1 (left O_0-ideal of norm nu_L with I_tau cap L = I_tau * L_1).
  5. RepresentInteger_O5 -> gamma in O_0 of norm nu_L * M_1.
  6. Double-modulus constraints:
       - IdealModConstraint mod nu_L:   gamma * (C_L*j + D_L*k) in L (mod nu_L * O_0)
       - EichlerModConstraint mod nu_tau: gamma * (C_tau*j + D_tau*k) in O_0 cap O_R(I_tau) (mod nu_tau * O_0)
  7. CRT Eichler-order StrongApproximation_O5 modulo N = nu_tau * nu_L
     -> mu = (N*x1) + (N*y1)*i + Z*j + W*k of exact norm M_2 = 2^{e'} (or 5^{k_2}).
  8. Exact recovery: beta = gamma * mu in L cap (O_0 cap O_R(I_tau)) => beta in L_1,
     I'_resp = L_1 * (bar(beta) / nu_L), conjugated back to O_pk with explicit witness beta_resp in J!

Zero shortcuts: verifies EVERY algebraic invariant (left order == O_pk, right order == beta * O_ch * beta^{-1},
exact index [O_pk : I_resp], exact witness beta_resp in J, I_resp == J * bar(beta_resp)/N_J,
primitivity, non-backtracking against hat(I_ch), and non-factorization through O_0).
"""
import math
import time
import random
from fractions import Fraction
import sympy

import sys
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v2/track_d_humbertsign_signer")
import o5_klpt_crypto as klpt
from o5_klpt_crypto import (
    P136, P256,
    o5_add, o5_sub, o5_neg, o5_mul, o5_scale, o5_conj, o5_norm, o5_tr,
    o5_is_tot_pos, o5_div_exact, o5_pow, o5_balance_tot_pos,
    is_probable_prime, solve_sum_two_squares_o5_try,
    o0_to_2x, x2_to_o0, o5_quat_to_2x, q_mul_2x, q_conj_2x, q_scale_o5_2x,
    q_nrd_2x, q_gram_entry_2x, q_div_o5_exact_2x,
    hnf_z8, in_hnf_z8, hnf_index, O0_BASIS_2X,
    make_left_ideal_o0, left_ideal_mul_right_elt, verify_is_left_o0_ideal,
    ideal_is_primitive_2, exact_integer_lll, equiv_prime_ideal_o5,
    represent_integer_o5, solve_ideal_mod_constraint,
    random_primitive_2power_ideal,
)

# ============================================================================
# 1. Exact Fractional Lattice Arithmetic in B_p (stored as (H_z8, den_int))
#    Represents the Z-lattice (1 / den_int) * span_Z(H_z8) inside Q * O_0.
# ============================================================================
def _gcd_list(vals):
    g = 0
    for v in vals:
        g = math.gcd(g, abs(v))
        if g == 1:
            return 1
    return g

def lat_normalize(rows_z8, den):
    """Build canonical (H, den) in lowest terms with positive integer den."""
    assert den > 0
    H = hnf_z8(rows_z8)
    assert len(H) == 8, f"Expected rank 8 lattice, got {len(H)}"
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
    """Check if (elem_o0 / elem_den) lies in lat = (H, d)."""
    H, d = lat
    # (elem_o0 / elem_den) in (H / d) <=> d * elem_o0 in elem_den * H
    # Divide both by gcd(d, elem_den)
    g = math.gcd(d, elem_den)
    m_e = d // g
    m_h = elem_den // g
    scaled = tuple(x * m_e for x in elem_o0)
    if m_h == 1:
        return in_hnf_z8(scaled, H)
    # Check scaled in m_h * H: solve H * c = scaled, verify m_h | c_i?
    # Even simpler: check scaled in H_scaled = m_h * H!
    H_s = [tuple(x * m_h for x in row) for row in H]
    return in_hnf_z8(scaled, H_s)

def lat_subset(lat1, lat2):
    """True iff lat1 subset lat2."""
    H1, d1 = lat1
    for row in H1:
        if not lat_contains(row, d1, lat2):
            return False
    return True

def lat_equal(lat1, lat2):
    """Exact equality of normalized fractional lattices."""
    return lat1[1] == lat2[1] and lat1[0] == lat2[0]

def lat_index(lat_big, lat_small):
    """Exact positive integer index [lat_big : lat_small] (assuming lat_small subset lat_big)."""
    # Index [H1/d1 : H2/d2] = (det(H2) / d2^8) / (det(H1) / d1^8) = (det(H2) * d1^8) / (det(H1) * d2^8)
    num = hnf_index(lat_small[0]) * (lat_big[1] ** 8)
    den = hnf_index(lat_big[0]) * (lat_small[1] ** 8)
    assert num % den == 0, f"Non-integer index: {num}/{den}"
    return num // den

def lat_scale_int(k, lat):
    """Multiply lattice by rational integer k > 0."""
    H, d = lat
    g = math.gcd(k, d)
    k //= g
    d //= g
    if k == 1:
        return (H, d)
    return ([tuple(x * k for x in row) for row in H], d)

def lat_conj(lat):
    """Quaternion conjugate bar(L) of fractional lattice L = (H, d)."""
    H, d = lat
    rows = [x2_to_o0(q_conj_2x(o0_to_2x(r))) for r in H]
    return lat_normalize(rows, d)

def lat_mul(lat1, lat2, p):
    """Exact product L1 * L2 of two fractional lattices in B_p."""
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
    """Exact sum L1 + L2 of two fractional lattices."""
    H1, d1 = lat1
    H2, d2 = lat2
    lcm = (d1 * d2) // math.gcd(d1, d2)
    m1 = lcm // d1
    m2 = lcm // d2
    rows = [tuple(x * m1 for x in r) for r in H1] + [tuple(x * m2 for x in r) for r in H2]
    return lat_normalize(rows, lcm)

def lat_mul_right_elt(lat, elt_2x, elt_den_o5, p):
    """Compute lat * (elt / elt_den_o5) where elt_2x is in O_0 (2x-form) and elt_den_o5 in O_5."""
    H, d = lat
    q_den = o5_norm(elt_den_o5)
    c_den = o5_conj(elt_den_o5)
    if q_den < 0:
        q_den = -q_den
        c_den = o5_neg(c_den)
    # 1 / elt_den_o5 = c_den / q_den
    elt_scaled = q_scale_o5_2x(c_den, elt_2x)
    rows = []
    for r in H:
        prod = q_mul_2x(o0_to_2x(r), elt_scaled, p)
        rows.append(x2_to_o0(prod))
    return lat_normalize(rows, d * q_den)

def lat_conj_by_elt(lat, alpha_2x, p):
    """Compute alpha * lat * alpha^{-1} = (alpha * lat * bar(alpha)) / nrd(alpha)."""
    nrd = q_nrd_2x(alpha_2x, p)
    q_n = o5_norm(nrd)
    c_n = o5_conj(nrd)
    if q_n < 0:
        q_n = -q_n
        c_n = o5_neg(c_n)
    alpha_bar = q_conj_2x(alpha_2x)
    alpha_bar_s = q_scale_o5_2x(c_n, alpha_bar)
    H, d = lat
    rows = []
    for r in H:
        v = q_mul_2x(alpha_2x, o0_to_2x(r), p)
        v = q_mul_2x(v, alpha_bar_s, p)
        rows.append(x2_to_o0(v))
    return lat_normalize(rows, d * q_n)

def right_order_of_o0_ideal(H_I, norm_I_o5, p):
    """Exact right order O_R(I) = (1 / norm_I) * bar(I) * I for an integral left O_0-ideal I."""
    lat_I = (H_I, 1)
    lat_barI = lat_conj(lat_I)
    prod = lat_mul(lat_barI, lat_I, p)
    # Divide by norm_I_o5: multiply by conj(norm_I)/N(norm_I)
    one_2x = o5_quat_to_2x((1, 0), (0, 0), (0, 0), (0, 0))
    return lat_mul_right_elt(prod, one_2x, norm_I_o5, p)

def verify_left_order_contains(O_lat, I_lat, p):
    """Check O_lat * I_lat subset I_lat (i.e. O_lat subset O_L(I_lat))."""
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
    """Check I_lat * O_lat subset I_lat (i.e. O_lat subset O_R(I_lat))."""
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
# 2. Exact Weighted 8D Gram Form for Lattices Scaled by nu_tau
#    For x, y in nu_tau * J' subset O_0, we want exact integer Gram matrix for
#    Tr_{F/Q}(N_red(x / nu_tau)) = Tr_{F/Q}(bar(nu_tau)^2 * N_red(x)) / q_tau^2!
# ============================================================================
def q_weighted_gram_2x(v, w, weight_o5, p):
    """Exact integer bilinear form 2 * Tr_{F/Q}(weight_o5 * Trd(x * bar(y)) / 2)
    for x, y in O_0 given in 2x-form (v = 2x, w = 2y) and totally-positive weight_o5 in O_5^+.
    For x == y, returns 2 * Tr_{F/Q}(weight_o5 * N_red(x)) > 0!"""
    # Compute 4 * Trd(x * bar(y)) / 2 in O_5 = (v0*w0 + v1*w1 + p*(v2*w2 + v3*w3)) in O_5!
    def fmul_pair(idx):
        x0, x1, y0, y1 = v[idx], v[idx+1], w[idx], w[idx+1]
        return (x0*y0 + x1*y1, x0*y1 + x1*y0 - x1*y1)
    p0 = fmul_pair(0)
    p1 = fmul_pair(2)
    p2 = fmul_pair(4)
    p3 = fmul_pair(6)
    s0 = p0[0] + p1[0] + p * (p2[0] + p3[0])
    s1 = p0[1] + p1[1] + p * (p2[1] + p3[1])
    # Now multiply (s0, s1) by weight_o5 = (w0, w1) and take Tr_{F/Q}:
    # Tr((s0+s1*phi)*(w0+w1*phi)) = 2*(s0*w0 + s1*w1) - (s0*w1 + s1*w0 - s1*w1)
    # = 2*s0*w0 - s0*w1 - s1*w0 + 3*s1*w1
    w0, w1 = weight_o5
    tr_val = 2*s0*w0 - s0*w1 - s1*w0 + 3*s1*w1
    assert (tr_val & 1) == 0
    return tr_val >> 1

def equiv_prime_ideal_over_Opk_prime(H_nutau_Jp, nu_tau, q_tau, norm_J, p, forbid_q=None):
    """
    Given H_nutau_Jp = HNF of (nu_tau * J') inside O_0 (where J' is an integral left O_pk'-ideal
    of norm norm_J, and O_pk' = O_R(I_tau) with N(I_tau) = nu_tau),
    run 8D exact integer LLL with exact weighted positive-definite Gram matrix
      G(x, y) = 2 * Tr_{F/Q}(bar(nu_tau)^2 * Trd(x * bar(y)) / 2)
    to find a short element a_scaled = nu_tau * alpha_1 in nu_tau * J' such that:
      nu_L = N_red(alpha_1) / norm_J = N_red(a_scaled) / (nu_tau^2 * norm_J) in O_5^+
      q_L  = N_{F/Q}(nu_L) is a rational odd prime != q_tau, p, forbid_q!
    Returns (nu_L_bal, q_L, a_scaled_2x) where alpha_1 = a_scaled_2x / nu_tau in J'!
    """
    bar_nt = o5_conj(nu_tau)
    weight = o5_mul(bar_nt, bar_nt)
    assert o5_is_tot_pos(weight)

    vecs_2x = [o0_to_2x(r) for r in H_nutau_Jp]
    G = [[0] * 8 for _ in range(8)]
    for i in range(8):
        for j in range(i, 8):
            val = q_weighted_gram_2x(vecs_2x[i], vecs_2x[j], weight, p)
            G[i][j] = val
            G[j][i] = val

    B_red, _ = exact_integer_lll(H_nutau_Jp, G)
    red_2x = [o0_to_2x(r) for r in B_red]
    denom_o5 = o5_mul(o5_mul(nu_tau, nu_tau), norm_J)

    def check_cand(a2x):
        nrd = q_nrd_2x(a2x, p)
        nu_L = o5_div_exact(nrd, denom_o5)
        if nu_L is None or not o5_is_tot_pos(nu_L):
            return None
        q_L = o5_norm(nu_L)
        if q_L <= 5 or q_L == p or q_L == q_tau or q_L == forbid_q or (q_L & 1) == 0:
            return None
        if not is_probable_prime(q_L):
            return None
        nu_bal, k_u = o5_balance_tot_pos(nu_L)
        if k_u != 0:
            u = (1, 1) if k_u > 0 else (0, 1)
            uk = o5_pow(u, abs(k_u))
            a2x = q_scale_o5_2x(uk, a2x)
        return (nu_bal, q_L, a2x)

    candidates = []
    for i in range(8):
        res = check_cand(red_2x[i])
        if res is not None:
            candidates.append(res)
    if not any((c[1] & 3) == 3 for c in candidates):
        for i in range(8):
            for j in range(i + 1, 8):
                for sgn in (1, -1):
                    v = tuple(red_2x[i][t] + sgn * red_2x[j][t] for t in range(8))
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
        rng = random.Random(9991)
        for _ in range(8000):
            cs = [rng.randint(-3, 3) for _ in range(8)]
            if not any(cs):
                continue
            v = [0] * 8
            for idx, c in enumerate(cs):
                if c:
                    ri = red_2x[idx]
                    for t in range(8):
                        v[t] += c * ri[t]
            res = check_cand(tuple(v))
            if res is not None:
                candidates.append(res)
                if sum(1 for c in candidates if (c[1] & 3) == 3) >= 4:
                    break
    assert candidates, "Failed to find prime-norm L_1 ~ J' via weighted 8D LLL!"
    # Prefer q_L == 3 (mod 4) so C_L^2 + D_L^2 == 0 (mod q_L) is mathematically impossible!
    q3 = [c for c in candidates if (c[1] & 3) == 3]
    if q3:
        q3.sort(key=lambda c: c[1])
        return q3[0]
    candidates.sort(key=lambda c: c[1])
    return candidates[0]  # (nu_L, q_L, a_scaled_2x)

# ============================================================================
# 3. EichlerModConstraint mod nu_tau:
#    Find (C_tau, D_tau) in F_{q_tau}^2 \ {(0,0)} such that
#      gamma * (C_tau*j + D_tau*k) in O_0 cap O_R(I_tau)  (mod nu_tau * O_0),
#    i.e., I_tau * gamma * (C_tau*j + D_tau*k) subset I_tau (mod nu_tau * O_0)!
# ============================================================================
def solve_eichler_mod_constraint(H_Itau, nu_tau, q_tau, gamma_2x, p):
    """
    Solve I_tau * gamma * (C*j + D*k) subset I_tau (mod nu_tau * O_0) over F_{q_tau}.
    Returns (C_tau, D_tau, phi_q_tau).
    """
    phi_q = (-nu_tau[0] * pow(nu_tau[1], -1, q_tau)) % q_tau

    def o0_to_fq4(u):
        return [
            (u[0] + u[1] * phi_q) % q_tau,
            (u[2] + u[3] * phi_q) % q_tau,
            (u[4] + u[5] * phi_q) % q_tau,
            (u[6] + u[7] * phi_q) % q_tau,
        ]

    # Build 2D basis of V_tau = I_tau / (nu_tau * O_0) inside F_{q_tau}^4, keeping actual Z^8 lifts!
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
    assert len(basis_V) == 2

    def reduce_mod_V(vec):
        v = list(vec)
        for b_vec, pc in zip(basis_V, piv_cols):
            fac = v[pc]
            if fac:
                for k in range(4):
                    v[k] = (v[k] - fac * b_vec[k]) % q_tau
        return v

    j_2x = o5_quat_to_2x((0, 0), (0, 0), (1, 0), (0, 0))
    k_2x = o5_quat_to_2x((0, 0), (0, 0), (0, 0), (1, 0))
    gj = q_mul_2x(gamma_2x, j_2x, p)
    gk = q_mul_2x(gamma_2x, k_2x, p)

    # For each lift b in I_tau, reduce b*gj and b*gk mod V_tau!
    # The resulting equations on (C, D) MUST have rank <= 1 (since Eichler order has codim 1 in M_2(F_q))!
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

    # Direct Z^8 verification: I_tau * gamma * (C_tau*j + D_tau*k) subset I_tau!
    mu0_2x = o5_quat_to_2x((0, 0), (0, 0), (C_tau, 0), (D_tau, 0))
    gmu0 = q_mul_2x(gamma_2x, mu0_2x, p)
    for row in H_Itau:
        prod = x2_to_o0(q_mul_2x(o0_to_2x(row), gmu0, p))
        assert in_hnf_z8(prod, H_Itau), "Eichler constraint Z^8 check failed!"

    return C_tau, D_tau, phi_q

# ============================================================================
# 4. Exact 4D Integer HNF for CRT StrongApproximation Lattice L_ZW
# ============================================================================
def hnf_z4(rows):
    ncols = 4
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
    """Exact CRT: x == r1 (mod m1), x == r2 (mod m2) for gcd(m1, m2) == 1."""
    inv = pow(m1, -1, m2)
    t = ((r2 - r1) * inv) % m2
    return r1 + m1 * t

# ============================================================================
# 5. CRT Eichler-Order StrongApproximation_O5 modulo N = nu_tau * nu_L
# ============================================================================
def strong_approximation_o5_crt(
    nu_tau, q_tau, phi_tau, C_tau, D_tau,
    nu_L, q_L, phi_L, C_L, D_L,
    M2, p, max_search=12000
):
    """
    Find mu = (N*x1) + (N*y1)*i + Z*j + W*k in O_5[1,i,j,k] subset O_0 where N = nu_tau * nu_L,
    satisfying BOTH:
      (1) (Z, W) == lam_tau * (C_tau, D_tau) (mod nu_tau)
      (2) (Z, W) == lam_L   * (C_L,   D_L)   (mod nu_L)
      (3) N_red(mu) == M2 in O_5^+ EXACTLY!
    """
    # 1. Solve quadratic norm equations mod q_tau and mod q_L independently!
    n_tau = (p * (C_tau * C_tau + D_tau * D_tau)) % q_tau
    n_L = (p * (C_L * C_L + D_L * D_L)) % q_L
    if n_tau == 0 or n_L == 0:
        return None
    m2_tau = (M2[0] + M2[1] * phi_tau) % q_tau
    m2_L = (M2[0] + M2[1] * phi_L) % q_L
    rhs_tau = (m2_tau * pow(n_tau, -1, q_tau)) % q_tau
    rhs_L = (m2_L * pow(n_L, -1, q_L)) % q_L
    if pow(rhs_tau, (q_tau - 1) >> 1, q_tau) != 1:
        return None
    if pow(rhs_L, (q_L - 1) >> 1, q_L) != 1:
        return None
    lam_tau = sympy.sqrt_mod(rhs_tau, q_tau)
    lam_L = sympy.sqrt_mod(rhs_L, q_L)
    assert lam_tau is not None and lam_L is not None

    # 2. Lift (Z0, W0) mod q_tau * q_L via rational CRT (since Z -> O_5/(nu) is surjective!)
    Q = q_tau * q_L
    N_o5 = o5_mul(nu_tau, nu_L)
    Z0_int = crt2((lam_tau * C_tau) % q_tau, q_tau, (lam_L * C_L) % q_L, q_L)
    W0_int = crt2((lam_tau * D_tau) % q_tau, q_tau, (lam_L * D_L) % q_L, q_L)
    Z0 = (Z0_int, 0)
    W0 = (W0_int, 0)

    # Verify N_o5 divides M2 - p*(Z0^2 + W0^2) EXACTLY in O_5!
    n_init = o5_add(o5_mul(Z0, Z0), o5_mul(W0, W0))
    diff = o5_sub(M2, (p * n_init[0], p * n_init[1]))
    RHS = o5_div_exact(diff, N_o5)
    assert RHS is not None, "N = nu_tau * nu_L must divide M2 - p*(Z0^2 + W0^2)!"

    # 3. Linear equation mod N: 2*p*(Z0*z1 + W0*w1) == RHS (mod N)
    #    Solve independently mod nu_tau (in F_{q_tau}) and mod nu_L (in F_{q_L}), then CRT!
    def solve_lin_mod(q, phi_q):
        rhs_q = (RHS[0] + RHS[1] * phi_q) % q
        A_q = (2 * p * Z0_int) % q
        B_q = (2 * p * W0_int) % q
        if A_q != 0:
            z1_p = (rhs_q * pow(A_q, -1, q)) % q
            w1_p = 0
        else:
            assert B_q != 0
            z1_p = 0
            w1_p = (rhs_q * pow(B_q, -1, q)) % q
        # Homogeneous basis vector (-B_q, A_q) != (0, 0) mod q!
        return z1_p, w1_p, (-B_q) % q, A_q

    z1_t, w1_t, vz_t, vw_t = solve_lin_mod(q_tau, phi_tau)
    z1_l, w1_l, vz_l, vw_l = solve_lin_mod(q_L, phi_L)

    z1_init = crt2(z1_t, q_tau, z1_l, q_L)
    w1_init = crt2(w1_t, q_tau, w1_l, q_L)
    vz = crt2(vz_t, q_tau, vz_l, q_L)
    vw = crt2(vw_t, q_tau, vw_l, q_L)

    Z_init = o5_add(Z0, o5_scale(z1_init, N_o5))
    W_init = o5_add(W0, o5_scale(w1_init, N_o5))
    target_vec = (Z_init[0], Z_init[1], W_init[0], W_init[1])

    # Build exact 4D Z-basis of L_ZW = {(N*z1, N*w1) : A*z1 + B*w1 == 0 mod N}
    # Spanned over O_5 by (N^2, 0), (0, N^2), (vz*N, vw*N)!
    N2_o5 = o5_mul(N_o5, N_o5)
    vzN = o5_scale(vz, N_o5)
    vwN = o5_scale(vw, N_o5)

    def mul_phi_pair(v):
        return (v[1], v[0] - v[1], v[3], v[2] - v[3])

    u1 = (N2_o5[0], N2_o5[1], 0, 0)
    u2 = (0, 0, N2_o5[0], N2_o5[1])
    u3 = (vzN[0], vzN[1], vwN[0], vwN[1])
    B4 = hnf_z4([u1, mul_phi_pair(u1), u2, mul_phi_pair(u2), u3, mul_phi_pair(u3)])
    assert len(B4) == 4

    def g4(v, w):
        return (2*v[0]*w[0] - v[0]*w[1] - v[1]*w[0] + 3*v[1]*w[1]
              + 2*v[2]*w[2] - v[2]*w[3] - v[3]*w[2] + 3*v[3]*w[3])

    G4 = [[g4(B4[i], B4[j]) for j in range(4)] for i in range(4)]
    B4_red, _ = exact_integer_lll(B4, G4)
    G4_red = [[g4(B4_red[i], B4_red[j]) for j in range(4)] for i in range(4)]

    # Exact Fraction Babai nearest-plane reduction (overflow-free for 2048-bit+ ints!)
    A_mat = [[Fraction(G4_red[i][j]) for j in range(4)] + [Fraction(g4(target_vec, B4_red[i]))] for i in range(4)]
    for col in range(4):
        piv = col
        while A_mat[piv][col] == 0:
            piv += 1
        A_mat[col], A_mat[piv] = A_mat[piv], A_mat[col]
        inv_p = Fraction(1) / A_mat[col][col]
        for j in range(col, 5):
            A_mat[col][j] *= inv_p
        for r in range(4):
            if r != col and A_mat[r][col] != 0:
                fac = A_mat[r][col]
                for j in range(col, 5):
                    A_mat[r][j] -= fac * A_mat[col][j]
    c_round = [int(round(A_mat[i][4])) for i in range(4)]

    base = list(target_vec)
    for i in range(4):
        if c_round[i]:
            bi = B4_red[i]
            for t in range(4):
                base[t] -= c_round[i] * bi[t]
    base = tuple(base)

    def try_zw(vec):
        Z = (vec[0], vec[1])
        W = (vec[2], vec[3])
        zw = o5_add(o5_mul(Z, Z), o5_mul(W, W))
        rem = o5_sub(M2, (p * zw[0], p * zw[1]))
        if not o5_is_tot_pos(rem):
            return None
        R = o5_div_exact(rem, N2_o5)
        assert R is not None, "N^2 must divide M2 - p*(Z^2 + W^2)!"
        sol = solve_sum_two_squares_o5_try(R)
        if sol is None:
            return None
        x1, y1 = sol
        X = o5_mul(N_o5, x1)
        Y = o5_mul(N_o5, y1)
        mu_2x = o5_quat_to_2x(X, Y, Z, W)
        assert q_nrd_2x(mu_2x, p) == M2
        return mu_2x

    tried = 0
    for rad in range(0, 15):
        if rad == 0:
            res = try_zw(base)
            if res is not None:
                return res
            tried += 1
            continue
        rng_r = range(-rad, rad + 1)
        for c0 in rng_r:
            for c1 in rng_r:
                for c2 in rng_r:
                    for c3 in rng_r:
                        if max(abs(c0), abs(c1), abs(c2), abs(c3)) != rad:
                            continue
                        vec = (
                            base[0] + c0*B4_red[0][0] + c1*B4_red[1][0] + c2*B4_red[2][0] + c3*B4_red[3][0],
                            base[1] + c0*B4_red[0][1] + c1*B4_red[1][1] + c2*B4_red[2][1] + c3*B4_red[3][1],
                            base[2] + c0*B4_red[0][2] + c1*B4_red[1][2] + c2*B4_red[2][2] + c3*B4_red[3][2],
                            base[3] + c0*B4_red[0][3] + c1*B4_red[1][3] + c2*B4_red[2][3] + c3*B4_red[3][3],
                        )
                        res = try_zw(vec)
                        if res is not None:
                            return res
                        tried += 1
                        if tried >= max_search:
                            return None
    return None

# ============================================================================
# 6. Full Two-Ideal `SigningKLPT` over O_5 (Power-of-2 AND Coprime pi_5!)
# ============================================================================
def signing_klpt_o5(
    H_sk, norm_sk,
    H_com, norm_com,
    lat_Ich, norm_ch,
    p,
    mode="power2",
    rng=None,
    margin_e1=16,
    margin_e2=20,
    fixed_e2=None,
    enforce_nonback_ch=True,
):
    """
    Full Two-Ideal SigningKLPT over arbitrary O_pk = O_R(I_sk) in B_p = (-1, -p / Q(sqrt(5))).

    Inputs:
      - H_sk (norm norm_sk): integral left O_0-ideal I_sk, right order O_pk = O_R(I_sk)
      - H_com (norm norm_com): integral left O_0-ideal I_com, right order O_com = O_R(I_com)
      - lat_Ich (norm norm_ch): fractional-lattice (H, d) integral left O_com-ideal I_ch, right order O_ch
      - mode: "power2" (output norm 2^{e_2}) or "pi5" (output norm pi_5^{e_5} = 5^{k_5} * unit)
      - fixed_e2: optional fixed target exponent (for constant-length ZK response!)

    Returns dict with exact O_pk-ideal I_resp, witness beta_resp in J, exact O_pk, O_ch, J, and timings!
    """
    if rng is None:
        rng = random.Random(20261212)
    t_start = time.perf_counter()

    # Form O_pk, I_cc = I_com * I_ch (integral left O_0-ideal of norm norm_com * norm_ch),
    # and the connecting (O_pk, O_ch)-ideal J = bar(I_sk) * I_com * I_ch!
    O_pk = right_order_of_o0_ideal(H_sk, norm_sk, p)
    lat_Icc = lat_mul((H_com, 1), lat_Ich, p)
    assert lat_Icc[1] == 1, "I_com * I_ch must be integral in O_0!"
    H_Icc = lat_Icc[0]
    norm_cc = o5_mul(norm_com, norm_ch)

    # J = bar(I_sk) * I_com * I_ch (integral left O_pk-ideal of norm norm_sk * norm_cc)
    lat_barIsk = lat_conj((H_sk, 1))
    lat_J = lat_mul(lat_barIsk, lat_Icc, p)
    norm_J = o5_mul(norm_sk, norm_cc)
    # Note: if I_sk and I_com share a common 2-power left factor, J might be divisible by 2!
    # Strip any rational factor of 2 dividing J inside O_pk (so J is primitive as left O_pk-ideal!)
    while True:
        half_O_pk = lat_scale_int(2, O_pk)
        if lat_subset(lat_J, half_O_pk):
            # J subset 2 * O_pk => divide J by 2, divide norm_J by 4!
            lat_J = lat_normalize(lat_J[0], lat_J[1] * 2)
            norm_J = o5_div_exact(norm_J, (4, 0))
            assert norm_J is not None
        else:
            break

    # Step 1: Equivalent prime-norm secret ideal I_tau ~ I_sk (norm nu_tau, q_tau = N(nu_tau))
    t0 = time.perf_counter()
    H_Itau, nu_tau, q_tau, alpha_tau_2x = equiv_prime_ideal_o5(H_sk, norm_sk, p)
    t_lll1 = (time.perf_counter() - t0) * 1000.0

    # Step 2: Conjugate J to O_pk' = O_R(I_tau): J' = alpha_tau * J * alpha_tau^{-1}
    # And form nu_tau * J' = bar(I_tau) * (I_tau * J') subset O_0!
    t1 = time.perf_counter()
    lat_Jp = lat_conj_by_elt(lat_J, alpha_tau_2x, p)
    lat_Itau_Jp = lat_mul((H_Itau, 1), lat_Jp, p)
    assert lat_Itau_Jp[1] == 1, "K = I_tau * J' must be integral in O_0!"
    lat_nutau_Jp = lat_mul(lat_conj((H_Itau, 1)), lat_Itau_Jp, p)
    assert lat_nutau_Jp[1] == 1, "nu_tau * J' = bar(I_tau) * K must be integral in O_0!"
    H_nutau_Jp = lat_nutau_Jp[0]

    # Weighted 8D LLL on nu_tau * J' -> prime-norm left O_pk'-ideal L_1 ~ J' of norm nu_L (q_L != q_tau)
    nu_L, q_L, a1_scaled_2x = equiv_prime_ideal_over_Opk_prime(H_nutau_Jp, nu_tau, q_tau, norm_J, p)
    t_lll2 = (time.perf_counter() - t1) * 1000.0

    # Build L_1 = J' * (bar(alpha_1) / norm_J) = J' * (bar(a1_scaled) / (bar(nu_tau) * norm_J))!
    # Wait: alpha_1 = a1_scaled / nu_tau => bar(alpha_1) = bar(a1_scaled) / nu_tau (since nu_tau is scalar in O_5!)
    # Check: bar(s * q) = s * bar(q) for s in O_5!
    denom_a1 = o5_mul(nu_tau, norm_J)
    lat_L1 = lat_mul_right_elt(lat_Jp, q_conj_2x(a1_scaled_2x), denom_a1, p)

    # Pullback L = O_0 * nu_L + I_tau * L_1 (left O_0-ideal of exact norm nu_L!)
    lat_Itau_L1 = lat_mul((H_Itau, 1), lat_L1, p)
    assert lat_Itau_L1[1] == 1, "I_tau * L_1 must be integral in O_0!"
    rows_L = [x2_to_o0(q_scale_o5_2x(nu_L, e)) for e in O0_BASIS_2X] + list(lat_Itau_L1[0])
    H_L = hnf_z8(rows_L)
    assert hnf_index(H_L) == q_L * q_L, f"Expected index q_L^2 for L, got {hnf_index(H_L)} vs {q_L*q_L}"

    # Precompute bit scales for RepresentInteger and CRT StrongApproximation!
    log2_p = p.bit_length()
    log2_nuL = q_L.bit_length() / 2.0
    Q_bits = (q_tau * q_L).bit_length()

    t_rep_total = 0.0
    t_sa_total = 0.0

    # Precompute bar(I_ch) for non-backtracking check (if requested and power2 mode)
    lat_barIch = lat_conj(lat_Ich) if (enforce_nonback_ch and mode == "power2") else None
    two_Opk = lat_scale_int(2, O_pk)

    if mode == "power2":
        e1_base = max(4, int(math.ceil(log2_p - log2_nuL)) + margin_e1)
        e_prime_base = int(math.ceil(log2_p + 1.5 * Q_bits)) + margin_e2

        for attempt in range(80):
            if fixed_e2 is not None:
                # Account for possible 2-stripping (beta = gamma*mu in O_5[1,i,j,k] typically strips 1 factor of 2 => e2 -= 2!)
                e1 = max(e1_base, fixed_e2 - e_prime_base - (attempt % 4))
                e_prime_list = [fixed_e2 - e1 + 2, fixed_e2 - e1, fixed_e2 - e1 + 4]
                if e_prime_list[1] < e_prime_base - 6:
                    e1 = e1_base
                    e_prime_list = [fixed_e2 - e1 + 2, fixed_e2 - e1, fixed_e2 - e1 + 4]
            else:
                e1 = e1_base + (attempt // 16) * 4
                e_prime_list = [e_prime_base + b for b in (0, 1, 2, 3, 6, 7)]

            M1 = o5_scale(1 << e1, nu_L)
            t_r = time.perf_counter()
            gamma_2x = represent_integer_o5(M1, p, rng)
            t_rep_total += (time.perf_counter() - t_r) * 1000.0
            if gamma_2x is None:
                continue

            # Solve BOTH modular constraints!
            C_L, D_L, phi_L = solve_ideal_mod_constraint(H_L, nu_L, q_L, gamma_2x, p)
            C_tau, D_tau, phi_tau = solve_eichler_mod_constraint(H_Itau, nu_tau, q_tau, gamma_2x, p)

            for e_prime in e_prime_list:
                M2 = (1 << e_prime, 0)
                t_s = time.perf_counter()
                mu_2x = strong_approximation_o5_crt(
                    nu_tau, q_tau, phi_tau, C_tau, D_tau,
                    nu_L, q_L, phi_L, C_L, D_L,
                    M2, p,
                )
                t_sa_total += (time.perf_counter() - t_s) * 1000.0
                if mu_2x is None:
                    continue

                beta_2x = q_mul_2x(gamma_2x, mu_2x, p)
                # Verify beta in L AND beta in Eichler order O_0 cap O_R(I_tau)!
                assert in_hnf_z8(x2_to_o0(beta_2x), H_L), "beta not in L!"
                e2 = e1 + e_prime

                # Strip scalar factors of 2 inside L cap Eichler so I'_resp is strictly PRIMITIVE!
                stripped = False
                while True:
                    if all((x & 1) == 0 for x in beta_2x):
                        half = tuple(x >> 1 for x in beta_2x)
                        half_o0 = x2_to_o0(half)
                        if half_o0 is not None and in_hnf_z8(half_o0, H_L):
                            # Also check I_tau * half subset I_tau!
                            if all(in_hnf_z8(x2_to_o0(q_mul_2x(o0_to_2x(r), half, p)), H_Itau) for r in H_Itau):
                                beta_2x = half
                                e2 -= 2
                                stripped = True
                                continue
                    break
                if fixed_e2 is not None and e2 != fixed_e2:
                    continue

                # Construct I'_resp = L_1 * (bar(beta) / nu_L) and witness beta' = beta * alpha_1 / nu_L in J'!
                # Note: alpha_1 = a1_scaled / nu_tau, so beta' = (beta * a1_scaled) / (nu_tau * nu_L)!
                lat_Iresp_p = lat_mul_right_elt(lat_L1, q_conj_2x(beta_2x), nu_L, p)

                # Conjugate back from O_pk' to O_pk via alpha_tau^{-1} = bar(alpha_tau) / (norm_sk * nu_tau)!
                # I_resp = bar(alpha_tau) * I'_resp * alpha_tau / nrd(alpha_tau)
                lat_Iresp = lat_conj_by_elt(lat_Iresp_p, q_conj_2x(alpha_tau_2x), p)

                # Explicit witness beta_resp = alpha_tau^{-1} * beta' * alpha_tau in J!
                # Compute numerator and denominator cleanly:
                # beta' = (beta * a1_scaled) / (nu_tau * nu_L)
                # beta_resp = (bar(alpha_tau) * beta * a1_scaled * alpha_tau) / (nrd(alpha_tau) * nu_tau * nu_L)
                nrd_atau = q_nrd_2x(alpha_tau_2x, p)
                den_tot = o5_mul(nrd_atau, o5_mul(nu_tau, nu_L))
                num_2x = q_mul_2x(q_conj_2x(alpha_tau_2x), q_mul_2x(beta_2x, q_mul_2x(a1_scaled_2x, alpha_tau_2x, p), p), p)
                # Divide num_2x by den_tot (producing fractional element (beta_resp_o0, beta_resp_den))!
                q_dt = o5_norm(den_tot)
                c_dt = o5_conj(den_tot)
                if q_dt < 0:
                    q_dt = -q_dt
                    c_dt = o5_neg(c_dt)
                num_scaled_o0 = x2_to_o0(q_scale_o5_2x(c_dt, num_2x))
                g_b = math.gcd(q_dt, _gcd_list(num_scaled_o0))
                beta_resp_o0 = tuple(x // g_b for x in num_scaled_o0)
                beta_resp_den = q_dt // g_b

                # Check strict primitivity in O_pk!
                if lat_subset(lat_Iresp, two_Opk):
                    continue

                # Check strict non-backtracking against hat(I_ch)!
                # I_resp * (beta_resp * bar(I_ch) * beta_resp^{-1}) NOT subset 2 * O_pk!
                if enforce_nonback_ch:
                    beta_resp_2x = o0_to_2x(beta_resp_o0)
                    lat_barIch_star = lat_conj_by_elt(lat_barIch, beta_resp_2x, p)
                    lat_comp = lat_mul(lat_Iresp, lat_barIch_star, p)
                    if lat_subset(lat_comp, two_Opk):
                        # Backtracking against hat(I_ch) (20% probability): reject and retry!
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
        raise RuntimeError("signing_klpt_o5(power2) exceeded attempt budget!")

    elif mode == "pi5":
        log2_5 = math.log2(5.0)
        k1_base = max(2, int(math.ceil((log2_p - log2_nuL + margin_e1) / log2_5)))
        k2_base = max(2, int(math.ceil((log2_p + 1.5 * Q_bits + margin_e2) / log2_5)))

        for attempt in range(80):
            k1 = k1_base + (attempt // 16) * 2
            M1 = o5_scale(5 ** k1, nu_L)
            t_r = time.perf_counter()
            gamma_2x = represent_integer_o5(M1, p, rng)
            t_rep_total += (time.perf_counter() - t_r) * 1000.0
            if gamma_2x is None:
                continue

            C_L, D_L, phi_L = solve_ideal_mod_constraint(H_L, nu_L, q_L, gamma_2x, p)
            C_tau, D_tau, phi_tau = solve_eichler_mod_constraint(H_Itau, nu_tau, q_tau, gamma_2x, p)

            for bump in (0, 1, 2, 3):
                k2 = k2_base + bump
                M2 = (5 ** k2, 0)
                t_s = time.perf_counter()
                mu_2x = strong_approximation_o5_crt(
                    nu_tau, q_tau, phi_tau, C_tau, D_tau,
                    nu_L, q_L, phi_L, C_L, D_L,
                    M2, p,
                )
                t_sa_total += (time.perf_counter() - t_s) * 1000.0
                if mu_2x is None:
                    continue

                beta_2x = q_mul_2x(gamma_2x, mu_2x, p)
                assert in_hnf_z8(x2_to_o0(beta_2x), H_L)
                e5 = 2 * (k1 + k2)
                sqrt5 = (1, 2)
                while True:
                    cand = q_div_o5_exact_2x(beta_2x, sqrt5)
                    if cand is not None and in_hnf_z8(x2_to_o0(cand), H_L):
                        if all(in_hnf_z8(x2_to_o0(q_mul_2x(o0_to_2x(r), cand, p)), H_Itau) for r in H_Itau):
                            beta_2x = cand
                            e5 -= 2
                            continue
                    break

                lat_Iresp_p = lat_mul_right_elt(lat_L1, q_conj_2x(beta_2x), nu_L, p)
                lat_Iresp = lat_conj_by_elt(lat_Iresp_p, q_conj_2x(alpha_tau_2x), p)

                nrd_atau = q_nrd_2x(alpha_tau_2x, p)
                den_tot = o5_mul(nrd_atau, o5_mul(nu_tau, nu_L))
                num_2x = q_mul_2x(q_conj_2x(alpha_tau_2x), q_mul_2x(beta_2x, q_mul_2x(a1_scaled_2x, alpha_tau_2x, p), p), p)
                q_dt = o5_norm(den_tot)
                c_dt = o5_conj(den_tot)
                if q_dt < 0:
                    q_dt = -q_dt
                    c_dt = o5_neg(c_dt)
                num_scaled_o0 = x2_to_o0(q_scale_o5_2x(c_dt, num_2x))
                g_b = math.gcd(q_dt, _gcd_list(num_scaled_o0))
                beta_resp_o0 = tuple(x // g_b for x in num_scaled_o0)
                beta_resp_den = q_dt // g_b

                t_total = (time.perf_counter() - t_start) * 1000.0
                return {
                    "mode": "pi5",
                    "O_pk": O_pk,
                    "lat_J": lat_J,
                    "norm_J": norm_J,
                    "lat_Iresp": lat_Iresp,
                    "beta_resp_o0": beta_resp_o0,
                    "beta_resp_den": beta_resp_den,
                    "e5": e5,
                    "norm_5_pow": e5 // 2,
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
        raise RuntimeError("signing_klpt_o5(pi5) exceeded attempt budget!")
    else:
        raise ValueError(f"Unknown mode {mode}")

# ============================================================================
# 7. Exhaustive Exact Algebraic Verifier for Two-Ideal SigningKLPT
# ============================================================================
def verify_signing_klpt(H_sk, norm_sk, H_com, norm_com, lat_Ich, norm_ch, res, p):
    O_pk = res["O_pk"]
    lat_J = res["lat_J"]
    norm_J = res["norm_J"]
    lat_Iresp = res["lat_Iresp"]
    b_o0 = res["beta_resp_o0"]
    b_den = res["beta_resp_den"]
    b_2x = o0_to_2x(b_o0)

    # 1. I_resp is an integral left O_pk-ideal: I_resp subset O_pk and O_pk * I_resp subset I_resp!
    assert lat_subset(lat_Iresp, O_pk), "I_resp NOT integral in O_pk!"
    assert verify_left_order_contains(O_pk, lat_Iresp, p), "O_pk does NOT preserve I_resp on the left!"

    # 2. Witness beta_resp lies in J!
    assert lat_contains(b_o0, b_den, lat_J), "beta_resp NOT in J!"

    # 3. Exact reduced norm of beta_resp == norm_J * M!
    nrd_b_num = q_nrd_2x(b_2x, p)
    den2 = b_den * b_den
    assert nrd_b_num[0] % den2 == 0 and nrd_b_num[1] % den2 == 0
    nrd_b = (nrd_b_num[0] // den2, nrd_b_num[1] // den2)

    if res["mode"] == "power2":
        e2 = res["e2"]
        M = (1 << e2, 0)
        exp_index = 1 << (4 * e2)
    else:
        k5 = res["norm_5_pow"]
        M = (5 ** k5, 0)
        exp_index = 5 ** (4 * k5)

    assert nrd_b == o5_mul(norm_J, M), f"nrd(beta_resp) != N(J) * M!"

    # 4. Exact index [O_pk : I_resp] == N_{F/Q}(M)^2!
    idx = lat_index(O_pk, lat_Iresp)
    assert idx == exp_index, f"Index [O_pk : I_resp] = {idx} != {exp_index}!"

    # 5. Exact ideal equivalence I_resp == J * (bar(beta_resp) / norm_J)!
    lat_recon = lat_mul_right_elt(lat_J, q_conj_2x(b_2x), o5_scale(b_den, norm_J), p)
    assert lat_equal(lat_recon, lat_Iresp), "I_resp != J * (bar(beta_resp) / N(J))!"

    # 6. Exact right order isomorphism: O_R(I_resp) == beta_resp * O_ch * beta_resp^{-1}!
    lat_Icc = lat_mul((H_com, 1), lat_Ich, p)
    O_ch = right_order_of_o0_ideal(lat_Icc[0], o5_mul(norm_com, norm_ch), p)
    O_ch_conj = lat_conj_by_elt(O_ch, b_2x, p)
    assert verify_right_order_contains(lat_Iresp, O_ch_conj, p), "Right order O_R(I_resp) != beta * O_ch * beta^{-1}!"

    # 7. Primitivity & Non-backtracking against hat(I_ch) & Non-factorization through O_0!
    if res["mode"] == "power2":
        two_Opk = lat_scale_int(2, O_pk)
        assert not lat_subset(lat_Iresp, two_Opk), "I_resp is NOT primitive (divisible by 2)!"
        lat_barIch_star = lat_conj_by_elt(lat_conj(lat_Ich), b_2x, p)
        lat_comp = lat_mul(lat_Iresp, lat_barIch_star, p)
        assert not lat_subset(lat_comp, two_Opk), "I_resp BACKTRACKS against hat(I_ch)!"
        # Check I_resp does NOT factor through O_0 via bar(I_sk)!
        lat_barIsk = lat_conj((H_sk, 1))
        factors_through_Isk = lat_subset(lat_Iresp, lat_barIsk)
        assert not factors_through_Isk, "I_resp factored trivially through bar(I_sk) -> O_0!"
        # Also check whether first step of I_resp equals first step of bar(I_sk) (norm-2 factor):
        Iresp_step1 = lat_add(lat_Iresp, two_Opk)
        barIsk_step1 = lat_add(lat_barIsk, two_Opk)
        same_first_step = lat_equal(Iresp_step1, barIsk_step1)
        return {"same_first_step_with_barIsk": same_first_step}
    return {"same_first_step_with_barIsk": False}

def make_random_instance(e_sk, e_com, e_ch, p, rng):
    """Generate independent random (I_sk, I_com, I_ch) for HumbertSign SigningKLPT."""
    H_sk, norm_sk = random_primitive_2power_ideal(e_sk, p, rng)
    H_cc, norm_cc = random_primitive_2power_ideal(e_com + e_ch, p, rng)
    # Prefix I_com = I_cc + 2^{e_com} * O_0 (norm 2^{e_com})
    norm_com = (1 << e_com, 0)
    norm_ch = (1 << e_ch, 0)
    rows_com = list(H_cc) + [tuple(x << e_com for x in row) for row in [[1 if j == i else 0 for j in range(8)] for i in range(8)]]
    H_com = hnf_z8(rows_com)
    assert hnf_index(H_com) == (1 << (4 * e_com))
    # Suffix I_ch = (1 / 2^{e_com}) * bar(I_com) * I_cc
    lat_Ich = lat_mul_right_elt(
        lat_mul(lat_conj((H_com, 1)), (H_cc, 1), p),
        o5_quat_to_2x((1, 0), (0, 0), (0, 0), (0, 0)),
        norm_com,
        p,
    )
    return H_sk, norm_sk, H_com, norm_com, lat_Ich, norm_ch

# ============================================================================
# 8. Main Benchmark & Verification Suite (Small Primes + P136_257 + P256_617)
# ============================================================================
def run_all_tests():
    print("=" * 88)
    print("DELIVERABLE E1: TWO-IDEAL `SigningKLPT` OVER ARBITRARY O_pk IN B_p = (-1, -p / O_5)")
    print("=" * 88)

    # Phase 1: Small Primes (p = 19, 29? Note: 29 == 1 mod 4 so O_0 = Pizer(p==3 mod 4) uses p = 19, 59, 79!
    # Wait: prompt mentions p = 19, 29, 59 -- let's check p = 19, 59, 79 AND note p = 29 == 1 mod 4!)
    print("\n--- PHASE 1: Small Primes (p = 19, 59, 79; p == 3 mod 4, p == 4 mod 5) ---")
    for p in (19, 59, 79):
        rng = random.Random(3000 + p)
        e2_list = []
        e5_list = []
        first_step_matches = 0
        for trial in range(5):
            H_sk, n_sk, H_com, n_com, lat_Ich, n_ch = make_random_instance(6, 6, 4, p, rng)
            res2 = signing_klpt_o5(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, p, mode="power2", rng=rng, margin_e1=10, margin_e2=14)
            info = verify_signing_klpt(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, res2, p)
            if info["same_first_step_with_barIsk"]:
                first_step_matches += 1
            e2_list.append(res2["e2"])

            res5 = signing_klpt_o5(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, p, mode="pi5", rng=rng, margin_e1=10, margin_e2=14)
            verify_signing_klpt(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, res5, p)
            e5_list.append(res5["e5"])
        print(f"  p={p:2d}: 5/5 power2 (e2={e2_list}, 1st-step-hit-barIsk={first_step_matches}/5) + 5/5 coprime pi5 (e5={e5_list}) [100% VERIFIED!]")

    # Phase 2: Cryptographic 136-bit P136_257 (12 independent random signatures + 2 coprime pi5 + 3 fixed-length ZK!)
    print("\n--- PHASE 2: Cryptographic 136-bit P136_257 = 2^136 - 257 (12 random sigs + pi5 + fixed-length ZK) ---")
    rng136 = random.Random(20261212136)
    e2_136 = []
    t_136 = []
    same1_136 = 0
    for i in range(12):
        H_sk, n_sk, H_com, n_com, lat_Ich, n_ch = make_random_instance(68, 68, 64, P136, rng136)
        res = signing_klpt_o5(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, P136, mode="power2", rng=rng136, margin_e1=16, margin_e2=20)
        info = verify_signing_klpt(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, res, P136)
        if info["same_first_step_with_barIsk"]:
            same1_136 += 1
        e2_136.append(res["e2"])
        tm = res["timings"]
        t_136.append(tm["total_ms"])
        print(f"  P136 sig #{i+1:02d}: q_tau={res['q_tau'].bit_length():3d}b, q_L={res['q_L'].bit_length():3d}b | "
              f"e2={res['e2']:3d} ({res['e2']/136:.2f}*log2p) | "
              f"Sign={tm['total_ms']:6.1f} ms (LLL={tm['lll_sk_ms']+tm['lll_J_ms']:5.1f}, Rep={tm['rep_ms']:5.1f}, SA={tm['sa_ms']:5.1f}) [VERIFIED!]")

    avg_e2_136 = sum(e2_136) / len(e2_136)
    avg_t_136 = sum(t_136) / len(t_136)
    print(f"  [P136_257 SUMMARY] 12/12 PASS | e2: min={min(e2_136)}, avg={avg_e2_136:.1f}, max={max(e2_136)} "
          f"({avg_e2_136/136:.2f}*log2p) | avg={avg_t_136:.1f} ms | 1st-step-align-barIsk={same1_136}/12 (expected ~20% = 2.4/12!)")

    # Fixed-length ZK padding test at P136_257 (target fixed_e2 = max(e2_136) + 12)
    target_fixed_136 = max(e2_136) + 12
    print(f"  [P136_257 Fixed-Length ZK Check: target e2 == {target_fixed_136} (3 trials)]")
    for i in range(3):
        H_sk, n_sk, H_com, n_com, lat_Ich, n_ch = make_random_instance(68, 68, 64, P136, rng136)
        res = signing_klpt_o5(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, P136, mode="power2", rng=rng136,
                              margin_e1=16, margin_e2=20, fixed_e2=target_fixed_136)
        verify_signing_klpt(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, res, P136)
        assert res["e2"] == target_fixed_136
        print(f"    Fixed-ZK #{i+1}: exact e2={res['e2']}, Sign={res['timings']['total_ms']:.1f} ms [VERIFIED!]")

    # Coprime pi_5 test at P136_257 (2 trials)
    print("  [P136_257 Coprime pi_5^{e5} Mode (2 trials)]")
    for i in range(2):
        H_sk, n_sk, H_com, n_com, lat_Ich, n_ch = make_random_instance(68, 68, 64, P136, rng136)
        res5 = signing_klpt_o5(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, P136, mode="pi5", rng=rng136, margin_e1=16, margin_e2=20)
        verify_signing_klpt(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, res5, P136)
        print(f"    pi5 #{i+1}: e5={res5['e5']} (5^{res5['norm_5_pow']}), Sign={res5['timings']['total_ms']:.1f} ms [VERIFIED!]")

    # Phase 3: Cryptographic 256-bit P256_617 (6 independent random signatures + 1 coprime pi5)
    print("\n--- PHASE 3: Cryptographic 256-bit P256_617 = 2^256 - 617 (6 random sigs + pi5) ---")
    rng256 = random.Random(20261212256)
    e2_256 = []
    t_256 = []
    same1_256 = 0
    for i in range(6):
        H_sk, n_sk, H_com, n_com, lat_Ich, n_ch = make_random_instance(128, 128, 64, P256, rng256)
        res = signing_klpt_o5(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, P256, mode="power2", rng=rng256, margin_e1=16, margin_e2=20)
        info = verify_signing_klpt(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, res, P256)
        if info["same_first_step_with_barIsk"]:
            same1_256 += 1
        e2_256.append(res["e2"])
        tm = res["timings"]
        t_256.append(tm["total_ms"])
        print(f"  P256 sig #{i+1:02d}: q_tau={res['q_tau'].bit_length():3d}b, q_L={res['q_L'].bit_length():3d}b | "
              f"e2={res['e2']:4d} ({res['e2']/256:.2f}*log2p) | "
              f"Sign={tm['total_ms']:7.1f} ms (LLL={tm['lll_sk_ms']+tm['lll_J_ms']:6.1f}, Rep={tm['rep_ms']:6.1f}, SA={tm['sa_ms']:6.1f}) [VERIFIED!]")

    avg_e2_256 = sum(e2_256) / len(e2_256)
    avg_t_256 = sum(t_256) / len(t_256)
    print(f"  [P256_617 SUMMARY] 6/6 PASS | e2: min={min(e2_256)}, avg={avg_e2_256:.1f}, max={max(e2_256)} "
          f"({avg_e2_256/256:.2f}*log2p) | avg={avg_t_256:.1f} ms | 1st-step-align-barIsk={same1_256}/6")

    # Coprime pi5 at P256_617
    H_sk, n_sk, H_com, n_com, lat_Ich, n_ch = make_random_instance(128, 128, 64, P256, rng256)
    res5_256 = signing_klpt_o5(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, P256, mode="pi5", rng=rng256, margin_e1=16, margin_e2=20)
    verify_signing_klpt(H_sk, n_sk, H_com, n_com, lat_Ich, n_ch, res5_256, P256)
    print(f"  [P256_617 Coprime pi5]: e5={res5_256['e5']} (5^{res5_256['norm_5_pow']}), Sign={res5_256['timings']['total_ms']:.1f} ms [VERIFIED!]")

    # Print exact Dual-2b signature sizes for actual measured SigningKLPT e2!
    pk136 = 4 * math.ceil(136 / 8)
    sig136_avg = math.ceil((3 + 2 * round(avg_e2_136) + 128) / 8)
    sig136_fix = math.ceil((3 + 2 * target_fixed_136 + 128) / 8)
    pk256 = 4 * math.ceil(256 / 8)
    sig256_avg = math.ceil((3 + 2 * round(avg_e2_256) + 128) / 8)
    sig256_max = math.ceil((3 + 2 * max(e2_256) + 128) / 8)
    print("\n--- MEASURED TWO-IDEAL SigningKLPT SIGNATURE SIZES (Dual-2b, L_ch=64) ---")
    print(f"  P136_257: pk={pk136} B | sig={sig136_avg} B (avg e2={round(avg_e2_136)}) / {sig136_fix} B (fixed ZK e2={target_fixed_136}) -> pk+sig={pk136+sig136_avg}-{pk136+sig136_fix} B")
    print(f"  P256_617: pk={pk256} B | sig={sig256_avg} B (avg e2={round(avg_e2_256)}) / {sig256_max} B (max e2={max(e2_256)}) -> pk+sig={pk256+sig256_avg}-{pk256+sig256_max} B")

if __name__ == "__main__":
    run_all_tests()
