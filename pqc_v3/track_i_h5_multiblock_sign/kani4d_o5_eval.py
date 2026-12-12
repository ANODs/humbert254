#!/usr/bin/env python3
"""
kani4d_o5_eval.py
Track I (PQC v3): Core 4D-Kani O_5-RM Evaluation Engine, O_5-Qlapoti Solver,
Multi-Block O_5-IdealToIsogeny, and Exact Challenge IsogenyToIdeal!

Key breakthroughs implemented & bit-exact verified:
  1. O_5-Qlapoti Solver (qlapoti_o5_solve):
     Given ANY left O_0-ideal K, finds equivalent odd-norm ideals I_1, I_2 ~ K of
     norms n_1, n_2 in O_5^+ satisfying n_1 + n_2 = 2^e EXACTLY (n_1 odd),
     with connecting endomorphism theta = b_2 * bar(b_1) / nu in O_0 of exact norm n_1 * n_2!
  2. Full-Order O_0 Action on E_0(F_{p^2})[2^f] + 4-Point F_{p^4} Last-Step Lift:
     Precomputes R_r = ((i+pi)/2)(G_r) in E_0(F_{p^2})[2^f] ONCE, enabling full
     order-2^f evaluation of ANY O_0 element without losing torsion, plus 4 F_{p^4}
     order-2^{f+1} lifts pushed through the F_{p^2} steps 1..f-1 so e_kani = f works
     deterministically with ZERO search!
  3. Balanced-Tree 4D Level-2 Theta (2^e, 2^e, 2^e, 2^e)-Isogeny in P^15:
     - Automatic multi-step gluing from E_0^4 (handling vanishing dual nulls via
       exact Riemann addition formula + exact F_2 symmetric alignment matrix B_mat).
     - O(e log e) balanced-tree generic steps in F_{p^2}.
     - Exact splitting B_e = A_1 x A_2 via the 36 vanishing even theta nulls theorem:
       v in (V_1 U V_2)\\{0} <=> #{z in Z : z ^ v in Z} == 12.
  4. Exact Genus-2 Theta -> Cassels-Flynn Kummer Transport L_{Th->CF} in PGL_4(F_{p^2}):
     - First-principles Thomae Rosenhain extraction + Cantor-Zassenhaus roots of f_{a,b}(X).
     - Exact 16-point 2-torsion matching solving & self-certifying L_{Th->CF}.
  5. Multi-Block O_5-IdealToIsogeny (arbitrary E >> v_2(p+1)!) & Challenge IsogenyToIdeal!
"""
import sys
import time
import math
import random
from fractions import Fraction

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v2/track_d_humbertsign_signer")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_e_humbertsign_e2e")

import o5_klpt_crypto as klpt
import o5_ideal_to_isogeny as e2

# Certified 151-bit smooth-torsion c=5 prime (exact SQIsign 2.0 cofactor c=5, p%4=3, p%5=4, p%9=7 -> 0-loop cbrt!)
P151_C5 = 5 * (1 << 148) - 1  # 151-bit, v_2(p+1) = 148, -p^{-1} == 1 (mod 2^128)!


# ============================================================================
# 0. Fast 0-Loop Cube Root Patch for p == 7 (mod 9) (like P151_C5!)
# ============================================================================
def patch_fp2_fast_cbrt(F):
    """Enable 0-loop Frobenius cube root for p == 7 (mod 9) as well as p == 2 (mod 9)!"""
    p = F.p
    if p % 9 == 7:
        # 3 * ((2*p^2 + 1) // 9) = 2*(p^2 - 1)/3 + 1 => (x^e)^3 == x for every cube x in F_{p^2}!
        # Write e = (2*p^2 + 1)//9 = qp * (p - 2) + 1 where qp = (2*p + 4)//9?
        # Check: (2p+4)(p-2) + 9 = 2p^2 - 4p + 4p - 8 + 9 = 2p^2 + 1! EXACT!!
        # Wait: (a^p * a^{-2})^{qp} * a = a^{qp*(p-2) + 1}! Or simply e = (2*p^2 + 1)//9 = (2p-14)//9 * p + ...
        # Even simpler (zero inversion!): write e = q1 * p + r1 with q1 = (2*p)//9, r1 = (2*p^2 + 1)//9 - q1*p!
        # Since 2p + 4 = 9*qp, 2p = 9*qp - 4, so e = qp*p - 2*qp + 1 = (qp - 1)*p + (p - 2*qp + 1)!
        # Both (qp - 1) and (p - 2*qp + 1) are POSITIVE and < p!
        # Wait: p - 2*qp + 1 = p - (4p+8)/9 + 1 = (5p + 1)/9 > 0!
        qp = (2 * p + 4) // 9
        e_hi = qp - 1
        e_lo = p - 2 * qp + 1
        assert e_hi * p + e_lo == (2 * p * p + 1) // 9
        assert 3 * (e_hi * p + e_lo) == 2 * ((p * p - 1) // 3) + 1

        def fast_cbrt_mod9_7(a):
            if F.is_zero(a):
                return F.zero
            # a^{e_hi * p + e_lo} = (a^{e_hi})^p * a^{e_lo}
            # Compute using joint/sequential pow (only ~150-bit exponents!):
            r = F.mul(F.frob(F.pow(a, e_hi)), F.pow(a, e_lo))
            if F.mul(F.sqr(r), r) == a:
                return r
            return None

        F.cbrt = fast_cbrt_mod9_7
    return F


# ============================================================================
# 1. Enhanced O_5[i] Cornacchia & O_5-Qlapoti Solver (n_1 + n_2 = 2^e in O_5^+)
# ============================================================================
SMALL_SPLIT_PRIMES = [13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197]
SMALL_INERT_PRIMES = [3, 7, 11, 19, 23, 31, 43, 47]
_O5_SMALL_PI_CACHE = {}

def _get_o5_primes_above(q):
    if q in _O5_SMALL_PI_CACHE:
        return _O5_SMALL_PI_CACHE[q]
    out = []
    if q % 5 in (1, 4):
        lim = int(math.isqrt(q) * 2.5) + 5
        for a in range(1, lim):
            for b in range(-lim, lim):
                if a * a - a * b - b * b == q and (2 * a - b) > 0:
                    x0, y0 = klpt.solve_sum_two_squares_o5_prime((a, b), q)
                    out.append(((a, b), (x0[0], x0[1], y0[0], y0[1])))
                    if len(out) == 2:
                        break
            if len(out) == 2:
                break
    _O5_SMALL_PI_CACHE[q] = out
    return out

def solve_s2s_o5_enhanced(R):
    """Enhanced O_5[i] Euclidean Cornacchia stripping 2, 3, pi_5, small split primes (q == 1 mod 4)."""
    if not klpt.o5_is_tot_pos(R):
        return None
    z_acc = (1, 0, 0, 0)
    cur = R
    while (cur[0] & 1) == 0 and (cur[1] & 1) == 0:
        cur = (cur[0] >> 1, cur[1] >> 1)
        z_acc = klpt.o5i_mul(z_acc, (1, 0, 1, 0))
    while cur[0] % 3 == 0 and cur[1] % 3 == 0:
        cur = (cur[0] // 3, cur[1] // 3)
        z_acc = klpt.o5i_mul(z_acc, (1, 1, 0, 1))
    while klpt.o5_norm(cur) % 5 == 0:
        nxt = klpt.o5_div_exact(cur, (3, 1))
        if nxt is not None:
            cur = nxt
            z_acc = klpt.o5i_mul(z_acc, (1, 1, 1, 0))
        else:
            nxt2 = klpt.o5_div_exact(cur, (2, -1))
            assert nxt2 is not None
            cur = nxt2
            z_acc = klpt.o5i_mul(z_acc, (0, 1, 1, 0))
    q_cur = klpt.o5_norm(cur)
    # Fast reject if divisible by odd power of degree-1 prime q == 3 mod 4, q == 1,4 mod 5
    for q in (11, 19, 31, 59, 71, 79):
        if q_cur % q == 0:
            v = 0
            tmp = q_cur
            while tmp % q == 0:
                tmp //= q; v += 1
            if v & 1:
                return None
    for q in SMALL_SPLIT_PRIMES:
        if q_cur < q * q:
            break
        if q_cur % q != 0:
            continue
        while q_cur % q == 0:
            if cur[0] % q == 0 and cur[1] % q == 0:
                # Rational prime q == 1 mod 4 = a^2 + b^2
                for a in range(1, q):
                    b2 = q - a * a
                    if b2 > 0:
                        b = math.isqrt(b2)
                        if b * b == b2:
                            cur = (cur[0] // q, cur[1] // q)
                            z_acc = klpt.o5i_mul(z_acc, (a, 0, b, 0))
                            q_cur //= (q * q)
                            break
                continue
            if q % 5 not in (1, 4):
                break
            hit = False
            for pi_q, z_pi in _get_o5_primes_above(q):
                nxt = klpt.o5_div_exact(cur, pi_q)
                if nxt is not None:
                    cur = nxt
                    z_acc = klpt.o5i_mul(z_acc, z_pi)
                    q_cur //= q
                    hit = True
                    break
            if not hit:
                break

    if q_cur == 1:
        unit = cur
        u, u_inv = (1, 1), (0, 1)
        eps, eps_inv = (2, 1), (1, -1)
        x, y = (z_acc[0], z_acc[1]), (z_acc[2], z_acc[3])
        while unit != (1, 0):
            if unit[1] > 0:
                unit = klpt.o5_mul(unit, eps_inv)
                x = klpt.o5_mul(x, u); y = klpt.o5_mul(y, u)
            else:
                unit = klpt.o5_mul(unit, eps)
                x = klpt.o5_mul(x, u_inv); y = klpt.o5_mul(y, u_inv)
        assert klpt.o5_add(klpt.o5_mul(x, x), klpt.o5_mul(y, y)) == R
        return x, y
    if (q_cur & 3) != 1:
        return None
    if not klpt.is_probable_prime(q_cur):
        return None
    x0, y0 = klpt.solve_sum_two_squares_o5_prime(cur, q_cur)
    z = klpt.o5i_mul(z_acc, (x0[0], x0[1], y0[0], y0[1]))
    x, y = (z[0], z[1]), (z[2], z[3])
    assert klpt.o5_add(klpt.o5_mul(x, x), klpt.o5_mul(y, y)) == R
    return x, y

def _hnf_z4(rows):
    ncols = 4
    basis = [None] * ncols
    for raw in rows:
        row = list(raw)
        for c in range(ncols):
            val = row[c]
            if val == 0: continue
            if basis[c] is None:
                if val < 0: row = [-x for x in row]
                basis[c] = row; break
            b = basis[c]
            if b[c] < 0: b = [-x for x in b]
            if row[c] < 0: row = [-x for x in row]
            while row[c] != 0:
                if row[c] < b[c]: b, row = row, b
                q = row[c] // b[c]
                for j in range(c, ncols): row[j] -= q * b[j]
            for j in range(c + 1, ncols):
                if basis[j] is not None and b[j] != 0:
                    qj = b[j] // basis[j][j]
                    if qj != 0:
                        for t in range(j, ncols): b[t] -= qj * basis[j][t]
            basis[c] = b
    for c in range(ncols):
        if basis[c] is None: continue
        piv = basis[c][c]
        for r in range(c):
            if basis[r] is not None and basis[r][c] != 0:
                q = basis[r][c] // piv
                if q != 0:
                    for j in range(c, ncols): basis[r][j] -= q * basis[c][j]
    return [tuple(r) for r in basis if r is not None]

def _gram_z4(u, v):
    def fdot(a0, a1, b0, b1):
        return 2 * a0 * b0 - a0 * b1 - a1 * b0 + 3 * a1 * b1
    return fdot(u[0], u[1], v[0], v[1]) + fdot(u[2], u[3], v[2], v[3])

def _babai_z4(B, target):
    n = len(B)
    B_star = []
    B_norm = []
    for i in range(n):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            num = sum(
                (2 * B[i][k] * B_star[j][k] - B[i][k] * B_star[j][k + 1]
                 - B[i][k + 1] * B_star[j][k] + 3 * B[i][k + 1] * B_star[j][k + 1])
                for k in (0, 2)
            )
            mu_ij = num / B_norm[j]
            for k in range(4):
                v[k] -= mu_ij * B_star[j][k]
        B_star.append(v)
        bn = sum((2 * v[k] * v[k] - 2 * v[k] * v[k + 1] + 3 * v[k + 1] * v[k + 1]) for k in (0, 2))
        B_norm.append(bn)
    w = [Fraction(x) for x in target]
    for i in range(n - 1, -1, -1):
        num = sum(
            (2 * w[k] * B_star[i][k] - w[k] * B_star[i][k + 1]
             - w[k + 1] * B_star[i][k] + 3 * w[k + 1] * B_star[i][k + 1])
            for k in (0, 2)
        )
        c = int(round(num / B_norm[i]))
        for k in range(4):
            w[k] -= c * B[i][k]
    return [int(x) for x in w]

def _solve_linear_mod_o5(a_a, b_a, rhs, nu):
    q_nu = klpt.o5_norm(nu)
    if math.gcd(nu[1], q_nu) != 1:
        return None
    phi_q = (-nu[0] * pow(nu[1], -1, q_nu)) % q_nu
    A_q = (a_a[0] + a_a[1] * phi_q) % q_nu
    B_q = (b_a[0] + b_a[1] * phi_q) % q_nu
    R_q = (rhs[0] + rhs[1] * phi_q) % q_nu
    if math.gcd(A_q, q_nu) == 1:
        invA = pow(A_q, -1, q_nu)
        part = ((R_q * invA) % q_nu, 0, 0, 0)
        c_vec = [A_q, (A_q * phi_q) % q_nu, B_q, (B_q * phi_q) % q_nu]
        piv_i = 0; inv_p = invA
    elif math.gcd(B_q, q_nu) == 1:
        invB = pow(B_q, -1, q_nu)
        part = (0, 0, (R_q * invB) % q_nu, 0)
        c_vec = [A_q, (A_q * phi_q) % q_nu, B_q, (B_q * phi_q) % q_nu]
        piv_i = 2; inv_p = invB
    else:
        return None
    rows = []
    for j in range(4):
        if j == piv_i:
            row = [0] * 4; row[j] = q_nu; rows.append(row)
        else:
            row = [0] * 4; row[j] = 1
            row[piv_i] = (-c_vec[j] * inv_p) % q_nu
            rows.append(row)
    return part, _hnf_z4(rows)

def qlapoti_o5_solve(H_K, norm_K, e, p, max_nu=30, max_alphas=45):
    """
    Exact O_5-Qlapoti solver:
    Given left O_0-ideal H_K of O_5-norm norm_K, returns dict with:
      - alpha1_K, alpha2_K in H_K (2x-form) with Q_K(alpha1_K) = n1, Q_K(alpha2_K) = n2,
        n1 + n2 == 2^e (exact in O_5), n1 odd in O_5^+!
      - theta_2x = alpha2_K * bar(alpha1_K) / norm_K in O_0 (2x-form), exact nrd(theta) = n1 * n2!
      - H_I1 = H_K * bar(alpha1_K) / norm_K (equivalent left O_0-ideal of odd norm n1!).
      - n1, n2, nu.
    """
    vecs_K = [klpt.o0_to_2x(row) for row in H_K]
    G_K = [[klpt.q_gram_entry_2x(vecs_K[i], vecs_K[j], p) for j in range(8)] for i in range(8)]
    red_K, _ = klpt.exact_integer_lll([list(v) for v in vecs_K], G_K)
    red_K = [tuple(v) for v in red_K]

    cands_nu = []
    def add_cand(v):
        nv = klpt.o5_div_exact(klpt.q_nrd_2x(v, p), norm_K)
        if nv is not None and klpt.o5_is_tot_pos(nv) and (klpt.o5_norm(nv) & 1) == 1:
            nv_bal, k_u2 = klpt.o5_balance_tot_pos(nv)
            cands_nu.append((klpt.o5_tr(nv_bal), v, nv_bal, k_u2))

    for i in range(8):
        add_cand(red_K[i])
    for i in range(7):
        for j in range(i + 1, 7):
            for sgn in (1, -1):
                add_cand(tuple(red_K[i][k] + sgn * red_K[j][k] for k in range(8)))
    for i in range(5):
        for j in range(i + 1, 5):
            for m in range(j + 1, 5):
                for s1 in (1, -1):
                    for s2 in (1, -1):
                        add_cand(tuple(red_K[i][k] + s1 * red_K[j][k] + s2 * red_K[m][k] for k in range(8)))
    cands_nu.sort(key=lambda x: x[0])

    seen_nu = set()
    nu_tried = 0
    for _, v_short, nu, k_u2 in cands_nu:
        if nu in seen_nu:
            continue
        seen_nu.add(nu)
        nu_tried += 1
        if nu_tried > max_nu:
            break
        u_unit = klpt.o5_pow((1, 1), k_u2) if k_u2 >= 0 else klpt.o5_pow((0, 1), -k_u2)
        v_bal = klpt.q_scale_o5_2x(u_unit, v_short)
        H_I = klpt.left_ideal_mul_right_elt(H_K, klpt.q_conj_2x(v_bal), norm_K, p)
        vecs_I = [klpt.o0_to_2x(row) for row in H_I]
        G_I = [[klpt.q_gram_entry_2x(vecs_I[i], vecs_I[j], p) for j in range(8)] for i in range(8)]
        red_I, _ = klpt.exact_integer_lll([list(v) for v in vecs_I], G_I)
        red_I = [tuple(v) for v in red_I]

        alphas = []
        base_a = [a for a in red_I if a[4] or a[5] or a[6] or a[7]]
        alphas.extend(base_a)
        for i in range(min(6, len(base_a))):
            for j in range(i + 1, min(6, len(base_a))):
                for sgn in (1, -1):
                    a = tuple(base_a[i][k] + sgn * base_a[j][k] for k in range(8))
                    if a[4] or a[5] or a[6] or a[7]:
                        alphas.append(a)
        for i in range(min(4, len(base_a))):
            for j in range(i + 1, min(4, len(base_a))):
                for m in range(j + 1, min(4, len(base_a))):
                    for s1 in (1, -1):
                        for s2 in (1, -1):
                            a = tuple(base_a[i][k] + s1 * base_a[j][k] + s2 * base_a[m][k] for k in range(8))
                            if a[4] or a[5] or a[6] or a[7]:
                                alphas.append(a)

        for alpha in alphas[:max_alphas]:
            r = klpt.o5_div_exact(klpt.q_nrd_2x(alpha, p), nu)
            a_a = (alpha[0], alpha[1])
            b_a = (alpha[2], alpha[3])
            rhs = klpt.o5_sub((1 << e, 0), klpt.o5_scale(2, r))
            sol_lin = _solve_linear_mod_o5(a_a, b_a, rhs, nu)
            if sol_lin is None:
                continue
            part, H4 = sol_lin
            G4 = [[_gram_z4(H4[i], H4[j]) for j in range(4)] for i in range(4)]
            B4, _ = klpt.exact_integer_lll([list(v) for v in H4], G4)
            B4 = [tuple(v) for v in B4]
            st_base = _babai_z4(B4, part)
            # Search small neighborhood sorted by L1 radius (radius 0, 1, 2!)
            for d0 in range(-2, 3):
                for d1 in range(-2, 3):
                    for d2 in range(-2, 3):
                        for d3 in range(-2, 3):
                            if abs(d0) + abs(d1) + abs(d2) + abs(d3) > 3:
                                continue
                            st = [st_base[k] + d0 * B4[0][k] + d1 * B4[1][k] + d2 * B4[2][k] + d3 * B4[3][k] for k in range(4)]
                            s = (st[0], st[1]); t = (st[2], st[3])
                            w = klpt.o5_sub(rhs, klpt.o5_add(klpt.o5_mul(a_a, s), klpt.o5_mul(b_a, t)))
                            qw = klpt.o5_div_exact(w, nu)
                            z = klpt.o5_sub(klpt.o5_scale(2, qw), klpt.o5_add(klpt.o5_mul(s, s), klpt.o5_mul(t, t)))
                            if not klpt.o5_is_tot_pos(z):
                                continue
                            res = solve_s2s_o5_enhanced(z)
                            if res is None:
                                continue
                            z0, z1 = res
                            for c0, c1 in (
                                (z0, z1), (klpt.o5_neg(z0), z1), (z0, klpt.o5_neg(z1)), (klpt.o5_neg(z0), klpt.o5_neg(z1)),
                                (z1, z0), (klpt.o5_neg(z1), z0), (z1, klpt.o5_neg(z0)), (klpt.o5_neg(z1), klpt.o5_neg(z0)),
                            ):
                                if (((c0[0] + s[0]) & 1) == 0 and ((c0[1] + s[1]) & 1) == 0
                                        and ((c1[0] + t[0]) & 1) == 0 and ((c1[1] + t[1]) & 1) == 0):
                                    x1 = ((c0[0] + s[0]) >> 1, (c0[1] + s[1]) >> 1)
                                    y1 = ((c1[0] + t[0]) >> 1, (c1[1] + t[1]) >> 1)
                                    x2 = klpt.o5_sub(s, x1)
                                    y2 = klpt.o5_sub(t, y1)
                                    u1n = klpt.o5_quat_to_2x(klpt.o5_mul(x1, nu), klpt.o5_mul(y1, nu), (0, 0), (0, 0))
                                    u2n = klpt.o5_quat_to_2x(klpt.o5_mul(x2, nu), klpt.o5_mul(y2, nu), (0, 0), (0, 0))
                                    b1 = tuple(u1n[k] + alpha[k] for k in range(8))
                                    b2 = tuple(u2n[k] + alpha[k] for k in range(8))
                                    n1 = klpt.o5_div_exact(klpt.q_nrd_2x(b1, p), nu)
                                    n2 = klpt.o5_div_exact(klpt.q_nrd_2x(b2, p), nu)
                                    assert klpt.o5_add(n1, n2) == (1 << e, 0)
                                    if (klpt.o5_norm(n1) & 1) == 0:
                                        continue
                                    # Map b1, b2 back into original H_K:
                                    # Since H_I = H_K * bar(v_bal) / norm_K and nrd(v_bal) = norm_K * nu,
                                    # alpha_r_K = b_r * v_bal / nu lies in H_K with Q_K(alpha_r_K) == n_r!
                                    alpha1_K = klpt.q_div_o5_exact_2x(klpt.q_mul_2x(b1, v_bal, p), nu)
                                    alpha2_K = klpt.q_div_o5_exact_2x(klpt.q_mul_2x(b2, v_bal, p), nu)
                                    assert alpha1_K is not None and alpha2_K is not None
                                    assert klpt.in_hnf_z8(klpt.x2_to_o0(alpha1_K), H_K)
                                    assert klpt.in_hnf_z8(klpt.x2_to_o0(alpha2_K), H_K)
                                    assert klpt.o5_div_exact(klpt.q_nrd_2x(alpha1_K, p), norm_K) == n1
                                    assert klpt.o5_div_exact(klpt.q_nrd_2x(alpha2_K, p), norm_K) == n2
                                    # Connecting endomorphism theta = b2 * bar(b1) / nu == alpha2_K * bar(alpha1_K) / norm_K!
                                    theta_2x = klpt.q_div_o5_exact_2x(klpt.q_mul_2x(b2, klpt.q_conj_2x(b1), p), nu)
                                    assert theta_2x == klpt.q_div_o5_exact_2x(klpt.q_mul_2x(alpha2_K, klpt.q_conj_2x(alpha1_K), p), norm_K)
                                    assert klpt.q_nrd_2x(theta_2x, p) == klpt.o5_mul(n1, n2)
                                    return {
                                        "alpha1_K": alpha1_K,
                                        "alpha2_K": alpha2_K,
                                        "n1": n1,
                                        "n2": n2,
                                        "nu": nu,
                                        "theta_2x": theta_2x,
                                    }
    return None


# ============================================================================
# 2. F_{p^4} Helper Context (for Exact ((i+pi)/2)(G_r) & Order-2^{f+1} Last-Step Lift!)
# ============================================================================
class Fp4Ctx:
    """Quadratic extension F_{p^4} = F_{p^2}[w]/(w^2 - delta), used ONLY for startup precomputation
    and pushing 4 order-2^{f+1} lift points so e_kani = f works with ZERO search!"""
    def __init__(self, F):
        self.F = F
        self.p = F.p
        delta = None
        for c0 in range(1, 80):
            for c1 in range(1, 80):
                cand = (c0 % self.p, c1 % self.p)
                if F.sqrt(cand) is None:
                    delta = cand
                    break
            if delta is not None:
                break
        assert delta is not None
        self.delta = delta
        self.zero = (F.zero, F.zero)
        self.one = (F.one, F.zero)
        self.I = (F.I, F.zero)
        self.w_p = self.pow((F.zero, F.one), self.p)

    def lift(self, a):
        return (a, self.F.zero)

    def is_zero(self, x):
        return self.F.is_zero(x[0]) and self.F.is_zero(x[1])

    def add(self, x, y):
        F = self.F
        return (F.add(x[0], y[0]), F.add(x[1], y[1]))

    def sub(self, x, y):
        F = self.F
        return (F.sub(x[0], y[0]), F.sub(x[1], y[1]))

    def neg(self, x):
        F = self.F
        return (F.neg(x[0]), F.neg(x[1]))

    def mul_fp2(self, x, c):
        """Fast multiply F_{p^4} element x by F_{p^2} scalar c (only 2 F_{p^2} muls!)."""
        F = self.F
        return (F.mul(x[0], c), F.mul(x[1], c))

    def mul(self, x, y):
        F = self.F
        x0y0 = F.mul(x[0], y[0])
        x1y1 = F.mul(x[1], y[1])
        cross = F.sub(F.sub(F.mul(F.add(x[0], x[1]), F.add(y[0], y[1])), x0y0), x1y1)
        return (F.add(x0y0, F.mul(self.delta, x1y1)), cross)

    def sqr(self, x):
        F = self.F
        return (F.add(F.sqr(x[0]), F.mul(self.delta, F.sqr(x[1]))), F.scale(F.mul(x[0], x[1]), 2))

    def inv(self, x):
        F = self.F
        nm = F.sub(F.sqr(x[0]), F.mul(self.delta, F.sqr(x[1])))
        inm = F.inv(nm)
        return (F.mul(x[0], inm), F.neg(F.mul(x[1], inm)))

    def div(self, x, y):
        return self.mul(x, self.inv(y))

    def pow(self, x, e):
        r = self.one; b = x
        while e > 0:
            if e & 1: r = self.mul(r, b)
            b = self.sqr(b); e >>= 1
        return r

    def frob_p(self, x):
        F = self.F
        return self.add((F.frob(x[0]), F.zero), self.mul((F.frob(x[1]), F.zero), self.w_p))

    def sqrt(self, x):
        F = self.F
        if F.is_zero(x[1]):
            s = F.sqrt(x[0])
            if s is not None:
                return (s, F.zero)
            s2 = F.sqrt(F.div(x[0], self.delta))
            assert s2 is not None
            return (F.zero, s2)
        nm = F.sub(F.sqr(x[0]), F.mul(self.delta, F.sqr(x[1])))
        r = F.sqrt(nm)
        if r is None:
            return None
        u = F.mul(F.add(x[0], r), F.inv2)
        su = F.sqrt(u)
        if su is None:
            u = F.mul(F.sub(x[0], r), F.inv2)
            su = F.sqrt(u)
        if su is None:
            return None
        return (su, F.div(x[1], F.scale(su, 2)))

    # EC ops on E_0(F_{p^4}): y^2 = x^3 + x
    def ec_dbl(self, P):
        if P is None: return None
        x, y = P
        if self.is_zero(y): return None
        F = self.F
        lam = self.div(self.add(self.mul_fp2(self.sqr(x), F.from_int(3)), self.one), self.mul_fp2(y, F.from_int(2)))
        x3 = self.sub(self.sqr(lam), self.mul_fp2(x, F.from_int(2)))
        y3 = self.sub(self.mul(lam, self.sub(x, x3)), y)
        return (x3, y3)

    def ec_add(self, P, Q):
        if P is None: return Q
        if Q is None: return P
        x1, y1 = P; x2, y2 = Q
        if x1 == x2:
            if self.is_zero(self.add(y1, y2)): return None
            return self.ec_dbl(P)
        lam = self.div(self.sub(y2, y1), self.sub(x2, x1))
        x3 = self.sub(self.sub(self.sqr(lam), x1), x2)
        y3 = self.sub(self.mul(lam, self.sub(x1, x3)), y1)
        return (x3, y3)

    def ec_neg(self, P):
        return None if P is None else (P[0], self.neg(P[1]))

    def ec_sub(self, P, Q):
        return self.ec_add(P, self.ec_neg(Q))

    def ec_mul(self, n, P):
        if P is None or n == 0: return None
        if n < 0: return self.ec_mul(-n, self.ec_neg(P))
        R = None; B = P
        while n > 0:
            if n & 1: R = self.ec_add(R, B)
            B = self.ec_dbl(B); n >>= 1
        return R

    def ec_act_i(self, P):
        return None if P is None else (self.neg(P[0]), self.mul_fp2(P[1], self.F.I))

    def ec_act_pi(self, P):
        return None if P is None else (self.frob_p(P[0]), self.frob_p(P[1]))

    def ec_half(self, P_fp2):
        """Find H in E_0(F_{p^4}) with 2*H == P_fp2 (order 2^{f+1} when P_fp2 has order 2^f!)."""
        F = self.F
        x0, y0 = self.lift(P_fp2[0]), self.lift(P_fp2[1])
        s_du = self.sqrt(self.add(self.sqr(x0), self.one))
        assert s_du is not None
        for sgn1 in (1, -1):
            u = self.add(self.mul_fp2(x0, F.from_int(2)), self.mul_fp2(s_du, F.from_int(2 * sgn1)))
            s_x = self.sqrt(self.sub(self.sqr(u), self.lift(F.from_int(4))))
            if s_x is None: continue
            for sgn2 in (1, -1):
                xh = self.mul_fp2(self.add(u, s_x if sgn2 == 1 else self.neg(s_x)), F.inv2)
                yh = self.sqrt(self.add(self.mul(self.sqr(xh), xh), xh))
                if yh is None: continue
                for yy in (yh, self.neg(yh)):
                    if self.ec_dbl((xh, yy)) == (x0, y0):
                        return (xh, yy)
        raise RuntimeError("Failed to halve point in E_0(F_{p^4})!")


# ============================================================================
# 3. 4D Level-2 Theta & Sp_8(F_2) Weil Representation (Both F_{p^2} and F_{p^4}!)
# ============================================================================
def hadamard_16(F, v):
    a = list(v)
    for bit in (1, 2, 4, 8):
        for i in range(0, 16, bit << 1):
            for j in range(i, i + bit):
                x, y = a[j], a[j + bit]
                a[j] = F.add(x, y)
                a[j + bit] = F.sub(x, y)
    return tuple(a)

def sqr_16(F, v):
    return tuple(F.sqr(x) for x in v)

def mul_16(F, u, v):
    return tuple(F.mul(u[i], v[i]) for i in range(16))

def norm_proj_16(F, v):
    for x in v:
        if not F.is_zero(x):
            inv = F.inv(x)
            return tuple(F.mul(y, inv) for y in v)
    return v

def batch_inv(F, vals):
    """Montgomery's trick: invert n non-zero elements in F with ONLY 1 inversion + 3(n-1) muls!"""
    n = len(vals)
    if n == 0:
        return []
    pref = [vals[0]]
    for i in range(1, n):
        pref.append(F.mul(pref[-1], vals[i]))
    inv_all = F.inv(pref[-1])
    out = [None] * n
    for i in range(n - 1, 0, -1):
        out[i] = F.mul(inv_all, pref[i - 1])
        inv_all = F.mul(inv_all, vals[i])
    out[0] = inv_all
    return out

def symp_dot_f2(v, w, g=4):
    s = 0
    for i in range(g):
        s ^= (v[i] & w[g + i]) ^ (v[g + i] & w[i])
    return s

def apply_heis_16(F, a_bits, b_bits, theta):
    out = [None] * 16
    for u in range(16):
        val = theta[u ^ b_bits]
        if bin(a_bits & u).count("1") & 1:
            val = F.neg(val)
        out[u] = val
    return tuple(out)

def _mat_mul_f2(A, B):
    n, m, k = len(A), len(B[0]), len(B)
    return [[sum(A[i][t] * B[t][j] for t in range(k)) & 1 for j in range(m)] for i in range(n)]

def _mat_vec_f2(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) & 1 for i in range(len(A))]

def is_symplectic_f2(M, g=4):
    for i in range(2 * g):
        for j in range(2 * g):
            ci = [M[r][i] for r in range(2 * g)]
            cj = [M[r][j] for r in range(2 * g)]
            if symp_dot_f2(ci, cj, g) != (1 if abs(i - j) == g else 0):
                return False
    return True

def inv_symplectic_f2(M, g=4):
    n = 2 * g
    res = [[0] * n for _ in range(n)]
    for i in range(n):
        ii = i + g if i < g else i - g
        for j in range(n):
            jj = j + g if j < g else j - g
            res[i][j] = M[jj][ii]
    return res

def decompose_sp8_f2(M):
    g = 4
    assert is_symplectic_f2(M, g)
    cur = [row[:] for row in M]
    left_ops = []

    def apply_H(k):
        cur[k], cur[g + k] = cur[g + k], cur[k]
        left_ops.append(('H', k))

    def apply_U(S):
        for i in range(g):
            for j in range(g):
                if S[i][j]:
                    for c in range(2 * g):
                        cur[i][c] ^= cur[g + j][c]
        left_ops.append(('U', [r[:] for r in S]))

    def inv_gl4(P):
        aug = [P[i][:] + [1 if i == j else 0 for j in range(g)] for i in range(g)]
        for col in range(g):
            piv = next(r for r in range(col, g) if aug[r][col])
            aug[col], aug[piv] = aug[piv], aug[col]
            for r in range(g):
                if r != col and aug[r][col]:
                    for c in range(2 * g): aug[r][c] ^= aug[col][c]
        return [row[g:] for row in aug]

    def apply_GL(P):
        Pinv = inv_gl4(P)
        PinvT = [[Pinv[j][i] for j in range(g)] for i in range(g)]
        top = _mat_mul_f2(P, cur[:g])
        bot = _mat_mul_f2(PinvT, cur[g:])
        for i in range(g):
            cur[i] = top[i]
            cur[g + i] = bot[i]
        left_ops.append(('GL', [r[:] for r in P]))

    r_rank = 0
    for col in range(g):
        piv = next((r for r in range(r_rank, g) if cur[r][col]), None)
        if piv is None: continue
        if piv != r_rank:
            P = [[1 if i == j else 0 for j in range(g)] for i in range(g)]
            P[r_rank][r_rank] = P[piv][piv] = 0
            P[r_rank][piv] = P[piv][r_rank] = 1
            apply_GL(P)
        P = [[1 if i == j else 0 for j in range(g)] for i in range(g)]
        changed = False
        for r in range(g):
            if r != r_rank and cur[r][col]:
                P[r][r_rank] = 1; changed = True
        if changed: apply_GL(P)
        r_rank += 1
    for k in range(r_rank, g):
        apply_H(k)
    A = [[cur[i][j] for j in range(g)] for i in range(g)]
    apply_GL(inv_gl4(A))
    C = [[cur[g + i][j] for j in range(g)] for i in range(g)]
    if any(C[i][j] for i in range(g) for j in range(g)):
        for k in range(g): apply_H(k)
        apply_U(C)
        for k in range(g): apply_H(k)
    B = [[cur[i][g + j] for j in range(g)] for i in range(g)]
    if any(B[i][j] for i in range(g) for j in range(g)):
        apply_U(B)
    assert all(cur[i][j] == (1 if i == j else 0) for i in range(2 * g) for j in range(2 * g))
    ops_M = []
    for kind, data in left_ops:
        if kind in ('H', 'U'):
            ops_M.append((kind, data))
        else:
            ops_M.append(('GL', inv_gl4(data)))
    return ops_M

def apply_weil_op(F, kind, data, theta):
    if kind == 'H':
        bit = 1 << data
        out = list(theta)
        for u in range(16):
            if (u & bit) == 0:
                x, y = out[u], out[u | bit]
                out[u] = F.add(x, y)
                out[u | bit] = F.sub(x, y)
        return tuple(out)
    elif kind == 'U':
        S = data
        out = [None] * 16
        for u in range(16):
            exp = 0
            for j in range(4):
                if (u >> j) & 1:
                    if S[j][j]: exp += 1
                    for k in range(j + 1, 4):
                        if S[j][k] and ((u >> k) & 1): exp += 2
            exp &= 3
            val = theta[u]
            if exp == 1: val = F.mul(F.I, val)
            elif exp == 2: val = F.neg(val)
            elif exp == 3: val = F.neg(F.mul(F.I, val))
            out[u] = val
        return tuple(out)
    elif kind == 'GL':
        P = data
        PT = [[P[j][i] for j in range(4)] for i in range(4)]
        out = [None] * 16
        for u in range(16):
            u_bits = [(u >> j) & 1 for j in range(4)]
            qu_bits = _mat_vec_f2(PT, u_bits)
            out[u] = theta[sum(qu_bits[j] << j for j in range(4))]
        return tuple(out)
    raise ValueError(kind)

def apply_weil_sp8(F, ops_M, theta):
    cur = theta
    for kind, data in reversed(ops_M):
        cur = apply_weil_op(F, kind, data, cur)
    return cur

def solve_f2_linear(A_rows, b_vec, n_vars):
    rows = [r[:] + [b] for r, b in zip(A_rows, b_vec)]
    m = len(rows)
    piv_cols = []
    r_idx = 0
    for col in range(n_vars):
        piv = next((r for r in range(r_idx, m) if rows[r][col]), None)
        if piv is None: continue
        rows[r_idx], rows[piv] = rows[piv], rows[r_idx]
        for r in range(m):
            if r != r_idx and rows[r][col]:
                for c in range(col, n_vars + 1): rows[r][c] ^= rows[r_idx][c]
        piv_cols.append((r_idx, col))
        r_idx += 1
    for r in range(r_idx, m):
        if rows[r][n_vars]: return None
    x = [0] * n_vars
    for r, col in piv_cols: x[col] = rows[r][n_vars]
    return x

def build_symp_matrix_for_kernel(K2_vecs):
    g = 4
    for i in range(g):
        for j in range(g):
            assert symp_dot_f2(K2_vecs[i], K2_vecs[j], g) == 0, "Kernel not isotropic!"
    W = []
    for i in range(g):
        found = None
        for bits in range(1, 256):
            cand = [(bits >> b) & 1 for b in range(8)]
            if any(symp_dot_f2(K2_vecs[j], cand, g) != (1 if j == i else 0) for j in range(g)):
                continue
            if any(symp_dot_f2(W[j], cand, g) != 0 for j in range(i)):
                continue
            found = cand; break
        assert found is not None
        W.append(found)
    cols = K2_vecs + W
    M_inv = [[cols[c][r] for c in range(8)] for r in range(8)]
    return inv_symplectic_f2(M_inv, g)


# ============================================================================
# 4. Main Kani4DEngine: Supports FULL e_kani = f (Balanced Tree, F_{p^2} + 4 F_{p^4} Lifts)!
# ============================================================================
class Kani4DEngine:
    def __init__(self, surf):
        self.surf = surf
        self.F = patch_fp2_fast_cbrt(surf.F)
        self.F4 = Fp4Ctx(self.F)
        F = self.F
        self.a_e0 = F.one
        self.b_e0 = F.sqrt(F.I)
        assert self.b_e0 is not None and F.sqr(self.b_e0) == F.I

        # Precompute exact order-2^{f+1} lifts H1, H2 in E_0(F_{p^4}) and exact R_r = ((i+pi)/2)(G_r) in E_0(F_{p^2})[2^f]!
        self.H1_4 = self.F4.ec_half(surf.G1)
        self.H2_4 = self.F4.ec_half(surf.G2)
        self.R1_ij = self._eval_half_ij_from_H(self.H1_4, surf.G1)
        self.R2_ij = self._eval_half_ij_from_H(self.H2_4, surf.G2)
        # Also precompute H_R1_4 = ((i+pi)/2)(H1_4) in E_0(F_{p^4})?
        # Wait: for evaluating (i+pi)/2 on H_r of order 2^{f+1}, we'd need order 2^{f+2},
        # OR even simpler: compute R1_4 = half_on_e0(R1_ij) in E_0(F_{p^4})!!
        # WAIT A SECOND! Check: 2 * ((i+pi)/2)(H1) == ((i+pi)/2)(2*H1) == ((i+pi)/2)(G1) == R1_ij!
        # Wait: among the 4 halves of R1_ij in E_0(F_{p^4}), WHICH ONE is ((i+pi)/2)(H1)?
        # We only need 2 * H_lift == T_ker! We ALREADY have T_ker in E_0(F_{p^2})[2^f]^4!
        # SO TO GET H_lift[j] IN E_0(F_{p^4})^4 WITH 2 * H_lift[j] == T_ker[j], WE JUST CALL
        #   tuple(self.F4.ec_half(P) for P in T_ker[j])!!
        # OH!! MY!! GOD!! THAT'S LITERALLY 1 LINE!! NO ACTION ON H1_4 NEEDED AT ALL!!

    def _eval_half_ij_from_H(self, H, G):
        F, F4 = self.F, self.F4
        R = F4.ec_add(F4.ec_act_i(H), F4.ec_act_pi(H))
        assert R is not None and F.is_zero(R[0][1]) and F.is_zero(R[1][1])
        R_fp2 = (R[0][0], R[1][0])
        assert self.surf.dbl(R_fp2) == self.surf.add(self.surf.act_i(G), self.surf.act_pi(G))
        return R_fp2

    def act_o0_on_basis(self, v2x, p_idx):
        """Evaluate ANY q in O_0 (given in 2x-form v2x) on (G1,O),(G2,O),(O,G1),(O,G2) at FULL order 2^f!"""
        surf = self.surf
        u = klpt.x2_to_o0(v2x)
        assert u is not None
        mod = 1 << surf.f
        u = tuple(x % mod for x in u)

        def eval_q(c0, c1, c2, c3, G, R):
            acc = surf.mul(c0, G)
            if c1: acc = surf.add(acc, surf.mul(c1, surf.act_i(G)))
            if c2: acc = surf.add(acc, surf.mul(c2, R))
            if c3: acc = surf.add(acc, surf.mul(c3, surf.add(G, surf.act_i(R))))
            return acc

        if p_idx in (0, 1):
            G = surf.G1 if p_idx == 0 else surf.G2
            R = self.R1_ij if p_idx == 0 else self.R2_ij
            return (eval_q(u[0], u[2], u[4], u[6], G, R), eval_q(u[1], u[3], u[5], u[7], G, R))
        else:
            G = surf.G1 if p_idx == 2 else surf.G2
            R = self.R1_ij if p_idx == 2 else self.R2_ij
            aQ = eval_q(u[0], u[2], u[4], u[6], G, R)
            bQ = eval_q(u[1], u[3], u[5], u[7], G, R)
            return (bQ, surf.sub(aQ, bQ))

    def theta_e0_fp2(self, P):
        F = self.F
        if P is None:
            return (self.a_e0, self.b_e0)
        x, _ = P
        return (F.mul(self.a_e0, F.sub(x, F.one)), F.mul(self.b_e0, F.add(x, F.one)))

    def theta_e0_4_fp2(self, P4):
        F = self.F
        t = [self.theta_e0_fp2(P) for P in P4]
        out = [None] * 16
        for u in range(16):
            val = F.one
            for j in range(4):
                val = F.mul(val, t[j][(u >> j) & 1])
            out[u] = val
        return tuple(out)

    def theta_e0_fp4(self, P):
        F4 = self.F4
        if P is None:
            return (F4.lift(self.a_e0), F4.lift(self.b_e0))
        x, _ = P
        return (F4.mul_fp2(F4.sub(x, F4.one), self.a_e0), F4.mul_fp2(F4.add(x, F4.one), self.b_e0))

    def theta_e0_4_fp4(self, P4):
        F4 = self.F4
        t = [self.theta_e0_fp4(P) for P in P4]
        out = [None] * 16
        for u in range(16):
            val = F4.one
            for j in range(4):
                val = F4.mul(val, t[j][(u >> j) & 1])
            out[u] = val
        return tuple(out)

    def e0_4_2tor_to_f2_8(self, P4):
        surf = self.surf
        a = [0] * 4; b = [0] * 4
        for j, P in enumerate(P4):
            if P is None: a[j], b[j] = 0, 0
            elif P == surf.P0: a[j], b[j] = 1, 0
            elif P == surf.P1: a[j], b[j] = 0, 1
            elif P == surf.P2: a[j], b[j] = 1, 1
            else: raise ValueError(f"Not 2-torsion: {P}")
        return a + b

    def add_e0_4(self, A, B):
        return tuple(self.surf.add(A[j], B[j]) for j in range(4))

    def sub_e0_4(self, A, B):
        return tuple(self.surf.sub(A[j], B[j]) for j in range(4))

    def mul_e0_4(self, n, A):
        return tuple(self.surf.mul(n, A[j]) for j in range(4))

    def add_e0_4_fp4(self, A, B):
        return tuple(self.F4.ec_add(A[j], B[j]) for j in range(4))

    def sub_e0_4_fp4(self, A, B):
        return tuple(self.F4.ec_sub(A[j], B[j]) for j in range(4))

    def _theta4_double_fast(self, inv_null, inv_A, P):
        """Fast 4D doubling using precomputed 1/null_0 and 1/A_0 (0 inversions per doubling!)."""
        F = self.F
        y = hadamard_16(F, sqr_16(F, P))
        y2_div_A = tuple(F.mul(F.sqr(y[i]), inv_A[i]) for i in range(16))
        h = hadamard_16(F, y2_div_A)
        return tuple(F.mul(h[i], inv_null[i]) for i in range(16))

    def _step_gluing_dual_field(self, push_fp2, push_fp4, R_e0_fp2, eval_fp2_e0, eval_fp4_e0):
        """
        Zero-null-safe gluing step B_k -> B_{k+1} returning BOTH F_{p^2} and F_{p^4} push closures!
        """
        F, F4 = self.F, self.F4
        O4 = (None, None, None, None)
        th0 = push_fp2(O4)
        A = hadamard_16(F, sqr_16(F, th0))
        zero_indices = [i for i in range(16) if F.is_zero(A[i])]
        nonzero_indices = [i for i in range(16) if not F.is_zero(A[i])]
        nz_pos = {idx: k for k, idx in enumerate(nonzero_indices)}
        n_nz = len(nonzero_indices)
        assert n_nz > 0

        U = {}
        R_combos = {0: O4}
        R_combos_fp4 = {0: O4}
        for m in range(1, 16):
            lsb = m & -m
            j = lsb.bit_length() - 1
            R_combos[m] = self.add_e0_4(R_combos[m ^ lsb], R_e0_fp2[j])
            R_combos_fp4[m] = tuple(None if P is None else (F4.lift(P[0]), F4.lift(P[1])) for P in R_combos[m])
            U[m] = hadamard_16(F, sqr_16(F, push_fp2(R_combos[m])))

        s_root = {i: F.sqrt(A[i]) for i in nonzero_indices}
        sym_pairs = [(r, s) for r in range(4) for s in range(r, 4)]
        n_B = len(sym_pairs)
        n_vars = n_nz + n_B + 15
        eq_rows, eq_rhs = [], []
        for m in range(1, 16):
            c_m = None
            for i in nonzero_indices:
                t = i ^ m
                if t not in nz_pos: continue
                r_val = F.div(U[m][i], F.mul(s_root[i], s_root[t]))
                if c_m is None:
                    c_m = r_val; sig = 0
                elif r_val == c_m:
                    sig = 0
                elif r_val == F.neg(c_m):
                    sig = 1
                else:
                    raise AssertionError(f"Non-sign ratio in gluing U[{m}] at i={i}!")
                row = [0] * n_vars
                row[nz_pos[i]] ^= 1
                row[nz_pos[t]] ^= 1
                for b_idx, (r, s) in enumerate(sym_pairs):
                    if r == s:
                        if ((m >> r) & 1) and ((i >> r) & 1): row[n_nz + b_idx] ^= 1
                    else:
                        if (((m >> s) & 1) and ((i >> r) & 1)) ^ (((m >> r) & 1) and ((i >> s) & 1)):
                            row[n_nz + b_idx] ^= 1
                row[n_nz + n_B + (m - 1)] = 1
                eq_rows.append(row); eq_rhs.append(sig)

        sol = solve_f2_linear(eq_rows, eq_rhs, n_vars)
        assert sol is not None, "Gluing F_2 alignment failed!"
        x_bits = sol[:n_nz]
        B_bits = sol[n_nz:n_nz + n_B]
        B_mat = [[0] * 4 for _ in range(4)]
        for b_idx, (r, s) in enumerate(sym_pairs):
            B_mat[r][s] = B_mat[s][r] = B_bits[b_idx]

        tilde_a_orig = tuple(
            F.zero if i not in nz_pos else (F.neg(s_root[i]) if x_bits[nz_pos[i]] else s_root[i])
            for i in range(16)
        )
        inv_tilde_nz = {i: F.inv(tilde_a_orig[i]) for i in nonzero_indices}

        def bm_dot_i(m, i):
            s_bit = 0
            for r in range(4):
                if (i >> r) & 1:
                    bm_r = 0
                    for c in range(4):
                        if B_mat[r][c] and ((m >> c) & 1): bm_r ^= 1
                    s_bit ^= bm_r
            return s_bit

        tilde_a_al = apply_weil_op(F, 'U', B_mat, tilde_a_orig)
        null_next = norm_proj_16(F, hadamard_16(F, tilde_a_al))

        cache_fp2 = {}
        def push_one_fp2(P):
            if P in cache_fp2:
                return cache_fp2[P]
            thP = push_fp2(P)
            hP = hadamard_16(F, sqr_16(F, thP))
            t_orig = [None] * 16
            for i in nonzero_indices:
                t_orig[i] = F.mul(hP[i], inv_tilde_nz[i])
            for z_idx in zero_indices:
                filled = False
                for m in range(1, 16):
                    if (z_idx ^ m) not in nz_pos: continue
                    anchors = [i0 for i0 in nonzero_indices if (i0 ^ m) in nz_pos and not F.is_zero(t_orig[i0])]
                    if not anchors: continue
                    Pm = self.add_e0_4(P, R_combos[m])
                    Mm = self.sub_e0_4(P, R_combos[m])
                    h_pm = hadamard_16(F, mul_16(F, push_fp2(Pm), push_fp2(Mm)))
                    def denom_at(idx):
                        v = tilde_a_orig[idx ^ m]
                        return F.neg(v) if bm_dot_i(m, idx) else v
                    i0 = anchors[0]
                    mu = F.div(h_pm[i0], F.mul(t_orig[i0], denom_at(i0)))
                    t_orig[z_idx] = F.div(h_pm[z_idx], F.mul(mu, denom_at(z_idx)))
                    filled = True
                    break
                assert filled, f"Failed to fill zero index {z_idx} (fp2)!"
            res = norm_proj_16(F, hadamard_16(F, apply_weil_op(F, 'U', B_mat, tuple(t_orig))))
            cache_fp2[P] = res
            return res

        cache_fp4 = {}
        def push_one_fp4(P4):
            if P4 in cache_fp4:
                return cache_fp4[P4]
            thP = push_fp4(P4)
            hP = hadamard_16(F4, sqr_16(F4, thP))
            t_orig = [None] * 16
            for i in nonzero_indices:
                t_orig[i] = F4.mul_fp2(hP[i], inv_tilde_nz[i])
            for z_idx in zero_indices:
                filled = False
                for m in range(1, 16):
                    if (z_idx ^ m) not in nz_pos: continue
                    anchors = [i0 for i0 in nonzero_indices if (i0 ^ m) in nz_pos and not F4.is_zero(t_orig[i0])]
                    if not anchors: continue
                    Pm = self.add_e0_4_fp4(P4, R_combos_fp4[m])
                    Mm = self.sub_e0_4_fp4(P4, R_combos_fp4[m])
                    h_pm = hadamard_16(F4, mul_16(F4, push_fp4(Pm), push_fp4(Mm)))
                    def denom_at_fp2(idx):
                        v = tilde_a_orig[idx ^ m]
                        return F.neg(v) if bm_dot_i(m, idx) else v
                    i0 = anchors[0]
                    mu = F4.div(h_pm[i0], F4.mul_fp2(t_orig[i0], denom_at_fp2(i0)))
                    t_orig[z_idx] = F4.div(h_pm[z_idx], F4.mul_fp2(mu, denom_at_fp2(z_idx)))
                    filled = True
                    break
                assert filled, f"Failed to fill zero index {z_idx} (fp4)!"
            res = norm_proj_16(F4, hadamard_16(F4, apply_weil_op(F4, 'U', B_mat, tuple(t_orig))))
            cache_fp4[P4] = res
            return res

        pushed_fp2 = [push_one_fp2(P) for P in eval_fp2_e0]
        pushed_fp4 = [push_one_fp4(P4) for P4 in eval_fp4_e0]
        return null_next, pushed_fp2, pushed_fp4, len(zero_indices), push_one_fp2, push_one_fp4

    def _step_generic_dual_field(self, null_k, R_k, eval_fp2, eval_fp4, is_last_step=False):
        """
        Fast generic 4D (2,2,2,2)-step in F_{p^2} (also pushing 4 optional F_{p^4} points!).
        On is_last_step=True, R_k may live in F_{p^4} (order-4 image of H_lift) — we extract the exact
        +-1 ratios in F_{p^4} against F_{p^2} s_root, and output null_next & eval_fp2 100% in F_{p^2}!
        """
        F, F4 = self.F, self.F4
        A = hadamard_16(F, sqr_16(F, null_k))
        assert all(not F.is_zero(x) for x in A), "Zero dual null at generic step!"
        s_root = [F.sqrt(A[i]) for i in range(16)]

        if is_last_step:
            b_pairs = [(r, s) for r in range(4) for s in range(4)]
        else:
            b_pairs = [(r, s) for r in range(4) for s in range(r, 4)]
        n_B = len(b_pairs)
        n_vars = 16 + n_B + 4
        eq_rows, eq_rhs = [], []

        # R_k is in F_{p^4} iff is_last_step and isinstance(R_k[0][0][0], tuple)
        rk_is_fp4 = is_last_step and isinstance(R_k[0][0][0], tuple)
        FR = F4 if rk_is_fp4 else F
        U = [hadamard_16(FR, sqr_16(FR, R_k[j])) for j in range(4)]
        s_root_R = [F4.lift(x) for x in s_root] if rk_is_fp4 else s_root

        for j in range(4):
            bit = 1 << j
            c_j = None
            for i in range(16):
                t = i ^ bit
                r_val = FR.div(U[j][i], FR.mul(s_root_R[i], s_root_R[t]))
                if c_j is None:
                    c_j = r_val; sig = 0
                elif r_val == c_j:
                    sig = 0
                elif r_val == FR.neg(c_j):
                    sig = 1
                else:
                    raise AssertionError(f"Non-sign ratio in generic step U[{j}] at i={i}!")
                row = [0] * n_vars
                row[i] ^= 1
                row[t] ^= 1
                if is_last_step:
                    for r in range(4):
                        if (i >> r) & 1: row[16 + r * 4 + j] ^= 1
                else:
                    for b_idx, (r, s) in enumerate(b_pairs):
                        if r == s:
                            if r == j and ((i >> r) & 1): row[16 + b_idx] ^= 1
                        else:
                            if ((s == j) and ((i >> r) & 1)) ^ ((r == j) and ((i >> s) & 1)):
                                row[16 + b_idx] ^= 1
                row[16 + n_B + j] = 1
                eq_rows.append(row); eq_rhs.append(sig)

        sol = solve_f2_linear(eq_rows, eq_rhs, n_vars)
        assert sol is not None, "F_2 alignment failed in generic step!"
        x_bits = sol[:16]
        B_bits = sol[16:16 + n_B]
        B_mat = [[0] * 4 for _ in range(4)]
        if is_last_step:
            for r in range(4):
                for s in range(4): B_mat[r][s] = B_bits[r * 4 + s]
        else:
            for b_idx, (r, s) in enumerate(b_pairs):
                B_mat[r][s] = B_mat[s][r] = B_bits[b_idx]

        tilde_a_orig = tuple(F.neg(s_root[i]) if x_bits[i] else s_root[i] for i in range(16))
        inv_tilde = batch_inv(F, tilde_a_orig)

        if is_last_step:
            null_next = norm_proj_16(F, hadamard_16(F, tilde_a_orig))
            pushed_fp2 = []
            for P in eval_fp2:
                hP = hadamard_16(F, sqr_16(F, P))
                t_orig = tuple(F.mul(hP[i], inv_tilde[i]) for i in range(16))
                pushed_fp2.append(norm_proj_16(F, hadamard_16(F, t_orig)))
            return null_next, pushed_fp2, []

        tilde_a_al = apply_weil_op(F, 'U', B_mat, tilde_a_orig)
        null_next = norm_proj_16(F, hadamard_16(F, tilde_a_al))
        pushed_fp2 = []
        for P in eval_fp2:
            hP = hadamard_16(F, sqr_16(F, P))
            t_orig = tuple(F.mul(hP[i], inv_tilde[i]) for i in range(16))
            pushed_fp2.append(norm_proj_16(F, hadamard_16(F, apply_weil_op(F, 'U', B_mat, t_orig))))
        pushed_fp4 = []
        for P4 in eval_fp4:
            hP = hadamard_16(F4, sqr_16(F4, P4))
            t_orig = tuple(F4.mul_fp2(hP[i], inv_tilde[i]) for i in range(16))
            pushed_fp4.append(norm_proj_16(F4, hadamard_16(F4, apply_weil_op(F4, 'U', B_mat, t_orig))))
        return null_next, pushed_fp2, pushed_fp4

    def evaluate_kani_4d(self, n1, theta_2x, e_kani, push_A0_pts):
        """
        Execute FULL balanced-tree 4D level-2 theta (2^{e_kani})^4-isogeny F : E_0^4 -> A_1 x A_2
        with ker(F) = {(n1*P, theta(P)) : P in A_0[2^{e_kani}]}!
        Supports e_kani up to FULL surf.f (using 4 F_{p^4} order-2^{f+1} lifts when e_kani == surf.f)!
        Inputs:
          - n1: odd O_5^+ element
          - theta_2x: O_0 element (2x-form) of norm n1 * (2^{e_kani} - n1)
          - e_kani: integer <= surf.f
          - push_A0_pts: list of (P, Q) in E_0^2; pushes (P, Q, O, O) through F!
        Returns dict with:
          - th_A1, th_A2: genus-2 level-2 theta nulls in P^3
          - pts_A1, pts_A2: lists of pushed points in P^3 on A_1 and A_2
          - timings: breakdown in ms
        """
        F, F4, surf = self.F, self.F4, self.surf
        t0 = time.perf_counter()
        assert e_kani <= surf.f
        use_fp4_last = (e_kani == surf.f)

        # Build exact kernel generators T_ker of order 2^{e_kani} (or T_lift of order 2^{e_kani+1} if e_kani < f)!
        n1_2x = klpt.o5_quat_to_2x(n1, (0, 0), (0, 0), (0, 0))
        T_full = []
        for p_idx in range(4):
            a_pt = self.act_o0_on_basis(n1_2x, p_idx)
            b_pt = self.act_o0_on_basis(theta_2x, p_idx)
            T_full.append((a_pt[0], a_pt[1], b_pt[0], b_pt[1]))

        if use_fp4_last:
            # T_ker = T_full has order 2^f = 2^{e_kani}; build 4 F_{p^4} halves H_lift of order 2^{f+1}!
            T_ker_e0 = T_full
            H_lift_fp4 = [tuple(F4.ec_half(P) for P in T) for T in T_ker_e0]
            # Order-2 kernel K_1 = 2^{e_kani - 1} * T_ker_e0!
            K1_e0 = [self.mul_e0_4(1 << (e_kani - 1), T) for T in T_ker_e0]
            shift_R = lambda s: 1 << (e_kani - 1 - s)
        else:
            # T_lift = 2^{f - (e_kani + 1)} * T_full has order 2^{e_kani + 1} INSIDE E_0(F_{p^2})!
            sh = surf.f - (e_kani + 1)
            T_ker_e0 = [self.mul_e0_4(1 << sh, T) for T in T_full]  # order 2^{e_kani + 1}
            H_lift_fp4 = []
            K1_e0 = [self.mul_e0_4(1 << e_kani, T) for T in T_ker_e0]
            shift_R = lambda s: 1 << (e_kani - s)

        for pt in K1_e0:
            assert any(x is not None for x in pt)
            assert all(x is None for x in self.mul_e0_4(2, pt))
        K1_vecs = [self.e0_4_2tor_to_f2_8(pt) for pt in K1_e0]
        M_glue = build_symp_matrix_for_kernel(K1_vecs)
        ops_M_glue = decompose_sp8_f2(M_glue)
        t_prep = (time.perf_counter() - t0) * 1000.0

        t1 = time.perf_counter()
        P_push_e0 = [(P, Q, None, None) for (P, Q) in push_A0_pts]
        last_fp2_step = (e_kani - 1) if use_fp4_last else e_kani

        def run_chain_with_min_glue(min_glue):
            push_fp2 = lambda P4: apply_weil_sp8(F, ops_M_glue, self.theta_e0_4_fp2(P4))
            push_fp4 = lambda P4: apply_weil_sp8(F4, ops_M_glue, self.theta_e0_4_fp4(P4))
            step = 0
            null_c = None
            H_c = H_lift_fp4
            T_c = None
            P_c = None
            while step < last_fp2_step:
                step += 1
                R_step_e0 = [self.mul_e0_4(shift_R(step), T) for T in T_ker_e0]
                null_c, pushed_2, pushed_4, nz, push_fp2, push_fp4 = self._step_gluing_dual_field(
                    push_fp2, push_fp4, R_step_e0, T_ker_e0 + P_push_e0, H_lift_fp4
                )
                T_c = pushed_2[:4]
                P_c = pushed_2[4:]
                H_c = pushed_4
                A_next = hadamard_16(F, sqr_16(F, null_c))
                if step >= min_glue and all(not F.is_zero(x) for x in A_next):
                    break

            init_dbls = (last_fp2_step - (step + 1))
            stack = [(T_c, init_dbls)]
            for s in range(step + 1, last_fp2_step + 1):
                A_cur = hadamard_16(F, sqr_16(F, null_c))
                if any(F.is_zero(x) for x in A_cur):
                    return None, None, s  # signal retry with min_glue = s!
                cur_T, cur_dbls = stack[-1]
                if cur_dbls > 0:
                    inv_null = batch_inv(F, null_c)
                    inv_A = batch_inv(F, A_cur)
                    while cur_dbls > 0:
                        half = (cur_dbls + 1) // 2
                        nxt_T = list(cur_T)
                        for _ in range(half):
                            nxt_T = [self._theta4_double_fast(inv_null, inv_A, pt) for pt in nxt_T]
                        nxt_T = [norm_proj_16(F, pt) for pt in nxt_T]
                        cur_T = nxt_T
                        cur_dbls -= half
                        stack.append((cur_T, cur_dbls))

                R_cur, rem_d = stack.pop()
                assert rem_d == 0
                flat_stack = []
                for pts4, _ in stack:
                    flat_stack.extend(pts4)
                n_st = len(flat_stack)
                is_final = (not use_fp4_last) and (s == e_kani)
                null_c, pushed_2, H_c = self._step_generic_dual_field(
                    null_c, R_cur, flat_stack + P_c, H_c, is_last_step=is_final
                )
                new_stack = []
                for idx_st, (_, d_old) in enumerate(stack):
                    new_stack.append((pushed_2[4 * idx_st: 4 * (idx_st + 1)], d_old - 1))
                stack = new_stack
                P_c = pushed_2[n_st:]

            if use_fp4_last:
                A_last = hadamard_16(F, sqr_16(F, null_c))
                if any(F.is_zero(x) for x in A_last):
                    return None, None, e_kani
                null_c, P_c, _ = self._step_generic_dual_field(
                    null_c, H_c, P_c, [], is_last_step=True
                )
            return null_c, P_c, 0

        min_g = 1
        while True:
            null_cur, P_cur_fp2, fail_s = run_chain_with_min_glue(min_g)
            if fail_s == 0:
                break
            assert fail_s <= min(6, last_fp2_step), f"Zero dual null at late step s={fail_s}/{e_kani}!"
            min_g = fail_s
        t_glue = 0.0
        t_chain = (time.perf_counter() - t1) * 1000.0

        # Split B_{e_kani} = A_1 x A_2 via 36 vanishing even theta nulls!
        t3 = time.perf_counter()
        M_split, n_vanish = find_splitting_sp8(F, null_cur)
        assert M_split is not None and n_vanish == 36, f"Failed to split codomain! n_vanish={n_vanish}"
        ops_split = decompose_sp8_f2(M_split)
        null_split = norm_proj_16(F, apply_weil_sp8(F, ops_split, null_cur))
        th_A1, th_A2 = extract_product_factors(F, null_split)

        pts_A1, pts_A2 = [], []
        for pt in P_cur_fp2:
            pt_split = norm_proj_16(F, apply_weil_sp8(F, ops_split, pt))
            p1, p2 = extract_product_factors(F, pt_split)
            pts_A1.append(p1)
            pts_A2.append(p2)
        t_split = (time.perf_counter() - t3) * 1000.0

        return {
            "th_A1": th_A1,
            "th_A2": th_A2,
            "pts_A1": pts_A1,
            "pts_A2": pts_A2,
            "timings": {
                "prep_ms": t_prep,
                "glue_ms": t_glue,
                "chain_ms": t_chain,
                "split_ms": t_split,
                "total_ms": t_prep + t_glue + t_chain + t_split,
            },
        }


# ============================================================================
# 5. Splitting, Thomae Rosenhain, Igusa j_1, and Exact PGL_4 Theta -> Kummer CF!
# ============================================================================
def find_splitting_sp8(F, null_e):
    Z = set()
    for a in range(16):
        for b in range(16):
            if bin(a & b).count("1") & 1: continue
            s = F.zero
            for u in range(16):
                term = F.mul(null_e[u], null_e[u ^ a])
                s = F.sub(s, term) if (bin(b & u).count("1") & 1) else F.add(s, term)
            if F.is_zero(s):
                Z.add((a, b))
    if len(Z) != 36:
        return None, len(Z)
    Z_int = {(a << 4) | b for (a, b) in Z}
    V12 = [v for v in range(1, 256) if sum(1 for z in Z_int if (z ^ v) in Z_int) == 12]
    assert len(V12) == 30
    V12_set = set(V12)
    v0 = V12[0]
    V1 = [v for v in V12 if v == v0 or (v ^ v0) in V12_set]
    V2 = [v for v in V12 if v not in V1]
    assert len(V1) == 15 and len(V2) == 15

    def symp_basis_4d(V_list):
        vecs = [[(x >> j) & 1 for j in range(8)] for x in V_list]
        e0 = vecs[0]
        f0 = next(v for v in vecs if symp_dot_f2(e0, v, 4) == 1)
        orth = [v for v in vecs if symp_dot_f2(e0, v, 4) == 0 and symp_dot_f2(f0, v, 4) == 0]
        e1 = orth[0]
        f1 = next(v for v in orth if symp_dot_f2(e1, v, 4) == 1)
        return [e0, e1], [f0, f1]

    e1_b, f1_b = symp_basis_4d(V1)
    e2_b, f2_b = symp_basis_4d(V2)
    cols = e1_b + e2_b + f1_b + f2_b
    M_inv = [[cols[c][r] for c in range(8)] for r in range(8)]
    return inv_symplectic_f2(M_inv, 4), 36

def extract_product_factors(F, th_split):
    M4 = [[th_split[r + 4 * c] for c in range(4)] for r in range(4)]
    r0, c0 = next((r, c) for r in range(4) for c in range(4) if not F.is_zero(M4[r][c]))
    f1 = tuple(M4[r][c0] for r in range(4))
    f2 = tuple(M4[r0][c] for c in range(4))
    piv = M4[r0][c0]
    for r in range(4):
        for c in range(4):
            assert F.mul(M4[r][c], piv) == F.mul(f1[r], f2[c]), "Split 4x4 matrix NOT rank 1!"
    def norm4(v):
        inv = F.inv(next(x for x in v if not F.is_zero(x)))
        return tuple(F.mul(x, inv) for x in v)
    return norm4(f1), norm4(f2)

G2_ODDS = [(1, 1), (1, 3), (2, 2), (2, 3), (3, 1), (3, 2)]  # (a, b) with bin(a&b) odd, sum == (0,0)

def g2_theta_to_rosenhain(F, th4):
    U = {}
    for a in range(4):
        for b in range(4):
            if bin(a & b).count("1") & 1: continue
            s = F.zero
            for u in range(4):
                term = F.mul(th4[u], th4[u ^ a])
                s = F.sub(s, term) if (bin(b & u).count("1") & 1) else F.add(s, term)
            U[(a, b)] = s
    if any(F.is_zero(v) for v in U.values()):
        return None
    def chi3(a, b, c):
        return (G2_ODDS[a][0] ^ G2_ODDS[b][0] ^ G2_ODDS[c][0],
                G2_ODDS[a][1] ^ G2_ODDS[b][1] ^ G2_ODDS[c][1])
    roots = []
    for x in (2, 3, 4):
        m, n = [y for y in (2, 3, 4) if y != x]
        den = F.mul(U[chi3(0, 1, m)], U[chi3(0, 1, n)])
        num_e = F.mul(U[chi3(0, x, m)], U[chi3(0, x, n)])
        num_1me = F.mul(U[chi3(1, x, m)], U[chi3(1, x, n)])
        cand = F.div(num_e, den)
        rhs_sq = F.sqr(F.div(num_1me, den))
        if F.sqr(F.sub(F.one, cand)) == rhs_sq:
            roots.append(cand)
        elif F.sqr(F.add(F.one, cand)) == rhs_sq:
            roots.append(F.neg(cand))
        else:
            raise AssertionError(f"Thomae identity failed for x={x}!")
    lam, mu, nu = roots
    t_ratio_sq = F.sqr(F.div(F.mul(U[chi3(2, 3, 1)], U[chi3(2, 3, 4)]), F.mul(U[chi3(2, 0, 1)], U[chi3(2, 0, 4)])))
    assert F.sqr(F.div(F.sub(lam, mu), lam)) == t_ratio_sq
    return (lam, mu, nu)

def poly_from_rosenhain(F, lam, mu, nu):
    p = [F.zero, F.one]
    for r in (F.one, lam, mu, nu):
        nxt = [F.zero] * (len(p) + 1)
        for i, c in enumerate(p):
            nxt[i] = F.sub(nxt[i], F.mul(c, r))
            nxt[i + 1] = F.add(nxt[i + 1], c)
        p = nxt
    return p

def igusa_j1_from_poly(F, coeffs):
    a, b, c, d, e, f, g = [coeffs[6 - k] if (6 - k) < len(coeffs) else F.zero for k in range(7)]
    I2 = F.add(F.add(F.scale(F.mul(a, g), -120), F.scale(F.mul(b, f), 20)),
               F.add(F.scale(F.mul(c, e), -8), F.scale(F.sqr(d), 3)))
    def poly_res(P, Q):
        P, Q = list(P), list(Q)
        while len(P) > 1 and F.is_zero(P[-1]): P.pop()
        while len(Q) > 1 and F.is_zero(Q[-1]): Q.pop()
        res = F.one
        while len(Q) > 1:
            degP, degQ = len(P) - 1, len(Q) - 1
            if degP < degQ:
                P, Q = Q, P
                if (degP & 1) and (degQ & 1): res = F.neg(res)
                degP, degQ = degQ, degP
            R = list(P); inv_lq = F.inv(Q[-1])
            for i in range(degP - degQ, -1, -1):
                coeff = F.mul(R[i + degQ], inv_lq)
                for j in range(degQ + 1): R[i + j] = F.sub(R[i + j], F.mul(coeff, Q[j]))
            while len(R) > 1 and F.is_zero(R[-1]): R.pop()
            if len(R) == 1 and F.is_zero(R[0]): return F.zero
            degR = len(R) - 1
            res = F.mul(res, F.pow(Q[-1], degP - degR))
            if (degP & 1) and (degQ & 1): res = F.neg(res)
            P, Q = Q, R
        return F.mul(res, F.pow(Q[0], len(P) - 1))

    P_poly = [g, f, e, d, c, b, a]
    while len(P_poly) > 1 and F.is_zero(P_poly[-1]): P_poly.pop()
    dP = [F.scale(P_poly[k], k) for k in range(1, len(P_poly))]
    res_PP = poly_res(P_poly, dP)
    deg = len(P_poly) - 1
    if deg == 6:
        disc = F.div(res_PP, a)
        if 15 & 1: disc = F.neg(disc)
    elif deg == 5:
        disc5 = F.div(res_PP, b)
        disc = F.mul(F.sqr(b), disc5)
    else:
        return None
    return F.div(F.pow(I2, 5), disc)

def h5_sextic_coeffs(F, a, b):
    f0 = F.sub(F.scale(F.sqr(a), 5), F.scale(b, 4))
    f1 = F.scale(b, -4)
    f3 = F.scale(a, 10)
    f5 = F.from_int(-4)
    return [f0, f1, F.zero, f3, F.zero, f5, F.one]

def find_roots_fp2_poly(F, poly):
    """Exact Cantor-Zassenhaus root-finder for a monic split polynomial over F_{p^2}."""
    def trim(P):
        P = list(P)
        while len(P) > 1 and F.is_zero(P[-1]): P.pop()
        return P
    def pdivmod(A, B):
        A, B = trim(A), trim(B)
        if len(A) < len(B): return [F.zero], A
        q = [F.zero] * (len(A) - len(B) + 1)
        inv_l = F.inv(B[-1])
        for i in range(len(A) - len(B), -1, -1):
            c = F.mul(A[i + len(B) - 1], inv_l)
            q[i] = c
            for j in range(len(B)): A[i + j] = F.sub(A[i + j], F.mul(c, B[j]))
        return trim(q), trim(A)
    def pgcd(A, B):
        A, B = trim(A), trim(B)
        while not (len(B) == 1 and F.is_zero(B[0])):
            A, B = B, pdivmod(A, B)[1]
        inv_l = F.inv(A[-1])
        return [F.mul(x, inv_l) for x in A]
    def pmul_mod(A, B, M):
        res = [F.zero] * (len(A) + len(B) - 1)
        for i, ai in enumerate(A):
            if F.is_zero(ai): continue
            for j, bj in enumerate(B):
                res[i + j] = F.add(res[i + j], F.mul(ai, bj))
        return pdivmod(res, M)[1]
    def ppow_mod(base, exp, M):
        r = [F.one]; b = pdivmod(base, M)[1]
        while exp > 0:
            if exp & 1: r = pmul_mod(r, b, M)
            b = pmul_mod(b, b, M); exp >>= 1
        return r

    P = trim(poly)
    inv_l = F.inv(P[-1])
    P = [F.mul(x, inv_l) for x in P]
    roots = []
    # Check x = 0
    if F.is_zero(P[0]):
        roots.append(F.zero)
        P = P[1:]
    exp_half = (F.p * F.p - 1) >> 1
    rng = random.Random(9001)
    stack = [P]
    while stack:
        cur = stack.pop()
        deg = len(cur) - 1
        if deg == 0:
            continue
        if deg == 1:
            roots.append(F.neg(cur[0]))
            continue
        if deg == 2:
            # Quadratic formula: x^2 + c1 x + c0 = 0
            disc = F.sub(F.sqr(cur[1]), F.scale(cur[0], 4))
            sd = F.sqrt(disc)
            assert sd is not None, "Quadratic factor does not split in F_{p^2}!"
            roots.append(F.mul(F.sub(F.neg(cur[1]), sd), F.inv2))
            roots.append(F.mul(F.add(F.neg(cur[1]), sd), F.inv2))
            continue
        while True:
            c0 = (rng.randrange(F.p), rng.randrange(F.p))
            pw = ppow_mod([c0, F.one], exp_half, cur)
            pw[0] = F.sub(pw[0], F.one)
            g = pgcd(cur, pw)
            if 1 <= len(g) - 1 < deg:
                q, rem = pdivmod(cur, g)
                assert len(rem) == 1 and F.is_zero(rem[0])
                stack.append(g); stack.append(q)
                break
    return roots

def _solve_fp2_linear(F, A_in, b_in):
    """Exact Gaussian elimination over F_{p^2} for square n x n system A x = b."""
    n = len(A_in)
    M = [list(A_in[i]) + [b_in[i]] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if not F.is_zero(M[r][col])), None)
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        inv_p = F.inv(M[col][col])
        for j in range(col, n + 1):
            M[col][j] = F.mul(M[col][j], inv_p)
        for r in range(n):
            if r != col and not F.is_zero(M[r][col]):
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] = F.sub(M[r][j], F.mul(fac, M[col][j]))
    return [M[i][n] for i in range(n)]

def build_theta_to_kummer_cf_matrix(F, th4_null, a_h5, b_h5):
    """
    Construct AND 16-point self-certify the UNIQUE projective 4x4 matrix L in PGL_4(F_{p^2})
    mapping genus-2 level-2 theta coords (x0, x1, x2, x3) directly to Cassels-Flynn Kummer
    coords (k1, k2, k3, k4) on K_{a_h5, b_h5}!

    Works via exact Thomae odd-characteristic <-> root bijection + Mobius cross-ratio match
    + 16-point 2-torsion linear solve & verification!
    """
    lam, mu, nu = g2_theta_to_rosenhain(F, th4_null)
    roots_h5 = find_roots_fp2_poly(F, h5_sextic_coeffs(F, a_h5, b_h5))
    assert len(roots_h5) == 6, f"Expected 6 roots of f_{{a,b}} in F_{{p^2}}, got {len(roots_h5)}"

    # Match (0, 1, lam, mu, nu, inf) -> ordered 6-tuple (r0, r1, r2, r3, r4, r5) of roots_h5!
    # Cross ratio of (z; r0, r1, r5) = (z - r0)(r1 - r5) / ((z - r5)(r1 - r0)) sends r0->0, r1->1, r5->inf!
    target_set = {lam, mu, nu}
    ordered_roots = None
    for i0 in range(6):
        for i1 in range(6):
            if i1 == i0: continue
            for i5 in range(6):
                if i5 in (i0, i1): continue
                r0, r1, r5 = roots_h5[i0], roots_h5[i1], roots_h5[i5]
                num_c = F.sub(r1, r5)
                den_c = F.sub(r1, r0)
                rem_idxs = [k for k in range(6) if k not in (i0, i1, i5)]
                mapped = {}
                ok = True
                for k in rem_idxs:
                    zk = roots_h5[k]
                    val = F.div(F.mul(F.sub(zk, r0), num_c), F.mul(F.sub(zk, r5), den_c))
                    if val not in target_set:
                        ok = False; break
                    mapped[val] = zk
                if ok and len(mapped) == 3:
                    ordered_roots = [r0, r1, mapped[lam], mapped[mu], mapped[nu], r5]
                    break
            if ordered_roots: break
        if ordered_roots: break
    assert ordered_roots is not None, "Curve from 4D-Kani is NOT isomorphic to X_{a, b}!"

    # Build all 16 matching pairs (th_pt in P^3, cf_pt in K_{a, b})!
    # Origin: (a=0, b=0) -> (0, 0, 0, 1)
    def heis2(a_bits, b_bits, vec4):
        # NOTE: In Thomae U[(a,b)] = sum_u (-1)^{b.u} th_u th_{u^a}, a is index-shift (X^a), b is sign-flip (Z^b)!
        out = [None] * 4
        for u in range(4):
            val = vec4[u ^ a_bits]
            if bin(b_bits & u).count("1") & 1:
                val = F.neg(val)
            out[u] = val
        return tuple(out)

    # Compute Cassels-Flynn 2-torsion point for unordered root pair {ri, rj}:
    # k1 = 1, k2 = s = ri + rj, k3 = p = ri * rj, k4 = F0(s, p) (since y1*y2 = 0!)
    # Wait: check psi_glue_to_kummer line 888!
    #   For divisor {(x1,y1), (x2,y2)}, k = (disc_u, s*disc_u, p*disc_u, F0 - 2*y1*y2)
    #   where disc_u = s^2 - 4p = (r_i - r_j)^2 != 0 and y1 = y2 = 0 => k = (disc_u, s*disc_u, p*disc_u, F0)!
    f0 = F.sub(F.scale(F.sqr(a_h5), 5), F.scale(b_h5, 4))
    f1 = F.scale(b_h5, -4)
    f3 = F.scale(a_h5, 10)
    f5 = F.from_int(-4)

    def cf_2tor(ri, rj):
        s = F.add(ri, rj)
        p_ = F.mul(ri, rj)
        p2 = F.sqr(p_)
        F0 = F.add(F.add(F.add(F.add(
            F.scale(f0, 2), F.mul(f1, s)), F.mul(f3, F.mul(s, p_))), F.mul(f5, F.mul(s, p2))),
            F.scale(F.mul(p2, p_), 2))
        disc_u = F.sub(F.sqr(s), F.scale(p_, 4))
        k = (disc_u, F.mul(s, disc_u), F.mul(p_, disc_u), F0)
        assert e2.on_kummer_cf(F, a_h5, b_h5, k)
        return k

    pairs_16 = [(th4_null, (F.zero, F.zero, F.zero, F.one))]
    for m in range(6):
        for n in range(m + 1, 6):
            ca = G2_ODDS[m][0] ^ G2_ODDS[n][0]
            cb = G2_ODDS[m][1] ^ G2_ODDS[n][1]
            pairs_16.append((heis2(ca, cb, th4_null), cf_2tor(ordered_roots[m], ordered_roots[n])))

    # Solve for the unique 4x4 projective matrix L such that L * th_pt == lam_i * cf_pt for all 16 pairs!
    # Standard projective homography from 5 points in general position (4 basis + 1 unit):
    # Pick 5 pairs (th_0..th_4 -> cf_0..cf_4) where both 4x4 matrices [th_0..th_3] and [cf_0..cf_3] are invertible!
    def mat4_inv(M):
        # Invert 4x4 matrix over F_{p^2}
        aug = [list(M[i]) + [F.one if i == j else F.zero for j in range(4)] for i in range(4)]
        for col in range(4):
            piv = next((r for r in range(col, 4) if not F.is_zero(aug[r][col])), None)
            if piv is None: return None
            aug[col], aug[piv] = aug[piv], aug[col]
            inv_p = F.inv(aug[col][col])
            for j in range(8): aug[col][j] = F.mul(aug[col][j], inv_p)
            for r in range(4):
                if r != col and not F.is_zero(aug[r][col]):
                    fac = aug[r][col]
                    for j in range(8): aug[r][j] = F.sub(aug[r][j], F.mul(fac, aug[col][j]))
        return [row[4:] for row in aug]

    def mat4_vec(M, v):
        return tuple(
            F.add(F.add(F.mul(M[r][0], v[0]), F.mul(M[r][1], v[1])),
                  F.add(F.mul(M[r][2], v[2]), F.mul(M[r][3], v[3])))
            for r in range(4)
        )

    def mat4_mul(A, B):
        return [[
            F.add(F.add(F.mul(A[r][0], B[0][c]), F.mul(A[r][1], B[1][c])),
                  F.add(F.mul(A[r][2], B[2][c]), F.mul(A[r][3], B[3][c])))
            for c in range(4)
        ] for r in range(4)]

    def proj_eq4(u, v):
        idx = next((i for i in range(4) if not F.is_zero(u[i])), None)
        if idx is None or F.is_zero(v[idx]): return False
        for j in range(4):
            if F.mul(u[j], v[idx]) != F.mul(v[j], u[idx]):
                return False
        return True

    # Try subsets of 5 points from pairs_16 to find L, then verify ALL 16 pairs!
    L_mat = None
    for i1 in range(1, 16):
        for i2 in range(i1 + 1, 16):
            for i3 in range(i2 + 1, 16):
                idxs4 = [0, i1, i2, i3]
                M_th = [[pairs_16[c][0][r] for c in idxs4] for r in range(4)]
                inv_th = mat4_inv(M_th)
                if inv_th is None: continue
                M_cf = [[pairs_16[c][1][r] for c in idxs4] for r in range(4)]
                inv_cf = mat4_inv(M_cf)
                if inv_cf is None: continue
                # Find a 5th point with all 4 coords non-zero in both bases!
                for i4 in range(1, 16):
                    if i4 in idxs4: continue
                    c_th = mat4_vec(inv_th, pairs_16[i4][0])
                    c_cf = mat4_vec(inv_cf, pairs_16[i4][1])
                    if any(F.is_zero(x) for x in c_th) or any(F.is_zero(x) for x in c_cf):
                        continue
                    # Scales: L * M_th * diag(c_th) == M_cf * diag(c_cf) => L = M_cf * diag(c_cf / c_th) * M_th^{-1}!
                    D = [F.div(c_cf[k], c_th[k]) for k in range(4)]
                    M_cf_D = [[F.mul(M_cf[r][c], D[c]) for c in range(4)] for r in range(4)]
                    cand_L = mat4_mul(M_cf_D, inv_th)
                    if all(proj_eq4(mat4_vec(cand_L, thp), cfp) for thp, cfp in pairs_16):
                        L_mat = cand_L
                        break
                if L_mat is not None: break
            if L_mat is not None: break
        if L_mat is not None: break
    assert L_mat is not None, "Failed to find 16-point-certified L_{Th->CF} matrix!"
    return L_mat

def apply_L_th_to_cf(F, L_mat, th4):
    return tuple(
        F.add(F.add(F.mul(L_mat[r][0], th4[0]), F.mul(L_mat[r][1], th4[1])),
              F.add(F.mul(L_mat[r][2], th4[2]), F.mul(L_mat[r][3], th4[3])))
        for r in range(4)
    )


# ============================================================================
# 6. Generic Balanced-Tree Richelot Walk Engine From ANY (a, b, t_back, k_start)!
# ============================================================================
def richelot_walk_from_kummer(F, a_start, b_start, tb_start, k_start, steps):
    """
    Evaluate an arbitrary `steps`-step (2,2)-Richelot walk on H_5(F_{p^2}) starting from
    ANY smooth curve (a_start, b_start) with backtracking anchor tb_start and kernel generator
    k_start in K_{a_start, b_start} of exact order 2^{steps}!
    Uses Track E's exact balanced-tree strategy with [2]_K = Phi_{t_back} o Phi_t and 0-CZ Ferrari indexing!
    """
    assert e2.on_kummer_cf(F, a_start, b_start, k_start), "k_start not on K_{a_start, b_start}!"
    a, b, tb = a_start, b_start, tb_start
    roots_t = []
    branches = []

    def build_doubler(aa, bb, t_anchor, cand_roots):
        sr = e2.t2_step_with_back(F, aa, bb, t_anchor)
        if sr is not None:
            a2_, b2_, tb2_, h5_1, h6_1 = sr
            phi1 = e2.build_phi_t(F, aa, bb, t_anchor, h5_1, h6_1)
            sb = e2.t2_step_with_back(F, a2_, b2_, tb2_)
            if sb is not None:
                _, _, _, h5_2, h6_2 = sb
                phi2 = e2.build_phi_t(F, a2_, b2_, tb2_, h5_2, h6_2)
                return (phi1, phi2)
        doublers = []
        for cr in cand_roots[:2]:
            sr = e2.t2_step_with_back(F, aa, bb, cr)
            if sr is not None:
                a2_, b2_, tb2_, h5_1, h6_1 = sr
                phi1 = e2.build_phi_t(F, aa, bb, cr, h5_1, h6_1)
                sb = e2.t2_step_with_back(F, a2_, b2_, tb2_)
                if sb is not None:
                    _, _, _, h5_2, h6_2 = sb
                    phi2 = e2.build_phi_t(F, a2_, b2_, tb2_, h5_2, h6_2)
                    doublers.append((phi1, phi2))
        return doublers

    def kummer_double(doubler, k):
        if isinstance(doubler, list):
            for phi1, phi2 in doubler:
                mid = e2.eval_phi_t(F, phi1, k)
                if not e2.is_origin(F, mid):
                    return e2.eval_phi_t(F, phi2, mid)
            raise RuntimeError("Both fallback doublers hit origin!")
        phi1, phi2 = doubler
        return e2.eval_phi_t(F, phi2, e2.eval_phi_t(F, phi1, k))

    stack = [(k_start, steps)]
    for s_idx in range(steps):
        cands = e2.ferrari_sorted_branches(F, a, b, tb)
        cur_k, cur_log = stack[-1]
        if cur_log > 1:
            doubler = build_doubler(a, b, tb, cands)
            while cur_log > 1:
                half = cur_log // 2
                nxt_k = cur_k
                for _ in range(half):
                    nxt_k = kummer_double(doubler, nxt_k)
                cur_k = nxt_k
                cur_log -= half
                stack.append((cur_k, cur_log))
        k2, ord2 = stack.pop()
        assert ord2 == 1 and not e2.is_origin(F, k2), f"Kernel collapsed at step {s_idx}!"
        chosen = None
        for br_idx, t_cand in enumerate(cands):
            sr = e2.t2_step_with_back(F, a, b, t_cand)
            if sr is None: continue
            ap, bp, tb_next, h5, h6 = sr
            phi_data = e2.build_phi_t(F, a, b, t_cand, h5, h6)
            if e2.is_origin(F, e2.eval_phi_t(F, phi_data, k2)):
                chosen = (br_idx, t_cand, ap, bp, tb_next, phi_data)
                break
        assert chosen is not None, f"No Richelot root killed k2 at step {s_idx}!"
        br_idx, t_chosen, ap, bp, tb_next, phi_data = chosen
        roots_t.append(t_chosen)
        branches.append(br_idx)
        stack = [(e2.eval_phi_t(F, phi_data, kk), ll - 1) for (kk, ll) in stack]
        a, b, tb = ap, bp, tb_next

    return {"endpoint": (a, b), "t_back_end": tb, "roots_t": roots_t, "branches": branches}


# ============================================================================
# 7. Multi-Block O_5-IdealToIsogeny (Arbitrary Length E >> v_2(p+1)!)
# ============================================================================
def _find_kernel_gen_full_order(kani_eng, H_J, b_len):
    """
    Find T = (P, Q) in A_0[H_J] subset E_0[2^{b_len}]^2 of EXACT order 2^{b_len} (up to b_len == surf.f!)
    using kani_eng.act_o0_on_basis (NO factor-of-2 torsion loss!).
    """
    surf = kani_eng.surf
    p = surf.p
    assert b_len <= surf.f
    alpha_2x = None
    for row in H_J:
        v = klpt.o0_to_2x(row)
        u = klpt.o5_div_exact(klpt.q_nrd_2x(v, p), (1 << b_len, 0))
        if u is not None and (klpt.o5_norm(u) & 1) == 1:
            alpha_2x = v; break
    if alpha_2x is None:
        rng = random.Random(999 + b_len)
        for _ in range(500):
            cs = [rng.randint(-2, 2) for _ in range(8)]
            row = tuple(sum(cs[i] * H_J[i][j] for i in range(8)) for j in range(8))
            v = klpt.o0_to_2x(row)
            u = klpt.o5_div_exact(klpt.q_nrd_2x(v, p), (1 << b_len, 0))
            if u is not None and (klpt.o5_norm(u) & 1) == 1:
                alpha_2x = v; break
    assert alpha_2x is not None
    assert klpt.make_left_ideal_o0((1 << b_len, 0), alpha_2x, p) == H_J
    alpha_bar_2x = klpt.q_conj_2x(alpha_2x)
    shift = surf.f - b_len
    for p_idx in range(4):
        T1, T2 = kani_eng.act_o0_on_basis(alpha_bar_2x, p_idx)
        if shift > 0:
            T1, T2 = surf.mul(1 << shift, T1), surf.mul(1 << shift, T2)
        h1, h2 = surf.mul(1 << (b_len - 1), T1), surf.mul(1 << (b_len - 1), T2)
        if h1 is not None or h2 is not None:
            assert surf.dbl(h1) is None and surf.dbl(h2) is None
            return (T1, T2)
    raise RuntimeError("No order-2^{b_len} kernel generator found!")

def push_single_point_via_kani4d(kani_eng, H_prefix, norm_prefix, a_cur, b_cur, T_A0, e_kani=None):
    """
    Given a left O_0-ideal H_prefix (norm norm_prefix) whose codomain is KNOWN to be X_{a_cur, b_cur},
    and a point T_A0 = (P, Q) in A_0[2^{b_len}] corresponding to the next block's kernel pulled back along
    H_I1 = H_prefix * bar(alpha1) / norm_prefix:
      Wait: alpha1 is ONLY known AFTER qlapoti_o5_solve(H_prefix)!
      So this helper takes the target block ideal H_full_next (containing H_prefix, norm norm_prefix * 2^{b_len}),
      runs O_5-Qlapoti on H_prefix to get alpha1_K, computes J_block = (H_full_next * bar(alpha1_K) / norm_prefix) + O_0 * 2^{b_len},
      finds T_A0 in A_0[J_block], runs 4D-Kani pushing T_A0 to A_1 ~ X_{a_cur, b_cur}, builds L_{Th->CF},
      and returns the exact Kummer point k_start in K_{a_cur, b_cur}!
    """
    raise NotImplementedError("Use push_next_block_kernel_via_kani4d below!")

def push_next_block_kernel_via_kani4d(kani_eng, H_prefix, norm_prefix, H_next_prefix, b_len, a_cur, b_cur, e_kani=None, qres=None):
    """
    EXACT Multi-Block Bridge:
      H_prefix      : left O_0-ideal of norm `norm_prefix` corresponding to X_{a_cur, b_cur}
      H_next_prefix : left O_0-ideal subset H_prefix of norm `norm_prefix * 2^{b_len}`
      Returns:
        - k_start in K_{a_cur, b_cur} of exact order 2^{b_len} generating the next b_len-step Richelot block!
        - timings dict (qlapoti_ms, kani4d_ms, transport_ms)
    """
    F = kani_eng.F
    p = kani_eng.surf.p
    if e_kani is None:
        e_kani = kani_eng.surf.f

    # Step 1: O_5-Qlapoti on H_prefix (or reuse cached qres!)
    t0 = time.perf_counter()
    if qres is None:
        qres = qlapoti_o5_solve(H_prefix, norm_prefix, e_kani, p)
        assert qres is not None, f"O_5-Qlapoti failed for e_kani={e_kani}!"
    t_qlap = (time.perf_counter() - t0) * 1000.0
    alpha1_K = qres["alpha1_K"]
    n1 = qres["n1"]
    theta_2x = qres["theta_2x"]

    # Step 2: Pull back the next block along I_1 = H_prefix * bar(alpha1_K) / norm_prefix!
    #   J_block = (H_next_prefix * bar(alpha1_K) / norm_prefix) + O_0 * 2^{b_len}  (exact norm 2^{b_len}!)
    H_shifted = klpt.left_ideal_mul_right_elt(H_next_prefix, klpt.q_conj_2x(alpha1_K), norm_prefix, p)
    # Add O_0 * 2^{b_len} via HNF!
    rows_2b = [tuple((1 << b_len) if j == i else 0 for j in range(8)) for i in range(8)]
    H_J = klpt.hnf_z8(list(H_shifted) + rows_2b)
    assert klpt.hnf_index(H_J) == (1 << (4 * b_len)), f"Pulled-back J_block wrong index: {klpt.hnf_index(H_J)}"
    assert klpt.ideal_is_primitive_2(H_J), "Pulled-back J_block not primitive!"

    # Step 3: Find exact order-2^{b_len} kernel generator T_block in A_0[H_J]!
    T_block = _find_kernel_gen_full_order(kani_eng, H_J, b_len)

    # Step 4: Run 4D-Kani evaluating F : E_0^4 -> A_1 x A_2 and pushing (T_block, 0)!
    kres = kani_eng.evaluate_kani_4d(n1, theta_2x, e_kani, [T_block])
    t_kani = kres["timings"]["total_ms"]

    # Step 5: Identify which factor (A_1 or A_2) matches X_{a_cur, b_cur} via exact Igusa j_1,
    #         build 16-point-certified L_{Th->CF}, and transport pushed T_block to K_{a_cur, b_cur}!
    t1 = time.perf_counter()
    j1_target = igusa_j1_from_poly(F, h5_sextic_coeffs(F, a_cur, b_cur))
    ros1 = g2_theta_to_rosenhain(F, kres["th_A1"])
    ros2 = g2_theta_to_rosenhain(F, kres["th_A2"])
    j1_1 = igusa_j1_from_poly(F, poly_from_rosenhain(F, *ros1))
    j1_2 = igusa_j1_from_poly(F, poly_from_rosenhain(F, *ros2))

    # Note: if j1_1 == j1_2 (possible if A_1 is defined over F_p!), test which factor gives a non-backtracking
    # or exact K_{a_cur, b_cur} point; generically j1_1 != j1_2!
    if j1_1 == j1_target and j1_2 != j1_target:
        th_null, th_pt = kres["th_A1"], kres["pts_A1"][0]
    elif j1_2 == j1_target and j1_1 != j1_target:
        th_null, th_pt = kres["th_A2"], kres["pts_A2"][0]
    elif j1_1 == j1_target and j1_2 == j1_target:
        # Both factors have same j1 (F_p-rational curve): check which factor's pushed point matches!
        # Remember in our Kani convention F(P, 0) = (phi_1(P), -psi_2(P)):
        # Wait: A_1 or A_2 could be placed first by find_splitting_sp8!
        # We can distinguish by checking if 2^{b_len - 1}*k_pt is non-backtracking (not killed by tb_cur),
        # or simply return BOTH candidates if needed; for now pick A_1 and verify below!
        th_null, th_pt = kres["th_A1"], kres["pts_A1"][0]
    else:
        raise AssertionError(f"4D-Kani codomain j1 ({j1_1}, {j1_2}) did not match X_{{a,b}} j1={j1_target}!")

    L_mat = build_theta_to_kummer_cf_matrix(F, th_null, a_cur, b_cur)
    k_start = apply_L_th_to_cf(F, L_mat, th_pt)
    assert e2.on_kummer_cf(F, a_cur, b_cur, k_start), "Transported k_start not on K_{a_cur, b_cur}!"
    t_trans = (time.perf_counter() - t1) * 1000.0
    return k_start, {"qlapoti_ms": t_qlap, "kani4d_ms": t_kani, "transport_ms": t_trans}

def multiblock_ideal_to_isogeny(kani_eng, H_I_full, total_e, block_len=None, start_from_glue=True):
    """
    FULL Multi-Block O_5-IdealToIsogeny!
    Translates ANY primitive left O_0-ideal H_I_full of norm 2^{total_e} (total_e ARBITRARY,
    e.g. total_e = 660 >> v_2(p+1) = 148!) containing I_glue into the EXACT (total_e - 1)-step
    2-bit Ferrari branch sequence on H_5(F_{p^2})!
    """
    surf = kani_eng.surf
    F = kani_eng.F
    if block_len is None:
        block_len = surf.f - 2  # safe block length <= f - 1!

    # Helper: extract prefix ideal H_I_full + O_0 * 2^k of exact norm 2^k!
    def prefix_ideal(k):
        rows_2k = [tuple((1 << k) if j == i else 0 for j in range(8)) for i in range(8)]
        Hk = klpt.hnf_z8(list(H_I_full) + rows_2k)
        assert klpt.hnf_index(Hk) == (1 << (4 * k))
        return Hk

    def pick_qlapoti_boundary(hi_e, lo_e):
        """Find largest split point ce in [hi_e .. lo_e] where O_5-Qlapoti succeeds!"""
        t_q0 = time.perf_counter()
        for ce in range(hi_e, lo_e - 1, -1):
            Hc = prefix_ideal(ce)
            qr = qlapoti_o5_solve(Hc, (1 << ce, 0), surf.f, surf.p, max_nu=12, max_alphas=30)
            if qr is not None:
                return ce, Hc, qr, (time.perf_counter() - t_q0) * 1000.0
        raise RuntimeError(f"O_5-Qlapoti failed across boundary window [{lo_e}..{hi_e}]!")

    # Block 1: norm 2^{e1} from A_0 through Psi_glue (using Track E's fast direct walk!)
    if total_e <= surf.f - 1:
        e1 = total_e
        H_pref = prefix_ideal(e1)
        qres_cur = None
        qlap_ms_cur = 0.0
    else:
        e1, H_pref, qres_cur, qlap_ms_cur = pick_qlapoti_boundary(min(surf.f - 1, total_e - 1), max(2, surf.f - 25))

    w1 = surf.ideal_to_isogeny_walk(H_pref, e1)
    a_cur, b_cur, tb_cur = w1["endpoint"][0], w1["endpoint"][1], w1["t_back_end"]
    all_branches = list(w1["branches"])
    all_roots = list(w1["roots_t"])
    block_logs = [{"block": 1, "steps": e1 - 1, "mode": "direct_glue", "ms": w1["timings"]["total_ms"]}]

    done_e = e1
    blk_idx = 1
    while done_e < total_e:
        blk_idx += 1
        rem = total_e - done_e
        if rem <= block_len:
            b_len = rem
            H_next = prefix_ideal(total_e)
            qres_next, qlap_ms_next = None, 0.0
        else:
            ce_next, H_next, qres_next, qlap_ms_next = pick_qlapoti_boundary(
                min(done_e + block_len, total_e - 1), max(done_e + 1, done_e + block_len - 25)
            )
            b_len = ce_next - done_e
        k_start, bridge_t = push_next_block_kernel_via_kani4d(
            kani_eng, H_pref, (1 << done_e, 0), H_next, b_len, a_cur, b_cur, e_kani=surf.f, qres=qres_cur
        )
        t_w0 = time.perf_counter()
        wb = richelot_walk_from_kummer(F, a_cur, b_cur, tb_cur, k_start, b_len)
        t_w = (time.perf_counter() - t_w0) * 1000.0
        a_cur, b_cur, tb_cur = wb["endpoint"][0], wb["endpoint"][1], wb["t_back_end"]
        all_branches.extend(wb["branches"])
        all_roots.extend(wb["roots_t"])
        block_logs.append({
            "block": blk_idx, "steps": b_len, "mode": "4d_kani_bridge",
            "qlapoti_ms": qlap_ms_cur, "kani4d_ms": bridge_t["kani4d_ms"],
            "transport_ms": bridge_t["transport_ms"], "walk_ms": t_w,
        })
        H_pref = H_next
        done_e += b_len
        qres_cur, qlap_ms_cur = qres_next, qlap_ms_next

    return {
        "endpoint": (a_cur, b_cur),
        "t_back_end": tb_cur,
        "branches": all_branches,
        "roots_t": all_roots,
        "blocks": block_logs,
    }


# ============================================================================
# 8. Self-Test: Multi-Block 20-Step Equivalence Collision at p = 20479 (f = 12)!
# ============================================================================
def run_multiblock_toy_collision(p=20479):
    print("=" * 84)
    print(f"TRACK I VERIFICATION 1: Multi-Block O_5-IdealToIsogeny Collision at p = {p}")
    print("=" * 84)
    surf = e2.E0Surface(p)
    F = patch_fp2_fast_cbrt(surf.F)
    kani = Kani4DEngine(surf)
    print(f"  v_2(p+1) = {surf.f} | Single-block Track E ceiling = {surf.f - 1} steps")

    # Construct a NON-TRIVIAL 2-block equivalence collision of length total_e = 18 > v_2(p+1) = 12!!
    # Find primitive alpha in O_0 of exact norm 2^{2 * 18} = 2^36 such that:
    #   I_1 = O_0 * 2^18 + O_0 * alpha        subset I_glue
    #   I_2 = O_0 * 2^18 + O_0 * bar(alpha)   subset I_glue
    #   I_1 != I_2 (diverge at step 0!) AND I_1 ~ I_2 (MUST land on EXACT same (a, b) after 17 > 11 steps!)
    total_e = 18
    rng = random.Random(202609)
    I1 = I2 = None
    for _ in range(200):
        alpha = e2.represent_integer_o0_full((1 << (2 * total_e), 0), p, rng)
        if alpha is None: continue
        H1 = klpt.make_left_ideal_o0((1 << total_e, 0), alpha, p)
        H2 = klpt.make_left_ideal_o0((1 << total_e, 0), klpt.q_conj_2x(alpha), p)
        if (klpt.hnf_index(H1) == (1 << (4 * total_e)) and klpt.hnf_index(H2) == (1 << (4 * total_e))
                and klpt.ideal_is_primitive_2(H1) and klpt.ideal_is_primitive_2(H2)
                and all(klpt.in_hnf_z8(r, surf.H_Iglue) for r in H1)
                and all(klpt.in_hnf_z8(r, surf.H_Iglue) for r in H2)):
            # Ensure they diverge at step 0 (different norm-4 prefixes!)
            rows4 = [tuple(4 if j == i else 0 for j in range(8)) for i in range(8)]
            if klpt.hnf_z8(list(H1) + rows4) != klpt.hnf_z8(list(H2) + rows4):
                I1, I2 = H1, H2
                break
    assert I1 is not None, "Failed to sample 18-step collision pair!"
    print(f"  Constructed non-trivial 18-step (2-block!) equivalent ideals I_1 ~ I_2 (diverge at step 0)!")

    res1 = multiblock_ideal_to_isogeny(kani, I1, total_e, block_len=9)
    print(f"  Walk 1 (17 steps, 2 blocks): endpoint = {res1['endpoint']}")
    for b in res1["blocks"]:
        print(f"    Block {b['block']} ({b['mode']}, {b['steps']} steps): {b}")

    res2 = multiblock_ideal_to_isogeny(kani, I2, total_e, block_len=9)
    print(f"  Walk 2 (17 steps, 2 blocks): endpoint = {res2['endpoint']}")
    for b in res2["blocks"]:
        print(f"    Block {b['block']} ({b['mode']}, {b['steps']} steps): {b}")

    print(f"  Branches 1: {res1['branches']}")
    print(f"  Branches 2: {res2['branches']}")
    assert res1["branches"][0] != res2["branches"][0], "Walks did not diverge at step 0!"
    same = e2.same_h5(F, res1["endpoint"], res2["endpoint"])
    print(f"  EXACT H_5 COLLISION (up to tau_mod)? {same}  (direct equal: {res1['endpoint'] == res2['endpoint']})")
    assert same, "MULTI-BLOCK EQUIVALENCE COLLISION FAILED!"
    print("  >>> BOOM!! FIRST-EVER MULTI-BLOCK O_5-IDEALTOISOGENY COLLISION PASSED 100% BIT-EXACT!! <<<")

if __name__ == "__main__":
    run_multiblock_toy_collision(20479)
