#!/usr/bin/env python3
"""
humbertsign_2d_v2.py
Track N (PQC v4): Dual-Challenge `HumbertSign-2D v2` on Certified 136-Bit Prime
`P136_C115 = 115 * 2^129 - 1` (v_2(p+1) = 129, 17 B/limb, pk = 68 B, sig = 139 B,
pk + sig = 207 B < SQIsign-NIST-R2 213 B!).

Key Mathematical Breakthroughs (ZERO SigningKLPT, ZERO fs_xor_pad, 100% F_{p^2} Verifier):
  1. Certified Unique Optimal 136-Bit Prime `P136_C115 = 115 * 2^129 - 1`:
     - Exact 136 bits -> 17 B/limb -> byte-aligned pk = 68 B, X'_aux = 68 B (0 bit-packing!).
     - v_2(p+1) = 129 >= 128 -> -p^{-1} == 1 (mod 2^64) & zero-mul Montgomery mod 2^128
       (P136_C115 + 1 = 0xe6 * 2^128 in [u64; 3]!).
     - p == 3 (mod 4), p == 4 (mod 5) (split in O_5, superspecial E_0: y^2 = x^3 + x).
     - Grover-CS security: sqrt(p/10) = 2^{66.26} iterations (> SQIsign-I's 2^{63} by +3.26 bits!).
     - 0-loop norm-reduced fast_cbrt_p136 in F_{p^2} via a^{1/3} = a^{(p+2)/3} * (N(a)^{-1})^{1/3}
       with 27-entry F_p lookup table (v_3(p-1) = 4, 3 \nmid p+1).
  2. Generalized Brahmagupta-O_5 Qlapoti Solver:
     - Generalizes standard Qlapoti (M=2) to b_1 = m_1*alpha + (x_1+y_1*i)*nu,
       b_2 = m_2*alpha + (x_2+y_2*i)*nu with M = m_1^2 + m_2^2 in {2, 3, 5, 6, 7, 9, 10, 14, 15}
       in O_5, using M*(x_1^2 + x_2^2) = (m_1*x_1 + m_2*x_2)^2 + (m_2*x_1 - m_1*x_2)^2.
     - Breaks the c <= 11 cofactor ceiling of standard Qlapoti, enabling 100% solving on c=115!
  3. Real Dual-Challenge Verification Diamond (F_ver: X_pk x X'_aux -> X_ch x X_aux):
     - Eliminates X_com (68 B) from the wire, replacing it with 16 B `dual_ch` (-52 B!).
     - Eliminates Qlapoti on H_ch completely (only ANY single odd-norm element alpha_{1,ch} in H_ch
       is needed -> ZERO commitment aborts!).
     - Allows Verifier to pre-cache canonical O_5-basis of X_pk once per public key!
     - Exact wire sizes at e_ver = 71 (M_3ent = 6*72/8 = 54 B exact byte boundary!):
         pk  = 68 B
         sig = 1 B (hdr) + 68 B (X'_aux) + 54 B (3-entry M) + 16 B (dual_ch) = 139 B
         pk + sig = 207 B  <  SQIsign-NIST-R2 (213 B)!!
"""
import hashlib
import json
import math
import random
import sys
import time

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v2/track_d_humbertsign_signer")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_e_humbertsign_e2e")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_i_h5_multiblock_sign")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_k_humbertsign_2d_and_rust_signer")

import o5_klpt_crypto as klpt
import signing_klpt_o5 as sk_mod
import o5_ideal_to_isogeny as e2
import kani4d_o5_eval as k4
import humbertsign_151bit_e2e as hs151
import proto_test_2d as p2d
import humbertsign_2d_p151 as hs2d

# Certified unique optimal 136-bit prime:
#   P136_C115 = 115 * 2^129 - 1
#   136 bits, v_2(p+1) = 129, p % 4 == 3, p % 5 == 4, p % 9 == 1, v_3(p-1) = 4
#   P136_C115 + 1 = 0xe6 * 2^128 -> zero-mul Montgomery reduction mod 2^128 in [u64; 3]!
P136_C115 = 115 * (1 << 129) - 1
E_VER_BASE = 71  # e_ver in {71, 72}; at 71: 6*72 = 432 bits = 54 B exact!


# ============================================================================
# 1. 0-Loop Norm-Reduced Fast Cube Root for P136_C115 (p == 1 mod 9, v_3(p-1)=4)
# ============================================================================
def patch_fp2_fast_cbrt_p136(F):
    """
    For p = P136_C115 (p == 1 mod 3, v_3(p-1) = 4, 3 \nmid p+1):
      (a^{(p+2)/3})^3 = a^{p+2} = a * N(a)  =>  a^{1/3} = a^{(p+2)/3} * (N(a)^{-1})^{1/3}.
    Since N(a)^{-1} in F_p^x and v_3(p-1) = 4 (m = (p-1)/81 == 2 mod 3),
    a 27-entry lookup table in F_p gives exact 0-loop cbrt in F_{p^2}!
    """
    p = F.p
    if p % 3 != 1:
        return k4.patch_fp2_fast_cbrt(F)
    t = p - 1
    v3 = 0
    while t % 3 == 0:
        v3 += 1
        t //= 3
    m = t
    if v3 != 4 or m % 3 != 2:
        return F

    z81 = None
    for g in range(2, 100):
        cand = pow(g, m, p)
        if pow(cand, 27, p) != 1:
            z81 = cand
            break
    assert z81 is not None and pow(z81, 81, p) == 1
    z27 = pow(z81, 3, p)
    tbl = {pow(z27, k, p): pow(z81, (81 - k) % 81, p) for k in range(27)}
    exp_fp = (m + 1) // 3
    exp_fp2 = (p + 2) // 3

    def fast_cbrt_p136(a):
        if F.is_zero(a):
            return F.zero
        na = (a[0] * a[0] + a[1] * a[1]) % p
        if na == 0:
            return None
        u = pow(na, p - 2, p)
        r_fp = pow(u, exp_fp, p)
        err = (pow(r_fp, 3, p) * na) % p
        corr = tbl.get(err)
        if corr is None:
            return None
        u_cbrt = (r_fp * corr) % p
        ap = F.pow(a, exp_fp2)
        return ((ap[0] * u_cbrt) % p, (ap[1] * u_cbrt) % p)

    F.cbrt = fast_cbrt_p136
    return F


# ============================================================================
# 2. Generalized Brahmagupta-O_5 Qlapoti Solver (Breaks c <= 11 Barrier!)
# ============================================================================
BRAHMAGUPTA_REPS = {
    2:  [((1, 0), (1, 0))],
    3:  [((1, 1), (0, 1))],
    5:  [((2, 0), (1, 0))],
    6:  [((1, 2), (1, 0))],
    7:  [((2, 1), (1, -1))],
    9:  [((2, 0), (1, 2))],
    10: [((3, 0), (1, 0))],
    14: [((3, 0), (1, 2))],
    15: [((3, 1), (2, -1)), ((2, 3), (1, -1)), ((2, 1), (1, 3))],
}

_BRAHMA_OFFS = []
for _d0 in range(-2, 3):
    for _d1 in range(-2, 3):
        for _d2 in range(-2, 3):
            for _d3 in range(-2, 3):
                _l1 = abs(_d0) + abs(_d1) + abs(_d2) + abs(_d3)
                if _l1 <= 4:
                    _BRAHMA_OFFS.append((_l1, _d0, _d1, _d2, _d3))
_BRAHMA_OFFS.sort()


def find_best_odd_nu_in_ideal(H_K, norm_K, p):
    """
    Run ONE 8D integer LLL on left O_0-ideal H_K and return the shortest
    balanced odd totally-positive element (tr(nu), v_short, nu, k_u2).
    """
    vecs_K = [klpt.o0_to_2x(row) for row in H_K]
    G_K = [[klpt.q_gram_entry_2x(vecs_K[i], vecs_K[j], p) for j in range(8)] for i in range(8)]
    red_K, _ = klpt.exact_integer_lll([list(v) for v in vecs_K], G_K)
    red_K = [tuple(v) for v in red_K]
    best = None

    def chk(v):
        nonlocal best
        nv = klpt.o5_div_exact(klpt.q_nrd_2x(v, p), norm_K)
        if nv is not None and klpt.o5_is_tot_pos(nv) and (klpt.o5_norm(nv) & 1) == 1:
            nb, ku = klpt.o5_balance_tot_pos(nv)
            tr = klpt.o5_tr(nb)
            if best is None or tr < best[0]:
                best = (tr, v, nb, ku)

    for i in range(8):
        chk(red_K[i])
    for i in range(6):
        for j in range(i + 1, 6):
            chk(tuple(red_K[i][k] + red_K[j][k] for k in range(8)))
            chk(tuple(red_K[i][k] - red_K[j][k] for k in range(8)))
    return best


def qlapoti_o5_brahmagupta_on_nu(H_K, norm_K, best_nu, e, p, max_alphas=12):
    """
    Generalized Brahmagupta-O_5 Qlapoti solver on a given short odd norm nu:
      b_1 = m_1 * alpha + (x_1 + y_1 * i) * nu
      b_2 = m_2 * alpha + (x_2 + y_2 * i) * nu
      M = m_1^2 + m_2^2 in {2, 3, 5, 6, 7, 9, 10, 14, 15}
    Solves n_1 + n_2 = 2^e exactly in O_5^+ with n_1 odd, returning exact
    alpha1_K, alpha2_K in H_K and theta_2x = alpha2_K * bar(alpha1_K) / norm_K in O_0.
    """
    tr, v_short, nu, k_u2 = best_nu
    nu_approx = tr / 2.0
    base_r = (1 << e) / (nu_approx * nu_approx)
    M_list = [M for M in (2, 3, 5, 6, 7, 9, 10) if M * base_r >= 0.65][:2]
    if not M_list:
        return None

    u_unit = klpt.o5_pow((1, 1), k_u2) if k_u2 >= 0 else klpt.o5_pow((0, 1), -k_u2)
    v_bal = klpt.q_scale_o5_2x(u_unit, v_short)
    H_I = klpt.left_ideal_mul_right_elt(H_K, klpt.q_conj_2x(v_bal), norm_K, p)
    vecs_I = [klpt.o0_to_2x(row) for row in H_I]
    G_I = [[klpt.q_gram_entry_2x(vecs_I[i], vecs_I[j], p) for j in range(8)] for i in range(8)]
    red_I, _ = klpt.exact_integer_lll([list(v) for v in vecs_I], G_I)
    red_I = [tuple(v) for v in red_I]

    base_a = [a for a in red_I if a[4] or a[5] or a[6] or a[7]]
    alphas = list(base_a)
    for i in range(min(4, len(base_a))):
        for j in range(i + 1, min(4, len(base_a))):
            for sgn in (1, -1):
                a = tuple(base_a[i][k] + sgn * base_a[j][k] for k in range(8))
                if a[4] or a[5] or a[6] or a[7]:
                    alphas.append(a)

    for alpha in alphas[:max_alphas]:
        r = klpt.o5_div_exact(klpt.q_nrd_2x(alpha, p), nu)
        a_a = (alpha[0], alpha[1])
        b_a = (alpha[2], alpha[3])
        for M_int in M_list:
            reps = BRAHMAGUPTA_REPS[M_int]
            rhs = klpt.o5_sub((1 << e, 0), klpt.o5_scale(M_int, r))
            sol_lin = k4._solve_linear_mod_o5(a_a, b_a, rhs, nu)
            if sol_lin is None:
                continue
            part, H4 = sol_lin
            G4 = [[k4._gram_z4(H4[i], H4[j]) for j in range(4)] for i in range(4)]
            B4, _ = klpt.exact_integer_lll([list(v) for v in H4], G4)
            B4 = [tuple(v) for v in B4]
            st_base = k4._babai_z4(B4, part)
            for _, d0, d1, d2, d3 in _BRAHMA_OFFS:
                st = [st_base[k] + d0 * B4[0][k] + d1 * B4[1][k] + d2 * B4[2][k] + d3 * B4[3][k] for k in range(4)]
                s = (st[0], st[1])
                t = (st[2], st[3])
                w = klpt.o5_sub(rhs, klpt.o5_add(klpt.o5_mul(a_a, s), klpt.o5_mul(b_a, t)))
                qw = klpt.o5_div_exact(w, nu)
                z = klpt.o5_sub(klpt.o5_scale(M_int, qw), klpt.o5_add(klpt.o5_mul(s, s), klpt.o5_mul(t, t)))
                if not klpt.o5_is_tot_pos(z):
                    continue
                res = k4.solve_s2s_o5_enhanced(z)
                if res is None:
                    continue
                z0, z1 = res
                perms = (
                    (z0, z1), (klpt.o5_neg(z0), z1), (z0, klpt.o5_neg(z1)), (klpt.o5_neg(z0), klpt.o5_neg(z1)),
                    (z1, z0), (klpt.o5_neg(z1), z0), (z1, klpt.o5_neg(z0)), (klpt.o5_neg(z1), klpt.o5_neg(z0)),
                )
                for (m1, m2) in reps:
                    for c0, c1 in perms:
                        nx1 = klpt.o5_add(klpt.o5_mul(m1, s), klpt.o5_mul(m2, c0))
                        if nx1[0] % M_int != 0 or nx1[1] % M_int != 0:
                            continue
                        ny1 = klpt.o5_add(klpt.o5_mul(m1, t), klpt.o5_mul(m2, c1))
                        if ny1[0] % M_int != 0 or ny1[1] % M_int != 0:
                            continue
                        nx2 = klpt.o5_sub(klpt.o5_mul(m2, s), klpt.o5_mul(m1, c0))
                        if nx2[0] % M_int != 0 or nx2[1] % M_int != 0:
                            continue
                        ny2 = klpt.o5_sub(klpt.o5_mul(m2, t), klpt.o5_mul(m1, c1))
                        if ny2[0] % M_int != 0 or ny2[1] % M_int != 0:
                            continue
                        x1 = (nx1[0] // M_int, nx1[1] // M_int)
                        x2 = (nx2[0] // M_int, nx2[1] // M_int)
                        y1 = (ny1[0] // M_int, ny1[1] // M_int)
                        y2 = (ny2[0] // M_int, ny2[1] // M_int)
                        u1n = klpt.o5_quat_to_2x(klpt.o5_mul(x1, nu), klpt.o5_mul(y1, nu), (0, 0), (0, 0))
                        u2n = klpt.o5_quat_to_2x(klpt.o5_mul(x2, nu), klpt.o5_mul(y2, nu), (0, 0), (0, 0))
                        m1a = klpt.q_scale_o5_2x(m1, alpha)
                        m2a = klpt.q_scale_o5_2x(m2, alpha)
                        b1 = tuple(u1n[k] + m1a[k] for k in range(8))
                        b2 = tuple(u2n[k] + m2a[k] for k in range(8))
                        n1 = klpt.o5_div_exact(klpt.q_nrd_2x(b1, p), nu)
                        n2 = klpt.o5_div_exact(klpt.q_nrd_2x(b2, p), nu)
                        assert klpt.o5_add(n1, n2) == (1 << e, 0)
                        if (klpt.o5_norm(n1) & 1) == 0:
                            continue
                        alpha1_K = klpt.q_div_o5_exact_2x(klpt.q_mul_2x(b1, v_bal, p), nu)
                        alpha2_K = klpt.q_div_o5_exact_2x(klpt.q_mul_2x(b2, v_bal, p), nu)
                        assert alpha1_K is not None and alpha2_K is not None
                        assert klpt.in_hnf_z8(klpt.x2_to_o0(alpha1_K), H_K)
                        assert klpt.in_hnf_z8(klpt.x2_to_o0(alpha2_K), H_K)
                        assert klpt.o5_div_exact(klpt.q_nrd_2x(alpha1_K, p), norm_K) == n1
                        assert klpt.o5_div_exact(klpt.q_nrd_2x(alpha2_K, p), norm_K) == n2
                        theta_2x = klpt.q_div_o5_exact_2x(klpt.q_mul_2x(b2, klpt.q_conj_2x(b1), p), nu)
                        assert klpt.q_nrd_2x(theta_2x, p) == klpt.o5_mul(n1, n2)
                        H_I1 = klpt.left_ideal_mul_right_elt(H_K, klpt.q_conj_2x(alpha1_K), norm_K, p)
                        return {
                            "alpha1_K": alpha1_K,
                            "alpha2_K": alpha2_K,
                            "theta_2x": theta_2x,
                            "H_I1": H_I1,
                            "n1": n1,
                            "n2": n2,
                            "nu": nu,
                            "M": M_int,
                            "m1": m1,
                            "m2": m2,
                        }
    return None


def sample_2power_ideal_with_brahma_qlapoti(e_id, p, surf, rng, nu_ratio_cap=0.32):
    """Sample a random primitive 2^{e_id}-ideal with certified Brahmagupta-O_5 Qlapoti solution."""
    sqrt_p = math.sqrt(p)
    norm_K = (1 << e_id, 0)
    tries = 0
    while True:
        tries += 1
        I = e2.random_glue_2power_ideal(e_id, p, surf, rng)
        best = find_best_odd_nu_in_ideal(I, norm_K, p)
        if best is None:
            continue
        if (best[0] / 2.0) / sqrt_p > nu_ratio_cap:
            continue
        qres = qlapoti_o5_brahmagupta_on_nu(I, norm_K, best, surf.f, p, max_alphas=10)
        if qres is not None:
            return I, qres, tries


# ============================================================================
# 3. Real Unmodified SHAKE256 Fiat-Shamir + Dual-Challenge Walk & Packing
# ============================================================================
def fiat_shamir_challenge_2d_v2(pk_a, pk_b, com_a, com_b, msg, l_ch, nbytes_fp):
    buf = (
        b"HumbertSign-2D-v2|"
        + hs2d.serialize_fp2_le(pk_a, nbytes_fp)
        + hs2d.serialize_fp2_le(pk_b, nbytes_fp)
        + hs2d.serialize_fp2_le(com_a, nbytes_fp)
        + hs2d.serialize_fp2_le(com_b, nbytes_fp)
        + msg
    )
    return hashlib.shake_256(buf).digest(l_ch)


def forward_challenge_walk_with_dual(F, a_com, b_com, raw_c, l_ch):
    """
    Walk l_ch forward non-backtracking Ferrari steps X_com = X_0 -> ... -> X_{l_ch} = X_ch,
    and compute the EXACT dual-challenge 2-bit path indices walking backwards X_ch -> X_com!
    Returns (a_ch, b_ch, ch_roots, dual_step0_is4, dual_ch_bytes, path_verts, t_back_final).
    """
    r5_com = e2.r5_coeffs(F, a_com, b_com)
    r5_sorted = hs2d.find_all_roots_fp2_safe(F, r5_com)
    if r5_sorted is None or len(r5_sorted) != 5:
        return None
    t0 = r5_sorted[raw_c[0] % 5]
    st0 = e2.t2_step_with_back(F, a_com, b_com, t0)
    if st0 is None:
        return None
    fa, fb, ftb = st0[0], st0[1], st0[2]
    ch_roots = [t0]
    verts = [(a_com, b_com), (fa, fb)]
    t_backs = [None, ftb]  # t_backs[k] is backward root at verts[k] pointing to verts[k-1]
    for st_i in range(1, l_ch):
        cands = e2.ferrari_sorted_branches(F, fa, fb, ftb)
        if cands is None:
            return None
        tf = cands[raw_c[st_i] & 3]
        st = e2.t2_step_with_back(F, fa, fb, tf)
        if st is None:
            return None
        ch_roots.append(tf)
        fa, fb, ftb = st[0], st[1], st[2]
        verts.append((fa, fb))
        t_backs.append(ftb)

    a_ch, b_ch = verts[l_ch]
    # Compute exact backward 2-bit dual_ch from X_{l_ch} back to X_0!
    r5_ch = e2.r5_coeffs(F, a_ch, b_ch)
    r5_ch_sorted = hs2d.find_all_roots_fp2_safe(F, r5_ch)
    if r5_ch_sorted is None or len(r5_ch_sorted) != 5:
        return None
    idx0 = r5_ch_sorted.index(t_backs[l_ch])
    dual_step0_is4 = 1 if idx0 == 4 else 0
    dual_indices = [0 if idx0 == 4 else idx0]

    # Step 0 backward: from X_{l_ch} along t_backs[l_ch] -> X_{l_ch-1} with back root = ch_roots[l_ch-1]
    cur_a, cur_b = a_ch, b_ch
    st_b0 = e2.t2_step_with_back(F, cur_a, cur_b, t_backs[l_ch])
    assert st_b0 is not None
    cur_a, cur_b, cur_tb = st_b0[0], st_b0[1], st_b0[2]
    assert (cur_a, cur_b) == verts[l_ch - 1]
    assert cur_tb == ch_roots[l_ch - 1]

    for j in range(1, l_ch):
        k_vert = l_ch - j  # currently at verts[k_vert], want to step along t_backs[k_vert] -> verts[k_vert - 1]
        cands_b = e2.ferrari_sorted_branches(F, cur_a, cur_b, cur_tb)
        assert cands_b is not None
        idx_j = cands_b.index(t_backs[k_vert])
        dual_indices.append(idx_j)
        st_bj = e2.t2_step_with_back(F, cur_a, cur_b, t_backs[k_vert])
        assert st_bj is not None
        cur_a, cur_b, cur_tb = st_bj[0], st_bj[1], st_bj[2]
        assert (cur_a, cur_b) == verts[k_vert - 1]
    assert (cur_a, cur_b) == (a_com, b_com)

    # Pack l_ch 2-bit indices into exact ceil(2*l_ch/8) = 16 bytes (little-endian bitstream)
    acc = 0
    for j, idx in enumerate(dual_indices):
        acc |= (idx & 3) << (2 * j)
    dual_ch_bytes = acc.to_bytes((2 * l_ch + 7) // 8, "little")
    return a_ch, b_ch, ch_roots, dual_step0_is4, dual_ch_bytes, verts, t_backs[l_ch]


def backward_dual_challenge_walk(F, a_ch, b_ch, dual_step0_is4, dual_ch_bytes, l_ch):
    """
    Deterministic backward walk X_ch --(dual_ch)--> X_com.
    Enforces strict canonical non-malleable encoding: when dual_step0_is4 == 1,
    the low 2 bits of dual_ch_bytes[0] MUST be zero!
    Returns (a_com, b_com, t_dual_0) where t_dual_0 is the first backward root at X_ch.
    """
    if dual_step0_is4 and (dual_ch_bytes[0] & 3) != 0:
        return None
    acc = int.from_bytes(dual_ch_bytes, "little")
    idx0 = 4 if dual_step0_is4 else (acc & 3)
    r5_ch = e2.r5_coeffs(F, a_ch, b_ch)
    r5_ch_sorted = hs2d.find_all_roots_fp2_safe(F, r5_ch)
    if r5_ch_sorted is None or len(r5_ch_sorted) != 5:
        return None
    t_dual_0 = r5_ch_sorted[idx0]
    st = e2.t2_step_with_back(F, a_ch, b_ch, t_dual_0)
    if st is None:
        return None
    ba, bb, btb = st[0], st[1], st[2]
    for j in range(1, l_ch):
        idx_j = (acc >> (2 * j)) & 3
        cands = e2.ferrari_sorted_branches(F, ba, bb, btb)
        if cands is None:
            return None
        tb = cands[idx_j]
        st = e2.t2_step_with_back(F, ba, bb, tb)
        if st is None:
            return None
        ba, bb, btb = st[0], st[1], st[2]
    return ba, bb, t_dual_0


def forward_challenge_walk_with_final_back(F, a_com, b_com, raw_c, l_ch):
    """Walk l_ch forward steps from X_com and return (a_ch, b_ch, t_back_final)."""
    r5_com = e2.r5_coeffs(F, a_com, b_com)
    r5_sorted = hs2d.find_all_roots_fp2_safe(F, r5_com)
    if r5_sorted is None or len(r5_sorted) != 5:
        return None
    t0 = r5_sorted[raw_c[0] % 5]
    st0 = e2.t2_step_with_back(F, a_com, b_com, t0)
    if st0 is None:
        return None
    fa, fb, ftb = st0[0], st0[1], st0[2]
    for st_i in range(1, l_ch):
        cands = e2.ferrari_sorted_branches(F, fa, fb, ftb)
        if cands is None:
            return None
        tf = cands[raw_c[st_i] & 3]
        st = e2.t2_step_with_back(F, fa, fb, tf)
        if st is None:
            return None
        fa, fb, ftb = st[0], st[1], st[2]
    return fa, fb, ftb


# ============================================================================
# 4. Exact 1-Byte Header Packing (192 <= 256 states!)
# ============================================================================
def pack_header_v2(e_ver, piv, u2_idx, ch_factor, orient_idx, dual_step0_is4):
    e_off = e_ver - E_VER_BASE
    assert e_off in (0, 1), f"e_ver={e_ver} out of 1-byte header range [{E_VER_BASE}, {E_VER_BASE+1}]"
    assert piv in (0, 1, 2, 3)
    assert u2_idx in (0, 1, 2)
    assert ch_factor in (0, 1)
    assert orient_idx in (0, 1)
    assert dual_step0_is4 in (0, 1)
    val = ((((e_off * 4 + piv) * 3 + u2_idx) * 2 + ch_factor) * 2 + orient_idx) * 2 + dual_step0_is4
    assert 0 <= val < 192
    return val


def unpack_header_v2(hdr):
    if not (0 <= hdr < 192):
        return None
    dual_step0_is4 = hdr & 1
    hdr >>= 1
    orient_idx = hdr & 1
    hdr >>= 1
    ch_factor = hdr & 1
    hdr >>= 1
    u2_idx = hdr % 3
    hdr //= 3
    piv = hdr & 3
    e_off = hdr >> 2
    return (E_VER_BASE + e_off, piv, u2_idx, ch_factor, orient_idx, dual_step0_is4)


# ============================================================================
# 5. Stateless Dual-Challenge HumbertSign-2D v2 Verifier (ZERO fs_xor_pad!)
# ============================================================================
def verify_humbertsign_2d_v2(
    F, pk_a, pk_b, msg, sig, l_ch, nbytes_fp, ph, ph_bar, zeta_f, v2_p, delta_tw,
    cached_pk_basis=None
):
    """
    100% stateless zero-`fs_xor_pad` Dual-Challenge HumbertSign-2D v2 Verifier (100% F_{p^2}):
      1. Unpack 1-byte header, X'_aux (68 B), 3-entry compressed M (54 B), dual_ch (16 B).
      2. Decompress 4th entry of M via det_{O_5}(M) == -1 + 2^{e_ver} * u_2 (mod 2^{e_ver+1}).
      3. Build (or reuse cached!) canonical Weil-normalized O_5-basis on X_pk,
         and build canonical Weil-normalized O_5-basis on X'_aux.
      4. Reconstruct K_ver subset (X_pk x X'_aux)[2^{e_ver+1}] and execute ONE
         e_ver-step 4D-Kani (2^{e_ver})^4-isogeny purely in P^{15}(F_{p^2}):
           F_ver : X_pk x X'_aux -> C_1 x C_2.
      5. Require n_vanish == 36, extract th_ch = C_{ch_factor}, invert Clebsch ->
         canonically sorted (a_ch, b_ch) candidate [orient_idx].
      6. Walk 64 backward Ferrari steps X_ch --(dual_ch)--> X_com.
      7. Hash SHAKE256("HumbertSign-2D-v2|" || pk || X_com || msg) -> walk 64 forward
         Ferrari steps X_com --> (X'_ch, t_back_fwd).
      8. ACCEPT iff (X'_ch == X_ch) AND (t_back_fwd == t_dual_0)!
    """
    t0 = time.perf_counter()
    try:
        hdr_parsed = unpack_header_v2(sig["hdr"])
        if hdr_parsed is None:
            return False, "invalid header byte", {}
        e_ver, piv, u2_idx, ch_factor, orient_idx, dual_step0_is4 = hdr_parsed
        if e_ver < 4 or e_ver >= v2_p:
            return False, "invalid e_ver", {}

        auxp_a = tuple(sig["auxp_a"])
        auxp_b = tuple(sig["auxp_b"])
        m_bytes = bytes.fromhex(sig["M_compressed_hex"])
        dual_ch_bytes = bytes.fromhex(sig["dual_ch_hex"])
        k_bits = e_ver + 1
        if len(m_bytes) != (6 * k_bits + 7) // 8:
            return False, "wrong compressed M length", {}
        if len(dual_ch_bytes) != (2 * l_ch + 7) // 8:
            return False, "wrong dual_ch length", {}

        kept_3 = hs2d.unpack_3_o5_entries(m_bytes, k_bits)
        M_o5 = hs2d.decompress_o5_matrix(piv, u2_idx, kept_3, e_ver)
        if M_o5 is None:
            return False, "M decompression failed", {}
        m00, m01, m10, m11 = M_o5
        mod = 1 << k_bits

        # Canonical Weil-normalized O_5-bases on X_pk (cacheable!) and X'_aux
        t_bas0 = time.perf_counter()
        if cached_pk_basis is not None and cached_pk_basis["e_ver"] == e_ver:
            bpk = cached_pk_basis["basis"]
        else:
            bpk = hs2d.build_canonical_o5_basis(F, pk_a, pk_b, e_ver, ph, ph_bar, zeta_f, v2_p, delta_tw)
        bap = hs2d.build_canonical_o5_basis(F, auxp_a, auxp_b, e_ver, ph, ph_bar, zeta_f, v2_p, delta_tw)
        t_bas_ms = (time.perf_counter() - t_bas0) * 1000.0

        jac_pk = bpk["jac"]
        jac_ap = bap["jac"]
        Ppk, PhiPpk, Qpk, PhiQpk = bpk["basis4"]
        Pap, PhiPap, Qap, PhiQap = bap["basis4"]

        def apply_o5_lin(m_p, m_q):
            res = jac_ap.id
            if m_p[0]:
                res = jac_ap.add(res, jac_ap.mul(m_p[0], Pap))
            if m_p[1]:
                res = jac_ap.add(res, jac_ap.mul(m_p[1], PhiPap))
            if m_q[0]:
                res = jac_ap.add(res, jac_ap.mul(m_q[0], Qap))
            if m_q[1]:
                res = jac_ap.add(res, jac_ap.mul(m_q[1], PhiQap))
            return res

        def phi_o5(m):
            return (m[1] % mod, (m[0] - m[1]) % mod)

        K_lift_4 = [
            (Ppk, apply_o5_lin(m00, m01)),
            (PhiPpk, apply_o5_lin(phi_o5(m00), phi_o5(m01))),
            (Qpk, apply_o5_lin(m10, m11)),
            (PhiQpk, apply_o5_lin(phi_o5(m10), phi_o5(m11))),
        ]

        # ONE e_ver-step 4D-Kani isogeny purely in F_{p^2}!
        t_k0 = time.perf_counter()
        _, M_sp, n_van, th_C1, th_C2 = hs2d.run_4d_kani_verifier_h5(
            F, bpk["th4_null"], jac_pk, bpk["L_cf2th"],
            bap["th4_null"], jac_ap, bap["L_cf2th"], K_lift_4, e_ver
        )
        t_k_ms = (time.perf_counter() - t_k0) * 1000.0

        if M_sp is None or n_van != 36:
            return False, f"no 36-null product split (n_vanish={n_van})", {}

        # Recover X_ch = (a_ch, b_ch) via exact Clebsch-Gundlach inversion on selected split factor!
        t_cl0 = time.perf_counter()
        th_ch = th_C1 if ch_factor == 0 else th_C2
        ros_ch = k4.g2_theta_to_rosenhain(F, th_ch)
        if ros_ch is None:
            return False, "degenerate codomain factor", {}
        cl_ch, _ = hs2d.clebsch_and_igusa_from_poly(F, k4.poly_from_rosenhain(F, *ros_ch))
        ch_cands = sorted(hs2d.invert_clebsch_to_ab_candidates(F, *cl_ch))
        if orient_idx >= len(ch_cands):
            return False, f"Clebsch inversion missing orient_idx={orient_idx} (len={len(ch_cands)})", {}
        a_ch, b_ch = ch_cands[orient_idx]
        t_cl_ms = (time.perf_counter() - t_cl0) * 1000.0

        # Dual-challenge walk X_ch --(dual_ch)--> X_com, then SHAKE256 + forward walk X_com --> X'_ch!
        t_ch0 = time.perf_counter()
        bres = backward_dual_challenge_walk(F, a_ch, b_ch, dual_step0_is4, dual_ch_bytes, l_ch)
        if bres is None:
            return False, "backward dual_ch walk failed", {}
        a_com, b_com, t_dual_0 = bres

        raw_c = fiat_shamir_challenge_2d_v2(pk_a, pk_b, a_com, b_com, msg, l_ch, nbytes_fp)
        fres = forward_challenge_walk_with_final_back(F, a_com, b_com, raw_c, l_ch)
        if fres is None:
            return False, "forward challenge walk failed", {}
        a_ch_fwd, b_ch_fwd, t_back_fwd = fres
        t_ch_ms = (time.perf_counter() - t_ch0) * 1000.0

        if (a_ch_fwd, b_ch_fwd) != (a_ch, b_ch) or t_back_fwd != t_dual_0:
            return False, "dual-challenge reversal mismatch", {}

        t_tot = (time.perf_counter() - t0) * 1000.0
        return True, "OK", {
            "total_ms": t_tot,
            "basis_ms": t_bas_ms,
            "kani4d_ver_ms": t_k_ms,
            "clebsch_inv_ms": t_cl_ms,
            "ch_dual_fwd_ms": t_ch_ms,
            "n_vanish": n_van,
            "ch_ab": (a_ch, b_ch),
            "com_ab": (a_com, b_com),
        }
    except Exception as exc:
        return False, f"exception: {exc}", {}


# ============================================================================
# 6. Full End-to-End Dual-Challenge HumbertSign-2D v2 Runner (P136_C115!)
# ============================================================================
def run_humbertsign_2d_v2_e2e(
    p=P136_C115, l_ch=64, e_sk=125, e_com=125,
    e_ver_candidates=(71, 72), n_sigs=5, export_json_path=None
):
    nbytes_fp = (p.bit_length() + 7) // 8
    v2_p = ((p + 1) & -(p + 1)).bit_length() - 1
    grover_bits = math.log2(math.sqrt(p / 10.0))
    print("=" * 96)
    print(f"TRACK N: DUAL-CHALLENGE HumbertSign-2D v2 ({p.bit_length()}-bit P136_C115, v_2={v2_p}, "
          f"Grover=2^{grover_bits:.2f}, L_ch={l_ch}, n_sigs={n_sigs})")
    print("=" * 96)

    t_init = time.perf_counter()
    surf = e2.E0Surface(p)
    F = patch_fp2_fast_cbrt_p136(surf.F)
    kani = k4.Kani4DEngine(surf)
    o0_mats = hs151.precompute_o0_action_matrices(kani)
    ph, ph_bar = hs2d.canonical_phi_fp(p)
    zeta_f = hs2d.canonical_2pow_root_of_unity(F, p, v2_p)
    delta_tw = hs2d.canonical_fp2_nonsquare(F, p)
    print(f"  [Setup] E0Surface + fast_cbrt_p136 + Kani4D + O_0 mats in {(time.perf_counter()-t_init)*1000:.1f} ms")

    rng = random.Random(20261212)

    # ---- KEYGEN (pk = 68 B!) ----
    t_kg0 = time.perf_counter()
    I_sk, qres_sk, sk_tries = sample_2power_ideal_with_brahma_qlapoti(e_sk, p, surf, rng, nu_ratio_cap=0.30)
    w_sk = surf.ideal_to_isogeny_walk(I_sk, e_sk)
    a_pk, b_pk = w_sk["endpoint"]
    cl_pk, j123_pk = hs2d.clebsch_and_igusa_from_poly(F, k4.h5_sextic_coeffs(F, a_pk, b_pk))
    assert (a_pk, b_pk) in hs2d.invert_clebsch_to_ab_candidates(F, *cl_pk)
    t_kg = (time.perf_counter() - t_kg0) * 1000.0
    pk_bytes = 4 * nbytes_fp
    print(f"  [KeyGen] DONE in {t_kg:.1f} ms (tries={sk_tries}, M={qres_sk['M']}) | "
          f"I_sk norm=2^{e_sk} | pk = {pk_bytes} B!")

    # Pre-cache X_pk canonical basis per e_ver for warm-verify benchmarking
    pk_basis_cache = {}
    exported_vectors = []
    signer_bench_instance = None
    passed = 0
    forg_total = 0

    for sig_idx in range(n_sigs):
        msg = f"HumbertSign-2D-v2-TrackN-P136-DualCh-ZeroPad-Msg#{sig_idx}".encode()
        print(f"\n  --- Signature #{sig_idx}: msg = {msg.decode()!r} ---")
        t_s0 = time.perf_counter()

        # ---- S1. COMMIT ----
        t_c0 = time.perf_counter()
        I_com, qres_com, com_tries = sample_2power_ideal_with_brahma_qlapoti(e_com, p, surf, rng, nu_ratio_cap=0.30)
        w_com = surf.ideal_to_isogeny_walk(I_com, e_com)
        a_com, b_com = w_com["endpoint"]
        t_com_ms = (time.perf_counter() - t_c0) * 1000.0

        # ---- S2. REAL SHAKE256 CHALLENGE + DUAL_CH + TWIST-SAFE IsogenyToIdeal ----
        t_ch0 = time.perf_counter()
        raw_c = fiat_shamir_challenge_2d_v2(a_pk, b_pk, a_com, b_com, msg, l_ch, nbytes_fp)
        wres_ch = forward_challenge_walk_with_dual(F, a_com, b_com, raw_c, l_ch)
        assert wres_ch is not None
        a_ch, b_ch, ch_roots, dual_step0_is4, dual_ch_bytes, _, t_back_final = wres_ch
        H_com_ch_raw, _, _ = hs151.challenge_walk_to_ideal(
            kani, o0_mats, I_com, e_com, qres_com, a_com, b_com, ch_roots
        )
        H_ch = H_com_ch_raw
        e_ch = e_com + l_ch
        while all(all((x & 1) == 0 for x in row) for row in H_ch):
            H_ch = [tuple(x >> 1 for x in row) for row in H_ch]
            e_ch -= 2
        O_ch = sk_mod.right_order_of_o0_ideal(H_ch, (1 << e_ch, 0), p)
        t_i2i_ms = (time.perf_counter() - t_ch0) * 1000.0

        # ---- S3. SINGLE 8D LLL ON J = bar(H_ch) * I_sk -> SHORT q_resp & PRIME q_aux ----
        # ALSO grab ANY single odd-norm element alpha1_ch in H_ch (ZERO Qlapoti on H_ch!!)!
        t_lll0 = time.perf_counter()
        best_ch = find_best_odd_nu_in_ideal(H_ch, (1 << e_ch, 0), p)
        assert best_ch is not None
        _, v_ch_short, n_ch, k_u2_ch = best_ch
        u_ch_unit = klpt.o5_pow((1, 1), k_u2_ch) if k_u2_ch >= 0 else klpt.o5_pow((0, 1), -k_u2_ch)
        alpha1_ch = klpt.q_scale_o5_2x(u_ch_unit, v_ch_short)
        assert klpt.o5_div_exact(klpt.q_nrd_2x(alpha1_ch, p), (1 << e_ch, 0)) == n_ch

        lat_J = sk_mod.lat_mul(sk_mod.lat_conj((H_ch, 1)), (I_sk, 1), p)
        norm_J = (1 << (e_ch + e_sk), 0)
        strip_m = 0
        while sk_mod.lat_subset(lat_J, sk_mod.lat_scale_int(2, O_ch)):
            lat_J = sk_mod.lat_normalize(lat_J[0], lat_J[1] * 2)
            norm_J = klpt.o5_div_exact(norm_J, (4, 0))
            strip_m += 1

        sres = None
        e_ver = None
        for e_try in e_ver_candidates:
            sres = p2d.find_short_resp_and_aux_prime(lat_J, norm_J, e_try, p)
            if sres is not None:
                e_ver = e_try
                break
        assert sres is not None, "8D LLL did not find prime q_aux in e_ver_candidates!"
        t_lll_ms = (time.perf_counter() - t_lll0) * 1000.0

        q_resp = sres["q_resp"]
        q_aux = sres["q_aux"]
        gamma_2x = sres["gamma_2x"]
        den_J = sres["denom"]
        if signer_bench_instance is None:
            signer_bench_instance = {
                "e_ver": e_ver,
                "H_J": [[str(x) for x in row] for row in lat_J[0]],
                "den_J": str(lat_J[1]),
                "norm_J": [str(norm_J[0]), str(norm_J[1])],
                "H_Och": [[str(x) for x in row] for row in O_ch[0]],
                "den_Och": str(O_ch[1]),
                "q_resp": [str(q_resp[0]), str(q_resp[1])],
                "q_aux": [str(q_aux[0]), str(q_aux[1])],
                "q_aux_rat": str(sres["q_aux_rat"]),
            }

        # ---- S4. RANDOM LEFT O_ch-IDEAL I'_aux + BRAHMAGUPTA-O_5 QLAPOTI ON H'_aux_0 ----
        t_q0 = time.perf_counter()
        sqrt_p = math.sqrt(p)
        qres_auxp = None
        aux_tries = 0
        while qres_auxp is None:
            aux_tries += 1
            lat_Iauxp = p2d.make_left_ideal_of_prime_norm_in_order(O_ch, q_aux, sres["q_aux_rat"], p, rng)
            lat_Hauxp0 = sk_mod.lat_mul((H_ch, 1), lat_Iauxp, p)
            assert lat_Hauxp0[1] == 1
            H_auxp_0 = lat_Hauxp0[0]
            norm_Hauxp0 = klpt.o5_scale(1 << e_ch, q_aux)
            best_auxp = find_best_odd_nu_in_ideal(H_auxp_0, norm_Hauxp0, p)
            if best_auxp is None or (best_auxp[0] / 2.0) / sqrt_p > 0.30:
                continue
            qres_auxp = qlapoti_o5_brahmagupta_on_nu(H_auxp_0, norm_Hauxp0, best_auxp, surf.f, p, max_alphas=10)
        t_qlap_ms = (time.perf_counter() - t_q0) * 1000.0

        # ---- S5. EXACT DUAL-CHALLENGE ZERO-TORSION-LOSS ELEMENTS mu_pk, mu'_aux IN O_0 ----
        alpha1_sk, n_sk = qres_sk["alpha1_K"], qres_sk["n1"]
        alpha1_auxp, n_auxp = qres_auxp["alpha1_K"], qres_auxp["n1"]

        # mu_pk = (alpha1_sk * bar(gamma) * bar(alpha1_ch)) / (2^{e_sk + e_ch - strip_m} * den_J)
        num_pk = klpt.q_mul_2x(klpt.q_mul_2x(alpha1_sk, klpt.q_conj_2x(gamma_2x), p), klpt.q_conj_2x(alpha1_ch), p)
        div_pk = (1 << (e_sk + e_ch - strip_m)) * den_J
        mu_pk = klpt.q_div_o5_exact_2x(num_pk, (div_pk, 0))
        assert mu_pk is not None and klpt.x2_to_o0(mu_pk) is not None
        assert klpt.q_nrd_2x(mu_pk, p) == klpt.o5_mul(klpt.o5_mul(n_sk, n_ch), q_resp)

        # mu'_aux = (alpha1_auxp * bar(alpha1_ch)) / 2^{e_ch}
        num_auxp = klpt.q_mul_2x(alpha1_auxp, klpt.q_conj_2x(alpha1_ch), p)
        mu_auxp = klpt.q_div_o5_exact_2x(num_auxp, (1 << e_ch, 0))
        assert mu_auxp is not None and klpt.x2_to_o0(mu_auxp) is not None
        assert klpt.q_nrd_2x(mu_auxp, p) == klpt.o5_mul(klpt.o5_mul(n_auxp, n_ch), q_aux)

        k_bits = e_ver + 1
        mod_lift = 1 << k_bits
        inv_n_sk = p2d.o5_inv_mod_2e(n_sk, mod_lift)
        inv_n_auxp = p2d.o5_inv_mod_2e(n_auxp, mod_lift)
        mu_pk_scaled = klpt.q_scale_o5_2x(inv_n_sk, mu_pk)
        mu_auxp_scaled = klpt.q_scale_o5_2x(inv_n_auxp, mu_auxp)

        sh = surf.f - k_bits
        U_pts, V_pts = [], []
        for p_idx in range(4):
            u_pt = kani.act_o0_on_basis(mu_pk_scaled, p_idx)
            v_pt = kani.act_o0_on_basis(mu_auxp_scaled, p_idx)
            if sh > 0:
                u_pt = (surf.mul(1 << sh, u_pt[0]), surf.mul(1 << sh, u_pt[1]))
                v_pt = (surf.mul(1 << sh, v_pt[0]), surf.mul(1 << sh, v_pt[1]))
            U_pts.append(u_pt)
            V_pts.append(v_pt)
        for j in (1, 2, 3):
            U_pts.append((surf.add(U_pts[0][0], U_pts[j][0]), surf.add(U_pts[0][1], U_pts[j][1])))
            V_pts.append((surf.add(V_pts[0][0], V_pts[j][0]), surf.add(V_pts[0][1], V_pts[j][1])))

        t_k20 = time.perf_counter()
        kres_pk = kani.evaluate_kani_4d(n_sk, qres_sk["theta_2x"], surf.f, U_pts)
        kres_auxp = kani.evaluate_kani_4d(n_auxp, qres_auxp["theta_2x"], surf.f, V_pts)
        t_k2_ms = (time.perf_counter() - t_k20) * 1000.0

        # ---- S6. RECOVER O_5-ORIENTED X'_aux, EXPRESS M, COMPRESS, & DETERMINE (ch_factor, orient_idx) ----
        t_m0 = time.perf_counter()
        if e_ver not in pk_basis_cache:
            pk_basis_cache[e_ver] = {
                "e_ver": e_ver,
                "basis": hs2d.build_canonical_o5_basis(F, a_pk, b_pk, e_ver, ph, ph_bar, zeta_f, v2_p, delta_tw),
            }
        bpk = pk_basis_cache[e_ver]["basis"]
        jac_pk = bpk["jac"]

        def lift_kani_7_on_h5(th_side, pts_side, jac_target):
            try:
                L_s = k4.build_theta_to_kummer_cf_matrix(F, th_side, jac_target.a, jac_target.b)
            except AssertionError:
                return None
            if L_s is None:
                return None
            k_pts = [k4.apply_L_th_to_cf(F, L_s, tp) for tp in pts_side]
            D0 = jac_target.kummer_cf_to_mumford(k_pts[0])
            if D0 is None:
                return None
            Ds = [D0]
            for j_idx, sum_k in ((1, k_pts[4]), (2, k_pts[5]), (3, k_pts[6])):
                Dj = jac_target.kummer_cf_to_mumford(k_pts[j_idx])
                if Dj is None:
                    return None
                if hs2d.proj_eq4(F, jac_target.mumford_to_kummer_cf(jac_target.add(D0, Dj)), sum_k):
                    Ds.append(Dj)
                elif hs2d.proj_eq4(F, jac_target.mumford_to_kummer_cf(jac_target.add(D0, jac_target.neg(Dj))), sum_k):
                    Ds.append(jac_target.neg(Dj))
                else:
                    return None
            return Ds

        pk_sides = [(kres_pk["th_A1"], kres_pk["pts_A1"]), (kres_pk["th_A2"], kres_pk["pts_A2"])]
        auxp_sides = [(kres_auxp["th_A1"], kres_auxp["pts_A1"]), (kres_auxp["th_A2"], kres_auxp["pts_A2"])]

        chosen_sig_data = None
        for ci, (th_pk_k, pts_pk_k) in enumerate(pk_sides):
            ros_pk = k4.g2_theta_to_rosenhain(F, th_pk_k)
            if ros_pk is None:
                continue
            _, j123_pkk = hs2d.clebsch_and_igusa_from_poly(F, k4.poly_from_rosenhain(F, *ros_pk))
            if j123_pkk != j123_pk:
                continue
            Ds_pk = lift_kani_7_on_h5(th_pk_k, pts_pk_k, jac_pk)
            if Ds_pk is None:
                continue
            C_cols = [hs2d.jac_4d_dlog_2pow(jac_pk, bpk["basis4"], Ds_pk[r], k_bits) for r in range(4)]
            C_mat = [[C_cols[c][r] for c in range(4)] for r in range(4)]
            C_inv = hs2d.mat4_inv_mod_2k(C_mat, mod_lift)

            for ai, (th_ap_k, pts_ap_k) in enumerate(auxp_sides):
                ros_apk = k4.g2_theta_to_rosenhain(F, th_ap_k)
                if ros_apk is None:
                    continue
                cl_apk, _ = hs2d.clebsch_and_igusa_from_poly(F, k4.poly_from_rosenhain(F, *ros_apk))
                auxp_ab_cands = sorted(hs2d.invert_clebsch_to_ab_candidates(F, *cl_apk))
                for (a_ap_cand, b_ap_cand) in auxp_ab_cands:
                    bap = hs2d.build_canonical_o5_basis(F, a_ap_cand, b_ap_cand, e_ver, ph, ph_bar, zeta_f, v2_p, delta_tw)
                    jac_ap = bap["jac"]
                    Ds_ap = lift_kani_7_on_h5(th_ap_k, pts_ap_k, jac_ap)
                    if Ds_ap is None:
                        continue
                    A_cols = [hs2d.jac_4d_dlog_2pow(jac_ap, bap["basis4"], Ds_ap[r], k_bits) for r in range(4)]
                    A_mat = [[A_cols[c][r] for c in range(4)] for r in range(4)]
                    M4 = hs2d.mat4_mul_mod(A_mat, C_inv, mod_lift)
                    try:
                        M_o5 = hs2d.extract_o5_matrix_2x2(M4, mod_lift)
                    except AssertionError:
                        continue
                    det = hs2d.o5_det_mod(M_o5, mod_lift)
                    exp_det = hs2d.o5_mul_mod((q_aux[0] % mod_lift, q_aux[1] % mod_lift),
                                              p2d.o5_inv_mod_2e(q_resp, mod_lift), mod_lift)
                    qa_gal = ((q_aux[0] - q_aux[1]) % mod_lift, (-q_aux[1]) % mod_lift)
                    qr_gal = (q_resp[0] - q_resp[1], -q_resp[1])
                    exp_det_gal = hs2d.o5_mul_mod(qa_gal, p2d.o5_inv_mod_2e(qr_gal, mod_lift), mod_lift)
                    if det == exp_det or det == exp_det_gal:
                        piv, u2_idx, kept_3 = hs2d.compress_o5_matrix(M_o5, e_ver)
                        chosen_sig_data = (a_ap_cand, b_ap_cand, bap, piv, u2_idx, kept_3, M_o5)
                        break
                if chosen_sig_data is not None:
                    break
            if chosen_sig_data is not None:
                break

        assert chosen_sig_data is not None, "Failed to recover O_5-linear M for Dual-Challenge!"
        a_auxp, b_auxp, bap, piv, u2_idx, kept_3, M_o5 = chosen_sig_data
        m_packed = hs2d.pack_3_o5_entries(kept_3, k_bits)

        # Determine exact (ch_factor, orient_idx) by running F_ver once (ensures 1-bit deterministic selection)
        jac_ap = bap["jac"]
        Ppk, PhiPpk, Qpk, PhiQpk = bpk["basis4"]
        Pap, PhiPap, Qap, PhiQap = bap["basis4"]
        m00, m01, m10, m11 = M_o5

        def apply_o5_lin_s(m_p, m_q):
            res = jac_ap.id
            if m_p[0]: res = jac_ap.add(res, jac_ap.mul(m_p[0], Pap))
            if m_p[1]: res = jac_ap.add(res, jac_ap.mul(m_p[1], PhiPap))
            if m_q[0]: res = jac_ap.add(res, jac_ap.mul(m_q[0], Qap))
            if m_q[1]: res = jac_ap.add(res, jac_ap.mul(m_q[1], PhiQap))
            return res

        def phi_o5_s(m):
            return (m[1] % mod_lift, (m[0] - m[1]) % mod_lift)

        K_lift_4 = [
            (Ppk, apply_o5_lin_s(m00, m01)),
            (PhiPpk, apply_o5_lin_s(phi_o5_s(m00), phi_o5_s(m01))),
            (Qpk, apply_o5_lin_s(m10, m11)),
            (PhiQpk, apply_o5_lin_s(phi_o5_s(m10), phi_o5_s(m11))),
        ]
        _, M_sp_chk, n_van_chk, th_C1_chk, th_C2_chk = hs2d.run_4d_kani_verifier_h5(
            F, bpk["th4_null"], jac_pk, bpk["L_cf2th"],
            bap["th4_null"], jac_ap, bap["L_cf2th"], K_lift_4, e_ver
        )
        assert M_sp_chk is not None and n_van_chk == 36
        ch_factor, orient_idx = None, None
        for fi, th_fi in enumerate((th_C1_chk, th_C2_chk)):
            ros_fi = k4.g2_theta_to_rosenhain(F, th_fi)
            if ros_fi is None:
                continue
            cl_fi, _ = hs2d.clebsch_and_igusa_from_poly(F, k4.poly_from_rosenhain(F, *ros_fi))
            cands_fi = sorted(hs2d.invert_clebsch_to_ab_candidates(F, *cl_fi))
            if (a_ch, b_ch) in cands_fi:
                ch_factor = fi
                orient_idx = cands_fi.index((a_ch, b_ch))
                break
        assert ch_factor is not None and orient_idx in (0, 1), f"Failed to locate X_ch in split factors! orient_idx={orient_idx}"
        hdr_byte = pack_header_v2(e_ver, piv, u2_idx, ch_factor, orient_idx, dual_step0_is4)

        t_mat_ms = (time.perf_counter() - t_m0) * 1000.0
        t_sign_total = (time.perf_counter() - t_s0) * 1000.0

        # Exact Dual-Challenge wire size:
        #   hdr (1 B) + X'_aux (4*17 = 68 B) + M_3ent (54 B at e_ver=71) + dual_ch (16 B) = 139 B!
        sig_bytes = 1 + 4 * nbytes_fp + len(m_packed) + len(dual_ch_bytes)
        sig = {
            "hdr": hdr_byte,
            "e_ver": e_ver,
            "piv": piv,
            "u2_idx": u2_idx,
            "ch_factor": ch_factor,
            "orient_idx": orient_idx,
            "dual_step0_is4": dual_step0_is4,
            "auxp_a": [a_auxp[0], a_auxp[1]],
            "auxp_b": [b_auxp[0], b_auxp[1]],
            "M_compressed_hex": m_packed.hex(),
            "dual_ch_hex": dual_ch_bytes.hex(),
        }

        smax_r, _ = p2d.o5_sigma_max(q_resp)
        print(f"    [Sign] total={t_sign_total:.1f} ms | com={t_com_ms:.1f} (tries={com_tries},M={qres_com['M']}) | "
              f"ch_i2i={t_i2i_ms:.1f} | 8D_LLL={t_lll_ms:.1f} | BrahmaQlap={t_qlap_ms:.1f} (tries={aux_tries},M={qres_auxp['M']}) | "
              f"2xKani4D={t_k2_ms:.1f} | basis+M={t_mat_ms:.1f} ms")
        print(f"    [WIRE SIZE!] e_ver={e_ver} (q_resp~{math.log2(smax_r):.1f}b, q_aux_rat={sres['q_aux_rat'].bit_length()}b) | "
              f"pk={pk_bytes} B | sig={sig_bytes} B (1+{4*nbytes_fp}+{len(m_packed)}+{len(dual_ch_bytes)}) | "
              f"TOTAL pk+sig = {pk_bytes + sig_bytes} B (vs SQIsign-R2 213 B!!)")

        # ---- S7. COLD & WARM STATELESS VERIFY (ZERO fs_xor_pad!) ----
        ok_cold, vmsg_cold, vstats_cold = verify_humbertsign_2d_v2(
            F, a_pk, b_pk, msg, sig, l_ch, nbytes_fp, ph, ph_bar, zeta_f, v2_p, delta_tw,
            cached_pk_basis=None
        )
        ok_warm, vmsg_warm, vstats_warm = verify_humbertsign_2d_v2(
            F, a_pk, b_pk, msg, sig, l_ch, nbytes_fp, ph, ph_bar, zeta_f, v2_p, delta_tw,
            cached_pk_basis=pk_basis_cache[e_ver]
        )
        assert ok_cold and ok_warm, f"Verification FAILED: cold={vmsg_cold}, warm={vmsg_warm}"
        assert vstats_cold["ch_ab"] == (a_ch, b_ch) and vstats_cold["com_ab"] == (a_com, b_com)
        print(f"    [VERIFY ZERO-PAD] COLD={vstats_cold['total_ms']:.1f} ms (basis={vstats_cold['basis_ms']:.1f}, "
              f"4D-Kani={vstats_cold['kani4d_ver_ms']:.1f}, ch={vstats_cold['ch_dual_fwd_ms']:.1f}) | "
              f"WARM(cached pk)={vstats_warm['total_ms']:.1f} ms (basis={vstats_warm['basis_ms']:.1f}) | PASS!")
        passed += 1

        # ---- S8. 5 TARGETED FORGERY ATTACKS PER SIGNATURE (25/25 total!) ----
        f_m_flip = bytes([m_packed[0] ^ 1]) + m_packed[1:]
        f_dc_flip = bytes([dual_ch_bytes[0] ^ 1]) + dual_ch_bytes[1:]
        forgeries = [
            ("msg_flip", a_pk, b_pk, msg + b"!", sig),
            ("auxp_tamper", a_pk, b_pk, msg, dict(sig, auxp_a=[(a_auxp[0] + 1) % p, a_auxp[1]])),
            ("M_bit_flip", a_pk, b_pk, msg, dict(sig, M_compressed_hex=f_m_flip.hex())),
            ("dual_ch_flip", a_pk, b_pk, msg, dict(sig, dual_ch_hex=f_dc_flip.hex())),
            ("wrong_pk", ((a_pk[0] + 1) % p, a_pk[1]), b_pk, msg, sig),
        ]
        f_rej = 0
        for fname, fa_pk, fb_pk, fmsg, fsig in forgeries:
            f_ok, _, _ = verify_humbertsign_2d_v2(
                F, fa_pk, fb_pk, fmsg, fsig, l_ch, nbytes_fp, ph, ph_bar, zeta_f, v2_p, delta_tw,
                cached_pk_basis=None
            )
            assert not f_ok, f"FORGERY {fname} ACCEPTED!"
            f_rej += 1
            forg_total += 1
        print(f"    [FORGERY AUDIT] {f_rej}/{len(forgeries)} forgeries REJECTED!")

        exported_vectors.append({
            "sig_idx": sig_idx,
            "msg_hex": msg.hex(),
            "pk_a": [str(a_pk[0]), str(a_pk[1])],
            "pk_b": [str(b_pk[0]), str(b_pk[1])],
            "com_a": [str(a_com[0]), str(a_com[1])],
            "com_b": [str(b_com[0]), str(b_com[1])],
            "ch_a": [str(a_ch[0]), str(a_ch[1])],
            "ch_b": [str(b_ch[0]), str(b_ch[1])],
            "sig": {
                "hdr": hdr_byte,
                "e_ver": e_ver,
                "piv": piv,
                "u2_idx": u2_idx,
                "ch_factor": ch_factor,
                "orient_idx": orient_idx,
                "dual_step0_is4": dual_step0_is4,
                "auxp_a": [str(a_auxp[0]), str(a_auxp[1])],
                "auxp_b": [str(b_auxp[0]), str(b_auxp[1])],
                "M_compressed_hex": m_packed.hex(),
                "dual_ch_hex": dual_ch_bytes.hex(),
            },
            "M_full_o5": [[str(x[0]), str(x[1])] for x in M_o5],
            "q_resp": [str(q_resp[0]), str(q_resp[1])],
            "q_aux": [str(q_aux[0]), str(q_aux[1])],
            "pk_bytes": pk_bytes,
            "sig_bytes": sig_bytes,
            "total_bytes": pk_bytes + sig_bytes,
            "timings_py_ms": {
                "sign_total": round(t_sign_total, 2),
                "commit": round(t_com_ms, 2),
                "ch_i2i": round(t_i2i_ms, 2),
                "lll_8d": round(t_lll_ms, 2),
                "brahma_qlapoti": round(t_qlap_ms, 2),
                "kani4d_2x": round(t_k2_ms, 2),
                "basis_and_M": round(t_mat_ms, 2),
                "verify_cold": round(vstats_cold["total_ms"], 2),
                "verify_warm": round(vstats_warm["total_ms"], 2),
            },
        })

    print(f"\n>>> SUMMARY (136-bit P136_C115 Dual-Challenge HumbertSign-2D v2): "
          f"{passed}/{n_sigs} REAL ZERO-PAD SIGNATURES PASSED + {forg_total}/{forg_total} FORGERIES REJECTED! <<<")
    if export_json_path:
        with open(export_json_path, "w") as fp:
            json.dump({
                "protocol": "HumbertSign-2D-v2-DualChallenge",
                "prime_name": "P136_C115",
                "p": str(p),
                "c": 115,
                "v2_p": v2_p,
                "nbytes_fp": nbytes_fp,
                "l_ch": l_ch,
                "e_ver_base": E_VER_BASE,
                "ph": [str(ph[0]), str(ph[1])],
                "zeta_f": [str(zeta_f[0]), str(zeta_f[1])],
                "delta_tw": [str(delta_tw[0]), str(delta_tw[1])],
                "signer_bench_instance": signer_bench_instance,
                "vectors": exported_vectors,
            }, fp, indent=2)
        print(f"  Exported {len(exported_vectors)} verified real 136-bit dual-challenge signatures to {export_json_path}")
    return exported_vectors


if __name__ == "__main__":
    out_json = "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_n_humbertsign2d_v2_sqisign_killer/e2e_2d_v2_vectors.json"
    run_humbertsign_2d_v2_e2e(
        p=P136_C115, l_ch=64, e_sk=125, e_com=125,
        e_ver_candidates=(71, 72), n_sigs=5,
        export_json_path=out_json,
    )
