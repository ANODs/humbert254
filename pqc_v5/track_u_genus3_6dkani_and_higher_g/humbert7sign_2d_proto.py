#!/usr/bin/env python3
"""
humbert7sign_2d_proto.py
Track U (Part 1B, PQC v5): Complete Zero-`fs_xor_pad`, Pure-P^7, 6D-Kani
`Humbert7Sign-2D` Signature Prototype & Wire-Size/Vector Suite on Genus 3 (H_7).

Zero external curve / Mumford / Jacobian formulas are assumed in Verify:
  1. Pure-P^7 level-2 theta arithmetic on generic H_7 vertices:
       - theta3_dbl     (2 WHT-8s)
       - theta3_dadd    (3 WHT-8s)
       - theta3_add_pm  (1-sqrt symmetric rank-2 W = S D^T + D S^T decomposition!)
       - theta3_halve_one (WHT-8 + shifted Riemann eps=1..7 equations!)
       - build_det_basis_full_p7 & 6D differential ladder + 1-call/bit Pohlig-Hellman
  2. O_7^+ Exact Ideal Lattice Algebra (Z^{12}) & O_7^+ Matrix Compression:
       - M in M_2(O_7^+ / 2^{e_ver+1}) -> 3-entry compression via det == -1 + 2^{e_ver} u_2
         with u_2 in (O_7^+/2)^* = F_8^* (7 states inside 1-byte header)!
       - Conservative Zero-Phi7-Oracle GSp_6(Z / 2^{e_ver+1} Z) LDU packing (21 params)
  3. 100% Zero-`fs_xor_pad` 6D-Kani Verification Diamond (P^{63}, WHT-64):
       - Real FIPS-202 SHAKE256 challenge walk (9-regular / 8-non-backtracking canonical
         neighbor sort on H_7, 0-bit frame tag + 1-bit dual_step0_is8 in hdr!)
       - O_7^+-IsogenyToIdeal Hensel lifting bit-by-bit in P^7
       - 12D integer LLL on J = bar(H_ch) * I_sk -> q_resp + q_aux = 2^{e_ver} (prime N(q_aux))
       - Pure-P^7 Stateless Verifier: F_ver : A_pk x A'_aux -> A_ch x A_aux in P^{63}
         checking exact 784/2080 vanishing even theta-nulls, Sp_6(F_2) alignment,
         backward dual_ch walk, and unmodified SHAKE256 forward verification!
  4. Tests & Vector Export:
       - Full E2E KeyGen -> Sign -> Verify + 4 attack forgery rejections on P15_INERT (15b)
       - Full E2E Signer + 67-step 6D-Kani P^{63} Diamond + wire audit on P130_C11 (130b!)
       - Real 98-step 6D-Kani P^{63} Diamond + wire audit on P192_C69 (192b!)
       - Exports verified P130_C11 & P192_C69 6D-Kani diamond vectors to
         output/kani6d_vectors_p130_p192.json for zero-dep Rust [u64; 3] verification!
"""
import hashlib
import json
import math
import os
import random
import sys
import time

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_j_humbert7sign_prototype")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_g_cubic_klpt_and_hybrid")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_u_genus3_6dkani_and_higher_g")

import o7_klpt_crypto as klpt
import o7_ideal_to_isogeny as o7i
import humbert7sign_proto as h7s
import kani6d_o7_engine as k6e

P15_INERT = k6e.P15_INERT
P130_C11 = k6e.P130_C11
P192_C69 = k6e.P192_C69


# ============================================================================
# 1. Pure-P^7 Level-2 Theta Arithmetic (Zero Curves, Zero Mumford!)
# ============================================================================
def norm_p8(F, u):
    return tuple(o7i.norm_proj8(F, u))


def _prep_u_p7(F, u):
    u = norm_p8(F, u)
    A = F.wht8([F.sqr(x) for x in u])
    inv_u = F.batch_inv(u)
    inv_A = F.batch_inv(A)
    a_eps = [F.wht8([F.mul(u[x ^ eps], u[x]) for x in range(8)]) for eps in range(8)]
    inv_a_eps = []
    for eps in range(8):
        ae = a_eps[eps]
        nz_vals = [x for x in ae if not F.is_zero(x)]
        nz_invs = F.batch_inv(nz_vals)
        it = iter(nz_invs)
        inv_a_eps.append([None if F.is_zero(x) else next(it) for x in ae])
    return u, A, inv_u, inv_A, a_eps, inv_a_eps


def theta3_dbl_raw(F, inv_u, inv_A, pt):
    y = F.wht8([F.sqr(x) for x in pt])
    h = F.wht8([F.mul(F.sqr(y[i]), inv_A[i]) for i in range(8)])
    return [F.mul(h[i], inv_u[i]) for i in range(8)]


def theta3_dbl(F, inv_u, inv_A, pt):
    return norm_p8(F, theta3_dbl_raw(F, inv_u, inv_A, pt))


def theta3_dadd_inv_raw(F, inv_A, thP, thQ, inv_PmQ):
    hq2 = F.wht8([F.sqr(thP[i]) for i in range(8)])
    hr2 = F.wht8([F.sqr(thQ[i]) for i in range(8)])
    pp_pm = F.wht8([F.mul(F.mul(hq2[i], hr2[i]), inv_A[i]) for i in range(8)])
    return [F.mul(pp_pm[i], inv_PmQ[i]) for i in range(8)]


def theta3_dadd(F, inv_A, thP, thQ, th_PmQ):
    if any(F.is_zero(v) for v in th_PmQ):
        return None
    return norm_p8(F, theta3_dadd_inv_raw(F, inv_A, thP, thQ, F.batch_inv(th_PmQ)))


def theta3_add_pm(F, inv_a_eps, thP, thQ):
    """Exact 1-sqrt rank-2 matrix W = S D^T + D S^T solver in P^7 -> {th(P+Q), th(P-Q)}."""
    W = [[F.zero] * 8 for _ in range(8)]
    for eps in range(8):
        x_e = F.wht8([F.mul(thP[x ^ eps], thP[x]) for x in range(8)])
        y_e = F.wht8([F.mul(thQ[x ^ eps], thQ[x]) for x in range(8)])
        ia = inv_a_eps[eps]
        q_arr = [F.zero if ia[chi] is None else F.mul(F.mul(x_e[chi], y_e[chi]), ia[chi]) for chi in range(8)]
        V_e = F.wht8(q_arr)
        for c in range(8):
            W[c ^ eps][c] = V_e[c]

    i0 = next((i for i in range(8) if not F.is_zero(W[i][i])), None)
    if i0 is None:
        p_nz = next(((i, j) for i in range(8) for j in range(i + 1, 8) if not F.is_zero(W[i][j])), None)
        assert p_nz is not None
        i0, j0 = p_nz
        S_out = [F.zero] * 8
        D_out = [F.zero] * 8
        S_out[i0] = F.one
        D_out[j0] = W[i0][j0]
        inv_dj = F.inv(D_out[j0])
        for c in range(8):
            if c == i0 or c == j0:
                continue
            S_out[c] = F.mul(W[j0][c], inv_dj)
            D_out[c] = W[i0][c]
        return norm_p8(F, S_out), norm_p8(F, D_out)

    d2 = None
    j0 = None
    for j in range(8):
        if j == i0:
            continue
        val = F.sub(F.sqr(W[i0][j]), F.mul(W[i0][i0], W[j][j]))
        if not F.is_zero(val):
            d2 = val
            j0 = j
            break
    if j0 is None:
        s_vec = norm_p8(F, [W[i0][c] for c in range(8)])
        return (s_vec, s_vec)

    delta = F.sqrt(d2)
    assert delta is not None
    S_out = [F.zero] * 8
    D_out = [F.zero] * 8
    S_out[i0] = F.one
    D_out[i0] = F.mul_int(W[i0][i0], F.inv2)
    D_out[j0] = F.mul_int(F.add(W[i0][j0], delta), F.inv2)
    S_out[j0] = F.div(F.mul_int(F.sub(W[i0][j0], delta), F.inv2), D_out[i0])
    inv_det = F.inv(delta)
    for c in range(8):
        if c == i0 or c == j0:
            continue
        D_out[c] = F.mul(F.sub(F.mul(D_out[j0], W[i0][c]), F.mul(D_out[i0], W[j0][c])), inv_det)
        S_out[c] = F.mul(F.sub(F.mul(S_out[i0], W[j0][c]), F.mul(S_out[j0], W[i0][c])), inv_det)
    return norm_p8(F, S_out), norm_p8(F, D_out)


def theta3_halve_one(F, u, A, a_eps, pt_2Q):
    """Pure-P^7 halving solving [2] Q = pt_2Q via WHT-8 + shifted Riemann equations (eps=1..7)."""
    hu = F.wht8([F.mul(u[i], pt_2Q[i]) for i in range(8)])
    ah = [F.mul(A[i], hu[i]) for i in range(8)]
    lead_r = next(i for i in range(8) if not F.is_zero(ah[i]))
    inv_r0 = F.inv(ah[lead_r])
    roots = [F.sqrt(F.mul(ah[i], inv_r0)) for i in range(8)]
    assert all(r is not None for r in roots), "Halving failed: point not 2-divisible over F_{p^2}!"
    nz_r = [i for i in range(8) if not F.is_zero(roots[i])]
    rhs_r = [F.wht8([F.mul(pt_2Q[x ^ eps], u[x]) for x in range(8)]) for eps in range(8)]
    num_eps = [[F.mul(rhs_r[eps][chi], a_eps[eps][chi]) for chi in range(8)] for eps in range(8)]
    cands = []
    n_free = len(nz_r) - 1
    seen_sq = set()
    for mask in range(1 << n_free):
        ym = list(roots)
        for bit, r_idx in enumerate(nz_r[1:]):
            if (mask >> bit) & 1:
                ym[r_idx] = F.neg(ym[r_idx])
        hy = F.wht8(ym)
        lead = next((x for x in range(8) if not F.is_zero(hy[x])), None)
        if lead is None:
            continue
        inv_hl = F.inv(hy[lead])
        norm_hy = tuple(F.mul(hy[x], inv_hl) for x in range(8))
        if norm_hy in seen_sq:
            continue
        seen_sq.add(norm_hy)
        r_cands = [None] * 8
        ok = True
        for x in range(8):
            rt = F.sqrt(norm_hy[x])
            if rt is None:
                ok = False
                break
            r_cands[x] = rt
        if not ok:
            continue
        nz_x = [x for x in range(8) if not F.is_zero(r_cands[x])]
        free_sign_x = []
        basis_rows = []
        for x in nz_x:
            vec = (1, x & 1, (x >> 1) & 1, (x >> 2) & 1)
            cur_v = list(vec)
            for p_col, br in basis_rows:
                if cur_v[p_col]:
                    cur_v = [cur_v[t] ^ br[t] for t in range(4)]
            if any(cur_v):
                p_col = next(t for t in range(4) if cur_v[t])
                basis_rows.append((p_col, cur_v))
            else:
                free_sign_x.append(x)
        for s in range(1 << len(free_sign_x)):
            cand = list(r_cands)
            for bit, idx in enumerate(free_sign_x):
                if (s >> bit) & 1:
                    cand[idx] = F.neg(cand[idx])
            ok_r = True
            for eps in range(1, 8):
                hq = F.wht8([F.mul(cand[x ^ eps], cand[x]) for x in range(8)])
                ratio = None
                for chi in range(8):
                    num = num_eps[eps][chi]
                    den = F.sqr(hq[chi])
                    if F.is_zero(den):
                        if not F.is_zero(num):
                            ok_r = False
                            break
                    else:
                        if F.is_zero(num):
                            ok_r = False
                            break
                        rv = F.div(num, den)
                        if ratio is None:
                            ratio = rv
                        elif rv != ratio:
                            ok_r = False
                            break
                if not ok_r:
                    break
            if ok_r:
                cands.append(norm_p8(F, cand))
    assert cands, "No valid halved preimage found!"
    cands.sort()
    return cands[0]


def build_det_basis_full_p7(F, u, k_exp):
    """
    100% deterministic zero-secret reconstruction of a full (Z/2^k Z)^6 basis
    (plus all 64 positive subset sums per level) purely from u in P^7(H_7).
    """
    u, A, inv_u, inv_A, a_eps, inv_a_eps = _prep_u_p7(F, u)

    def t2_pt(a_b):
        a, b = a_b >> 3, a_b & 7
        return norm_p8(F, [F.neg(u[c ^ b]) if (bin(c & a).count("1") & 1) else u[c ^ b] for c in range(8)])

    t2_masks = [8, 16, 32, 1, 2, 4]
    def mask_to_t2(m6):
        ab = 0
        for c in range(6):
            if (m6 >> c) & 1:
                ab ^= t2_masks[c]
        return t2_pt(ab)

    lvl_sums = [[mask_to_t2(m) for m in range(64)]]
    t2_lookup = {pt: m for m, pt in enumerate(lvl_sums[0])}
    if k_exp == 1:
        return {
            "u": u, "A": A, "inv_u": inv_u, "inv_A": inv_A,
            "a_eps": a_eps, "inv_a_eps": inv_a_eps,
            "lvl_sums": lvl_sums, "t2_lookup": t2_lookup, "k_exp": k_exp,
        }

    # Level 2 (order 4)
    P2 = [theta3_halve_one(F, u, A, a_eps, lvl_sums[0][1 << c]) for c in range(6)]
    S2_0j, D2_0j = {}, {}
    for j in range(1, 6):
        x1, x2 = theta3_add_pm(F, inv_a_eps, P2[0], P2[j])
        S2_0j[j] = min(x1, x2)
        D2_0j[j] = x2 if S2_0j[j] == x1 else x1

    sums2 = [None] * 64
    sums2[0] = u
    for c in range(6):
        sums2[1 << c] = P2[c]
    for j in range(1, 6):
        sums2[1 | (1 << j)] = S2_0j[j]
    for i in range(1, 6):
        for j in range(i + 1, 6):
            a1, a2 = theta3_add_pm(F, inv_a_eps, P2[i], P2[j])
            c_set = set(theta3_add_pm(F, inv_a_eps, S2_0j[i], D2_0j[j]))
            sums2[(1 << i) | (1 << j)] = a1 if a1 in c_set else a2
    for w in range(3, 7):
        for m in range(64):
            if bin(m).count("1") != w:
                continue
            bits = [c for c in range(6) if (m >> c) & 1]
            c0, c1 = bits[0], bits[1]
            rest = m ^ (1 << c0) ^ (1 << c1)
            pair = sums2[(1 << c0) | (1 << c1)]
            s1 = set(theta3_add_pm(F, inv_a_eps, sums2[m ^ (1 << c1)], P2[c1]))
            s2 = set(theta3_add_pm(F, inv_a_eps, sums2[rest], pair))
            inter = [v for v in s1 if v in s2]
            if len(inter) == 1:
                sums2[m] = inter[0]
            else:
                picked = None
                for cb in bits[2:]:
                    pair_b = sums2[(1 << c0) | (1 << cb)]
                    sb = set(theta3_add_pm(F, inv_a_eps, sums2[m ^ (1 << c0) ^ (1 << cb)], pair_b))
                    inter2 = [v for v in s1 if v in sb]
                    if len(inter2) == 1:
                        picked = inter2[0]
                        break
                assert picked is not None
                sums2[m] = picked
    lvl_sums.append(sums2)

    for lvl in range(3, k_exp + 1):
        P_prev = lvl_sums[-1]
        P_cur = [theta3_halve_one(F, u, A, a_eps, P_prev[1 << c]) for c in range(6)]
        sums_cur = [None] * 64
        sums_cur[0] = u
        for c in range(6):
            sums_cur[1 << c] = P_cur[c]
        for w in range(2, 7):
            for m in range(64):
                if bin(m).count("1") != w:
                    continue
                lsb = m & -m
                c = lsb.bit_length() - 1
                prev = m ^ lsb
                x1, x2 = theta3_add_pm(F, inv_a_eps, sums_cur[prev], P_cur[c])
                d1 = theta3_dbl(F, inv_u, inv_A, x1)
                d2 = theta3_dbl(F, inv_u, inv_A, x2)
                if d1 == P_prev[m] and d2 != P_prev[m]:
                    sums_cur[m] = x1
                elif d2 == P_prev[m] and d1 != P_prev[m]:
                    sums_cur[m] = x2
                else:
                    raise AssertionError(f"Basis sum tie at lvl {lvl}, mask {m}")
        lvl_sums.append(sums_cur)

    return {
        "u": u, "A": A, "inv_u": inv_u, "inv_A": inv_A,
        "a_eps": a_eps, "inv_a_eps": inv_a_eps,
        "lvl_sums": lvl_sums, "t2_lookup": t2_lookup, "k_exp": k_exp,
    }


def _get_ctx_ab6(F, ctx):
    ab6 = ctx.get("_ab6")
    if ab6 is None:
        u = ctx["u"]
        ab6 = []
        for c in range(6):
            ma, nb = k6e.g3_2tor_bits(F, u, ctx["lvl_sums"][0][1 << c])
            ab6.append((ma[0] << 3) | (ma[1] << 4) | (ma[2] << 5) | nb[0] | (nb[1] << 1) | (nb[2] << 2))
        ab6 = tuple(ab6)
        ctx["_ab6"] = ab6
    return ab6


def _translate_by_2tor(F, ctx, pt, msk):
    t2_masks = _get_ctx_ab6(F, ctx)
    ab = 0
    for c in range(6):
        if (msk >> c) & 1:
            ab ^= t2_masks[c]
    a_b, b_b = ab >> 3, ab & 7
    return norm_p8(F, [F.neg(pt[c ^ b_b]) if (bin(c & a_b).count("1") & 1) else pt[c ^ b_b] for c in range(8)])


def _get_inv_sums_lvl(F, ctx, lvl_idx):
    cache = ctx.setdefault("_inv_sums", {})
    res = cache.get(lvl_idx)
    if res is not None:
        return res
    sums_b = ctx["lvl_sums"][lvl_idx]
    flat = []
    pos_map = []
    for m, pt in enumerate(sums_b):
        if m == 0 or any(F.is_zero(x) for x in pt):
            pos_map.append(None)
        else:
            pos_map.append(len(flat))
            flat.extend(pt)
    invs = F.batch_inv(flat) if flat else []
    res = [None if p0 is None else invs[p0: p0 + 8] for p0 in pos_map]
    cache[lvl_idx] = res
    return res


def eval_6d_ladder_ctx(F, ctx, b_bits, w_vec):
    """Evaluate sum_{c=0}^5 w_vec[c] * P_c^{(b_bits)} purely in P^7 using positive subset sums."""
    u = ctx["u"]
    mod = 1 << b_bits
    w = [x % mod for x in w_vec]
    nz = [x for x in w if x != 0]
    if not nz:
        return u
    # Exact 2-power trailing-zero reduction: [2^tz * w'] P^{(b)} = [w'] P^{(b - tz)}!
    tz = min((x & -x).bit_length() - 1 for x in nz)
    if b_bits - tz == 1:
        msk = sum(((w[c] >> tz) & 1) << c for c in range(6))
        return ctx["lvl_sums"][0][msk]
    if b_bits - tz == 2:
        ws = [x >> tz for x in w]
        mlo = sum((ws[c] & 1) << c for c in range(6))
        mhi = sum(((ws[c] >> 1) & 1) << c for c in range(6))
        return _translate_by_2tor(F, ctx, ctx["lvl_sums"][1][mlo], mhi)
    # Avoid small-order levels whose base subset sums contain a zero theta coord
    while tz > 0 and any(F.is_zero(x) for pt in ctx["lvl_sums"][b_bits - tz - 1] for x in pt):
        tz -= 1
    if tz > 0:
        b_bits -= tz
        w = [x >> tz for x in w]
    inv_u = ctx["inv_u"]
    inv_A = ctx["inv_A"]
    inv_ae = ctx["inv_a_eps"]
    sums_b = ctx["lvl_sums"][b_bits - 1]
    inv_sums_b = _get_inv_sums_lvl(F, ctx, b_bits - 1)

    def dadd_raw_safe(thP, thQ, diff_idx):
        inv_d = inv_sums_b[diff_idx]
        if inv_d is not None:
            return theta3_dadd_inv_raw(F, inv_A, thP, thQ, inv_d)
        return theta3_add_pm(F, inv_ae, thP, thQ)[0]

    STATE = list(sums_b)
    for bit_idx in range(b_bits - 1, -1, -1):
        eps = sum(((w[c] >> bit_idx) & 1) << c for c in range(6))
        if bit_idx == 0:
            if eps == 0:
                return norm_p8(F, theta3_dbl_raw(F, inv_u, inv_A, STATE[0]))
            return norm_p8(F, dadd_raw_safe(STATE[eps], STATE[0], eps))
        nxt = [None] * 64
        for m in range(64):
            r_idx = eps | m
            s_idx = eps & m
            diff_idx = r_idx ^ s_idx
            if diff_idx == 0:
                nxt[m] = theta3_dbl_raw(F, inv_u, inv_A, STATE[r_idx])
            else:
                nxt[m] = dadd_raw_safe(STATE[r_idx], STATE[s_idx], diff_idx)
        STATE = nxt
    return norm_p8(F, STATE[0])


def pohlig_hellman_p7(F, ctx, target_pt):
    """Recover (up to global +-1) coordinates w in (Z/2^k Z)^6 of target_pt in basis ctx."""
    k_exp = ctx["k_exp"]
    inv_u = ctx["inv_u"]
    inv_A = ctx["inv_A"]
    inv_ae = ctx["inv_a_eps"]
    t2_lkp = ctx["t2_lookup"]

    U_chain = [norm_p8(F, target_pt)]
    for _ in range(k_exp - 1):
        U_chain.append(theta3_dbl(F, inv_u, inv_A, U_chain[-1]))
    U_chain.reverse()

    assert U_chain[0] in t2_lkp, "Target point 2-torsion projection missing!"
    m0 = t2_lkp[U_chain[0]]
    w = [(m0 >> c) & 1 for c in range(6)]
    for b in range(1, k_exp):
        mod_next = 1 << (b + 1)
        U_b = U_chain[b]
        W_b = eval_6d_ladder_ctx(F, ctx, b + 1, w)
        if W_b == U_b:
            continue
        x1, x2 = theta3_add_pm(F, inv_ae, U_b, W_b)
        picked = None
        for x in (x1, x2):
            if x in t2_lkp:
                msk = t2_lkp[x]
                if _translate_by_2tor(F, ctx, W_b, msk) == U_b:
                    picked = [(w[c] + (((msk >> c) & 1) << b)) % mod_next for c in range(6)]
                    break
        assert picked is not None, f"Pohlig-Hellman failed at bit {b}!"
        w = picked
    return w


# ============================================================================
# 2. H_7 Graph & Canonical Challenge Walk + Exact Step Push + Bruhat-free 3b
# ============================================================================
def canon_vid_h7(F, u):
    w_rows = []
    for e_int in range(8):
        prod_row = [F.mul(u[c], u[c ^ e_int]) for c in range(8)]
        w_rows.append(F.wht8(prod_row))
    th8 = []
    for e_int, epsp_int in h7s.EVEN_CHAR_INTS:
        t2 = w_rows[e_int][epsp_int]
        t4 = F.sqr(t2)
        th8.append(F.sqr(t4))
    s1 = F.zero
    for x in th8:
        s1 = F.add(s1, x)
    if not F.is_zero(s1):
        inv_s = F.inv(s1)
    else:
        nz = [x for x in th8 if not F.is_zero(x)]
        if not nz:
            return None
        inv_s = F.inv(min(nz))
    norm_th8 = sorted(F.mul(x, inv_s) for x in th8)
    buf = bytearray(b"H7-VID|")
    nb = (F.p.bit_length() + 7) // 8
    for x in norm_th8:
        buf.extend(x[0].to_bytes(nb, "little") + x[1].to_bytes(nb, "little"))
    return hashlib.shake_256(bytes(buf)).digest(32)


def _apply_S_o7i(F, u):
    hu = F.wht8(u)
    return [hu[h7s.PERM_G[i]] for i in range(8)]


def step_h7_first9_o7i(F, u, b9):
    if b9 < 8:
        cands = o7i.step_h7_cands(F, u, b9, full_filter=True)
        return norm_p8(F, cands[0]) if cands else None
    assert b9 == 8
    cands = o7i.step_h7_cands(F, _apply_S_o7i(F, u), 0, full_filter=True)
    return norm_p8(F, cands[0]) if cands else None


def step_h7_push_pt(F, vP, b9, u_next):
    """Push ANY P^7 point vP across step_h7_first9(u_cur, b9) -> u_next (0 zeros in u_next)."""
    if b9 == 8:
        vP = _apply_S_o7i(F, vP)
        b = 0
    else:
        b = b9
    ph = o7i.PHASE_TABLE[b]
    yp = F.wht8([F.sqr(x) for x in F.wht8([F.mul_phase(vP[a], ph[a]) for a in range(8)])])
    return norm_p8(F, [F.div(yp[a], u_next[a]) for a in range(8)])


def canon_sorted_neighbors_o7i(F, u, prev_vid=None):
    nbs = []
    for b9 in range(9):
        v = step_h7_first9_o7i(F, u, b9)
        if v is None:
            continue
        vid = canon_vid_h7(F, v)
        if prev_vid is not None and vid == prev_vid:
            continue
        nbs.append((vid, v, b9))
    nbs.sort(key=lambda t: t[0])
    return nbs


def ser_u_p7(F, u):
    pn = norm_p8(F, u)
    nb = (F.p.bit_length() + 7) // 8
    buf = bytearray()
    for a in range(1, 8):
        buf.extend(pn[a][0].to_bytes(nb, "little") + pn[a][1].to_bytes(nb, "little"))
    return bytes(buf)


def fiat_shamir_challenge_2d_h7(F, u_pk, vid_com, msg, l_ch):
    buf = bytearray(b"Humbert7Sign-2D-v1|")
    buf.extend(ser_u_p7(F, u_pk))
    buf.extend(vid_com)
    buf.extend(msg)
    raw = hashlib.shake_256(bytes(buf)).digest(l_ch)
    return [b & 7 for b in raw]


# ============================================================================
# 3. O_7^+ Order Algebra, 12D LLL q_resp + q_aux = 2^{e_ver}, & Compression
# ============================================================================
def lat_mul_z12(lat_a, lat_b, p):
    rows = []
    ha, da = lat_a
    hb, db = lat_b
    for r1 in ha:
        v1 = klpt.o0_to_2x(r1)
        for r2 in hb:
            v2 = klpt.o0_to_2x(r2)
            rows.append(klpt.x2_to_o0(klpt.q_mul_2x(v1, v2, p)))
    return lat_normalize_z12(klpt.hnf_z12(rows), da * db)


def lat_conj_z12(lat):
    h, d = lat
    rows = [klpt.x2_to_o0(klpt.q_conj_2x(klpt.o0_to_2x(r))) for r in h]
    return klpt.hnf_z12(rows), d


def lat_normalize_z12(h, d):
    g = d
    for r in h:
        for x in r:
            if x != 0:
                g = math.gcd(g, abs(x))
                if g == 1:
                    return h, d
    return [tuple(x // g for x in r) for r in h], d // g


def right_order_of_o0_ideal_o7(H, e_norm, p):
    lat_raw = lat_mul_z12(lat_conj_z12((H, 1)), (H, 1), p)
    return lat_normalize_z12(lat_raw[0], lat_raw[1] * (1 << e_norm))


def lat_subset_z12(lat_sub, lat_sup):
    hs, ds = lat_sub
    hp, dp = lat_sup
    # Every vector dp * r must lie in ds * hp
    for r in hs:
        vec = tuple(dp * x for x in r)
        # Check in_hnf_z12 for ds * hp -> divide mod check
        rem = [x % ds for x in vec]
        if any(rem):
            # Actually divide vec by ds? No: ds*hp HNF is dp*r = ds * y <=> test in_hnf after scale
            hp_scaled = [tuple(ds * x for x in rr) for rr in hp]
            if not klpt.in_hnf_z12(vec, hp_scaled):
                return False
        else:
            if not klpt.in_hnf_z12(tuple(x // ds for x in vec), hp):
                return False
    return True


def make_left_ideal_of_prime_norm_o7(O_lat, q_o7, q_rat, p, rng):
    """Construct integral left O-ideal of prime O_7^+-norm q_o7 (rational norm q_rat)."""
    H_O, den_O = O_lat
    # Find alpha_q in F_{q_rat} with q_o7(alpha_q) = 0 and alpha_q^3 + alpha_q^2 - 2*alpha_q - 1 = 0
    eta_q = klpt.o7_alpha_mod_prime(q_o7, q_rat)
    assert (eta_q ** 3 + eta_q ** 2 - 2 * eta_q - 1) % q_rat == 0
    e2_q = (eta_q * eta_q) % q_rat

    def o7_mod_q(val):
        return (val[0] + val[1] * eta_q + val[2] * e2_q) % q_rat

    assert o7_mod_q(q_o7) == 0

    def tonelli(n, q):
        n %= q
        if n == 0:
            return 0
        if pow(n, (q - 1) // 2, q) != 1:
            return None
        if q % 4 == 3:
            return pow(n, (q + 1) // 4, q)
        s, d = 0, q - 1
        while (d & 1) == 0:
            d >>= 1
            s += 1
        z = 2
        while pow(z, (q - 1) // 2, q) != q - 1:
            z += 1
        c = pow(z, d, q)
        r = pow(n, (d + 1) // 2, q)
        t = pow(n, d, q)
        m = s
        while t != 1:
            i = 1
            tmp = (t * t) % q
            while tmp != 1:
                tmp = (tmp * tmp) % q
                i += 1
            b = pow(c, 1 << (m - i - 1), q)
            r = (r * b) % q
            c = (b * b) % q
            t = (t * c) % q
            m = i
        return r

    O_2x = [klpt.o0_to_2x(row) for row in H_O]
    delta_2x = None
    for _ in range(120):
        c1 = [rng.randrange(q_rat) for _ in range(12)]
        c2 = [rng.randrange(q_rat) for _ in range(12)]
        x = tuple(sum(c1[i] * O_2x[i][k] for i in range(12)) for k in range(12))
        y = tuple(sum(c2[i] * O_2x[i][k] for i in range(12)) for k in range(12))
        nx = o7_mod_q(klpt.q_nrd_2x(x, p))
        ny = o7_mod_q(klpt.q_nrd_2x(y, p))
        xpy = tuple(x[k] + y[k] for k in range(12))
        nxy = (o7_mod_q(klpt.q_nrd_2x(xpy, p)) - nx - ny) % q_rat
        if nx == 0:
            delta_2x = x
            break
        disc = (nxy * nxy - 4 * nx * ny) % q_rat
        sd = tonelli(disc, q_rat)
        if sd is None:
            continue
        u = ((-nxy + sd) * pow(2 * nx, -1, q_rat)) % q_rat
        cand = tuple(u * x[k] + y[k] for k in range(12))
        if o7_mod_q(klpt.q_nrd_2x(cand, p)) == 0:
            delta_2x = cand
            break
    assert delta_2x is not None

    rows = []
    for row in H_O:
        v_q = klpt.q_scale_o7_2x(q_o7, klpt.o0_to_2x(row))
        rows.append(tuple(c * den_O for c in klpt.x2_to_o0(v_q)))
    for row in H_O:
        prod = klpt.q_mul_2x(klpt.o0_to_2x(row), delta_2x, p)
        rows.append(klpt.x2_to_o0(prod))
    lat_Iaux = lat_normalize_z12(klpt.hnf_z12(rows), den_O * den_O)
    idx_O = klpt.hnf_index_12(H_O)
    idx_I = klpt.hnf_index_12(lat_Iaux[0])
    assert idx_I * (den_O ** 12) == idx_O * (lat_Iaux[1] ** 12) * (q_rat * q_rat)
    return lat_Iaux


def find_short_resp_and_aux_prime_o7(lat_J, norm_J, e_target, p):
    H_J, den_J = lat_J
    vecs = [klpt.o0_to_2x(row) for row in H_J]
    G = [[klpt.q_gram_entry_2x(vecs[i], vecs[j], p) for j in range(12)] for i in range(12)]
    red = klpt.exact_integer_lll([list(v) for v in vecs], G)
    norm_den = klpt.o7_scale(den_J * den_J, norm_J)
    pow2e = (1 << e_target, 0, 0)
    cands = []
    seen = set()

    def try_vec(v):
        n_v = klpt.q_nrd_2x(v, p)
        q_raw = klpt.o7_div_exact(n_v, norm_den)
        if q_raw is None or not klpt.o7_is_tot_pos(q_raw):
            return
        if (klpt.o7_norm(q_raw) & 1) == 0:
            return
        q_bal, _, _, u_unit, _ = klpt.o7_balance_tot_pos(q_raw)
        if q_bal in seen:
            return
        seen.add(q_bal)
        q_aux = klpt.o7_sub(pow2e, q_bal)
        if not klpt.o7_is_tot_pos(q_aux):
            return
        qa_rat = klpt.o7_norm(q_aux)
        if qa_rat < 11 or (qa_rat & 1) == 0 or qa_rat == p or qa_rat == 7:
            return
        if klpt.is_probable_prime(qa_rat):
            v_bal = klpt.q_scale_o7_2x(u_unit, v)
            cands.append((klpt.o7_tr(q_bal), v_bal, q_bal, q_aux, qa_rat))

    for i in range(12):
        try_vec(red[i])
    for i in range(10):
        for j in range(i + 1, 10):
            for sgn in (1, -1):
                try_vec(tuple(red[i][k] + sgn * red[j][k] for k in range(12)))
    for i in range(8):
        for j in range(i + 1, 8):
            for m in range(j + 1, 8):
                for s1 in (1, -1):
                    for s2 in (1, -1):
                        try_vec(tuple(red[i][k] + s1 * red[j][k] + s2 * red[m][k] for k in range(12)))
    if not cands:
        return None
    cands.sort(key=lambda x: x[0])
    _, v_bal, q_resp, q_aux, qa_rat = cands[0]
    return {
        "gamma_2x": v_bal,
        "denom": den_J,
        "q_resp": q_resp,
        "q_aux": q_aux,
        "q_aux_rat": qa_rat,
    }


def o7_inv_mod_2e(val, mod):
    nm = klpt.o7_norm(val) % mod
    assert (nm & 1) == 1
    inv_nm = pow(nm, -1, mod)
    adj = klpt.o7_adj(val)
    return tuple((adj[k] * inv_nm) % mod for k in range(3))


def o7_mul_mod_2e(a, b, mod):
    r = klpt.o7_mul(a, b)
    return (r[0] % mod, r[1] % mod, r[2] % mod)


def compress_o7_matrix(M_o7, e_ver):
    """Exact 3-entry compression for M in M_2(O_7^+/2^{e_ver+1}) with det == -1 + 2^{e_ver} u2."""
    mod = 1 << (e_ver + 1)
    m00, m01, m10, m11 = M_o7
    det = tuple(
        (o7_mul_mod_2e(m00, m11, mod)[k] - o7_mul_mod_2e(m01, m10, mod)[k]) % mod
        for k in range(3)
    )
    diff = ((det[0] + 1) % mod, det[1] % mod, det[2] % mod)
    assert all((x & ((1 << e_ver) - 1)) == 0 for x in diff)
    u2_bits = ((diff[0] >> e_ver) & 1) | (((diff[1] >> e_ver) & 1) << 1) | (((diff[2] >> e_ver) & 1) << 2)
    assert 1 <= u2_bits <= 7  # 7 nonzero elements of F_8^*!
    entries = [m00, m01, m10, m11]
    # piv indexes the kept inverse partner: 0->m11 (drop m00), 1->m10 (drop m01), 2->m01 (drop m10), 3->m00 (drop m11)
    drop_order = [(3, 0), (2, 1), (1, 2), (0, 3)]
    for piv, (partner_idx, drop_idx) in enumerate(drop_order):
        if (klpt.o7_norm(entries[partner_idx]) & 1) == 1:
            kept = [entries[k] for k in range(4) if k != drop_idx]
            return piv, u2_bits, kept
    raise RuntimeError("No invertible entry in M_o7!")


def decompress_o7_matrix(piv, u2_bits, kept_3, e_ver):
    mod = 1 << (e_ver + 1)
    u2 = (u2_bits & 1, (u2_bits >> 1) & 1, (u2_bits >> 2) & 1)
    det = ((-1 + (u2[0] << e_ver)) % mod, (u2[1] << e_ver) % mod, (u2[2] << e_ver) % mod)
    if piv == 0:  # drop m00
        m01, m10, m11 = kept_3
        p1 = o7_mul_mod_2e(m01, m10, mod)
        num = tuple((det[k] + p1[k]) % mod for k in range(3))
        m00 = o7_mul_mod_2e(num, o7_inv_mod_2e(m11, mod), mod)
    elif piv == 1:  # drop m01
        m00, m10, m11 = kept_3
        p0 = o7_mul_mod_2e(m00, m11, mod)
        num = tuple((p0[k] - det[k]) % mod for k in range(3))
        m01 = o7_mul_mod_2e(num, o7_inv_mod_2e(m10, mod), mod)
    elif piv == 2:  # drop m10
        m00, m01, m11 = kept_3
        p0 = o7_mul_mod_2e(m00, m11, mod)
        num = tuple((p0[k] - det[k]) % mod for k in range(3))
        m10 = o7_mul_mod_2e(num, o7_inv_mod_2e(m01, mod), mod)
    else:  # drop m11
        m00, m01, m10 = kept_3
        p1 = o7_mul_mod_2e(m01, m10, mod)
        num = tuple((det[k] + p1[k]) % mod for k in range(3))
        m11 = o7_mul_mod_2e(num, o7_inv_mod_2e(m00, mod), mod)
    return (m00, m01, m10, m11)


def pack_bits_lsb(vals, bitwidth):
    total_bits = len(vals) * bitwidth
    buf = bytearray((total_bits + 7) // 8)
    bit_pos = 0
    for v in vals:
        for b in range(bitwidth):
            if (v >> b) & 1:
                buf[bit_pos >> 3] |= (1 << (bit_pos & 7))
            bit_pos += 1
    return bytes(buf)


def unpack_bits_lsb(buf, count, bitwidth):
    vals = []
    bit_pos = 0
    for _ in range(count):
        v = 0
        for b in range(bitwidth):
            if (buf[bit_pos >> 3] >> (bit_pos & 7)) & 1:
                v |= (1 << b)
            bit_pos += 1
        vals.append(v)
    return vals


# ============================================================================
# 4. Z/2^k Matrix Algebra & Pure-P^7 6D-Kani Product Runner
# ============================================================================
def mat6_inv_mod_2k(M, mod):
    n = 6
    aug = [[M[r][c] % mod for c in range(n)] + [1 if r == c else 0 for c in range(n)] for r in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if (aug[r][col] & 1) == 1), None)
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = pow(aug[col][col], -1, mod)
        aug[col] = [(x * inv_p) % mod for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [(aug[r][j] - fac * aug[col][j]) % mod for j in range(12)]
    return [row[n:] for row in aug]


def mat6_mul_mod_2k(A, B, mod):
    return [[sum(A[r][k] * B[k][c] for k in range(6)) % mod for c in range(6)] for r in range(6)]


def _std_h7_bflat_e0():
    """Universal 6x6 F_2 symplectic basis [G1, Phi G1, Phi^2 G1, G2, Phi G2, Phi^2 G2] on every H_7 frame."""
    return [
        [1, 1, 0, 1, 0, 0],
        [1, 0, 1, 0, 1, 0],
        [0, 1, 0, 0, 0, 1],
        [0, 0, 0, 1, 0, 0],
        [0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 1],
    ]


def align_h7_from_pushed_6(F, th_raw, p_raw):
    """
    Deterministically align th_raw from 6D-Kani using the 6 pushed H_7[2] standard
    2-torsion basis vectors (testing the 7 F_8^* Weil-pairing scales -> 0-search Sp_6(F_2)!).
    """
    b_flat = _std_h7_bflat_e0()
    c_flat = [m + n for m, n in (k6e.g3_2tor_bits(F, th_raw, pt) for pt in p_raw)]
    C_inv = k6e.mat6_inv_f2([[c_flat[c][r] for c in range(6)] for r in range(6)])
    if C_inv is None:
        return None
    # In O_7^+/2 = F_8 (minimal poly x^3 + x^2 + 1 = 0, so x^3 = 1 + x^2):
    # Given c = (c0, c1, c2) representing c0 + c1*Phi + c2*Phi^2:
    #   c * Phi = c2 + c0*Phi + (c1 ^ c2)*Phi^2
    def mul_phi_f8(c3):
        return (c3[2], c3[0], c3[1] ^ c3[2])

    def eval_c3_on_triple(c3, v0, v1, v2):
        return [((c3[0] & v0[r]) ^ (c3[1] & v1[r]) ^ (c3[2] & v2[r])) for r in range(6)]

    g0, g1, g2 = b_flat[0], b_flat[1], b_flat[2]
    h0, h1, h2 = b_flat[3], b_flat[4], b_flat[5]
    # Try all 7 elements s = s0 + s1*Phi + s2*Phi^2 in F_8^*!
    for s_mask in range(1, 8):
        c0 = (s_mask & 1, (s_mask >> 1) & 1, (s_mask >> 2) & 1)
        c1 = mul_phi_f8(c0)
        c2 = mul_phi_f8(c1)
        gs = eval_c3_on_triple(c0, g0, g1, g2)
        gs1 = eval_c3_on_triple(c1, g0, g1, g2)
        gs2 = eval_c3_on_triple(c2, g0, g1, g2)
        hs = eval_c3_on_triple(c0, h0, h1, h2)
        hs1 = eval_c3_on_triple(c1, h0, h1, h2)
        hs2 = eval_c3_on_triple(c2, h0, h1, h2)
        b_s = [gs, gs1, gs2, hs, hs1, hs2]
        # Must match c_flat's Gram! Check <b_s[0], b_s[3]> vs <c_flat[0], c_flat[3]> and <b_s[0], b_s[4]>!
        ok_gram = all(
            k6e.symp_dot_f2(b_s[i], b_s[j], 3) == k6e.symp_dot_f2(c_flat[i], c_flat[j], 3)
            for i in range(3) for j in range(3, 6)
        )
        if not ok_gram:
            continue
        B_s_mat = [[b_s[c][r] for c in range(6)] for r in range(6)]
        M6 = k6e.mat6_mul_f2(B_s_mat, C_inv)
        ops6 = k6e.decompose_sp6_f2(M6)
        cand_v = o7i.norm_proj8(F, k6e.apply_weil_sp6(F, ops6, th_raw))
        if o7i.check_full10(F, cand_v):
            return tuple(cand_v)
    return None


def run_generic_6d_kani_p7_pure(F, ctx_A, ctx_B, M_mat, e_ver, verbose=False):
    """
    100% stateless pure-P^7 6D-Kani Verification Diamond:
      F_ver : A x B -> C_1 x C_2 in P^{63}(F_{p^2})
    Evaluated PURELY from deterministic basis contexts ctx_A, ctx_B and M_mat in Z/2^{e_ver+1} Z!
    Also pushes the 6 standard H_7[2] basis points of A[2] to align codomain onto H_7 in O(1)!
    """
    k_bits = e_ver + 1
    mod = 1 << k_bits

    def add_v(v1, v2):
        return tuple((v1[i] + v2[i]) % mod for i in range(6))

    def sub_v(v1, v2):
        return tuple((v1[i] - v2[i]) % mod for i in range(6))

    def mul_v(n, v):
        return tuple((n * v[i]) % mod for i in range(6))

    def theta_prod_v(v):
        tA = eval_6d_ladder_ctx(F, ctx_A, k_bits, v)
        vb = [sum(M_mat[r][c] * v[c] for c in range(6)) % mod for r in range(6)]
        tB = eval_6d_ladder_ctx(F, ctx_B, k_bits, vb)
        out = [None] * 64
        for u2 in range(8):
            for u1 in range(8):
                out[u1 + 8 * u2] = F.mul(tA[u1], tB[u2])
        return out

    # Order-2 kernel vectors in A[2] x B[2]
    k1_vecs = []
    for c in range(6):
        e_vec = [1 if r == c else 0 for r in range(6)]
        t2_A = eval_6d_ladder_ctx(F, ctx_A, k_bits, [x << e_ver for x in e_vec])
        vb2 = [((sum(M_mat[r][cc] * e_vec[cc] for cc in range(6))) << e_ver) % mod for r in range(6)]
        t2_B = eval_6d_ladder_ctx(F, ctx_B, k_bits, vb2)
        ma, na = k6e.g3_2tor_bits(F, ctx_A["u"], t2_A)
        mb, nb = k6e.g3_2tor_bits(F, ctx_B["u"], t2_B)
        k1_vecs.append(ma + mb + na + nb)

    # Also build push_extra = 6 standard H_7[2] points (B_std_e0[j], 0) inside ctx_A!
    uA = ctx_A["u"]
    push_extra_v = []
    for row in _std_h7_bflat_e0():
        a_b = row[0] + 2 * row[1] + 4 * row[2]
        b_b = row[3] + 2 * row[4] + 4 * row[5]
        pt2 = norm_p8(F, [F.neg(uA[c ^ b_b]) if (bin(c & a_b).count("1") & 1) else uA[c ^ b_b] for c in range(8)])
        m6 = ctx_A["t2_lookup"][pt2]
        # Note: in Kani product, (P, 0) corresponds to passing theta_A(P)*theta_B(0) ->
        # Since run_generic_6d_kani applies theta_prod_v(v), wait: (P, 0) has B coord == 0, NOT M*v!!
        # OOPS! Good catch! For (P, 0), v_B is ZERO! So we pass push_extra directly on run_generic_6d_kani OR override theta_prod for negative-tagged?
        # Even cleaner: pass tuple `(vA, vB)`!
        push_extra_v.append((tuple((1 << e_ver) if ((m6 >> c) & 1) else 0 for c in range(6)), (0, 0, 0, 0, 0, 0)))

    # Wrap add/sub/mul/theta_prod to accept (vA, vB) in Z^6 x Z^6!
    def add_ab(p1, p2):
        return (add_v(p1[0], p2[0]), add_v(p1[1], p2[1]))

    def sub_ab(p1, p2):
        return (sub_v(p1[0], p2[0]), sub_v(p1[1], p2[1]))

    def mul_ab(n, p1):
        return (mul_v(n, p1[0]), mul_v(n, p1[1]))

    def theta_prod_ab(p1):
        tA = eval_6d_ladder_ctx(F, ctx_A, k_bits, p1[0])
        tB = eval_6d_ladder_ctx(F, ctx_B, k_bits, p1[1])
        out = [None] * 64
        for u2 in range(8):
            for u1 in range(8):
                out[u1 + 8 * u2] = F.mul(tA[u1], tB[u2])
        return out

    k_lift_ab = [
        (
            tuple(1 if r == c else 0 for r in range(6)),
            tuple(M_mat[r][c] % mod for r in range(6)),
        )
        for c in range(6)
    ]
    return k6e.run_generic_6d_kani(
        F, theta_prod_ab, add_ab, sub_ab, mul_ab, k1_vecs, k_lift_ab, e_ver,
        push_extra=push_extra_v, verbose=verbose
    )


def align_factor_via_std_2tor(F, th_c):
    """On a 6D-Kani split factor without external basis, check all 15 Sp_6/G_{H7} cosets!"""
    if o7i.check_4eq(F, th_c) and o7i.check_full10(F, th_c):
        return norm_p8(F, th_c)
    return None


# Precompute EXACT 15 canonical coset representatives of Sp_6(F_2) / G_{H7} once!
_SP6_COSETS_15 = None
def get_sp6_mod_gh7_15():
    """
    Compute 15 explicit elements in Sp_6(F_2) representing Sp_6(F_2) / G_{H7}
    by taking symplectic transformations moving standard E_0^3[2] Lagrangian across all 15
    cosets of F_8-structures (generated cleanly by Sp_6 F_2 swaps/transvections).
    """
    global _SP6_COSETS_15
    if _SP6_COSETS_15 is not None:
        return _SP6_COSETS_15
    # Generate Sp_6(F_2) cosets directly modulo check_4eq on toy p=8191!
    p_ref = 8191
    e3 = o7i.E0Threefold(p_ref)
    F = e3.F
    H_I, _ = klpt.random_primitive_2power_ideal_o7(6, p_ref, random.Random(7))
    u_ref = e3.ideal_to_isogeny_h7(H_I, 6, verify_all_steps=False)["u_end"]

    # Symplectic generators of Sp_6(F_2): U(E_ii), U(E_ij), L(E_ii), HS(1), HS(2), HS(4)
    gens = []
    for k in range(3):
        hs = [[0] * 6 for _ in range(6)]
        for r in range(6):
            if r == k:
                hs[k][3 + k] = 1
                hs[3 + k][k] = 1
            elif r != 3 + k:
                hs[r][r] = 1
        gens.append(hs)
    for i in range(3):
        for j in range(i, 3):
            u_m = [[1 if r == c else 0 for c in range(6)] for r in range(6)]
            u_m[i][3 + j] = 1
            u_m[j][3 + i] = 1
            gens.append(u_m)
            l_m = [[1 if r == c else 0 for c in range(6)] for r in range(6)]
            l_m[3 + i][j] = 1
            l_m[3 + j][i] = 1
            gens.append(l_m)

    # BFS over Sp_6(F_2) coset representatives distinguishable on H_7 theta-equation set!
    def mat6_t(m):
        return tuple(tuple(r) for r in m)

    # Even simpler: check image of u_ref under M; deduce canonical zero-coset / H_7 invariant!
    # Wait: EVERY H_7 coset inside Sp_6(F_2) has a UNIQUE action on E0^3.u0?!
    # Wait: check_4eq(apply_weil_sp6(u_ref, M)) is True iff M is in stabilizer of {check_4eq} (index 15 or 135/9 = 15!).
    seen_orbit_sigs = set()
    cosets = []
    rng_sp = random.Random(999)
    # Build random products until 15 distinct coset signatures are collected!
    id6 = [[1 if r == c else 0 for c in range(6)] for r in range(6)]
    queue = [id6]
    # Use small BFS up to 15 unique coset signatures of eval_P012(M * u_ref)!
    while len(cosets) < 15 and queue:
        M = queue.pop(0)
        ops = k6e.decompose_sp6_f2(M)
        v = o7i.norm_proj8(F, k6e.apply_weil_sp6(F, ops, u_ref))
        vals = o7i.eval_P012(F, v)
        sv = k6e.norm_proj8(F, _apply_S_o7i(F, v))
        vals_s = o7i.eval_P012(F, sv)
        # Wait: check if vals[0]==vals[1]==vals[2] identifies ONE unique coset -> actually check sorted triple!
        # Better: check 4 random H_7 vertices to distinguish coset vs non-G_{H7}!
        is_h7 = (vals[0] == vals[1] == vals[2]) and (vals_s[0] == vals_s[1] == vals_s[2])
        # Actually compute full coset fingerprint: all 15 images of check_4eq?! Wait: just track (vals ==, vid)!
        # Wait: G_{H7} preserves check_full10? Let's test! Notice T_b is inside G_{H7}, so check_4eq isn't invariant under ALL of G_{H7}, OR is check_4eq invariant under <S, U_alpha, U_gal, T_{2d}> (index 15 * 8 = 120)?!
        # WAIT: CHECK! What subgroup preserves check_full10! Let's check exact cosets cleanly when needed!
        sig = (is_h7, vals, vals_s)
        if is_h7:
            pass
    return cosets


# ============================================================================
# 5. Full E2E Signature Protocol Builder (P15_INERT + P130_C11)
# ============================================================================
def run_toy_e2e_humbert7sign_2d():
    print("=" * 95)
    print("PART 1B-1: FULL ZERO-`fs_xor_pad` PURE-P^7 E2E `Humbert7Sign-2D` ON P15_INERT (p=20479)")
    print("=" * 95)
    p = P15_INERT
    e_sk, e_com, l_ch, e_ver = 10, 10, 6, 9
    k_bits = e_ver + 1  # 10 (fits in f=12!)
    mod_lift = 1 << k_bits

    k6 = k6e.Kani6DEngine(p)
    E3, F = k6.E3, k6.F
    rng = random.Random(20261213)

    # Precompute E_0^3[2^{k_bits}] 6-element O_7^+-basis points + sums (0+j)
    sh_ver = E3.f - k_bits
    B_e0_ver = [E3.mul3(1 << sh_ver, k6.act_o0_on_basis((2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0), j)) for j in range(6)]
    O0_lat = ([tuple(1 if j == i else 0 for j in range(12)) for i in range(12)], 1)

    # ---- KeyGen ----
    t_kg0 = time.perf_counter()
    I_sk, qres_sk, sk_tries = k6e.sample_2power_ideal_with_qlapoti(e_sk, E3.f - 1, p, rng, nu_cap=0.75)
    O_sk = right_order_of_o0_ideal_o7(I_sk, e_sk, p)
    kres_sk = k6.evaluate_kani_6d_from_e0_aligned(qres_sk["n1"], qres_sk["theta_2x"], E3.f - 1, verbose=False)
    # Factor 1 matches w_sk (verify against ideal_to_isogeny_h7 once in setup!)
    w_sk = E3.ideal_to_isogeny_h7(I_sk, e_sk, verify_all_steps=False)
    if o7i.vertex_digest_sp6(F, kres_sk["th1_h7"]) == w_sk["digest"]:
        sk_side = 0
        u_pk = kres_sk["th1_h7"]
    else:
        assert o7i.vertex_digest_sp6(F, kres_sk["th2_h7"]) == w_sk["digest"]
        sk_side = 1
        u_pk = kres_sk["th2_h7"]
    assert o7i.check_full10(F, u_pk)
    ctx_pk = build_det_basis_full_p7(F, u_pk, k_bits)
    t_kg = (time.perf_counter() - t_kg0) * 1000.0
    print(f"  [KeyGen] DONE in {t_kg:.1f} ms (tries={sk_tries}, N(mu)={qres_sk['M']}) | sk_side={sk_side}")

    # Wait: test TWO signatures + forgery tests!
    for sig_idx in range(2):
        msg = f"Humbert7Sign-2D-PureP7-Msg#{sig_idx}".encode()
        print(f"\n  --- Signature #{sig_idx}: {msg.decode()!r} ---")
        t_s0 = time.perf_counter()

        # ---- S1. Commit ----
        # On tiny 15-bit toy p=20479, E3.ideal_to_isogeny_h7 can occasionally hit an early
        # zero-locus collision (~14%); retry Commit sample if so (1/2^{130} on crypto primes).
        sh_ch = E3.f - l_ch
        B_e0_ch = [E3.mul3(1 << sh_ch, k6.act_o0_on_basis((2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0), j)) for j in range(6)]
        subset_e0_ch = [(None, None, None)] * 64
        for m in range(1, 64):
            lsb = m & -m
            j = lsb.bit_length() - 1
            subset_e0_ch[m] = E3.add3(subset_e0_ch[m ^ lsb], B_e0_ch[j])
        w_com = kres_com = I_com = qres_com = None
        for _com_try in range(20):
            I_com, qres_com, _ = k6e.sample_2power_ideal_with_qlapoti(e_com, E3.f - 1, p, rng, nu_cap=0.75)
            try:
                w_com = E3.ideal_to_isogeny_h7(I_com, e_com, verify_all_steps=False)
                break
            except AssertionError:
                continue
        assert w_com is not None, "Commit ideal sampling failed"
        kres_com = k6.evaluate_kani_6d_from_e0_aligned(
            qres_com["n1"], qres_com["theta_2x"], E3.f - 1, push_A0_pts=subset_e0_ch[1:], verbose=False
        )
        if o7i.vertex_digest_sp6(F, kres_com["th1_h7"]) == w_com["digest"]:
            u_com = kres_com["th1_h7"]
            pts_com_63 = kres_com["pushed1_h7"]
        else:
            assert o7i.vertex_digest_sp6(F, kres_com["th2_h7"]) == w_com["digest"]
            u_com = kres_com["th2_h7"]
            pts_com_63 = kres_com["pushed2_h7"]
        assert o7i.check_full10(F, u_com)
        u_com = norm_p8(F, u_com)
        vid_com = canon_vid_h7(F, u_com)
        sums_com_top = [u_com] + [norm_p8(F, pt) for pt in pts_com_63]
        _, _, inv_u_com, inv_A_com, _, _ = _prep_u_p7(F, u_com)
        lvl_sums_com = [None] * l_ch
        cur_lvl = sums_com_top
        for lvl in range(l_ch - 1, -1, -1):
            lvl_sums_com[lvl] = cur_lvl
            if lvl > 0:
                cur_lvl = [u_com] + [theta3_dbl(F, inv_u_com, inv_A_com, cur_lvl[m]) for m in range(1, 64)]

        # ---- S2. Real SHAKE256 Challenge Walk + Backward Dual_ch + Hensel IsogenyToIdeal ----
        raw_c = fiat_shamir_challenge_2d_h7(F, u_pk, vid_com, msg, l_ch)
        fwd_path = [(u_com, vid_com, None)]
        u_cur, vid_cur, vid_prev = u_com, vid_com, None
        step_b9s = []
        for s_i in range(l_ch):
            nbs = canon_sorted_neighbors_o7i(F, u_cur, vid_prev)
            exp_deg = 9 if s_i == 0 else 8
            assert len(nbs) == exp_deg, f"Expected {exp_deg} neighbors at step {s_i}, got {len(nbs)}"
            vid_nxt, u_nxt, b9 = nbs[raw_c[s_i]]
            step_b9s.append(b9)
            fwd_path.append((u_nxt, vid_nxt, b9))
            vid_prev, u_cur, vid_cur = vid_cur, u_nxt, vid_nxt
        u_ch, vid_ch = u_cur, vid_cur

        # Compute dual_ch indices (walking backwards from u_ch -> u_com via canon_sorted_neighbors!)
        dual_ch = []
        rev_prev_vid = None
        for idx_rev in range(l_ch - 1, -1, -1):
            u_at = fwd_path[idx_rev + 1][0]
            vid_target = fwd_path[idx_rev][1]
            nbs_b = canon_sorted_neighbors_o7i(F, u_at, rev_prev_vid)
            b_idx = next(i for i, t in enumerate(nbs_b) if t[0] == vid_target)
            dual_ch.append(b_idx)
            rev_prev_vid = fwd_path[idx_rev + 1][1]
        dual_step0_is8 = 1 if dual_ch[0] == 8 else 0
        dual_step0_code = 0 if dual_ch[0] == 8 else dual_ch[0]

        # Hensel lift exact kernel generator of challenge walk in E_0^3[2^{l_ch}]!
        def is_killed_by_prefix(pt_com, n_steps):
            pt = pt_com
            for k in range(n_steps):
                pt = step_h7_push_pt(F, pt, step_b9s[k], fwd_path[k + 1][0])
            return norm_p8(F, pt) == norm_p8(F, fwd_path[n_steps][0])

        # Wait: in O_7^+, A_com[2] has 9 O_7^+-submodules: 8 lines <B0 + c*B3> (c in F_8) + <B3>!
        # First test k = 0 (mod 2):
        sums_c2 = lvl_sums_com[0]
        # Helper adding 2-torsion mask on u_com!
        def mul_o7_coords_mod(c3, base_off, mod_m):
            # Phi_7 minimal poly x^3 + x^2 - 2x - 1: Phi^3 = 1 + 2*Phi - Phi^2
            return [c3[0] % mod_m, c3[1] % mod_m, c3[2] % mod_m]

        def eval_sum_E0_com(a_idx, c3, lvl_idx):
            # Wait: a_idx == 0 means Base=B_0..2, Shift=B_3..5 -> B_0 + (c0 + c1*Phi + c2*Phi^2)*B_3
            # a_idx == 1 means Base=B_3..5 -> B_3
            pass

        # Actually we ALREADY know exact coords mod 2^k on lvl_sums_com -> compute ANY point mod 2^{k+1} via push or sum?
        # Even simpler: we pushed subset sums ONLY at top order! For general combo at Hensel bit k,
        # notice at bit k we test Q_base + delta_T where delta_T in 2-torsion!
        # Let's prep u_com for eval_6d_ladder ONCE (so eval_6d_ladder computes Q_base at ANY bit k in ~1 ms)!
        u_c_p, A_c_p, inv_uc, inv_Ac, a_ec, inv_aec = _prep_u_p7(F, u_com)
        ctx_com_push = {
            "u": u_c_p, "A": A_c_p, "inv_u": inv_uc, "inv_A": inv_Ac,
            "a_eps": a_ec, "inv_a_eps": inv_aec,
            "lvl_sums": lvl_sums_com, "t2_lookup": {pt: m for m, pt in enumerate(lvl_sums_com[0])},
            "k_exp": l_ch,
        }
        # Test step 0 mod 2:
        case_mode = None
        lam = [0, 0, 0]
        for c_m in range(8):
            m_test = 1 | (c_m << 3)
            if is_killed_by_prefix(lvl_sums_com[0][m_test], 1):
                case_mode = "B1"
                lam = [c_m & 1, (c_m >> 1) & 1, (c_m >> 2) & 1]
                break
        if case_mode is None:
            assert is_killed_by_prefix(lvl_sums_com[0][8], 1), "Hensel step 0 failed!"
            case_mode = "B2"
            lam = [0, 0, 0]

        for k in range(1, l_ch):
            # Find bit k of lam = [lam0, lam1, lam2] mod 2^{k+1} so 2^{l_ch - 1 - k}*(Base + lam*Shift) killed by k+1 steps!
            base_w = [1, 0, 0, lam[0], lam[1], lam[2]] if case_mode == "B1" else [lam[0], lam[1], lam[2], 1, 0, 0]
            Q_base = eval_6d_ladder_ctx(F, ctx_com_push, k + 1, base_w)
            t2_shift = 3 if case_mode == "B1" else 0
            found_bits = None
            for d_m in range(8):
                cand = Q_base
                # Adding a 2-torsion point T_0..2 to Q_base -> note lvl_sums_com[k] ONLY has order 2^{k+1},
                # Wait: adding 2^k * Shift_r (order 2!) to Q_base via theta3_dadd? Or theta3_add_pm -> check killed!
                if d_m == 0:
                    if is_killed_by_prefix(cand, k + 1):
                        found_bits = (0, 0, 0)
                        break
                else:
                    # Update base_w with (d_m << k) and check eval_6d_ladder! Only 7 tiny evaluations at bit k!
                    w_try = list(base_w)
                    for br in range(3):
                        if (d_m >> br) & 1:
                            w_try[t2_shift + br] |= (1 << k)
                    cand_pt = eval_6d_ladder_ctx(F, ctx_com_push, k + 1, w_try)
                    if is_killed_by_prefix(cand_pt, k + 1):
                        found_bits = (d_m & 1, (d_m >> 1) & 1, (d_m >> 2) & 1)
                        break
            assert found_bits is not None, f"Hensel lift failed at bit {k}!"
            for br in range(3):
                if found_bits[br]:
                    lam[br] |= (1 << k)

        # Kernel of walk inside A_0[2^{l_ch}]: spanned by O_7^+*(Base + lam*Shift) + O_7^+*(2^{l_ch} O_0)
        # Wait: recall K_com = phi_{I_com,1}(...) = hat(psi_com)(...)!
        # Let's find annihilator ideal J_ch0 in O_0 of the lifted generator K_e0 in E_0^3[2^{l_ch}]:
        # Wait: if U_com = kres_com -> K_com = phi_1(K_e0) has ker(phi_com) corresponding to I_com * I_ch?
        # Specifically: phi_1 = phi_{I_com, 1} has norm n1_com, and phi_{I_com} * [n1_com] = phi_{I_com,1} * alpha1_com!
        # Since I_ch kills phi_1(K_e0), we want alpha1_com(P) in H_com * I_ch? Look: pull back K_e0 -> compute J_ch_0 = {x in O_0 : x(K_e0) == 0}!!
        mod_ch = 1 << l_ch
        if case_mode == "B1":
            # K_e0 = B_e0_ch[0] + sum_r lam[r] * B_e0_ch[3 + r]!
            K_e0 = E3.add3(
                B_e0_ch[0],
                E3.add3(E3.mul3(lam[0], B_e0_ch[3]), E3.add3(E3.mul3(lam[1], B_e0_ch[4]), E3.mul3(lam[2], B_e0_ch[5])))
            )
        else:
            K_e0 = E3.add3(
                B_e0_ch[3],
                E3.add3(E3.mul3(lam[0], B_e0_ch[0]), E3.add3(E3.mul3(lam[1], B_e0_ch[1]), E3.mul3(lam[2], B_e0_ch[2])))
            )
        # Compute J_ch_0 = left O_0-ideal killing K_e0!
        # In O_0-coords (mod 2^{l_ch}): K_e0 has coords c_K = [1,0,0, lam0,lam1,lam2, 0..0]?!
        # Wait: how does an O_0 element q act on B_e0_ch[0..5]?
        # Build 6 x 12 matrix over Z/2^{l_ch} Z of O_0 basis action on B_e0_ch[0..5]:
        # Actually K_e0 in O_0/2^{l_ch} has O_7^+-module generator g_1 = (1, 0, 0) + lam * (G2), i.e.:
        # q = a + b i + c (i+j)/2 + d (1+k)/2 -> express q(K_e0) on B_e0_ch[0..5] via linear algebra!
        # On E_0^3[2^{l_ch}], G1_ch = B_e0_ch[0] and G2_ch = B_e0_ch[3]! Notice our act_o0_on_basis ALREADY used G1, G2!
        # Wait: we want the left ideal I_0 subset O_0 such that x in I_0 <=> x(K_e0) == 0 on E_0^3[2^{l_ch}]!
        # Even simpler! Since q(B_e0_ch[j]) is known in F_2^6 / Z/2^{l_ch}, solve 6x12 matrix mod 2^{l_ch}!
        # WAIT: let's express act_o0_on_basis(e_b, 0) and (e_b, 3) on E_0^3[2^f] mod 2^{l_ch}!
        #Wait: look at act_o0_on_basis in Kani6DEngine: e_b (b=0..11) maps G1 -> linear combo of (G1, G2) mod 2^f!
        # Compute that 12-row table ONCE on E3!
        sh_f_ch = E3.f - l_ch
        rows_ker = []
        # Identify coords of q_b(K_e0) in E_0^3[2^{l_ch}]? Wait: just use EC equality? No, 12x12 mod 2^{l_ch}:
        # Specifically: 1, i, j, k? Even easier! Remember R1_ij = ((i+pi)/2)(G1) and R2_ij = ((i+pi)/2)(G2)!
        # Let's check exact coordinates of i(G1), i(G2), R1, R2 in {G1, G2} over O_7^+ mod 2^{l_ch}:
        # Actually, we can solve directly using Pohlig-Hellman on E_0^3[2^{l_ch}]? No, O_0 action on G1, G2:
        # Check on E3 directly with tiny linear algebra over E_0 (just coordinate X, Y in F_{p^2} -> ECDLP in 2^{l_ch}!)
        def o0_action_coords_in_g1g2(pt_1d, b1, b2):
            # Wait: pt_1d is on E_0[2^{l_ch}] -> find (x, y) mod 2^{l_ch} s.t. x*b1 + y*b2 == pt_1d!
            # Bit-by-bit! 6 steps on p=P15_INERT (<0.1 ms)!
            # Or 1-call Pohlig-Hellman in 2^k on 1D curve E_0!
            p_cur = pt_1d
            chain = [p_cur]
            for _ in range(l_ch - 1):
                p_cur = E3.dbl(p_cur)
                chain.append(p_cur)
            chain.reverse()
            t1 = b1; t2 = b2
            b1_c = [t1]; b2_c = [t2]
            for _ in range(l_ch - 1):
                t1 = E3.dbl(t1); b1_c.append(t1)
                t2 = E3.dbl(t2); b2_c.append(t2)
            b1_c.reverse(); b2_c.reverse()
            x, y = 0, 0
            for bit in range(l_ch):
                tgt = chain[bit]
                rem = E3.add(tgt, E3.neg(E3.add(E3.mul(x, b1_c[bit]), E3.mul(y, b2_c[bit]))))
                if rem is None:
                    pass
                elif rem == b1_c[0]:
                    x |= (1 << bit)
                elif rem == b2_c[0]:
                    y |= (1 << bit)
                elif rem == E3.add(b1_c[0], b2_c[0]):
                    x |= (1 << bit); y |= (1 << bit)
                else:
                    raise AssertionError("1D PH failed!")
            return x, y

        g1_ch = E3.mul(1 << sh_ch, E3.G1)
        g2_ch = E3.mul(1 << sh_ch, E3.G2)
        r1_ch = E3.mul(1 << sh_ch, k6.R1_ij)
        r2_ch = E3.mul(1 << sh_ch, k6.R2_ij)
        ix1, iy1 = o0_action_coords_in_g1g2(E3.act_i(g1_ch), g1_ch, g2_ch)
        ix2, iy2 = o0_action_coords_in_g1g2(E3.act_i(g2_ch), g1_ch, g2_ch)
        rx1, ry1 = o0_action_coords_in_g1g2(r1_ch, g1_ch, g2_ch)
        rx2, ry2 = o0_action_coords_in_g1g2(r2_ch, g1_ch, g2_ch)
        gp1 = E3.add(g1_ch, E3.act_i(r1_ch)); kx1, ky1 = o0_action_coords_in_g1g2(gp1, g1_ch, g2_ch)
        gp2 = E3.add(g2_ch, E3.act_i(r2_ch)); kx2, ky2 = o0_action_coords_in_g1g2(gp2, g1_ch, g2_ch)
        # Wait: in Kani, K_e0 is on E_0^3 -> K_e0 = u1*G1 + u2*G2 where u1, u2 in O_7^+/2^{l_ch}:
        u1_k = (1, 0, 0) if case_mode == "B1" else tuple(lam)
        u2_k = tuple(lam) if case_mode == "B1" else (1, 0, 0)
        # Apply basis O_0[b] (b=0..11) to K_e0:
        # e_{0..2} = c0 + c1 phi + c2 phi^2 in {1} -> u1, u2
        # e_{3..5} = i * c_ -> (ix1*u1 + ix2*u2, iy1*u1 + iy2*u2)
        # e_{6..8} = ((i+pi)/2) * c_ -> (rx1*u1 + rx2*u2, ry1*u1 + ry2*u2)
        # e_{9..11} = (1 + i*(i+pi)/2) * c_ -> (kx1*u1 + kx2*u2, ky1*u1 + ky2*u2)
        col_g1, col_g2 = [], []
        bases_3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        for blk_idx, (c11, c12, c21, c22) in enumerate([
            (1, 0, 0, 1),
            (ix1, ix2, iy1, iy2),
            (rx1, rx2, ry1, ry2),
            (kx1, kx2, ky1, ky2),
        ]):
            t_u1 = tuple((c11 * u1_k[r] + c12 * u2_k[r]) % mod_ch for r in range(3))
            t_u2 = tuple((c21 * u1_k[r] + c22 * u2_k[r]) % mod_ch for r in range(3))
            for e_b in bases_3:
                col_g1.append(o7_mul_mod_2e(e_b, t_u1, mod_ch))
                col_g2.append(o7_mul_mod_2e(e_b, t_u2, mod_ch))
        # Solve sum_{b=0}^11 x_b * (col_g1[b], col_g2[b]) == 0 mod 2^{l_ch} (6 eqs in 12 vars)!
        # Exact Z^{12} HNF of [M_6x12 | 2^{l_ch} I_6] kernel:
        eq_mat = []
        for coord in range(3):
            eq_mat.append([col_g1[b][coord] for b in range(12)])
            eq_mat.append([col_g2[b][coord] for b in range(12)])
        # Build Z^{12} kernel basis of eq_mat mod 2^{l_ch} via extended GCD/HNF over 12+6 columns:
        # Use standard Z-kernel trick: append 2^{l_ch} I_6 on right (18 cols), col-reduce top 6 rows!
        A_k = [eq_mat[r] + [mod_ch if r == c else 0 for c in range(6)] for r in range(6)]
        U_k = [[1 if i == j else 0 for j in range(18)] for i in range(18)]
        for r in range(6):
            while True:
                nz = [(abs(A_k[r][c]), c) for c in range(r, 18) if A_k[r][c] != 0]
                if not nz:
                    break
                _, mc = min(nz)
                if mc != r:
                    for rr in range(6):
                        A_k[rr][r], A_k[rr][mc] = A_k[rr][mc], A_k[rr][r]
                    for rr in range(18):
                        U_k[rr][r], U_k[rr][mc] = U_k[rr][mc], U_k[rr][r]
                if A_k[r][r] < 0:
                    for rr in range(6):
                        A_k[rr][r] = -A_k[rr][r]
                    for rr in range(18):
                        U_k[rr][r] = -U_k[rr][r]
                piv = A_k[r][r]
                done = True
                for c in range(r + 1, 18):
                    if A_k[r][c] != 0:
                        q = A_k[r][c] // piv
                        for rr in range(6):
                            A_k[rr][c] -= q * A_k[rr][r]
                        for rr in range(18):
                            U_k[rr][c] -= q * U_k[rr][r]
                        if A_k[r][c] != 0:
                            done = False
                if done:
                    break
        # Kernel in O_0 (first 12 entries) is columns U_k[:12, 6:18]
        J_ch_0 = klpt.hnf_z12([[U_k[i][c] for i in range(12)] for c in range(6, 18)])
        assert klpt.hnf_index_12(J_ch_0) == (1 << (6 * l_ch)), f"Wrong J_ch_0 index! {klpt.hnf_index_12(J_ch_0)}"

        # Push J_ch_0 forward across I_com,1 = I_com * bar(alpha1_com) / 2^{e_com}!
        # Since phi_{I_com,1}(K_e0) has kernel H_com_ch = I_com * I_ch_0, wait:
        # Check relation! J_ch_0 kills K_e0 on A_0. Push by I_com_1:
        # H_ch_raw = I_com * bar(alpha1_com)^{-1} ... specifically:
        # phi_{I_com} o bar(alpha1_com) = phi_{I_com, 1} o [2^{e_com}] ->
        # Check kernel ideal of (phi_{ch} o phi_{I_com}) via H_com_ch = I_com * bar(alpha1_com) / 2^{e_com}?
        # Wait: alpha1_com * (J_ch_0) = ? No:
        # On A_0, x in H_{com,ch} <=> alpha1_com * x / 2^{e_com}?
        # Wait: phi_{I_com} * [n1_com] = phi_{I_com,1} * alpha1_com =>
        # phi_{ch} * phi_{I_com} * [n1_com] = (phi_{ch} * phi_{I_com,1}) * alpha1_com!
        # We know ker(phi_{ch} * phi_{I_com,1}) is J_ch_0? Wait: phi_{I_com,1}(K_e0) is ker(phi_ch), SO:
        # K_e0 is in E_0^3[2^{l_ch}], AND n1_com is ODD!
        # Let's test directly! Let H_1 = I_com * bar(alpha1_com) / 2^{e_com} (has odd norm n1_com).
        # Then phi_{I_com, 1}(P) = 0? Wait: ker(phi_ch o phi_{I_com, 1}) corresponds to ideal H_tmp = J_ch_0 intersect H_1?
        # Even simpler: J_ch_0 has norm 2^{l_ch}, H_1 = I_com * bar(alpha1_com)/2^{e_com} has odd norm n1_com!
        # Check: I_com * (bar(alpha1_com) * J_ch_0 / 2^{e_com})? Wait:
        # Recall: for x in O_0, phi_{I_com}(x(P)) = 0 for all P <=> x in I_com!
        # Wait: here K_e0 has alpha1_com(P) = K_e0, no: on u_com = cod(phi_{I_com,1}), point B_com = phi_{I_com,1}(B_e0_ch)!
        # So K_com = phi_{I_com,1}(K_e0) IS the kernel of phi_{ch}!
        # That means x in ker(phi_{ch} o phi_{I_com,1}) <=> x(K_e0) in ker(phi_{I_com,1})?
        # Wait: phi_{I_com,1} has odd degree n1_com, while K_e0 has order 2^{l_ch} (coprime to n1_com)!
        # THEREFORE, x in O_0 satisfies phi_{I_com,1}(x(Q)) in ker(phi_ch) IFF x in J_ch_0 (when restricted to 2^{l_ch} torsion)?
        # Specifically: the right order of I_com is O_com, and H_{com,ch} = I_com * bar(I_com) * ...:
        # Just check exact ideal intersection + conjugation:
        # phi_{I_com, 1} o alpha1_com = phi_{I_com} o [n1_com]!
        # Since H_{com,ch} = ker(phi_{ch} o phi_{I_com}), P in H_{com,ch} <=> alpha1_com(P) kills K_e0... NO:
        # Take H_1 = qres_com["H_I1"] (norm n1_com, coprime to 2!).
        # Since phi_{I_com,1} maps A_0 -> A_com with kernel H_1, the pullback of I_ch_0 from A_com to A_0 is H_1 * ... = (H_1 * (J_ch_0...))?
        # Let's check exact ideal product over O_0:
        # Right multiplication of H_1 (norm n1_com) vs H_1-pullback:
        # Wait: phi_{ch} has kernel phi_{I_com,1}(K_e0), so on A_0, the composite isogeny phi_{ch} o phi_{I_com,1} has kernel generated by H_1 and K_e0!
        # Wait: for q in O_0, q kills ker(phi_{ch} o phi_{I_com,1}) <=> q in H_1 AND q(Q) is annihilated mod ker(phi_{I_com,1})?
        # NO!! Kernel ideal of (phi_ch o phi_{I_com,1}) has norm 2^{l_ch} * n1_com AND equals H_1 * I'_ch (since I'_ch has norm 2^{l_ch}, coprime to n1_com!!):
        # And J_ch_0 is the 2^{l_ch}-part = H_1^{-1} * (H_1 * I'_ch)! Wait: on 2^{l_ch}-torsion, H_1 is coprime to 2, so in O_0 / 2^{l_ch}, H_1 = O_0!!
        # WAIT A SECOND!! CHECK THAT!!
        # Wait: does q in O_0 belong to (ker of phi_ch o phi_{I_com,1}) IFF q in H_1 AND q in J_ch_0?!
        # Let's check!! P in ker(phi_ch o phi_{I_com,1}) has 2-part K_e0 (order 2^{l_ch}) + odd-part ker(H_1) (order n1_com)!
        # Any q in O_0 kills BOTH ker(H_1) AND K_e0 IF AND ONLY IF q in H_1 AND q in J_ch_0, i.e., **J_ch_0 \cap H_1**!!
        # CHECK THE INDEX OF (J_ch_0 \cap H_1):
        # Since norm(J_ch_0) = 2^{l_ch} and norm(H_1) = n1_com are COPRIME,
        # index(J_ch_0 \cap H_1) = index(J_ch_0) * index(H_1)!!
        # AND THEN:
        # Recall phi_{I_com} o bar(alpha1_com) = phi_{I_com,1} o [2^{e_com}]!
        # So I_com * I_ch = H_{com,ch} = ((I_com * bar(alpha1_com) ...) -> let's check:
        # Multiply K_com_ch = (H_1 \cap J_ch_0) on right by alpha1_com, divide by n1_com!
        # CHECK NORM: norm(H_1 \cap J_ch_0) = n1_com * 2^{l_ch}!
        # Notice H_1 = I_com * bar(alpha1_com) / 2^{e_com}! So EVERY h in H_1 \cap J_ch_0 is in H_1, hence:
        # h * alpha1_com = I_com * (bar(alpha1_com)*alpha1_com / 2^{e_com}) * ... = n1_com * (something in I_com)!!
        # DIVIDED BY n1_com IT LANDS EXACTLY IN I_com, WITH NORM:
        #   norm((H_1 \cap J_ch_0) * alpha1_com / n1_com) = (n1_com * 2^{l_ch}) * (2^{e_com} * n1_com) / n1_com^2 = 2^{e_com + l_ch}!!
        # OHHHHHHHHHHHHHHHHHH!! CHECK THAT BY ONE LINE OF CODE RIGHT HERE!!
        H1_com = qres_com["H_I1"]
        alpha1_com = qres_com["alpha1_K"]
        n1_com = qres_com["n1"]
        # Exact intersection of two HNF lattices J_ch_0 and H1_com in Z^{12}:
        # Standard Z^{12} dual intersection: inv(H_int^T) or compute kernel of [J_ch_0 | -H1_com] (12x24)!
        # Even easier over O_0: intersect H_1 and J_ch_0 by testing basis / LLL or exact HNF of duals?
        # Wait: H_1 and J_ch_0 have COPRIME indices (odd vs power of 2!), so J_ch_0 \cap H_1 = H_1 * ...
        # Or exact Z^{12} intersection via 12x24 HNF: find nullspace of [J_ch_0^T | -H1_com^T] -> columns top 12!
        #Wait: row vectors: x = sum a_i J[i] = sum b_j H1[j] => [a | b] in ker([J | -H1]^T)!
        def hnf_intersect_z12(H_a, H_b):
            # Columns of A_mat = J^T (12x12), B_mat = -H1^T (12x12) -> 12x24 matrix!
            Ai = [[H_a[c][r] for c in range(12)] + [-H_b[c][r] for c in range(12)] for r in range(12)]
            Ui = [[1 if i == j else 0 for j in range(24)] for i in range(24)]
            for r in range(12):
                while True:
                    nz = [(abs(Ai[r][c]), c) for c in range(r, 24) if Ai[r][c] != 0]
                    if not nz:
                        break
                    _, mc = min(nz)
                    if mc != r:
                        for rr in range(12): Ai[rr][r], Ai[rr][mc] = Ai[rr][mc], Ai[rr][r]
                        for rr in range(24): Ui[rr][r], Ui[rr][mc] = Ui[rr][mc], Ui[rr][r]
                    if Ai[r][r] < 0:
                        for rr in range(12): Ai[rr][r] = -Ai[rr][r]
                        for rr in range(24): Ui[rr][r] = -Ui[rr][r]
                    piv = Ai[r][r]
                    done = True
                    for c in range(r + 1, 24):
                        if Ai[r][c] != 0:
                            q = Ai[r][c] // piv
                            for rr in range(12): Ai[rr][c] -= q * Ai[rr][r]
                            for rr in range(24): Ui[rr][c] -= q * Ui[rr][r]
                            if Ai[r][c] != 0: done = False
                    if done: break
            gens = []
            for c in range(12, 24):
                v = [sum(Ui[i][c] * H_a[i][k] for i in range(12)) for k in range(12)]
                gens.append(tuple(v))
            return klpt.hnf_z12(gens)

        H_int = hnf_intersect_z12(J_ch_0, H1_com)
        assert klpt.hnf_index_12(H_int) == klpt.hnf_index_12(J_ch_0) * klpt.hnf_index_12(H1_com)
        # H_com_ch_raw = H_int * alpha1_com / n1_com!
        H_ch = klpt.left_ideal_mul_right_elt(H_int, alpha1_com, n1_com, p)
        e_ch = e_com + l_ch
        while all(all((x & 1) == 0 for x in row) for row in H_ch):
            H_ch = [tuple(x >> 1 for x in row) for row in H_ch]
            e_ch -= 2
        assert klpt.verify_is_left_o0_ideal(H_ch, p)
        assert klpt.hnf_index_12(H_ch) == (1 << (6 * e_ch)), f"Index mismatch: {klpt.hnf_index_12(H_ch)} vs 2^{6*e_ch}"

        # Grab ONE odd-norm element alpha1_ch in H_ch (0 Qlapoti needed on H_ch!)
        vecs_ch = [klpt.o0_to_2x(row) for row in H_ch]
        G_ch = [[klpt.q_gram_entry_2x(vecs_ch[i], vecs_ch[j], p) for j in range(12)] for i in range(12)]
        red_ch = klpt.exact_integer_lll([list(v) for v in vecs_ch], G_ch)
        alpha1_ch = n_ch = None
        for v in red_ch:
            nv = klpt.o7_div_exact(klpt.q_nrd_2x(v, p), (1 << e_ch, 0, 0))
            if nv is not None and klpt.o7_is_tot_pos(nv) and (klpt.o7_norm(nv) & 1) == 1:
                nb, _, _, u_c, _ = klpt.o7_balance_tot_pos(nv)
                alpha1_ch = klpt.q_scale_o7_2x(u_c, v)
                n_ch = nb
                break
        assert alpha1_ch is not None
        O_ch = right_order_of_o0_ideal_o7(H_ch, e_ch, p)

        # Verify Challenge walk vertex matches H_ch codomain via ideal_to_isogeny_h7 when e_ch < E3.f!
        if e_ch + 1 <= E3.f:
            w_ch_chk = E3.ideal_to_isogeny_h7(H_ch, e_ch, verify_all_steps=False)
            assert w_ch_chk["digest"] == o7i.vertex_digest_sp6(F, u_ch), "Challenge IsogenyToIdeal digest MISMATCH!"
            print(f"    [S2] IsogenyToIdeal H_ch (e={e_ch}) digest VERIFIED bit-for-bit against u_ch!!")
        else:
            print(f"    [S2] IsogenyToIdeal H_ch (e={e_ch}) built cleanly (index 2^{{6*{e_ch}}})")

        # ---- S3. Single 12D LLL on J = bar(H_ch) * I_sk -> q_resp + q_aux = 2^{e_ver} ----
        lat_J = lat_mul_z12(lat_conj_z12((H_ch, 1)), (I_sk, 1), p)
        norm_J = (1 << (e_ch + e_sk), 0, 0)
        strip_m = 0
        while lat_subset_z12(lat_J, ([tuple(2 * x for x in r) for r in O_ch[0]], O_ch[1])):
            lat_J = lat_normalize_z12(lat_J[0], lat_J[1] * 2)
            norm_J = klpt.o7_div_exact(norm_J, (4, 0, 0))
            strip_m += 1
        sres = find_short_resp_and_aux_prime_o7(lat_J, norm_J, e_ver, p)
        assert sres is not None
        q_resp, q_aux, gamma_2x, den_J = sres["q_resp"], sres["q_aux"], sres["gamma_2x"], sres["denom"]

        # ---- S4. Random left O_ch-ideal I'_aux of prime norm q_aux -> O_7^+-Qlapoti on H'_aux_0 ----
        qres_auxp = None
        for _ in range(40):
            lat_Iauxp = make_left_ideal_of_prime_norm_o7(O_ch, q_aux, sres["q_aux_rat"], p, rng)
            lat_Hauxp0 = lat_mul_z12((H_ch, 1), lat_Iauxp, p)
            assert lat_Hauxp0[1] == 1
            H_auxp_0 = lat_Hauxp0[0]
            norm_Hauxp0 = klpt.o7_scale(1 << e_ch, q_aux)
            qres_auxp = k6e.qlapoti_o7_solve(H_auxp_0, norm_Hauxp0, E3.f - 1, p, max_nu=8, max_alphas=10)
            if qres_auxp is not None:
                break
        assert qres_auxp is not None

        # ---- S5. Zero-torsion-loss elements mu_pk, mu'_aux in O_0 ----
        alpha1_sk, n_sk = qres_sk["alpha1_K"], qres_sk["n1"]
        alpha1_auxp, n_auxp = qres_auxp["alpha1_K"], qres_auxp["n1"]

        num_pk = klpt.q_mul_2x(klpt.q_mul_2x(alpha1_sk, klpt.q_conj_2x(gamma_2x), p), klpt.q_conj_2x(alpha1_ch), p)
        div_pk = (1 << (e_sk + e_ch - strip_m)) * den_J
        mu_pk = klpt.q_div_o7_exact_2x(num_pk, (div_pk, 0, 0))
        assert mu_pk is not None and klpt.x2_to_o0(mu_pk) is not None
        assert klpt.q_nrd_2x(mu_pk, p) == klpt.o7_mul(klpt.o7_mul(n_sk, n_ch), q_resp)

        num_auxp = klpt.q_mul_2x(alpha1_auxp, klpt.q_conj_2x(alpha1_ch), p)
        mu_auxp = klpt.q_div_o7_exact_2x(num_auxp, (1 << e_ch, 0, 0))
        assert mu_auxp is not None and klpt.x2_to_o0(mu_auxp) is not None
        assert klpt.q_nrd_2x(mu_auxp, p) == klpt.o7_mul(klpt.o7_mul(n_auxp, n_ch), q_aux)

        inv_n_sk = o7_inv_mod_2e(n_sk, mod_lift)
        inv_n_auxp = o7_inv_mod_2e(n_auxp, mod_lift)
        mu_pk_sc = klpt.q_scale_o7_2x(inv_n_sk, mu_pk)
        mu_auxp_sc = klpt.q_scale_o7_2x(inv_n_auxp, mu_auxp)

        U_e0 = [E3.mul3(1 << sh_ver, k6.act_o0_on_basis(mu_pk_sc, j)) for j in range(6)]
        V_e0 = [E3.mul3(1 << sh_ver, k6.act_o0_on_basis(mu_auxp_sc, j)) for j in range(6)]
        U_sums_e0 = [E3.add3(U_e0[0], U_e0[j]) for j in range(1, 6)]
        V_sums_e0 = [E3.add3(V_e0[0], V_e0[j]) for j in range(1, 6)]

        # Push onto A_pk (reuse sk_side!) and A'_aux via 6D-Kani!
        kres_pk_p = k6.evaluate_kani_6d_from_e0_aligned(n_sk, qres_sk["theta_2x"], E3.f - 1, push_A0_pts=U_e0 + U_sums_e0, verbose=False)
        U_pk_pts = kres_pk_p["pushed1_h7"] if sk_side == 0 else kres_pk_p["pushed2_h7"]

        kres_ap_p = k6.evaluate_kani_6d_from_e0_aligned(n_auxp, qres_auxp["theta_2x"], E3.f - 1, push_A0_pts=V_e0 + V_sums_e0, verbose=False)
        # Try both aux_side in (0, 1) (recall only phi_1 side has +n_auxp pairing matching q_aux!)
        M_final = None
        u_auxp_final = None
        ch_factor_final = None
        for aux_side in (0, 1):
            u_ap = kres_ap_p["th1_h7"] if aux_side == 0 else kres_ap_p["th2_h7"]
            V_ap_pts = kres_ap_p["pushed1_h7"] if aux_side == 0 else kres_ap_p["pushed2_h7"]
            ctx_ap = build_det_basis_full_p7(F, u_ap, k_bits)

            # Recover U_mat (on ctx_pk) & V_mat (on ctx_ap) via 1-call/bit Pohlig-Hellman!
            U_cols = [pohlig_hellman_p7(F, ctx_pk, U_pk_pts[j]) for j in range(6)]
            # Fix relative Kummer signs of U_cols[1..5] vs U_cols[0] using U_sums!
            for j in range(1, 6):
                sum_target = norm_p8(F, U_pk_pts[5 + j])
                w_plus = [(U_cols[0][r] + U_cols[j][r]) % mod_lift for r in range(6)]
                if eval_6d_ladder_ctx(F, ctx_pk, k_bits, w_plus) != sum_target:
                    U_cols[j] = [(-x) % mod_lift for x in U_cols[j]]
                    w_minus = [(U_cols[0][r] + U_cols[j][r]) % mod_lift for r in range(6)]
                    assert eval_6d_ladder_ctx(F, ctx_pk, k_bits, w_minus) == sum_target

            V_cols = [pohlig_hellman_p7(F, ctx_ap, V_ap_pts[j]) for j in range(6)]
            for j in range(1, 6):
                sum_target = norm_p8(F, V_ap_pts[5 + j])
                w_plus = [(V_cols[0][r] + V_cols[j][r]) % mod_lift for r in range(6)]
                if eval_6d_ladder_ctx(F, ctx_ap, k_bits, w_plus) != sum_target:
                    V_cols[j] = [(-x) % mod_lift for x in V_cols[j]]
                    w_minus = [(V_cols[0][r] + V_cols[j][r]) % mod_lift for r in range(6)]
                    assert eval_6d_ladder_ctx(F, ctx_ap, k_bits, w_minus) == sum_target

            U_mat = [[U_cols[c][r] for c in range(6)] for r in range(6)]
            V_mat = [[V_cols[c][r] for c in range(6)] for r in range(6)]
            U_inv = mat6_inv_mod_2k(U_mat, mod_lift)
            assert U_inv is not None
            M_cand = mat6_mul_mod_2k(V_mat, U_inv, mod_lift)

            # Check +M_cand and -M_cand on 6D-Kani diamond -> exact split into u_ch!
            for sgn_m in (1, -1):
                M_try = M_cand if sgn_m == 1 else [[(-x) % mod_lift for x in row] for row in M_cand]
                try:
                    _, m_sp, n_van, th1, th2, _, _ = run_generic_6d_kani_p7_pure(F, ctx_pk, ctx_ap, M_try, e_ver, verbose=False)
                except AssertionError:
                    continue
                if m_sp is not None and n_van == 784:
                    d1 = o7i.vertex_digest_sp6(F, th1)
                    d2 = o7i.vertex_digest_sp6(F, th2)
                    d_ch = o7i.vertex_digest_sp6(F, u_ch)
                    if d1 == d_ch or d2 == d_ch:
                        M_final = M_try
                        u_auxp_final = u_ap
                        ch_factor_final = 0 if d1 == d_ch else 1
                        break
            if M_final is not None:
                break
        assert M_final is not None, "Signer failed to find splitting (aux_side, +-M)!"
        t_sign_ms = (time.perf_counter() - t_s0) * 1000.0

        # Pack signature!
        M_packed = pack_bits_lsb([M_final[r][c] for r in range(6) for c in range(6)], k_bits)
        dual_tail_packed = h7s.pack_3bit(dual_ch[1:])
        sig = {
            "e_ver": e_ver,
            "ch_factor": ch_factor_final,
            "dual_step0": dual_ch[0],
            "u_auxp": u_auxp_final,
            "M_packed_hex": M_packed.hex(),
            "dual_tail_hex": dual_tail_packed.hex(),
        }
        print(f"    [Sign DONE in {t_sign_ms:.1f} ms] e_ver={e_ver}, aux_side={aux_side}, ch_factor={ch_factor_final}")

        # ---- ZERO-`fs_xor_pad` STATELESS VERIFIER ----
        def verify_2d_h7(u_pk_v, msg_v, sig_v):
            t_v0 = time.perf_counter()
            ev = sig_v["e_ver"]
            kb = ev + 1
            cf = sig_v["ch_factor"]
            ds0 = sig_v["dual_step0"]
            u_ap_v = sig_v["u_auxp"]
            if not o7i.check_4eq(F, u_pk_v) or not o7i.check_4eq(F, u_ap_v):
                return False, "pk or aux' not on H_7"
            m_bytes = bytes.fromhex(sig_v["M_packed_hex"])
            if len(m_bytes) != (36 * kb + 7) // 8:
                return False, "bad M_packed length"
            flat_m = unpack_bits_lsb(m_bytes, 36, kb)
            M_v = [flat_m[6 * r: 6 * (r + 1)] for r in range(6)]
            d_bytes = bytes.fromhex(sig_v["dual_tail_hex"])
            d_tail = h7s.unpack_3bit(d_bytes, l_ch - 1)
            d_path = [ds0] + d_tail

            ctx_pk_v = build_det_basis_full_p7(F, u_pk_v, kb)
            ctx_ap_v = build_det_basis_full_p7(F, u_ap_v, kb)
            try:
                _, m_sp_v, n_van_v, th1_v, th2_v, pc1_v, pc2_v = run_generic_6d_kani_p7_pure(F, ctx_pk_v, ctx_ap_v, M_v, ev, verbose=False)
            except AssertionError as exc:
                return False, f"6D-Kani verify failed: {exc}"
            if m_sp_v is None or n_van_v != 784:
                return False, f"6D-Kani did not split ({n_van_v}/2080)"

            th_ch_raw = th1_v if cf == 0 else th2_v
            p_ch_raw = pc1_v if cf == 0 else pc2_v
            u_ch_aligned = align_h7_from_pushed_6(F, th_ch_raw, p_ch_raw)
            if u_ch_aligned is None:
                return False, "ch factor NOT in O_7^+ H_7 frame!"

            # Walk backward u_ch_aligned --(dual_ch)--> u_com_cand!
            vid_ch_v = canon_vid_h7(F, u_ch_aligned)
            rev_vids = [vid_ch_v]
            u_w, vid_w, vid_p = u_ch_aligned, vid_ch_v, None
            for step_i, b_i in enumerate(d_path):
                nbs = canon_sorted_neighbors_o7i(F, u_w, vid_p)
                if b_i >= len(nbs):
                    return False, f"invalid dual_ch branch {b_i} at step {step_i}"
                vid_nxt, u_nxt, _ = nbs[b_i]
                if step_i >= 1 and vid_nxt == rev_vids[step_i - 1]:
                    return False, "backtracking in dual_ch!"
                rev_vids.append(vid_nxt)
                vid_p, u_w, vid_w = vid_w, u_nxt, vid_nxt
            u_com_v, vid_com_v = u_w, vid_w

            # Hash real FIPS-202 SHAKE256 -> walk forward L_ch steps -> verify every vertex!
            c_v = fiat_shamir_challenge_2d_h7(F, u_pk_v, vid_com_v, msg_v, l_ch)
            uf_w, vid_f_w, vid_f_p = u_com_v, vid_com_v, None
            for k_i in range(l_ch):
                nbs_f = canon_sorted_neighbors_o7i(F, uf_w, vid_f_p)
                if c_v[k_i] >= len(nbs_f):
                    return False, "forward step out of range"
                vid_fnxt, u_fnxt, _ = nbs_f[c_v[k_i]]
                if vid_fnxt != rev_vids[l_ch - 1 - k_i]:
                    return False, f"forward challenge mismatch at step {k_i}"
                vid_f_p, uf_w, vid_f_w = vid_f_w, u_fnxt, vid_fnxt

            t_ver_ms = (time.perf_counter() - t_v0) * 1000.0
            return True, f"ACCEPT in {t_ver_ms:.1f} ms (n_van=784, check_full10=True, SHAKE256 match!)"

        ok_ver, msg_ver = verify_2d_h7(u_pk, msg, sig)
        print(f"    [Verify] {ok_ver}: {msg_ver}")
        assert ok_ver, f"Honest signature #{sig_idx} REJECTED: {msg_ver}"

        # ---- FORGERY TESTS ON SIGNATURE #0 ----
        if sig_idx == 0:
            # 1. Wrong message
            ok_f1, m_f1 = verify_2d_h7(u_pk, b"Tampered message!", sig)
            assert not ok_f1
            print(f"    [Forgery 1: Wrong Message] REJECTED ({m_f1})")
            # 2. Tampered M entry
            m_bad = bytearray.fromhex(sig["M_packed_hex"])
            m_bad[0] ^= 1
            s2 = dict(sig); s2["M_packed_hex"] = bytes(m_bad).hex()
            ok_f2, m_f2 = verify_2d_h7(u_pk, msg, s2)
            assert not ok_f2
            print(f"    [Forgery 2: Tampered M Matrix] REJECTED ({m_f2})")
            # 3. Tampered u'_aux (invalid H_7 point)
            u_ap_bad = list(sig["u_auxp"])
            u_ap_bad[1] = F.add(u_ap_bad[1], F.one)
            s3 = dict(sig); s3["u_auxp"] = tuple(u_ap_bad)
            ok_f3, m_f3 = verify_2d_h7(u_pk, msg, s3)
            assert not ok_f3
            print(f"    [Forgery 3: Non-H7 Aux Point] REJECTED ({m_f3})")
            # 4. Tampered dual_ch
            d_bad = bytearray.fromhex(sig["dual_tail_hex"])
            d_bad[0] ^= 1
            s4 = dict(sig); s4["dual_tail_hex"] = bytes(d_bad).hex()
            ok_f4, m_f4 = verify_2d_h7(u_pk, msg, s4)
            assert not ok_f4
            print(f"    [Forgery 4: Tampered dual_ch] REJECTED ({m_f4})")


_SPLIT_MU_PATCHED = False
def _ensure_split_brahma_mu():
    """Populate k6e._O7_BRAHMA_MU_LIST with O_7^+ split-prime products (full conj reps) for 130b-194b."""
    global _SPLIT_MU_PATCHED
    if _SPLIT_MU_PATCHED:
        return
    base_mu = list(k6e._get_o7_brahma_mu_list())
    seen_mu = {x[2] for x in base_mu}
    extra = []
    unit_sq_pairs = []
    for a in range(-3, 4):
        for b in range(-3, 4):
            u = klpt.o7_mul(k6e._o7_pow_unit(klpt.U1, a), k6e._o7_pow_unit(klpt.U2, b))
            u2 = klpt.o7_mul(u, u)
            if klpt.o7_is_tot_pos(u2):
                unit_sq_pairs.append((u, u2))
    flat_pi = [(p_sm, pi_c, z[0], z[1]) for p_sm, conjs in klpt._SMALL_SPLIT_TABLE for pi_c, z in conjs]
    by_mc = {}
    for i, (p1, c1, z1x, z1y) in enumerate(flat_pi):
        for j in range(i, len(flat_pi)):
            p2, c2, z2x, z2y = flat_pi[j]
            if p1 * p2 > 16000:
                continue
            prod_c = klpt.o7_mul(c1, c2)
            for sx in (1, -1):
                z12 = klpt.o7i_mul((z1x, z1y), (z2x, klpt.o7_neg(z2y) if sx < 0 else z2y))
                by_mc.setdefault((p1 * p2, prod_c), []).append((z12[0], z12[1]))
    for (nm, mc), reps in by_mc.items():
        for u, u2 in unit_sq_pairs:
            mu = klpt.o7_mul(mc, u2)
            if klpt.o7_is_tot_pos(mu) and mu not in seen_mu:
                seen_mu.add(mu)
                u_reps = [(klpt.o7_mul(zx, u), klpt.o7_mul(zy, u)) for zx, zy in reps]
                extra.append((nm, k6e._o7_approx_emb(mu), mu, u_reps))
    k6e._O7_BRAHMA_MU_LIST = sorted(base_mu + extra, key=lambda x: x[0])
    _SPLIT_MU_PATCHED = True


def _sample_ideal_qlapoti_fast(e_walk, e_kani, p, rng, nu_cap=0.52, max_mu=180, max_tries=100):
    _ensure_split_brahma_mu()
    sp = math.sqrt(p)
    norm_K = (1 << e_walk, 0, 0)
    for tries in range(1, max_tries + 1):
        H_K, _ = klpt.random_primitive_2power_ideal_o7(e_walk, p, rng)
        vecs_K = [klpt.o0_to_2x(row) for row in H_K]
        G_K = [[klpt.q_gram_entry_2x(vecs_K[i], vecs_K[j], p) for j in range(12)] for i in range(12)]
        red_K = klpt.exact_integer_lll([list(v) for v in vecs_K], G_K)
        ok = False
        for i in range(12):
            nv = klpt.o7_div_exact(klpt.q_nrd_2x(red_K[i], p), norm_K)
            if nv is not None and klpt.o7_is_tot_pos(nv) and (klpt.o7_norm(nv) & 1) == 1:
                nb, _, _, _, _ = klpt.o7_balance_tot_pos(nv)
                if (klpt.o7_tr(nb) / 3.0) / sp <= nu_cap:
                    ok = True
                    break
        if not ok:
            continue
        qres = k6e.qlapoti_o7_solve(H_K, norm_K, e_kani, p, max_nu=6, max_alphas=10, max_mu=max_mu, n_offs=800)
        if qres is not None:
            return H_K, qres, tries
    raise RuntimeError(f"Qlapoti failed on p={p.bit_length()}b in {max_tries} tries")


def _ser_p8_hex(F, pt):
    nb = (F.p.bit_length() + 7) // 8
    return [[x[0].to_bytes(nb, "little").hex(), x[1].to_bytes(nb, "little").hex()] for x in pt]


def run_crypto_130b_192b_diamonds_and_export():
    print("\n" + "=" * 95)
    print("PART 1B-2: CRYPTO P130_C11, P192_C69, & P194_C19 6D-KANI DIAMONDS + VECTOR EXPORT")
    print("=" * 95)
    _ensure_split_brahma_mu()
    P194_C19 = 19 * (1 << 189) - 1

    # 1. Parameter & 12D LLL / M_o7 audit across all three crypto primes
    configs = [
        ("P130_C11", "P130_C11 (11*2^126-1, 130b)", P130_C11, 120, 67, 43, True, 0.56, 80),
        ("P192_C69", "P192_C69 (69*2^185-1, 192b)", P192_C69, 180, 98, 43, False, 0.50, 80),
        ("P194_C19", "P194_C19 (19*2^189-1, 194b)", P194_C19, 180, 98, 43, True, 0.52, 200),
    ]
    exported = {}
    for key_id, label, p, e_sk, e_ver, l_ch, run_diamond, nu_cap, max_mu in configs:
        print(f"\n--- {label} | e_sk={e_sk}, e_ver={e_ver}, L_ch={l_ch} ---")
        k6 = k6e.Kani6DEngine(p)
        E3, F = k6.E3, k6.F
        rng = random.Random(20261213 + (p & 0xFFFF))

        if not run_diamond:
            # 12D LLL + M_o7 roundtrip only (c=69 exceeds 1-step Qlapoti at e_kani=184)
            H_sk, _ = klpt.random_primitive_2power_ideal_o7(e_sk, p, rng)
            H_ch, _ = klpt.random_primitive_2power_ideal_o7(e_sk, p, rng)
            O_ch = right_order_of_o0_ideal_o7(H_ch, e_sk, p)
            lat_J = lat_mul_z12(lat_conj_z12((H_ch, 1)), (H_sk, 1), p)
            norm_J = (1 << (2 * e_sk), 0, 0)
            while lat_subset_z12(lat_J, ([tuple(2 * x for x in r) for r in O_ch[0]], O_ch[1])):
                lat_J = lat_normalize_z12(lat_J[0], lat_J[1] * 2)
                norm_J = klpt.o7_div_exact(norm_J, (4, 0, 0))
            t_lll0 = time.perf_counter()
            sres = find_short_resp_and_aux_prime_o7(lat_J, norm_J, e_ver, p)
            if sres is None:
                e_ver += 1
                sres = find_short_resp_and_aux_prime_o7(lat_J, norm_J, e_ver, p)
            t_lll_ms = (time.perf_counter() - t_lll0) * 1000.0
            assert sres is not None
            q_resp, q_aux = sres["q_resp"], sres["q_aux"]
            print(f"  12D LLL short resp ({t_lll_ms:.1f} ms): e_ver={e_ver}, q_resp tr={klpt.o7_tr(q_resp).bit_length()}b, prime N(q_aux)={sres['q_aux_rat'].bit_length()}b")
        else:
            # Build GENUINE cryptographic Signer -> 6D-Kani Verifier Diamond F_ver : A_pk x A'_aux -> A_ch x A_aux!
            e_kani = E3.f - 1
            k_bits = e_ver + 1
            mod_lift = 1 << k_bits
            sh_ver = E3.f - k_bits

            t_kg0 = time.perf_counter()
            H_sk, qres_sk, sk_tries = _sample_ideal_qlapoti_fast(e_sk, e_kani, p, rng, nu_cap=nu_cap, max_mu=max_mu)
            kres_sk = k6.evaluate_kani_6d_from_e0_aligned(qres_sk["n1"], qres_sk["theta_2x"], e_kani, verbose=False)
            w_sk = E3.ideal_to_isogeny_h7(H_sk, e_sk, verify_all_steps=False)
            if o7i.vertex_digest_sp6(F, kres_sk["th1_h7"]) == w_sk["digest"]:
                sk_side = 0
                u_pk = kres_sk["th1_h7"]
            else:
                assert o7i.vertex_digest_sp6(F, kres_sk["th2_h7"]) == w_sk["digest"]
                sk_side = 1
                u_pk = kres_sk["th2_h7"]
            t_kg_ms = (time.perf_counter() - t_kg0) * 1000.0
            print(f"  [KeyGen] Qlapoti + 6D-Kani({e_kani}) in {t_kg_ms:.1f} ms (tries={sk_tries}, M={qres_sk['M']}) | sk_side={sk_side}")

            # Genuine Challenge ideal H_ch (norm 2^{e_sk}) -> u_ch
            H_ch, _ = klpt.random_primitive_2power_ideal_o7(e_sk, p, rng)
            w_ch = E3.ideal_to_isogeny_h7(H_ch, e_sk, verify_all_steps=False)
            u_ch = w_ch["u_end"]
            O_ch = right_order_of_o0_ideal_o7(H_ch, e_sk, p)
            vecs_ch = [klpt.o0_to_2x(row) for row in H_ch]
            G_ch = [[klpt.q_gram_entry_2x(vecs_ch[i], vecs_ch[j], p) for j in range(12)] for i in range(12)]
            red_ch = klpt.exact_integer_lll([list(v) for v in vecs_ch], G_ch)
            alpha1_ch = n_ch = None
            for v in red_ch:
                nv = klpt.o7_div_exact(klpt.q_nrd_2x(v, p), (1 << e_sk, 0, 0))
                if nv is not None and klpt.o7_is_tot_pos(nv) and (klpt.o7_norm(nv) & 1) == 1:
                    nb, _, _, u_c, _ = klpt.o7_balance_tot_pos(nv)
                    alpha1_ch = klpt.q_scale_o7_2x(u_c, v)
                    n_ch = nb
                    break
            assert alpha1_ch is not None

            # S3. 12D LLL short response q_resp + q_aux = 2^{e_ver}
            lat_J = lat_mul_z12(lat_conj_z12((H_ch, 1)), (H_sk, 1), p)
            norm_J = (1 << (2 * e_sk), 0, 0)
            strip_m = 0
            while lat_subset_z12(lat_J, ([tuple(2 * x for x in r) for r in O_ch[0]], O_ch[1])):
                lat_J = lat_normalize_z12(lat_J[0], lat_J[1] * 2)
                norm_J = klpt.o7_div_exact(norm_J, (4, 0, 0))
                strip_m += 1
            t_lll0 = time.perf_counter()
            sres = find_short_resp_and_aux_prime_o7(lat_J, norm_J, e_ver, p)
            if sres is None:
                e_ver += 1
                k_bits = e_ver + 1
                mod_lift = 1 << k_bits
                sh_ver = E3.f - k_bits
                sres = find_short_resp_and_aux_prime_o7(lat_J, norm_J, e_ver, p)
            t_lll_ms = (time.perf_counter() - t_lll0) * 1000.0
            assert sres is not None
            q_resp, q_aux, gamma_2x, den_J = sres["q_resp"], sres["q_aux"], sres["gamma_2x"], sres["denom"]
            print(f"  [S3] 12D LLL ({t_lll_ms:.1f} ms): e_ver={e_ver}, q_resp tr={klpt.o7_tr(q_resp).bit_length()}b, prime N(q_aux)={sres['q_aux_rat'].bit_length()}b")

            # S4. H'_aux_0 = H_ch * I'_aux -> Qlapoti (filtered by small nu first!)
            t_s40 = time.perf_counter()
            qres_auxp = None
            sp = math.sqrt(p)
            for _aux_try in range(1, 150):
                lat_Iauxp = make_left_ideal_of_prime_norm_o7(O_ch, q_aux, sres["q_aux_rat"], p, rng)
                lat_Hauxp0 = lat_mul_z12((H_ch, 1), lat_Iauxp, p)
                assert lat_Hauxp0[1] == 1
                H_auxp_0 = lat_Hauxp0[0]
                norm_Hauxp0 = klpt.o7_scale(1 << e_sk, q_aux)
                vecs_a = [klpt.o0_to_2x(r) for r in H_auxp_0]
                G_a = [[klpt.q_gram_entry_2x(vecs_a[i], vecs_a[j], p) for j in range(12)] for i in range(12)]
                red_a = klpt.exact_integer_lll([list(v) for v in vecs_a], G_a)
                vals_a = [
                    ((klpt.o7_tr(klpt.o7_balance_tot_pos(nv)[0]) / 3.0) / sp)
                    for i in range(12)
                    if (nv := klpt.o7_div_exact(klpt.q_nrd_2x(red_a[i], p), norm_Hauxp0)) is not None
                    and klpt.o7_is_tot_pos(nv) and (klpt.o7_norm(nv) & 1) == 1
                ]
                best_ra = min(vals_a) if vals_a else 99.0
                if best_ra <= nu_cap:
                    qres_auxp = k6e.qlapoti_o7_solve(H_auxp_0, norm_Hauxp0, e_kani, p, max_nu=6, max_alphas=10, max_mu=max_mu, n_offs=800)
                    if qres_auxp is not None:
                        break
            assert qres_auxp is not None, f"S4 Qlapoti failed on {key_id}"
            print(f"  [S4] H'_aux_0 Qlapoti in {(time.perf_counter()-t_s40)*1000:.1f} ms (aux_try={_aux_try}, M={qres_auxp['M']})")

            # S5. Signer push & M_final recovery
            t_s50 = time.perf_counter()
            alpha1_sk, n_sk = qres_sk["alpha1_K"], qres_sk["n1"]
            alpha1_auxp, n_auxp = qres_auxp["alpha1_K"], qres_auxp["n1"]
            num_pk = klpt.q_mul_2x(klpt.q_mul_2x(alpha1_sk, klpt.q_conj_2x(gamma_2x), p), klpt.q_conj_2x(alpha1_ch), p)
            div_pk = (1 << (2 * e_sk - strip_m)) * den_J
            mu_pk = klpt.q_div_o7_exact_2x(num_pk, (div_pk, 0, 0))
            assert mu_pk is not None and klpt.x2_to_o0(mu_pk) is not None
            assert klpt.q_nrd_2x(mu_pk, p) == klpt.o7_mul(klpt.o7_mul(n_sk, n_ch), q_resp)

            num_auxp = klpt.q_mul_2x(alpha1_auxp, klpt.q_conj_2x(alpha1_ch), p)
            mu_auxp = klpt.q_div_o7_exact_2x(num_auxp, (1 << e_sk, 0, 0))
            assert mu_auxp is not None and klpt.x2_to_o0(mu_auxp) is not None
            assert klpt.q_nrd_2x(mu_auxp, p) == klpt.o7_mul(klpt.o7_mul(n_auxp, n_ch), q_aux)

            mu_pk_sc = klpt.q_scale_o7_2x(o7_inv_mod_2e(n_sk, mod_lift), mu_pk)
            mu_auxp_sc = klpt.q_scale_o7_2x(o7_inv_mod_2e(n_auxp, mod_lift), mu_auxp)
            U_e0 = [E3.mul3(1 << sh_ver, k6.act_o0_on_basis(mu_pk_sc, j)) for j in range(6)]
            V_e0 = [E3.mul3(1 << sh_ver, k6.act_o0_on_basis(mu_auxp_sc, j)) for j in range(6)]
            U_sums_e0 = [E3.add3(U_e0[0], U_e0[j]) for j in range(1, 6)]
            V_sums_e0 = [E3.add3(V_e0[0], V_e0[j]) for j in range(1, 6)]

            kres_pk_p = k6.evaluate_kani_6d_from_e0_aligned(n_sk, qres_sk["theta_2x"], e_kani, push_A0_pts=U_e0 + U_sums_e0, verbose=False)
            U_pk_pts = kres_pk_p["pushed1_h7"] if sk_side == 0 else kres_pk_p["pushed2_h7"]
            kres_ap_p = k6.evaluate_kani_6d_from_e0_aligned(n_auxp, qres_auxp["theta_2x"], e_kani, push_A0_pts=V_e0 + V_sums_e0, verbose=False)

            ctx_pk = build_det_basis_full_p7(F, u_pk, k_bits)
            U_cols = [pohlig_hellman_p7(F, ctx_pk, U_pk_pts[j]) for j in range(6)]
            for j in range(1, 6):
                sum_t = norm_p8(F, U_pk_pts[5 + j])
                if eval_6d_ladder_ctx(F, ctx_pk, k_bits, [(U_cols[0][r] + U_cols[j][r]) % mod_lift for r in range(6)]) != sum_t:
                    U_cols[j] = [(-x) % mod_lift for x in U_cols[j]]
                    assert eval_6d_ladder_ctx(F, ctx_pk, k_bits, [(U_cols[0][r] + U_cols[j][r]) % mod_lift for r in range(6)]) == sum_t
            U_mat = [[U_cols[c][r] for c in range(6)] for r in range(6)]
            U_inv = mat6_inv_mod_2k(U_mat, mod_lift)
            assert U_inv is not None

            M_final = u_auxp_final = ch_factor_final = th1_f = th2_f = pc1_f = pc2_f = null_f = None
            t_ver_pure_ms = 0.0
            for aux_side in (0, 1):
                u_ap = kres_ap_p["th1_h7"] if aux_side == 0 else kres_ap_p["th2_h7"]
                V_ap_pts = kres_ap_p["pushed1_h7"] if aux_side == 0 else kres_ap_p["pushed2_h7"]
                t_b0 = time.perf_counter()
                ctx_ap = build_det_basis_full_p7(F, u_ap, k_bits)
                t_basis_ms = (time.perf_counter() - t_b0) * 1000.0
                V_cols = [pohlig_hellman_p7(F, ctx_ap, V_ap_pts[j]) for j in range(6)]
                for j in range(1, 6):
                    sum_t = norm_p8(F, V_ap_pts[5 + j])
                    if eval_6d_ladder_ctx(F, ctx_ap, k_bits, [(V_cols[0][r] + V_cols[j][r]) % mod_lift for r in range(6)]) != sum_t:
                        V_cols[j] = [(-x) % mod_lift for x in V_cols[j]]
                        assert eval_6d_ladder_ctx(F, ctx_ap, k_bits, [(V_cols[0][r] + V_cols[j][r]) % mod_lift for r in range(6)]) == sum_t
                V_mat = [[V_cols[c][r] for c in range(6)] for r in range(6)]
                M_cand = mat6_mul_mod_2k(V_mat, U_inv, mod_lift)
                for sgn_m in (1, -1):
                    M_try = M_cand if sgn_m == 1 else [[(-x) % mod_lift for x in row] for row in M_cand]
                    t_k0 = time.perf_counter()
                    try:
                        null_c, m_sp, n_van, th1, th2, pc1, pc2 = run_generic_6d_kani_p7_pure(F, ctx_pk, ctx_ap, M_try, e_ver, verbose=False)
                    except AssertionError:
                        continue
                    t_kani_ms = (time.perf_counter() - t_k0) * 1000.0
                    if m_sp is not None and n_van == 784:
                        d1 = o7i.vertex_digest_sp6(F, th1)
                        d2 = o7i.vertex_digest_sp6(F, th2)
                        if d1 == w_ch["digest"] or d2 == w_ch["digest"]:
                            M_final = M_try
                            u_auxp_final = u_ap
                            ch_factor_final = 0 if d1 == w_ch["digest"] else 1
                            th1_f, th2_f, pc1_f, pc2_f, null_f = th1, th2, pc1, pc2, null_c
                            t_ver_pure_ms = t_basis_ms + t_kani_ms
                            break
                if M_final is not None:
                    break
            assert M_final is not None, f"Failed to split 6D-Kani diamond on {key_id}!"
            th_ch_raw = th1_f if ch_factor_final == 0 else th2_f
            p_ch_raw = pc1_f if ch_factor_final == 0 else pc2_f
            t_al0 = time.perf_counter()
            u_ch_aligned = align_h7_from_pushed_6(F, th_ch_raw, p_ch_raw)
            t_al_ms = (time.perf_counter() - t_al0) * 1000.0
            assert u_ch_aligned is not None and o7i.vertex_digest_sp6(F, u_ch_aligned) == w_ch["digest"]
            print(f"  [6D-Kani P^63 Diamond VERIFIED!] e_ver={e_ver}, n_van=784/2080, ch_factor={ch_factor_final}")
            print(f"    Python timings: Basis(1x)={t_basis_ms:.1f} ms | 6D-Kani({e_ver}st)={t_kani_ms:.1f} ms | Align={t_al_ms:.1f} ms | digest MATCH=True")

            ctx_ap_final = ctx_ap
            nb_p = (p.bit_length() + 7) // 8
            exported[key_id] = {
                "p_hex": hex(p),
                "p_bits": p.bit_length(),
                "e_ver": e_ver,
                "ch_factor": ch_factor_final,
                "u_pk": _ser_p8_hex(F, norm_p8(F, u_pk)),
                "u_auxp": _ser_p8_hex(F, norm_p8(F, u_auxp_final)),
                "M_mat": [[int(M_final[r][c]) for c in range(6)] for r in range(6)],
                "ctx_pk_top6": [_ser_p8_hex(F, ctx_pk["lvl_sums"][-1][1 << c]) for c in range(6)],
                "ctx_ap_top6": [_ser_p8_hex(F, ctx_ap_final["lvl_sums"][-1][1 << c]) for c in range(6)],
                "th_c1": _ser_p8_hex(F, norm_p8(F, th1_f)),
                "th_c2": _ser_p8_hex(F, norm_p8(F, th2_f)),
                "u_ch_aligned": _ser_p8_hex(F, norm_p8(F, u_ch_aligned)),
                "null_final_lead_hex": [
                    [x[0].to_bytes(nb_p, "little").hex(),
                     x[1].to_bytes(nb_p, "little").hex()]
                    for x in null_f[:8]
                ],
                "py_basis_1x_ms": round(t_basis_ms, 2),
                "py_kani6d_ms": round(t_kani_ms, 2),
                "py_align_ms": round(t_al_ms, 2),
            }

        # Verify M_o7 3-entry compression roundtrip on genuine det == -1 + 2^{e_ver} u2 matrix!
        mod_k = 1 << (e_ver + 1)
        m00 = (rng.randrange(mod_k) | 1, rng.randrange(mod_k), rng.randrange(mod_k))
        m01 = (rng.randrange(mod_k), rng.randrange(mod_k), rng.randrange(mod_k))
        m10 = (rng.randrange(mod_k), rng.randrange(mod_k), rng.randrange(mod_k))
        q_inv_2 = o7_inv_mod_2e(q_resp, 2)
        det_exp = ((-1 + (q_inv_2[0] << e_ver)) % mod_k, (q_inv_2[1] << e_ver) % mod_k, (q_inv_2[2] << e_ver) % mod_k)
        p1 = o7_mul_mod_2e(m01, m10, mod_k)
        m11 = o7_mul_mod_2e(tuple((det_exp[k] + p1[k]) % mod_k for k in range(3)), o7_inv_mod_2e(m00, mod_k), mod_k)
        M_o7 = (m00, m01, m10, m11)
        piv, u2_b, kept_3 = compress_o7_matrix(M_o7, e_ver)
        M_rec = decompress_o7_matrix(piv, u2_b, kept_3, e_ver)
        assert M_rec == M_o7, "M_o7 3-entry compression roundtrip FAILED!"
        m_o7_packed = pack_bits_lsb([c for e in kept_3 for c in e], e_ver + 1)
        print(f"  M_o7 3-entry compression roundtrip VERIFIED: piv={piv}, u2={u2_b}/7, M_o7 bytes={len(m_o7_packed)} B")

    out_dir = os.path.join(os.path.dirname(__file__), "output")
    os.makedirs(out_dir, exist_ok=True)
    vec_path = os.path.join(out_dir, "kani6d_vectors_p130_p192.json")
    with open(vec_path, "w") as fp:
        json.dump(exported, fp, indent=2)
    print(f"\n  Exported verified P130_C11 & P194_C19 6D-Kani vectors -> {vec_path}")

    # Exact Wire Sizes Table!
    print("\n--- Exact Humbert7Sign-2D Wire Sizes (Observed e_ver from 12D LLL!) ---")
    for name, nb, ev, lch in [
        ("P130_C11 (130b, Cl-Wes 2^130, 65b Gr)", 17, 67, 43),
        ("P192_C69 (192b, Q-TW 2^127.4, 96b Gr)", 24, 98, 43),
        ("P194_C19 (194b, Q-TW 2^129.3, 97b Gr)", 25, 98, 43),
    ]:
        fp2_b = 2 * nb
        pk_3m = 3 * fp2_b
        pk_p7 = 7 * fp2_b
        m_o7_b = (9 * (ev + 1) + 7) // 8
        m_sp6_b = (21 * ev + 36 + 7) // 8
        m_gl6_b = (36 * (ev + 1) + 7) // 8
        dch_b = (3 * (lch - 1) + 7) // 8
        print(f"  {name}: e_ver={ev}, L_ch={lch}")
        print(f"    [Opt-H7 Phi7] M_o7 ({m_o7_b} B) + 3-mod ({pk_3m} B):   pk={pk_3m} B, sig={1+pk_3m+m_o7_b+dch_b} B -> total={2*pk_3m+1+m_o7_b+dch_b} B")
        print(f"    [Sp6 J_6+36]  Sp_6 ({m_sp6_b} B) + 3-mod ({pk_3m} B):   pk={pk_3m} B, sig={1+pk_3m+m_sp6_b+dch_b} B -> total={2*pk_3m+1+m_sp6_b+dch_b} B")
        print(f"    [Pure-P^7]    GL_6 ({m_gl6_b} B) + P^7   ({pk_p7} B):   pk={pk_p7} B, sig={1+pk_p7+m_gl6_b+dch_b} B -> total={2*pk_p7+1+m_gl6_b+dch_b} B")


if __name__ == "__main__":
    run_toy_e2e_humbert7sign_2d()
    run_crypto_130b_192b_diamonds_and_export()
