#!/usr/bin/env python3
"""
h7_o7_basis_compress.py
Track Z3 (Part 2 + Full Combined E2E, PQC v6):
  1. Zero-Oracle Pure-P^7 Lubicz-Robert Weil Pairing on Genus-3 H_7 (2D affine ladder,
     exact e_{L, 2^k}(P, Q) = e_{2^k}(P, Q)^2 in mu_{2^{k-1}}, 100% scaling-invariant,
     ZERO curves / ZERO quartics!) + Symplectic Gram-Schmidt (Sp_6 intermediate baseline).
  2. Zero-Oracle Pure-P^7 4-Walk Phi_7 Recovery & Canonical O_7^+-Symplectic J_6-Basis:
       - 4 deterministic non-backtracking k-step H_7 walks (W_inf, W_0, W_1, W_2)
       - 2-torsion-guided fast halving (theta3_halve_fast) directly inside K_0, K_inf
       - Recursive O(k log k) 3D Pohlig-Hellman recovering T_1, T_2 along W_1, W_2
       - Quadratic-convergence Hensel/Newton root M_1 in Z/2^k[T_1^{-1} T_2] matching R_can mod 2
       - 3-pairing canonical Weil normalization Q <- s*Q_raw to canonical target (1, 0, 0) mod 2^{k-1}
       - 48-call top-level 6D cross-sum assembly + pure doubling tower!
  3. Full 3-Entry O_7^+ Matrix Compression (M_o7: 306 B -> 77 B @ P130_C11; 450 B -> 113 B @ P194_C19)
     with exact 1-byte header (4 piv x 8 u2' x 2 ch_factor x 2 dual_step0_is8 x 2 e_off = 256 states!).
  4. Combined End-to-End Zero-Oracle Verification (Part 1 Tier-4 4-coord + Part 2 3-entry M_o7):
       - Suite A: Full E2E KeyGen -> Sign -> Compress -> Decompress -> Stateless Pure-P^7 Verify
                  on P15_INERT (2 honest sigs + 4 forgery rejections, real SHAKE256).
       - Suite B: Real 130-bit P130_C11 (e_ver = 67) Track U 6D-Kani P^{63} Diamond:
                  799 B -> 366 B (pk = 136 B, sig = 230 B), bit-exact u_ch_aligned & 784/2080!
       - Suite C: Real 194-bit P194_C19 (e_ver = 99, quantum Tani-Wesolowski 2^{129.3}) Track U Diamond:
                  1,163 B -> 530 B (pk = 200 B, sig = 330 B), bit-exact u_ch_aligned & 784/2080!
"""
import hashlib
import json
import math
import os
import random
import sys
import time

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_f_genus3_theta_eqs")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_g_cubic_klpt_and_hybrid")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_j_humbert7sign_prototype")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_u_genus3_6dkani_and_higher_g")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import o7_klpt_crypto as klpt
import o7_ideal_to_isogeny as o7i
import humbert7sign_proto as h7s
import kani6d_o7_engine as k6e
import humbert7sign_2d_proto as h7p
import h7_point_compress as h7pc


# ============================================================================
# 1. Field, Root-of-Unity, Pure-P^7 Weil Pairing, & O_7^+ Matrix Primitives
# ============================================================================
R_CAN_2 = [
    [0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0],
    [1, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1],
    [0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 1],
]


def fp2_pow(F, a, e):
    r = F.one
    b = a
    while e > 0:
        if e & 1:
            r = F.mul(r, b)
        b = F.sqr(b)
        e >>= 1
    return r


def canonical_zeta_2pow(F, bits):
    """Deterministic canonical primitive 2^bits-th root of unity in F_{p^2}^* (depends only on p)."""
    p = F.p
    order = p * p - 1
    assert (order & ((1 << bits) - 1)) == 0, f"2^{bits} does not divide p^2-1"
    cof = order >> bits
    minus_one = (p - 1, 0)
    for a in range(1, 200):
        for b in range(1, 200):
            cand = fp2_pow(F, (a % p, b % p), cof)
            t = cand
            for _ in range(bits - 1):
                t = F.sqr(t)
            if t == minus_one:
                return cand
    raise RuntimeError("No primitive 2^bits-th root found")


def dlog_2pow(F, val, base, bits):
    """Exact Pohlig-Hellman discrete log in mu_{2^bits} subset F_{p^2}^*."""
    inv_b = F.inv(base)
    inv_pows = [inv_b]
    for _ in range(bits - 1):
        inv_pows.append(F.sqr(inv_pows[-1]))
    x = 0
    cur = val
    for b in range(bits):
        t = cur
        for _ in range(bits - 1 - b):
            t = F.sqr(t)
        if t != F.one:
            x |= (1 << b)
            cur = F.mul(cur, inv_pows[b])
    assert fp2_pow(F, base, x) == val
    return x


def weil_pairing_theta_2pow(F, u, inv_u, inv_A, k, thP, thQ, thPQ):
    """
    Lubicz-Robert (2015) pure-P^7 level-2 theta Weil pairing:
      e_{L, 2^k}(P, Q) = e_{2^k}(P, Q)^2 in mu_{2^{k-1}} subset F_{p^2}^*.
    Uses 2D affine differential ladder in O(k) WHT-8 calls (ZERO curves, scaling-invariant!).
    """
    inv_Q = F.batch_inv(thQ)
    inv_P = F.batch_inv(thP)
    B, D = list(thP), list(thPQ)
    for _ in range(k):
        D = h7p.theta3_dadd_inv_raw(F, inv_A, D, B, inv_Q)
        B = h7p.theta3_dbl_raw(F, inv_u, inv_A, B)
    lam_P = F.mul(B[0], inv_u[0])
    mu_PQ = F.mul(D[0], inv_Q[0])
    Bq, Dq = list(thQ), list(thPQ)
    for _ in range(k):
        Dq = h7p.theta3_dadd_inv_raw(F, inv_A, Dq, Bq, inv_P)
        Bq = h7p.theta3_dbl_raw(F, inv_u, inv_A, Bq)
    lam_Q = F.mul(Bq[0], inv_u[0])
    mu_QP = F.mul(Dq[0], inv_P[0])
    return F.div(F.mul(mu_PQ, lam_Q), F.mul(mu_QP, lam_P))


def symplectic_gram_schmidt_6(L, mod):
    """Symplectic Gram-Schmidt over Z/mod Z (L == J_6 mod 2) -> C with C^T L C == J_6 (mod mod)."""
    V = [[1 if i == j else 0 for j in range(6)] for i in range(6)]

    def pair(u_v, w_v):
        s = 0
        for a in range(6):
            if u_v[a]:
                for b in range(6):
                    if w_v[b]:
                        s += u_v[a] * L[a][b] * w_v[b]
        return s % mod

    for idx in range(3):
        pi, qi = idx, idx + 3
        val = pair(V[pi], V[qi])
        assert (val & 1) == 1
        inv_v = pow(val, -1, mod)
        V[qi] = [(x * inv_v) % mod for x in V[qi]]
        for r in list(range(idx + 1, 3)) + list(range(idx + 4, 6)):
            cq = pair(V[r], V[qi])
            cp = pair(V[pi], V[r])
            V[r] = [(V[r][t] - cq * V[pi][t] - cp * V[qi][t]) % mod for t in range(6)]
    return [[V[c][r] for c in range(6)] for r in range(6)]


def mat3_mul(A, B, m):
    return [[sum(A[i][t] * B[t][j] for t in range(3)) % m for j in range(3)] for i in range(3)]


def mat3_add(A, B, m):
    return [[(A[i][j] + B[i][j]) % m for j in range(3)] for i in range(3)]


def mat3_sub(A, B, m):
    return [[(A[i][j] - B[i][j]) % m for j in range(3)] for i in range(3)]


def mat3_sc(s, A, m):
    return [[(s * A[i][j]) % m for j in range(3)] for i in range(3)]


def mat3_inv(A, m):
    aug = [[A[i][j] % m for j in range(3)] + [1 if i == j else 0 for j in range(3)] for i in range(3)]
    for col in range(3):
        piv = next(r for r in range(col, 3) if (aug[r][col] & 1) == 1)
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = pow(aug[col][col], -1, m)
        aug[col] = [(x * inv_p) % m for x in aug[col]]
        for r in range(3):
            if r != col and aug[r][col]:
                fac = aug[r][col]
                aug[r] = [(aug[r][j] - fac * aug[col][j]) % m for j in range(6)]
    return [row[3:] for row in aug]


def o7_mul_mat3(val, mod):
    e0 = h7p.o7_mul_mod_2e(val, (1, 0, 0), mod)
    e1 = h7p.o7_mul_mod_2e(val, (0, 1, 0), mod)
    e2 = h7p.o7_mul_mod_2e(val, (0, 0, 1), mod)
    return [[e0[r], e1[r], e2[r]] for r in range(3)]


def is_o7_2x2_mat6(M6, mod):
    for br in (0, 3):
        for bc in (0, 3):
            val = (M6[br][bc] % mod, M6[br + 1][bc] % mod, M6[br + 2][bc] % mod)
            exp_blk = o7_mul_mat3(val, mod)
            for r in range(3):
                for c in range(3):
                    if M6[br + r][bc + c] % mod != exp_blk[r][c]:
                        return False
    return True


def extract_o7_2x2_from_mat6(M6, mod):
    blocks = []
    for br in (0, 3):
        for bc in (0, 3):
            val = (M6[br][bc] % mod, M6[br + 1][bc] % mod, M6[br + 2][bc] % mod)
            exp_blk = o7_mul_mat3(val, mod)
            for r in range(3):
                for c in range(3):
                    assert M6[br + r][bc + c] % mod == exp_blk[r][c], f"Block ({br},{bc}) NOT O_7^+-linear!"
            blocks.append(val)
    return tuple(blocks)


def expand_o7_2x2_to_mat6(M_o7, mod):
    m00, m01, m10, m11 = M_o7
    b00, b01 = o7_mul_mat3(m00, mod), o7_mul_mat3(m01, mod)
    b10, b11 = o7_mul_mat3(m10, mod), o7_mul_mat3(m11, mod)
    out = [[0] * 6 for _ in range(6)]
    for r in range(3):
        for c in range(3):
            out[r][c] = b00[r][c]
            out[r][3 + c] = b01[r][c]
            out[3 + r][c] = b10[r][c]
            out[3 + r][3 + c] = b11[r][c]
    return out


def compress_o7_matrix_8u2(M_o7, e_ver):
    """
    Exact 3-entry O_7^+ compression for M in M_2(O_7^+/2^{e_ver+1}) with
      det_{O_7^+}(M) == -1 + 2^{e_ver} * u_2' (mod 2^{e_ver+1}),  u_2' in F_8 (8 states = 3 bits!).
    """
    mod = 1 << (e_ver + 1)
    m00, m01, m10, m11 = M_o7
    det = tuple(
        (h7p.o7_mul_mod_2e(m00, m11, mod)[k] - h7p.o7_mul_mod_2e(m01, m10, mod)[k]) % mod
        for k in range(3)
    )
    diff = ((det[0] + 1) % mod, det[1] % mod, det[2] % mod)
    assert all((x & ((1 << e_ver) - 1)) == 0 for x in diff), f"det != -1 mod 2^{e_ver}: det={det}"
    u2_bits = ((diff[0] >> e_ver) & 1) | (((diff[1] >> e_ver) & 1) << 1) | (((diff[2] >> e_ver) & 1) << 2)
    assert 0 <= u2_bits <= 7
    entries = [m00, m01, m10, m11]
    drop_order = [(3, 0), (2, 1), (1, 2), (0, 3)]
    for piv, (partner_idx, drop_idx) in enumerate(drop_order):
        if (klpt.o7_norm(entries[partner_idx]) & 1) == 1:
            kept = [entries[k] for k in range(4) if k != drop_idx]
            return piv, u2_bits, kept
    raise RuntimeError("No invertible entry in M_o7!")


def pack_hdr_z3(e_off, piv, u2_bits, ch_factor, dual_step0_is8):
    """Exact 1-byte header packing (2 * 4 * 8 * 2 * 2 = 256 states -> 8 bits exact!)."""
    assert e_off in (0, 1) and 0 <= piv <= 3 and 0 <= u2_bits <= 7 and ch_factor in (0, 1) and dual_step0_is8 in (0, 1)
    val = ((((e_off * 4 + piv) * 8 + u2_bits) * 2 + ch_factor) * 2) + dual_step0_is8
    assert 0 <= val < 256
    return val


def unpack_hdr_z3(hdr):
    assert 0 <= hdr < 256
    dual_step0_is8 = hdr & 1; hdr >>= 1
    ch_factor = hdr & 1; hdr >>= 1
    u2_bits = hdr & 7; hdr >>= 3
    piv = hdr & 3; hdr >>= 2
    e_off = hdr & 1
    return e_off, piv, u2_bits, ch_factor, dual_step0_is8


# ============================================================================
# 2. Fast Deterministic Halving & Recursive O(k log k) 3D / 6D Pohlig-Hellman
# ============================================================================
def theta3_halve_fast(F, u, A, a_eps, pt_2Q):
    """
    100% deterministic pure-P^7 halving solving [2]Q = pt_2Q with F_p-norm QR pre-filter
    and early-exit on first valid canonical mask (~4-5x faster than Track U!).
    """
    hu = F.wht8([F.mul(u[i], pt_2Q[i]) for i in range(8)])
    ah = [F.mul(A[i], hu[i]) for i in range(8)]
    lead_r = next(i for i in range(8) if not F.is_zero(ah[i]))
    inv_r0 = F.inv(ah[lead_r])
    roots = [F.sqrt(F.mul(ah[i], inv_r0)) for i in range(8)]
    assert all(r is not None for r in roots), "Halving failed: not 2-divisible over F_{p^2}"
    nz_r = [i for i in range(8) if not F.is_zero(roots[i])]
    rhs_r = [F.wht8([F.mul(pt_2Q[x ^ eps], u[x]) for x in range(8)]) for eps in range(8)]
    num_eps = [[F.mul(rhs_r[eps][chi], a_eps[eps][chi]) for chi in range(8)] for eps in range(8)]
    n_free = len(nz_r) - 1
    seen_sq = set()
    p = F.p
    exp_qr = (p - 1) >> 1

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
        ok_qr = True
        for x in range(8):
            a0, a1 = norm_hy[x]
            if a0 != 0 or a1 != 0:
                if pow((a0 * a0 + a1 * a1) % p, exp_qr, p) != 1:
                    ok_qr = False
                    break
        if not ok_qr:
            continue
        r_cands = [F.sqrt(norm_hy[x]) for x in range(8)]
        if any(rt is None for rt in r_cands):
            continue
        nz_x = [x for x in range(8) if not F.is_zero(r_cands[x])]
        free_sign_x = []
        basis_rows = []
        for x in nz_x:
            cur_v = [1, x & 1, (x >> 1) & 1, (x >> 2) & 1]
            for p_col, br in basis_rows:
                if cur_v[p_col]:
                    cur_v = [cur_v[t] ^ br[t] for t in range(4)]
            if any(cur_v):
                basis_rows.append((next(t for t in range(4) if cur_v[t]), cur_v))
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
                return h7p.norm_p8(F, cand)
    raise AssertionError("No valid halved preimage found!")


def _precompute_inv_lvl_3(F, lvl_Q):
    out = []
    for sb in lvl_Q:
        flat, pos = [], []
        for m, pt in enumerate(sb):
            if m == 0 or any(F.is_zero(x) for x in pt):
                pos.append(None)
            else:
                pos.append(len(flat))
                flat.extend(pt)
        invs = F.batch_inv(flat) if flat else []
        out.append([None if p0 is None else invs[p0: p0 + 8] for p0 in pos])
    return out


def eval_3d_ladder_cached(F, inv_u, inv_A, inv_ae, lvl_Q, inv_lvl_Q, b_bits, w3):
    u = lvl_Q[0][0]
    mod_b = 1 << b_bits
    w = [x % mod_b for x in w3]
    nz = [x for x in w if x != 0]
    if not nz:
        return u
    tz = min((x & -x).bit_length() - 1 for x in nz)
    if b_bits - tz == 1:
        return lvl_Q[0][sum(((w[c] >> tz) & 1) << c for c in range(3))]
    while tz > 0 and any(F.is_zero(x) for pt in lvl_Q[b_bits - tz - 1] for x in pt):
        tz -= 1
    if tz > 0:
        b_bits -= tz
        w = [x >> tz for x in w]
    sb = lvl_Q[b_bits - 1]
    invs = inv_lvl_Q[b_bits - 1]
    ST = list(sb)
    for bi in range(b_bits - 1, -1, -1):
        eps = sum(((w[c] >> bi) & 1) << c for c in range(3))
        if bi == 0:
            if eps == 0:
                return h7p.norm_p8(F, h7p.theta3_dbl_raw(F, inv_u, inv_A, ST[0]))
            if invs[eps] is not None:
                return h7p.norm_p8(F, h7p.theta3_dadd_inv_raw(F, inv_A, ST[eps], ST[0], invs[eps]))
            return h7p.theta3_add_pm(F, inv_ae, ST[eps], ST[0])[0]
        nxt = [None] * 8
        for m in range(8):
            r_i, s_i = eps | m, eps & m
            df = r_i ^ s_i
            if df == 0:
                nxt[m] = h7p.theta3_dbl_raw(F, inv_u, inv_A, ST[r_i])
            elif invs[df] is not None:
                nxt[m] = h7p.theta3_dadd_inv_raw(F, inv_A, ST[r_i], ST[s_i], invs[df])
            else:
                nxt[m] = h7p.theta3_add_pm(F, inv_ae, ST[r_i], ST[s_i])[0]
        ST = nxt
    return h7p.norm_p8(F, ST[0])


def pohlig_hellman_3d_rec(F, u_e, inv_ue, inv_Ae, inv_aee, lvl_Q, inv_lvl_Q, t2_lkp, trans3, target_pt, k_exp):
    """Recursive O(k log k) 3D Pohlig-Hellman in pure P^7 (self-verifying!)."""

    def ph3_base(pt, depth):
        chain = [h7p.norm_p8(F, pt)]
        for _ in range(depth - 1):
            chain.append(h7p.theta3_dbl(F, inv_ue, inv_Ae, chain[-1]))
        chain.reverse()
        m0 = t2_lkp[chain[0]]
        w = [(m0 >> c) & 1 for c in range(3)]
        for b in range(1, depth):
            mn = 1 << (b + 1)
            Ub = chain[b]
            Wb = eval_3d_ladder_cached(F, inv_ue, inv_Ae, inv_aee, lvl_Q, inv_lvl_Q, b + 1, w)
            if Wb == Ub:
                continue
            x1, x2 = h7p.theta3_add_pm(F, inv_aee, Ub, Wb)
            picked = None
            for x in (x1, x2):
                if x in t2_lkp and trans3(Wb, t2_lkp[x]) == Ub:
                    msk = t2_lkp[x]
                    picked = [(w[c] + (((msk >> c) & 1) << b)) % mn for c in range(3)]
                    break
            assert picked is not None
            w = picked
        return w

    def dbl_n(pt, n):
        cur = pt
        for _ in range(n):
            cur = h7p.theta3_dbl(F, inv_ue, inv_Ae, cur)
        return cur

    def solve(pt, depth):
        pt = h7p.norm_p8(F, pt)
        if depth <= 10:
            return ph3_base(pt, depth)
        m = depth // 2
        hi_d = depth - m
        pt_lo = dbl_n(pt, hi_d)
        w_lo = solve(pt_lo, m)
        S_lo = eval_3d_ladder_cached(F, inv_ue, inv_Ae, inv_aee, lvl_Q, inv_lvl_Q, depth, w_lo)
        r1, r2 = h7p.theta3_add_pm(F, inv_aee, pt, S_lo)
        d1 = dbl_n(r1, hi_d) == u_e
        d2 = dbl_n(r2, hi_d) == u_e
        if d1 == d2:
            return ph3_base(pt, depth)
        rem = r1 if d1 else r2
        w_hi = solve(rem, hi_d)
        mod_d = 1 << depth
        w_plus = [(w_lo[c] + (w_hi[c] << m)) % mod_d for c in range(3)]
        if eval_3d_ladder_cached(F, inv_ue, inv_Ae, inv_aee, lvl_Q, inv_lvl_Q, depth, w_plus) == pt:
            return w_plus
        w_minus = [(w_lo[c] - (w_hi[c] << m)) % mod_d for c in range(3)]
        assert eval_3d_ladder_cached(F, inv_ue, inv_Ae, inv_aee, lvl_Q, inv_lvl_Q, depth, w_minus) == pt
        return w_minus

    return solve(target_pt, k_exp)


def pohlig_hellman_6d_rec(F, ctx, target_pt):
    """Recursive O(k log k) 6D Pohlig-Hellman in pure P^7 (10x faster at k=68..100!)."""
    u = ctx["u"]
    inv_u = ctx["inv_u"]
    inv_A = ctx["inv_A"]
    inv_ae = ctx["inv_a_eps"]
    t2_lkp = ctx["t2_lookup"]
    k_exp = ctx["k_exp"]

    def ph6_base(pt, depth):
        chain = [h7p.norm_p8(F, pt)]
        for _ in range(depth - 1):
            chain.append(h7p.theta3_dbl(F, inv_u, inv_A, chain[-1]))
        chain.reverse()
        m0 = t2_lkp[chain[0]]
        w = [(m0 >> c) & 1 for c in range(6)]
        for b in range(1, depth):
            mn = 1 << (b + 1)
            Ub = chain[b]
            Wb = h7p.eval_6d_ladder_ctx(F, ctx, b + 1, w)
            if Wb == Ub:
                continue
            x1, x2 = h7p.theta3_add_pm(F, inv_ae, Ub, Wb)
            picked = None
            for x in (x1, x2):
                if x in t2_lkp and h7p._translate_by_2tor(F, ctx, Wb, t2_lkp[x]) == Ub:
                    msk = t2_lkp[x]
                    picked = [(w[c] + (((msk >> c) & 1) << b)) % mn for c in range(6)]
                    break
            assert picked is not None
            w = picked
        return w

    def dbl_n(pt, n):
        cur = pt
        for _ in range(n):
            cur = h7p.theta3_dbl(F, inv_u, inv_A, cur)
        return cur

    def solve(pt, depth):
        pt = h7p.norm_p8(F, pt)
        if depth <= 10:
            return ph6_base(pt, depth)
        m = depth // 2
        hi_d = depth - m
        pt_lo = dbl_n(pt, hi_d)
        w_lo = solve(pt_lo, m)
        S_lo = h7p.eval_6d_ladder_ctx(F, ctx, depth, w_lo)
        r1, r2 = h7p.theta3_add_pm(F, inv_ae, pt, S_lo)
        d1 = dbl_n(r1, hi_d) == u
        d2 = dbl_n(r2, hi_d) == u
        if d1 == d2:
            return ph6_base(pt, depth)
        rem = r1 if d1 else r2
        w_hi = solve(rem, hi_d)
        mod_d = 1 << depth
        w_plus = [(w_lo[c] + (w_hi[c] << m)) % mod_d for c in range(6)]
        if h7p.eval_6d_ladder_ctx(F, ctx, depth, w_plus) == pt:
            return w_plus
        w_minus = [(w_lo[c] - (w_hi[c] << m)) % mod_d for c in range(6)]
        assert h7p.eval_6d_ladder_ctx(F, ctx, depth, w_minus) == pt
        return w_minus

    return solve(target_pt, k_exp)


# ============================================================================
# 3. Zero-Oracle Pure-P^7 Canonical O_7^+-Symplectic Basis Builder
# ============================================================================
def build_canonical_o7_symplectic_basis_p7(F, u0, k_exp, zeta_can):
    """
    100% deterministic, zero-secret, zero-curve, zero-oracle construction of a canonical
    O_7^+-symplectic basis [P, Phi P, Phi^2 P, Q, Phi Q, Phi^2 Q] of A[2^{k_exp}] purely
    from u0 in H_7(F_{p^2}) subset P^7!
    Normalizes Q <- s * Q_raw so that:
      log_{zeta_can}(e_{L, 2^{k_exp}}(P, Phi^r Q)) == (1, 0, 0) (mod 2^{k_exp - 1})!
    Also assembles the complete 6D ctx_K (for [K0_0..2, Kinf_0..2]) + block-diagonal
    transform B_to_K = diag(P_in_K0, Q_in_Kinf) for direct 6D-Kani execution!
    """
    t0 = time.perf_counter()
    u, A, inv_u, inv_A, a_eps, inv_a_eps = h7p._prep_u_p7(F, u0)
    mod = 1 << k_exp
    mod_pair = 1 << (k_exp - 1)

    def push_fast(vP, b9, inv_unxt):
        if b9 == 8:
            vP = h7p._apply_S_o7i(F, vP)
            b = 0
        else:
            b = b9
        ph = o7i.PHASE_TABLE[b]
        yp = F.wht8([F.sqr(x) for x in F.wht8([F.mul_phase(vP[a], ph[a]) for a in range(8)])])
        return h7p.norm_p8(F, [F.mul(yp[a], inv_unxt[a]) for a in range(8)])

    # 1. Four deterministic non-backtracking k_exp-step H_7 walks (b0 in {8, 0, 1, 2}, rest 0)
    def build_walk(b0):
        us = [u]
        inv_us = [inv_u]
        b9s = [b0] + [0] * (k_exp - 1)
        for s in range(k_exp):
            u_nxt = h7p.step_h7_first9_o7i(F, us[-1], b9s[s])
            assert u_nxt is not None
            us.append(u_nxt)
            inv_us.append(F.batch_inv(u_nxt))
        return us, inv_us, b9s

    walks = {b0: build_walk(b0) for b0 in (8, 0, 1, 2)}
    t_walks = (time.perf_counter() - t0) * 1000.0

    # 2. Guided halving directly inside K_0 = ker(W_0) and K_inf = ker(W_8)
    t2_masks = [8, 16, 32, 1, 2, 4]

    def mask_to_ab(m6):
        ab = 0
        for c in range(6):
            if (m6 >> c) & 1:
                ab ^= t2_masks[c]
        return ab

    def t2_pt(ab):
        a_b, b_b = ab >> 3, ab & 7
        return h7p.norm_p8(F, [F.neg(u[c ^ b_b]) if (bin(c & a_b).count("1") & 1) else u[c ^ b_b] for c in range(8)])

    def trans_2tor(pt, m6):
        ab = mask_to_ab(m6)
        a_b, b_b = ab >> 3, ab & 7
        return h7p.norm_p8(F, [F.neg(pt[c ^ b_b]) if (bin(c & a_b).count("1") & 1) else pt[c ^ b_b] for c in range(8)])

    def step_ker_bits(u_cur, b9, u_nxt, inv_unxt):
        bas, sp = [], {0}
        for ab in range(1, 64):
            a_b, b_b = ab >> 3, ab & 7
            pt = h7p.norm_p8(F, [F.neg(u_cur[c ^ b_b]) if (bin(c & a_b).count("1") & 1) else u_cur[c ^ b_b] for c in range(8)])
            if push_fast(pt, b9, inv_unxt) == u_nxt:
                ma, nb = k6e.g3_2tor_bits(F, u_cur, pt)
                v = ma + nb
                vm = sum(v[i] << i for i in range(6))
                if vm not in sp:
                    bas.append(v)
                    sp |= {x ^ vm for x in sp}
                    if len(bas) == 3:
                        return bas
        raise AssertionError

    def build_ker_3d(b0):
        us, inv_us, b9s = walks[b0]
        ker_sp, K_b = {0}, []
        for m in range(1, 64):
            if push_fast(t2_pt(mask_to_ab(m)), b9s[0], inv_us[1]) == us[1]:
                if m not in ker_sp:
                    K_b.append(m)
                    ker_sp |= {x ^ m for x in ker_sp}
                    if len(K_b) == 3:
                        break
        T_b, full_sp = [], set(ker_sp)
        for m in range(1, 64):
            if m not in full_sp:
                T_b.append(m)
                full_sp |= {x ^ m for x in full_sp}
                if len(T_b) == 3:
                    break
        L0_bits = step_ker_bits(us[1], b9s[1], us[2], inv_us[2])
        inv_frames = [None]
        cur_T = [t2_pt(mask_to_ab(tm)) for tm in T_b]
        for j in range(1, k_exp):
            cur_T = [push_fast(tp, b9s[j - 1], inv_us[j]) for tp in cur_T]
            t_bits = [m + n for m, n in (k6e.g3_2tor_bits(F, us[j], tp) for tp in cur_T)]
            cols = L0_bits + t_bits
            inv_frames.append(k6e.mat6_inv_f2([[cols[c][r] for c in range(6)] for r in range(6)]))

        def lift_in_ker(pt_prev, j):
            Q = theta3_halve_fast(F, u, A, a_eps, pt_prev)
            R = Q
            for s in range(j):
                R = push_fast(R, b9s[s], inv_us[s + 1])
            ma, nb = k6e.g3_2tor_bits(F, us[j], R)
            rv = ma + nb
            minv = inv_frames[j]
            d_mask = 0
            for s in range(3):
                bit = 0
                for c in range(6):
                    bit ^= (minv[3 + s][c] & rv[c])
                if bit:
                    d_mask ^= T_b[s]
            return trans_2tor(Q, d_mask) if d_mask else Q

        s1 = [u] + [
            t2_pt(mask_to_ab((K_b[0] if m & 1 else 0) ^ (K_b[1] if m & 2 else 0) ^ (K_b[2] if m & 4 else 0)))
            for m in range(1, 8)
        ]
        lvl_sums = [s1]
        P2 = [lift_in_ker(s1[1 << b], 1) for b in range(3)]
        s2 = [u, P2[0], P2[1], None, P2[2], None, None, None]
        x1, x2 = h7p.theta3_add_pm(F, inv_a_eps, P2[0], P2[1])
        s2[3] = min(x1, x2)
        y1, y2 = h7p.theta3_add_pm(F, inv_a_eps, P2[0], P2[2])
        s2[5] = min(y1, y2)
        d02 = y2 if s2[5] == y1 else y1
        a1, a2 = h7p.theta3_add_pm(F, inv_a_eps, P2[1], P2[2])
        c_set = set(h7p.theta3_add_pm(F, inv_a_eps, s2[3], d02))
        s2[6] = a1 if a1 in c_set else a2
        t1 = set(h7p.theta3_add_pm(F, inv_a_eps, s2[3], P2[2]))
        t2 = set(h7p.theta3_add_pm(F, inv_a_eps, s2[5], P2[1]))
        s2[7] = next(v for v in t1 if v in t2)
        lvl_sums.append(s2)

        for lvl in range(3, k_exp + 1):
            prev = lvl_sums[-1]
            P_cur = [lift_in_ker(prev[1 << b], lvl - 1) for b in range(3)]
            s_cur = [u, P_cur[0], P_cur[1], None, P_cur[2], None, None, None]
            for m in (3, 5, 6, 7):
                lsb = m & -m
                c = lsb.bit_length() - 1
                x1, x2 = h7p.theta3_add_pm(F, inv_a_eps, s_cur[m ^ lsb], P_cur[c])
                d1 = h7p.theta3_dbl(F, inv_u, inv_A, x1)
                s_cur[m] = x1 if d1 == prev[m] else x2
            lvl_sums.append(s_cur)
        return lvl_sums

    t_h0 = time.perf_counter()
    K0_sums = build_ker_3d(0)
    Kinf_sums = build_ker_3d(8)
    inv_K0 = _precompute_inv_lvl_3(F, K0_sums)
    inv_Kinf = _precompute_inv_lvl_3(F, Kinf_sums)
    t_halve = (time.perf_counter() - t_h0) * 1000.0

    # 3. Recover T_1, T_2 along W_1 and W_2 via recursive O(k log k) 3D Pohlig-Hellman -> M_1, M_2!
    def recover_T(b0):
        us, inv_us, b9s = walks[b0]

        def push_w(pt):
            cur = pt
            for s in range(k_exp):
                cur = push_fast(cur, b9s[s], inv_us[s + 1])
            return cur

        u_e, _, inv_ue, inv_Ae, _, inv_aee = h7p._prep_u_p7(F, us[-1])
        Q_bar = [u_e] + [push_w(Kinf_sums[-1][m]) for m in range(1, 8)]
        P_bar = [push_w(K0_sums[-1][1 << c]) for c in range(3)]
        P_sbar = [push_w(K0_sums[-1][3]), push_w(K0_sums[-1][5])]
        lvl_Q = [None] * k_exp
        cur = Q_bar
        for lvl in range(k_exp - 1, -1, -1):
            lvl_Q[lvl] = cur
            if lvl > 0:
                cur = [u_e] + [h7p.theta3_dbl(F, inv_ue, inv_Ae, cur[m]) for m in range(1, 8)]
        inv_lvl_Q = _precompute_inv_lvl_3(F, lvl_Q)
        t2_lkp = {pt: m for m, pt in enumerate(lvl_Q[0])}
        ab3 = []
        for c in range(3):
            ma, nb = k6e.g3_2tor_bits(F, u_e, lvl_Q[0][1 << c])
            ab3.append((ma[0] << 3) | (ma[1] << 4) | (ma[2] << 5) | nb[0] | (nb[1] << 1) | (nb[2] << 2))

        def trans3(pt, m3):
            ab = (ab3[0] if m3 & 1 else 0) ^ (ab3[1] if m3 & 2 else 0) ^ (ab3[2] if m3 & 4 else 0)
            a_b, b_b = ab >> 3, ab & 7
            return h7p.norm_p8(F, [F.neg(pt[c ^ b_b]) if (bin(c & a_b).count("1") & 1) else pt[c ^ b_b] for c in range(8)])

        cols = [
            pohlig_hellman_3d_rec(F, u_e, inv_ue, inv_Ae, inv_aee, lvl_Q, inv_lvl_Q, t2_lkp, trans3, P_bar[c], k_exp)
            for c in range(3)
        ]
        for idx, j in enumerate((1, 2)):
            w_p = [(cols[0][r] + cols[j][r]) % mod for r in range(3)]
            if eval_3d_ladder_cached(F, inv_ue, inv_Ae, inv_aee, lvl_Q, inv_lvl_Q, k_exp, w_p) != P_sbar[idx]:
                cols[j] = [(-x) % mod for x in cols[j]]
                w_m = [(cols[0][r] + cols[j][r]) % mod for r in range(3)]
                assert eval_3d_ladder_cached(F, inv_ue, inv_Ae, inv_aee, lvl_Q, inv_lvl_Q, k_exp, w_m) == P_sbar[idx]
        return [[cols[c][r] for c in range(3)] for r in range(3)]

    t_p0 = time.perf_counter()
    T1, T2 = recover_T(1), recover_T(2)
    T1_inv = mat3_inv(T1, mod)
    T_op = mat3_mul(T1_inv, T2, mod)
    T_op2 = mat3_mul(T_op, T_op, mod)
    I3 = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    k0_2bits = [m + n for m, n in (k6e.g3_2tor_bits(F, u, K0_sums[0][1 << c]) for c in range(3))]
    M1_2 = [[0] * 3 for _ in range(3)]
    for c in range(3):
        img = [sum(R_CAN_2[r][j] & k0_2bits[c][j] for j in range(6)) & 1 for r in range(6)]
        for mask in range(8):
            comb = [
                ((mask & 1) & k0_2bits[0][r]) ^ (((mask >> 1) & 1) & k0_2bits[1][r]) ^ (((mask >> 2) & 1) & k0_2bits[2][r])
                for r in range(6)
            ]
            if comb == img:
                for r in range(3):
                    M1_2[r][c] = (mask >> r) & 1
                break
    a012 = next(
        (m & 1, (m >> 1) & 1, (m >> 2) & 1)
        for m in range(8)
        if [[((m & 1) * I3[r][c] + ((m >> 1) & 1) * T_op[r][c] + ((m >> 2) & 1) * T_op2[r][c]) & 1 for c in range(3)] for r in range(3)]
        == M1_2
    )
    X = [[(a012[0] * I3[r][c] + a012[1] * T_op[r][c] + a012[2] * T_op2[r][c]) % mod for c in range(3)] for r in range(3)]
    for _ in range(15):
        X2 = mat3_mul(X, X, mod)
        X3 = mat3_mul(X2, X, mod)
        fX = mat3_sub(mat3_add(X3, X2, mod), mat3_add(mat3_sc(2, X, mod), I3, mod), mod)
        if all(fX[r][c] == 0 for r in range(3) for c in range(3)):
            break
        dfX = mat3_sub(mat3_add(mat3_sc(3, X2, mod), mat3_sc(2, X, mod), mod), mat3_sc(2, I3, mod), mod)
        X = mat3_sub(X, mat3_mul(mat3_inv(dfX, mod), fX, mod), mod)
    M1 = X
    M2 = mat3_mul(mat3_mul(T1, X, mod), T1_inv, mod)
    t_phi = (time.perf_counter() - t_p0) * 1000.0

    # 4. Canonical 3-Pairing Weil Normalization of Q <- s * Q_raw
    t_w0 = time.perf_counter()
    M1_sq = mat3_mul(M1, M1, mod)
    M2_sq = mat3_mul(M2, M2, mod)
    P_in_K0 = [[1 if r == 0 else 0, M1[r][0], M1_sq[r][0]] for r in range(3)]
    Qraw_in_Kinf = [[1 if r == 0 else 0, M2[r][0], M2_sq[r][0]] for r in range(3)]

    P_pt = K0_sums[-1][1]
    Qraw_pts = [
        eval_3d_ladder_cached(F, inv_u, inv_A, inv_a_eps, Kinf_sums, inv_Kinf, k_exp, [Qraw_in_Kinf[r][c] for r in range(3)])
        for c in range(3)
    ]
    s0_a, s0_b = h7p.theta3_add_pm(F, inv_a_eps, P_pt, Qraw_pts[0])
    PQ_raw_0 = min(s0_a, s0_b)  # Canonical sign anchor between K_0 and K_inf!
    PQ_pts = [PQ_raw_0]
    for r in (1, 2):
        w_diff = [(Qraw_in_Kinf[t][0] - Qraw_in_Kinf[t][r]) % mod for t in range(3)]
        Q_diff = eval_3d_ladder_cached(F, inv_u, inv_A, inv_a_eps, Kinf_sums, inv_Kinf, k_exp, w_diff)
        sr_a, sr_b = h7p.theta3_add_pm(F, inv_a_eps, P_pt, Qraw_pts[r])
        in_a = Q_diff in h7p.theta3_add_pm(F, inv_a_eps, PQ_raw_0, sr_a)
        in_b = Q_diff in h7p.theta3_add_pm(F, inv_a_eps, PQ_raw_0, sr_b)
        assert in_a != in_b
        PQ_pts.append(sr_a if in_a else sr_b)

    es = [
        dlog_2pow(F, weil_pairing_theta_2pow(F, u, inv_u, inv_A, k_exp, P_pt, Qraw_pts[r], PQ_pts[r]), zeta_can, k_exp - 1)
        for r in range(3)
    ]
    e3 = (es[0] + 2 * es[1] - es[2]) % mod_pair
    e4 = (es[1] + 2 * es[2] - e3) % mod_pair
    H_inv = mat3_inv([[es[0], es[1], es[2]], [es[1], es[2], e3], [es[2], e3, e4]], mod_pair)
    s_o7 = (H_inv[0][0] % mod_pair, H_inv[1][0] % mod_pair, H_inv[2][0] % mod_pair)
    Q_in_Kinf = mat3_mul(Qraw_in_Kinf, o7_mul_mat3(s_o7, mod), mod)
    t_weil = (time.perf_counter() - t_w0) * 1000.0

    # 5. Assemble complete 6D ctx_K for [K0_0..2, Kinf_0..2] via ONLY 48 top-level add_pm + pure doubling!
    t_a0 = time.perf_counter()
    S_top = [None] * 64
    for m0 in range(8):
        S_top[m0] = K0_sums[-1][m0]
    for m1 in range(1, 8):
        S_top[m1 << 3] = Kinf_sums[-1][m1]
    S_top[1 | 8] = PQ_raw_0
    # Fix K0[1] + Kinf[m1] for m1 = 2..7 (6 calls)
    for m1 in range(2, 8):
        w_d = [((1 if t == 0 else 0) - ((m1 >> t) & 1)) % mod for t in range(3)]
        Q_d = eval_3d_ladder_cached(F, inv_u, inv_A, inv_a_eps, Kinf_sums, inv_Kinf, k_exp, w_d)
        fa, fb = h7p.theta3_add_pm(F, inv_a_eps, K0_sums[-1][1], Kinf_sums[-1][m1])
        in_a = Q_d in h7p.theta3_add_pm(F, inv_a_eps, PQ_raw_0, fa)
        in_b = Q_d in h7p.theta3_add_pm(F, inv_a_eps, PQ_raw_0, fb)
        assert in_a != in_b
        S_top[1 | (m1 << 3)] = fa if in_a else fb
    # Precompute P_diff for m0 = 2..7 (6 3D-ladder calls), then fix all 42 remaining cross sums!
    P_diffs = {
        m0: eval_3d_ladder_cached(F, inv_u, inv_A, inv_a_eps, K0_sums, inv_K0, k_exp, [((1 if t == 0 else 0) - ((m0 >> t) & 1)) % mod for t in range(3)])
        for m0 in range(2, 8)
    }
    for m0 in range(2, 8):
        P_d = P_diffs[m0]
        for m1 in range(1, 8):
            ref = S_top[1 | (m1 << 3)]
            fa, fb = h7p.theta3_add_pm(F, inv_a_eps, K0_sums[-1][m0], Kinf_sums[-1][m1])
            in_a = P_d in h7p.theta3_add_pm(F, inv_a_eps, ref, fa)
            in_b = P_d in h7p.theta3_add_pm(F, inv_a_eps, ref, fb)
            assert in_a != in_b
            S_top[m0 | (m1 << 3)] = fa if in_a else fb

    # Double down 49 cross-sums from level k_exp-1 to 0 (K0 and Kinf blocks already exist!)
    lvl_sums = [None] * k_exp
    lvl_sums[k_exp - 1] = S_top
    for lvl in range(k_exp - 2, -1, -1):
        prev_hi = lvl_sums[lvl + 1]
        cur_lvl = [None] * 64
        for m0 in range(8):
            cur_lvl[m0] = K0_sums[lvl][m0]
        for m1 in range(1, 8):
            cur_lvl[m1 << 3] = Kinf_sums[lvl][m1]
        for m0 in range(1, 8):
            for m1 in range(1, 8):
                idx = m0 | (m1 << 3)
                cur_lvl[idx] = h7p.theta3_dbl(F, inv_u, inv_A, prev_hi[idx])
        lvl_sums[lvl] = cur_lvl

    ctx_K = {
        "u": u, "A": A, "inv_u": inv_u, "inv_A": inv_A,
        "a_eps": a_eps, "inv_a_eps": inv_a_eps,
        "lvl_sums": lvl_sums,
        "t2_lookup": {pt: m for m, pt in enumerate(lvl_sums[0])},
        "k_exp": k_exp,
    }
    B_to_K = [[0] * 6 for _ in range(6)]
    for r in range(3):
        for c in range(3):
            B_to_K[r][c] = P_in_K0[r][c]
            B_to_K[3 + r][3 + c] = Q_in_Kinf[r][c]
    B_to_K_inv = h7p.mat6_inv_mod_2k(B_to_K, mod)
    t_assem = (time.perf_counter() - t_a0) * 1000.0
    t_tot = (time.perf_counter() - t0) * 1000.0

    return {
        "u": u,
        "ctx_K": ctx_K,
        "B_to_K": B_to_K,
        "B_to_K_inv": B_to_K_inv,
        "M1": M1,
        "M2": M2,
        "s_o7": s_o7,
        "timings_ms": {
            "walks": round(t_walks, 2),
            "halve": round(t_halve, 2),
            "phi7": round(t_phi, 2),
            "weil": round(t_weil, 2),
            "assemble_6d": round(t_assem, 2),
            "total": round(t_tot, 2),
        },
    }


def m_o7_to_ctx_K_mat(b_pk, b_ap, M_o7, mod):
    """Convert canonical 2x2 O_7^+ matrix M_o7 to 6x6 matrix between ctx_K_pk and ctx_K_ap."""
    M6_can = expand_o7_2x2_to_mat6(M_o7, mod)
    return h7p.mat6_mul_mod_2k(h7p.mat6_mul_mod_2k(b_ap["B_to_K"], M6_can, mod), b_pk["B_to_K_inv"], mod)


# ============================================================================
# 4. SUITE A: Full E2E Compressed P15_INERT Signature Protocol (ZERO Oracles!)
# ============================================================================
def run_suite_a_p15_e2e(comp):
    print("\n" + "=" * 92)
    print("SUITE A: FULL E2E COMPRESSED `Humbert7Sign-2D` ON P15_INERT (4-coord + 3-entry M_o7 + 1B hdr)")
    print("=" * 92)
    p = k6e.P15_INERT
    e_sk, e_com, l_ch, e_ver_base = 10, 10, 6, 9
    k_bits = e_ver_base + 1  # 10
    mod_lift = 1 << k_bits

    k6 = k6e.Kani6DEngine(p)
    E3, F = k6.E3, k6.F
    zeta_can = canonical_zeta_2pow(F, k_bits - 1)
    rng = random.Random(20261213)
    sh_ver = E3.f - k_bits

    # KeyGen
    I_sk, qres_sk, _ = k6e.sample_2power_ideal_with_qlapoti(e_sk, E3.f - 1, p, rng, nu_cap=0.75)
    kres_sk = k6.evaluate_kani_6d_from_e0_aligned(qres_sk["n1"], qres_sk["theta_2x"], E3.f - 1, verbose=False)
    w_sk = E3.ideal_to_isogeny_h7(I_sk, e_sk, verify_all_steps=False)
    sk_side = 0 if o7i.vertex_digest_sp6(F, kres_sk["th1_h7"]) == w_sk["digest"] else 1
    u_pk = tuple(h7p.norm_p8(F, kres_sk["th1_h7"] if sk_side == 0 else kres_sk["th2_h7"]))
    pk_wire = comp.ser_4coord(F, u_pk)
    assert comp.deser_4coord(F, pk_wire) == u_pk

    b_pk_cache = build_canonical_o7_symplectic_basis_p7(F, u_pk, k_bits, zeta_can)
    print(f"  [KeyGen] pk_wire = {len(pk_wire)} B (4 coords, vs {14*((p.bit_length()+7)//8)} B raw) | basis={b_pk_cache['timings_ms']['total']} ms")

    out_sigs = []
    for sig_idx in range(2):
        msg = f"Humbert7Sign-2D-TrackZ3-Compressed-Msg#{sig_idx}".encode()
        t_s0 = time.perf_counter()
        # S1. Commit
        sh_ch = E3.f - l_ch
        B_e0_ch = [E3.mul3(1 << sh_ch, k6.act_o0_on_basis((2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0), j)) for j in range(6)]
        subset_e0_ch = [(None, None, None)] * 64
        for m in range(1, 64):
            lsb = m & -m
            subset_e0_ch[m] = E3.add3(subset_e0_ch[m ^ lsb], B_e0_ch[lsb.bit_length() - 1])
        w_com = I_com = qres_com = None
        for _ in range(20):
            I_com, qres_com, _ = k6e.sample_2power_ideal_with_qlapoti(e_com, E3.f - 1, p, rng, nu_cap=0.75)
            try:
                w_com = E3.ideal_to_isogeny_h7(I_com, e_com, verify_all_steps=False)
                break
            except AssertionError:
                continue
        kres_com = k6.evaluate_kani_6d_from_e0_aligned(qres_com["n1"], qres_com["theta_2x"], E3.f - 1, push_A0_pts=subset_e0_ch[1:], verbose=False)
        if o7i.vertex_digest_sp6(F, kres_com["th1_h7"]) == w_com["digest"]:
            u_com, pts_com_63 = kres_com["th1_h7"], kres_com["pushed1_h7"]
        else:
            u_com, pts_com_63 = kres_com["th2_h7"], kres_com["pushed2_h7"]
        u_com = h7p.norm_p8(F, u_com)
        vid_com = h7p.canon_vid_h7(F, u_com)
        sums_com_top = [u_com] + [h7p.norm_p8(F, pt) for pt in pts_com_63]
        u_cp, A_cp, inv_uc, inv_Ac, a_ec, inv_aec = h7p._prep_u_p7(F, u_com)
        lvl_sums_com = [None] * l_ch
        cur_lvl = sums_com_top
        for lvl in range(l_ch - 1, -1, -1):
            lvl_sums_com[lvl] = cur_lvl
            if lvl > 0:
                cur_lvl = [u_com] + [h7p.theta3_dbl(F, inv_uc, inv_Ac, cur_lvl[m]) for m in range(1, 64)]

        # S2. SHAKE256 Challenge + Dual_ch + IsogenyToIdeal
        raw_c = h7p.fiat_shamir_challenge_2d_h7(F, u_pk, vid_com, msg, l_ch)
        fwd_path = [(u_com, vid_com, None)]
        u_cur, vid_cur, vid_prev = u_com, vid_com, None
        step_b9s = []
        for s_i in range(l_ch):
            nbs = h7p.canon_sorted_neighbors_o7i(F, u_cur, vid_prev)
            vid_nxt, u_nxt, b9 = nbs[raw_c[s_i]]
            step_b9s.append(b9)
            fwd_path.append((u_nxt, vid_nxt, b9))
            vid_prev, u_cur, vid_cur = vid_cur, u_nxt, vid_nxt
        u_ch = u_cur

        dual_ch = []
        rev_prev = None
        for idx_rev in range(l_ch - 1, -1, -1):
            nbs_b = h7p.canon_sorted_neighbors_o7i(F, fwd_path[idx_rev + 1][0], rev_prev)
            dual_ch.append(next(i for i, t in enumerate(nbs_b) if t[0] == fwd_path[idx_rev][1]))
            rev_prev = fwd_path[idx_rev + 1][1]
        dual_step0_is8 = 1 if dual_ch[0] == 8 else 0
        dual_packed_indices = [0 if dual_ch[0] == 8 else dual_ch[0]] + dual_ch[1:]
        dual_ch_bytes = h7s.pack_3bit(dual_packed_indices)

        # Hensel lift kernel in E_0^3[2^{l_ch}]
        def is_killed(pt_com, n_st):
            pt = pt_com
            for kk in range(n_st):
                pt = h7p.step_h7_push_pt(F, pt, step_b9s[kk], fwd_path[kk + 1][0])
            return h7p.norm_p8(F, pt) == h7p.norm_p8(F, fwd_path[n_st][0])

        ctx_com_push = {
            "u": u_cp, "A": A_cp, "inv_u": inv_uc, "inv_A": inv_Ac, "a_eps": a_ec, "inv_a_eps": inv_aec,
            "lvl_sums": lvl_sums_com, "t2_lookup": {pt: m for m, pt in enumerate(lvl_sums_com[0])}, "k_exp": l_ch,
        }
        case_mode, lam = None, [0, 0, 0]
        for c_m in range(8):
            if is_killed(lvl_sums_com[0][1 | (c_m << 3)], 1):
                case_mode, lam = "B1", [c_m & 1, (c_m >> 1) & 1, (c_m >> 2) & 1]
                break
        if case_mode is None:
            case_mode, lam = "B2", [0, 0, 0]
        for kk in range(1, l_ch):
            base_w = [1, 0, 0, lam[0], lam[1], lam[2]] if case_mode == "B1" else [lam[0], lam[1], lam[2], 1, 0, 0]
            t2_sh = 3 if case_mode == "B1" else 0
            for d_m in range(8):
                w_try = list(base_w)
                for br in range(3):
                    if (d_m >> br) & 1:
                        w_try[t2_sh + br] |= (1 << kk)
                if is_killed(h7p.eval_6d_ladder_ctx(F, ctx_com_push, kk + 1, w_try), kk + 1):
                    for br in range(3):
                        if (d_m >> br) & 1:
                            lam[br] |= (1 << kk)
                    break

        mod_ch = 1 << l_ch
        def o0_1d_ph(pt_1d, b1, b2):
            ch = [pt_1d]; b1c = [b1]; b2c = [b2]
            for _ in range(l_ch - 1):
                ch.append(E3.dbl(ch[-1])); b1c.append(E3.dbl(b1c[-1])); b2c.append(E3.dbl(b2c[-1]))
            ch.reverse(); b1c.reverse(); b2c.reverse()
            x = y = 0
            for bit in range(l_ch):
                rem = E3.add(ch[bit], E3.neg(E3.add(E3.mul(x, b1c[bit]), E3.mul(y, b2c[bit]))))
                if rem == b1c[0]: x |= (1 << bit)
                elif rem == b2c[0]: y |= (1 << bit)
                elif rem is not None: x |= (1 << bit); y |= (1 << bit)
            return x, y

        g1_c, g2_c = E3.mul(1 << sh_ch, E3.G1), E3.mul(1 << sh_ch, E3.G2)
        r1_c, r2_c = E3.mul(1 << sh_ch, k6.R1_ij), E3.mul(1 << sh_ch, k6.R2_ij)
        ix1, iy1 = o0_1d_ph(E3.act_i(g1_c), g1_c, g2_c)
        ix2, iy2 = o0_1d_ph(E3.act_i(g2_c), g1_c, g2_c)
        rx1, ry1 = o0_1d_ph(r1_c, g1_c, g2_c)
        rx2, ry2 = o0_1d_ph(r2_c, g1_c, g2_c)
        kx1, ky1 = o0_1d_ph(E3.add(g1_c, E3.act_i(r1_c)), g1_c, g2_c)
        kx2, ky2 = o0_1d_ph(E3.add(g2_c, E3.act_i(r2_c)), g1_c, g2_c)
        u1_k = (1, 0, 0) if case_mode == "B1" else tuple(lam)
        u2_k = tuple(lam) if case_mode == "B1" else (1, 0, 0)
        cg1, cg2 = [], []
        for c11, c12, c21, c22 in [(1, 0, 0, 1), (ix1, ix2, iy1, iy2), (rx1, rx2, ry1, ry2), (kx1, kx2, ky1, ky2)]:
            tu1 = tuple((c11 * u1_k[r] + c12 * u2_k[r]) % mod_ch for r in range(3))
            tu2 = tuple((c21 * u1_k[r] + c22 * u2_k[r]) % mod_ch for r in range(3))
            for eb in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
                cg1.append(h7p.o7_mul_mod_2e(eb, tu1, mod_ch))
                cg2.append(h7p.o7_mul_mod_2e(eb, tu2, mod_ch))
        eq_m = []
        for coord in range(3):
            eq_m.append([cg1[b][coord] for b in range(12)])
            eq_m.append([cg2[b][coord] for b in range(12)])
        Ak = [eq_m[r] + [mod_ch if r == c else 0 for c in range(6)] for r in range(6)]
        Uk = [[1 if i == j else 0 for j in range(18)] for i in range(18)]
        for r in range(6):
            while True:
                nz = [(abs(Ak[r][c]), c) for c in range(r, 18) if Ak[r][c] != 0]
                if not nz: break
                _, mc = min(nz)
                if mc != r:
                    for rr in range(6): Ak[rr][r], Ak[rr][mc] = Ak[rr][mc], Ak[rr][r]
                    for rr in range(18): Uk[rr][r], Uk[rr][mc] = Uk[rr][mc], Uk[rr][r]
                if Ak[r][r] < 0:
                    for rr in range(6): Ak[rr][r] = -Ak[rr][r]
                    for rr in range(18): Uk[rr][r] = -Uk[rr][r]
                piv = Ak[r][r]; done = True
                for c in range(r + 1, 18):
                    if Ak[r][c] != 0:
                        q = Ak[r][c] // piv
                        for rr in range(6): Ak[rr][c] -= q * Ak[rr][r]
                        for rr in range(18): Uk[rr][c] -= q * Uk[rr][r]
                        if Ak[r][c] != 0: done = False
                if done: break
        J_ch_0 = klpt.hnf_z12([[Uk[i][c] for i in range(12)] for c in range(6, 18)])
        Ai = [[J_ch_0[c][r] for c in range(12)] + [-qres_com["H_I1"][c][r] for c in range(12)] for r in range(12)]
        Ui = [[1 if i == j else 0 for j in range(24)] for i in range(24)]
        for r in range(12):
            while True:
                nz = [(abs(Ai[r][c]), c) for c in range(r, 24) if Ai[r][c] != 0]
                if not nz: break
                _, mc = min(nz)
                if mc != r:
                    for rr in range(12): Ai[rr][r], Ai[rr][mc] = Ai[rr][mc], Ai[rr][r]
                    for rr in range(24): Ui[rr][r], Ui[rr][mc] = Ui[rr][mc], Ui[rr][r]
                if Ai[r][r] < 0:
                    for rr in range(12): Ai[rr][r] = -Ai[rr][r]
                    for rr in range(24): Ui[rr][r] = -Ui[rr][r]
                piv = Ai[r][r]; done = True
                for c in range(r + 1, 24):
                    if Ai[r][c] != 0:
                        q = Ai[r][c] // piv
                        for rr in range(12): Ai[rr][c] -= q * Ai[rr][r]
                        for rr in range(24): Ui[rr][c] -= q * Ui[rr][r]
                        if Ai[r][c] != 0: done = False
                if done: break
        H_int = klpt.hnf_z12([tuple(sum(Ui[i][c] * J_ch_0[i][kk] for i in range(12)) for kk in range(12)) for c in range(12, 24)])
        H_ch = klpt.left_ideal_mul_right_elt(H_int, qres_com["alpha1_K"], qres_com["n1"], p)
        e_ch = e_com + l_ch
        while all(all((x & 1) == 0 for x in row) for row in H_ch):
            H_ch = [tuple(x >> 1 for x in row) for row in H_ch]; e_ch -= 2
        vecs_ch = [klpt.o0_to_2x(r) for r in H_ch]
        red_ch = klpt.exact_integer_lll([list(v) for v in vecs_ch], [[klpt.q_gram_entry_2x(vecs_ch[i], vecs_ch[j], p) for j in range(12)] for i in range(12)])
        for v in red_ch:
            nv = klpt.o7_div_exact(klpt.q_nrd_2x(v, p), (1 << e_ch, 0, 0))
            if nv and klpt.o7_is_tot_pos(nv) and (klpt.o7_norm(nv) & 1):
                n_ch, _, _, uc, _ = klpt.o7_balance_tot_pos(nv)
                alpha1_ch = klpt.q_scale_o7_2x(uc, v); break
        O_ch = h7p.right_order_of_o0_ideal_o7(H_ch, e_ch, p)

        # S3 + S4
        lat_J = h7p.lat_mul_z12(h7p.lat_conj_z12((H_ch, 1)), (I_sk, 1), p)
        norm_J = (1 << (e_ch + e_sk), 0, 0); strip_m = 0
        while h7p.lat_subset_z12(lat_J, ([tuple(2 * x for x in r) for r in O_ch[0]], O_ch[1])):
            lat_J = h7p.lat_normalize_z12(lat_J[0], lat_J[1] * 2); norm_J = klpt.o7_div_exact(norm_J, (4, 0, 0)); strip_m += 1
        e_ver = e_ver_base
        sres = h7p.find_short_resp_and_aux_prime_o7(lat_J, norm_J, e_ver, p)
        q_resp, q_aux, gamma_2x, den_J = sres["q_resp"], sres["q_aux"], sres["gamma_2x"], sres["denom"]
        for _ in range(40):
            lat_Iauxp = h7p.make_left_ideal_of_prime_norm_o7(O_ch, q_aux, sres["q_aux_rat"], p, rng)
            H_auxp_0 = h7p.lat_mul_z12((H_ch, 1), lat_Iauxp, p)[0]
            qres_auxp = k6e.qlapoti_o7_solve(H_auxp_0, klpt.o7_scale(1 << e_ch, q_aux), E3.f - 1, p, max_nu=8, max_alphas=10)
            if qres_auxp: break

        # S5: Express M DIRECTLY in our canonical O_7^+-symplectic bases (b_pk_cache, b_ap)!
        alpha1_sk, n_sk = qres_sk["alpha1_K"], qres_sk["n1"]
        alpha1_auxp, n_auxp = qres_auxp["alpha1_K"], qres_auxp["n1"]
        mu_pk = klpt.q_div_o7_exact_2x(klpt.q_mul_2x(klpt.q_mul_2x(alpha1_sk, klpt.q_conj_2x(gamma_2x), p), klpt.q_conj_2x(alpha1_ch), p), ((1 << (e_sk + e_ch - strip_m)) * den_J, 0, 0))
        mu_auxp = klpt.q_div_o7_exact_2x(klpt.q_mul_2x(alpha1_auxp, klpt.q_conj_2x(alpha1_ch), p), (1 << e_ch, 0, 0))
        mu_pk_sc = klpt.q_scale_o7_2x(h7p.o7_inv_mod_2e(n_sk, mod_lift), mu_pk)
        mu_auxp_sc = klpt.q_scale_o7_2x(h7p.o7_inv_mod_2e(n_auxp, mod_lift), mu_auxp)
        U_e0 = [E3.mul3(1 << sh_ver, k6.act_o0_on_basis(mu_pk_sc, j)) for j in range(6)]
        V_e0 = [E3.mul3(1 << sh_ver, k6.act_o0_on_basis(mu_auxp_sc, j)) for j in range(6)]
        kres_pk_p = k6.evaluate_kani_6d_from_e0_aligned(n_sk, qres_sk["theta_2x"], E3.f - 1, push_A0_pts=U_e0 + [E3.add3(U_e0[0], U_e0[j]) for j in range(1, 6)], verbose=False)
        kres_ap_p = k6.evaluate_kani_6d_from_e0_aligned(n_auxp, qres_auxp["theta_2x"], E3.f - 1, push_A0_pts=V_e0 + [E3.add3(V_e0[0], V_e0[j]) for j in range(1, 6)], verbose=False)
        U_pk_pts = kres_pk_p["pushed1_h7"] if sk_side == 0 else kres_pk_p["pushed2_h7"]

        ctx_pk_K = b_pk_cache["ctx_K"]
        U_cols = [pohlig_hellman_6d_rec(F, ctx_pk_K, U_pk_pts[j]) for j in range(6)]
        for j in range(1, 6):
            if h7p.eval_6d_ladder_ctx(F, ctx_pk_K, k_bits, [(U_cols[0][r] + U_cols[j][r]) % mod_lift for r in range(6)]) != h7p.norm_p8(F, U_pk_pts[5 + j]):
                U_cols[j] = [(-x) % mod_lift for x in U_cols[j]]
        U_inv = h7p.mat6_inv_mod_2k([[U_cols[c][r] for c in range(6)] for r in range(6)], mod_lift)

        sig_bytes_dict = None
        for aux_side in (0, 1):
            u_ap = tuple(h7p.norm_p8(F, kres_ap_p["th1_h7"] if aux_side == 0 else kres_ap_p["th2_h7"]))
            V_ap_pts = kres_ap_p["pushed1_h7"] if aux_side == 0 else kres_ap_p["pushed2_h7"]
            b_ap = build_canonical_o7_symplectic_basis_p7(F, u_ap, k_bits, zeta_can)
            ctx_ap_K = b_ap["ctx_K"]
            V_cols = [pohlig_hellman_6d_rec(F, ctx_ap_K, V_ap_pts[j]) for j in range(6)]
            for j in range(1, 6):
                if h7p.eval_6d_ladder_ctx(F, ctx_ap_K, k_bits, [(V_cols[0][r] + V_cols[j][r]) % mod_lift for r in range(6)]) != h7p.norm_p8(F, V_ap_pts[5 + j]):
                    V_cols[j] = [(-x) % mod_lift for x in V_cols[j]]
            M_K_cand = h7p.mat6_mul_mod_2k([[V_cols[c][r] for c in range(6)] for r in range(6)], U_inv, mod_lift)
            M_can_cand = h7p.mat6_mul_mod_2k(h7p.mat6_mul_mod_2k(b_ap["B_to_K_inv"], M_K_cand, mod_lift), b_pk_cache["B_to_K"], mod_lift)
            if not is_o7_2x2_mat6(M_can_cand, mod_lift):
                continue
            M_o7_base = extract_o7_2x2_from_mat6(M_can_cand, mod_lift)
            for sgn in (1, -1):
                M_o7_try = M_o7_base if sgn == 1 else tuple(tuple((-c) % mod_lift for c in e) for e in M_o7_base)
                try:
                    piv, u2_b, kept_3 = compress_o7_matrix_8u2(M_o7_try, e_ver)
                except AssertionError:
                    continue
                M_K_try = m_o7_to_ctx_K_mat(b_pk_cache, b_ap, M_o7_try, mod_lift)
                try:
                    _, m_sp, n_van, th1, th2, _, _ = h7p.run_generic_6d_kani_p7_pure(F, ctx_pk_K, ctx_ap_K, M_K_try, e_ver)
                except AssertionError:
                    continue
                if m_sp and n_van == 784:
                    d1, d2, d_ch = o7i.vertex_digest_sp6(F, th1), o7i.vertex_digest_sp6(F, th2), o7i.vertex_digest_sp6(F, u_ch)
                    if d1 == d_ch or d2 == d_ch:
                        cf = 0 if d1 == d_ch else 1
                        hdr = pack_hdr_z3(e_ver - e_ver_base, piv, u2_b, cf, dual_step0_is8)
                        auxp_wire = comp.ser_4coord(F, u_ap)
                        m_o7_wire = h7p.pack_bits_lsb([c for e in kept_3 for c in e], k_bits)
                        sig_bytes_dict = {
                            "hdr": hdr,
                            "auxp_wire": auxp_wire,
                            "m_o7_wire": m_o7_wire,
                            "dual_ch_wire": dual_ch_bytes,
                        }
                        break
            if sig_bytes_dict is not None:
                break
        assert sig_bytes_dict is not None, "Compressed Signer failed!"
        t_sign = (time.perf_counter() - t_s0) * 1000.0

        # STATELESS ZERO-ORACLE COMPRESSED VERIFIER!
        def verify_compressed_z3(pk_w, msg_v, sig_d):
            tv0 = time.perf_counter()
            u_pk_v = comp.deser_4coord(F, pk_w)
            if u_pk_v is None:
                return False, "pk failed Tier-4 H_7 decompression"
            u_ap_v = comp.deser_4coord(F, sig_d["auxp_wire"])
            if u_ap_v is None:
                return False, "aux' failed Tier-4 H_7 decompression"
            e_off, piv, u2_b, cf, ds0_is8 = unpack_hdr_z3(sig_d["hdr"])
            ev = e_ver_base + e_off
            kb = ev + 1
            mod_v = 1 << kb
            if len(sig_d["m_o7_wire"]) != (9 * kb + 7) // 8:
                return False, "bad M_o7 length"
            vals9 = h7p.unpack_bits_lsb(sig_d["m_o7_wire"], 9, kb)
            kept_3_v = [tuple(vals9[3 * i: 3 * (i + 1)]) for i in range(3)]
            M_o7_v = h7p.decompress_o7_matrix(piv, u2_b, kept_3_v, ev)
            d_raw = h7s.unpack_3bit(sig_d["dual_ch_wire"], l_ch)
            if ds0_is8 and d_raw[0] != 0:
                return False, "non-canonical dual_step0_is8 encoding"
            d_path = [8 if ds0_is8 else d_raw[0]] + d_raw[1:]

            z_v = canonical_zeta_2pow(F, kb - 1)
            b_pk_v = build_canonical_o7_symplectic_basis_p7(F, u_pk_v, kb, z_v)
            b_ap_v = build_canonical_o7_symplectic_basis_p7(F, u_ap_v, kb, z_v)
            M_K_v = m_o7_to_ctx_K_mat(b_pk_v, b_ap_v, M_o7_v, mod_v)
            try:
                _, m_sp_v, n_van_v, th1_v, th2_v, pc1_v, pc2_v = h7p.run_generic_6d_kani_p7_pure(F, b_pk_v["ctx_K"], b_ap_v["ctx_K"], M_K_v, ev)
            except AssertionError as exc:
                return False, f"6D-Kani failed: {exc}"
            if m_sp_v is None or n_van_v != 784:
                return False, f"no 784/2080 split (got {n_van_v})"
            th_ch = th1_v if cf == 0 else th2_v
            p_ch = pc1_v if cf == 0 else pc2_v
            u_ch_al = h7p.align_h7_from_pushed_6(F, th_ch, p_ch)
            if u_ch_al is None:
                return False, "ch factor not on H_7"
            vid_ch_v = h7p.canon_vid_h7(F, u_ch_al)
            rev_vids = [vid_ch_v]
            u_w, vid_w, vid_p = u_ch_al, vid_ch_v, None
            for step_i, b_i in enumerate(d_path):
                nbs = h7p.canon_sorted_neighbors_o7i(F, u_w, vid_p)
                if b_i >= len(nbs):
                    return False, "invalid dual_ch branch"
                vid_nxt, u_nxt, _ = nbs[b_i]
                rev_vids.append(vid_nxt)
                vid_p, u_w, vid_w = vid_w, u_nxt, vid_nxt
            u_com_v, vid_com_v = u_w, vid_w
            c_v = h7p.fiat_shamir_challenge_2d_h7(F, u_pk_v, vid_com_v, msg_v, l_ch)
            uf_w, vid_fw, vid_fp = u_com_v, vid_com_v, None
            for k_i in range(l_ch):
                nbs_f = h7p.canon_sorted_neighbors_o7i(F, uf_w, vid_fp)
                vid_fnxt, u_fnxt, _ = nbs_f[c_v[k_i]]
                if vid_fnxt != rev_vids[l_ch - 1 - k_i]:
                    return False, f"forward challenge mismatch at step {k_i}"
                vid_fp, uf_w, vid_fw = vid_fw, u_fnxt, vid_fnxt
            return True, f"ACCEPT in {(time.perf_counter()-tv0)*1000:.1f} ms"

        ok_v, msg_v = verify_compressed_z3(pk_wire, msg, sig_bytes_dict)
        assert ok_v, f"Honest compressed sig #{sig_idx} REJECTED: {msg_v}"
        sig_total_b = 1 + len(sig_bytes_dict["auxp_wire"]) + len(sig_bytes_dict["m_o7_wire"]) + len(sig_bytes_dict["dual_ch_wire"])
        print(f"  [Sig #{sig_idx}] Sign={t_sign:.1f}ms | Verify: {msg_v} | wire: pk={len(pk_wire)}B, sig={sig_total_b}B (1+{len(sig_bytes_dict['auxp_wire'])}+{len(sig_bytes_dict['m_o7_wire'])}+{len(sig_bytes_dict['dual_ch_wire'])})")
        out_sigs.append({"sig_idx": sig_idx, "sign_ms": round(t_sign, 1), "verify_msg": msg_v, "pk_bytes": len(pk_wire), "sig_bytes": sig_total_b})

        if sig_idx == 0:
            # 4 Forgery rejections!
            ok1, r1 = verify_compressed_z3(pk_wire, b"Forged!", sig_bytes_dict)
            assert not ok1
            m_bad = bytearray(sig_bytes_dict["m_o7_wire"]); m_bad[0] ^= 1
            s2 = dict(sig_bytes_dict); s2["m_o7_wire"] = bytes(m_bad)
            ok2, r2 = verify_compressed_z3(pk_wire, msg, s2)
            assert not ok2
            a_bad = bytearray(sig_bytes_dict["auxp_wire"]); a_bad[0] ^= 1
            s3 = dict(sig_bytes_dict); s3["auxp_wire"] = bytes(a_bad)
            ok3, r3 = verify_compressed_z3(pk_wire, msg, s3)
            assert not ok3
            d_bad = bytearray(sig_bytes_dict["dual_ch_wire"]); d_bad[0] ^= 1
            s4 = dict(sig_bytes_dict); s4["dual_ch_wire"] = bytes(d_bad)
            ok4, r4 = verify_compressed_z3(pk_wire, msg, s4)
            assert not ok4
            print(f"  [4/4 Forgeries REJECTED] WrongMsg=({r1}), TamperM_o7=({r2}), TamperAux4Coord=({r3}), TamperDualCh=({r4})")

    return {"passed_honest": 2, "rejected_forgeries": 4, "sigs": out_sigs}


# ============================================================================
# 5. SUITE B & C: Real P130_C11 (130b, e_ver=67) & P194_C19 (194b, e_ver=99)!
# ============================================================================
def run_crypto_vector_compression_test(comp, key_id, vd, run_kani6d=True):
    print("\n" + "=" * 92)
    print(f"CRYPTO VECTOR ZERO-ORACLE COMPRESSION & 6D-KANI VERIFICATION: {key_id} ({vd['p_bits']}b, e_ver={vd['e_ver']})")
    print("=" * 92)
    p = int(vd["p_hex"], 16)
    e_ver = vd["e_ver"]
    k_bits = e_ver + 1
    mod = 1 << k_bits
    nb = (p.bit_length() + 7) // 8
    F = o7i.Fp2(p)
    zeta_can = canonical_zeta_2pow(F, k_bits - 1)

    def load_u(hex_list):
        return tuple((int.from_bytes(bytes.fromhex(a), "little"), int.from_bytes(bytes.fromhex(b), "little")) for a, b in hex_list)

    u_pk = load_u(vd["u_pk"])
    u_ap = load_u(vd["u_auxp"])
    u_ch_gt = load_u(vd["u_ch_aligned"])
    M_old = vd["M_mat"]
    old_pk_top6 = [load_u(pt) for pt in vd["ctx_pk_top6"]]
    old_ap_top6 = [load_u(pt) for pt in vd["ctx_ap_top6"]]
    cf_gt = vd["ch_factor"]

    # Step 1: Compress & Decompress u_pk and u_auxp via Tier-4 (4 F_{p^2} coords, 0 hdr bits!)
    pk_wire = comp.ser_4coord(F, u_pk)
    ap_wire = comp.ser_4coord(F, u_ap)
    u_pk_rec, st_pk = comp.decompress_4coord(F, comp.compress_4coord(F, u_pk), return_stats=True)
    u_ap_rec, st_ap = comp.decompress_4coord(F, comp.compress_4coord(F, u_ap), return_stats=True)
    assert u_pk_rec == u_pk and u_ap_rec == u_ap
    print(f"  [Part 1 Tier-4 Point Compress] pk: {14*nb} B -> {len(pk_wire)} B ({st_pk['total_ms']} ms) | aux': {14*nb} B -> {len(ap_wire)} B ({st_ap['total_ms']} ms) | BIT-EXACT=True")

    # Step 2: Build ZERO-ORACLE pure-P^7 Canonical O_7^+-Symplectic Bases on u_pk_rec and u_ap_rec!
    b_pk = build_canonical_o7_symplectic_basis_p7(F, u_pk_rec, k_bits, zeta_can)
    print(f"  [Part 2 Canonical O_7^+ Basis on u_pk] {b_pk['timings_ms']}")
    b_ap = build_canonical_o7_symplectic_basis_p7(F, u_ap_rec, k_bits, zeta_can)
    print(f"  [Part 2 Canonical O_7^+ Basis on u_ap] {b_ap['timings_ms']}")

    # Step 3: Translate Track U's real 6x6 M_old into our canonical O_7^+-symplectic bases (b_pk, b_ap)!
    # Express old_pk_top6 in b_pk["ctx_K"] and old_ap_top6 in b_ap["ctx_K"] via recursive O(k log k) 6D PH!
    t_tr0 = time.perf_counter()
    D_pk_cols = [pohlig_hellman_6d_rec(F, b_pk["ctx_K"], pt) for pt in old_pk_top6]
    D_ap_cols = [pohlig_hellman_6d_rec(F, b_ap["ctx_K"], pt) for pt in old_ap_top6]
    D_pk_raw = [[D_pk_cols[c][r] for c in range(6)] for r in range(6)]
    D_ap_raw = [[D_ap_cols[c][r] for c in range(6)] for r in range(6)]
    D_pk_inv_raw = h7p.mat6_inv_mod_2k(D_pk_raw, mod)
    assert D_pk_inv_raw is not None

    # Pre-multiply B_ap_inv * D_ap_raw and D_pk_inv_raw * B_pk (mod 16 for fast 32x32 Kummer sign pin!)
    A_base = h7p.mat6_mul_mod_2k(b_ap["B_to_K_inv"], D_ap_raw, mod)
    C_base = h7p.mat6_mul_mod_2k(D_pk_inv_raw, b_pk["B_to_K"], mod)

    # Pin the 10 relative Kummer +-1 signs of old_pk_top6[1..5] and old_ap_top6[1..5] via O_7^+-linearity mod 16!
    A16 = [[x & 15 for x in row] for row in A_base]
    M16 = [[x & 15 for x in row] for row in M_old]
    C16 = [[x & 15 for x in row] for row in C_base]
    # Precompute A_s = A16 * diag(s_ap) * M16 (32 matrices) and diag(s_pk) * C16 (32 matrices)
    AM_16 = []
    for sa in range(32):
        sgn_a = [1] + [-1 if (sa >> j) & 1 else 1 for j in range(5)]
        As = [[(A16[r][c] * sgn_a[c]) & 15 for c in range(6)] for r in range(6)]
        AM_16.append((sgn_a, h7p.mat6_mul_mod_2k(As, M16, 16)))
    SC_16 = []
    for sp in range(32):
        sgn_p = [1] + [-1 if (sp >> j) & 1 else 1 for j in range(5)]
        Cs = [[(sgn_p[r] * C16[r][c]) & 15 for c in range(6)] for r in range(6)]
        SC_16.append((sgn_p, Cs))

    found_signs = None
    for sgn_a, AM in AM_16:
        for sgn_p, SC in SC_16:
            cand16 = h7p.mat6_mul_mod_2k(AM, SC, 16)
            if is_o7_2x2_mat6(cand16, 16):
                # Check full mod 2^k O_7^+-linearity!
                As_full = [[(A_base[r][c] * sgn_a[c]) % mod for c in range(6)] for r in range(6)]
                Cs_full = [[(sgn_p[r] * C_base[r][c]) % mod for c in range(6)] for r in range(6)]
                M_can_full = h7p.mat6_mul_mod_2k(h7p.mat6_mul_mod_2k(As_full, M_old, mod), Cs_full, mod)
                if is_o7_2x2_mat6(M_can_full, mod):
                    found_signs = (sgn_a, sgn_p, M_can_full)
                    break
        if found_signs is not None:
            break
    assert found_signs is not None, f"Failed to find O_7^+-linear M_can on {key_id}!"
    _, _, M_can_full = found_signs
    t_tr = (time.perf_counter() - t_tr0) * 1000.0

    # Step 4: Extract EXACT 2x2 O_7^+-matrix & Compress to 3 entries!
    M_o7 = extract_o7_2x2_from_mat6(M_can_full, mod)
    piv, u2_b, kept_3 = compress_o7_matrix_8u2(M_o7, e_ver)
    m_o7_wire = h7p.pack_bits_lsb([c for e in kept_3 for c in e], k_bits)
    # Decompress from wire bytes!
    vals9 = h7p.unpack_bits_lsb(m_o7_wire, 9, k_bits)
    M_o7_rec = h7p.decompress_o7_matrix(piv, u2_b, [tuple(vals9[3 * i: 3 * (i + 1)]) for i in range(3)], e_ver)
    assert M_o7_rec == M_o7
    raw_gl6_b = (36 * k_bits + 7) // 8
    sp6_b = (21 * e_ver + 36 + 7) // 8
    print(f"  [Part 2 O_7^+ Matrix Compress] GL_6 ({raw_gl6_b} B) -> 3-entry M_o7 ({len(m_o7_wire)} B) [vs Sp_6 {sp6_b} B] | piv={piv}, u2'={u2_b}/7 | BIT-EXACT=True (translate={t_tr:.1f}ms)")

    # Step 5: Verify intermediate Sp_6 Gram-Schmidt on b_pk["ctx_K"] as well!
    # Also run REAL 6D-Kani P^{63} Verifier directly on (b_pk["ctx_K"], b_ap["ctx_K"], M_K_rec)!!
    kani_res = {}
    if run_kani6d:
        # Check global +-1 sign on M_o7_rec (note sgn_a[0] = +1 was WLOG; test +M_o7_rec and -M_o7_rec!)
        verified_kani = False
        for g_sgn in (1, -1):
            M_o7_use = M_o7_rec if g_sgn == 1 else tuple(tuple((-c) % mod for c in e) for e in M_o7_rec)
            M_K_rec = m_o7_to_ctx_K_mat(b_pk, b_ap, M_o7_use, mod)
            tk0 = time.perf_counter()
            try:
                _, m_sp, n_van, th1, th2, pc1, pc2 = h7p.run_generic_6d_kani_p7_pure(F, b_pk["ctx_K"], b_ap["ctx_K"], M_K_rec, e_ver)
            except AssertionError:
                continue
            tk_ms = (time.perf_counter() - tk0) * 1000.0
            if m_sp is not None and n_van == 784:
                # Align selected factor and check bit-exact vertex digest match against u_ch_gt!
                d_gt = o7i.vertex_digest_sp6(F, u_ch_gt)
                for cf_try, (th_c, pc_c) in enumerate(((th1, pc1), (th2, pc2))):
                    if o7i.vertex_digest_sp6(F, th_c) == d_gt:
                        u_ch_al = h7p.align_h7_from_pushed_6(F, th_c, pc_c)
                        assert u_ch_al is not None and o7i.vertex_digest_sp6(F, u_ch_al) == d_gt
                        verified_kani = True
                        kani_res = {
                            "n_van": n_van, "ch_factor": cf_try, "global_sgn": g_sgn,
                            "digest_match": True, "u_ch_check_full10": bool(o7i.check_full10(F, u_ch_al)),
                            "kani6d_py_ms": round(tk_ms, 1),
                        }
                        break
            if verified_kani:
                break
        assert verified_kani, f"6D-Kani P^63 verification FAILED on compressed {key_id}!"
        print(f"  [6D-Kani P^63 Verifier on COMPRESSED Wire] n_van=784/2080, digest MATCH=True, check_full10=True ({kani_res['kani6d_py_ms']} ms Py)!")

    # Wire size summary (with L_ch = 43 -> dual_ch = 16 B, hdr = 1 B)
    dch_b = (3 * 42 + 7) // 8  # 16 B
    pk_z3 = len(pk_wire)
    sig_z3 = 1 + len(ap_wire) + len(m_o7_wire) + dch_b
    tot_z3 = pk_z3 + sig_z3
    tot_old = 2 * (14 * nb) + 1 + raw_gl6_b + dch_b
    print(f"  >>> ZERO-ORACLE WIRE SIZE ({key_id}): {tot_old} B -> {tot_z3} B  (pk={pk_z3} B, sig={sig_z3} B | -{tot_old - tot_z3} B, {tot_old / tot_z3:.2f}x smaller!) <<<")

    return {
        "p_bits": p.bit_length(),
        "e_ver": e_ver,
        "bytes_per_fp2": 2 * nb,
        "old_total_bytes": tot_old,
        "z3_pk_bytes": pk_z3,
        "z3_sig_bytes": sig_z3,
        "z3_total_bytes": tot_z3,
        "z3_m_o7_bytes": len(m_o7_wire),
        "sp6_m_bytes": sp6_b,
        "gl6_m_bytes": raw_gl6_b,
        "piv": piv,
        "u2_bits": u2_b,
        "part1_pk_stats": st_pk,
        "part1_ap_stats": st_ap,
        "part2_pk_basis_ms": b_pk["timings_ms"],
        "part2_ap_basis_ms": b_ap["timings_ms"],
        "kani6d_verify": kani_res,
    }


def main():
    t_all = time.perf_counter()
    comp = h7pc.H7PointCompressor()
    results = {}

    # Suite A: Full E2E P15_INERT (KeyGen -> Sign -> Compress -> Decompress -> Verify + 4 Forgeries)
    results["suite_a_p15_e2e"] = run_suite_a_p15_e2e(comp)

    # Suite B & C: Real Track U P130_C11 (130b) & P194_C19 (194b) 6D-Kani Diamonds!
    vec_path = "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_u_genus3_6dkani_and_higher_g/output/kani6d_vectors_p130_p192.json"
    vecs = json.load(open(vec_path))
    results["suite_b_p130_c11"] = run_crypto_vector_compression_test(comp, "P130_C11", vecs["P130_C11"], run_kani6d=True)
    results["suite_c_p194_c19"] = run_crypto_vector_compression_test(comp, "P194_C19", vecs["P194_C19"], run_kani6d=True)

    # Print exact full wire-size comparison table across all tiers!
    print("\n" + "=" * 92)
    print("EXACT TRACK Z3 WIRE SIZE PROGRESSION (L_ch = 43 -> dual_ch = 16 B, hdr = 1 B)")
    print("=" * 92)
    for label, nb, ev in [
        ("P130_C11 (130b, Cl-Wes 2^130)", 17, 67),
        ("P192_C69 (192b, Q-TW 2^127.4)", 24, 98),
        ("P194_C19 (194b, Q-TW 2^129.3)", 25, 99),
    ]:
        fp2 = 2 * nb
        m_gl6 = (36 * (ev + 1) + 7) // 8
        m_sp6 = (21 * ev + 36 + 7) // 8
        m_o7 = (9 * (ev + 1) + 7) // 8
        dch = 16
        print(f"  {label} (e_ver={ev}):")
        print(f"    0. Track U Baseline (7-coord + GL_6):   pk={7*fp2:3d} B, sig={1+7*fp2+m_gl6+dch:3d} B -> total={14*fp2+1+m_gl6+dch:4d} B")
        print(f"    1. Part 2 Sp_6 only (7-coord + Sp_6):   pk={7*fp2:3d} B, sig={1+7*fp2+m_sp6+dch:3d} B -> total={14*fp2+1+m_sp6+dch:4d} B")
        print(f"    2. Part 2 O_7^+ only (7-coord + M_o7):  pk={7*fp2:3d} B, sig={1+7*fp2+m_o7+dch:3d} B -> total={14*fp2+1+m_o7+dch:4d} B")
        print(f"    3. Tier-5 + Part 2 (5-coord + M_o7):    pk={5*fp2:3d} B, sig={1+5*fp2+m_o7+dch:3d} B -> total={10*fp2+1+m_o7+dch:4d} B  [<0.4ms Rust decomp]")
        print(f"    4. Tier-4 + Part 2 (4-coord + M_o7):    pk={4*fp2:3d} B, sig={1+4*fp2+m_o7+dch:3d} B -> total={8*fp2+1+m_o7+dch:4d} B  [WORKING ZERO-ORACLE E2E!]")
        print(f"    5. Theoretical Floor (3-moduli + M_o7): pk={3*fp2:3d} B, sig={1+3*fp2+m_o7+dch:3d} B -> total={6*fp2+1+m_o7+dch:4d} B  [needs explicit Phi_7]")

    results["total_runtime_sec"] = round(time.perf_counter() - t_all, 2)
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "output", "h7_o7_basis_compress_results.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w") as fh:
        json.dump(results, fh, indent=2)
    print(f"\nALL SUITES PASSED! Saved -> {out_path} ({results['total_runtime_sec']}s)")


if __name__ == "__main__":
    main()
