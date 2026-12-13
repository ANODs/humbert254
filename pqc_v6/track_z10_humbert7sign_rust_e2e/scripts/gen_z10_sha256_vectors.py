#!/usr/bin/env python3
"""
gen_z10_sha256_vectors.py
Track Z10 Helper (Read-Only Consumer of Track U Kani6DEngine):
Generates 100% genuine, zero-`fs_xor_pad`, real-SHA-256 (L_ch = 43) cryptographic
E_0^3 endomorphism-ring witnesses for P130_C11 (130-bit, e_ver=67) and P194_C19
(194-bit, e_ver=99), matching `rust_humbert7sign_e2e::sha256` bit-for-bit.

Outputs ONLY to:
  track_z10_humbert7sign_rust_e2e/output/z10_sha256_vectors.json
"""
import hashlib
import json
import math
import os
import random
import struct
import sys
import time

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_f_genus3_theta_eqs")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_g_cubic_klpt_and_hybrid")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v3/track_j_humbert7sign_prototype")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v4/track_o_genus3_e2e_and_pq_web3")
sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_u_genus3_6dkani_and_higher_g")

import o7_klpt_crypto as klpt
import o7_ideal_to_isogeny as o7i
import humbert7sign_proto as h7s
import kani6d_o7_engine as k6e
import humbert7sign_2d_proto as h7p


def canon_vid_h7_sha256(F, u):
    """Exact bit-for-bit match to rust_humbert7sign_e2e::sha256::canon_vid_h7_sha256."""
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
    buf = bytearray(b"H7-VID-SHA256-v1|")
    nb = (F.p.bit_length() + 7) // 8
    for x in norm_th8:
        buf.extend(x[0].to_bytes(nb, "little") + x[1].to_bytes(nb, "little"))
    return hashlib.sha256(bytes(buf)).digest()


def fiat_shamir_challenge_sha256(F, u_pk, vid_com, msg, l_ch):
    """Exact bit-for-bit match to rust_humbert7sign_e2e::sha256::fiat_shamir_challenge_sha256."""
    pk_canon = h7p.ser_u_p7(F, u_pk)
    prefix = (
        b"Humbert7Sign-2D-Z10-FS-v1|"
        + struct.pack("<I", len(pk_canon))
        + pk_canon
        + vid_com
        + struct.pack("<I", len(msg))
        + msg
    )
    stream = bytearray()
    ctr = 0
    while len(stream) < l_ch:
        stream.extend(hashlib.sha256(prefix + struct.pack("<I", ctr)).digest())
        ctr += 1
    return [b & 7 for b in stream[:l_ch]]


def canon_sorted_neighbors_sha256(F, u, prev_vid=None):
    nbs = []
    for b9 in range(9):
        v = h7p.step_h7_first9_o7i(F, u, b9)
        if v is None:
            continue
        vid = canon_vid_h7_sha256(F, v)
        if prev_vid is not None and vid == prev_vid:
            continue
        nbs.append((vid, v, b9))
    nbs.sort(key=lambda t: t[0])
    return nbs


def ser_p8_hex(F, pt):
    pn = h7p.norm_p8(F, pt)
    nb = (F.p.bit_length() + 7) // 8
    return [[x[0].to_bytes(nb, "little").hex(), x[1].to_bytes(nb, "little").hex()] for x in pn]


def gen_profile_witness(key_id, p, e_sk, e_ver_base, l_ch, nu_cap, max_mu, msg, seed):
    print(f"\n{'='*90}", flush=True)
    print(f"Generating REAL SHA-256 (L_ch={l_ch}) E2E witness: {key_id} ({p.bit_length()}b, e_ver={e_ver_base})", flush=True)
    print(f"{'='*90}", flush=True)
    t_all = time.perf_counter()
    h7p._ensure_split_brahma_mu()
    k6 = k6e.Kani6DEngine(p)
    E3, F = k6.E3, k6.F
    rng = random.Random(seed)
    e_kani = E3.f - 1

    # 1. KeyGen
    t0 = time.perf_counter()
    I_sk, qres_sk, sk_tries = h7p._sample_ideal_qlapoti_fast(e_sk, e_kani, p, rng, nu_cap=nu_cap, max_mu=max_mu)
    kres_sk = k6.evaluate_kani_6d_from_e0_aligned(qres_sk["n1"], qres_sk["theta_2x"], e_kani, verbose=False)
    w_sk = E3.ideal_to_isogeny_h7(I_sk, e_sk, verify_all_steps=False)
    if o7i.vertex_digest_sp6(F, kres_sk["th1_h7"]) == w_sk["digest"]:
        sk_side, u_pk = 0, h7p.norm_p8(F, kres_sk["th1_h7"])
    else:
        assert o7i.vertex_digest_sp6(F, kres_sk["th2_h7"]) == w_sk["digest"]
        sk_side, u_pk = 1, h7p.norm_p8(F, kres_sk["th2_h7"])
    t_kg = (time.perf_counter() - t0) * 1000.0
    print(f"  [KeyGen] {t_kg:.1f} ms (tries={sk_tries}, M={qres_sk['M']}, sk_side={sk_side})", flush=True)

    # 2. Commit (with 63 torsion points of E_0^3[2^{l_ch}] pushed to A_com!)
    t0 = time.perf_counter()
    sh_ch = E3.f - l_ch
    B_e0_ch = [E3.mul3(1 << sh_ch, k6.act_o0_on_basis((2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0), j)) for j in range(6)]
    subset_e0_ch = [(None, None, None)] * 64
    for m in range(1, 64):
        lsb = m & -m
        subset_e0_ch[m] = E3.add3(subset_e0_ch[m ^ lsb], B_e0_ch[lsb.bit_length() - 1])
    e_com = e_sk
    I_com, qres_com, com_tries = h7p._sample_ideal_qlapoti_fast(e_com, e_kani, p, rng, nu_cap=nu_cap, max_mu=max_mu)
    w_com = E3.ideal_to_isogeny_h7(I_com, e_com, verify_all_steps=False)
    kres_com = k6.evaluate_kani_6d_from_e0_aligned(
        qres_com["n1"], qres_com["theta_2x"], e_kani, push_A0_pts=subset_e0_ch[1:], verbose=False
    )
    if o7i.vertex_digest_sp6(F, kres_com["th1_h7"]) == w_com["digest"]:
        u_com, pts_com_63 = h7p.norm_p8(F, kres_com["th1_h7"]), kres_com["pushed1_h7"]
    else:
        assert o7i.vertex_digest_sp6(F, kres_com["th2_h7"]) == w_com["digest"]
        u_com, pts_com_63 = h7p.norm_p8(F, kres_com["th2_h7"]), kres_com["pushed2_h7"]
    vid_com = canon_vid_h7_sha256(F, u_com)
    sums_com_top = [u_com] + [h7p.norm_p8(F, pt) for pt in pts_com_63]
    u_cp, A_cp, inv_uc, inv_Ac, a_ec, inv_aec = h7p._prep_u_p7(F, u_com)
    lvl_sums_com = [None] * l_ch
    cur_lvl = sums_com_top
    for lvl in range(l_ch - 1, -1, -1):
        lvl_sums_com[lvl] = cur_lvl
        if lvl > 0:
            cur_lvl = [u_com] + [h7p.theta3_dbl(F, inv_uc, inv_Ac, cur_lvl[m]) for m in range(1, 64)]
    t_com = (time.perf_counter() - t0) * 1000.0
    print(f"  [Commit] {t_com:.1f} ms (tries={com_tries}, M={qres_com['M']})", flush=True)

    # 3. Real SHA-256 Challenge Walk (43 steps) + exact dual_ch
    t0 = time.perf_counter()
    raw_c = fiat_shamir_challenge_sha256(F, u_pk, vid_com, msg, l_ch)
    fwd_path = [(u_com, vid_com, None)]
    u_cur, vid_cur, vid_prev = u_com, vid_com, None
    step_b9s = []
    for s_i in range(l_ch):
        nbs = canon_sorted_neighbors_sha256(F, u_cur, vid_prev)
        vid_nxt, u_nxt, b9 = nbs[raw_c[s_i]]
        step_b9s.append(b9)
        fwd_path.append((u_nxt, vid_nxt, b9))
        vid_prev, u_cur, vid_cur = vid_cur, u_nxt, vid_nxt
    u_ch = u_cur
    vid_ch = vid_cur

    dual_ch = []
    rev_prev = None
    for idx_rev in range(l_ch - 1, -1, -1):
        nbs_b = canon_sorted_neighbors_sha256(F, fwd_path[idx_rev + 1][0], rev_prev)
        dual_ch.append(next(i for i, t in enumerate(nbs_b) if t[0] == fwd_path[idx_rev][1]))
        rev_prev = fwd_path[idx_rev + 1][1]
    t_walk = (time.perf_counter() - t0) * 1000.0
    print(f"  [Challenge SHA-256 43-step] {t_walk:.1f} ms | dual_ch[0]={dual_ch[0]}", flush=True)

    # 4. Fast Hensel lift of challenge kernel in E_0^3[2^{l_ch}] (1 ladder/bit + 2-tor shift!)
    t0 = time.perf_counter()
    inv_fwd_u = [None] + [F.batch_inv(fwd_path[kk][0]) for kk in range(1, l_ch + 1)]

    def push_fast_step(vP, kk):
        b9 = step_b9s[kk]
        if b9 == 8:
            vP = h7p._apply_S_o7i(F, vP)
            b = 0
        else:
            b = b9
        ph = o7i.PHASE_TABLE[b]
        yp = F.wht8([F.sqr(x) for x in F.wht8([F.mul_phase(vP[a], ph[a]) for a in range(8)])])
        inv_un = inv_fwd_u[kk + 1]
        return h7p.norm_p8(F, [F.mul(yp[a], inv_un[a]) for a in range(8)])

    def is_killed(pt_com, n_st):
        pt = pt_com
        for kk in range(n_st):
            pt = push_fast_step(pt, kk)
        return pt == fwd_path[n_st][0]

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
        assert is_killed(lvl_sums_com[0][8], 1), "Neither B1 nor B2 killed at step 1!"
        case_mode, lam = "B2", [0, 0, 0]

    for kk in range(1, l_ch):
        base_w = [1, 0, 0, lam[0], lam[1], lam[2]] if case_mode == "B1" else [lam[0], lam[1], lam[2], 1, 0, 0]
        t2_sh = 3 if case_mode == "B1" else 0
        base_pt = h7p.eval_6d_ladder_ctx(F, ctx_com_push, kk + 1, base_w)
        found_dm = None
        for d_m in range(8):
            cand_pt = h7p._translate_by_2tor(F, ctx_com_push, base_pt, d_m << t2_sh) if d_m else base_pt
            if is_killed(cand_pt, kk + 1):
                found_dm = d_m
                break
        assert found_dm is not None, f"Hensel lift failed at bit {kk}"
        for br in range(3):
            if (found_dm >> br) & 1:
                lam[br] |= (1 << kk)
    t_hensel = (time.perf_counter() - t0) * 1000.0
    print(f"  [Hensel IsogenyToIdeal {l_ch}b] {t_hensel:.1f} ms (mode={case_mode})", flush=True)

    # 5. Ideal intersection -> H_ch -> O_ch -> 12D LLL -> Qlapoti H'_aux_0
    t0 = time.perf_counter()
    mod_ch = 1 << l_ch

    def o0_1d_ph(pt_1d, b1, b2):
        ch = [pt_1d]; b1c = [b1]; b2c = [b2]
        for _ in range(l_ch - 1):
            ch.append(E3.dbl(ch[-1])); b1c.append(E3.dbl(b1c[-1])); b2c.append(E3.dbl(b2c[-1]))
        ch.reverse(); b1c.reverse(); b2c.reverse()
        x = y = 0
        for bit in range(l_ch):
            rem = E3.add(ch[bit], E3.neg(E3.add(E3.mul(x, b1c[bit]), E3.mul(y, b2c[bit]))))
            if rem == b1c[0]:
                x |= (1 << bit)
            elif rem == b2c[0]:
                y |= (1 << bit)
            elif rem is not None:
                x |= (1 << bit); y |= (1 << bit)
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
            if not nz:
                break
            _, mc = min(nz)
            if mc != r:
                for rr in range(6):
                    Ak[rr][r], Ak[rr][mc] = Ak[rr][mc], Ak[rr][r]
                for rr in range(18):
                    Uk[rr][r], Uk[rr][mc] = Uk[rr][mc], Uk[rr][r]
            if Ak[r][r] < 0:
                for rr in range(6):
                    Ak[rr][r] = -Ak[rr][r]
                for rr in range(18):
                    Uk[rr][r] = -Uk[rr][r]
            piv = Ak[r][r]
            done = True
            for c in range(r + 1, 18):
                if Ak[r][c] != 0:
                    q = Ak[r][c] // piv
                    for rr in range(6):
                        Ak[rr][c] -= q * Ak[rr][r]
                    for rr in range(18):
                        Uk[rr][c] -= q * Uk[rr][r]
                    if Ak[r][c] != 0:
                        done = False
            if done:
                break
    J_ch_0 = klpt.hnf_z12([[Uk[i][c] for i in range(12)] for c in range(6, 18)])
    Ai = [[J_ch_0[c][r] for c in range(12)] + [-qres_com["H_I1"][c][r] for c in range(12)] for r in range(12)]
    Ui = [[1 if i == j else 0 for j in range(24)] for i in range(24)]
    for r in range(12):
        while True:
            nz = [(abs(Ai[r][c]), c) for c in range(r, 24) if Ai[r][c] != 0]
            if not nz:
                break
            _, mc = min(nz)
            if mc != r:
                for rr in range(12):
                    Ai[rr][r], Ai[rr][mc] = Ai[rr][mc], Ai[rr][r]
                for rr in range(24):
                    Ui[rr][r], Ui[rr][mc] = Ui[rr][mc], Ui[rr][r]
            if Ai[r][r] < 0:
                for rr in range(12):
                    Ai[rr][r] = -Ai[rr][r]
                for rr in range(24):
                    Ui[rr][r] = -Ui[rr][r]
            piv = Ai[r][r]
            done = True
            for c in range(r + 1, 24):
                if Ai[r][c] != 0:
                    q = Ai[r][c] // piv
                    for rr in range(12):
                        Ai[rr][c] -= q * Ai[rr][r]
                    for rr in range(24):
                        Ui[rr][c] -= q * Ui[rr][r]
                    if Ai[r][c] != 0:
                        done = False
            if done:
                break
    H_int = klpt.hnf_z12([tuple(sum(Ui[i][c] * J_ch_0[i][kk] for i in range(12)) for kk in range(12)) for c in range(12, 24)])
    H_ch = klpt.left_ideal_mul_right_elt(H_int, qres_com["alpha1_K"], qres_com["n1"], p)
    e_ch = e_com + l_ch
    while all(all((x & 1) == 0 for x in row) for row in H_ch):
        H_ch = [tuple(x >> 1 for x in row) for row in H_ch]
        e_ch -= 2
    vecs_ch = [klpt.o0_to_2x(r) for r in H_ch]
    red_ch = klpt.exact_integer_lll(
        [list(v) for v in vecs_ch],
        [[klpt.q_gram_entry_2x(vecs_ch[i], vecs_ch[j], p) for j in range(12)] for i in range(12)],
    )
    alpha1_ch = n_ch = None
    for v in red_ch:
        nv = klpt.o7_div_exact(klpt.q_nrd_2x(v, p), (1 << e_ch, 0, 0))
        if nv and klpt.o7_is_tot_pos(nv) and (klpt.o7_norm(nv) & 1):
            n_ch, _, _, uc, _ = klpt.o7_balance_tot_pos(nv)
            alpha1_ch = klpt.q_scale_o7_2x(uc, v)
            break
    assert alpha1_ch is not None
    O_ch = h7p.right_order_of_o0_ideal_o7(H_ch, e_ch, p)

    # S3: 12D LLL short response q_resp + q_aux = 2^{e_ver}
    lat_J = h7p.lat_mul_z12(h7p.lat_conj_z12((H_ch, 1)), (I_sk, 1), p)
    norm_J = (1 << (e_ch + e_sk), 0, 0)
    strip_m = 0
    while h7p.lat_subset_z12(lat_J, ([tuple(2 * x for x in r) for r in O_ch[0]], O_ch[1])):
        lat_J = h7p.lat_normalize_z12(lat_J[0], lat_J[1] * 2)
        norm_J = klpt.o7_div_exact(norm_J, (4, 0, 0))
        strip_m += 1

    e_ver = e_ver_base
    sres = h7p.find_short_resp_and_aux_prime_o7(lat_J, norm_J, e_ver, p)
    if sres is None:
        e_ver = e_ver_base + 1
        sres = h7p.find_short_resp_and_aux_prime_o7(lat_J, norm_J, e_ver, p)
    assert sres is not None, f"12D LLL failed for {key_id} at e_ver={e_ver}"
    q_resp, q_aux, gamma_2x, den_J = sres["q_resp"], sres["q_aux"], sres["gamma_2x"], sres["denom"]
    t_lll = (time.perf_counter() - t0) * 1000.0
    print(f"  [12D HNF+LLL] {t_lll:.1f} ms | e_ver={e_ver} (e_off={e_ver - e_ver_base}), N(q_aux)={sres['q_aux_rat'].bit_length()}b", flush=True)

    # S4: Qlapoti on H'_aux_0 = H_ch * I'_aux
    t0 = time.perf_counter()
    sp = math.sqrt(p)
    qres_auxp = None
    for aux_try in range(1, 200):
        lat_Iauxp = h7p.make_left_ideal_of_prime_norm_o7(O_ch, q_aux, sres["q_aux_rat"], p, rng)
        lat_Hauxp0 = h7p.lat_mul_z12((H_ch, 1), lat_Iauxp, p)
        assert lat_Hauxp0[1] == 1
        H_auxp_0 = lat_Hauxp0[0]
        norm_Hauxp0 = klpt.o7_scale(1 << e_ch, q_aux)
        vecs_a = [klpt.o0_to_2x(r) for r in H_auxp_0]
        G_a = [[klpt.q_gram_entry_2x(vecs_a[i], vecs_a[j], p) for j in range(12)] for i in range(12)]
        red_a = klpt.exact_integer_lll([list(v) for v in vecs_a], G_a)
        vals_a = [
            ((klpt.o7_tr(klpt.o7_balance_tot_pos(nv)[0]) / 3.0) / sp)
            for i in range(12)
            if (nv := klpt.o7_div_exact(klpt.q_nrd_2x(red_a[i], p), norm_Hauxp0)) is not None
            and klpt.o7_is_tot_pos(nv) and (klpt.o7_norm(nv) & 1) == 1
        ]
        if vals_a and min(vals_a) <= nu_cap:
            qres_auxp = k6e.qlapoti_o7_solve(
                H_auxp_0, norm_Hauxp0, e_kani, p, max_nu=6, max_alphas=10, max_mu=max_mu, n_offs=800
            )
            if qres_auxp is not None:
                break
    assert qres_auxp is not None, f"S4 Qlapoti failed on {key_id}"
    t_s4 = (time.perf_counter() - t0) * 1000.0
    print(f"  [S4 Qlapoti] {t_s4:.1f} ms (aux_try={aux_try}, M={qres_auxp['M']})", flush=True)

    # S5: Push 11 torsion points (6 basis + 5 sums) from E_0^3 onto A_pk and BOTH A'_aux sides!
    t0 = time.perf_counter()
    k_bits = e_ver + 1
    mod_lift = 1 << k_bits
    sh_ver = E3.f - k_bits
    alpha1_sk, n_sk = qres_sk["alpha1_K"], qres_sk["n1"]
    alpha1_auxp, n_auxp = qres_auxp["alpha1_K"], qres_auxp["n1"]
    mu_pk = klpt.q_div_o7_exact_2x(
        klpt.q_mul_2x(klpt.q_mul_2x(alpha1_sk, klpt.q_conj_2x(gamma_2x), p), klpt.q_conj_2x(alpha1_ch), p),
        ((1 << (e_sk + e_ch - strip_m)) * den_J, 0, 0),
    )
    mu_auxp = klpt.q_div_o7_exact_2x(
        klpt.q_mul_2x(alpha1_auxp, klpt.q_conj_2x(alpha1_ch), p),
        (1 << e_ch, 0, 0),
    )
    assert mu_pk is not None and mu_auxp is not None
    mu_pk_sc = klpt.q_scale_o7_2x(h7p.o7_inv_mod_2e(n_sk, mod_lift), mu_pk)
    mu_auxp_sc = klpt.q_scale_o7_2x(h7p.o7_inv_mod_2e(n_auxp, mod_lift), mu_auxp)
    U_e0 = [E3.mul3(1 << sh_ver, k6.act_o0_on_basis(mu_pk_sc, j)) for j in range(6)]
    V_e0 = [E3.mul3(1 << sh_ver, k6.act_o0_on_basis(mu_auxp_sc, j)) for j in range(6)]
    U_sums_e0 = [E3.add3(U_e0[0], U_e0[j]) for j in range(1, 6)]
    V_sums_e0 = [E3.add3(V_e0[0], V_e0[j]) for j in range(1, 6)]

    kres_pk_p = k6.evaluate_kani_6d_from_e0_aligned(n_sk, qres_sk["theta_2x"], e_kani, push_A0_pts=U_e0 + U_sums_e0, verbose=False)
    kres_ap_p = k6.evaluate_kani_6d_from_e0_aligned(n_auxp, qres_auxp["theta_2x"], e_kani, push_A0_pts=V_e0 + V_sums_e0, verbose=False)
    U_pk_pts = kres_pk_p["pushed1_h7"] if sk_side == 0 else kres_pk_p["pushed2_h7"]
    t_push = (time.perf_counter() - t0) * 1000.0
    print(f"  [S5 E_0^3 6D-Kani Push] {t_push:.1f} ms | Total={time.perf_counter()-t_all:.1f}s", flush=True)

    return {
        "key_id": key_id,
        "p_hex": hex(p),
        "p_bits": p.bit_length(),
        "e_ver_base": e_ver_base,
        "e_ver": e_ver,
        "l_ch": l_ch,
        "msg_utf8": msg.decode("utf-8"),
        "u_pk": ser_p8_hex(F, u_pk),
        "u_com": ser_p8_hex(F, u_com),
        "vid_com_hex": vid_com.hex(),
        "u_ch": ser_p8_hex(F, u_ch),
        "vid_ch_hex": vid_ch.hex(),
        "raw_c": raw_c,
        "dual_ch": dual_ch,
        "U_pk_pts": [ser_p8_hex(F, pt) for pt in U_pk_pts],
        "aux_candidates": [
            {
                "aux_side": 0,
                "u_auxp": ser_p8_hex(F, kres_ap_p["th1_h7"]),
                "V_ap_pts": [ser_p8_hex(F, pt) for pt in kres_ap_p["pushed1_h7"]],
            },
            {
                "aux_side": 1,
                "u_auxp": ser_p8_hex(F, kres_ap_p["th2_h7"]),
                "V_ap_pts": [ser_p8_hex(F, pt) for pt in kres_ap_p["pushed2_h7"]],
            },
        ],
        "py_timings_ms": {
            "keygen_e0": round(t_kg, 1),
            "commit_e0": round(t_com, 1),
            "challenge_walk": round(t_walk, 1),
            "hensel_isog2ideal": round(t_hensel, 1),
            "lll_hnf": round(t_lll, 1),
            "s4_qlapoti": round(t_s4, 1),
            "s5_push_e0": round(t_push, 1),
        },
    }


def main():
    P130_C11 = 11 * (1 << 126) - 1
    P194_C19 = 19 * (1 << 189) - 1
    out = {}
    out["P130_C11"] = gen_profile_witness(
        "P130_C11", P130_C11, e_sk=120, e_ver_base=67, l_ch=43, nu_cap=0.56, max_mu=80,
        msg=b"Humbert7Sign-2D Track Z10 Safe-Rust E2E Real SHA-256 P130_C11 Msg#1",
        seed=2026121301,
    )
    out_path = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "output", "z10_sha256_vectors.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w") as fh:
        json.dump(out, fh, indent=2)
    print(f"Saved P130_C11 intermediate -> {out_path}", flush=True)

    out["P194_C19"] = gen_profile_witness(
        "P194_C19", P194_C19, e_sk=180, e_ver_base=98, l_ch=43, nu_cap=0.52, max_mu=200,
        msg=b"Humbert7Sign-2D Track Z10 Safe-Rust E2E Real SHA-256 P194_C19 Msg#1",
        seed=2026121302,
    )
    with open(out_path, "w") as fh:
        json.dump(out, fh, indent=2)
    print(f"\nALL Z10 REAL SHA-256 WITNESSES SAVED -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
