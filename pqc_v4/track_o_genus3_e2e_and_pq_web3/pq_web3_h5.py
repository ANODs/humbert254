#!/usr/bin/env python3
"""
pq_web3_h5.py
Track O (Part O2, PQC v4):
Real Post-Quantum Web3 / Wallet Primitives on H_5 at 151-Bit Cryptographic Scale
(P151_C5 = 5 * 2^148 - 1, v_2(p+1) = 148, ZERO fs_xor_pad, 100% F_{p^2} Verifier!):

  1. `Humbert-HD`: Non-Hardened Post-Quantum BIP32 Watch-Only Wallet on H_5
       - Master xpub = (X_pk [76 B], chain_code [32 B]) = 108 B total.
       - Public Child Derivation `DerivePub(pk, chain_code, idx)` (ZERO secret key!):
           64-step (128-bit) deterministic SHAKE256("Humbert-HD|"... ) Ferrari walk -> X_child (76 B).
       - Private Child Derivation `DerivePriv(sk, chain_code, idx)`:
           Twist-safe 4D-Kani IsogenyToIdeal -> exact left O_0-ideal I_child = I_sk * I_der
           (norm 2^{e_child} ~ 2^{208} > 2^{148}, arbitrary depth, ZERO noise growth!).
       - End-to-End Verification on P151_C5:
           * Derive 3 distinct child wallets (idx = 0, 1, 2) via BOTH DerivePub and DerivePriv.
           * Verify DerivePub == pk(DerivePriv) bit-for-bit (exact (a_child, b_child) AND
             exact 4D-Kani Igusa (j_1, j_2, j_3) match of I_child!).
           * Sign & Verify a REAL 151-bit zero-fs_xor_pad HumbertSign-2D signature DIRECTLY
             under derived child public key X_child[0] using ONLY I_child[0] (never I_sk!),
             and reject cross-key / master-key / msg-tamper forgeries!

  2. `Humbert-VRF`: Compact 214 B Post-Quantum Deterministic VRF (dVRF) on H_5
       - Domain-separated deterministic commitment I_com <- SHAKE256("Humbert-VRF-Com|" || sk_seed || alpha),
       - 64-step Ferrari challenge X_com -> X_ch via SHAKE256("Humbert-VRF-Ch|" || pk || X_com || alpha),
       - Zero-fs_xor_pad HumbertSign-2D proof pi (~214 B) + 32 B VRF output
         beta = SHAKE256("Humbert-VRF-Out|" || pk || alpha || X_com || X_ch).
       - Verified on P151_C5: exact determinism (same (sk, alpha) -> bit-exact (beta, pi)),
         distinct outputs on distinct inputs, 100% stateless F_{p^2} verification, 3/3 forgery rejections.
       - (Honest security note: provides honest-prover deterministic VRF / verifiable lottery with
         214 B proofs vs 10-50 KB lattice VRFs; full malicious-prover uniqueness in non-commutative
         isogenies would require binding X_com via a SNARK or commutative class-group action.)

  3. `Humbert-Threshold (2-of-3)`: Shamir 2-of-3 Threshold Wallet over Z^8 Ideal Matrix I_sk
       - Splits the 64 integer entries of HNF(I_sk) over prime F_{Q_sh} (Q_sh = 2^256 - 189).
       - Verifies ALL 3/3 quorums ({1,2}, {1,3}, {2,3}) reconstruct bit-exact I_sk,
         and quorum {2,3} signs & verifies a standard 214 B HumbertSign-2D signature under the
         single 76 B master pk X_pk (zero wire-size overhead!).
"""
import hashlib
import json
import math
import os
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


# ============================================================================
# 1. Core Reusable HumbertSign-2D Signer (Works for ANY norm 2^{e_sk}, even e_sk > f!)
# ============================================================================
def sign_humbertsign_2d_generic(
    ctx,
    I_sk,
    e_sk,
    qres_sk,
    a_pk,
    b_pk,
    msg,
    l_ch=64,
    e_com=140,
    e_ver_candidates=(80, 82, 84, 86, 88, 92, 96),
    rng=None,
    domain_tag=b"HumbertSign-2D|",
    det_com_seed=None,
):
    """
    Sign `msg` under ANY left O_0-ideal I_sk of norm 2^{e_sk} (works for BOTH master keys e_sk=144
    AND arbitrary-depth Humbert-HD child keys e_sk=208+ > f=148!).
    If `det_com_seed` is provided (bytes), derives the commitment ideal I_com deterministically
    from `det_com_seed` (for deterministic Humbert-VRF!).
    """
    F = ctx["F"]
    surf = ctx["surf"]
    kani = ctx["kani"]
    o0_mats = ctx["o0_mats"]
    p = ctx["p"]
    nbytes_fp = ctx["nbytes_fp"]
    ph, ph_bar = ctx["ph"], ctx["ph_bar"]
    zeta_f, v2_p, delta_tw = ctx["zeta_f"], ctx["v2_p"], ctx["delta_tw"]

    if rng is None:
        rng = random.Random(20261212)

    t_s0 = time.perf_counter()
    O_pk = sk_mod.right_order_of_o0_ideal(I_sk, (1 << e_sk, 0), p)

    aborts = 0
    attempt_ctr = 0
    while True:
        attempt_ctr += 1
        # S1. Commit (random OR deterministic from det_com_seed || attempt_ctr for Humbert-VRF!)
        t_c0 = time.perf_counter()
        if det_com_seed is not None:
            seed_int = int.from_bytes(
                hashlib.shake_256(det_com_seed + attempt_ctr.to_bytes(4, "little")).digest(32), "little"
            )
            com_rng = random.Random(seed_int)
        else:
            com_rng = rng

        while True:
            I_com = e2.random_glue_2power_ideal(e_com, p, surf, com_rng)
            qres_com = k4.qlapoti_o5_solve(I_com, (1 << e_com, 0), surf.f, p, max_nu=12, max_alphas=30)
            if qres_com is not None:
                break
        w_com = surf.ideal_to_isogeny_walk(I_com, e_com)
        a_com, b_com = w_com["endpoint"]
        t_com_ms = (time.perf_counter() - t_c0) * 1000.0

        # S2. Real unmodified SHAKE256 challenge walk + twist-safe IsogenyToIdeal
        t_ch0 = time.perf_counter()
        buf = (
            domain_tag
            + hs2d.serialize_fp2_le(a_pk, nbytes_fp)
            + hs2d.serialize_fp2_le(b_pk, nbytes_fp)
            + hs2d.serialize_fp2_le(a_com, nbytes_fp)
            + hs2d.serialize_fp2_le(b_com, nbytes_fp)
            + msg
        )
        raw_c = hashlib.shake_256(buf).digest(l_ch)
        wres_ch = hs2d.forward_challenge_walk_from_com(F, a_com, b_com, raw_c, l_ch)
        assert wres_ch is not None
        a_ch, b_ch, ch_roots = wres_ch
        H_com_ch_raw, _, _ = hs151.challenge_walk_to_ideal(
            kani, o0_mats, I_com, e_com, qres_com, a_com, b_com, ch_roots
        )
        H_ch = H_com_ch_raw
        e_ch = e_com + l_ch
        while all(all((x & 1) == 0 for x in row) for row in H_ch):
            H_ch = [tuple(x >> 1 for x in row) for row in H_ch]
            e_ch -= 2
        t_i2i_ms = (time.perf_counter() - t_ch0) * 1000.0

        # S3. Single 8D LLL -> short q_resp & prime q_aux = 2^{e_ver} - q_resp
        t_lll0 = time.perf_counter()
        lat_J = sk_mod.lat_mul(sk_mod.lat_conj((I_sk, 1)), (H_ch, 1), p)
        norm_J = (1 << (e_sk + e_ch), 0)
        strip_m = 0
        while sk_mod.lat_subset(lat_J, sk_mod.lat_scale_int(2, O_pk)):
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
        t_lll_ms = (time.perf_counter() - t_lll0) * 1000.0
        if sres is None:
            aborts += 1
            continue

        q_resp = sres["q_resp"]
        q_aux = sres["q_aux"]
        gamma_2x = sres["gamma_2x"]
        den_J = sres["denom"]

        # S4. Solve O_5-Qlapoti on H_ch and H_aux_0 = I_sk * I_aux
        t_q0 = time.perf_counter()
        qres_ch = k4.qlapoti_o5_solve(H_ch, (1 << e_ch, 0), surf.f, p, max_nu=35, max_alphas=50)
        if qres_ch is None:
            aborts += 1
            continue

        aux_rng = com_rng if det_com_seed is not None else rng
        qres_aux = None
        for _ in range(15):
            lat_Iaux = p2d.make_left_ideal_of_prime_norm_in_order(O_pk, q_aux, sres["q_aux_rat"], p, aux_rng)
            lat_Haux0 = sk_mod.lat_mul((I_sk, 1), lat_Iaux, p)
            assert lat_Haux0[1] == 1
            H_aux_0 = lat_Haux0[0]
            norm_Haux0 = klpt.o5_scale(1 << e_sk, q_aux)
            qres_aux = k4.qlapoti_o5_solve(H_aux_0, norm_Haux0, surf.f, p, max_nu=25, max_alphas=45)
            if qres_aux is not None:
                break
        t_qlap_ms = (time.perf_counter() - t_q0) * 1000.0
        if qres_aux is None:
            aborts += 1
            continue
        break

    # S5. Exact zero-torsion-loss connecting elements mu_ch, mu_aux in O_0
    alpha1_sk, n_sk = qres_sk["alpha1_K"], qres_sk["n1"]
    alpha1_ch, n_ch = qres_ch["alpha1_K"], qres_ch["n1"]
    alpha1_aux, n_aux = qres_aux["alpha1_K"], qres_aux["n1"]

    num_ch = klpt.q_mul_2x(klpt.q_mul_2x(alpha1_ch, klpt.q_conj_2x(gamma_2x), p), klpt.q_conj_2x(alpha1_sk), p)
    div_ch = (1 << (e_sk + e_ch - strip_m)) * den_J
    mu_ch = klpt.q_div_o5_exact_2x(num_ch, (div_ch, 0))
    assert mu_ch is not None and klpt.x2_to_o0(mu_ch) is not None
    assert klpt.q_nrd_2x(mu_ch, p) == klpt.o5_mul(klpt.o5_mul(n_ch, n_sk), q_resp)

    num_aux = klpt.q_mul_2x(alpha1_aux, klpt.q_conj_2x(alpha1_sk), p)
    mu_aux = klpt.q_div_o5_exact_2x(num_aux, (1 << e_sk, 0))
    assert mu_aux is not None and klpt.x2_to_o0(mu_aux) is not None
    assert klpt.q_nrd_2x(mu_aux, p) == klpt.o5_mul(klpt.o5_mul(n_aux, n_sk), q_aux)

    k_bits = e_ver + 1
    mod_lift = 1 << k_bits
    inv_n_ch = p2d.o5_inv_mod_2e(n_ch, mod_lift)
    inv_n_aux = p2d.o5_inv_mod_2e(n_aux, mod_lift)
    mu_ch_scaled = klpt.q_scale_o5_2x(inv_n_ch, mu_ch)
    mu_aux_scaled = klpt.q_scale_o5_2x(inv_n_aux, mu_aux)

    sh = surf.f - k_bits
    U_pts, V_pts = [], []
    for p_idx in range(4):
        u_pt = kani.act_o0_on_basis(mu_ch_scaled, p_idx)
        v_pt = kani.act_o0_on_basis(mu_aux_scaled, p_idx)
        if sh > 0:
            u_pt = (surf.mul(1 << sh, u_pt[0]), surf.mul(1 << sh, u_pt[1]))
            v_pt = (surf.mul(1 << sh, v_pt[0]), surf.mul(1 << sh, v_pt[1]))
        U_pts.append(u_pt)
        V_pts.append(v_pt)
    for j in (1, 2, 3):
        U_pts.append((surf.add(U_pts[0][0], U_pts[j][0]), surf.add(U_pts[0][1], U_pts[j][1])))
        V_pts.append((surf.add(V_pts[0][0], V_pts[j][0]), surf.add(V_pts[0][1], V_pts[j][1])))

    kres_ch = kani.evaluate_kani_4d(n_ch, qres_ch["theta_2x"], surf.f, U_pts)
    kres_aux = kani.evaluate_kani_4d(n_aux, qres_aux["theta_2x"], surf.f, V_pts)

    bc = hs2d.build_canonical_o5_basis(F, a_ch, b_ch, e_ver, ph, ph_bar, zeta_f, v2_p, delta_tw)
    jac_c = bc["jac"]
    _, j123_ch = hs2d.clebsch_and_igusa_from_poly(F, k4.h5_sextic_coeffs(F, a_ch, b_ch))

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

    ch_sides = [(kres_ch["th_A1"], kres_ch["pts_A1"]), (kres_ch["th_A2"], kres_ch["pts_A2"])]
    aux_sides = [(kres_aux["th_A1"], kres_aux["pts_A1"]), (kres_aux["th_A2"], kres_aux["pts_A2"])]

    chosen_sig_data = None
    for th_c_k, pts_c_k in ch_sides:
        ros_ck = k4.g2_theta_to_rosenhain(F, th_c_k)
        if ros_ck is None:
            continue
        _, j123_ck = hs2d.clebsch_and_igusa_from_poly(F, k4.poly_from_rosenhain(F, *ros_ck))
        if j123_ck != j123_ch:
            continue
        Ds_c = lift_kani_7_on_h5(th_c_k, pts_c_k, jac_c)
        if Ds_c is None:
            continue
        C_cols = [hs2d.jac_4d_dlog_2pow(jac_c, bc["basis4"], Ds_c[r], k_bits) for r in range(4)]
        C_mat = [[C_cols[c][r] for c in range(4)] for r in range(4)]
        C_inv = hs2d.mat4_inv_mod_2k(C_mat, mod_lift)

        for th_a_k, pts_a_k in aux_sides:
            ros_ak = k4.g2_theta_to_rosenhain(F, th_a_k)
            if ros_ak is None:
                continue
            cl_ak, _ = hs2d.clebsch_and_igusa_from_poly(F, k4.poly_from_rosenhain(F, *ros_ak))
            for (a_aux_cand, b_aux_cand) in hs2d.invert_clebsch_to_ab_candidates(F, *cl_ak):
                ba = hs2d.build_canonical_o5_basis(F, a_aux_cand, b_aux_cand, e_ver, ph, ph_bar, zeta_f, v2_p, delta_tw)
                jac_a = ba["jac"]
                Ds_a = lift_kani_7_on_h5(th_a_k, pts_a_k, jac_a)
                if Ds_a is None:
                    continue
                A_cols = [hs2d.jac_4d_dlog_2pow(jac_a, ba["basis4"], Ds_a[r], k_bits) for r in range(4)]
                A_mat = [[A_cols[c][r] for c in range(4)] for r in range(4)]
                M4 = hs2d.mat4_mul_mod(A_mat, C_inv, mod_lift)
                try:
                    M_o5 = hs2d.extract_o5_matrix_2x2(M4, mod_lift)
                except AssertionError:
                    continue
                det = hs2d.o5_det_mod(M_o5, mod_lift)
                exp_det = hs2d.o5_mul_mod(
                    (q_aux[0] % mod_lift, q_aux[1] % mod_lift),
                    p2d.o5_inv_mod_2e(q_resp, mod_lift),
                    mod_lift,
                )
                if det == exp_det:
                    piv, u2_idx, kept_3 = hs2d.compress_o5_matrix(M_o5, e_ver)
                    chosen_sig_data = (a_aux_cand, b_aux_cand, piv, u2_idx, kept_3)
                    break
            if chosen_sig_data is not None:
                break
        if chosen_sig_data is not None:
            break

    assert chosen_sig_data is not None, "Failed to extract exact O_5-linear matrix M!"
    a_aux, b_aux, piv, u2_idx, kept_3 = chosen_sig_data
    m_packed = hs2d.pack_3_o5_entries(kept_3, k_bits)
    t_total = (time.perf_counter() - t_s0) * 1000.0
    sig_bytes = 1 + 4 * nbytes_fp + 4 * nbytes_fp + len(m_packed)
    sig = {
        "e_ver": e_ver,
        "piv": piv,
        "u2_idx": u2_idx,
        "com_a": [a_com[0], a_com[1]],
        "com_b": [b_com[0], b_com[1]],
        "aux_a": [a_aux[0], a_aux[1]],
        "aux_b": [b_aux[0], b_aux[1]],
        "M_compressed_hex": m_packed.hex(),
    }
    return sig, {
        "sig_bytes": sig_bytes,
        "e_ver": e_ver,
        "aborts": aborts,
        "a_ch": a_ch,
        "b_ch": b_ch,
        "sign_ms": round(t_total, 2),
        "com_ms": round(t_com_ms, 2),
        "i2i_ms": round(t_i2i_ms, 2),
        "lll_ms": round(t_lll_ms, 2),
        "qlap_ms": round(t_qlap_ms, 2),
    }


def verify_humbertsign_2d_with_domain(ctx, pk_a, pk_b, msg, sig, l_ch=64, domain_tag=b"HumbertSign-2D|"):
    """Stateless zero-fs_xor_pad HumbertSign-2D verifier supporting custom domain tags (Sign vs VRF)."""
    if domain_tag == b"HumbertSign-2D|":
        return hs2d.verify_humbertsign_2d(
            ctx["F"], pk_a, pk_b, msg, sig, l_ch, ctx["nbytes_fp"],
            ctx["ph"], ctx["ph_bar"], ctx["zeta_f"], ctx["v2_p"], ctx["delta_tw"],
        )
    # Temporarily wrap fiat_shamir_challenge_2d with domain_tag
    orig = hs2d.fiat_shamir_challenge_2d
    def _custom_fs(a1, b1, a2, b2, m, l, nb):
        buf = (
            domain_tag
            + hs2d.serialize_fp2_le(a1, nb)
            + hs2d.serialize_fp2_le(b1, nb)
            + hs2d.serialize_fp2_le(a2, nb)
            + hs2d.serialize_fp2_le(b2, nb)
            + m
        )
        return hashlib.shake_256(buf).digest(l)
    try:
        hs2d.fiat_shamir_challenge_2d = _custom_fs
        return hs2d.verify_humbertsign_2d(
            ctx["F"], pk_a, pk_b, msg, sig, l_ch, ctx["nbytes_fp"],
            ctx["ph"], ctx["ph_bar"], ctx["zeta_f"], ctx["v2_p"], ctx["delta_tw"],
        )
    finally:
        hs2d.fiat_shamir_challenge_2d = orig


# ============================================================================
# 2. Primitive 1: `Humbert-HD` Non-Hardened PQ BIP32 Watch-Only Wallet on H_5
# ============================================================================
def humbert_hd_derive_pub(F, pk_a, pk_b, chain_code, idx, nbytes_fp, l_der=64):
    """
    NON-HARDENED PUBLIC CHILD DERIVATION (WATCH-ONLY — ZERO SECRET KEY!):
      Input:  master xpub = (pk_a, pk_b, chain_code [32 B]), child index `idx` (u32)
      Output: (child_a, child_b, der_roots) via deterministic 64-step (128-bit) Ferrari walk!
    """
    t0 = time.perf_counter()
    buf = (
        b"Humbert-HD|"
        + hs2d.serialize_fp2_le(pk_a, nbytes_fp)
        + hs2d.serialize_fp2_le(pk_b, nbytes_fp)
        + chain_code
        + idx.to_bytes(4, "little")
    )
    raw_d = hashlib.shake_256(buf).digest(l_der)
    wres = hs2d.forward_challenge_walk_from_com(F, pk_a, pk_b, raw_d, l_der)
    assert wres is not None, "Humbert-HD public derivation walk failed!"
    ch_a, ch_b, der_roots = wres
    dt_ms = (time.perf_counter() - t0) * 1000.0
    return ch_a, ch_b, der_roots, dt_ms


def humbert_hd_derive_priv(ctx, I_sk, e_sk, qres_sk, pk_a, pk_b, chain_code, idx, l_der=64):
    """
    NON-HARDENED PRIVATE CHILD DERIVATION:
      Recovers the exact composed left O_0-ideal I_child = I_sk * I_der (norm 2^{e_child})
      via twist-safe 4D-Kani IsogenyToIdeal, plus fresh O_5-Qlapoti solution qres_child,
      and independently verifies its 4D-Kani codomain Igusa invariants match X_child!
    """
    t0 = time.perf_counter()
    F = ctx["F"]
    surf = ctx["surf"]
    kani = ctx["kani"]
    o0_mats = ctx["o0_mats"]
    p = ctx["p"]

    ch_a, ch_b, der_roots, _ = humbert_hd_derive_pub(F, pk_a, pk_b, chain_code, idx, ctx["nbytes_fp"], l_der)

    # Exact twist-safe IsogenyToIdeal across the public derivation walk!
    H_child_raw, J_der_0, _ = hs151.challenge_walk_to_ideal(
        kani, o0_mats, I_sk, e_sk, qres_sk, pk_a, pk_b, der_roots
    )
    I_child = H_child_raw
    e_child = e_sk + l_der
    backtrack_steps = 0
    while all(all((x & 1) == 0 for x in row) for row in I_child):
        I_child = [tuple(x >> 1 for x in row) for row in I_child]
        e_child -= 2
        backtrack_steps += 1

    # Algebraic self-certification of child ideal!
    assert klpt.hnf_index(I_child) == (1 << (4 * e_child))
    assert klpt.verify_is_left_o0_ideal(I_child, p)
    assert klpt.ideal_is_primitive_2(I_child)

    # Solve O_5-Qlapoti for I_child (even though e_child ~ 208 > f = 148!)
    qres_child = k4.qlapoti_o5_solve(I_child, (1 << e_child, 0), surf.f, p, max_nu=35, max_alphas=50)
    assert qres_child is not None, f"Qlapoti failed on child ideal idx={idx}!"

    # Independent geometric cross-check: run 4D-Kani directly on I_child from A_0 and verify
    # one split factor has the EXACT Igusa invariants (j_1, j_2, j_3) of DerivePub(pk, cc, idx)!
    kres_chk = kani.evaluate_kani_4d(qres_child["n1"], qres_child["theta_2x"], surf.f, [])
    _, j123_pub = hs2d.clebsch_and_igusa_from_poly(F, k4.h5_sextic_coeffs(F, ch_a, ch_b))
    ros1 = k4.g2_theta_to_rosenhain(F, kres_chk["th_A1"])
    ros2 = k4.g2_theta_to_rosenhain(F, kres_chk["th_A2"])
    _, j123_1 = hs2d.clebsch_and_igusa_from_poly(F, k4.poly_from_rosenhain(F, *ros1))
    _, j123_2 = hs2d.clebsch_and_igusa_from_poly(F, k4.poly_from_rosenhain(F, *ros2))
    assert j123_pub in (j123_1, j123_2), "DerivePriv 4D-Kani codomain Igusa != DerivePub!"

    # Also verify exact Clebsch-Gundlach inversion recovers (ch_a, ch_b) directly from I_child!
    matched_ros = ros1 if j123_1 == j123_pub else ros2
    cl_priv, _ = hs2d.clebsch_and_igusa_from_poly(F, k4.poly_from_rosenhain(F, *matched_ros))
    priv_ab_cands = hs2d.invert_clebsch_to_ab_candidates(F, *cl_priv)
    assert (ch_a, ch_b) in priv_ab_cands, "Clebsch inversion of DerivePriv did not recover DerivePub!"

    dt_ms = (time.perf_counter() - t0) * 1000.0
    return {
        "idx": idx,
        "I_child": I_child,
        "e_child": e_child,
        "backtrack_steps": backtrack_steps,
        "qres_child": qres_child,
        "pk_a": ch_a,
        "pk_b": ch_b,
        "derive_priv_ms": round(dt_ms, 2),
    }


# ============================================================================
# 3. Primitive 2: `Humbert-VRF` (Compact 214 B Post-Quantum dVRF on H_5)
# ============================================================================
def humbert_vrf_eval(ctx, sk_seed, I_sk, e_sk, qres_sk, pk_a, pk_b, alpha_bytes, l_ch=64):
    """
    Deterministic `Humbert-VRF` Evaluation:
      Returns (beta [32 B VRF output], pi [compact ~214 B zero-fs_xor_pad HumbertSign-2D proof]).
    """
    nbytes_fp = ctx["nbytes_fp"]
    det_com_seed = hashlib.shake_256(b"Humbert-VRF-Com|" + sk_seed + alpha_bytes).digest(32)
    pi, info = sign_humbertsign_2d_generic(
        ctx,
        I_sk,
        e_sk,
        qres_sk,
        pk_a,
        pk_b,
        alpha_bytes,
        l_ch=l_ch,
        domain_tag=b"Humbert-VRF-Ch|",
        det_com_seed=det_com_seed,
    )
    com_a = tuple(pi["com_a"])
    com_b = tuple(pi["com_b"])
    ch_a, ch_b = info["a_ch"], info["b_ch"]
    beta = hashlib.shake_256(
        b"Humbert-VRF-Out|"
        + hs2d.serialize_fp2_le(pk_a, nbytes_fp)
        + hs2d.serialize_fp2_le(pk_b, nbytes_fp)
        + alpha_bytes
        + hs2d.serialize_fp2_le(com_a, nbytes_fp)
        + hs2d.serialize_fp2_le(com_b, nbytes_fp)
        + hs2d.serialize_fp2_le(ch_a, nbytes_fp)
        + hs2d.serialize_fp2_le(ch_b, nbytes_fp)
    ).digest(32)
    return beta, pi, info


def humbert_vrf_verify(ctx, pk_a, pk_b, alpha_bytes, beta, pi, l_ch=64):
    """Stateless 100% F_{p^2} `Humbert-VRF` Verifier (ZERO fs_xor_pad!)."""
    ok, vmsg, vstats = verify_humbertsign_2d_with_domain(
        ctx, pk_a, pk_b, alpha_bytes, pi, l_ch=l_ch, domain_tag=b"Humbert-VRF-Ch|"
    )
    if not ok:
        return False, f"proof failed: {vmsg}", vstats
    nbytes_fp = ctx["nbytes_fp"]
    com_a = tuple(pi["com_a"])
    com_b = tuple(pi["com_b"])
    ch_a, ch_b = vstats["ch_ab"]
    beta_exp = hashlib.shake_256(
        b"Humbert-VRF-Out|"
        + hs2d.serialize_fp2_le(pk_a, nbytes_fp)
        + hs2d.serialize_fp2_le(pk_b, nbytes_fp)
        + alpha_bytes
        + hs2d.serialize_fp2_le(com_a, nbytes_fp)
        + hs2d.serialize_fp2_le(com_b, nbytes_fp)
        + hs2d.serialize_fp2_le(ch_a, nbytes_fp)
        + hs2d.serialize_fp2_le(ch_b, nbytes_fp)
    ).digest(32)
    if beta != beta_exp:
        return False, "VRF output beta mismatch", vstats
    return True, "OK", vstats


# ============================================================================
# 4. Primitive 3: `Humbert-Threshold` (2-of-3 Shamir over Z^8 Ideal Matrix I_sk)
# ============================================================================
Q_SHAMIR = (1 << 256) - 189  # Certified 256-bit prime (2^256 - 189 is prime!)


def shamir_split_ideal_2of3(I_sk, rng):
    """Split the 8x8 integer HNF matrix I_sk into 3 Shamir (t=2, n=3) shares over F_{Q_SHAMIR}."""
    flat = [x for row in I_sk for x in row]
    assert all(0 <= x < Q_SHAMIR for x in flat)
    slopes = [rng.randrange(1, Q_SHAMIR) for _ in range(64)]
    shares = {}
    for pid in (1, 2, 3):
        vals = [(flat[k] + slopes[k] * pid) % Q_SHAMIR for k in range(64)]
        shares[pid] = (pid, vals)
    return shares


def shamir_reconstruct_ideal_2of3(share_a, share_b):
    """Exact Lagrange interpolation at x=0 over F_{Q_SHAMIR} from ANY 2 of 3 shares."""
    xa, va = share_a
    xb, vb = share_b
    assert xa != xb
    lam_a = ((-xb) * pow((xa - xb) % Q_SHAMIR, -1, Q_SHAMIR)) % Q_SHAMIR
    lam_b = ((-xa) * pow((xb - xa) % Q_SHAMIR, -1, Q_SHAMIR)) % Q_SHAMIR
    flat = [(va[k] * lam_a + vb[k] * lam_b) % Q_SHAMIR for k in range(64)]
    return [tuple(flat[8 * r : 8 * (r + 1)]) for r in range(8)]


# ============================================================================
# 5. Full End-to-End Execution on 151-Bit P151_C5
# ============================================================================
def main():
    p = k4.P151_C5
    nbytes_fp = (p.bit_length() + 7) // 8  # 19 bytes -> pk = 76 B!
    v2_p = ((p + 1) & -(p + 1)).bit_length() - 1
    assert nbytes_fp == 19 and v2_p == 148

    print("=" * 94)
    print(f"TRACK O (PART O2): REAL POST-QUANTUM WEB3 / WALLET PRIMITIVES ON H_5 (P151_C5, {p.bit_length()}-bit)")
    print(f"  p = 5 * 2^148 - 1 | pk = {4*nbytes_fp} B | xpub = {4*nbytes_fp + 32} B | ZERO fs_xor_pad | 100% F_{{p^2}} Verifier")
    print("=" * 94)

    t0 = time.perf_counter()
    surf = e2.E0Surface(p)
    F = k4.patch_fp2_fast_cbrt(surf.F)
    kani = k4.Kani4DEngine(surf)
    o0_mats = hs151.precompute_o0_action_matrices(kani)
    ph, ph_bar = hs2d.canonical_phi_fp(p)
    zeta_f = hs2d.canonical_2pow_root_of_unity(F, p, v2_p)
    delta_tw = hs2d.canonical_fp2_nonsquare(F, p)
    ctx = {
        "p": p, "F": F, "surf": surf, "kani": kani, "o0_mats": o0_mats,
        "nbytes_fp": nbytes_fp, "ph": ph, "ph_bar": ph_bar,
        "zeta_f": zeta_f, "v2_p": v2_p, "delta_tw": delta_tw,
    }
    print(f"  [Setup] P151_C5 engine initialized in {(time.perf_counter()-t0)*1000:.1f} ms")

    rng = random.Random(20261212)
    e_sk = 144

    # ---- MASTER KEYGEN ----
    t_kg0 = time.perf_counter()
    while True:
        I_sk = e2.random_glue_2power_ideal(e_sk, p, surf, rng)
        qres_sk = k4.qlapoti_o5_solve(I_sk, (1 << e_sk, 0), surf.f, p, max_nu=12, max_alphas=30)
        if qres_sk is not None:
            break
    w_sk = surf.ideal_to_isogeny_walk(I_sk, e_sk)
    a_pk, b_pk = w_sk["endpoint"]
    chain_code = hashlib.shake_256(b"Humbert-HD-Master-ChainCode-2026").digest(32)
    sk_seed = hashlib.shake_256(b"Humbert-VRF-Master-Seed-2026").digest(32)
    t_kg_ms = (time.perf_counter() - t_kg0) * 1000.0
    print(f"  [Master KeyGen] DONE in {t_kg_ms:.1f} ms | I_sk norm=2^{e_sk} | pk=76 B | xpub=108 B")

    # ========================================================================
    # PRIMITIVE 1: `Humbert-HD` Non-Hardened PQ BIP32 Watch-Only Wallet
    # ========================================================================
    print("\n" + "-" * 94)
    print("PRIMITIVE 1: `Humbert-HD` (Non-Hardened Post-Quantum BIP32 Watch-Only Wallet on H_5)")
    print("-" * 94)
    children = []
    pub_pks = set()
    for idx in (0, 1, 2):
        pub_a, pub_b, _, t_pub_ms = humbert_hd_derive_pub(F, a_pk, b_pk, chain_code, idx, nbytes_fp, l_der=64)
        priv = humbert_hd_derive_priv(ctx, I_sk, e_sk, qres_sk, a_pk, b_pk, chain_code, idx, l_der=64)
        assert (pub_a, pub_b) == (priv["pk_a"], priv["pk_b"]), f"Child {idx} DerivePub != DerivePriv!"
        assert (pub_a, pub_b) != (a_pk, b_pk) and (pub_a, pub_b) not in pub_pks
        pub_pks.add((pub_a, pub_b))
        children.append(priv)
        print(f"  [Child idx={idx}] DerivePub ({t_pub_ms:5.1f} ms, 0 sk!) == pk(DerivePriv ({priv['derive_priv_ms']:6.1f} ms)) BIT-FOR-BIT! "
              f"| I_child norm=2^{priv['e_child']} (bt={priv['backtrack_steps']}) | pk_child=76 B [4D-Kani Igusa MATCH!]")

    # Sign & Verify a REAL 151-bit zero-fs_xor_pad HumbertSign-2D signature DIRECTLY under Child #0!
    c0 = children[0]
    c1 = children[1]
    hd_msg = b"Humbert-HD-WatchOnly-Child0-Tx: Send 1.0 PQ-BTC -> bc1q_humbert_child0"
    print(f"\n  [Child #0 Signing] Signing under derived child pk X_child[0] (I_child norm=2^{c0['e_child']}, NEVER touching I_sk!)...")
    sig_hd, info_hd = sign_humbertsign_2d_generic(
        ctx, c0["I_child"], c0["e_child"], c0["qres_child"], c0["pk_a"], c0["pk_b"], hd_msg, l_ch=64, rng=rng
    )
    ok_hd, msg_hd, vs_hd = verify_humbertsign_2d_with_domain(ctx, c0["pk_a"], c0["pk_b"], hd_msg, sig_hd, l_ch=64)
    assert ok_hd, f"Child #0 verification FAILED: {msg_hd}"
    print(f"  [Child #0 VERIFY] ok={ok_hd} ({msg_hd}) | sig={info_hd['sig_bytes']} B (e_ver={info_hd['e_ver']}) | "
          f"Sign={info_hd['sign_ms']:.1f} ms (Py) | Verify={vs_hd['total_ms']:.1f} ms (Py, n_vanish={vs_hd['n_vanish']})")

    # Forgery audit on Child #0 signature (reject under Master pk, Sibling Child #1 pk, and tampered tx!)
    hd_forgs = [
        ("master_pk_confusion", a_pk, b_pk, hd_msg, sig_hd),
        ("sibling_child1_pk", c1["pk_a"], c1["pk_b"], hd_msg, sig_hd),
        ("tx_amount_tamper", c0["pk_a"], c0["pk_b"], hd_msg + b"0", sig_hd),
    ]
    for fname, fa, fb, fm, fs in hd_forgs:
        fok, _, _ = verify_humbertsign_2d_with_domain(ctx, fa, fb, fm, fs, l_ch=64)
        assert not fok, f"HD Forgery {fname} ACCEPTED!"
    print(f"  [Child #0 FORGERY AUDIT] {len(hd_forgs)}/{len(hd_forgs)} cross-key & tx-tamper attacks REJECTED!")

    # ========================================================================
    # PRIMITIVE 2: `Humbert-VRF` Compact Post-Quantum dVRF on H_5
    # ========================================================================
    print("\n" + "-" * 94)
    print("PRIMITIVE 2: `Humbert-VRF` (Compact 214 B Post-Quantum Deterministic VRF on H_5)")
    print("-" * 94)
    alpha0 = b"Humbert-VRF-Beacon-Epoch#2026-Slot#0001"
    alpha1 = b"Humbert-VRF-Beacon-Epoch#2026-Slot#0002"

    beta0, pi0, vinfo0 = humbert_vrf_eval(ctx, sk_seed, I_sk, e_sk, qres_sk, a_pk, b_pk, alpha0, l_ch=64)
    beta0_rep, pi0_rep, _ = humbert_vrf_eval(ctx, sk_seed, I_sk, e_sk, qres_sk, a_pk, b_pk, alpha0, l_ch=64)
    assert beta0 == beta0_rep and pi0 == pi0_rep, "Humbert-VRF failed bit-exact determinism!"
    ok_v0, m_v0, vs_v0 = humbert_vrf_verify(ctx, a_pk, b_pk, alpha0, beta0, pi0, l_ch=64)
    assert ok_v0, f"VRF #0 verify failed: {m_v0}"
    print(f"  [VRF Slot#0001] beta={beta0.hex()[:32]}... (32 B) | pi={vinfo0['sig_bytes']} B (e_ver={vinfo0['e_ver']}) | "
          f"Determinism=BIT-EXACT | Verify=OK ({vs_v0['total_ms']:.1f} ms Py)")

    beta1, pi1, vinfo1 = humbert_vrf_eval(ctx, sk_seed, I_sk, e_sk, qres_sk, a_pk, b_pk, alpha1, l_ch=64)
    assert beta1 != beta0, "VRF collided on distinct inputs!"
    ok_v1, m_v1, vs_v1 = humbert_vrf_verify(ctx, a_pk, b_pk, alpha1, beta1, pi1, l_ch=64)
    assert ok_v1, f"VRF #1 verify failed: {m_v1}"
    print(f"  [VRF Slot#0002] beta={beta1.hex()[:32]}... (32 B) | pi={vinfo1['sig_bytes']} B (e_ver={vinfo1['e_ver']}) | "
          f"Distinct=TRUE | Verify=OK ({vs_v1['total_ms']:.1f} ms Py)")

    # VRF forgery / tampering audit (3/3 rejected!)
    bad_beta = bytes([beta0[0] ^ 1]) + beta0[1:]
    vrf_forgs = [
        ("wrong_beta_output", a_pk, b_pk, alpha0, bad_beta, pi0),
        ("wrong_alpha_input", a_pk, b_pk, alpha1, beta0, pi0),
        ("cross_domain_sig_replay", c0["pk_a"], c0["pk_b"], hd_msg, beta0, sig_hd),
    ]
    for fname, fa, fb, fal, fbe, fpi in vrf_forgs:
        fok, _, _ = humbert_vrf_verify(ctx, fa, fb, fal, fbe, fpi, l_ch=64)
        assert not fok, f"VRF Forgery {fname} ACCEPTED!"
    print(f"  [VRF FORGERY AUDIT] {len(vrf_forgs)}/{len(vrf_forgs)} output/input/domain-replay attacks REJECTED!")

    # ========================================================================
    # PRIMITIVE 3: `Humbert-Threshold` 2-of-3 Shamir Threshold Wallet on H_5
    # ========================================================================
    print("\n" + "-" * 94)
    print("PRIMITIVE 3: `Humbert-Threshold` (2-of-3 Shamir Threshold over Z^8 Ideal I_sk on H_5)")
    print("-" * 94)
    assert klpt.is_probable_prime(Q_SHAMIR)
    shares = shamir_split_ideal_2of3(I_sk, rng)
    for q_pair in ((1, 2), (1, 3), (2, 3)):
        I_rec = shamir_reconstruct_ideal_2of3(shares[q_pair[0]], shares[q_pair[1]])
        assert I_rec == I_sk, f"Quorum {q_pair} reconstruction failed!"
    print("  [2-of-3 Shamir Reconstruction] ALL 3/3 quorums ({1,2}, {1,3}, {2,3}) reconstructed I_sk BIT-EXACT!")

    # Quorum {2, 3} reconstructs I_sk and signs under the SINGLE 76 B master pk X_pk!
    I_q23 = shamir_reconstruct_ideal_2of3(shares[2], shares[3])
    qres_q23 = k4.qlapoti_o5_solve(I_q23, (1 << e_sk, 0), surf.f, p, max_nu=12, max_alphas=30)
    assert qres_q23 is not None
    th_msg = b"Humbert-2of3-Treasury-Approval: Quorum {2,3} Release 10 PQ-BTC"
    sig_th, info_th = sign_humbertsign_2d_generic(
        ctx, I_q23, e_sk, qres_q23, a_pk, b_pk, th_msg, l_ch=64, rng=rng
    )
    ok_th, msg_th, vs_th = verify_humbertsign_2d_with_domain(ctx, a_pk, b_pk, th_msg, sig_th, l_ch=64)
    assert ok_th, f"2-of-3 threshold verification failed: {msg_th}"
    print(f"  [Quorum {{2,3}} Sign & Verify] ok={ok_th} | pk=76 B (unchanged!) | sig={info_th['sig_bytes']} B (0 B threshold overhead!) | "
          f"Verify={vs_th['total_ms']:.1f} ms (Py)")

    # ========================================================================
    # SUMMARY WIRE-SIZE & LATENCY COMPARISON TABLE
    # ========================================================================
    print("\n" + "=" * 94)
    print("POST-QUANTUM WEB3 PRIMITIVES COMPARISON (128-BIT CLASSICAL / NIST-1 SCALE)")
    print("=" * 94)
    print(f"{'Primitive / Scheme':34s} | {'PK / xpub':12s} | {'Sig / Proof':12s} | {'Watch-Only HD?':15s} | {'Verify (Rust est/meas)'}")
    print("-" * 94)
    hd_sb = f"{info_hd['sig_bytes']} B"
    vrf_sb = f"{vinfo0['sig_bytes']} B + 32 B"
    th_sb = f"{info_th['sig_bytes']} B"
    print(f"{'Humbert-HD (H_5, P151_C5)':34s} | {'76 B / 108 B':12s} | {hd_sb:12s} | {'YES (~1.3 ms!)':15s} | {'~21.6 ms (Track K Rust)'}")
    print(f"{'Humbert-VRF (H_5, P151_C5)':34s} | {'76 B':12s} | {vrf_sb:12s} | {'N/A (dVRF)':15s} | {'~21.6 ms (Track K Rust)'}")
    print(f"{'Humbert-2of3 (H_5, P151_C5)':34s} | {'76 B':12s} | {th_sb:12s} | {'0 B overhead':15s} | {'~21.6 ms (Track K Rust)'}")
    print(f"{'SQIsign 2.0 (NIST-1, g=1)':34s} | {'65 B':12s} | {'148 B':12s} | {'NO (no HD/VRF)':15s} | {'~2-5 ms (C/ASM)'}")
    print(f"{'ML-DSA-44 (FIPS 204)':34s} | {'1,312 B':12s} | {'2,420 B':12s} | {'Hard (noise!)':15s} | {'~0.1 ms'}")
    print(f"{'SLH-DSA-128s (FIPS 205)':34s} | {'32 B':12s} | {'7,856 B':12s} | {'IMPOSSIBLE':15s} | {'~1-3 ms'}")
    print(f"{'Lattice-VRF (Esgin/LB-VRF lit.)':34s} | {'~1.5-4 KB':12s} | {'10-50 KB':12s} | {'NO':15s} | {'~1-5 ms'}")
    print("=" * 94)

    # Save exact JSON audit artifact
    out_json = os.path.join(os.path.dirname(os.path.abspath(__file__)), "pq_web3_h5_results.json")
    summary = {
        "prime": "P151_C5 = 5 * 2^148 - 1",
        "bits": p.bit_length(),
        "pk_bytes": 4 * nbytes_fp,
        "xpub_bytes": 4 * nbytes_fp + 32,
        "humbert_hd": {
            "children_verified": 3,
            "child_norms_e": [c["e_child"] for c in children],
            "child0_sig_bytes": info_hd["sig_bytes"],
            "child0_e_ver": info_hd["e_ver"],
            "child0_sign_py_ms": info_hd["sign_ms"],
            "child0_verify_py_ms": round(vs_hd["total_ms"], 2),
            "forgeries_rejected": f"{len(hd_forgs)}/{len(hd_forgs)}",
        },
        "humbert_vrf": {
            "slot0_beta_hex": beta0.hex(),
            "slot0_proof_bytes": vinfo0["sig_bytes"],
            "slot0_e_ver": vinfo0["e_ver"],
            "slot1_beta_hex": beta1.hex(),
            "slot1_proof_bytes": vinfo1["sig_bytes"],
            "slot1_e_ver": vinfo1["e_ver"],
            "deterministic_bit_exact": True,
            "forgeries_rejected": f"{len(vrf_forgs)}/{len(vrf_forgs)}",
        },
        "humbert_threshold_2of3": {
            "quorums_verified": ["{1,2}", "{1,3}", "{2,3}"],
            "quorum23_sig_bytes": info_th["sig_bytes"],
            "quorum23_e_ver": info_th["e_ver"],
            "quorum23_verify_py_ms": round(vs_th["total_ms"], 2),
        },
    }
    with open(out_json, "w") as fh:
        json.dump(summary, fh, indent=2)
    print(f"Saved complete audit results to {out_json}")


if __name__ == "__main__":
    main()
