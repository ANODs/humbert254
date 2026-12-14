#!/usr/bin/env python3
"""
analyze_10k_v4_sigs.py
Track Z18 — Ruthless 5-Prong Statistical, ML & Lattice Cryptanalysis Suite
for Compiled Rust `HumbertSign-2D v4` (`P208_C3`, ZK-NIST-64, 215-byte wire).

Evaluates:
  - Dataset A: 10,000 real v4 signatures under SK_1 (seed = 0x11..11)
  - Dataset B:  2,000 real v4 signatures under SK_2 (seed = 0x22..22)
  - Dataset C1: 1,000 real v3 (plain LLL) signatures under SK_1
  - Dataset C2: 1,000 real v3 (plain LLL) signatures under SK_2
  - Dataset D:  1,000 real O_0 extreme cusp responses (both v3 & v4) on C1 challenges

5-Prong Audit:
  Test 1: White-box response distribution vs Track Z1 ideal + v3 positive control + NU_RATIO_CAP=0.85 audit
  Test 2: Black-box 215-byte wire uniformity (all 1,720 bits, hdr, piv, M mod 2^k, M high-bits, A_aux)
  Test 3: Cross-key distinguisher (SK_1 vs SK_2 from public signatures ONLY, stripped of pk)
  Test 4: Nguyen-Regev parallelepiped covariance & 4th-moment Whitened-ICA lattice attack
          (both white-box 8D gamma_ortho and public decoded 8D M, vs v3 positive control & SK_1 true bases)
  Test 5: Single-step E_COM = 202 commitment mixing & correlation audit
"""
import argparse
import json
import math
import os
import time
import numpy as np
from scipy import optimize, stats

# ============================================================================
# 1. Exact Binary Layout Matching Rust `serialize_record_824` & `serialize_cusp_224`
# ============================================================================
RECORD_DTYPE = np.dtype([
    ("sig_idx", "<u4"),
    ("wire_len", "<u2"),
    ("e_ver", "<u2"),
    ("e_ch", "<u2"),
    ("hdr", "u1"),
    ("piv", "u1"),
    ("ch_factor", "u1"),
    ("orient_idx", "u1"),
    ("dual_step0_is4", "u1"),
    ("strip_m", "u1"),
    ("sign_restarts", "u1"),
    ("verify_ok", "u1"),
    ("q_resp_a_mod16", "u1"),
    ("q_resp_b_mod16", "u1"),
    ("com_tries", "<u4"),
    ("aux_tries", "<u4"),
    ("gpv_tries", "<u4"),
    ("com_rej_cap", "<u4"),
    ("com_rej_qlap", "<u4"),
    ("aux_rej_cap", "<u4"),
    ("aux_rej_qlap", "<u4"),
    ("nu_ratio_com", "<f8"),
    ("nu_ratio_com_raw_first", "<f8"),
    ("nu_ratio_aux", "<f8"),
    ("nu_ratio_aux_raw_first", "<f8"),
    ("nu_ratio_ch", "<f8"),
    ("q_resp_tr_over_sqrtp", "<f8"),
    ("q_resp_tr_bits", "<f8"),
    ("q_resp_norm_over_p", "<f8"),
    ("q_resp_norm_bits", "<f8"),
    ("q_resp_wedge_u", "<f8"),
    ("max_bstar_sq_over_sqrtp", "<f8"),
    ("total_ms", "<f8"),
    ("gamma_ortho_8d", "<f8", (8,)),
    ("gamma_z_8d", "<i8", (8,)),
    ("m_decompressed_lo64", "<u8", (8,)),
    ("m_decompressed_norm_f64", "<f8", (8,)),
    ("wire_padded", "u1", (216,)),
    ("com_ab_bytes", "u1", (104,)),
    ("ch_ab_bytes", "u1", (104,)),
])
assert RECORD_DTYPE.itemsize == 824, f"Unexpected itemsize {RECORD_DTYPE.itemsize}"

CUSP_DTYPE = np.dtype([
    ("idx", "<u4"),
    ("v3_ok", "u1"),
    ("v4_ok", "u1"),
    ("v3_e_ver", "<u2"),
    ("v4_gpv_tries", "<u4"),
    ("pad", "<u4"),
    ("v3_tr_over_sqrtp", "<f8"),
    ("v3_tr_bits", "<f8"),
    ("v3_norm_over_p", "<f8"),
    ("v3_norm_bits", "<f8"),
    ("v3_wedge_u", "<f8"),
    ("v4_tr_over_sqrtp", "<f8"),
    ("v4_tr_bits", "<f8"),
    ("v4_norm_over_p", "<f8"),
    ("v4_norm_bits", "<f8"),
    ("v4_wedge_u", "<f8"),
    ("v3_gamma_ortho_8d", "<f8", (8,)),
    ("v4_gamma_ortho_8d", "<f8", (8,)),
])
assert CUSP_DTYPE.itemsize == 224, f"Unexpected cusp itemsize {CUSP_DTYPE.itemsize}"

P208_INT = 3 * (1 << 206) - 1
EPS_O5 = (3.0 + math.sqrt(5.0)) * 0.5  # (1+phi)^2 = 2.618033988749895
WEDGE_LO = 1.0 / (1.0 + EPS_O5)        # 0.276393202250021
WEDGE_HI = EPS_O5 / (1.0 + EPS_O5)     # 0.723606797749979


def fp208_bytes_to_unit_floats(buf104: np.ndarray) -> np.ndarray:
    """Decode (N, 104) bytes representing 4 little-endian 26-byte Fp208 coords into (N, 4) floats in [0, 1)."""
    n = buf104.shape[0]
    out = np.empty((n, 4), dtype=np.float64)
    # Top 8 bytes of each 26-byte little-endian integer are bytes [18..26];
    # p = 3 * 2^206 - 1, so top 64 bits (shifted down by 144 bits) is 3 * 2^62 = 0xc000000000000000.
    p_top64 = float(3 << 62)
    for j in range(4):
        sl = buf104[:, j * 26 + 18 : j * 26 + 26]
        top_u64 = np.ascontiguousarray(sl).view("<u8").ravel()
        out[:, j] = top_u64.astype(np.float64) / p_top64
    return out


def welch_and_ks(x: np.ndarray, y: np.ndarray) -> dict:
    t_res = stats.ttest_ind(x, y, equal_var=False)
    ks_res = stats.ks_2samp(x, y)
    return {
        "n_x": int(len(x)),
        "n_y": int(len(y)),
        "mean_x": float(np.mean(x)),
        "std_x": float(np.std(x, ddof=1)),
        "mean_y": float(np.mean(y)),
        "std_y": float(np.std(y, ddof=1)),
        "welch_t": float(t_res.statistic),
        "welch_p": float(t_res.pvalue),
        "ks_D": float(ks_res.statistic),
        "ks_p": float(ks_res.pvalue),
    }


def truncated_chi2_8_cdf(x: np.ndarray, lo: float = 2.5, hi: float = 12.0) -> np.ndarray:
    f_lo = stats.chi2.cdf(lo, df=8)
    f_hi = stats.chi2.cdf(hi, df=8)
    return np.clip((stats.chi2.cdf(x, df=8) - f_lo) / (f_hi - f_lo), 0.0, 1.0)


def truncated_beta22_cdf(x: np.ndarray, lo: float = WEDGE_LO, hi: float = WEDGE_HI) -> np.ndarray:
    f_lo = stats.beta.cdf(lo, 2, 2)
    f_hi = stats.beta.cdf(hi, 2, 2)
    return np.clip((stats.beta.cdf(x, 2, 2) - f_lo) / (f_hi - f_lo), 0.0, 1.0)


def exact_tv_histogram(x: np.ndarray, y: np.ndarray, n_bins: int = 50) -> float:
    lo = min(float(np.min(x)), float(np.min(y)))
    hi = max(float(np.max(x)), float(np.max(y)))
    edges = np.linspace(lo, hi + 1e-12, n_bins + 1)
    hx, _ = np.histogram(x, bins=edges)
    hy, _ = np.histogram(y, bins=edges)
    px = hx / len(x)
    py = hy / len(y)
    return float(0.5 * np.sum(np.abs(px - py)))


# ============================================================================
# TEST 1: White-Box Response Distribution vs Track Z1 Ideal & Positive Controls
# ============================================================================
def run_test1(a, b, c1, c2, d, meta):
    s_over_p14 = float(meta["s_over_p14"])
    s2_over_sqrtp = s_over_p14 ** 2

    # Theoretical truncated chi2_8 mean and std on [2.5, 12.0]
    grid = np.linspace(2.5, 12.0, 200001)
    pdf_c = stats.chi2.pdf(grid, df=8)
    z_c = np.trapezoid(pdf_c, grid)
    theo_chi2_mean = float(np.trapezoid(grid * pdf_c, grid) / z_c)
    theo_chi2_std = float(math.sqrt(np.trapezoid(((grid - theo_chi2_mean) ** 2) * pdf_c, grid) / z_c))

    # Also theoretical prime-tilted chi2_8 (weighting by 1 / ln(N(2^125 - q)))
    # Approximate N(2^125 - q) ~ 2^250 - 2^125 * Tr(q) + 0.23 * Tr(q)^2
    p208_sqrt = math.sqrt(float(P208_INT))
    pow2_125 = float(1 << 125)
    tr_grid = grid * s2_over_sqrtp * p208_sqrt
    n_aux_approx = np.maximum(pow2_125 ** 2 - pow2_125 * tr_grid + 0.22 * (tr_grid ** 2), 2.0)
    pdf_tilted = pdf_c / np.log(n_aux_approx)
    z_t = np.trapezoid(pdf_tilted, grid)
    theo_tilted_mean = float(np.trapezoid(grid * pdf_tilted, grid) / z_t)
    theo_tilted_std = float(math.sqrt(np.trapezoid(((grid - theo_tilted_mean) ** 2) * pdf_tilted, grid) / z_t))
    cdf_tilted_vals = np.cumsum(0.5 * (pdf_tilted[:-1] + pdf_tilted[1:]) * np.diff(grid)) / z_t
    cdf_tilted_vals = np.concatenate([[0.0], cdf_tilted_vals])

    def tilted_cdf(vals):
        return np.interp(vals, grid, cdf_tilted_vals, left=0.0, right=1.0)

    a_tr_s2 = a["q_resp_tr_over_sqrtp"] / s2_over_sqrtp
    b_tr_s2 = b["q_resp_tr_over_sqrtp"] / s2_over_sqrtp
    d_v4_mask = d["v4_ok"] == 1
    d_v3_mask = d["v3_ok"] == 1
    d_v4_tr_s2 = d["v4_tr_over_sqrtp"][d_v4_mask] / s2_over_sqrtp

    ks_a_raw = stats.kstest(a_tr_s2, truncated_chi2_8_cdf)
    ks_b_raw = stats.kstest(b_tr_s2, truncated_chi2_8_cdf)
    ks_a_tilted = stats.kstest(a_tr_s2, tilted_cdf)
    ks_b_tilted = stats.kstest(b_tr_s2, tilted_cdf)
    ks_a_wedge = stats.kstest(a["q_resp_wedge_u"], truncated_beta22_cdf)
    ks_b_wedge = stats.kstest(b["q_resp_wedge_u"], truncated_beta22_cdf)

    # 8D coordinate-wise SK_1 vs SK_2
    coord_tests = []
    for k in range(8):
        xk = a["gamma_ortho_8d"][:, k] / s_over_p14
        yk = b["gamma_ortho_8d"][:, k] / s_over_p14
        res = welch_and_ks(xk, yk)
        res["coord"] = k
        coord_tests.append(res)

    # NU_RATIO_CAP = 0.85 ruthless audit
    com_tot_trials = int(np.sum(a["com_tries"]))
    com_rej_cap = int(np.sum(a["com_rej_cap"]))
    com_rej_qlap = int(np.sum(a["com_rej_qlap"]))
    aux_tot_trials = int(np.sum(a["aux_tries"]))
    aux_rej_cap = int(np.sum(a["aux_rej_cap"]))
    aux_rej_qlap = int(np.sum(a["aux_rej_qlap"]))

    # Below-0.85 conditional check: does Brahmagupta Qlapoti ALSO skew nu_ratio below 0.85?
    com_raw_le85 = a["nu_ratio_com_raw_first"][a["nu_ratio_com_raw_first"] <= 0.85]
    aux_raw_le85 = a["nu_ratio_aux_raw_first"][a["nu_ratio_aux_raw_first"] <= 0.85]

    return {
        "v4_tr_s2_theory": {
            "trunc_chi2_8_mean": theo_chi2_mean,
            "trunc_chi2_8_std": theo_chi2_std,
            "prime_tilted_mean": theo_tilted_mean,
            "prime_tilted_std": theo_tilted_std,
            "prime_tilt_delta_mean": theo_tilted_mean - theo_chi2_mean,
        },
        "v4_sk1_vs_ideal": {
            "tr_s2_mean": float(np.mean(a_tr_s2)),
            "tr_s2_std": float(np.std(a_tr_s2, ddof=1)),
            "tr_s2_min": float(np.min(a_tr_s2)),
            "tr_s2_max": float(np.max(a_tr_s2)),
            "tr_bits_mean": float(np.mean(a["q_resp_tr_bits"])),
            "tr_bits_std": float(np.std(a["q_resp_tr_bits"], ddof=1)),
            "norm_bits_mean": float(np.mean(a["q_resp_norm_bits"])),
            "norm_bits_std": float(np.std(a["q_resp_norm_bits"], ddof=1)),
            "ks_vs_raw_trunc_chi2_8": {"D": float(ks_a_raw.statistic), "p": float(ks_a_raw.pvalue)},
            "ks_vs_prime_tilted_chi2_8": {"D": float(ks_a_tilted.statistic), "p": float(ks_a_tilted.pvalue)},
            "ks_wedge_vs_trunc_beta22": {"D": float(ks_a_wedge.statistic), "p": float(ks_a_wedge.pvalue)},
            "gpv_tries_mean": float(np.mean(a["gpv_tries"])),
            "gpv_tries_median": float(np.median(a["gpv_tries"])),
            "gpv_tries_p95": float(np.percentile(a["gpv_tries"], 95)),
            "gpv_tries_max": int(np.max(a["gpv_tries"])),
            "max_bstar_sq_over_sqrtp_median": float(np.median(a["max_bstar_sq_over_sqrtp"])),
            "max_bstar_sq_over_sqrtp_p99": float(np.percentile(a["max_bstar_sq_over_sqrtp"], 99)),
            "max_bstar_sq_over_sqrtp_max": float(np.max(a["max_bstar_sq_over_sqrtp"])),
            "sign_restarts_total": int(np.sum(a["sign_restarts"])),
        },
        "v4_sk2_vs_ideal": {
            "tr_s2_mean": float(np.mean(b_tr_s2)),
            "tr_s2_std": float(np.std(b_tr_s2, ddof=1)),
            "ks_vs_raw_trunc_chi2_8": {"D": float(ks_b_raw.statistic), "p": float(ks_b_raw.pvalue)},
            "ks_vs_prime_tilted_chi2_8": {"D": float(ks_b_tilted.statistic), "p": float(ks_b_tilted.pvalue)},
            "ks_wedge_vs_trunc_beta22": {"D": float(ks_b_wedge.statistic), "p": float(ks_b_wedge.pvalue)},
            "gpv_tries_mean": float(np.mean(b["gpv_tries"])),
        },
        "v4_sk1_vs_sk2": {
            "Tr_q_resp": welch_and_ks(a_tr_s2, b_tr_s2),
            "Tr_q_resp_bits": welch_and_ks(a["q_resp_tr_bits"], b["q_resp_tr_bits"]),
            "N_q_resp_bits": welch_and_ks(a["q_resp_norm_bits"], b["q_resp_norm_bits"]),
            "wedge_u": welch_and_ks(a["q_resp_wedge_u"], b["q_resp_wedge_u"]),
            "gpv_tries": welch_and_ks(a["gpv_tries"].astype(float), b["gpv_tries"].astype(float)),
            "nu_ratio_com": welch_and_ks(a["nu_ratio_com"], b["nu_ratio_com"]),
            "nu_ratio_aux": welch_and_ks(a["nu_ratio_aux"], b["nu_ratio_aux"]),
            "aux_tries": welch_and_ks(a["aux_tries"].astype(float), b["aux_tries"].astype(float)),
            "gamma_8d_coords": coord_tests,
            "gamma_8d_min_ks_p": float(min(ct["ks_p"] for ct in coord_tests)),
            "gamma_8d_max_abs_t": float(max(abs(ct["welch_t"]) for ct in coord_tests)),
        },
        "positive_controls_v3_vs_v4": {
            "v3_sk1_vs_O0_cusp_Tr_bits": welch_and_ks(c1["q_resp_tr_bits"], d["v3_tr_bits"][d_v3_mask]),
            "v3_sk1_vs_O0_cusp_N_bits": welch_and_ks(c1["q_resp_norm_bits"], d["v3_norm_bits"][d_v3_mask]),
            "v3_sk1_vs_O0_cusp_Tr_raw": welch_and_ks(c1["q_resp_tr_over_sqrtp"], d["v3_tr_over_sqrtp"][d_v3_mask]),
            "v4_sk1_vs_O0_cusp_Tr_s2": welch_and_ks(a_tr_s2, d_v4_tr_s2),
            "v4_sk1_vs_O0_cusp_Tr_bits": welch_and_ks(a["q_resp_tr_bits"], d["v4_tr_bits"][d_v4_mask]),
            "v4_sk1_vs_O0_cusp_N_bits": welch_and_ks(a["q_resp_norm_bits"], d["v4_norm_bits"][d_v4_mask]),
            "v3_sk1_vs_sk2_Tr_bits": welch_and_ks(c1["q_resp_tr_bits"], c2["q_resp_tr_bits"]),
            "v3_sk1_vs_sk2_N_bits": welch_and_ks(c1["q_resp_norm_bits"], c2["q_resp_norm_bits"]),
            "v3_sk1_e_ver_counts": {int(k): int(v) for k, v in zip(*np.unique(c1["e_ver"], return_counts=True))},
            "v3_sk2_e_ver_counts": {int(k): int(v) for k, v in zip(*np.unique(c2["e_ver"], return_counts=True))},
            "v3_cusp_e_ver_counts": {int(k): int(v) for k, v in zip(*np.unique(d["v3_e_ver"][d_v3_mask], return_counts=True))},
            "v3_cusp_ok_count": int(np.sum(d_v3_mask)),
            "v4_cusp_ok_count": int(np.sum(d_v4_mask)),
        },
        "nu_ratio_cap_085_audit": {
            "com_total_trials": com_tot_trials,
            "com_mean_tries": float(np.mean(a["com_tries"])),
            "com_rej_by_cap_085": com_rej_cap,
            "com_rej_by_cap_rate": float(com_rej_cap / com_tot_trials),
            "com_rej_by_qlap_below_085": com_rej_qlap,
            "com_rej_by_qlap_cond_rate": float(com_rej_qlap / max(1, com_tot_trials - com_rej_cap)),
            "com_raw_first_gt_085_frac": float(np.mean(a["nu_ratio_com_raw_first"] > 0.85)),
            "com_accepted_vs_raw_first": welch_and_ks(a["nu_ratio_com"], a["nu_ratio_com_raw_first"]),
            "com_accepted_vs_raw_first_TV": exact_tv_histogram(a["nu_ratio_com"], a["nu_ratio_com_raw_first"]),
            "com_accepted_vs_raw_le085_qlap_bias": welch_and_ks(a["nu_ratio_com"], com_raw_le85),
            "aux_total_trials": aux_tot_trials,
            "aux_mean_tries": float(np.mean(a["aux_tries"])),
            "aux_rej_by_cap_085": aux_rej_cap,
            "aux_rej_by_cap_rate": float(aux_rej_cap / aux_tot_trials),
            "aux_rej_by_qlap_below_085": aux_rej_qlap,
            "aux_rej_by_qlap_cond_rate": float(aux_rej_qlap / max(1, aux_tot_trials - aux_rej_cap)),
            "aux_raw_first_gt_085_frac": float(np.mean(a["nu_ratio_aux_raw_first"] > 0.85)),
            "aux_accepted_vs_raw_first": welch_and_ks(a["nu_ratio_aux"], a["nu_ratio_aux_raw_first"]),
            "aux_accepted_vs_raw_first_TV": exact_tv_histogram(a["nu_ratio_aux"], a["nu_ratio_aux_raw_first"]),
            "aux_accepted_vs_raw_le085_qlap_bias": welch_and_ks(a["nu_ratio_aux"], aux_raw_le85),
            "aux_accepted_max": float(np.max(a["nu_ratio_aux"])),
            "aux_raw_first_p95": float(np.percentile(a["nu_ratio_aux_raw_first"], 95)),
            "aux_raw_first_max": float(np.max(a["nu_ratio_aux_raw_first"])),
        },
    }


# ============================================================================
# TEST 2: Black-Box Public Wire Uniformity (215 B, 1,720 bits, hdr, M, A_aux)
# ============================================================================
def run_test2(a, b):
    n = len(a)
    wires_a = a["wire_padded"][:, :215]
    wires_b = b["wire_padded"][:, :215]

    # 1. e_ver strictly constant 125
    e_ver_a = {int(k): int(v) for k, v in zip(*np.unique(a["e_ver"], return_counts=True))}
    e_ver_b = {int(k): int(v) for k, v in zip(*np.unique(b["e_ver"], return_counts=True))}

    # 2. Header fields
    piv_counts = np.bincount(a["piv"], minlength=4)
    # Exact SL_2(F_4) first-unit pivot distribution: [80%, 20%, 0%, 0%]
    chi2_piv_sl2 = stats.chisquare(piv_counts[:2], f_exp=[0.8 * n, 0.2 * n])
    chi2_piv_unif4 = stats.chisquare(piv_counts, f_exp=[0.25 * n] * 4)

    chf_cnt = int(np.sum(a["ch_factor"] == 1))
    ori_cnt = int(np.sum(a["orient_idx"] == 1))
    ds4_cnt = int(np.sum(a["dual_step0_is4"] == 1))
    p_chf = float(stats.binomtest(chf_cnt, n, 0.5).pvalue)
    p_ori = float(stats.binomtest(ori_cnt, n, 0.5).pvalue)
    p_ds4 = float(stats.binomtest(ds4_cnt, n, 0.2).pvalue)

    # SK_1 vs SK_2 header contingency
    hdr_vals_a = np.bincount(a["hdr"], minlength=32)
    hdr_vals_b = np.bincount(b["hdr"], minlength=32)
    nz_hdr = (hdr_vals_a + hdr_vals_b) > 0
    chi2_hdr_cross = stats.chi2_contingency(np.vstack([hdr_vals_a[nz_hdr], hdr_vals_b[nz_hdr]]))

    # 3. All 1,720 wire bit positions (bitorder='little': bit b of byte i is (byte >> b) & 1)
    bits_a = np.unpackbits(wires_a, axis=1, bitorder="little")  # (N, 1720)
    p_obs = np.mean(bits_a, axis=0)

    # Build exact theoretical expected probability for every single bit position 0..1719
    p_exp = np.full(1720, 0.5, dtype=np.float64)
    constrained_mask = np.zeros(1720, dtype=bool)
    constrained_notes = {}

    # Byte 0: hdr (bits 0..7)
    # bit 0 = dual_step0_is4 (0.2), bit 1 = orient_idx (0.5), bit 2 = ch_factor (0.5),
    # bit 3 = piv bit0 (0.2), bit 4 = piv bit1 (0.0), bits 5,6,7 = e_off (0.0)
    hdr_exp = [0.2, 0.5, 0.5, 0.2, 0.0, 0.0, 0.0, 0.0]
    for bit_i, pe in enumerate(hdr_exp):
        p_exp[bit_i] = pe
        if bit_i in (0, 3, 4, 5, 6, 7):
            constrained_mask[bit_i] = True
            constrained_notes[bit_i] = f"hdr_bit{bit_i} (exp={pe})"

    # Bytes 26, 52, 78, 104: MSB byte of each 26-byte Fp208 coord in A_aux (p = 3*2^206 - 1 => byte in 0..191)
    for msb_byte in (26, 52, 78, 104):
        for bit_i in (6, 7):
            gbit = msb_byte * 8 + bit_i
            p_exp[gbit] = 1.0 / 3.0
            constrained_mask[gbit] = True
            constrained_notes[gbit] = f"A_aux_msb_byte{msb_byte}_bit{bit_i} (Fp208 exp=1/3)"

    # M_compressed (bytes 105..198):
    # - Unused padding bits: byte 198 bits 6, 7 == 0 strictly
    for bit_i in (6, 7):
        gbit = 198 * 8 + bit_i
        p_exp[gbit] = 0.0
        constrained_mask[gbit] = True
        constrained_notes[gbit] = f"M_pad_byte198_bit{bit_i} (exp=0)"
    # - SL_2(F_4) first-unit pivot mod-2 constraints on kept[0] and kept[1] LSBs:
    #   bit offsets in m_compressed: 0, 125, 250, 375 => global wire bits 840, 965, 1090, 1215
    for m_off in (0, 125, 250, 375):
        gbit = 105 * 8 + m_off
        p_exp[gbit] = 8.0 / 15.0
        constrained_mask[gbit] = True
        constrained_notes[gbit] = f"M_SL2F4_pivot_lsb_mbit{m_off} (exp=8/15)"

    # dual_ch[0] (byte 199) bits 0, 1: dual_step0_is4 forces 00 w.p. 1/5 => P(bit=1) = 4/5 * 1/2 = 0.40
    for bit_i in (0, 1):
        gbit = 199 * 8 + bit_i
        p_exp[gbit] = 0.40
        constrained_mask[gbit] = True
        constrained_notes[gbit] = f"dual_ch0_bit{bit_i} (5-reg T2 exp=0.40)"

    # Raw z vs 0.5 for ALL 1,720 bits
    z_vs_half = (p_obs - 0.5) / math.sqrt(0.25 / n)
    # Exact z vs theoretical p_exp for all bits where 0 < p_exp < 1
    z_vs_theo = np.zeros(1720, dtype=np.float64)
    for b_idx in range(1720):
        pe = p_exp[b_idx]
        if 0.0 < pe < 1.0:
            z_vs_theo[b_idx] = (p_obs[b_idx] - pe) / math.sqrt(pe * (1.0 - pe) / n)
        else:
            z_vs_theo[b_idx] = 0.0 if p_obs[b_idx] == pe else 999.0

    unconstrained_idx = np.where(~constrained_mask)[0]
    z_uncon = z_vs_half[unconstrained_idx]
    max_uncon_pos = int(unconstrained_idx[int(np.argmax(np.abs(z_uncon)))])
    max_uncon_z = float(np.max(np.abs(z_uncon)))
    bonf_p_uncon = float(min(1.0, 2.0 * len(unconstrained_idx) * stats.norm.sf(max_uncon_z)))
    ks_z_uncon = stats.kstest(z_uncon, "norm")

    # Check ALL 1,720 bits against exact theoretical model
    active_theo_idx = np.where((p_exp > 0.0) & (p_exp < 1.0))[0]
    z_theo_active = z_vs_theo[active_theo_idx]
    max_theo_pos = int(active_theo_idx[int(np.argmax(np.abs(z_theo_active)))])
    max_theo_z = float(np.max(np.abs(z_theo_active)))
    bonf_p_theo = float(min(1.0, 2.0 * len(active_theo_idx) * stats.norm.sf(max_theo_z)))
    zero_bits_exact_ok = bool(np.all(p_obs[p_exp == 0.0] == 0.0))

    # Top 10 raw |z vs 0.5| outliers across all 1,720 bits (for complete transparency!)
    top10_raw_idx = np.argsort(np.abs(z_vs_half))[::-1][:15]
    top15_raw = [
        {
            "bit_pos": int(idx),
            "byte_pos": int(idx // 8),
            "bit_in_byte": int(idx % 8),
            "p_obs": float(p_obs[idx]),
            "p_exp": float(p_exp[idx]),
            "z_vs_0.5": float(z_vs_half[idx]),
            "z_vs_theo": float(z_vs_theo[idx]),
            "note": constrained_notes.get(int(idx), "unconstrained"),
        }
        for idx in top10_raw_idx
    ]

    # Top 10 unconstrained outliers
    top10_uncon_local = np.argsort(np.abs(z_uncon))[::-1][:10]
    top10_uncon = [
        {
            "bit_pos": int(unconstrained_idx[j]),
            "byte_pos": int(unconstrained_idx[j] // 8),
            "bit_in_byte": int(unconstrained_idx[j] % 8),
            "p_obs": float(p_obs[unconstrained_idx[j]]),
            "z_vs_0.5": float(z_uncon[j]),
        }
        for j in top10_uncon_local
    ]

    # 4. Decompressed M modular residues mod 2^k (k = 1, 2, 4, 8) and high-bit distribution
    m_lo = a["m_decompressed_lo64"]  # (N, 8)
    m_hi = a["m_decompressed_norm_f64"]  # (N, 8)
    # Exact SL_2(F_4) 60-state chi-squared test on M mod 2
    m_mod2_code = np.zeros(n, dtype=np.int64)
    for col in range(8):
        m_mod2_code |= ((m_lo[:, col] & 1).astype(np.int64) << col)
    uniq_m2, cnt_m2 = np.unique(m_mod2_code, return_counts=True)
    chi2_sl2_f4 = stats.chisquare(cnt_m2, f_exp=[n / 60.0] * len(cnt_m2)) if len(uniq_m2) == 60 else None

    # Upper bits mod 2^(k-1) on (entry >> 1) for k = 2, 4, 8 (strictly uniform independent of SL_2(F_4)!)
    m_mod_tests = {}
    for k in (1, 2, 4, 8):
        mask = (1 << k) - 1
        pvals_raw = []
        pvals_shifted = []
        for col in range(8):
            cnts = np.bincount((m_lo[:, col] & mask).astype(np.int64), minlength=1 << k)
            pvals_raw.append(float(stats.chisquare(cnts).pvalue))
            if k >= 2:
                sh_mask = (1 << (k - 1)) - 1
                scnts = np.bincount(((m_lo[:, col] >> 1) & sh_mask).astype(np.int64), minlength=1 << (k - 1))
                pvals_shifted.append(float(stats.chisquare(scnts).pvalue))
        m_mod_tests[f"mod_{1 << k}"] = {
            "raw_8entry_pvals": pvals_raw,
            "raw_min_p": float(min(pvals_raw)),
            "bits_1_to_k_minus_1_pvals": pvals_shifted,
            "bits_1_to_k_minus_1_min_p": float(min(pvals_shifted)) if pvals_shifted else None,
        }

    # High-bit distribution of M (all 8 decoded entries in [0, 1))
    m_hi_ks = []
    for col in range(8):
        ks_r = stats.kstest(m_hi[:, col], "uniform")
        m_hi_ks.append({"entry": col, "D": float(ks_r.statistic), "p": float(ks_r.pvalue)})

    # 5. A_aux Kummer/theta coordinate uniformity in F_{p^2}
    a_aux_floats = fp208_bytes_to_unit_floats(wires_a[:, 1:105])
    a_aux_ks = []
    for j, cname in enumerate(["auxp_a.c0", "auxp_a.c1", "auxp_b.c0", "auxp_b.c1"]):
        ks_r = stats.kstest(a_aux_floats[:, j], "uniform")
        a_aux_ks.append({
            "coord": cname,
            "mean": float(np.mean(a_aux_floats[:, j])),
            "std": float(np.std(a_aux_floats[:, j], ddof=1)),
            "ks_D": float(ks_r.statistic),
            "ks_p": float(ks_r.pvalue),
        })
    a_aux_corr = np.corrcoef(a_aux_floats, rowvar=False)
    off_diag_aux = a_aux_corr[~np.eye(4, dtype=bool)]

    return {
        "e_ver_v4_sk1_counts": e_ver_a,
        "e_ver_v4_sk2_counts": e_ver_b,
        "header_audit": {
            "u2_idx_present": False,
            "u2_idx_note": "Eliminated in v4 canonical non-malleable M compression (0 bits on wire).",
            "piv_counts": [int(x) for x in piv_counts],
            "piv_fracs": [float(x / n) for x in piv_counts],
            "piv_chi2_vs_SL2F4_80_20": {"stat": float(chi2_piv_sl2.statistic), "p": float(chi2_piv_sl2.pvalue)},
            "piv_chi2_vs_naive_uniform4": {"stat": float(chi2_piv_unif4.statistic), "p": float(chi2_piv_unif4.pvalue)},
            "ch_factor_ones": chf_cnt,
            "ch_factor_frac": float(chf_cnt / n),
            "ch_factor_binom_p_vs_0.5": p_chf,
            "orient_idx_ones": ori_cnt,
            "orient_idx_frac": float(ori_cnt / n),
            "orient_idx_binom_p_vs_0.5": p_ori,
            "dual_step0_is4_ones": ds4_cnt,
            "dual_step0_is4_frac": float(ds4_cnt / n),
            "dual_step0_is4_binom_p_vs_0.2": p_ds4,
            "hdr_sk1_vs_sk2_chi2": {"stat": float(chi2_hdr_cross.statistic), "p": float(chi2_hdr_cross.pvalue), "dof": int(chi2_hdr_cross.dof)},
        },
        "bit_bias_1720_bits": {
            "total_bits": 1720,
            "n_constrained_structural_bits": int(np.sum(constrained_mask)),
            "n_unconstrained_bits": int(len(unconstrained_idx)),
            "strict_zero_bits_all_zero": zero_bits_exact_ok,
            "unconstrained_max_abs_z": max_uncon_z,
            "unconstrained_max_z_bit_pos": max_uncon_pos,
            "unconstrained_bonferroni_p": bonf_p_uncon,
            "unconstrained_z_ks_vs_N01": {"D": float(ks_z_uncon.statistic), "p": float(ks_z_uncon.pvalue)},
            "all_active_vs_exact_theory_max_abs_z": max_theo_z,
            "all_active_vs_exact_theory_max_bit_pos": max_theo_pos,
            "all_active_vs_exact_theory_bonferroni_p": bonf_p_theo,
            "top15_raw_vs_0.5_outliers": top15_raw,
            "top10_unconstrained_outliers": top10_uncon,
        },
        "m_decompressed_uniformity": {
            "sl2_f4_distinct_states_seen": int(len(uniq_m2)),
            "sl2_f4_60state_chi2": (
                {"stat": float(chi2_sl2_f4.statistic), "p": float(chi2_sl2_f4.pvalue)}
                if chi2_sl2_f4 is not None else None
            ),
            "modular_residues": m_mod_tests,
            "high_bits_ks_vs_unif01": m_hi_ks,
            "high_bits_min_p": float(min(r["p"] for r in m_hi_ks)),
        },
        "a_aux_fp2_uniformity": {
            "coord_ks_vs_unif01": a_aux_ks,
            "max_abs_pairwise_corr": float(np.max(np.abs(off_diag_aux))),
        },
    }


# ============================================================================
# TEST 3: Cross-Key Distinguisher (SK_1 vs SK_2 from Public Sigs ONLY, No pk)
# ============================================================================
def fit_logreg_l2(X_tr: np.ndarray, y_tr: np.ndarray, C: float = 0.1) -> tuple[np.ndarray, float]:
    n, d = X_tr.shape
    lam = 1.0 / (C * n)

    def loss_and_grad(w_b):
        w = w_b[:-1]
        b = w_b[-1]
        z = np.clip(X_tr @ w + b, -30.0, 30.0)
        # log(1 + exp(z)) - y*z
        loss = np.mean(np.logaddexp(0.0, z) - y_tr * z) + 0.5 * lam * np.dot(w, w)
        p = 1.0 / (1.0 + np.exp(-z))
        diff = (p - y_tr) / n
        gw = X_tr.T @ diff + lam * w
        gb = float(np.sum(diff))
        return loss, np.append(gw, gb)

    res = optimize.minimize(
        loss_and_grad,
        np.zeros(d + 1, dtype=np.float64),
        method="L-BFGS-B",
        jac=True,
        options={"maxiter": 200},
    )
    return res.x[:-1], float(res.x[-1])


def eval_cv_distinguisher(X: np.ndarray, y: np.ndarray, n_folds: int = 5, seed: int = 42) -> dict:
    rng = np.random.default_rng(seed)
    idx0 = np.where(y == 0)[0]
    idx1 = np.where(y == 1)[0]
    rng.shuffle(idx0)
    rng.shuffle(idx1)
    folds0 = np.array_split(idx0, n_folds)
    folds1 = np.array_split(idx1, n_folds)

    n = len(y)
    oof_logreg_c01 = np.zeros(n)
    oof_logreg_c001 = np.zeros(n)
    oof_lda = np.zeros(n)
    oof_pca_lr = np.zeros(n)
    oof_quad_lr = np.zeros(n)

    for f in range(n_folds):
        te = np.concatenate([folds0[f], folds1[f]])
        tr_mask = np.ones(n, dtype=bool)
        tr_mask[te] = False
        tr = np.where(tr_mask)[0]

        Xtr_raw, ytr = X[tr], y[tr]
        Xte_raw = X[te]

        # Standardize strictly inside training fold
        mu = np.mean(Xtr_raw, axis=0)
        sd = np.std(Xtr_raw, axis=0)
        keep = sd > 1e-12
        Xtr = (Xtr_raw[:, keep] - mu[keep]) / sd[keep]
        Xte = (Xte_raw[:, keep] - mu[keep]) / sd[keep]

        # 1. L2 Logistic Regression (C = 0.1 and C = 0.01)
        w1, b1 = fit_logreg_l2(Xtr, ytr, C=0.1)
        oof_logreg_c01[te] = Xte @ w1 + b1

        w2, b2 = fit_logreg_l2(Xtr, ytr, C=0.01)
        oof_logreg_c001[te] = Xte @ w2 + b2

        # 2. Shrinkage Fisher LDA (Ledoit-Wolf-style shrinkage alpha = 0.2)
        m0 = np.mean(Xtr[ytr == 0], axis=0)
        m1 = np.mean(Xtr[ytr == 1], axis=0)
        cov0 = np.cov(Xtr[ytr == 0], rowvar=False)
        cov1 = np.cov(Xtr[ytr == 1], rowvar=False)
        sw = 0.5 * (cov0 + cov1)
        if sw.ndim == 0:
            sw = np.array([[float(sw)]])
        sw_shrunk = 0.8 * sw + 0.2 * np.diag(np.diag(sw)) + 1e-6 * np.eye(sw.shape[0])
        w_lda = np.linalg.solve(sw_shrunk, m1 - m0)
        b_lda = -0.5 * float(np.dot(w_lda, m0 + m1))
        oof_lda[te] = Xte @ w_lda + b_lda

        # 3. PCA (top k=16) + Logistic Regression
        k_pca = min(16, Xtr.shape[1])
        _, _, vt = np.linalg.svd(Xtr, full_matrices=False)
        proj = vt[:k_pca].T
        Ztr = Xtr @ proj
        Zte = Xte @ proj
        wp, bp = fit_logreg_l2(Ztr, ytr, C=0.1)
        oof_pca_lr[te] = Zte @ wp + bp

        # 4. Quadratic-feature (mean + variance) Logistic Regression on [X, X^2 - 1]
        Qtr = np.hstack([Xtr, Xtr ** 2 - 1.0])
        Qte = np.hstack([Xte, Xte ** 2 - 1.0])
        wq, bq = fit_logreg_l2(Qtr, ytr, C=0.01)
        oof_quad_lr[te] = Qte @ wq + bq

    def score_oof(scores):
        preds = (scores >= 0.0).astype(int)
        acc = float(np.mean(preds == y))
        n_corr = int(np.sum(preds == y))
        p_acc = float(stats.binomtest(n_corr, n, 0.5).pvalue)
        s0 = scores[y == 0]
        s1 = scores[y == 1]
        mw = stats.mannwhitneyu(s1, s0, alternative="two-sided")
        auc = float(mw.statistic / (len(s0) * len(s1)))
        return {
            "acc": acc,
            "acc_binom_p": p_acc,
            "auc": auc,
            "auc_mw_p": float(mw.pvalue),
        }

    # Global Hotelling T^2 on top 16 PCs
    mu_all = np.mean(X, axis=0)
    sd_all = np.std(X, axis=0)
    keep_all = sd_all > 1e-12
    Xs = (X[:, keep_all] - mu_all[keep_all]) / sd_all[keep_all]
    k_h = min(16, Xs.shape[1])
    _, _, vt_all = np.linalg.svd(Xs, full_matrices=False)
    Z = Xs @ vt_all[:k_h].T
    Z0, Z1 = Z[y == 0], Z[y == 1]
    n0, n1 = len(Z0), len(Z1)
    dm = np.mean(Z1, axis=0) - np.mean(Z0, axis=0)
    Sp = ((n0 - 1) * np.cov(Z0, rowvar=False) + (n1 - 1) * np.cov(Z1, rowvar=False)) / (n0 + n1 - 2)
    t2 = float((n0 * n1 / (n0 + n1)) * (dm @ np.linalg.solve(Sp + 1e-9 * np.eye(k_h), dm)))
    f_stat = t2 * (n0 + n1 - k_h - 1) / ((n0 + n1 - 2) * k_h)
    f_p = float(stats.f.sf(f_stat, k_h, n0 + n1 - k_h - 1))

    return {
        "n_total": int(n),
        "n_features": int(X.shape[1]),
        "logreg_C0.1": score_oof(oof_logreg_c01),
        "logreg_C0.01": score_oof(oof_logreg_c001),
        "shrinkage_LDA": score_oof(oof_lda),
        "pca16_logreg": score_oof(oof_pca_lr),
        "quadratic_logreg": score_oof(oof_quad_lr),
        "hotelling_T2_pca16": {"T2": t2, "F": float(f_stat), "p": f_p},
    }


def extract_public_features(recs, wire_len_fixed: int):
    w = recs["wire_padded"][:, :wire_len_fixed].astype(np.float64)
    a_aux_f = fp208_bytes_to_unit_floats(recs["wire_padded"][:, 1:105])
    m_f = recs["m_decompressed_norm_f64"]
    m_lo8 = (recs["m_decompressed_lo64"] & 0xFF).astype(np.float64)
    hdr_fields = np.column_stack([
        recs["piv"].astype(np.float64),
        recs["ch_factor"].astype(np.float64),
        recs["orient_idx"].astype(np.float64),
        recs["dual_step0_is4"].astype(np.float64),
    ])
    dual_start = wire_len_fixed - 16
    w_no_dual = w[:, :dual_start]
    w_m_only = w[:, 105:dual_start]
    w_aux_only = w[:, 1:105]
    return {
        "F1_public_no_dual_ch": np.hstack([w_no_dual, hdr_fields, a_aux_f, m_f, m_lo8]),
        "F2_public_full_wire": np.hstack([w, hdr_fields, a_aux_f, m_f, m_lo8]),
        "F3_decoded_compact_24d": np.hstack([hdr_fields, a_aux_f, m_f, m_lo8]),
        "F4_M_only": np.hstack([w_m_only, m_f, m_lo8]),
        "F5_A_aux_only": np.hstack([w_aux_only, a_aux_f]),
    }


def run_test3(a, b, c1, c2):
    # Held-out len(b) SK_1 (tail slice: 8000..9999 for 10k/2k) vs len(b) SK_2 (0..1999)
    nb = len(b)
    a_hold = a[-nb:]
    a_match = a[:nb]  # same messages msg_0..msg_{nb-1} as SK_2!

    fa_hold = extract_public_features(a_hold, 215)
    fa_match = extract_public_features(a_match, 215)
    fb = extract_public_features(b, 215)
    y_v4 = np.concatenate([np.zeros(len(a_hold), dtype=int), np.ones(len(b), dtype=int)])

    heldout_results = {}
    for name in fa_hold:
        X = np.vstack([fa_hold[name], fb[name]])
        heldout_results[name] = eval_cv_distinguisher(X, y_v4, n_folds=5, seed=101)

    matched_msg_F1 = eval_cv_distinguisher(
        np.vstack([fa_match["F1_public_no_dual_ch"], fb["F1_public_no_dual_ch"]]),
        y_v4, n_folds=5, seed=202,
    )
    matched_msg_F3 = eval_cv_distinguisher(
        np.vstack([fa_match["F3_decoded_compact_24d"], fb["F3_decoded_compact_24d"]]),
        y_v4, n_folds=5, seed=203,
    )

    # Exhaustive univariate KS + Welch scan across ALL 215 wire bytes (10k SK_1 vs 2k SK_2)
    wa = a["wire_padded"][:, :215].astype(np.float64)
    wb = b["wire_padded"][:, :215].astype(np.float64)
    byte_ks_p = []
    byte_t_p = []
    for pos in range(215):
        ks_r = stats.ks_2samp(wa[:, pos], wb[:, pos])
        t_r = stats.ttest_ind(wa[:, pos], wb[:, pos], equal_var=False)
        byte_ks_p.append(float(ks_r.pvalue))
        byte_t_p.append(float(t_r.pvalue))
    min_ks_pos = int(np.argmin(byte_ks_p))
    min_t_pos = int(np.argmin(byte_t_p))

    # Positive control: v3 SK_1 vs SK_2 (1,000 vs 1,000) on BOTH public decoded 24D AND white-box (Tr, N, wedge)
    y_v3 = np.concatenate([np.zeros(len(c1), dtype=int), np.ones(len(c2), dtype=int)])
    fc1 = extract_public_features(c1, 202)
    fc2 = extract_public_features(c2, 202)
    v3_pub_F3 = eval_cv_distinguisher(
        np.vstack([fc1["F3_decoded_compact_24d"], fc2["F3_decoded_compact_24d"]]),
        y_v3, n_folds=5, seed=303,
    )
    # White-box 3D (Tr, N, wedge) for v3 SK_1 vs SK_2 vs v4 SK_1 vs SK_2
    wb_v3 = np.vstack([
        np.column_stack([c1["q_resp_tr_bits"], c1["q_resp_norm_bits"], c1["q_resp_wedge_u"]]),
        np.column_stack([c2["q_resp_tr_bits"], c2["q_resp_norm_bits"], c2["q_resp_wedge_u"]]),
    ])
    wb_v4 = np.vstack([
        np.column_stack([a_hold["q_resp_tr_bits"], a_hold["q_resp_norm_bits"], a_hold["q_resp_wedge_u"]]),
        np.column_stack([b["q_resp_tr_bits"], b["q_resp_norm_bits"], b["q_resp_wedge_u"]]),
    ])
    v3_wb_dist = eval_cv_distinguisher(wb_v3, y_v3, n_folds=5, seed=404)
    v4_wb_dist = eval_cv_distinguisher(wb_v4, y_v4, n_folds=5, seed=405)

    # Clean 70/30 independent holdout split (zero CV fold anti-correlation)
    n_tr = int(0.7 * nb)
    n_te = nb - n_tr
    clean_holdout = {}
    for fname in fa_hold:
        Xtr = np.vstack([fa_hold[fname][:n_tr], fb[fname][:n_tr]])
        ytr = np.concatenate([np.zeros(n_tr), np.ones(n_tr)])
        Xte = np.vstack([fa_hold[fname][n_tr:], fb[fname][n_tr:]])
        yte = np.concatenate([np.zeros(n_te), np.ones(n_te)])
        mu, sd = Xtr.mean(0), Xtr.std(0)
        keep = sd > 1e-12
        w, bias = fit_logreg_l2((Xtr[:, keep] - mu[keep]) / sd[keep], ytr, C=0.01)
        sc = ((Xte[:, keep] - mu[keep]) / sd[keep]) @ w + bias
        preds = (sc >= 0.0).astype(int)
        acc = float(np.mean(preds == yte))
        p_acc = float(stats.binomtest(int(np.sum(preds == yte)), len(yte), 0.5).pvalue)
        mw = stats.mannwhitneyu(sc[yte == 1], sc[yte == 0], alternative="two-sided")
        clean_holdout[fname] = {
            "n_test": int(len(yte)),
            "acc": acc,
            "acc_binom_p": p_acc,
            "auc": float(mw.statistic / (n_te * n_te)),
            "auc_mw_p": float(mw.pvalue),
        }

    return {
        "v4_heldout_2k_vs_2k": heldout_results,
        "v4_clean_70_30_holdout": clean_holdout,
        "v4_matched_msg_2k_vs_2k_F1_no_dual": matched_msg_F1,
        "v4_matched_msg_2k_vs_2k_F3_compact": matched_msg_F3,
        "univariate_215_bytes_10k_vs_2k": {
            "min_ks_p": float(byte_ks_p[min_ks_pos]),
            "min_ks_byte_pos": min_ks_pos,
            "bonferroni_ks_p": float(min(1.0, 215.0 * byte_ks_p[min_ks_pos])),
            "min_welch_p": float(byte_t_p[min_t_pos]),
            "min_welch_byte_pos": min_t_pos,
            "bonferroni_welch_p": float(min(1.0, 215.0 * byte_t_p[min_t_pos])),
        },
        "v3_positive_control_sk1_vs_sk2": {
            "public_F3_compact_24d": v3_pub_F3,
            "whitebox_Tr_N_wedge_v3": v3_wb_dist,
            "whitebox_Tr_N_wedge_v4": v4_wb_dist,
        },
    }


# ============================================================================
# TEST 4: Nguyen-Regev Parallelepiped / Covariance & 4th-Moment Lattice Attack
# ============================================================================
def nguyen_regev_gradient_opt(V: np.ndarray, maximize: bool = True, n_restarts: int = 64, seed: int = 7) -> tuple[np.ndarray, np.ndarray]:
    """
    Exact Nguyen-Regev (Eurocrypt 2006) 4th-moment optimization on whitened vectors V (N, d):
      m_4(w) = E[(w . v)^4] over ||w|| = 1.
    Returns (unique extremal unit directions (k, d), their m_4 values (k,)).
    """
    rng = np.random.default_rng(seed)
    n, d = V.shape
    found_w = []
    found_val = []
    step_sign = 1.0 if maximize else -1.0

    for _ in range(n_restarts):
        w = rng.normal(size=d)
        w /= np.linalg.norm(w)
        # Fixed-point FastICA / projected gradient ascent/descent on E[(w.v)^4]
        for it in range(120):
            proj = V @ w  # (N,)
            # Exact gradient of E[(w.v)^4] is 4 * E[(w.v)^3 v]
            # FastICA fixed-point update: w_new = E[(w.v)^3 v] - 3 w (works for both max & min!)
            g = (V.T @ (proj ** 3)) / n
            if maximize:
                # For super-Gaussian or maximizing E[(w.v)^4]: ascent on sphere
                # Project gradient onto tangent space + step
                g_tan = g - np.dot(g, w) * w
                gn = np.linalg.norm(g_tan)
                if gn < 1e-8:
                    break
                w_new = w + 0.5 * g_tan
            else:
                g_tan = g - np.dot(g, w) * w
                gn = np.linalg.norm(g_tan)
                if gn < 1e-8:
                    break
                w_new = w - 0.5 * g_tan
            w_new /= np.linalg.norm(w_new)
            if abs(np.dot(w_new, w)) > 1.0 - 1e-11:
                w = w_new
                break
            w = w_new
        val = float(np.mean((V @ w) ** 4))
        # Deduplicate up to sign
        is_dup = False
        for fw in found_w:
            if abs(np.dot(w, fw)) > 0.995:
                is_dup = True
                break
        if not is_dup:
            found_w.append(w)
            found_val.append(val)

    order = np.argsort(found_val)[::-1] if maximize else np.argsort(found_val)
    return np.array([found_w[i] for i in order]), np.array([found_val[i] for i in order])


def wishart_kappa_null_pvalue(n_samples: int, dim: int, obs_kappa: float, n_mc: int = 2000, seed: int = 99) -> dict:
    rng = np.random.default_rng(seed)
    kappas = np.empty(n_mc, dtype=np.float64)
    for i in range(n_mc):
        # Sample Wishart(I_d, n) eigenvalues efficiently via Bartlett decomposition!
        A = np.zeros((dim, dim), dtype=np.float64)
        for r in range(dim):
            A[r, r] = math.sqrt(rng.chisquare(n_samples - r))
            for c in range(r):
                A[r, c] = rng.normal()
        W = A @ A.T
        ev = np.linalg.eigvalsh(W)
        kappas[i] = ev[-1] / ev[0]
    return {
        "null_median": float(np.median(kappas)),
        "null_p95": float(np.percentile(kappas, 95)),
        "null_p99": float(np.percentile(kappas, 99)),
        "empirical_p": float(np.mean(kappas >= obs_kappa)),
    }


def max_basis_alignment(dirs: np.ndarray, basis: np.ndarray) -> dict:
    """Compute max |cos(dir_i, basis_j)| and mean best alignment per basis vector."""
    if len(dirs) == 0:
        return {"max_abs_cos": 0.0, "mean_best_cos": 0.0}
    C = np.abs(dirs @ basis.T)  # (k, 8)
    best_per_basis = np.max(C, axis=0)
    return {
        "max_abs_cos": float(np.max(C)),
        "mean_best_cos_per_basis_vec": float(np.mean(best_per_basis)),
        "per_basis_best_cos": [float(x) for x in best_per_basis],
    }


def random_frame_alignment_null(n_dirs: int, basis: np.ndarray, n_mc: int = 2000, seed: int = 123) -> dict:
    rng = np.random.default_rng(seed)
    d = basis.shape[1]
    maxs = np.empty(n_mc)
    for i in range(n_mc):
        Q, _ = np.linalg.qr(rng.normal(size=(d, d)))
        D = Q[:, :min(n_dirs, d)].T
        maxs[i] = float(np.max(np.abs(D @ basis.T)))
    return {
        "null_median_max_cos": float(np.median(maxs)),
        "null_p95_max_cos": float(np.percentile(maxs, 95)),
        "null_p99_max_cos": float(np.percentile(maxs, 99)),
    }


def analyze_8d_nguyen_regev(
    X: np.ndarray,
    label: str,
    isk_basis: np.ndarray,
    osk_basis: np.ndarray,
    check_h1_h2_blocks: bool = True,
) -> dict:
    n, d = X.shape
    Xc = X - np.mean(X, axis=0, keepdims=True)
    cov = (Xc.T @ Xc) / (n - 1)
    eigvals, eigvecs = np.linalg.eigh(cov)
    # Sort descending
    eigvals = eigvals[::-1]
    eigvecs = eigvecs[:, ::-1]
    kappa = float(eigvals[0] / eigvals[-1])
    wishart_null = wishart_kappa_null_pvalue(n, d, kappa)

    # Whitened vectors V = Xc * Sigma^{-1/2}
    inv_sqrt = eigvecs @ np.diag(1.0 / np.sqrt(eigvals)) @ eigvecs.T
    V = Xc @ inv_sqrt

    # Coordinate excess kurtosis (raw 4th moment of whitened coords)
    coord_m4 = [float(np.mean(V[:, j] ** 4)) for j in range(d)]

    # Exact Nguyen-Regev 4th-moment extrema over S^7
    w_max, m4_max = nguyen_regev_gradient_opt(V, maximize=True, n_restarts=64, seed=11)
    w_min, m4_min = nguyen_regev_gradient_opt(V, maximize=False, n_restarts=64, seed=22)

    # Map whitened directions back to original orthonormal space (unit normalized)
    def unwhiten(W):
        if len(W) == 0:
            return W
        U = W @ inv_sqrt
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        return U

    u_max = unwhiten(w_max[:8])
    u_min = unwhiten(w_min[:8])

    # Alignment of PCA eigenvectors & 4th-moment extrema with true secret bases
    pca_dirs = eigvecs.T  # (8, 8)
    null_8 = random_frame_alignment_null(8, isk_basis, n_mc=2000, seed=55)

    res = {
        "label": label,
        "n": int(n),
        "eigenvalues": [float(e) for e in eigvals],
        "eigenvalue_ratios_to_mean": [float(e / np.mean(eigvals)) for e in eigvals],
        "condition_number_kappa": kappa,
        "wishart_isotropic_null": wishart_null,
        "whitened_coord_m4": coord_m4,
        "nr_max_m4_top4": [float(x) for x in m4_max[:4]],
        "nr_min_m4_top4": [float(x) for x in m4_min[:4]],
        "pca_align_I_sk": max_basis_alignment(pca_dirs, isk_basis),
        "pca_align_O_sk": max_basis_alignment(pca_dirs, osk_basis),
        "nr_max_align_I_sk": max_basis_alignment(u_max, isk_basis),
        "nr_min_align_I_sk": max_basis_alignment(u_min, isk_basis),
        "nr_max_align_O_sk": max_basis_alignment(u_max, osk_basis),
        "nr_min_align_O_sk": max_basis_alignment(u_min, osk_basis),
        "random_8d_frame_null": null_8,
    }

    if check_h1_h2_blocks:
        # Check H_1 (coords 0..4) and H_2 (coords 4..8) separately!
        # Remember: balanced wedge splits R^8 into public H_1 (+) H_2;
        # inside each 4D quaternion space H_1 and H_2, true isotropy must hold!
        cov_h1 = cov[:4, :4]
        cov_h2 = cov[4:, 4:]
        cov_12 = cov[:4, 4:]
        ev1 = np.linalg.eigvalsh(cov_h1)[::-1]
        ev2 = np.linalg.eigvalsh(cov_h2)[::-1]
        k1 = float(ev1[0] / ev1[-1])
        k2 = float(ev2[0] / ev2[-1])
        # Within-H1 and within-H2 4th moment extrema
        V1 = V[:, :4]
        V2 = V[:, 4:]
        _, m4_h1_max = nguyen_regev_gradient_opt(V1, maximize=True, n_restarts=32, seed=31)
        _, m4_h1_min = nguyen_regev_gradient_opt(V1, maximize=False, n_restarts=32, seed=32)
        _, m4_h2_max = nguyen_regev_gradient_opt(V2, maximize=True, n_restarts=32, seed=33)
        _, m4_h2_min = nguyen_regev_gradient_opt(V2, maximize=False, n_restarts=32, seed=34)

        # Energy fraction of global 8D extrema in H_1 vs H_2
        h1_frac_max = [float(np.sum(w[:4] ** 2)) for w in w_max[:4]]
        h1_frac_min = [float(np.sum(w[:4] ** 2)) for w in w_min[:4]]

        res["h1_h2_block_analysis"] = {
            "h1_kappa": k1,
            "h1_wishart_null": wishart_kappa_null_pvalue(n, 4, k1, seed=71),
            "h2_kappa": k2,
            "h2_wishart_null": wishart_kappa_null_pvalue(n, 4, k2, seed=72),
            "cross_block_frobenius_ratio": float(np.linalg.norm(cov_12) / np.linalg.norm(cov)),
            "h1_4d_m4_max": float(m4_h1_max[0]),
            "h1_4d_m4_min": float(m4_h1_min[0]),
            "h2_4d_m4_max": float(m4_h2_max[0]),
            "h2_4d_m4_min": float(m4_h2_min[0]),
            "global_8d_max_m4_h1_energy_fracs": h1_frac_max,
            "global_8d_min_m4_h1_energy_fracs": h1_frac_min,
        }
    return res


def theoretical_v4_wedge_m4() -> dict:
    """Exact theoretical 4th moment m4 along pure H_1/H_2 vs 45-deg diagonal for truncated chi2_8 + balanced wedge."""
    # R = R1 + R2 ~ trunc chi2_8 on [2.5, 12.0]; U = R1/R ~ trunc Beta(2,2) on [WEDGE_LO, WEDGE_HI]
    gR = np.linspace(2.5, 12.0, 50001)
    pR = stats.chi2.pdf(gR, df=8)
    zR = np.trapezoid(pR, gR)
    ER = np.trapezoid(gR * pR, gR) / zR
    ER2 = np.trapezoid((gR ** 2) * pR, gR) / zR

    gU = np.linspace(WEDGE_LO, WEDGE_HI, 50001)
    pU = stats.beta.pdf(gU, 2, 2)
    zU = np.trapezoid(pU, gU)
    EU2 = np.trapezoid((gU ** 2) * pU, gU) / zU
    EU1mU = np.trapezoid(gU * (1.0 - gU) * pU, gU) / zU

    # Var(x_i) = E[R] / 8
    var_x = ER / 8.0
    # E[x_1^4] = (1/8) * E[R_1^2] = (1/8) * E[R^2] * E[U^2]
    m4_pure_h1 = (1.0 / 8.0) * ER2 * EU2 / (var_x ** 2)
    # E[x_1^2 x_5^2] = (1/16) * E[R_1 R_2] = (1/16) * E[R^2] * E[U(1-U)]
    m22_cross = (1.0 / 16.0) * ER2 * EU1mU / (var_x ** 2)
    # Along diagonal a = b = 1/2: m4 = 0.25*m4_pure + 0.25*m4_pure + 6*0.25*m22_cross = 0.5*m4_pure + 1.5*m22_cross
    m4_diag = 0.5 * m4_pure_h1 + 1.5 * m22_cross
    return {
        "ER": float(ER),
        "ER2_over_ERsq": float(ER2 / (ER ** 2)),
        "EU2": float(EU2),
        "EU1mU": float(EU1mU),
        "theo_m4_pure_H1_or_H2": float(m4_pure_h1),
        "theo_m4_diagonal_H1_H2": float(m4_diag),
    }


def run_test4(a, b, c1, d, meta):
    isk1 = np.array(meta["sk1"]["i_sk_lll_unit_dirs"], dtype=np.float64)
    osk1 = np.array(meta["sk1"]["o_sk_lll_unit_dirs"], dtype=np.float64)
    isk2 = np.array(meta["sk2"]["i_sk_lll_unit_dirs"], dtype=np.float64)
    osk2 = np.array(meta["sk2"]["o_sk_lll_unit_dirs"], dtype=np.float64)
    s_over_p14 = float(meta["s_over_p14"])

    # 4A: v4 10,000 SK_1 8D quaternion response vectors gamma_ortho_8d
    nr_v4_sk1_gamma = analyze_8d_nguyen_regev(
        a["gamma_ortho_8d"] / s_over_p14, "v4_SK1_10k_gamma_ortho_8d", isk1, osk1, check_h1_h2_blocks=True
    )
    # Also SK_2 2,000 for comparison
    nr_v4_sk2_gamma = analyze_8d_nguyen_regev(
        b["gamma_ortho_8d"] / s_over_p14, "v4_SK2_2k_gamma_ortho_8d", isk2, osk2, check_h1_h2_blocks=True
    )
    # 4B: v4 10,000 SK_1 public decoded 8D M integer vectors (centered in [-0.5, 0.5))
    nr_v4_sk1_M = analyze_8d_nguyen_regev(
        a["m_decompressed_norm_f64"] - 0.5, "v4_SK1_10k_public_M_8d", isk1, osk1, check_h1_h2_blocks=False
    )
    # 4C: v3 positive control 1,000 SK_1 8D gamma_ortho_8d & public M
    nr_v3_sk1_gamma = analyze_8d_nguyen_regev(
        c1["gamma_ortho_8d"], "v3_SK1_1k_gamma_ortho_8d", isk1, osk1, check_h1_h2_blocks=True
    )
    nr_v3_sk1_M = analyze_8d_nguyen_regev(
        c1["m_decompressed_norm_f64"] - 0.5, "v3_SK1_1k_public_M_8d", isk1, osk1, check_h1_h2_blocks=False
    )
    # Also O_0 cusp v3 vs v4 8D covariance
    d_v3_mask = d["v3_ok"] == 1
    d_v4_mask = d["v4_ok"] == 1
    id8 = np.eye(8)
    nr_v3_cusp = analyze_8d_nguyen_regev(
        d["v3_gamma_ortho_8d"][d_v3_mask], "v3_O0_cusp_1k_gamma_ortho_8d", id8, id8, check_h1_h2_blocks=True
    )
    nr_v4_cusp = analyze_8d_nguyen_regev(
        d["v4_gamma_ortho_8d"][d_v4_mask] / s_over_p14, "v4_O0_cusp_1k_gamma_ortho_8d", id8, id8, check_h1_h2_blocks=True
    )

    # Also check covariance difference between SK_1 and SK_2 in v4: Box's M / Frobenius norm
    cov_a = np.cov((a["gamma_ortho_8d"] / s_over_p14), rowvar=False)
    cov_b = np.cov((b["gamma_ortho_8d"] / s_over_p14), rowvar=False)
    cov_diff_frob = float(np.linalg.norm(cov_a - cov_b) / np.linalg.norm(cov_a))

    # Finding 1 Deep Diagnostic: Split Dataset A into well-reduced (bs <= 16) vs poorly-reduced (bs > 16)
    bs_a = a["max_bstar_sq_over_sqrtp"]
    bs_b = b["max_bstar_sq_over_sqrtp"]
    m_good = bs_a <= 16.0
    m_bad = bs_a > 16.0
    X_a = a["gamma_ortho_8d"] / s_over_p14
    X_b = b["gamma_ortho_8d"] / s_over_p14
    X_ab = np.vstack([X_a, X_b])
    t_c0_all, p_c0_all = stats.ttest_rel(X_ab[:, 0] ** 2, np.mean(X_ab[:, 1:4] ** 2, axis=1))
    t_c4_all, p_c4_all = stats.ttest_rel(X_ab[:, 4] ** 2, np.mean(X_ab[:, 5:8] ** 2, axis=1))
    t_c0_good, p_c0_good = stats.ttest_rel(X_a[m_good, 0] ** 2, np.mean(X_a[m_good, 1:4] ** 2, axis=1))
    t_c4_good, p_c4_good = stats.ttest_rel(X_a[m_good, 4] ** 2, np.mean(X_a[m_good, 5:8] ** 2, axis=1))
    t_c0_bad, p_c0_bad = stats.ttest_rel(X_a[m_bad, 0] ** 2, np.mean(X_a[m_bad, 1:4] ** 2, axis=1))
    t_c4_bad, p_c4_bad = stats.ttest_rel(X_a[m_bad, 4] ** 2, np.mean(X_a[m_bad, 5:8] ** 2, axis=1))
    tr_s2 = a["q_resp_tr_over_sqrtp"] / (s_over_p14 ** 2)
    t_tr_split = stats.ttest_ind(tr_s2[m_good], tr_s2[m_bad], equal_var=False)
    w_a = a["wire_padded"][:, :215].astype(float)
    p_wire_bad = [float(stats.ks_2samp(w_a[m_good, j], w_a[m_bad, j]).pvalue) for j in range(215)]

    nr_v4_good = analyze_8d_nguyen_regev(
        X_a[m_good], "v4_SK1_well_reduced_bs_le_16", isk1, osk1, check_h1_h2_blocks=True
    )
    nr_v4_bad = analyze_8d_nguyen_regev(
        X_a[m_bad], "v4_SK1_poorly_reduced_bs_gt_16", isk1, osk1, check_h1_h2_blocks=True
    )

    finding1_fp_lll = {
        "sk1_bs_gt_16_count": int(np.sum(m_bad)),
        "sk1_bs_gt_16_rate": float(np.mean(m_bad)),
        "sk2_bs_gt_16_count": int(np.sum(bs_b > 16.0)),
        "sk2_bs_gt_16_rate": float(np.mean(bs_b > 16.0)),
        "good_median_abs_z": [float(x) for x in np.median(np.abs(a["gamma_z_8d"][m_good]), axis=0)],
        "bad_median_abs_z": [float(x) for x in np.median(np.abs(a["gamma_z_8d"][m_bad]), axis=0)],
        "bad_max_abs_z": [int(x) for x in np.max(np.abs(a["gamma_z_8d"][m_bad]), axis=0)],
        "good_var_8d": [float(x) for x in np.var(X_a[m_good], axis=0, ddof=1)],
        "bad_var_8d": [float(x) for x in np.var(X_a[m_bad], axis=0, ddof=1)],
        "pooled_12k_coord0_vs_123_paired_t": {"t": float(t_c0_all), "p": float(p_c0_all)},
        "pooled_12k_coord4_vs_567_paired_t": {"t": float(t_c4_all), "p": float(p_c4_all)},
        "good_coord0_vs_123_paired_t": {"t": float(t_c0_good), "p": float(p_c0_good)},
        "good_coord4_vs_567_paired_t": {"t": float(t_c4_good), "p": float(p_c4_good)},
        "bad_coord0_vs_123_paired_t": {"t": float(t_c0_bad), "p": float(p_c0_bad)},
        "bad_coord4_vs_567_paired_t": {"t": float(t_c4_bad), "p": float(p_c4_bad)},
        "tr_s2_good_mean": float(np.mean(tr_s2[m_good])),
        "tr_s2_bad_mean": float(np.mean(tr_s2[m_bad])),
        "tr_s2_good_vs_bad_welch": {"t": float(t_tr_split.statistic), "p": float(t_tr_split.pvalue)},
        "public_wire_bad_vs_good_min_ks_p": float(min(p_wire_bad)),
        "public_wire_bad_vs_good_bonf_ks_p": float(min(1.0, 215.0 * min(p_wire_bad))),
        "nr_v4_well_reduced": nr_v4_good,
        "nr_v4_poorly_reduced": nr_v4_bad,
    }

    return {
        "theoretical_v4_balanced_wedge_m4": theoretical_v4_wedge_m4(),
        "v4_sk1_10k_gamma_ortho_8d": nr_v4_sk1_gamma,
        "v4_sk2_2k_gamma_ortho_8d": nr_v4_sk2_gamma,
        "v4_sk1_vs_sk2_cov_frob_rel_diff": cov_diff_frob,
        "finding1_fp_stage1_lll_fallback_audit": finding1_fp_lll,
        "v4_sk1_10k_public_M_8d": nr_v4_sk1_M,
        "v3_sk1_1k_gamma_ortho_8d": nr_v3_sk1_gamma,
        "v3_sk1_1k_public_M_8d": nr_v3_sk1_M,
        "v3_O0_cusp_1k_gamma_ortho_8d": nr_v3_cusp,
        "v4_O0_cusp_1k_gamma_ortho_8d": nr_v4_cusp,
    }


# ============================================================================
# TEST 5: Single-Step E_COM = 202 Commitment Mixing & Correlation Audit
# ============================================================================
def run_test5(a, b):
    n = len(a)
    # 1. Exact theoretical coverage ratio of E_COM = 202 vs |H_5(P208_C3)|
    # |V(H_5)| ~ (p-1)^2 / 120; E_COM=202 has e-1=201 T_2 steps => at most 5 * 4^200 endpoints!
    log2_vh5 = 2.0 * math.log2(float(P208_INT - 1)) - math.log2(120.0)
    log2_reachable = math.log2(5.0) + 200.0 * 2.0  # 201 steps: 5 * 4^200 (or 4^201 = 402.0)
    coverage_upper_bound = 2.0 ** (log2_reachable - log2_vh5)

    # 2. Unfiltered E_COM = 202 (`nu_ratio_com_raw_first`) vs well-mixed E_CH = 266 (`nu_ratio_ch`)
    #    and unfiltered `nu_ratio_aux_raw_first`!
    e202_vs_e266 = welch_and_ks(a["nu_ratio_com_raw_first"], a["nu_ratio_ch"])
    e202_vs_auxraw = welch_and_ks(a["nu_ratio_com_raw_first"], a["nu_ratio_aux_raw_first"])
    e266_vs_auxraw = welch_and_ks(a["nu_ratio_ch"], a["nu_ratio_aux_raw_first"])

    # 3. Commitment endpoint A_com uniformity in F_{p^2}^2 and collision check
    com_floats = fp208_bytes_to_unit_floats(a["com_ab_bytes"])
    ch_floats = fp208_bytes_to_unit_floats(a["ch_ab_bytes"])
    aux_floats = fp208_bytes_to_unit_floats(a["wire_padded"][:, 1:105])
    dual_u64_0 = np.ascontiguousarray(a["wire_padded"][:, 199:207]).view("<u8").ravel().astype(np.float64) / (2.0 ** 64)
    dual_u64_1 = np.ascontiguousarray(a["wire_padded"][:, 207:215]).view("<u8").ravel().astype(np.float64) / (2.0 ** 64)

    com_ks = []
    for j, cname in enumerate(["com_a.c0", "com_a.c1", "com_b.c0", "com_b.c1"]):
        r = stats.kstest(com_floats[:, j], "uniform")
        com_ks.append({"coord": cname, "ks_D": float(r.statistic), "ks_p": float(r.pvalue)})

    # Exact byte-level uniqueness (collision check across 10,000 sigs)
    uniq_com = len(set(bytes(row) for row in a["com_ab_bytes"]))
    uniq_ch = len(set(bytes(row) for row in a["ch_ab_bytes"]))
    uniq_aux = len(set(bytes(row) for row in a["wire_padded"][:, 1:105]))
    uniq_dual = len(set(bytes(row) for row in a["wire_padded"][:, 199:215]))

    # Lag-1 autocorrelation of A_com coordinates and nu_ratio_com
    lag1_corrs = {}
    for j, cname in enumerate(["com_a.c0", "com_a.c1", "com_b.c0", "com_b.c1"]):
        r, p = stats.pearsonr(com_floats[:-1, j], com_floats[1:, j])
        lag1_corrs[cname] = {"r": float(r), "p": float(p)}
    r_nu, p_nu = stats.pearsonr(a["nu_ratio_com"][:-1], a["nu_ratio_com"][1:])
    lag1_corrs["nu_ratio_com"] = {"r": float(r_nu), "p": float(p_nu)}

    # Cross-correlations between commitment, challenge, dual_ch, response, and auxiliary
    pairs = [
        ("nu_ratio_com", a["nu_ratio_com"], "nu_ratio_ch", a["nu_ratio_ch"]),
        ("nu_ratio_com", a["nu_ratio_com"], "nu_ratio_aux", a["nu_ratio_aux"]),
        ("nu_ratio_com", a["nu_ratio_com"], "q_resp_tr_bits", a["q_resp_tr_bits"]),
        ("nu_ratio_com", a["nu_ratio_com"], "gpv_tries", a["gpv_tries"].astype(float)),
        ("nu_ratio_com", a["nu_ratio_com"], "com_a.c0", com_floats[:, 0]),
        ("nu_ratio_com", a["nu_ratio_com"], "dual_ch_lo", dual_u64_0),
        ("nu_ratio_ch", a["nu_ratio_ch"], "q_resp_tr_bits", a["q_resp_tr_bits"]),
        ("nu_ratio_ch", a["nu_ratio_ch"], "nu_ratio_aux", a["nu_ratio_aux"]),
        ("nu_ratio_ch", a["nu_ratio_ch"], "max_bstar_sq", a["max_bstar_sq_over_sqrtp"]),
        ("nu_ratio_aux", a["nu_ratio_aux"], "auxp_a.c0", aux_floats[:, 0]),
        ("nu_ratio_aux", a["nu_ratio_aux"], "q_resp_tr_bits", a["q_resp_tr_bits"]),
        ("com_a.c0", com_floats[:, 0], "ch_a.c0", ch_floats[:, 0]),
        ("com_a.c0", com_floats[:, 0], "auxp_a.c0", aux_floats[:, 0]),
        ("com_a.c0", com_floats[:, 0], "dual_ch_lo", dual_u64_0),
        ("dual_ch_lo", dual_u64_0, "dual_ch_hi", dual_u64_1),
        ("dual_ch_lo", dual_u64_0, "q_resp_tr_bits", a["q_resp_tr_bits"]),
    ]
    corr_results = []
    for n1, v1, n2, v2 in pairs:
        pr, pp = stats.pearsonr(v1, v2)
        sr, sp = stats.spearmanr(v1, v2)
        corr_results.append({
            "pair": f"{n1} vs {n2}",
            "pearson_r": float(pr),
            "pearson_p": float(pp),
            "spearman_r": float(sr),
            "spearman_p": float(sp),
        })

    # e_ch backtracking and strip_m statistics
    e_ch_counts = {int(k): int(v) for k, v in zip(*np.unique(a["e_ch"], return_counts=True))}
    strip_m_counts = {int(k): int(v) for k, v in zip(*np.unique(a["strip_m"], return_counts=True))}

    return {
        "theoretical_e_com_202_coverage": {
            "log2_H5_mass": log2_vh5,
            "log2_E_COM_202_max_reachable": log2_reachable,
            "max_graph_coverage_fraction": coverage_upper_bound,
            "min_unbounded_TV_lower_bound_on_X_com": float(1.0 - coverage_upper_bound),
        },
        "empirical_mixing_nu_ratio": {
            "E_COM_202_raw_vs_E_CH_266": e202_vs_e266,
            "E_COM_202_raw_vs_aux_raw": e202_vs_auxraw,
            "E_CH_266_vs_aux_raw": e266_vs_auxraw,
        },
        "a_com_uniformity_and_uniqueness": {
            "coord_ks_vs_unif01": com_ks,
            "unique_com_ab_out_of_10k": uniq_com,
            "unique_ch_ab_out_of_10k": uniq_ch,
            "unique_aux_ab_out_of_10k": uniq_aux,
            "unique_dual_ch_out_of_10k": uniq_dual,
            "lag1_autocorrelations": lag1_corrs,
        },
        "cross_field_correlations": corr_results,
        "max_abs_pearson_r": float(max(abs(c["pearson_r"]) for c in corr_results)),
        "min_pearson_p": float(min(c["pearson_p"] for c in corr_results)),
        "bonferroni_min_pearson_p": float(min(1.0, len(corr_results) * min(c["pearson_p"] for c in corr_results))),
        "e_ch_distribution": e_ch_counts,
        "strip_m_distribution": strip_m_counts,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data-dir", default="output")
    ap.add_argument("--out-json", default="output/track_z18_cryptanalysis_results.json")
    args = ap.parse_args()

    t0 = time.time()
    d = args.data_dir
    with open(os.path.join(d, "keys_meta.json")) as f:
        meta = json.load(f)
    with open(os.path.join(d, "generation_summary.json")) as f:
        gen_sum = json.load(f)

    a = np.fromfile(os.path.join(d, "dataset_a_v4_sk1.bin"), dtype=RECORD_DTYPE)
    b = np.fromfile(os.path.join(d, "dataset_b_v4_sk2.bin"), dtype=RECORD_DTYPE)
    c1 = np.fromfile(os.path.join(d, "dataset_c1_v3_sk1.bin"), dtype=RECORD_DTYPE)
    c2 = np.fromfile(os.path.join(d, "dataset_c2_v3_sk2.bin"), dtype=RECORD_DTYPE)
    cusp = np.fromfile(os.path.join(d, "dataset_d_cusp_o0.bin"), dtype=CUSP_DTYPE)

    print(f"Loaded datasets: A={len(a)}, B={len(b)}, C1={len(c1)}, C2={len(c2)}, D_cusp={len(cusp)}")

    # Strict integrity assertions
    assert int(np.sum(a["verify_ok"] == 1)) == len(a), "Dataset A verification failure!"
    assert int(np.sum(b["verify_ok"] == 1)) == len(b), "Dataset B verification failure!"
    assert np.all(a["wire_len"] == 215) and np.all(b["wire_len"] == 215)
    iso_err_a = np.max(np.abs(np.sum(a["gamma_ortho_8d"] ** 2, axis=1) - a["q_resp_tr_over_sqrtp"]) / a["q_resp_tr_over_sqrtp"])
    iso_err_b = np.max(np.abs(np.sum(b["gamma_ortho_8d"] ** 2, axis=1) - b["q_resp_tr_over_sqrtp"]) / b["q_resp_tr_over_sqrtp"])
    assert iso_err_a < 1e-8 and iso_err_b < 1e-8, f"8D isometry mismatch: {iso_err_a}, {iso_err_b}"
    print(f"Integrity PASS: 100% verified, max 8D isometry rel err = {max(iso_err_a, iso_err_b):.2e}")

    print("Running Test 1 (White-box distribution, v3 positive control & NU_RATIO_CAP=0.85 audit)...")
    t1 = run_test1(a, b, c1, c2, cusp, meta)

    print("Running Test 2 (Black-box 215B / 1,720-bit wire uniformity)...")
    t2 = run_test2(a, b)

    print("Running Test 3 (Cross-key SK_1 vs SK_2 ML/statistical distinguisher)...")
    t3 = run_test3(a, b, c1, c2)

    print("Running Test 4 (Nguyen-Regev 8D covariance & 4th-moment Whitened-ICA lattice attack)...")
    t4 = run_test4(a, b, c1, cusp, meta)

    print("Running Test 5 (Single-step E_COM = 202 commitment mixing & correlation audit)...")
    t5 = run_test5(a, b)

    results = {
        "generation_summary": gen_sum,
        "integrity": {
            "dataset_a_count": int(len(a)),
            "dataset_b_count": int(len(b)),
            "dataset_c1_count": int(len(c1)),
            "dataset_c2_count": int(len(c2)),
            "dataset_d_cusp_count": int(len(cusp)),
            "max_8d_isometry_rel_err": float(max(iso_err_a, iso_err_b)),
            "analysis_secs": float(time.time() - t0),
        },
        "test1_whitebox_and_nu_ratio": t1,
        "test2_wire_uniformity": t2,
        "test3_cross_key_distinguisher": t3,
        "test4_nguyen_regev_lattice_attack": t4,
        "test5_e_com_202_commitment_audit": t5,
    }

    with open(args.out_json, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved full JSON results to {args.out_json} in {time.time() - t0:.2f}s\n")

    # Concise console summary
    print("=" * 78)
    print("TRACK Z18 HOSTILE CRYPTANALYSIS SUMMARY")
    print("=" * 78)
    pc = t1["positive_controls_v3_vs_v4"]
    print(f"[POS CTRL v3] SK_1 vs O_0 cusp Tr(q_resp): t = {pc['v3_sk1_vs_O0_cusp_Tr_bits']['welch_t']:+.3f} (p = {pc['v3_sk1_vs_O0_cusp_Tr_bits']['welch_p']:.3e}), KS D = {pc['v3_sk1_vs_O0_cusp_Tr_bits']['ks_D']:.4f}")
    print(f"[FIXED    v4] SK_1 vs O_0 cusp Tr(q_resp): t = {pc['v4_sk1_vs_O0_cusp_Tr_bits']['welch_t']:+.3f} (p = {pc['v4_sk1_vs_O0_cusp_Tr_bits']['welch_p']:.3e}), KS D = {pc['v4_sk1_vs_O0_cusp_Tr_bits']['ks_D']:.4f}")
    print(f"[POS CTRL v3] SK_1 vs SK_2     Tr(q_resp): t = {pc['v3_sk1_vs_sk2_Tr_bits']['welch_t']:+.3f} (p = {pc['v3_sk1_vs_sk2_Tr_bits']['welch_p']:.3e})")
    v4_12 = t1["v4_sk1_vs_sk2"]
    print(f"[AUDIT    v4] SK_1 vs SK_2     Tr(q_resp): t = {v4_12['Tr_q_resp']['welch_t']:+.3f} (p = {v4_12['Tr_q_resp']['welch_p']:.3e}), KS p = {v4_12['Tr_q_resp']['ks_p']:.4f}")
    print(f"[AUDIT    v4] SK_1 vs ideal raw chi2_8 KS p = {t1['v4_sk1_vs_ideal']['ks_vs_raw_trunc_chi2_8']['p']:.4f} | prime-tilted chi2_8 KS p = {t1['v4_sk1_vs_ideal']['ks_vs_prime_tilted_chi2_8']['p']:.4f}")
    nu = t1["nu_ratio_cap_085_audit"]
    print(f"[NU_RATIO   ] com rej>0.85 = {100*nu['com_rej_by_cap_rate']:.2f}%, qlap_rej = {100*nu['com_rej_by_qlap_cond_rate']:.2f}%, com TV = {nu['com_accepted_vs_raw_first_TV']:.4f} (KS p={nu['com_accepted_vs_raw_first']['ks_p']:.2e})")
    print(f"[NU_RATIO   ] aux rej>0.85 = {100*nu['aux_rej_by_cap_rate']:.2f}%, qlap_rej = {100*nu['aux_rej_by_qlap_cond_rate']:.2f}%, aux TV = {nu['aux_accepted_vs_raw_first_TV']:.4f} (KS p={nu['aux_accepted_vs_raw_first']['ks_p']:.2e})")
    print(f"[NU_RATIO   ] aux below-0.85 Qlapoti bias: t = {nu['aux_accepted_vs_raw_le085_qlap_bias']['welch_t']:+.3f} (p = {nu['aux_accepted_vs_raw_le085_qlap_bias']['welch_p']:.3e})")
    bb = t2["bit_bias_1720_bits"]
    print(f"[WIRE  1720b] unconstrained max|z| = {bb['unconstrained_max_abs_z']:.3f} (Bonf p = {bb['unconstrained_bonferroni_p']:.4f}); all-active vs theory max|z| = {bb['all_active_vs_exact_theory_max_abs_z']:.3f} (Bonf p = {bb['all_active_vs_exact_theory_bonferroni_p']:.4f})")
    ha = t2["header_audit"]
    print(f"[HDR        ] piv={ha['piv_fracs']} (SL2F4 p={ha['piv_chi2_vs_SL2F4_80_20']['p']:.4f}), ch_fac={ha['ch_factor_frac']:.4f} (p={ha['ch_factor_binom_p_vs_0.5']:.4f}), orient={ha['orient_idx_frac']:.4f} (p={ha['orient_idx_binom_p_vs_0.5']:.4f}), ds4={ha['dual_step0_is4_frac']:.4f} (p={ha['dual_step0_is4_binom_p_vs_0.2']:.4f})")
    f1 = t3["v4_heldout_2k_vs_2k"]["F1_public_no_dual_ch"]
    f3 = t3["v4_heldout_2k_vs_2k"]["F3_decoded_compact_24d"]
    print(f"[CROSS-KEY  ] F1(no dual_ch): LR acc={100*f1['logreg_C0.01']['acc']:.2f}% AUC={f1['logreg_C0.01']['auc']:.4f} (p={f1['logreg_C0.01']['auc_mw_p']:.4f}), LDA acc={100*f1['shrinkage_LDA']['acc']:.2f}%")
    print(f"[CROSS-KEY  ] F3(24D dec):    LR acc={100*f3['logreg_C0.1']['acc']:.2f}% AUC={f3['logreg_C0.1']['auc']:.4f} (p={f3['logreg_C0.1']['auc_mw_p']:.4f}), Hotelling T2 p={f3['hotelling_T2_pca16']['p']:.4f}")
    nr4 = t4["v4_sk1_10k_gamma_ortho_8d"]
    nrM = t4["v4_sk1_10k_public_M_8d"]
    nr3 = t4["v3_sk1_1k_gamma_ortho_8d"]
    print(f"[NR-ATTACK  ] v4 gamma 8D: kappa={nr4['condition_number_kappa']:.4f} (null p={nr4['wishart_isotropic_null']['empirical_p']:.4f}), H1/H2 kappa={nr4['h1_h2_block_analysis']['h1_kappa']:.4f}/{nr4['h1_h2_block_analysis']['h2_kappa']:.4f}, max|cos(I_sk)|={nr4['pca_align_I_sk']['max_abs_cos']:.4f} (null p95={nr4['random_8d_frame_null']['null_p95_max_cos']:.4f})")
    print(f"[NR-ATTACK  ] v4 pub M 8D: kappa={nrM['condition_number_kappa']:.4f} (null p={nrM['wishart_isotropic_null']['empirical_p']:.4f}), NR m4 max/min={nrM['nr_max_m4_top4'][0]:.4f}/{nrM['nr_min_m4_top4'][0]:.4f}")
    print(f"[NR-ATTACK  ] v3 gamma 8D: kappa={nr3['condition_number_kappa']:.4f} (null p={nr3['wishart_isotropic_null']['empirical_p']:.4f}), max|cos(I_sk)|={nr3['pca_align_I_sk']['max_abs_cos']:.4f}")
    em = t5["empirical_mixing_nu_ratio"]["E_COM_202_raw_vs_E_CH_266"]
    print(f"[E_COM=202  ] graph cov <= {100*t5['theoretical_e_com_202_coverage']['max_graph_coverage_fraction']:.3f}%; raw E_COM=202 vs E_CH=266 nu_ratio: t={em['welch_t']:+.3f} (p={em['welch_p']:.3e}), KS p={em['ks_p']:.4f}")
    print("=" * 78)


if __name__ == "__main__":
    main()
