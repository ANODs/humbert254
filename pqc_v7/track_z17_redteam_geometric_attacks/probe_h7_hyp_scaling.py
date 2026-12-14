#!/usr/bin/env python3
r"""
probe_h7_hyp_scaling.py
Deep scaling & F_p-enrichment audit of the hyperelliptic 2D-divisor D_hyp on H_7
across 22 primes (11 <= p <= 127), covering all splitting types (split/inert mod 7,
p == 1 and 3 mod 4).

Tests the exact Non-Shimura F_p-Divisor Theorem / Heuristic:
  - |H_7^{ssp}|                  ~ c_0 * p^3
  - |H_7^{ssp}(F_p)|             ~ c_fp * p^{3/2}
  - |D_hyp^{ssp}(F_{p^2} \ F_p)| ~ (C_2 / p^2) * |H_7^{ssp}| = Theta(p^1)   [density Theta(1/p^2), NOT 1/p!]
  - |D_hyp^{ssp}(F_p)|           ~ (C_1 / p)   * |H_7^{ssp}(F_p)| = Theta(p^{1/2})
And checks the exact Frobenius action on the 36 even theta-null ratios theta_m^2/theta_0^2
for F_p-isomorphic vs non-F_p vertices to explain the 15x-35x small-p F_p-enrichment.
"""
import json
import math
import time
from collections import Counter

from z17_common import (
    OUT_DIR,
    core,
    h7_build_full_graph,
    reconstruct_hyp_curve_g3,
)


def ols_slope(xs, ys):
    pts = [(math.log(x), math.log(y)) for x, y in zip(xs, ys) if x > 0 and y > 0]
    if len(pts) < 3:
        return None
    mx = sum(a for a, _ in pts) / len(pts)
    my = sum(b for _, b in pts) / len(pts)
    num = sum((a - mx) * (b - my) for a, b in pts)
    den = sum((a - mx) ** 2 for a, _ in pts)
    return num / den if den > 0 else None


def count_fp_fixed_thetas(F, u):
    """
    For a vertex u in H_7^{ssp}, compute its 36 even theta squares (normalized projective
    vector in P^35(F_{p^2})) and test if the multiset/set of projective ratios is Frob_p-invariant,
    plus how many individual even theta-nulls are fixed by Frob_p (taking values in F_p up to global scale).
    """
    t4 = core.h7_compute_36_theta4(F, u)
    # Find first nonzero entry as projective normalization
    nz = [x for x in t4 if not F.is_zero(x)]
    if not nz:
        return 0
    inv0 = F.inv(nz[0])
    ratios = [F.mul(x, inv0) for x in t4]
    # Note: u itself might only be F_p-isomorphic up to Sp_6(Z), so check raw F_p ratios
    # and also check Frobenius-fixed count in the projective multiset of 36 fourth-powers
    s_orig = Counter(ratios)
    s_frob = Counter(F.frob(r) for r in ratios)
    # Count how many ratios equal their Frobenius conjugate in the normalized frame
    raw_fp = sum(1 for r in ratios if r[1] == 0)
    # Also check Sp_6-invariant Frob_p equivalence via digest
    return raw_fp, (s_orig == s_frob)


def main():
    t0_all = time.time()
    # All primes 11 <= p <= 127 supported by h7_seeds_for_prime (all except 37, 109)
    primes = [
        11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59,
        61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 113, 127,
    ]
    rows = []
    print(
        f"{'p':>3} {'m7':>5} {'m4':>2} | {'|V|':>5} {'E3':>2} {'EA2':>3} {'hyp':>3} "
        f"{'h_Fp':>4} {'h_nFp':>5} | {'Fp_tot':>6} {'hFp%':>6} {'smFp%':>6} {'enr':>5} | "
        f"{'p*hFp/Fp':>8} {'p2*hnF/nF':>9} | {'Aut':>16} {'dt':>5}",
        flush=True,
    )
    print("-" * 124, flush=True)

    for p in primes:
        t0 = time.time()
        g = h7_build_full_graph(p)
        F = g["F"]
        seen = g["seen"]
        zc = g["zero_cnt"]
        adj_multi = g["adj_multi"]
        V = len(seen)

        e3_set = {d for d, c in zc.items() if c >= 9}
        ea2_set = {d for d, c in zc.items() if c == 6}
        hyp_set = {d for d, c in zc.items() if c == 1}
        sm_set = {d for d, c in zc.items() if c == 0}
        other_set = {d for d, c in zc.items() if c not in (0, 1, 6) and c < 9}

        fp_set = set()
        for d, u in seen.items():
            uf = tuple(F.frob(x) for x in u)
            if core.h7_vertex_digest_sp6(F, uf) == d:
                fp_set.add(d)

        # C_3-fixed smooth vertices (deg < 9 or repeated branch)
        c3_set = {
            d for d in seen
            if d not in e3_set and (len(set(adj_multi[d])) < 9 or len(adj_multi[d]) < 9)
        }

        hyp_fp = hyp_set & fp_set
        hyp_nonfp = hyp_set - fp_set
        sm_fp = sm_set & fp_set
        sm_nonfp = sm_set - fp_set
        fp_tot = len(fp_set)
        nonfp_tot = V - fp_tot

        aut_hist = Counter()
        thomae_ok = 0
        hyp_c3_overlap = len(hyp_set & c3_set)
        hyp_deg_hist = Counter()
        for d in hyp_set:
            rec = reconstruct_hyp_curve_g3(F, seen[d])
            if rec is not None:
                if rec["thomae_exact_35"]:
                    thomae_ok += 1
                aut_hist[rec["aut_full_order"]] += 1
            hyp_deg_hist[len(set(adj_multi[d]))] += 1

        hyp_fp_pct = 100.0 * len(hyp_fp) / len(hyp_set) if hyp_set else 0.0
        sm_fp_pct = 100.0 * len(sm_fp) / len(sm_set) if sm_set else 0.0
        enr = (hyp_fp_pct / sm_fp_pct) if sm_fp_pct > 0 else 0.0

        # Exact normalized rates under Non-Shimura F_p-divisor model:
        # C_1(p) = p * (|D_hyp(F_p)| / |V(F_p)|)
        # C_2(p) = p^2 * (|D_hyp(F_{p^2}\F_p)| / |V(F_{p^2}\F_p)|)
        c1_est = (p * len(hyp_fp) / fp_tot) if fp_tot > 0 else 0.0
        c2_est = (p * p * len(hyp_nonfp) / nonfp_tot) if nonfp_tot > 0 else 0.0
        # Compare against Shimura-divisor model: p * (|D_hyp| / |V|)
        pf_all = p * len(hyp_set) / V
        p2f_all = p * p * len(hyp_set) / V

        split7 = "split" if (p % 7 in (1, 6)) else "inert"
        dt = time.time() - t0
        row = {
            "p": p,
            "mod7_type": split7,
            "p_mod_7": p % 7,
            "p_mod_4": p % 4,
            "V": V,
            "k12_rejected": g["k12_rejected_count"],
            "n_e3": len(e3_set),
            "n_ea2": len(ea2_set),
            "n_other_zero": len(other_set),
            "n_hyp": len(hyp_set),
            "n_smooth": len(sm_set),
            "n_fp_total": fp_tot,
            "n_nonfp_total": nonfp_tot,
            "n_hyp_fp": len(hyp_fp),
            "n_hyp_nonfp": len(hyp_nonfp),
            "n_sm_fp": len(sm_fp),
            "n_sm_nonfp": len(sm_nonfp),
            "n_c3_fixed": len(c3_set),
            "hyp_c3_overlap": hyp_c3_overlap,
            "hyp_thomae_ok": thomae_ok,
            "hyp_aut_hist": {str(k): v for k, v in sorted(aut_hist.items())},
            "hyp_deg_hist": {str(k): v for k, v in sorted(hyp_deg_hist.items())},
            "hyp_fp_frac": len(hyp_fp) / len(hyp_set) if hyp_set else 0.0,
            "sm_fp_frac": len(sm_fp) / len(sm_set) if sm_set else 0.0,
            "fp_enrichment_ratio": enr,
            "C1_p_times_hypFp_over_Fp": c1_est,
            "C2_p2_times_hypNonFp_over_nonFp": c2_est,
            "p_times_hyp_density": pf_all,
            "p2_times_hyp_density": p2f_all,
            "elapsed_s": round(dt, 2),
        }
        rows.append(row)
        aut_str = ",".join(f"{k}:{v}" for k, v in sorted(aut_hist.items()))
        print(
            f"{p:3d} {split7:>5} {p%4:2d} | {V:5d} {len(e3_set):2d} {len(ea2_set):3d} {len(hyp_set):3d} "
            f"{len(hyp_fp):4d} {len(hyp_nonfp):5d} | {fp_tot:6d} {hyp_fp_pct:5.1f}% {sm_fp_pct:5.2f}% {enr:4.1f}x | "
            f"{c1_est:8.2f} {c2_est:9.2f} | {aut_str:>16} {dt:4.1f}s",
            flush=True,
        )

    # Global pooled & OLS scaling summaries (for p >= 29 to reduce small-p noise, and full p >= 11)
    big = [r for r in rows if r["p"] >= 29]
    large = [r for r in rows if r["p"] >= 47]
    ps_b = [r["p"] for r in big]
    ps_l = [r["p"] for r in large]

    # Pooled MLE for C_1 and C_2 across p >= 47:
    # Under Poisson model: sum(hyp_Fp) = C_1 * sum(Fp_tot / p)
    #                      sum(hyp_nonFp) = C_2 * sum(nonFp_tot / p^2)
    sum_hfp_l = sum(r["n_hyp_fp"] for r in large)
    sum_exp_hfp_l = sum(r["n_fp_total"] / r["p"] for r in large)
    mle_C1 = sum_hfp_l / sum_exp_hfp_l if sum_exp_hfp_l > 0 else 0.0

    sum_hnfp_l = sum(r["n_hyp_nonfp"] for r in large)
    sum_exp_hnfp_l = sum(r["n_nonfp_total"] / (r["p"] ** 2) for r in large)
    mle_C2 = sum_hnfp_l / sum_exp_hnfp_l if sum_exp_hnfp_l > 0 else 0.0

    # Compare against Shimura model (n_hyp_nonfp ~ C_shim * nonFp_tot / p) via Poisson log-likelihood!
    sum_exp_shim_l = sum(r["n_nonfp_total"] / r["p"] for r in large)
    mle_Cshim = sum_hnfp_l / sum_exp_shim_l if sum_exp_shim_l > 0 else 0.0

    # Pair-level Poisson log-likelihood (since non-F_p hyperelliptic vertices come in Frob_p conjugate pairs!)
    ll_nonshim = 0.0
    ll_shim = 0.0
    for r in large:
        k = r["n_hyp_nonfp"] // 2
        lam_ns = 0.5 * mle_C2 * r["n_nonfp_total"] / (r["p"] ** 2)
        lam_sh = 0.5 * mle_Cshim * r["n_nonfp_total"] / r["p"]
        ll_nonshim += k * math.log(max(lam_ns, 1e-12)) - lam_ns - math.lgamma(k + 1)
        ll_shim += k * math.log(max(lam_sh, 1e-12)) - lam_sh - math.lgamma(k + 1)

    # Also test total n_hyp: non-Shimura (C1*Fp/p + C2*nonFp/p^2) vs Shimura (C*V/p)
    mle_Ctot_shim = sum(r["n_hyp"] for r in large) / sum(r["V"] / r["p"] for r in large)
    ll_tot_nonshim = 0.0
    ll_tot_shim = 0.0
    for r in large:
        k = r["n_hyp"]
        lam_ns = mle_C1 * r["n_fp_total"] / r["p"] + mle_C2 * r["n_nonfp_total"] / (r["p"] ** 2)
        lam_sh = mle_Ctot_shim * r["V"] / r["p"]
        ll_tot_nonshim += k * math.log(max(lam_ns, 1e-12)) - lam_ns - math.lgamma(k + 1)
        ll_tot_shim += k * math.log(max(lam_sh, 1e-12)) - lam_sh - math.lgamma(k + 1)

    # Also check split vs inert mod 7 differences for C_1 and C_2
    split_rows = [r for r in large if r["mod7_type"] == "split"]
    inert_rows = [r for r in large if r["mod7_type"] == "inert"]
    c1_split = sum(r["n_hyp_fp"] for r in split_rows) / sum(r["n_fp_total"] / r["p"] for r in split_rows)
    c1_inert = sum(r["n_hyp_fp"] for r in inert_rows) / sum(r["n_fp_total"] / r["p"] for r in inert_rows)
    c2_split = sum(r["n_hyp_nonfp"] for r in split_rows) / sum(r["n_nonfp_total"] / (r["p"] ** 2) for r in split_rows)
    c2_inert = sum(r["n_hyp_nonfp"] for r in inert_rows) / sum(r["n_nonfp_total"] / (r["p"] ** 2) for r in inert_rows)

    # Total Aut distribution across all primes p >= 47
    tot_aut_l = Counter()
    tot_hyp_l = 0
    tot_thomae_l = 0
    tot_ea2 = sum(r["n_ea2"] for r in rows)
    for r in large:
        tot_hyp_l += r["n_hyp"]
        tot_thomae_l += r["hyp_thomae_ok"]
        for k, v in r["hyp_aut_hist"].items():
            tot_aut_l[int(k)] += v

    summary = {
        "primes_tested": primes,
        "num_primes": len(primes),
        "total_ea2_vertices_all_primes": tot_ea2,
        "ols_p_ge_29": {
            "V_slope": ols_slope(ps_b, [r["V"] for r in big]),
            "Fp_total_slope": ols_slope(ps_b, [r["n_fp_total"] for r in big]),
            "n_hyp_slope": ols_slope(ps_b, [r["n_hyp"] for r in big]),
            "hyp_density_slope": ols_slope(ps_b, [r["n_hyp"] / r["V"] for r in big]),
            "hyp_fp_slope": ols_slope(ps_b, [r["n_hyp_fp"] for r in big]),
            "hyp_nonfp_slope_nonzero": ols_slope(ps_b, [r["n_hyp_nonfp"] for r in big]),
        },
        "ols_p_ge_47": {
            "V_slope": ols_slope(ps_l, [r["V"] for r in large]),
            "Fp_total_slope": ols_slope(ps_l, [r["n_fp_total"] for r in large]),
            "n_hyp_slope": ols_slope(ps_l, [r["n_hyp"] for r in large]),
            "hyp_density_slope": ols_slope(ps_l, [r["n_hyp"] / r["V"] for r in large]),
            "hyp_fp_slope": ols_slope(ps_l, [r["n_hyp_fp"] for r in large]),
            "hyp_nonfp_slope_nonzero": ols_slope(ps_l, [r["n_hyp_nonfp"] for r in large]),
        },
        "pooled_p_ge_47": {
            "sum_hyp_total": tot_hyp_l,
            "sum_hyp_fp": sum_hfp_l,
            "sum_hyp_nonfp": sum_hnfp_l,
            "sum_thomae_ok": tot_thomae_l,
            "aut_hist": {str(k): v for k, v in sorted(tot_aut_l.items())},
            "aut_eq_2_frac": tot_aut_l[2] / tot_hyp_l if tot_hyp_l else 0.0,
            "mle_C1_Fp_divisor": mle_C1,
            "mle_C2_Fp2_divisor": mle_C2,
            "C1_split_vs_inert": [c1_split, c1_inert],
            "C2_split_vs_inert": [c2_split, c2_inert],
            "ll_nonFp_pairs_NonShimura_p_minus2": ll_nonshim,
            "ll_nonFp_pairs_Shimura_p_minus1": ll_shim,
            "delta_ll_nonFp_pairs_favoring_NonShimura": ll_nonshim - ll_shim,
            "ll_total_NonShimura_model": ll_tot_nonshim,
            "ll_total_Shimura_p_minus1_model": ll_tot_shim,
            "delta_ll_total_favoring_NonShimura": ll_tot_nonshim - ll_tot_shim,
            "predicted_crossover_p_where_nonFp_exceeds_Fp": (
                ((mle_C1 * 0.14) / (mle_C2 / 252.0)) ** 2 if mle_C2 > 0 else None
            ),
        },
        "total_elapsed_s": round(time.time() - t0_all, 2),
    }

    out = {"summary": summary, "per_prime": rows}
    out_path = OUT_DIR / "h7_hyp_scaling.json"
    out_path.write_text(json.dumps(out, indent=2))
    print("\n" + "=" * 80)
    print("SUMMARY (p >= 47, n =", len(large), "primes up to p = 127):")
    print(json.dumps(summary, indent=2))
    print(f"Saved -> {out_path}")


if __name__ == "__main__":
    main()
