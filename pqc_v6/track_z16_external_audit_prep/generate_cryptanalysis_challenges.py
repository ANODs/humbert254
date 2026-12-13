#!/usr/bin/env python3
"""
generate_cryptanalysis_challenges.py
Track Z16 — Deliverable 1: Reproducible Darmstadt-Style Public Cryptanalysis
Challenge Suite for HumbertSign-2D (H_5, O_5-RM genus 2) and Humbert7Sign-2D
(H_7, O_7^+-RM genus 3).

Outputs:
  output/challenges_h5_h7.json   (PUBLIC challenge instances ONLY — zero secret paths;
                                  each instance commits SHA-256 of the exact secret walk!)

Deterministic & 100% Python 3 stdlib only (zero external dependencies).
"""
import hashlib
import json
import math
import time
from pathlib import Path

import rm_isogeny_core as core

OUT_DIR = Path(__file__).resolve().parent / "output"
OUT_PATH = OUT_DIR / "challenges_h5_h7.json"

# ============================================================================
# 1. Exact Certified Ladders (matching project profiles at cryptographic sizes)
# ============================================================================
H5_LADDER_SPECS = [
    ("H5-16b",  16,  None,               "toy_full_mixing",     12, None),
    ("H5-20b",  20,  None,               "toy_full_mixing",     16, None),
    ("H5-24b",  24,  None,               "toy_small_crypto",    20, 14),
    ("H5-32b",  32,  None,               "challenge_small",     48, None),
    ("H5-48b",  48,  None,               "challenge_medium",    64, None),
    ("H5-64b",  64,  None,               "challenge_medium",    80, None),
    ("H5-96b",  96,  None,               "challenge_hard",     112, None),
    ("H5-136b", 136, 115 * (1 << 129) - 1, "retired_cs_bench", 152, None),
    ("H5-208b", 208, 3 * (1 << 206) - 1,   "nist_l1_compact",  224, None),
    ("H5-251b", 251, 5 * (1 << 248) - 1,   "nist_l1_sqi_par",  267, None),
]

H7_LADDER_SPECS = [
    ("H7-16b",  16,  None,              "toy_small_crypto",    14, 8),
    ("H7-24b",  24,  None,              "toy_small_crypto",    22, 8),
    ("H7-32b",  32,  None,              "challenge_small",     40, None),
    ("H7-48b",  48,  None,              "challenge_medium",    56, None),
    ("H7-64b",  64,  None,              "challenge_medium",    72, None),
    ("H7-88b",  88,  81 * (1 << 81) - 1,   "proto_small_p",    96, None),
    ("H7-130b", 130, 11 * (1 << 126) - 1,  "nist_l1_compact", 138, None),
    ("H7-194b", 194, 19 * (1 << 189) - 1,  "nist_l1_conserv", 202, None),
]

H5_CALIBRATION_PRIMES = [19, 31, 59, 71, 79, 131, 139]
H7_CALIBRATION_PRIMES = [23, 31, 47, 71]


def deterministic_branch_stream(domain: str, count: int, radix: int, salt: int = 0):
    """Deterministic SHAKE256 branch generator in {0 .. radix-1}."""
    raw = hashlib.shake_256(f"{domain}|salt={salt}".encode("ascii")).digest(count * 2)
    return [((raw[2 * i] << 8) | raw[2 * i + 1]) % radix for i in range(count)]


def fp2_to_list(x):
    return [str(x[0]), str(x[1])]


def h5_security_metrics(p: int):
    log2_p = math.log2(p)
    log2_mass_or = 2.0 * math.log2(p - 1) - math.log2(60.0)
    log2_mass_unor = log2_mass_or - 1.0
    return {
        "log2_p": round(log2_p, 4),
        "log2_mass_oriented": round(log2_mass_or, 3),
        "log2_mass_unoriented": round(log2_mass_unor, 3),
        "cl_mitm_unoriented_bits": round(0.5 * log2_mass_unor, 2),
        "cl_split_locus_vertex_bits": round(math.log2((p - 1) / 10.0), 2),
        "cl_split_locus_t2edge_bits": round(math.log2((p - 1) / 2.5), 2),
        "cl_wesolowski_asymp_p23_bits": round((2.0 / 3.0) * log2_p, 2),
        "q_grover_split_bits": round(0.5 * math.log2((p - 1) / 10.0), 2),
        "q_tani_wesolowski_asymp_p49_bits": round((4.0 / 9.0) * log2_p, 2),
        "full_mixing_steps_min": math.ceil(0.5 * log2_mass_unor),
    }


def h7_security_metrics(p: int):
    log2_p = math.log2(p)
    inert = (p % 7) in (2, 3, 4, 5)
    # Exact Eichler mass: (p^3 - 1)/84 oriented (inert) or (p-1)^3/84 (split); /3 for C_3 unoriented
    if inert:
        log2_mass_or = math.log2(p ** 3 - 1) - math.log2(84.0)
    else:
        log2_mass_or = 3.0 * math.log2(p - 1) - math.log2(84.0)
    log2_mass_unor = log2_mass_or - math.log2(3.0)
    return {
        "log2_p": round(log2_p, 4),
        "p_splitting_in_O7": "inert" if inert else "split",
        "log2_mass_oriented": round(log2_mass_or, 3),
        "log2_mass_unoriented": round(log2_mass_unor, 3),
        "cl_mitm_unoriented_bits": round(0.5 * log2_mass_unor, 2),
        "cl_split_E3_vertex_bits": round(2.0 * log2_p - math.log2(21.0), 2),
        "cl_hyp_2d_divisor_bits": round(log2_p, 2),
        "cl_wesolowski_asymp_p1_bits": round(log2_p, 2),
        "q_grover_E3_bits": round(log2_p - 0.5 * math.log2(21.0), 2),
        "q_tani_wesolowski_asymp_p23_bits": round((2.0 / 3.0) * log2_p, 2),
        "full_mixing_steps_min": math.ceil(log2_mass_unor / 3.0),
    }


def generate_h5_walk_instance(F: core.Fp2, domain: str, walk_steps: int):
    """Deterministically sample a smooth non-backtracking Ferrari (2,2)-walk from E_0^2."""
    for salt in range(1000):
        steps = deterministic_branch_stream(domain, walk_steps, 4, salt=salt)
        res = core.h5_walk_from_e0(F, steps)
        if res is None:
            continue
        a_pk, b_pk, _, _ = res
        dE = core.h5_delta_E(F, a_pk, b_pk)
        tm = core.h5_tau_mod(F, a_pk, b_pk)
        if F.is_zero(dE) or tm is None:
            continue
        canon = core.h5_canon_ab(F, a_pk, b_pk)
        commit = core.h5_path_commitment(F.p, steps)
        return {
            "walk_steps_after_glue": walk_steps,
            "total_22_isogeny_steps": walk_steps + 1,
            "a_pk": fp2_to_list(a_pk),
            "b_pk": fp2_to_list(b_pk),
            "tau_mod_pk": [fp2_to_list(tm[0]), fp2_to_list(tm[1])],
            "canon_unoriented_ab": [fp2_to_list(canon[0]), fp2_to_list(canon[1])],
            "delta_E_nonzero": True,
            "secret_path_sha256": commit,
            "commitment_format": "SHA256('H5-FERRARI-PATH-V1|p=<dec>|glue=E0xE0->(-7744/9261,234256/194481)|steps=<s0,s1,...>')",
        }
    raise RuntimeError(f"Failed to generate smooth H_5 walk for {domain}")


def generate_h7_walk_instance(F: core.Fp2, domain: str, walk_steps: int):
    """Deterministically sample a smooth non-backtracking WHT-16 (2,2,2)-walk from E_0^3."""
    for salt in range(1000):
        exit_idx = 2 + (salt % 6)
        steps = deterministic_branch_stream(domain, walk_steps, 8, salt=salt)
        u_pk = core.h7_walk_from_e03(F, exit_idx, steps)
        if u_pk is None:
            continue
        ok4 = core.h7_check_4eq(F, u_pk)
        ok10 = core.h7_check_full10(F, u_pk)
        n_van = core.h7_count_zero_thetas(F, u_pk)
        if not (ok4 and ok10) or (F.p > 200 and n_van != 0):
            continue
        dig = core.h7_vertex_digest_sp6(F, u_pk)
        dig_sha = hashlib.sha256(repr(dig).encode("ascii")).hexdigest()
        commit = core.h7_path_commitment(F.p, exit_idx, steps)
        return {
            "walk_steps_after_step0": walk_steps,
            "total_222_isogeny_steps": walk_steps + 1,
            "u_pk": [fp2_to_list(c) for c in u_pk],
            "check_4eq": ok4,
            "check_full10": ok10,
            "vanishing_even_thetas": n_van,
            "sp6_vertex_digest_sha256": dig_sha,
            "secret_path_sha256": commit,
            "commitment_format": "SHA256('H7-WHT16-WALK-V1|p=<dec>|start=E0^3|step0=<2..7>|steps=<b0,b1,...>')",
        }
    raise RuntimeError(f"Failed to generate smooth H_7 walk for {domain}")


def describe_prime(p: int):
    v2 = ((p + 1) & -(p + 1)).bit_length() - 1
    cof = (p + 1) >> v2
    return {
        "p_dec": str(p),
        "p_hex": hex(p),
        "bit_length": p.bit_length(),
        "form_c_2f_m1": f"{cof} * 2^{v2} - 1",
        "cofactor_c": str(cof),
        "v2_p_plus_1": v2,
        "p_mod_4": p % 4,
        "p_mod_5": p % 5,
        "p_mod_7": p % 7,
        "p_mod_8": p % 8,
        "p_mod_9": p % 9,
        "certified_prime_mr64": core.is_probable_prime(p, rounds=64),
    }


def main():
    t0 = time.perf_counter()
    print("=" * 78)
    print("Track Z16 — Generating Reproducible Darmstadt-Style Cryptanalysis Challenges")
    print("=" * 78)

    h5_challenges = []
    print("\n[1/3] Generating H_5 (O_5-RM Genus-2 Ferrari (2,2)-walk) Challenge Ladder...")
    for cid, bits, fixed_p, tier, l_full, l_toy in H5_LADDER_SPECS:
        ts = time.perf_counter()
        p = fixed_p if fixed_p is not None else core.find_prime_for_h5(bits)
        assert p.bit_length() == bits and core.is_probable_prime(p, 64)
        assert p % 4 == 3 and p % 5 in (1, 4)
        F = core.Fp2(p)
        a1, b1, t_split = core.h5_e0_glue_point(F)
        main_inst = generate_h5_walk_instance(F, f"Z16|H5|MAIN|{cid}|p={p}", l_full)
        entry = {
            "challenge_id": cid,
            "variety": "H_5",
            "genus": 2,
            "rm_ring": "O_5 = Z[(1+sqrt(5))/2]",
            "tier": tier,
            "challenge_statement": (
                "Find an O_5-linear isogeny E_0^2 -> A_pk or a non-scalar "
                "O_5-linear endomorphism of A_pk"
            ),
            "prime": describe_prime(p),
            "starting_variety": {
                "base": "E_0^2 where E_0: y^2 = x^3 + x over F_{p^2} = F_p[i], Phi = [[0,1],[1,-1]]",
                "gluing_step0_a1": fp2_to_list(a1),
                "gluing_step0_b1": fp2_to_list(b1),
                "gluing_step0_t_split": fp2_to_list(t_split),
            },
            "security_estimates": h5_security_metrics(p),
            "public_challenge": main_inst,
        }
        if l_toy is not None:
            toy_inst = generate_h5_walk_instance(F, f"Z16|H5|TOY_BOUNDED|{cid}|p={p}", l_toy)
            toy_inst["scope_warning"] = (
                f"Bounded-depth toy regression instance (L_toy={l_toy} < full_mixing={l_full}) "
                f"solvable in seconds via MITM; the official public_challenge above uses full "
                f"Ramanujan mixing L={l_full}."
            )
            entry["bounded_toy_subchallenge"] = toy_inst
        h5_challenges.append(entry)
        dt = (time.perf_counter() - ts) * 1000.0
        print(
            f"  {cid:8s} | {bits:3d}b | p={str(p)[:18]:18s}.. | L={l_full:3d} "
            f"| Cl-MITM={entry['security_estimates']['cl_mitm_unoriented_bits']:6.1f}b "
            f"| Cl-Wes={entry['security_estimates']['cl_wesolowski_asymp_p23_bits']:6.1f}b "
            f"| sha256={main_inst['secret_path_sha256'][:12]}.. ({dt:6.1f} ms)"
        )

    h7_challenges = []
    print("\n[2/3] Generating H_7 (O_7^+-RM Genus-3 WHT-16 (2,2,2)-walk) Challenge Ladder...")
    for cid, bits, fixed_p, tier, l_full, l_toy in H7_LADDER_SPECS:
        ts = time.perf_counter()
        p = fixed_p if fixed_p is not None else core.find_prime_for_h7(bits, inert=True)
        assert p.bit_length() == bits and core.is_probable_prime(p, 64)
        assert p % 8 == 7
        F = core.Fp2(p)
        u0, _ = core.h7_e03_start_and_step0(F)
        main_inst = generate_h7_walk_instance(F, f"Z16|H7|MAIN|{cid}|p={p}", l_full)
        entry = {
            "challenge_id": cid,
            "variety": "H_7",
            "genus": 3,
            "rm_ring": "O_7^+ = Z[2*cos(2*pi/7)], alpha^3 + alpha^2 - 2*alpha - 1 = 0",
            "tier": tier,
            "challenge_statement": (
                "Find an O_7^+-linear isogeny E_0^3 -> A_pk or a non-scalar "
                "O_7^+-linear endomorphism of A_pk"
            ),
            "prime": describe_prime(p),
            "starting_variety": {
                "base": "E_0^3 where E_0: y^2 = x^3 + x over F_{p^2} = F_p[i], Phi_7^orth = [[-1,1,0],[1,0,1],[0,1,0]]",
                "u0_e03": [fp2_to_list(c) for c in u0],
            },
            "security_estimates": h7_security_metrics(p),
            "public_challenge": main_inst,
        }
        if l_toy is not None:
            toy_inst = generate_h7_walk_instance(F, f"Z16|H7|TOY_BOUNDED|{cid}|p={p}", l_toy)
            toy_inst["scope_warning"] = (
                f"Bounded-depth toy regression instance (L_toy={l_toy} < full_mixing={l_full}) "
                f"solvable in seconds via MITM; the official public_challenge above uses full "
                f"Ramanujan mixing L={l_full}."
            )
            entry["bounded_toy_subchallenge"] = toy_inst
        h7_challenges.append(entry)
        dt = (time.perf_counter() - ts) * 1000.0
        print(
            f"  {cid:8s} | {bits:3d}b | p={str(p)[:18]:18s}.. | L={l_full:3d} "
            f"| 4eq={main_inst['check_4eq']} full10={main_inst['check_full10']} van={main_inst['vanishing_even_thetas']} "
            f"| Cl-MITM={entry['security_estimates']['cl_mitm_unoriented_bits']:6.1f}b "
            f"| Cl-Wes={entry['security_estimates']['cl_wesolowski_asymp_p1_bits']:6.1f}b "
            f"| sha256={main_inst['secret_path_sha256'][:12]}.. ({dt:6.1f} ms)"
        )

    print("\n[3/3] Generating Exhaustive Small-Prime Calibration Instances...")
    cal_h5 = []
    for p in H5_CALIBRATION_PRIMES:
        F = core.Fp2(p)
        l_cal = max(4, math.ceil(math.log2(max(4, (p - 1) ** 2 // 120)) / 2.0) + 2)
        inst = generate_h5_walk_instance(F, f"Z16|CAL|H5|p={p}", l_cal)
        cal_h5.append({
            "challenge_id": f"H5-CAL-p{p}",
            "prime": describe_prime(p),
            "eichler_mass_oriented": round((p - 1) ** 2 / 60.0, 4),
            "eichler_mass_unoriented": round((p - 1) ** 2 / 120.0, 4),
            "public_challenge": inst,
        })
    cal_h7 = []
    for p in H7_CALIBRATION_PRIMES:
        F = core.Fp2(p)
        inert = (p % 7) in (2, 3, 4, 5)
        mass_unor = (p ** 3 - 1) / 252.0 if inert else ((p - 1) ** 3) / 252.0
        l_cal = max(4, math.ceil(math.log2(max(8, mass_unor)) / 3.0) + 1)
        inst = generate_h7_walk_instance(F, f"Z16|CAL|H7|p={p}", l_cal)
        cal_h7.append({
            "challenge_id": f"H7-CAL-p{p}",
            "prime": describe_prime(p),
            "p_splitting_in_O7": "inert" if inert else "split",
            "eichler_mass_oriented": round(mass_unor * 3.0, 4),
            "eichler_mass_unoriented": round(mass_unor, 4),
            "public_challenge": inst,
        })
    print(f"  Generated {len(cal_h5)} H_5 and {len(cal_h7)} H_7 exhaustive calibration instances.")

    suite = {
        "suite_name": "Humbert254 External Cryptanalysis Challenge Suite (Track Z16, v1.0)",
        "generated_by": "generate_cryptanalysis_challenges.py (deterministic, zero external deps)",
        "policy": (
            "Public challenge file contains ZERO secret walk indices. Every instance commits "
            "the SHA-256 digest of its canonical walk from E_0^g; any valid O_F-linear isogeny "
            "E_0^g -> A_pk or verified non-scalar O_F-linear endomorphism of A_pk counts as a "
            "full break regardless of whether it equals the committed path."
        ),
        "h5_challenges": h5_challenges,
        "h7_challenges": h7_challenges,
        "calibration_small_primes": {
            "h5": cal_h5,
            "h7": cal_h7,
        },
    }

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(suite, indent=2) + "\n")
    dt_tot = time.perf_counter() - t0
    print(f"\nSaved {OUT_PATH} ({OUT_PATH.stat().st_size:,} bytes) in {dt_tot:.2f}s. ZERO errors.")


if __name__ == "__main__":
    main()
