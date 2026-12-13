#!/usr/bin/env python3
"""
quantum_cost_model.py
Track Z4 (PQC v6) — Concrete NIST Quantum Security Evaluation
(T-Count, G-Cost, DW-Cost, Active Volume, MAXDEPTH, Logical Qubits,
 Classical vOW, Gate-Model QRAM vs. Free-QRAM, and Exact Dickman/HT Smoothness).

Compares:
  - Genus 1: SQIsign-251 (NIST R2 L1), SQIsign-384 (post-Wesolowski Cl-128),
             SQIsign-576 (post-Wesolowski Q-Tani-128 ref)
  - Genus 2 (H_5): HumbertSign P136_C115 (retired), P208_C3 (v3 Prof A),
                   P251_C5 (v3 Prof B), P288 (Q-Tani-128 target)
  - Genus 3 (H_7): Humbert7Sign P130_C11 (Cl-128), P194_C19 (Q-Tani-128),
                   P256 (Codim-1 Grover-128 conservative)

All field-operation counts for g=2 (t2_ferrari.rs, kani4d_verifier.rs) and
g=3 (rust_o7_bridge/src/main.rs, rust_kani6d/src/kani6d.rs) are audited
directly from the workspace Rust implementations; g=1 counts follow
Costello-Longa-Naehrig (CRYPTO 2016), Jaques-Schanck (CRYPTO 2019), and the
SQIsign NIST Round 2 specification.

Reversible quantum arithmetic follows:
  - Roetteler-Naehrig-Svore-Lauter (ASIACRYPT 2017) [RNSL17]
  - Gidney (Quantum 2018, 4 T-gates / Toffoli w/ meas.-assisted uncompute)
  - Haner-Jaques-Naehrig-Roetteler-Soeken (PQCrypto 2020) [HJNRS20]
  - Banegas-Bernstein-van Hoof-Lange (TCHES 2021) [BBvHL21]
  - Jaques-Schanck (CRYPTO 2019) [JS19] & Jaques-Schrottenloher (SAC 2020) [JSc20]
  - Jaques-Naehrig-Roetteler-Virdia (EUROCRYPT 2020) [JNRV20] for AES-128 MAXDEPTH

Zero external dependencies (Python 3 stdlib only). Deterministic and reproducible.
"""

from __future__ import annotations

import json
import math
import os
from dataclasses import dataclass, asdict
from typing import Dict, List, Optional, Tuple


# ============================================================================
# 1. Exact Dickman-de Bruijn rho(u) & Hildebrand-Tenenbaum Saddle Point
# ============================================================================

class DickmanEngine:
    """High-precision numerical Dickman rho(u) computed directly in log-space via the
    exact integral identity:
         u * rho(u) = int_{u-1}^{u} rho(t) dt   for u > 1,
    anchored analytically by rho(u) = 1 on [0,1] and rho(u) = 1 - ln(u) on [1,2].
    Working in log-space (log-sum-exp) eliminates float64 underflow up to u = 100+.
    """

    def __init__(self, u_max: float = 80.0, steps_per_unit: int = 500):
        self.u_max = u_max
        self.spu = steps_per_unit
        n = int(u_max * steps_per_unit)
        h = 1.0 / steps_per_unit
        ln_rho = [0.0] * (n + 1)
        for i in range(steps_per_unit + 1, 2 * steps_per_unit + 1):
            ln_rho[i] = math.log(1.0 - math.log(i * h))

        # For u > 2, maintain sliding trapezoidal integral of exp(ln_rho[j] - shift)
        # over j in [i - spu, i - 1]:
        #   (u - h/2) * rho(u) = (h/2)*rho(u-1) + h * sum_{j=i-spu+1}^{i-1} rho(j*h)
        # Note: exact trapezoidal rule on [u-1, u] is:
        #   (h/2)*rho(u-1) + h*sum_{j=i-spu+1}^{i-1} rho(j*h) + (h/2)*rho(u) = u*rho(u)
        # => (u - h/2)*rho(u) = (h/2)*rho(u-1) + h*sum_{j=i-spu+1}^{i-1} rho(j*h).
        # Because rho is strictly decreasing, shift by max_val = ln_rho[i - spu]!
        for i in range(2 * steps_per_unit + 1, n + 1):
            u = i * h
            j0 = i - steps_per_unit
            shift = ln_rho[j0]
            acc = 0.5 * 1.0  # (h/2) * exp(ln_rho[j0] - shift)
            for j in range(j0 + 1, i):
                acc += math.exp(ln_rho[j] - shift)
            # Multiply by h / (u - 0.5*h)
            ln_rho[i] = shift + math.log(acc * h / (u - 0.5 * h))

        self._ln_rho = ln_rho

    def ln_rho(self, u: float) -> float:
        if u <= 1.0:
            return 0.0
        if u <= 2.0:
            return math.log(1.0 - math.log(u))
        pos = u * self.spu
        idx = int(pos)
        if idx >= len(self._ln_rho) - 1:
            # de Bruijn asymptotic formula for u > u_max
            lu = math.log(u)
            llu = math.log(lu)
            return -u * (lu + llu - 1.0 + (llu - 1.0) / lu)
        frac = pos - idx
        return self._ln_rho[idx] * (1.0 - frac) + self._ln_rho[idx + 1] * frac

    def rho(self, u: float) -> float:
        return math.exp(self.ln_rho(u))

    def log2_rho(self, u: float) -> float:
        return self.ln_rho(u) / math.log(2.0)

    def self_test(self) -> Dict[str, float]:
        refs = {
            2: 0.3068528194400547,
            3: 0.0486083882911316,
            4: 0.0049109256477608,
            5: 0.0003547247004560,
            6: 1.96496963539553e-5,
            10: 2.77017183772596e-11,
        }
        errs = {}
        for u, ref in refs.items():
            got = self.rho(float(u))
            rel = abs(got - ref) / ref
            assert rel < 2e-4, f"Dickman rho({u}) mismatch: got {got}, ref {ref}, rel={rel}"
            errs[f"rho({u})_rel_err"] = rel
        # Monotonicity & no-underflow check at u = 50
        assert self.log2_rho(50.0) < self.log2_rho(20.0) < self.log2_rho(10.0) < 0.0
        return errs


def _sieve_primes(limit: int) -> List[int]:
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = bytearray(len(sieve[i * i : limit + 1 : i]))
    return [i for i, v in enumerate(sieve) if v]


_PRIME_CACHE: List[int] = []


def primes_up_to(limit: int) -> List[int]:
    global _PRIME_CACHE
    if not _PRIME_CACHE or _PRIME_CACHE[-1] < limit:
        _PRIME_CACHE = _sieve_primes(max(limit, 1 << 21))
    # Binary search upper bound
    lo, hi = 0, len(_PRIME_CACHE)
    while lo < hi:
        mid = (lo + hi) // 2
        if _PRIME_CACHE[mid] <= limit:
            lo = mid + 1
        else:
            hi = mid
    return _PRIME_CACHE[:lo]


def psi_hildebrand_tenenbaum_log2(log2_x: float, B: int) -> Tuple[float, float]:
    """Exact Hildebrand-Tenenbaum (1986, Theorem 1) saddle-point formula for log2(Psi(X, B)).
    Returns (log2_Psi, saddle_alpha). Used to cross-verify Dickman rho(u) at finite B.
    """
    ln_x = log2_x * math.log(2.0)
    ps = primes_up_to(B)
    lps = [math.log(p) for p in ps]

    def phi1(a: float) -> float:
        s = 0.0
        for lp in lps:
            pa = math.exp(a * lp)
            s += lp / (pa - 1.0)
        return s

    lo, hi = 1e-4, 1.5
    while phi1(hi) > ln_x:
        hi *= 2.0
    while phi1(lo) < ln_x:
        lo *= 0.5
    for _ in range(55):
        mid = 0.5 * (lo + hi)
        if phi1(mid) > ln_x:
            lo = mid
        else:
            hi = mid
    a = 0.5 * (lo + hi)
    ln_zeta = 0.0
    phi2 = 0.0
    for lp in lps:
        pa = math.exp(a * lp)
        ln_zeta -= math.log(1.0 - 1.0 / pa)
        phi2 += pa * (lp * lp) / ((pa - 1.0) ** 2)
    ln_psi = a * ln_x + ln_zeta - math.log(a * math.sqrt(2.0 * math.pi * phi2))
    return ln_psi / math.log(2.0), a


# ============================================================================
# 2. Candidate Parameter Definitions (Exact Certified Primes)
# ============================================================================

@dataclass(frozen=True)
class Candidate:
    name: str
    family: str          # "SQIsign" (g=1), "HumbertSign" (g=2), "Humbert7Sign" (g=3)
    genus: int
    c_cofactor: int
    f_exp: int
    bits: int
    log2_p: float
    p_mod_3: int
    v3_order: int        # v3(p+1) if p==2 mod 3 else v3(p-1)
    mass_denom: float    # |V_g| = p^g / mass_denom (unoriented)
    locus_type: str      # "DG" (F_p-rational) or "CS" (split E x E)
    locus_const: float   # Hit probability delta_g = locus_const / p^{g/2} (DG) or locus_const / p (CS)
    locus_exp: float     # Exponent of p in 1/delta_g: 0.5 (g=1 DG), 1.0 (g=2 CS), 1.5 (g=3 DG)
    wire_pk_sig_B: Optional[int]
    status_note: str


def make_candidate(
    name: str, family: str, genus: int, c: int, f: int,
    wire_B: Optional[int], status_note: str
) -> Candidate:
    p = c * (1 << f) - 1
    bits = p.bit_length()
    lp = math.log2(p)
    pm3 = p % 3
    if pm3 == 2:
        t, v3 = p + 1, 0
        while t % 3 == 0:
            t //= 3
            v3 += 1
    else:
        t, v3 = p - 1, 0
        while t % 3 == 0:
            t //= 3
            v3 += 1

    if genus == 1:
        # |V_1| = (p-1)/12; |V_1(F_p)| ~ 1.0 * sqrt(p) (Track R Table 1.3: 0.81..0.94 sqrt(p))
        # => delta_1 = 12 / sqrt(p)
        mass_denom = 12.0
        locus_type, locus_const, locus_exp = "DG", 12.0, 0.5
    elif genus == 2:
        # Unoriented H_5: |V_2| = (p-1)^2 / 120; split locus E x E has |S_2| = (p-1)/12
        # => exact delta_2 = 10 / p (Track R/T)
        mass_denom = 120.0
        locus_type, locus_const, locus_exp = "CS", 10.0, 1.0
    elif genus == 3:
        # Unoriented H_7: |V_3| ~ p^3 / 252; F_p-rational locus |V_3(F_p)| ~ 0.1 * p^{3/2}
        # => delta_3^DG ~ 25 / p^{3/2} (conservative upper bound on target density!)
        mass_denom = 252.0
        locus_type, locus_const, locus_exp = "DG", 25.0, 1.5
    else:
        raise ValueError(genus)

    return Candidate(
        name=name, family=family, genus=genus, c_cofactor=c, f_exp=f,
        bits=bits, log2_p=lp, p_mod_3=pm3, v3_order=v3,
        mass_denom=mass_denom, locus_type=locus_type,
        locus_const=locus_const, locus_exp=locus_exp,
        wire_pk_sig_B=wire_B, status_note=status_note,
    )


CANDIDATES: List[Candidate] = [
    # Genus 1 (SQIsign)
    make_candidate("SQIsign-251", "SQIsign", 1, 5, 248, 213, "NIST R2 Level I prime (p1973)"),
    make_candidate("SQIsign-384", "SQIsign", 1, 69, 377, 320, "Post-Wesolowski Cl-128 (384b; NIST R2 L3 is 65*2^376-1=383b)"),
    make_candidate("SQIsign-576", "SQIsign", 1, 69, 569, 416, "Post-Wesolowski Q-Tani-128 ref (576b)"),
    # Genus 2 (HumbertSign H_5)
    make_candidate("HumbertSign-P136", "HumbertSign", 2, 115, 129, 207, "Retired v2 prototype (broken by Gen. Wesolowski)"),
    make_candidate("HumbertSign-P208_C3", "HumbertSign", 2, 3, 206, 306, "v3 Profile A (const 306B, 0-table cbrt, HD)"),
    make_candidate("HumbertSign-P251_C5", "HumbertSign", 2, 5, 248, 371, "v3 Profile B (SQIsign-I prime parity, 371B)"),
    make_candidate("HumbertSign-P288", "HumbertSign", 2, 875, 278, 419, "Q-Tani-Wes 128b target (288b split O_5)"),
    # Genus 3 (Humbert7Sign H_7)
    make_candidate("Humbert7Sign-P130_C11", "Humbert7Sign", 3, 11, 126, 298, "Track U Cl-128 prime (298B moduli / 799B P^7)"),
    make_candidate("Humbert7Sign-P194_C19", "Humbert7Sign", 3, 19, 189, 430, "Track U Q-Tani-128 prime (430B moduli / 1163B P^7)"),
    make_candidate("Humbert7Sign-P256", "Humbert7Sign", 3, 321, 247, 560, "Codim-1 Grover-128 conservative H_7 prime"),
]


# ============================================================================
# 3. Exact Reversible Quantum Arithmetic Models (Fp and Fp2)
# ============================================================================

@dataclass
class GateCost:
    toffoli: float       # Logical Toffoli (or logical-AND compute+uncompute pair)
    t_count: float       # T-gates (4 * toffoli via Gidney18/HJNRS20; 7x noted separately)
    total_gates: float   # Clifford+T total gates (~3.75 * t_count = 15 * toffoli)
    t_depth: float       # T-gate critical-path depth
    full_depth: float    # Full Clifford+T critical-path depth (~4 * t_depth)
    ancilla_qubits: float  # Peak working ancillas for this primitive


def fp_primitive_costs(b: int, arch: str) -> Dict[str, GateCost]:
    """Reversible quantum arithmetic costs over F_p (b-bit prime).

    Two standard literature architectures:
      - "compact_mont": Haner-Jaques-Naehrig-Roetteler-Soeken (PQCrypto 2020) [HJNRS20]
          Montgomery multiplication with Gidney (2018) adders & carry-save accumulation,
          Kaliski binary GCD inversion. Optimizes logical qubit width W = O(b).
      - "low_depth_barrett": Depth-optimized Wallace-tree + carry-lookahead (Draper06)
          Barrett modular multiplication. Minimizes G-cost = (T^2 * D * C)/MAXDEPTH
          under NIST MAXDEPTH constraints (strictest lower bound on security!).

    Conventions (Gidney 2018 / JNRV20 / HJNRS20):
      - 1 logical-AND pair (compute + measurement-assisted uncompute) = 4 T-gates,
        ~15 total Clifford+T gates, T-depth 1, full depth ~4.
      - Standard unitary Toffoli without measurement uncompute is 7/4 = 1.75x (+0.81 bits).
    """
    lgb = math.log2(max(2, b))

    def mk(toff: float, t_dep: float, anc: float) -> GateCost:
        tc = 4.0 * toff
        return GateCost(
            toffoli=toff,
            t_count=tc,
            total_gates=3.75 * tc,   # 15 Clifford+T per Toffoli (HJNRS20 / Gidney18)
            t_depth=t_dep,
            full_depth=4.0 * t_dep,
            ancilla_qubits=anc,
        )

    if arch == "compact_mont":
        # HJNRS20 Table 1:
        #   AddMod:  4b Toffolis, T-depth 4b (ripple) or 8*lg(b) (CLA); use CSA/CLA hybrid 8*lg(b) for depth fairness
        #   MulMod:  4b^2 + 8b Toffolis (out-of-place Montgomery), T-depth 2b + 4*lg(b) (CSA accumulation)
        #   SqrMod:  3b^2 + 6b Toffolis, T-depth 2b + 4*lg(b)
        #   InvMod:  32b^2 Toffolis (Kaliski binary GCD), T-depth 8b * lg(b) (CLA per step)
        add_fp = mk(4.0 * b, 8.0 * lgb, 2.0 * b)
        mul_fp = mk(4.0 * b * b + 8.0 * b, 2.0 * b + 4.0 * lgb, 3.0 * b)
        sqr_fp = mk(3.0 * b * b + 6.0 * b, 2.0 * b + 4.0 * lgb, 3.0 * b)
        inv_fp = mk(32.0 * b * b, 8.0 * b * lgb, 6.0 * b)
    elif arch == "low_depth_barrett":
        # Depth-optimized attacker under MAXDEPTH:
        #   AddMod (Draper CLA):  8b Toffolis, T-depth 4*lg(b)
        #   MulMod (Barrett = 3 Wallace-tree mults + 2 CLA subs):
        #     6b^2 + 16b Toffolis, T-depth 22*lg(b), width ~4b^2 ancillas during product
        #   SqrMod:  5b^2 + 12b Toffolis, T-depth 20*lg(b)
        #   InvMod (Kaliski binary GCD with CLA): 32b^2 Toffolis, T-depth 8b * lg(b)
        add_fp = mk(8.0 * b, 4.0 * lgb, 4.0 * b)
        mul_fp = mk(6.0 * b * b + 16.0 * b, 22.0 * lgb, 4.0 * b * b)
        sqr_fp = mk(5.0 * b * b + 12.0 * b, 20.0 * lgb, 4.0 * b * b)
        inv_fp = mk(32.0 * b * b, 8.0 * b * lgb, 6.0 * b)
    else:
        raise ValueError(arch)

    return {"A_p": add_fp, "M_p": mul_fp, "S_p": sqr_fp, "I_p": inv_fp}


def fp2_primitive_costs(cand: Candidate, arch: str) -> Dict[str, GateCost]:
    """Reversible quantum arithmetic costs over F_{p^2} = F_p[i]/(i^2+1),
    matching fp4_limb.rs exact algorithms for add, Karatsuba mul, sqr, inv, sqrt, cbrt.
    """
    b = cand.bits
    fp = fp_primitive_costs(b, arch)
    Ap, Mp, Sp, Ip = fp["A_p"], fp["M_p"], fp["S_p"], fp["I_p"]

    def combine_serial(items: List[Tuple[int, GateCost]], par_anc_mult: float = 1.0) -> GateCost:
        return GateCost(
            toffoli=sum(n * g.toffoli for n, g in items),
            t_count=sum(n * g.t_count for n, g in items),
            total_gates=sum(n * g.total_gates for n, g in items),
            t_depth=sum(n * g.t_depth for n, g in items),
            full_depth=sum(n * g.full_depth for n, g in items),
            ancilla_qubits=max(g.ancilla_qubits for _, g in items) * par_anc_mult,
        )

    # Fp2::add / sub: 2 Fp adds in parallel (depth 1 A_p)
    A2 = GateCost(
        toffoli=2 * Ap.toffoli, t_count=2 * Ap.t_count, total_gates=2 * Ap.total_gates,
        t_depth=Ap.t_depth, full_depth=Ap.full_depth, ancilla_qubits=2 * Ap.ancilla_qubits,
    )
    # Fp2::mul (Karatsuba, fp4_limb.rs:860): 3 M_p + 5 A_p; 3 M_p parallel -> depth 1 M_p + 2 A_p
    M2 = GateCost(
        toffoli=3 * Mp.toffoli + 5 * Ap.toffoli,
        t_count=3 * Mp.t_count + 5 * Ap.t_count,
        total_gates=3 * Mp.total_gates + 5 * Ap.total_gates,
        t_depth=Mp.t_depth + 2 * Ap.t_depth,
        full_depth=Mp.full_depth + 2 * Ap.full_depth,
        ancilla_qubits=3 * Mp.ancilla_qubits + 4 * b,
    )
    # Fp2::sqr (fp4_limb.rs:880): 2 M_p + 3 A_p; 2 M_p parallel -> depth 1 M_p + 1 A_p
    S2 = GateCost(
        toffoli=2 * Mp.toffoli + 3 * Ap.toffoli,
        t_count=2 * Mp.t_count + 3 * Ap.t_count,
        total_gates=2 * Mp.total_gates + 3 * Ap.total_gates,
        t_depth=Mp.t_depth + Ap.t_depth,
        full_depth=Mp.full_depth + Ap.full_depth,
        ancilla_qubits=2 * Mp.ancilla_qubits + 4 * b,
    )
    # Fp2::mul by F_p scalar (M_{2x1}): 2 M_p in parallel
    M21 = GateCost(
        toffoli=2 * Mp.toffoli, t_count=2 * Mp.t_count, total_gates=2 * Mp.total_gates,
        t_depth=Mp.t_depth, full_depth=Mp.full_depth, ancilla_qubits=2 * Mp.ancilla_qubits,
    )
    # Fp2::inv (fp4_limb.rs:898): 2 S_p (par) + 1 A_p + 1 I_p + 2 M_p (par)
    I2 = GateCost(
        toffoli=2 * Sp.toffoli + Ap.toffoli + Ip.toffoli + 2 * Mp.toffoli,
        t_count=2 * Sp.t_count + Ap.t_count + Ip.t_count + 2 * Mp.t_count,
        total_gates=2 * Sp.total_gates + Ap.total_gates + Ip.total_gates + 2 * Mp.total_gates,
        t_depth=Sp.t_depth + Ap.t_depth + Ip.t_depth + Mp.t_depth,
        full_depth=Sp.full_depth + Ap.full_depth + Ip.full_depth + Mp.full_depth,
        ancilla_qubits=max(Ip.ancilla_qubits, 2 * Mp.ancilla_qubits) + 4 * b,
    )
    # Fp2::sqrt (fp4_limb.rs:909, p == 3 mod 4):
    #   norm (2 S_p + 1 A_p), pow_pp1d4 (~b S_p + hw(c) M_p), u = (c0+r)/2,
    #   pow_pm3d4 (~b S_p + 11 M_p), final 4 M_p + 2 S_p.
    #   Two inherently sequential b-step exponentiations => depth ~ 2b * S_p!
    hw_c = bin(cand.c_cofactor).count("1")
    n_sq_sqrt = 2 * b + 4
    n_mul_sqrt = hw_c + 15
    SQRT2 = GateCost(
        toffoli=n_sq_sqrt * Sp.toffoli + n_mul_sqrt * Mp.toffoli + 6 * Ap.toffoli,
        t_count=n_sq_sqrt * Sp.t_count + n_mul_sqrt * Mp.t_count + 6 * Ap.t_count,
        total_gates=n_sq_sqrt * Sp.total_gates + n_mul_sqrt * Mp.total_gates + 6 * Ap.total_gates,
        t_depth=(2 * b + 1) * Sp.t_depth + (hw_c + 12) * Mp.t_depth + 4 * Ap.t_depth,
        full_depth=(2 * b + 1) * Sp.full_depth + (hw_c + 12) * Mp.full_depth + 4 * Ap.full_depth,
        ancilla_qubits=2 * Mp.ancilla_qubits + 8 * b,
    )
    # Fp2::cbrt_with_inv (fp4_limb.rs:1408 for p==2 mod 3, :1735 for p==1 mod 3):
    #   norm_fp + Fp exp (~b S_p + ~0.1b..0.25b M_p) + cyclotomic Fp2 exp (~b*(S_p+M_p) + (b/16)*M2)
    extra_fp_m = int(0.06 * b) if cand.p_mod_3 == 2 else int(0.25 * b)
    cyc_m2 = max(4, b // 16 + 4)
    n_sq_cb = 2 * b + 4
    n_mul_cb = b + extra_fp_m + 3 * cyc_m2 + 12
    CBRT2 = GateCost(
        toffoli=n_sq_cb * Sp.toffoli + n_mul_cb * Mp.toffoli + (3 * b + 5 * cyc_m2) * Ap.toffoli,
        t_count=n_sq_cb * Sp.t_count + n_mul_cb * Mp.t_count + (3 * b + 5 * cyc_m2) * Ap.t_count,
        total_gates=n_sq_cb * Sp.total_gates + n_mul_cb * Mp.total_gates + (3 * b + 5 * cyc_m2) * Ap.total_gates,
        t_depth=b * Sp.t_depth + (extra_fp_m + b + cyc_m2 + 4) * Mp.t_depth + 2 * b * Ap.t_depth,
        full_depth=b * Sp.full_depth + (extra_fp_m + b + cyc_m2 + 4) * Mp.full_depth + 2 * b * Ap.full_depth,
        ancilla_qubits=3 * Mp.ancilla_qubits + 10 * b,
    )

    return {
        "A_p": Ap, "M_p": Mp, "S_p": Sp, "I_p": Ip,
        "A_2": A2, "M_2": M2, "S_2": S2, "M_21": M21,
        "I_2": I2, "SQRT_2": SQRT2, "CBRT_2": CBRT2,
    }


# ============================================================================
# 4. Exact Balanced-Tree DP & Audited Codebase / Attacker-Optimal Oracles
# ============================================================================

def exact_balanced_tree_counts(n_steps: int, c_dbl: float, c_push: float) -> Tuple[int, int]:
    """Exact optimal dynamic programming (dbl_count, push_count) for an n_steps-step
    balanced isogeny tree (SIDH / SQIsign / 2D-theta / 4D-Kani / 6D-Kani).
    Returns exact counts of (point_doublings, point_evaluations) per single kernel generator.
    """
    if n_steps <= 1:
        return (0, 0)
    dp_cost = [0.0] * (n_steps + 1)
    dp_dbl = [0] * (n_steps + 1)
    dp_push = [0] * (n_steps + 1)
    for m in range(2, n_steps + 1):
        best = None
        for k in range(1, m):
            # k doublings to push right subtree of size (m-k), (m-k) pushes to advance left subtree of size k
            d = dp_dbl[k] + dp_dbl[m - k] + k
            p = dp_push[k] + dp_push[m - k] + (m - k)
            cost = c_dbl * d + c_push * p
            if best is None or cost < best[0]:
                best = (cost, d, p)
        dp_cost[m], dp_dbl[m], dp_push[m] = best
    return (dp_dbl[n_steps], dp_push[n_steps])


def audit_single_step_kernels(cand: Candidate, arch: str) -> Dict[str, Dict[str, float]]:
    """Exact audited single-step costs for EVERY kernel in our codebase + g=1 literature."""
    ops = fp2_primitive_costs(cand, arch)
    M2, S2, A2, M21, I2 = ops["M_2"], ops["S_2"], ops["A_2"], ops["M_21"], ops["I_2"]
    SQRT2, CBRT2, Ip = ops["SQRT_2"], ops["CBRT_2"], ops["I_p"]

    def tally(counts: Dict[str, float], crit_depth_t: float, crit_depth_full: float, width_q: float) -> Dict[str, float]:
        toff = sum(v * ops[k].toffoli for k, v in counts.items())
        tc = sum(v * ops[k].t_count for k, v in counts.items())
        tg = sum(v * ops[k].total_gates for k, v in counts.items())
        return {
            "counts": counts,
            "toffoli": toff,
            "t_count": tc,
            "total_gates": tg,
            "t_depth": crit_depth_t,
            "full_depth": crit_depth_full,
            "width_qubits": width_q,
            "log2_t_count": math.log2(max(1.0, tc)),
            "log2_total_gates": math.log2(max(1.0, tg)),
            "log2_t_depth": math.log2(max(1.0, crit_depth_t)),
            "log2_full_depth": math.log2(max(1.0, crit_depth_full)),
        }

    b = cand.bits
    res = {}

    # 1. g=1 CLN16 / SQIsign NIST R2: 2-isogeny (curve + eval) and Phi_2 walk step
    res["g1_cln16_2iso_step"] = tally(
        {"M_2": 2, "S_2": 2, "A_2": 6},
        crit_depth_t=M2.t_depth + S2.t_depth + 2 * A2.t_depth,
        crit_depth_full=M2.full_depth + S2.full_depth + 2 * A2.full_depth,
        width_q=12 * b + 2 * M2.ancilla_qubits,
    )
    res["g1_phi2_walk_step"] = tally(
        {"M_2": 5, "S_2": 3, "A_2": 14, "SQRT_2": 1},
        crit_depth_t=3 * M2.t_depth + SQRT2.t_depth + 4 * A2.t_depth,
        crit_depth_full=3 * M2.full_depth + SQRT2.full_depth + 4 * A2.full_depth,
        width_q=16 * b + SQRT2.ancilla_qubits,
    )

    # 2. g=2 t2_ferrari.rs exact audited step: ferrari_sorted_branches + t2_step_with_back
    #    Audited from t2_ferrari.rs lines 13-206:
    #      t2_step_with_back: 34M + 5S + 101A + 105 small-const + 1 INV_2
    #      r5_coeffs:          1M + 2S +   7A +  11 small-const
    #      deflate_quintic:    3M + 1S +   4A
    #      solve_quartic:     16M + 6 M_21 + 6S + 28A + 6 small-const + 1 SQRT_2 + 1 CBRT_2
    #                         + 1 sqrt_batch_2_with_prod_inv (= 2 SQRT_2 + 1 fused I_p ~ 2 SQRT_2 + 1 b-exp)
    #    Note: small-int mul_i64 costs ~2 A_2 in reversible circuits (shift-and-add by classical constant).
    res["g2_t2_ferrari_step"] = tally(
        {"M_2": 54, "M_21": 6, "S_2": 14, "A_2": 140 + 244, "I_2": 1, "SQRT_2": 3.5, "CBRT_2": 1},
        crit_depth_t=14 * M2.t_depth + I2.t_depth + 2 * SQRT2.t_depth + CBRT2.t_depth + 20 * A2.t_depth,
        crit_depth_full=14 * M2.full_depth + I2.full_depth + 2 * SQRT2.full_depth + CBRT2.full_depth + 20 * A2.full_depth,
        width_q=64 * b + CBRT2.ancilla_qubits,
    )

    # 3. g=2 kani4d_verifier.rs exact audited 0-sqrt generic step in P^15 (lines 1039-1338)
    #    Excludes balanced-tree doublings/pushes; includes 4x q->r doubling + 4x u_arr + batch_inv_32 + batch_inv_8 + eqs
    res["g2_kani4d_generic_step"] = tally(
        {"M_2": 413, "S_2": 223, "A_2": 896, "I_2": 2},
        crit_depth_t=10 * M2.t_depth + 2 * I2.t_depth + 16 * A2.t_depth,
        crit_depth_full=10 * M2.full_depth + 2 * I2.full_depth + 16 * A2.full_depth,
        width_q=16 * 12 * b + 16 * M2.ancilla_qubits,
    )
    # Full e_ver-step balanced-tree 4D-Kani verification audit (c_dbl=1.9, c_push=1.0 as in kani4d_verifier.rs:222)
    e_ver_4d = (b + 1) // 2 + 5
    kdbl, kpush = exact_balanced_tree_counts(e_ver_4d - 1, c_dbl=1.9, c_push=1.0)
    # Each 4-point doubling = 4*(32M+32S+128A); each 4-point push = 4*(16M+16S+128A); plus e_ver generic steps
    res["g2_kani4d_full_chain"] = tally(
        {
            "M_2": e_ver_4d * 413 + kdbl * 128 + kpush * 64,
            "S_2": e_ver_4d * 223 + kdbl * 128 + kpush * 64,
            "A_2": e_ver_4d * 896 + kdbl * 512 + kpush * 512,
            "I_2": e_ver_4d * 2,
        },
        crit_depth_t=e_ver_4d * (10 * M2.t_depth + 2 * I2.t_depth + 16 * A2.t_depth) + kdbl * (4 * M2.t_depth + 8 * A2.t_depth),
        crit_depth_full=e_ver_4d * (10 * M2.full_depth + 2 * I2.full_depth + 16 * A2.full_depth) + kdbl * (4 * M2.full_depth + 8 * A2.full_depth),
        width_q=16 * 12 * b + 16 * M2.ancilla_qubits,
    )

    # 4. g=2 DMPR24 projective 2D level-2 theta (2,2)-step in P^3 (attacker-optimal 0-sqrt, 0-inv!)
    #    theta2_codomain_0sqrt (12M + 12S + 32A) + 2 generators eval (8M + 8S + 32A)
    res["g2_dmpr24_theta2_step"] = tally(
        {"M_2": 20, "S_2": 20, "A_2": 64},
        crit_depth_t=4 * M2.t_depth + 8 * A2.t_depth,
        crit_depth_full=4 * M2.full_depth + 8 * A2.full_depth,
        width_q=4 * 12 * b + 4 * M2.ancilla_qubits,
    )

    # 5. g=3 rust_o7_bridge exact audited WHT-16 (2,2,2)-step in P^7 (lines 516-614)
    #    step_h7: 632M + 24S + 355A + 1 INV_2 + 1 INV_p + 7 SQRT_2 (parallelizable in quantum -> depth 1 SQRT_2!)
    res["g3_rust_o7_wht16_step"] = tally(
        {"M_2": 632, "S_2": 24, "A_2": 355, "I_2": 1, "I_p": 1, "SQRT_2": 7},
        crit_depth_t=8 * M2.t_depth + I2.t_depth + Ip.t_depth + SQRT2.t_depth + 16 * A2.t_depth,
        crit_depth_full=8 * M2.full_depth + I2.full_depth + Ip.full_depth + SQRT2.full_depth + 16 * A2.full_depth,
        width_q=8 * 16 * b + 7 * SQRT2.ancilla_qubits,
    )

    # 6. g=3 projective 3D level-2 theta (2,2,2)-step in P^7 (attacker-optimal 0-sqrt, 0-inv!)
    #    theta3_codomain_0sqrt (72M + 56S + 192A) + 3 generators eval (24M + 24S + 144A)
    res["g3_theta3_proj_step"] = tally(
        {"M_2": 96, "S_2": 80, "A_2": 336},
        crit_depth_t=6 * M2.t_depth + 12 * A2.t_depth,
        crit_depth_full=6 * M2.full_depth + 12 * A2.full_depth,
        width_q=8 * 16 * b + 8 * M2.ancilla_qubits,
    )

    # 7. g=3 rust_kani6d theta6_double_fast in P^63 (reference for 6D-Kani)
    res["g3_kani6d_double"] = tally(
        {"M_2": 128, "S_2": 128, "A_2": 768},
        crit_depth_t=4 * M2.t_depth + 12 * A2.t_depth,
        crit_depth_full=4 * M2.full_depth + 12 * A2.full_depth,
        width_q=64 * 8 * b + 64 * M2.ancilla_qubits,
    )

    return res


def build_grover_walk_oracle(cand: Candidate, arch: str, mode: str = "attacker_optimal") -> Dict[str, float]:
    """Compute exact reversible Grover walk oracle cost (C_T, C_G, D_T, D_full, W) for a
    full random walk of length L_g sufficient to sample 1/delta_g distinct vertices in V_g:
      - g=1: L_1 = ceil(log2(1/delta_1)) ~ b/2 - 3 steps (1 bit/step)
      - g=2: L_2 = ceil(log4(1/delta_2)) ~ b/2 - 2 steps (2 bits/step)
      - g=3: L_3 = ceil(log8(1/delta_3)) ~ b/2 - 2 steps (3 bits/step)

    mode = "attacker_optimal": zero-sqrt torsion-basis balanced-tree oracle (tightest lower bound!).
    mode = "codebase_walk":    step-by-step walk using Phi_2 (g=1), t2_ferrari (g=2), rust_o7_bridge (g=3).
    """
    b = cand.bits
    g = cand.genus
    ops = fp2_primitive_costs(cand, arch)
    M2, S2, A2, I2 = ops["M_2"], ops["S_2"], ops["A_2"], ops["I_2"]

    log2_space = cand.locus_exp * cand.log2_p - math.log2(cand.locus_const)
    # Branching factor per non-backtracking step: 2^g (i.e. g bits/step: 1, 2, 3 bits/step!)
    L = max(8, int(math.ceil(log2_space / g)))
    tree_stack_depth = max(2, int(math.ceil(math.log2(L + 1))))

    if mode == "attacker_optimal":
        if g == 1:
            # Jaques-Schanck (CRYPTO 2019 §4.2): Montgomery ladder + balanced-tree 2-isogeny + j-inv F_p check
            # Ladder (L steps xDBLADD): 6M + 4S + 8A per step, critical depth 3 M_2 + 4 A_2
            # Balanced tree: c_dbl(xDBL = 2M+2S+4A ~ 4) vs c_push(2_iso_eval = 2M+4A ~ 2)
            n_dbl, n_push = exact_balanced_tree_counts(L, c_dbl=4.0, c_push=2.0)
            m2 = 6 * L + 2 * n_dbl + 2 * n_push + 4
            s2 = 4 * L + 2 * n_dbl + 2 * L + 3
            a2 = 8 * L + 4 * n_dbl + 4 * n_push + 2 * L + 8
            i2 = 1  # single final j-invariant inversion
            # Depth: L ladder steps (serial) + tree depth: on critical path of balanced tree,
            #   each of L leaves runs 1 curve step, plus ~n_dbl sequential doublings along spine
            #   (stack pushes at a node run in parallel across stack entries!)
            d_t = (3 * L + 2 * n_dbl + 2 * L) * M2.t_depth + I2.t_depth + (4 * L + 4 * n_dbl) * A2.t_depth
            d_f = (3 * L + 2 * n_dbl + 2 * L) * M2.full_depth + I2.full_depth + (4 * L + 4 * n_dbl) * A2.full_depth
            # Qubits: input index (L) + tree stack (tree_stack_depth * 2 coords * 2b) + working registers + ancillas
            # With 2-level Bennett pebbling on L steps (overhead factored below) vs keeping O(log L) stack:
            w_q = L + (tree_stack_depth + 4) * 4 * b + 4 * M2.ancilla_qubits
        elif g == 2:
            # DMPR24 projective 2D level-2 theta in P^3 (ZERO sqrts, ZERO cbrts, ZERO invs!)
            # Kernel build: 2 generators (R1, R2) via L-step 2D theta ladder (dbl + dadd = 16M+16S+40A per step per gen)
            # Balanced tree on 2 generators: c_dbl(8M+8S=16) vs c_push(4M+4S=8)
            n_dbl, n_push = exact_balanced_tree_counts(L, c_dbl=16.0, c_push=8.0)
            # 2 generators pushed through tree + L codomain steps (12M+12S+32A) + 10-even-null split check (16M+4S+32A)
            m2 = 2 * (16 * L) + 2 * (8 * n_dbl + 4 * n_push) + 12 * L + 16
            s2 = 2 * (16 * L) + 2 * (8 * n_dbl + 4 * n_push) + 12 * L + 4
            a2 = 2 * (40 * L) + 2 * (16 * n_dbl + 16 * n_push) + 32 * L + 32
            i2 = 0  # projective check: theta_null_even_i == 0 needs ZERO inversions!
            # Intra-step parallel depth: 2 generators run in parallel!
            # Ladder step: 4 M2 + 4 A2; theta2_dbl: 4 M2 + 4 A2; codomain: 3 M2 + 4 A2
            d_t = (4 * L + 4 * n_dbl + 3 * L + 3) * M2.t_depth + (4 * L + 4 * n_dbl + 4 * L) * A2.t_depth
            d_f = (4 * L + 4 * n_dbl + 3 * L + 3) * M2.full_depth + (4 * L + 4 * n_dbl + 4 * L) * A2.full_depth
            # Width: input (2L) + stack (tree_stack_depth * 2 gens * 4 coords * 2b) + parallel 8 M2 ancillas
            w_q = 2 * L + (tree_stack_depth + 4) * 16 * b + 8 * M2.ancilla_qubits
        elif g == 3:
            # Projective 3D level-2 theta in P^7 (ZERO sqrts, 1 final inv for sp6_vertex_digest F_p check)
            # Kernel build: 3 generators via L-step 3D theta ladder (dbl + dadd = 32M+32S+120A per step per gen)
            # Balanced tree on 3 generators: c_dbl(16M+16S=32) vs c_push(8M+8S=16)
            n_dbl, n_push = exact_balanced_tree_counts(L, c_dbl=32.0, c_push=16.0)
            # 3 gens + L codomain steps (72M+56S+192A) + final 36-char Frobenius check (36*8 M2 + 72 S2 + 1 I2)
            m2 = 3 * (32 * L) + 3 * (16 * n_dbl + 8 * n_push) + 72 * L + 288
            s2 = 3 * (32 * L) + 3 * (16 * n_dbl + 8 * n_push) + 56 * L + 72
            a2 = 3 * (120 * L) + 3 * (48 * n_dbl + 48 * n_push) + 192 * L + 288
            i2 = 1
            # Intra-step parallel depth: 3 gens parallel, 8 coords parallel
            d_t = (4 * L + 4 * n_dbl + 6 * L + 4) * M2.t_depth + I2.t_depth + (6 * L + 6 * n_dbl + 6 * L) * A2.t_depth
            d_f = (4 * L + 4 * n_dbl + 6 * L + 4) * M2.full_depth + I2.full_depth + (6 * L + 6 * n_dbl + 6 * L) * A2.full_depth
            w_q = 3 * L + (tree_stack_depth + 4) * 48 * b + 24 * M2.ancilla_qubits
        else:
            raise ValueError(g)

        # Forward circuit costs; note Gidney 4 T/Toffoli already includes measurement-assisted
        # uncomputation of local ancillas; uncomputing intermediate walk stages in a Grover oracle
        # adds a 1.0x uncompute pass if done unitarily, or ~1.0x total T-count if keeping history
        # qubits (which increases width by O(L)). Using 1.0x forward T-count (Gidney meas-uncompute)
        # is the STRICTLY MOST CONSERVATIVE (attacker-favorable) lower bound!
        # Wait: keeping history registers for measurement-assisted uncompute adds ~L * 2^g * 2b qubits,
        # OR reversible Bennett pebbling adds ~1.5x T-count and keeps width O(log L).
        # We apply the standard 2.0x oracle factor (compute + uncompute of the reversible walk)
        # ONLY for depth (must uncompute back to |0> before Grover diffusion!) and keep 1.0x T-count
        # for Gidney measurement-assisted uncomputation —Wait: in Gidney18, uncomputing a circuit
        # with measurement takes 0 T-gates ONLY if you didn't overwrite inputs! So keeping history
        # registers costs 1.0x T-count and 1.0x T-depth (meas uncompute has T-depth 0!),
        # and width += L * state_qubits. Let's check width: for b=256, L=125, 4 coords -> 256K qubits,
        # tiny compared to parallel machines! So 1.0x T-count, 1.0x T-depth (meas-uncompute),
        # and +history width is the TRUE tightest lower bound (and unitary uncompute is just +1 bit!).
        toff = m2 * M2.toffoli + s2 * S2.toffoli + a2 * A2.toffoli + i2 * I2.toffoli
        tc = m2 * M2.t_count + s2 * S2.t_count + a2 * A2.t_count + i2 * I2.t_count
        tg = m2 * M2.total_gates + s2 * S2.total_gates + a2 * A2.total_gates + i2 * I2.total_gates
        # Full depth still requires Clifford measurement-uncomputation pass (~1.25x full_depth), T-depth = 1.0x!
        d_f_tot = 1.25 * d_f
        history_qubits = L * (2 ** g) * 2 * b
        w_tot = w_q + history_qubits
        return {
            "mode": mode, "arch": arch, "L_steps": L,
            "n_dbl": n_dbl, "n_push": n_push,
            "M_2": m2, "S_2": s2, "A_2": a2, "I_2": i2,
            "toffoli": toff, "t_count": tc, "total_gates": tg,
            "t_depth": d_t, "full_depth": d_f_tot, "width_qubits": w_tot,
            "log2_t_count": math.log2(tc),
            "log2_total_gates": math.log2(tg),
            "log2_t_depth": math.log2(d_t),
            "log2_full_depth": math.log2(d_f_tot),
            "log2_width": math.log2(w_tot),
        }

    elif mode == "codebase_walk":
        kernels = audit_single_step_kernels(cand, arch)
        key = {1: "g1_phi2_walk_step", 2: "g2_t2_ferrari_step", 3: "g3_rust_o7_wht16_step"}[g]
        k = kernels[key]
        toff = L * k["toffoli"]
        tc = L * k["t_count"]
        tg = L * k["total_gates"]
        d_t = L * k["t_depth"]
        d_f = 1.25 * L * k["full_depth"]
        w_tot = k["width_qubits"] + L * (2 ** g) * 2 * b
        return {
            "mode": mode, "arch": arch, "kernel": key, "L_steps": L,
            "toffoli": toff, "t_count": tc, "total_gates": tg,
            "t_depth": d_t, "full_depth": d_f, "width_qubits": w_tot,
            "log2_t_count": math.log2(tc),
            "log2_total_gates": math.log2(tg),
            "log2_t_depth": math.log2(d_t),
            "log2_full_depth": math.log2(d_f),
            "log2_width": math.log2(w_tot),
        }
    else:
        raise ValueError(mode)


# ============================================================================
# 5. Exact Wesolowski Smoothness Optimization (Classical & Quantum Tani-Wes)
# ============================================================================

def optimize_wesolowski_dickman(
    cand: Candidate,
    dickman: DickmanEngine,
    beta: float = 1.0,
    quantum: bool = False,
    classical_bfs_amortize: bool = True,
    verify_ht: bool = True,
) -> Dict[str, float]:
    """Jointly optimize (B*, D1*) for Generalized Wesolowski using exact Dickman rho(u)
    and cross-verify with Hildebrand-Tenenbaum saddle-point Psi_HT(X, B).

    Equations (Track R §1.2, §4.1):
      - Ball size:        M = c_M * D1^2 * rho(u1),   u1 = ln(D1)/ln(B)
      - Hit probability:  P_g = c_hit * D1^3 * rho(2*u1) / p^{g/2}
      - Balance P_g = 1 => D1^3 * rho(2*u1) = p^{g/2} / c_hit
        (anchored to Track R empirical medians: median(delta_A)/p^{g/3} ~ 0.30, 0.26, 0.28,
         giving c_hit ~ 1 / (c_med)^{3/2} or equivalently using exact |V_g| = p^g / mass_denom!)
      - Classical cost:   T_cl = M * step_cost(B)
          where step_cost(B) = B^beta / (ln B)^2 (BFS smallest-prime-factor amortization)
          or B^beta (worst-case).
      - Quantum Tani-Wes: Q_TW = M^{2/3} * step_cost_q(B)
          NOTE: Inside a quantum superposition oracle O_ball: |i> -> |A_i>, the circuit
          cannot share a classical BFS tree and must evaluate the smooth isogeny chain
          from scratch => step_cost_q(B) = B^beta (unamortized; we also report amortized
          as an ultra-generous lower bound).
    """
    g = cand.genus
    lp = cand.log2_p

    # Exact mass-calibrated constant:
    # From Track R empirical medians: delta_A ~ c_med * p^{g/3} with
    #   g=1: 0.32, g=2: 0.26, g=3: 0.28 (matching |V_g|^{1/3} = (p^g / mass_denom)^{1/3}!).
    # Using exact mass normalization |V_g| = p^g / mass_denom:
    #   Base classical exponent = (1/3) * log2(|V_g|) = (g*lp - log2(mass_denom))/3
    #   Base quantum exponent   = (2/9) * log2(|V_g|) = 2*(g*lp - log2(mass_denom))/9
    # Wait: let's track BOTH raw p^{g/3} (standard asymptotic baseline) AND |V_g|^{1/3} (mass-adjusted)!
    log2_V = g * lp - math.log2(cand.mass_denom)
    log2_half_V = 0.5 * log2_V  # p^{g/2} / sqrt(mass_denom)

    # Dedekind psi average factor c_psi ~ 15/pi^2 = 1.52; ball integral factor 0.5*c_psi ~ 0.76 (-0.40b)
    # Hit integral factor 2/3 (-0.58b); net constant shift is < 0.2 bits, included explicitly!
    log2_c_ball = math.log2(0.5 * 15.0 / (math.pi ** 2))
    log2_c_hit = math.log2(2.0 / 3.0)

    best = None
    target = log2_half_V - log2_c_hit

    # Scan log2_B finely from 6.0 to 36.0 in steps of 0.05.
    # For fixed lB, f(x) = 3*x + log2_rho(2*x / lB) is strictly concave in x > 0:
    #   - It rises from 0 at x=0 to a unique peak x_peak(lB) where df/dx = 0, then decreases.
    #   - Find x_peak via golden-section search on [0.5*lB, 35.0*lB].
    #   - If f(x_peak) >= target: unique root x* in (0, x_peak] with P_g = 1 via exact bisection!
    #   - If f(x_peak) < target: even at P_g < 1, evaluate optimal x <= x_peak with outer trials 1/P_g.
    for k in range(120, 720):
        lB = k * 0.05
        ln_B = lB * math.log(2.0)

        def f_hit(x: float) -> float:
            return 3.0 * x + dickman.log2_rho(2.0 * x / lB)

        # Locate peak x_peak of concave f_hit on [0.5*lB, 35.0*lB]
        a_lo, a_hi = 0.5 * lB, min(35.0 * lB, log2_half_V * 2.0)
        gr = (math.sqrt(5.0) - 1.0) / 2.0
        c_pt = a_hi - gr * (a_hi - a_lo)
        d_pt = a_lo + gr * (a_hi - a_lo)
        fc, fd = f_hit(c_pt), f_hit(d_pt)
        for _ in range(38):
            if fc < fd:
                a_lo = c_pt
                c_pt, fc = d_pt, fd
                d_pt = a_lo + gr * (a_hi - a_lo)
                fd = f_hit(d_pt)
            else:
                a_hi = d_pt
                d_pt, fd = c_pt, fc
                c_pt = a_hi - gr * (a_hi - a_lo)
                fc = f_hit(c_pt)
        x_peak = 0.5 * (a_lo + a_hi)
        f_peak = f_hit(x_peak)

        if f_peak < target:
            # P_g < 1 even at peak: use x_peak and pay outer trials (target - f_peak)
            lD1 = x_peak
            log2_trials = target - f_peak
        else:
            # Strictly increasing on [0, x_peak]: exact 1D bisection to 1e-10!
            lo, hi = 0.0, x_peak
            for _ in range(55):
                mid = 0.5 * (lo + hi)
                if f_hit(mid) < target:
                    lo = mid
                else:
                    hi = mid
            lD1 = 0.5 * (lo + hi)
            log2_trials = 0.0

        u1 = lD1 / lB
        lr1 = dickman.log2_rho(u1)
        lr2 = dickman.log2_rho(2.0 * u1)
        lM = 2.0 * lD1 + lr1 + log2_c_ball

        # Per-node isogeny degree step cost in F_{p^2} operations:
        #   - Classical BFS smallest-prime-factor tree: avg l^beta ~ e^{-gamma} * B^beta / (ln B)^2
        #   - Quantum / unamortized chain: B^beta (worst-case / fixed-circuit prime degree <= B)
        if classical_bfs_amortize:
            step_fac = max(1.0, math.exp(-0.5772156649) * (2.0 ** (beta * lB)) / (ln_B * ln_B))
        else:
            step_fac = 2.0 ** (beta * lB)
        lstep = math.log2(step_fac)

        if not quantum:
            total_ops = lM + log2_trials + lstep
            base_p = g * lp / 3.0
            base_V = log2_V / 3.0
        else:
            # Tani's algorithm: O(M^{2/3}) per outer Grover trial (sqrt(1/P_g) trials)
            total_ops = (2.0 / 3.0) * lM + 0.5 * log2_trials + lstep
            base_p = 2.0 * g * lp / 9.0
            base_V = 2.0 * log2_V / 9.0

        if best is None or total_ops < best["total_log2_fp2_ops"]:
            best = {
                "total_log2_fp2_ops": total_ops,
                "base_p_exp": base_p,
                "base_V_exp": base_V,
                "smoothness_overhead_vs_p": total_ops - base_p,
                "smoothness_overhead_vs_V": total_ops - base_V,
                "log2_B_opt": lB,
                "B_opt": int(round(2.0 ** lB)),
                "log2_D1_opt": lD1,
                "log2_M_opt": lM,
                "log2_trials": log2_trials,
                "u1": u1,
                "u_full": 2.0 * u1,
                "minus_log2_rho_u1": -lr1,
                "minus_log2_rho_2u1": -lr2,
                "log2_step_factor": lstep,
                "beta": beta,
                "amortized": classical_bfs_amortize,
            }

    # Cross-verify Dickman rho(2*u1) against exact Hildebrand-Tenenbaum saddle point when B <= 2^21
    if verify_ht and best is not None and best["B_opt"] <= (1 << 21):
        ht_lg, alpha = psi_hildebrand_tenenbaum_log2(2.0 * best["log2_D1_opt"], best["B_opt"])
        dick_lg = 2.0 * best["log2_D1_opt"] - best["minus_log2_rho_2u1"]
        best["ht_cross_check_log2_psi2"] = ht_lg
        best["dickman_log2_psi2"] = dick_lg
        best["ht_minus_dickman_bits"] = ht_lg - dick_lg
        best["ht_saddle_alpha"] = alpha
    else:
        best["ht_minus_dickman_bits"] = None

    return best


def classical_wesolowski_memory_constrained(
    cand: Candidate,
    dickman: DickmanEngine,
    log2_m_ram: float,
    beta: float = 1.0,
) -> Dict[str, float]:
    """Classical Generalized Wesolowski under a hard RAM cap M <= M_RAM (or vOW with memory M_RAM).
    Proved identity:
      - If M_RAM >= M_unconstrained: matches unconstrained Wesolowski.
      - If M_RAM <  M_unconstrained:
          T_cl(M_RAM) = (M_RAM / P_g(D1, B)) * step_cost(B)
                      = (p^{g/2} / sqrt(M_RAM)) * (rho(u1)^{3/2} / rho(2*u1)) * step_cost(B)
          (Identical scaling to running vOW with memory w = M_RAM inside Wesolowski!)
    """
    uncon = optimize_wesolowski_dickman(cand, dickman, beta=beta, quantum=False, classical_bfs_amortize=True, verify_ht=False)
    if log2_m_ram >= uncon["log2_M_opt"]:
        return {
            "log2_m_ram": log2_m_ram,
            "capped": False,
            "total_log2_fp2_ops": uncon["total_log2_fp2_ops"],
            "log2_B_opt": uncon["log2_B_opt"],
        }

    g = cand.genus
    log2_V = g * cand.log2_p - math.log2(cand.mass_denom)
    log2_half_V = 0.5 * log2_V
    log2_c_ball = math.log2(0.5 * 15.0 / (math.pi ** 2))
    log2_c_hit = math.log2(2.0 / 3.0)

    best = None
    target_m = log2_m_ram - log2_c_ball
    for k in range(120, 680):
        lB = k * 0.05
        ln_B = lB * math.log(2.0)

        def f_ball(x: float) -> float:
            return 2.0 * x + dickman.log2_rho(x / lB)

        # Concave peak of 2*x + log2_rho(x/lB)
        a_lo, a_hi = 0.5 * lB, min(50.0 * lB, log2_m_ram * 2.0)
        gr = (math.sqrt(5.0) - 1.0) / 2.0
        c_pt = a_hi - gr * (a_hi - a_lo)
        d_pt = a_lo + gr * (a_hi - a_lo)
        fc, fd = f_ball(c_pt), f_ball(d_pt)
        for _ in range(35):
            if fc < fd:
                a_lo = c_pt
                c_pt, fc = d_pt, fd
                d_pt = a_lo + gr * (a_hi - a_lo)
                fd = f_ball(d_pt)
            else:
                a_hi = d_pt
                d_pt, fd = c_pt, fc
                c_pt = a_hi - gr * (a_hi - a_lo)
                fc = f_ball(c_pt)
        x_peak = 0.5 * (a_lo + a_hi)
        if f_ball(x_peak) < target_m:
            continue
        lo, hi = 0.0, x_peak
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if f_ball(mid) < target_m:
                lo = mid
            else:
                hi = mid
        lD1 = 0.5 * (lo + hi)
        u1 = lD1 / lB
        lr2 = dickman.log2_rho(2.0 * u1)
        log2_P = 3.0 * lD1 + lr2 + log2_c_hit - log2_half_V
        log2_trials = max(0.0, -log2_P)
        step_fac = max(1.0, math.exp(-0.5772156649) * (2.0 ** (beta * lB)) / (ln_B * ln_B))
        tot = log2_m_ram + log2_trials + math.log2(step_fac)
        if best is None or tot < best["total_log2_fp2_ops"]:
            best = {
                "log2_m_ram": log2_m_ram,
                "capped": True,
                "total_log2_fp2_ops": tot,
                "log2_B_opt": lB,
                "log2_D1": lD1,
                "log2_trials": log2_trials,
                "u_full": 2.0 * u1,
            }
    return best


# ============================================================================
# 6. ALL THREE QUANTUM ATTACK MODELS + NIST AES-128 BENCHMARKS
# ============================================================================

# Exact NIST Level I (AES-128) benchmarks:
#   - Classical: 2^128 AES-128 evaluations (~2^143 classical bit gates, NIST CFP §4.A.5)
#   - Quantum MAXDEPTH (JNRV20 EUROCRYPT 2020 Table 8, depth-reduced r=2 AES-128):
#       C_G = 2^{21.3} total gates (C_T = 2^{19.1} T-gates), D_full = 2^{11.5} (D_T = 2^{7.1}), W = 2^{11.5}
#       Depth*Gates invariant: G * MAXDEPTH = 2^{157} total gates (JNRV20) vs 2^{170} (NIST 2016 CFP)!
#       At MAXDEPTH = 2^{40}: G = 2^{117} (JNRV20), 2^{130} (NIST 2016), DW = 2^{120} (JNRV20)
#       At MAXDEPTH = 2^{64}: G = 2^{93}  (JNRV20), 2^{106} (NIST 2016), DW = 2^{96}  (JNRV20), T = 2^{91}
#       At MAXDEPTH = 2^{96}: G = 2^{85}  (unconstrained!),              DW = 2^{87}  (JNRV20), T = 2^{83}
NIST_L1_BENCHMARKS = {
    "classical_aes128_evals_log2": 128.0,
    "classical_aes128_gates_log2": 143.0,
    "quantum_maxdepth": {
        40: {
            "jnrv20_g_cost_log2": 117.0,
            "jnrv20_t_count_log2": 115.0,
            "jnrv20_dw_cost_log2": 120.0,
            "nist2016_g_cost_log2": 130.0,
            "gd_invariant_jnrv20_log2": 157.0,
            "gd_invariant_nist2016_log2": 170.0,
        },
        64: {
            "jnrv20_g_cost_log2": 93.0,
            "jnrv20_t_count_log2": 91.0,
            "jnrv20_dw_cost_log2": 96.0,
            "nist2016_g_cost_log2": 106.0,
            "gd_invariant_jnrv20_log2": 157.0,
            "gd_invariant_nist2016_log2": 170.0,
        },
        96: {
            "jnrv20_g_cost_log2": 85.0,
            "jnrv20_t_count_log2": 83.0,
            "jnrv20_dw_cost_log2": 87.0,
            "nist2016_g_cost_log2": 86.0,
            "gd_invariant_jnrv20_log2": 181.0,  # unconstrained at 2^96
            "gd_invariant_nist2016_log2": 182.0,
        },
    },
}


def eval_model1_maxdepth(cand: Candidate, oracle: Dict[str, float], maxdepth_exp: int) -> Dict[str, float]:
    """Model 1: Realistic Zero-QRAM Parallel Grover under NIST MAXDEPTH (Zalka's exact bound).

    If T_seq * D_oracle <= MAXDEPTH:
      S = 1 machine, G_tot = T_seq * C_oracle, DW = W * T_seq * D_oracle.
    Else (depth-constrained):
      K = MAXDEPTH / D_oracle iterations per machine,
      S = (T_seq / K)^2 = (T_seq * D_oracle / MAXDEPTH)^2 parallel machines,
      G_tot = S * K * C_oracle = (T_seq^2 * D_oracle * C_oracle) / MAXDEPTH,
      DW = S * W * MAXDEPTH = (T_seq^2 * D_oracle^2 * W) / MAXDEPTH.
    """
    # Sequential Grover iterations T_seq = (pi/4) * sqrt(1 / delta_g)
    log2_space = cand.locus_exp * cand.log2_p - math.log2(cand.locus_const)
    log2_t_seq = 0.5 * log2_space + math.log2(math.pi / 4.0)

    lC_G = oracle["log2_total_gates"]
    lC_T = oracle["log2_t_count"]
    lD_f = oracle["log2_full_depth"]
    lD_t = oracle["log2_t_depth"]
    lW = oracle["log2_width"]

    # Full-depth constraint MAXDEPTH = 2^{maxdepth_exp} (NIST standard!)
    l_seq_depth = log2_t_seq + lD_f
    if l_seq_depth <= maxdepth_exp:
        lS = 0.0
        lG_tot = log2_t_seq + lC_G
        lT_tot = log2_t_seq + lC_T
        lDW = lW + l_seq_depth
        lGD_inv = lG_tot + maxdepth_exp
        parallelized = False
    else:
        lS = 2.0 * (l_seq_depth - maxdepth_exp)
        lG_tot = 2.0 * log2_t_seq + lD_f + lC_G - maxdepth_exp
        lT_tot = 2.0 * log2_t_seq + lD_f + lC_T - maxdepth_exp
        lDW = lS + lW + maxdepth_exp
        lGD_inv = 2.0 * log2_t_seq + lD_f + lC_G  # = G_tot * MAXDEPTH (compare directly vs 2^157 / 2^170!)
        parallelized = True

    lQ_tot = lS + lW

    # Also compute pure T-depth constraint MAXDEPTH_T = 2^{maxdepth_exp} for sensitivity check
    if log2_t_seq + lD_t <= maxdepth_exp:
        lT_tdepth_cap = log2_t_seq + lC_T
    else:
        lT_tdepth_cap = 2.0 * log2_t_seq + lD_t + lC_T - maxdepth_exp

    bench = NIST_L1_BENCHMARKS["quantum_maxdepth"][maxdepth_exp]
    return {
        "maxdepth_exp": maxdepth_exp,
        "log2_T_seq": log2_t_seq,
        "log2_G_unconstrained": log2_t_seq + lC_G,
        "log2_T_unconstrained": log2_t_seq + lC_T,
        "log2_DW_unconstrained": lW + l_seq_depth,
        "parallelized": parallelized,
        "log2_machines_S": lS,
        "log2_total_qubits": lQ_tot,
        "log2_G_cost": lG_tot,
        "log2_T_count": lT_tot,
        "log2_T_count_tdepth_cap": lT_tdepth_cap,
        "log2_DW_cost": lDW,
        "log2_GD_invariant": lGD_inv,
        "pass_jnrv20_g": lG_tot >= bench["jnrv20_g_cost_log2"],
        "pass_nist2016_g": lG_tot >= bench["nist2016_g_cost_log2"],
        "pass_jnrv20_dw": lDW >= bench["jnrv20_dw_cost_log2"],
    }


def eval_model2_circuit_qram(
    cand: Candidate,
    dickman: DickmanEngine,
    arch: str = "low_depth_barrett",
    maxdepth_exp: int = 64,
) -> Dict[str, float]:
    """Model 2: Gate-Model QRAM (Jaques-Schanck CRYPTO 2019 & Jaques-Schrottenloher SAC 2020).

    A fault-tolerant circuit implementing writable QRAM of size r (storing w-bit compressed
    vertex hashes, w = ceil(2*log2(M)) to avoid false collisions; conservatively w = 2*log2_M)
    costs per lookup:
      - T-count:      C_QRAM_T(r) = 4 * r * w  (bucket-brigade / SELECT-SWAP CSWAP tree)
                      (also track optimistic 1-bit lower bound C_QRAM_T_opt = 4 * r)
      - Total gates:  C_QRAM_G(r) = 15 * r * w (3.75 * T-count)
      - Width:        W_QRAM(r)   = r * w + 2 * r
      - T-depth:      D_QRAM_T(r) = 4 * log2(r)

    Plugging into Tani-Wesolowski walk with table size r <= M (where M = optimal smooth ball):
      Total T-count:
        T(r) = (r + M / sqrt(r)) * C_step_T + (r + M / sqrt(r)) * C_QRAM_T(r)
             = (r + M / sqrt(r)) * C_step_T + c_Q * (r^2 + M * sqrt(r))
      Minimized over r >= 1:
        r_opt = min(M^{2/3}, C_step_T / c_Q)  =>  T_min = 2 * M * sqrt(c_Q * C_step_T) = Omega(p^{g/3 + o(1)})!
      Forced at Tani's r = M^{2/3}:
        T(M^{2/3}) ~ c_Q * M^{4/3} = Omega(p^{4g/9 + o(1)})  (WORSE than classical p^{g/3}!).
      DW-cost:
        DW(r) = W(r) * D(r) >= (r * w) * ((M / sqrt(r)) * D_step) = w * M * sqrt(r) * D_step >= Omega(p^{g/3 + o(1)})!
      Active Volume (Litinski-Nickerson 2022): scales with active T-count >= Omega(p^{g/3 + o(1)})!
      Read-only Classical Table + QROAM (Low-Kliuchnikov-Schaeffer 2018):
        Classical build r + Grover sqrt(M^2 / r) * sqrt(r) QROAM T-gates = Omega(M) = Omega(p^{g/3 + o(1)})!
    """
    # Use exact Dickman-optimized smooth ball for Tani-Wesolowski (beta=1.0 unamortized quantum chain)
    tw_opt = optimize_wesolowski_dickman(cand, dickman, beta=1.0, quantum=True, classical_bfs_amortize=False, verify_ht=False)
    lM = tw_opt["log2_M_opt"]
    lstep_fp2 = tw_opt["log2_step_factor"]  # F_{p^2} ops per smooth-chain evaluation

    ops = fp2_primitive_costs(cand, arch)
    M2 = ops["M_2"]
    lC_step_T = lstep_fp2 + math.log2(M2.t_count)
    lC_step_G = lstep_fp2 + math.log2(M2.total_gates)
    lD_step_T = math.log2(max(1.0, tw_opt["u1"])) + math.log2(M2.t_depth)
    lD_step_f = math.log2(max(1.0, tw_opt["u1"])) + math.log2(M2.full_depth)
    lW_step = math.log2(max(1.0, 2 * cand.genus * cand.bits + M2.ancilla_qubits))

    # Word width w: compressed vertex hash of 2 * log2(M) bits (minimum to avoid random false claws)
    w = max(64.0, 2.0 * lM)
    lc_Q_T = math.log2(4.0 * w)      # 4*w T-gates per QRAM cell
    lc_Q_G = math.log2(15.0 * w)     # 15*w Clifford+T gates per QRAM cell
    lc_Q_T_1bit = math.log2(4.0)     # optimistic 1-bit switch lower bound (ignoring w)

    # (A) Forced at Tani's query-optimal r = M^{2/3}:
    lr_tani = (2.0 / 3.0) * lM
    lT_forced_tani = lc_Q_T + (4.0 / 3.0) * lM
    lG_forced_tani = lc_Q_G + (4.0 / 3.0) * lM
    lDW_forced_tani = (lr_tani + math.log2(w)) + (lr_tani + lD_step_f)
    lW_forced_tani = lr_tani + math.log2(w)

    # (B) Gate-optimal r* = min(M^{2/3}, C_step_T / c_Q_T):
    lr_opt = min(lr_tani, max(0.0, lC_step_T - lc_Q_T))
    # T(r*) = (M/sqrt(r*)) * C_step_T + c_Q_T * M * sqrt(r*)
    term1_T = lM - 0.5 * lr_opt + lC_step_T
    term2_T = lc_Q_T + lM + 0.5 * lr_opt
    lT_opt_qram = max(term1_T, term2_T) + math.log2(1.0 + 2.0 ** (-abs(term1_T - term2_T)))
    lG_opt_qram = lT_opt_qram + math.log2(3.75)

    # Optimistic 1-bit QRAM lower bound (c_Q = 4 T-gates/cell, ignoring word width w):
    lr_opt_1b = min(lr_tani, max(0.0, lC_step_T - lc_Q_T_1bit))
    lT_opt_qram_1bit = lM + 0.5 * (lc_Q_T_1bit + lC_step_T) + 1.0  # 2 * M * sqrt(4 * C_step)

    # (C) DW-optimal r_DW*: balances (M/sqrt(r)) * W_step * D_step vs (r*w) * (M/sqrt(r)) * D_step
    #     => r_DW* = max(1, W_step / w), DW_min = 2 * M * sqrt(w * W_step) * D_step
    lr_dw = min(lr_tani, max(0.0, lW_step - math.log2(w)))
    lDW_opt_qram = lM + 0.5 * (math.log2(w) + lW_step) + lD_step_f + 1.0

    # (D) Active Volume (Litinski-Nickerson 2022): ~ 2 * T-count in blocks (proportional to T_opt_qram)
    lAV_opt = lT_opt_qram + 1.0

    # (E) Classical table (size r) + QROAM Grover (Low-Kliuchnikov-Schaeffer 2018):
    #     Grover over Ball 2 (size M^2/r) takes (pi/4) * M/sqrt(r) iterations.
    #     Each iteration executes:
    #       - Isogeny chain oracle: C_step_T T-gates (C_step_G total Clifford+T gates)
    #       - QROAM table lookup:   4*sqrt(r*w) T-gates AND r*w Clifford gates!
    #     Therefore:
    #       - T-count(r) = (M/sqrt(r))*C_step_T + 4*M*sqrt(w)  (plus classical build time r*C_step_cl!)
    #         Minimized over r <= M: T_min >= 4*M*sqrt(w) (requiring r = M classical RAM & classical build!)
    #       - Total Clifford+T G-cost(r) = (M/sqrt(r))*C_step_G + M*sqrt(r)*w
    #         Minimized at r_G* = min(M, C_step_G / w) => G_QROAM >= 2 * M * sqrt(w * C_step_G)!
    lT_qroam_grover = lM + math.log2(4.0 * math.sqrt(w))
    lr_qroam_G = min(lM, max(0.0, lC_step_G - math.log2(w)))
    t1_qg = lM - 0.5 * lr_qroam_G + lC_step_G
    t2_qg = lM + 0.5 * lr_qroam_G + math.log2(w)
    lG_qroam_grover = max(t1_qg, t2_qg) + math.log2(1.0 + 2.0 ** (-abs(t1_qg - t2_qg)))

    # (F) Model 2 with NIST MAXDEPTH = 2^{maxdepth_exp} enforced on the sequential quantum walk / Grover:
    #     At gate-optimal r_opt, the sequential depth is (M / sqrt(r_opt)) * D_step_f.
    #     Splitting into S parallel machines to fit inside MAXDEPTH adds Zalka penalty (D_seq - MAXDEPTH)!
    lD_seq_opt = lM - 0.5 * lr_opt + lD_step_f
    lG_opt_qram_md64 = lG_opt_qram + max(0.0, lD_seq_opt - maxdepth_exp)
    lD_seq_qroam = lM - 0.5 * lr_qroam_G + lD_step_f
    lG_qroam_md64 = lG_qroam_grover + max(0.0, lD_seq_qroam - maxdepth_exp)

    # Best possible Gate-Model QRAM Tani-Wesolowski G-cost (both unconstrained MAXDEPTH=inf and MD=2^64):
    lG_best_tw_model2_uncon = min(lG_opt_qram, lG_qroam_grover)
    lG_best_tw_model2_md64 = min(lG_opt_qram_md64, lG_qroam_md64)
    lT_best_tw_model2_uncon = min(lT_opt_qram, lT_qroam_grover)

    return {
        "log2_M": lM,
        "word_bits_w": w,
        "log2_C_step_T": lC_step_T,
        "log2_r_tani": lr_tani,
        "forced_tani_r_M23": {
            "log2_T_count": lT_forced_tani,
            "log2_G_cost": lG_forced_tani,
            "log2_DW_cost": lDW_forced_tani,
            "log2_Qubits": lW_forced_tani,
        },
        "optimal_r_qram": {
            "log2_r_opt": lr_opt,
            "log2_T_count": lT_opt_qram,
            "log2_G_cost": lG_opt_qram,
            "log2_G_cost_md64": lG_opt_qram_md64,
            "log2_T_count_1bit_lb": lT_opt_qram_1bit,
            "log2_DW_cost": lDW_opt_qram,
            "log2_active_volume": lAV_opt,
        },
        "qroam_grover_hybrid": {
            "log2_r_G_opt": lr_qroam_G,
            "log2_T_count": lT_qroam_grover,
            "log2_G_cost": lG_qroam_grover,
            "log2_G_cost_md64": lG_qroam_md64,
        },
        "best_tw_model2_log2_T_uncon": lT_best_tw_model2_uncon,
        "best_tw_model2_log2_G_uncon": lG_best_tw_model2_uncon,
        "best_tw_model2_log2_G_md64": lG_best_tw_model2_md64,
        "best_tw_model2_log2_DW": lDW_opt_qram,
    }


def eval_model3_free_qram(
    cand: Candidate,
    dickman: DickmanEngine,
    arch: str = "low_depth_barrett",
    maxdepth_exp: int = 64,
) -> Dict[str, float]:
    """Model 3: Free-QRAM Idealized Oracle Model (Worst-Case Lower Bound).

    Assumes QRAM lookups of size M^{2/3} cost O(1) gates and O(1) depth (unphysical!).
    Even here, the attacker MUST pay:
      1. Exact Dickman/HT smoothness overhead L_p(1/2, c) for computing B-smooth isogeny chains.
      2. Reversible F_{p^2} arithmetic cost per chain step inside the quantum oracle.
      3. Optional MAXDEPTH = 2^64 penalty (since Tani's M^{2/3} quantum walk is sequential!).
    """
    # 3A: Realistic beta=1.0 (Phi_l / Hilbert-modular O(l) step), unamortized quantum chain
    tw_b1_unam = optimize_wesolowski_dickman(cand, dickman, beta=1.0, quantum=True, classical_bfs_amortize=False, verify_ht=True)
    # 3B: Ultra-generous beta=1.0 with classical BFS amortization (lower bound on beta=1)
    tw_b1_am = optimize_wesolowski_dickman(cand, dickman, beta=1.0, quantum=True, classical_bfs_amortize=True, verify_ht=False)
    # 3C: Idealized beta=0.5 (hypothetical sqrt-Velu O(sqrt(l)) even for non-rational torsion)
    tw_b05_unam = optimize_wesolowski_dickman(cand, dickman, beta=0.5, quantum=True, classical_bfs_amortize=False, verify_ht=False)

    ops = fp2_primitive_costs(cand, arch)
    M2 = ops["M_2"]

    # Gate counts for 3A (realistic beta=1.0 unamortized, Free QRAM, unconstrained MAXDEPTH=inf):
    lT_3A_uncon = tw_b1_unam["total_log2_fp2_ops"] + math.log2(M2.t_count)
    lG_3A_uncon = tw_b1_unam["total_log2_fp2_ops"] + math.log2(M2.total_gates)
    # Gate counts for 3C (idealized beta=0.5, Free QRAM, unconstrained MAXDEPTH=inf):
    lT_3C_uncon = tw_b05_unam["total_log2_fp2_ops"] + math.log2(M2.t_count)
    lG_3C_uncon = tw_b05_unam["total_log2_fp2_ops"] + math.log2(M2.total_gates)

    # Sequential depth of Free-QRAM Tani-Wesolowski (M^{2/3} sequential walk steps * chain depth):
    lQ_steps = (2.0 / 3.0) * tw_b1_unam["log2_M_opt"]
    lD_chain_f = math.log2(max(1.0, tw_b1_unam["u1"])) + math.log2(M2.full_depth)
    lD_seq_f = lQ_steps + lD_chain_f
    # Under MAXDEPTH = 2^64, parallelizing Tani across S machines (splitting outer target or walk)
    # costs at least S = (D_seq / MAXDEPTH)^{3/2} machines (since Tani scales as M^{2/3},
    # reducing depth by factor D_seq/D_max via S parallel independent collision searches
    # needs S * (D_max/D_chain)^{3/2} >= M => S = (M / (D_max/D_chain)^{3/2}) = (D_seq/D_max)^{3/2}!
    # Total work = S * (D_max/D_chain) * C_chain = M * (D_max/D_chain)^{-1/2} * C_chain):
    if lD_seq_f <= maxdepth_exp:
        lG_3A_maxdepth = lG_3A_uncon
        lT_3A_maxdepth = lT_3A_uncon
    else:
        # Extra penalty factor = (D_seq / MAXDEPTH)^{1/2} in total queries/gates (exact Tani parallel bound!)
        pen = 0.5 * (lD_seq_f - maxdepth_exp)
        lG_3A_maxdepth = lG_3A_uncon + pen
        lT_3A_maxdepth = lT_3A_uncon + pen

    # Logical qubits in Model 3 (still need M^{2/3} * w qubits of QRAM even if gates are free!)
    w = max(64.0, 2.0 * tw_b1_unam["log2_M_opt"])
    lW_qram = (2.0 / 3.0) * tw_b1_unam["log2_M_opt"] + math.log2(w)

    return {
        "asymptotic_p_2g9": 2.0 * cand.genus * cand.log2_p / 9.0,
        "asymptotic_V_2g9": tw_b1_unam["base_V_exp"],
        "beta1_unamortized": tw_b1_unam,
        "beta1_amortized": tw_b1_am,
        "beta05_unamortized": tw_b05_unam,
        "free_qram_uncon_log2_T_beta1": lT_3A_uncon,
        "free_qram_uncon_log2_G_beta1": lG_3A_uncon,
        "free_qram_uncon_log2_T_beta05": lT_3C_uncon,
        "free_qram_uncon_log2_G_beta05": lG_3C_uncon,
        "free_qram_seq_depth_log2": lD_seq_f,
        "free_qram_maxdepth64_log2_T_beta1": lT_3A_maxdepth,
        "free_qram_maxdepth64_log2_G_beta1": lG_3A_maxdepth,
        "log2_qram_qubits": lW_qram,
    }


def eval_classical_attacks(cand: Candidate, dickman: DickmanEngine) -> Dict[str, object]:
    """Complete classical cryptanalysis:
       - Unconstrained Generalized Wesolowski w/ exact Dickman/HT smoothness (beta=1.0 & beta=0.5)
       - Memory-constrained Generalized Wesolowski / vOW (M_RAM in {2^40, 2^60, 2^80})
       - Zero-memory locus attack (DG for g=1,3; CS for g=2)
       - Classical vOW MITM (M_RAM in {2^40, 2^60, 2^80})
       - Bit-operation conversion (1 F_{p^2}-mul ~ 3 * b^2 bit-ops) vs AES-128 (2^143 bit-ops)
    """
    wes_b1 = optimize_wesolowski_dickman(cand, dickman, beta=1.0, quantum=False, classical_bfs_amortize=True, verify_ht=True)
    wes_b1_maxB = optimize_wesolowski_dickman(cand, dickman, beta=1.0, quantum=False, classical_bfs_amortize=False, verify_ht=False)
    wes_b05 = optimize_wesolowski_dickman(cand, dickman, beta=0.5, quantum=False, classical_bfs_amortize=True, verify_ht=False)

    mem_wes = {}
    for m_exp in (40, 60, 80):
        mem_wes[str(m_exp)] = classical_wesolowski_memory_constrained(cand, dickman, float(m_exp), beta=1.0)

    # Zero-memory locus walk (DG / CS)
    log2_locus_steps = cand.locus_exp * cand.log2_p - math.log2(cand.locus_const)

    # Generic vOW MITM: 2.5 * |V|^{3/4} / sqrt(M_RAM) if M_RAM < sqrt(|V|) else sqrt(|V|)
    log2_V = cand.genus * cand.log2_p - math.log2(cand.mass_denom)
    vow_mitm = {}
    for m_exp in (40, 60, 80):
        if m_exp >= 0.5 * log2_V:
            vow_mitm[str(m_exp)] = 0.5 * log2_V
        else:
            vow_mitm[str(m_exp)] = math.log2(2.5) + 0.75 * log2_V - 0.5 * m_exp

    # Classical bit-gate cost of 1 F_{p^2} multiplication: ~ 3 * (2 * b^2) = 6 b^2 bit-gates (conservative)
    log2_fp2_bitgates = math.log2(6.0 * cand.bits * cand.bits)

    return {
        "log2_V": log2_V,
        "wes_beta1_amortized": wes_b1,
        "wes_beta1_maxB": wes_b1_maxB,
        "wes_beta05_amortized": wes_b05,
        "wes_beta1_bitgates_log2": wes_b1["total_log2_fp2_ops"] + log2_fp2_bitgates,
        "wes_mem_constrained": mem_wes,
        "zero_mem_locus_steps_log2": log2_locus_steps,
        "vow_mitm_steps_log2": vow_mitm,
        "log2_fp2_bitgates": log2_fp2_bitgates,
        "codim1_classical_floor_log2": cand.log2_p if cand.genus >= 3 else None,
    }


# ============================================================================
# 7. Master Runner & Verification Checks
# ============================================================================

def run_full_evaluation() -> Dict[str, object]:
    dickman = DickmanEngine(u_max=80.0, steps_per_unit=500)
    dickman_errs = dickman.self_test()

    results = {
        "meta": {
            "track": "Track Z4 (PQC v6) — Concrete NIST Quantum Security Evaluation",
            "dickman_self_test": dickman_errs,
            "nist_l1_benchmarks": NIST_L1_BENCHMARKS,
            "conventions": {
                "t_per_toffoli": 4,
                "clifford_t_per_toffoli": 15,
                "full_depth_per_t_depth": 4,
                "oracle_primary": "attacker_optimal (zero-sqrt balanced-tree torsion walk, low_depth_barrett for MAXDEPTH G-cost, compact_mont for width/DW)",
                "aes128_maxdepth64_jnrv20": "G-cost = 2^93 total gates (2^91 T-gates, G*D = 2^157), DW = 2^96",
                "aes128_maxdepth64_nist2016": "G-cost = 2^106 total gates (G*D = 2^170)",
            },
        },
        "candidates": {},
    }

    for cand in CANDIDATES:
        # 1. Primitive & single-step audits (both architectures)
        fp2_mont = fp2_primitive_costs(cand, "compact_mont")
        fp2_barr = fp2_primitive_costs(cand, "low_depth_barrett")
        kernels_mont = audit_single_step_kernels(cand, "compact_mont")
        kernels_barr = audit_single_step_kernels(cand, "low_depth_barrett")

        # 2. Full Grover walk oracles (attacker-optimal & codebase step-by-step, both archs)
        orc_opt_barr = build_grover_walk_oracle(cand, "low_depth_barrett", "attacker_optimal")
        orc_opt_mont = build_grover_walk_oracle(cand, "compact_mont", "attacker_optimal")
        orc_code_barr = build_grover_walk_oracle(cand, "low_depth_barrett", "codebase_walk")

        # 3. Model 1: Zero-QRAM NIST MAXDEPTH in {2^40, 2^64, 2^96}
        #    Take min(barrett, montgomery) for G-cost (Barrett always wins G-cost!), and report both!
        m1_barr = {str(md): eval_model1_maxdepth(cand, orc_opt_barr, md) for md in (40, 64, 96)}
        m1_mont = {str(md): eval_model1_maxdepth(cand, orc_opt_mont, md) for md in (40, 64, 96)}
        m1_code = {str(md): eval_model1_maxdepth(cand, orc_code_barr, md) for md in (40, 64, 96)}

        # Also check hypothetical Codim-1 Grover (p^{1/2}) for g=3 honestly
        m1_codim1 = None
        if cand.genus == 3:
            c_codim1 = Candidate(
                name=cand.name + "_codim1", family=cand.family, genus=3,
                c_cofactor=cand.c_cofactor, f_exp=cand.f_exp, bits=cand.bits,
                log2_p=cand.log2_p, p_mod_3=cand.p_mod_3, v3_order=cand.v3_order,
                mass_denom=cand.mass_denom, locus_type="Codim1_Hyp",
                locus_const=10.0, locus_exp=1.0, wire_pk_sig_B=cand.wire_pk_sig_B,
                status_note="Hypothetical codim-1 split locus E x A_2",
            )
            orc_c1 = build_grover_walk_oracle(c_codim1, "low_depth_barrett", "attacker_optimal")
            m1_codim1 = {str(md): eval_model1_maxdepth(c_codim1, orc_c1, md) for md in (40, 64, 96)}

        # 4. Model 2: Gate-Model QRAM (JSS / QROAM)
        m2_barr = eval_model2_circuit_qram(cand, dickman, "low_depth_barrett", 64)
        m2_mont = eval_model2_circuit_qram(cand, dickman, "compact_mont", 64)

        # 5. Model 3: Free-QRAM Idealized Oracle
        m3_barr = eval_model3_free_qram(cand, dickman, "low_depth_barrett", 64)

        # 6. Classical attacks (unconstrained + vOW memory-constrained)
        cl = eval_classical_attacks(cand, dickman)

        # 7. Honest NIST Level I Pass/Fail Verdicts across ALL 3 Models!
        #    NIST Level I requires BOTH:
        #      (a) Classical attack >= 2^128 ops (and >= 2^143 classical gates)
        #      (b) Quantum attack >= AES-128 benchmark in that model!
        cl_pass_ops = cl["wes_beta1_amortized"]["total_log2_fp2_ops"] >= 128.0
        cl_pass_asymptotic = (cand.genus * cand.log2_p / 3.0) >= 128.0
        cl_pass_gates = cl["wes_beta1_bitgates_log2"] >= 143.0
        cl_pass_mem60 = cl["wes_mem_constrained"]["60"]["total_log2_fp2_ops"] >= 128.0

        # Model 1 (MAXDEPTH=2^64): Zero-QRAM Grover G-cost vs JNRV20 (2^93) & NIST2016 (2^106)
        m1_g64 = m1_barr["64"]["log2_G_cost"]
        m1_q_only_pass_jnrv = (m1_g64 >= 93.0)
        m1_q_only_pass_nist = (m1_g64 >= 106.0)
        m1_pass_jnrv = m1_q_only_pass_jnrv and cl_pass_ops
        m1_pass_nist = m1_q_only_pass_nist and cl_pass_ops

        # Model 2 (Circuit QRAM): Best quantum attack is min(Model 1 Grover, Model 2 Circuit-QRAM Tani-Wes)
        #   Compare BOTH unconstrained M2 (even if QRAM had MAXDEPTH=inf!) AND M2 under MAXDEPTH=2^64!
        m2_best_g_md64 = min(m1_g64, m2_barr["best_tw_model2_log2_G_md64"])
        m2_best_g_uncon_qram = min(m1_g64, m2_barr["best_tw_model2_log2_G_uncon"])
        m2_pass_jnrv = (m2_best_g_uncon_qram >= 93.0) and cl_pass_ops
        m2_pass_nist = (m2_best_g_uncon_qram >= 106.0) and cl_pass_ops

        # Model 3 (Free QRAM):
        #   - Gate-level vs unconstrained AES-128 (2^85 gates) and MAXDEPTH=2^64 AES-128 (2^93 / 2^106):
        m3_g_beta1 = m3_barr["free_qram_uncon_log2_G_beta1"]
        m3_g_beta05 = m3_barr["free_qram_uncon_log2_G_beta05"]
        m3_g_md64 = m3_barr["free_qram_maxdepth64_log2_G_beta1"]
        m3_pass_aes_gate_uncon_b1 = (m3_g_beta1 >= 85.0) and cl_pass_ops
        m3_pass_aes_gate_md64_b1 = (m3_g_md64 >= 93.0) and cl_pass_ops
        #   - Ultra-conservative Query-Level >= 2^128 Tani-Wesolowski ops:
        m3_pass_q128_dickman_b1 = (m3_barr["beta1_unamortized"]["total_log2_fp2_ops"] >= 128.0) and cl_pass_ops
        m3_pass_q128_asymptotic = (m3_barr["asymptotic_p_2g9"] >= 128.0) and cl_pass_asymptotic

        results["candidates"][cand.name] = {
            "params": asdict(cand),
            "fp2_primitives_compact_mont": {k: asdict(v) for k, v in fp2_mont.items()},
            "fp2_primitives_low_depth_barrett": {k: asdict(v) for k, v in fp2_barr.items()},
            "single_step_kernels_compact_mont": kernels_mont,
            "single_step_kernels_low_depth_barrett": kernels_barr,
            "grover_oracle_attacker_opt_barrett": orc_opt_barr,
            "grover_oracle_attacker_opt_mont": orc_opt_mont,
            "grover_oracle_codebase_walk_barrett": orc_code_barr,
            "model1_maxdepth_barrett": m1_barr,
            "model1_maxdepth_mont": m1_mont,
            "model1_maxdepth_codebase_walk": m1_code,
            "model1_codim1_hypothetical": m1_codim1,
            "model2_circuit_qram_barrett": m2_barr,
            "model2_circuit_qram_mont": m2_mont,
            "model3_free_qram": m3_barr,
            "classical": cl,
            "verdicts": {
                "classical_wes_pass_128_ops_dickman": cl_pass_ops,
                "classical_wes_pass_128_asymptotic": cl_pass_asymptotic,
                "classical_wes_pass_143_bitgates": cl_pass_gates,
                "classical_wes_pass_128_mem60": cl_pass_mem60,
                "model1_md64_quantum_only_pass_jnrv20": m1_q_only_pass_jnrv,
                "model1_md64_quantum_only_pass_nist2016": m1_q_only_pass_nist,
                "model1_md64_pass_jnrv20": m1_pass_jnrv,
                "model1_md64_pass_nist2016": m1_pass_nist,
                "model2_circuit_qram_pass_jnrv20": m2_pass_jnrv,
                "model2_circuit_qram_pass_nist2016": m2_pass_nist,
                "model3_free_qram_pass_aes_gate_uncon_b1": m3_pass_aes_gate_uncon_b1,
                "model3_free_qram_pass_aes_gate_md64_b1": m3_pass_aes_gate_md64_b1,
                "model3_free_qram_pass_q128_ops_dickman_b1": m3_pass_q128_dickman_b1,
                "model3_free_qram_pass_q128_asymptotic": m3_pass_q128_asymptotic,
            },
        }

    return results


def print_summary(res: Dict[str, object]) -> None:
    print("=" * 124)
    print("TRACK Z4 (PQC v6) — CONCRETE NIST QUANTUM RESOURCE EVALUATION (ALL 3 MODELS + EXACT DICKMAN SMOOTHNESS)")
    print("=" * 124)
    print("Dickman rho(u) self-test:", {k: f"{v:.2e}" for k, v in res["meta"]["dickman_self_test"].items()})

    print("\n[TABLE 1] EXACT REVERSIBLE ARITHMETIC & ORACLE COSTS (Low-Depth Barrett vs Compact Montgomery)")
    hdr1 = (
        f"{'Candidate':22s} | {'g':>1} | {'b':>3} | {'L':>3} | "
        f"{'Fp2 Mul T':>9} | {'Oracle T':>8} | {'Oracle G':>8} | {'Orac Df':>7} | {'Orac W':>7} | {'CodeStep T':>10}"
    )
    print(hdr1)
    print("-" * len(hdr1))
    for name, d in res["candidates"].items():
        p = d["params"]
        o = d["grover_oracle_attacker_opt_barrett"]
        oc = d["grover_oracle_codebase_walk_barrett"]
        m2t = math.log2(d["fp2_primitives_low_depth_barrett"]["M_2"]["t_count"])
        print(
            f"{name:22s} | {p['genus']:1d} | {p['bits']:3d} | {o['L_steps']:3d} | "
            f"2^{m2t:6.2f} | 2^{o['log2_t_count']:5.2f} | 2^{o['log2_total_gates']:5.2f} | "
            f"2^{o['log2_full_depth']:4.2f} | 2^{o['log2_width']:4.2f} | 2^{oc['log2_t_count']:7.2f}"
        )

    print("\n[TABLE 2] EXACT DICKMAN/HT SMOOTHNESS OVERHEAD (Classical Gen. Wesolowski & Quantum Tani-Wesolowski)")
    hdr2 = (
        f"{'Candidate':22s} | {'Cl p^g/3':>8} | {'+Smooth':>7} | {'Cl Ops':>7} | {'B* Cl':>6} | {'HT-Dk':>6} | "
        f"{'Cl M60':>7} | {'Q p^2g/9':>8} | {'+Sm(b1)':>7} | {'Q Ops':>7} | {'B* Q':>6}"
    )
    print(hdr2)
    print("-" * len(hdr2))
    for name, d in res["candidates"].items():
        cl = d["classical"]["wes_beta1_amortized"]
        m60 = d["classical"]["wes_mem_constrained"]["60"]["total_log2_fp2_ops"]
        m3 = d["model3_free_qram"]["beta1_unamortized"]
        ht_diff = f"{cl['ht_minus_dickman_bits']:+.2f}b" if cl["ht_minus_dickman_bits"] is not None else "  N/A "
        print(
            f"{name:22s} | {cl['base_p_exp']:8.2f} | {cl['smoothness_overhead_vs_p']:+7.2f} | "
            f"{cl['total_log2_fp2_ops']:7.2f} | 2^{cl['log2_B_opt']:4.1f} | {ht_diff:>6} | "
            f"{m60:7.2f} | {m3['base_p_exp']:8.2f} | {m3['smoothness_overhead_vs_p']:+7.2f} | "
            f"{m3['total_log2_fp2_ops']:7.2f} | 2^{m3['log2_B_opt']:4.1f}"
        )

    print("\n[TABLE 3] MODEL 1 (Zero-QRAM NIST MAXDEPTH), MODEL 2 (Circuit QRAM), MODEL 3 (Free QRAM) — log2(Gates / DW / Qubits)")
    print("  NIST L1 AES-128 MAXDEPTH=2^64: G-cost = 2^93 (JNRV20, G*D=2^157) / 2^106 (NIST16, G*D=2^170), DW = 2^96; Uncon G = 2^85")
    hdr3 = (
        f"{'Candidate':22s} | {'M1 MD40 G':>9} | {'M1 MD64 G':>9} | {'M1 G*D':>7} | {'M1 MD64 DW':>10} | "
        f"{'M1 Qub':>7} | {'M2 QRAM G':>9} | {'M2 QROAM':>8} | {'M3 Free G':>9} | {'M3 MD64 G':>9}"
    )
    print(hdr3)
    print("-" * len(hdr3))
    for name, d in res["candidates"].items():
        m1_40 = d["model1_maxdepth_barrett"]["40"]
        m1_64 = d["model1_maxdepth_barrett"]["64"]
        m1_64_m = d["model1_maxdepth_mont"]["64"]
        m2 = d["model2_circuit_qram_barrett"]
        m3 = d["model3_free_qram"]
        print(
            f"{name:22s} | {m1_40['log2_G_cost']:9.2f} | {m1_64['log2_G_cost']:9.2f} | "
            f"{m1_64['log2_GD_invariant']:7.2f} | {min(m1_64['log2_DW_cost'], m1_64_m['log2_DW_cost']):10.2f} | "
            f"{m1_64_m['log2_total_qubits']:7.2f} | {m2['optimal_r_qram']['log2_G_cost']:9.2f} | "
            f"{m2['qroam_grover_hybrid']['log2_G_cost']:8.2f} | "
            f"{m3['free_qram_uncon_log2_G_beta1']:9.2f} | {m3['free_qram_maxdepth64_log2_G_beta1']:9.2f}"
        )

    print("\n[TABLE 4] HONEST NIST LEVEL I PASS/FAIL MATRIX ACROSS ALL MODELS")
    hdr4 = (
        f"{'Candidate':22s} | {'Cl-128(Dk)':>10} | {'M1 Q-Only':>9} | {'M1 Full(J/N)':>12} | {'M2 QRAM(J/N)':>12} | "
        f"{'M3 FreeG>=85':>12} | {'M3 Q128(Dk)':>11} | {'M3 Q128(Asy)':>12}"
    )
    print(hdr4)
    print("-" * len(hdr4))
    for name, d in res["candidates"].items():
        v = d["verdicts"]
        yn = lambda b: "PASS" if b else "FAIL"
        m1s = f"{yn(v['model1_md64_pass_jnrv20'])}/{yn(v['model1_md64_pass_nist2016'])}"
        m2s = f"{yn(v['model2_circuit_qram_pass_jnrv20'])}/{yn(v['model2_circuit_qram_pass_nist2016'])}"
        print(
            f"{name:22s} | {yn(v['classical_wes_pass_128_ops_dickman']):>10} | "
            f"{yn(v['model1_md64_quantum_only_pass_nist2016']):>9} | {m1s:>12} | {m2s:>12} | "
            f"{yn(v['model3_free_qram_pass_aes_gate_uncon_b1']):>12} | "
            f"{yn(v['model3_free_qram_pass_q128_ops_dickman_b1']):>11} | "
            f"{yn(v['model3_free_qram_pass_q128_asymptotic']):>12}"
        )


def main() -> None:
    res = run_full_evaluation()
    print_summary(res)
    out_dir = os.path.dirname(os.path.abspath(__file__))
    out_path = os.path.join(out_dir, "quantum_cost_results.json")
    with open(out_path, "w") as fh:
        json.dump(res, fh, indent=2)
    print(f"\nSaved complete reproducible JSON to {out_path}")


if __name__ == "__main__":
    main()
