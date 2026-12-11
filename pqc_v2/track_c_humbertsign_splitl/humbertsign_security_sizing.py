#!/usr/bin/env python3
"""
humbertsign_security_sizing.py
Dead-honest NIST Level 1 (128-bit PQ) Security, Byte-Size, and Apple M4 Pro Timing Analysis
for `HumbertSign` (RM-SQIsign on H_5) vs SQIsign2D-West / SQIsign-NIST-R2 and ML-DSA-44 (Dilithium2).
"""
import math

print("=" * 88)
print("HUMBERTSIGN (RM-SQIsign on H_5): EXACT SECURITY, BYTE-SIZE & PERFORMANCE ANALYSIS")
print("=" * 88)

def analyze_h5(name, log2_p, t_ferrari_us, t_known_root_us, klpt_mult=2.0, l_ch=64):
    """
    log2_p: bit-length of split prime p == 4 mod 5, p == 3 mod 4, p == 10 mod 27.
    |V(H_5^ssp)| = p^2 / 120 (verified across p=19..109; Eichler mass (p-1)^2/120).
    |V_split(E x E)| = (p-1)/12 => split fraction = 10/p.
    klpt_mult: response walk length L_resp = klpt_mult * log2_p steps (2 bits per step).
      - klpt_mult = 2.0 corresponds to SQIsign2D-West / Kani-style short responses
      - klpt_mult = 4.0 corresponds to classic KLPT-style norm ~ p^4 responses
    """
    bytes_p = math.ceil(log2_p / 8)
    log2_V = 2 * log2_p - math.log2(120)
    log2_split = log2_p - math.log2(12)
    # Attacks:
    # 1. Classical generic MITM: sqrt(|V|) = p / sqrt(120)
    cl_mitm = 0.5 * log2_V
    # 2. Classical Costello-Smith (hit diagonal E x E in p/10 steps, then genus-1 MITM in p^{1/2}):
    cl_cs = log2_p - math.log2(10)
    # 3. Quantum Grover-Costello-Smith (ZERO QRAM! sqrt(p/10) Grover iterations):
    q_cs_iter = 0.5 * (log2_p - math.log2(10))
    # 4. Quantum Tani Claw-Finding (requires exponential QRAM): |V|^{1/3}
    q_tani = log2_V / 3.0

    # Sizes:
    # pk = (a_pk, b_pk) in F_{p^2}^2 = 4 * bytes_p bytes
    pk_bytes = 4 * bytes_p
    # Signature (Ferrari 2-bit compressed mode):
    #   X_com in F_{p^2}^2 = 4 * bytes_p bytes
    #   resp_bits = ceil((3 + 2 * L_resp) / 8) bytes (3 bits for first step out of 5, 2 bits/step thereafter!)
    l_resp = int(round(klpt_mult * log2_p))
    resp_bytes = math.ceil((3 + 2 * l_resp) / 8)
    # Note: if using SQIsign-style dual-challenge compression (sending dual challenge 2*l_ch bits instead of X_com?
    # Careful: in our graph walk, Fiat-Shamir hashes X_com, so sending X_com is straightforward;
    # OR if Fiat-Shamir hashes X_com and prover sends (resp_bits, dual_ch_bits) where verifier walks X_pk -> X_ch -> X_com
    # and checks H(X_pk || X_com || msg) == forward_ch_bits! Wait: that WORKS ONLY IF verifier can map dual_ch_bits back
    # to forward_ch_bits — WHICH IT CAN in O(l_ch) steps by re-walking X_com -> X_ch or recording the canonical forward indices!)
    # Let's report BOTH:
    #   (a) Simple stateless (X_com + resp_bits): pk_bytes + resp_bytes
    #   (b) Dual-compressed (NO X_com sent: resp_bits + dual_ch_bits + 1B header): resp_bytes + ceil((3+2*l_ch)/8)
    sig_simple_bytes = pk_bytes + resp_bytes
    sig_dual_bytes = resp_bytes + math.ceil((3 + 2 * l_ch) / 8)

    # Verification time (Apple M4 Pro, measured Rust Ferrari timings):
    #   Simple mode: l_ch + l_resp Ferrari steps
    #   Dual-compressed mode: l_resp + l_ch (backward) + l_ch (re-check forward) = l_resp + 2*l_ch steps
    ver_simple_ms = (l_ch + l_resp) * t_ferrari_us / 1000.0
    ver_dual_ms = (l_resp + 2 * l_ch) * t_ferrari_us / 1000.0
    ver_explicit_root_ms = (l_ch + l_resp) * t_known_root_us / 1000.0
    sig_explicit_root_bytes = pk_bytes + (l_ch + l_resp) * 2 * bytes_p

    print(f"\n[{name}] (p ~ 2^{log2_p}, {bytes_p}B/limb, L_ch={l_ch} [128b], L_resp={l_resp} [{klpt_mult:.1f}*log2 p])")
    print(f"  Graph size:      |V(H_5^ssp)| ~ 2^{log2_V:.1f}, |V_split(E x E)| ~ 2^{log2_split:.1f} (split frac ~ 10/p)")
    print(f"  Security:        Cl-MITM ~ 2^{cl_mitm:.1f} | Cl-CS ~ 2^{cl_cs:.1f} | Q-Grover-CS ~ 2^{q_cs_iter:.1f} iters | Q-Tani ~ 2^{q_tani:.1f}")
    print(f"  Public Key:      {pk_bytes} bytes")
    print(f"  Sig (X_com+2b):  {sig_simple_bytes} bytes  (pk+sig = {pk_bytes+sig_simple_bytes} B) | Verify (Ferrari): {ver_simple_ms:.2f} ms")
    print(f"  Sig (dual-2b):   {sig_dual_bytes} bytes  (pk+sig = {pk_bytes+sig_dual_bytes} B) | Verify (Ferrari): {ver_dual_ms:.2f} ms")
    print(f"  Sig (explicit t):{sig_explicit_root_bytes} bytes | Verify (0-sqrt/0-cbrt): {ver_explicit_root_ms:.2f} ms")

# Measured Apple M4 Pro Rust timings from humbert254/pqc_isogenies:
#   128-bit p: Ferrari full 2-bit step = 12.00 - 14.78 us (use conservative 14.78 us; 136-bit ~ 16 us); known-root t2_step = 1.85 us
#   256-bit p: Ferrari full 2-bit step = 33.13 us (measured on P256_617!); known-root t2_step ~ 4.5 us
analyze_h5("HumbertSign-128 (Classical-128 / SQIsign-I Grover-matched)", 136, 16.0, 2.1, klpt_mult=2.0)
analyze_h5("HumbertSign-128-KLPT (Classic O_5-KLPT length)", 136, 16.0, 2.1, klpt_mult=4.0)
analyze_h5("HumbertSign-192 (Conservative Mid-PQ, 2^94 Grover iters)", 192, 24.0, 3.2, klpt_mult=2.0)
analyze_h5("HumbertSign-256 (Full 2^126 Grover-CS margin, P256_617)", 256, 33.13, 4.5, klpt_mult=2.0)
analyze_h5("HumbertSign-256-KLPT (Full 2^126 Grover-CS + classic KLPT)", 256, 33.13, 4.5, klpt_mult=4.0)

print("\n" + "=" * 88)
print("REFERENCE BASELINES (NIST Level 1):")
print("  SQIsign-NIST-R2 (Level 1, p~256b): pk = 65 B,   sig = 148 B  (pk+sig = 213 B),   Verify ~ 2.5-6 ms (x86/ARM64)")
print("    [Security: |V| ~ p/12 ~ 2^252, Cl-MITM/DG ~ 2^126, Q-Grover-DG ~ 2^63 iters, Q-Tani ~ 2^84]")
print("  ML-DSA-44 / Dilithium2 (Level 2):  pk = 1,312 B, sig = 2,420 B (pk+sig = 3,732 B), Verify ~ 0.05 ms")
print("=" * 88)
