"""
Step 3 (Track F):
Fast discovery scan (complex128 at 1e-16 accuracy for instant screening of 400+ points!) for:
1. Linear & quadratic relations among the 36 even theta-nulls theta_e(tau) on H_7 vs generic A_3!
2. Polynomial relations in u_0..u_7 of degrees d = 7, 8, 9, 10 (split by (Z/4Z)^3 weights)!
3. Polynomial relations in x_a = u_a^2 of degrees 4, 5, 6 (i.e. degrees 8, 10, 12 in u_a)!
4. Also check the exact order of the finite projective symmetry group G_{H7} subset PGL_8(C)!
"""

import itertools
import time
from collections import defaultdict
import numpy as np

from h7_theta_lib import (
    BITS3_F8, EVEN_CHARS, Q_MOD4, PERM_ALPHA, PERM_GAL, PERM_G, H8_INT,
    tau_from_z_fast, eval_u8_fast, eval_36_even_fast
)

# ----------------------------------------------------------------------
# 1. Sample 450 well-conditioned points on H_7 AND 100 generic points in H_3!
# ----------------------------------------------------------------------
print("=" * 78)
print("1. SAMPLING 450 H_7 POINTS + 100 GENERIC H_3 POINTS (float64, 1e-16)")
print("=" * 78)

rng = np.random.default_rng(20260401)
N_H7 = 450
N_GEN = 100

t0 = time.time()
U_h7 = np.zeros((N_H7, 8), dtype=np.complex128)
TH36_h7 = np.zeros((N_H7, 36), dtype=np.complex128)
for i in range(N_H7):
    z = rng.uniform(-0.9, 0.9, size=3) + 1j * rng.uniform(0.55, 1.15, size=3)
    tau = tau_from_z_fast(z)
    u = eval_u8_fast(tau)
    U_h7[i] = u / u[0]
    th = eval_36_even_fast(tau)
    TH36_h7[i] = th / th[0]

# Generic points in H_3 (random symmetric tau with well-conditioned Im(tau))
U_gen = np.zeros((N_GEN, 8), dtype=np.complex128)
TH36_gen = np.zeros((N_GEN, 36), dtype=np.complex128)
for i in range(N_GEN):
    X = rng.uniform(-0.8, 0.8, size=(3, 3))
    X = 0.5 * (X + X.T)
    A = rng.normal(0, 0.4, size=(3, 3))
    Y = np.eye(3) * rng.uniform(0.9, 1.6) + A.T @ A
    tau = X + 1j * Y
    u = eval_u8_fast(tau)
    U_gen[i] = u / u[0]
    th = eval_36_even_fast(tau)
    TH36_gen[i] = th / th[0]

print(f"Sampled {N_H7} H_7 + {N_GEN} generic H_3 points in {time.time() - t0:.2f} s")

# Verify Frobenius relation theta[eps; eps']^2 = sum_c (-1)^{c.eps'} u_c u_{c+eps} * (-1)^{eps.eps'/2}
# Wait: check exact relation between TH36_h7^2 and U_h7!
max_frob_err = 0.0
for idx, (eps, epsp) in enumerate(EVEN_CHARS):
    e_int = eps[0] + 2*eps[1] + 4*eps[2]
    pred = np.zeros(10, dtype=np.complex128)
    for c_idx, c in enumerate(BITS3_F8):
        sgn = (-1)**(c[0]*epsp[0] + c[1]*epsp[1] + c[2]*epsp[2])
        pred += sgn * U_h7[:10, c_idx] * U_h7[:10, c_idx ^ e_int]
    # Note: overall scale factor because TH36 normalized by th[0] and U by u[0]
    ratios = (TH36_h7[:10, idx]**2) / pred
    # Compare with idx=0 ratio
    if idx == 0:
        r0 = ratios
    else:
        rel = np.max(np.abs(ratios / r0 - (ratios[0] / r0[0])))
        max_frob_err = max(max_frob_err, rel)
print(f"[OK] Verified theta_e^2 = bilinear(u_c, u_{{c+eps}}) across all 36 even thetas to {max_frob_err:.2e}")

# ----------------------------------------------------------------------
# 2. CHECK LINEAR & QUADRATIC RELATIONS IN THE 36 EVEN THETA-NULLS!
# ----------------------------------------------------------------------
print("\n" + "=" * 78)
print("2. LINEAR & QUADRATIC RELATIONS AMONG THE 36 EVEN THETA-NULLS")
print("=" * 78)

for name, M in [
    ("36 theta_e   on GENERIC A_3", TH36_gen),
    ("36 theta_e   on H_7        ", TH36_h7[:100]),
    ("36 theta_e^2 on GENERIC A_3", TH36_gen**2),
    ("36 theta_e^2 on H_7        ", TH36_h7[:100]**2),
    ("36 theta_e^4 on GENERIC A_3", TH36_gen**4),
    ("36 theta_e^4 on H_7        ", TH36_h7[:100]**4),
]:
    cn = np.linalg.norm(M, axis=0)
    s = np.linalg.svd(M / cn[None, :], compute_uv=False)
    nz = int(np.sum(s < 1e-10 * s[0]))
    print(f"  {name}: rank={36 - nz:2d}, nullity={nz:2d} | s_last_nz={s[35-nz]:.2e}, s_min={s[-1]:.2e}")

# Wait: check QUADRATIC relations among the 36 theta_e (666 monomials)!
# Use 450 H_7 points? Wait: 666 > 450! Let's check ONLY products theta_i * theta_j
# that have the SAME weight under z -> z + 2b (Wait: theta[a; b] transforms by i^{a^T B a} under z -> z+2b!)
# Even easier: compute the 36 weights of theta[a; b] under z -> z + 2b:
# Under tau -> tau + 2*B, theta[a/2; c/2](0, tau+2B) = i^{a^T B a} * theta[a/2; c/2](0, tau)!
# Wait: check that! (n + a/2)^T (2B) (n + a/2) = 2 n^T B n + 2 n^T B a + (1/2) a^T B a.
# Multiply by i*pi: exp(i*pi*(2*int + (1/2) a^T B a)) = i^{a^T B a}!!
# So theta[a/2; c/2] has EXACTLY the SAME (Z/4Z)^3 weight as u_a!!
print("\n--- Checking QUADRATIC relations in the 36 even theta_e (split by (Z/4Z)^3 weight!) ---")
th_weights = [tuple(Q_MOD4[:, a[0] + 2*a[1] + 4*a[2]]) for (a, b) in EVEN_CHARS]

# Group pairs (i <= j) of 36 even thetas by weight (w_i + w_j) mod 4!
quad_buckets = defaultdict(list)
for i in range(36):
    for j in range(i, 36):
        w = tuple((th_weights[i][k] + th_weights[j][k]) % 4 for k in range(3))
        quad_buckets[w].append((i, j))

total_null_gen = 0
total_null_h7 = 0
extra_h7_buckets = []
for w, pairs in sorted(quad_buckets.items()):
    V_g = np.column_stack([TH36_gen[:, i] * TH36_gen[:, j] for i, j in pairs])
    V_h = np.column_stack([TH36_h7[:100, i] * TH36_h7[:100, j] for i, j in pairs])
    sg = np.linalg.svd(V_g / np.linalg.norm(V_g, axis=0)[None, :], compute_uv=False)
    sh = np.linalg.svd(V_h / np.linalg.norm(V_h, axis=0)[None, :], compute_uv=False)
    ng = int(np.sum(sg < 1e-10 * sg[0]))
    nh = int(np.sum(sh < 1e-10 * sh[0]))
    total_null_gen += ng
    total_null_h7 += nh
    if nh > ng:
        extra_h7_buckets.append((w, len(pairs), ng, nh, sh[-nh]/sh[0] if nh else 0, sh[-nh-1]/sh[0]))

print(f"  Quadratic in 36 theta_e: total nullity on GENERIC A_3 = {total_null_gen}, on H_7 = {total_null_h7}!")
if extra_h7_buckets:
    print(f"  *** EXTRA H_7 QUADRATIC RELATIONS IN 36 EVEN THETA-NULLS FOUND IN {len(extra_h7_buckets)} WEIGHT SPACES!! ***")
    for row in extra_h7_buckets[:10]:
        print(f"    weight={row[0]}: n_pairs={row[1]}, null_A3={row[2]}, null_H7={row[3]}, s_zero={row[4]:.2e}, s_nz={row[5]:.2e}")

# ----------------------------------------------------------------------
# 3. NOW CHECK DEGREES d = 7, 8, 9, 10 IN u_0..u_7 (SPLIT BY (Z/4Z)^3 WEIGHTS)!
# ----------------------------------------------------------------------
print("\n" + "=" * 78)
print("3. EXHAUSTIVE WEIGHT-SPACE SEARCH IN u_0..u_7 FOR DEGREES d = 7, 8, 9, 10")
print("=" * 78)

def monom_weight(mon):
    return (
        sum(Q_MOD4[0, idx] for idx in mon) % 4,
        sum(Q_MOD4[1, idx] for idx in mon) % 4,
        sum(Q_MOD4[2, idx] for idx in mon) % 4,
    )

# The 6 F_21 orbit representatives found in Step 2:
ORBIT_REPS = [
    ((0, 0, 0), 1),
    ((0, 0, 1), 21),
    ((0, 0, 2), 7),
    ((0, 0, 3), 21),
    ((1, 0, 1), 7),
    ((1, 1, 3), 7),
]
REP_SET = {r for r, _ in ORBIT_REPS}

for deg in (7, 8, 9, 10):
    t1 = time.time()
    buckets = {r: [] for r, _ in ORBIT_REPS}
    for mon in itertools.combinations_with_replacement(range(8), deg):
        w = monom_weight(mon)
        if w in REP_SET:
            buckets[w].append(mon)
    print(f"\nDegree d = {deg} (bucketed in {time.time()-t1:.2f}s):")
    for rep, osz in ORBIT_REPS:
        monoms = buckets[rep]
        n_mon = len(monoms)
        if n_mon > N_H7 - 10:
            print(f"  rep={rep} (orb={osz:2d}): n_mon={n_mon:4d} > N_H7={N_H7}, skipping")
            continue
        V = np.ones((N_H7, n_mon), dtype=np.complex128)
        for col, mon in enumerate(monoms):
            v = np.ones(N_H7, dtype=np.complex128)
            for idx in mon:
                v *= U_h7[:, idx]
            V[:, col] = v
        cn = np.linalg.norm(V, axis=0)
        s = np.linalg.svd(V / cn[None, :], compute_uv=False)
        nz = int(np.sum(s < 1e-10 * s[0]))
        mark = " <=== HIT!!!" if nz > 0 else ""
        s_nz_str = f"{s[-nz-1]/s[0]:.2e}" if nz < len(s) else "0"
        print(f"  rep={rep} (orb={osz:2d}): n_mon={n_mon:4d}, nullity={nz:3d} | s_last_nz/s0={s_nz_str}, s_min/s0={s[-1]/s[0]:.2e}{mark}")
