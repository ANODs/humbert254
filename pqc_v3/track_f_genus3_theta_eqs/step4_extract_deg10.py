"""
Step 4 (Track F):
DISCOVERY EXTRACTION OF THE DEGREE-10 DEFINING EQUATIONS OF H_7 SUBSET P^7!
1. Check ALL 4 hitting weight orbits at degree 10 on GENERIC A_3 points (confirm 0 nullity on A_3!).
2. Decompose weight (0,0,0) (310 monomials, nullity 2) under F_21 = C_7 rtimes C_3!
3. Extract ALL 72 degree-10 equations (or exact basis in all 4 orbits), compute the EXACT
   JACOBIAN RANK at generic points of H_7 subset P^7 (testing if rank == 4 => codim 4 => dim 3!!).
4. Recompute the exact equations at 60-digit mpmath precision, recover EXACT integer/algebraic
   coefficients, and verify to < 1e-50 on 20 fresh unseen H_7 points!
"""

import itertools
import time
from collections import defaultdict
import numpy as np
import mpmath as mp

from h7_theta_lib import (
    BITS3_F8, Q_MOD4, PERM_ALPHA, PERM_GAL, PERM_G, H8_INT,
    tau_from_z_fast, eval_u8_fast, tau_from_z_mp, eval_u8_mp
)

mp.mp.dps = 60

def monom_weight(mon):
    return (
        sum(Q_MOD4[0, idx] for idx in mon) % 4,
        sum(Q_MOD4[1, idx] for idx in mon) % 4,
        sum(Q_MOD4[2, idx] for idx in mon) % 4,
    )

def apply_perm_mon(mon, perm):
    return tuple(sorted(perm[i] for i in mon))

# ----------------------------------------------------------------------
# 1. Sample 400 H_7 points and 350 GENERIC A_3 points (float64)
# ----------------------------------------------------------------------
print("=" * 78)
print("1. TESTING DEGREE-10 HITS ON GENERIC A_3 VS H_7")
print("=" * 78)

rng = np.random.default_rng(1234567)
N_H7 = 400
N_GEN = 360

U_h7 = np.zeros((N_H7, 8), dtype=np.complex128)
for i in range(N_H7):
    z = rng.uniform(-0.9, 0.9, size=3) + 1j * rng.uniform(0.55, 1.15, size=3)
    u = eval_u8_fast(tau_from_z_fast(z))
    U_h7[i] = u / u[0]

U_gen = np.zeros((N_GEN, 8), dtype=np.complex128)
for i in range(N_GEN):
    X = rng.uniform(-0.8, 0.8, size=(3, 3))
    X = 0.5 * (X + X.T)
    A = rng.normal(0, 0.35, size=(3, 3))
    Y = np.eye(3) * rng.uniform(0.8, 1.4) + A.T @ A
    u = eval_u8_fast(X + 1j * Y)
    U_gen[i] = u / u[0]

# Bucket ALL degree-10 monomials by weight
buckets10 = defaultdict(list)
for mon in itertools.combinations_with_replacement(range(8), 10):
    buckets10[monom_weight(mon)].append(mon)

HIT_REPS = [((0,0,0), 1), ((0,0,2), 7), ((0,0,3), 21), ((1,0,1), 7)]

nullspaces_rep = {}
for rep, osz in HIT_REPS:
    monoms = buckets10[rep]
    def build_V(U):
        V = np.ones((U.shape[0], len(monoms)), dtype=np.complex128)
        for col, mon in enumerate(monoms):
            v = np.ones(U.shape[0], dtype=np.complex128)
            for idx in mon:
                v *= U[:, idx]
            V[:, col] = v
        return V
    Vh7 = build_V(U_h7)
    Vgen = build_V(U_gen)

    cn_h = np.linalg.norm(Vh7, axis=0)
    _, sh, Vhh = np.linalg.svd(Vh7 / cn_h[None, :], full_matrices=False)
    nz_h = int(np.sum(sh < 1e-11 * sh[0]))

    cn_g = np.linalg.norm(Vgen, axis=0)
    sg = np.linalg.svd(Vgen / cn_g[None, :], compute_uv=False)
    nz_g = int(np.sum(sg < 1e-11 * sg[0]))

    print(f"  Weight {rep} (orb={osz:2d}, n_mon={len(monoms)}): "
          f"H_7 nullity={nz_h} (s_min={sh[-1]/sh[0]:.2e}, s_nz={sh[-nz_h-1]/sh[0]:.2e}) | "
          f"GENERIC A_3 nullity={nz_g} (s_min={sg[-1]/sg[0]:.2e})")

    # Extract un-normalized nullspace basis vectors (2 x n_mon)
    vecs = []
    for k in range(nz_h):
        vec = Vhh[-(k+1)].conj() / cn_h
        vecs.append(vec)
    nullspaces_rep[rep] = (monoms, vecs)

# ----------------------------------------------------------------------
# 2. Check symmetry action of F_21 on weight (0,0,0) nullspace!
# ----------------------------------------------------------------------
print("\n" + "=" * 78)
print("2. SYMMETRY DECOMPOSITION OF THE 2D NULLSPACE AT WEIGHT (0,0,0)")
print("=" * 78)

mon0, vecs0 = nullspaces_rep[(0, 0, 0)]
mon0_idx = {m: i for i, m in enumerate(mon0)}

# Build permutation matrices on mon0 for PERM_ALPHA (order 7) and PERM_GAL (order 3)
def act_on_vec(vec, perm):
    out = np.zeros_like(vec)
    for i, m in enumerate(mon0):
        m2 = apply_perm_mon(m, perm)
        out[mon0_idx[m2]] = vec[i]
    return out

# Orthonormalize the 2D nullspace basis
B0 = np.column_stack(vecs0)  # (310, 2)
Q0, _ = np.linalg.qr(B0)     # (310, 2) orthonormal columns

# Compute 2x2 representation matrices of U_alpha and U_gal on the 2D nullspace!
M_a = Q0.conj().T @ np.column_stack([act_on_vec(Q0[:, 0], PERM_ALPHA), act_on_vec(Q0[:, 1], PERM_ALPHA)])
M_g = Q0.conj().T @ np.column_stack([act_on_vec(Q0[:, 0], PERM_GAL),   act_on_vec(Q0[:, 1], PERM_GAL)])
print("2x2 action of U_alpha (order 7) on weight-(0,0,0) nullspace:")
print("  eigenvalues:", np.linalg.eigvals(M_a))
print("  |M_a - I_2| =", np.linalg.norm(M_a - np.eye(2)))
print("2x2 action of U_gal (order 3) on weight-(0,0,0) nullspace:")
eigs_g, evecs_g = np.linalg.eig(M_g)
print("  eigenvalues:", eigs_g)

# Check if we can decompose into C_7-orbits (size 1 or 7) and F_21-orbits (size 1, 3, 7, 21)!
# Wait: since |M_a - I_2| == 0, EVERY relation in weight (0,0,0) is C_7-INVARIANT!
# Let's group the 310 monomials of weight (0,0,0) into C_7-orbits!
seen_m = set()
c7_orbits = []
for m in mon0:
    if m in seen_m: continue
    orb = []
    cur = m
    while cur not in seen_m:
        seen_m.add(cur)
        orb.append(cur)
        cur = apply_perm_mon(cur, PERM_ALPHA)
    c7_orbits.append(sorted(orb))

print(f"\nThe 310 monomials of weight (0,0,0) collapse into ONLY {len(c7_orbits)} C_7-orbits!")
# Check sizes of C_7 orbits
orb_sizes = defaultdict(int)
for o in c7_orbits:
    orb_sizes[len(o)] += 1
print("  C_7-orbit size counts:", dict(orb_sizes))

# Group C_7-orbits into F_21-orbits!
c7_to_idx = {o[0]: i for i, o in enumerate(c7_orbits)}
seen_o = set()
f21_orbits = []
for i, o in enumerate(c7_orbits):
    if i in seen_o: continue
    # Apply PERM_GAL to o[0]
    grp = []
    cur = o[0]
    for _ in range(3):
        # Find canonical rep of C_7-orbit containing cur
        c7_cur = cur
        best = cur
        for _ in range(7):
            if c7_cur < best: best = c7_cur
            c7_cur = apply_perm_mon(c7_cur, PERM_ALPHA)
        j = c7_to_idx[best]
        if j not in seen_o:
            seen_o.add(j)
            grp.append(j)
        cur = apply_perm_mon(cur, PERM_GAL)
    f21_orbits.append(grp)

print(f"Which further collapse into ONLY {len(f21_orbits)} F_21-orbits!")

# Inspect the 2 eigenvectors of U_gal inside the 2D nullspace!
for k in range(2):
    v = Q0 @ evecs_g[:, k]
    # Extract coefficient on each C_7-orbit representative!
    c7_coeffs = np.array([v[mon0_idx[o[0]]] for o in c7_orbits])
    # Verify constant on each C_7-orbit!
    max_orb_diff = max(abs(v[mon0_idx[m]] - c7_coeffs[oi]) for oi, o in enumerate(c7_orbits) for m in o)
    # Normalize by largest entry
    m_i = int(np.argmax(np.abs(c7_coeffs)))
    c7_coeffs = c7_coeffs / c7_coeffs[m_i]
    nz_count = int(np.sum(np.abs(c7_coeffs) > 1e-6))
    print(f"\n  Nullspace eigenvector #{k} (U_gal eig = {eigs_g[k]:.6f}): max C_7-orbit diff = {max_orb_diff:.2e}, nonzero C_7-orbits = {nz_count} / {len(c7_orbits)}")
    # Print ALL nonzero C_7-orbit coefficients!
    for oi, c in enumerate(c7_coeffs):
        if abs(c) > 1e-6:
            m_str = "".join(str(x) for x in c7_orbits[oi][0])
            print(f"    orb#{oi:2d} (sz={len(c7_orbits[oi])}, rep={m_str}): {c.real:+.10f} {c.imag:+.10f}i")

# ----------------------------------------------------------------------
# 3. COMPUTE THE EXACT JACOBIAN RANK OF ALL 72 DEGREE-10 EQUATIONS IN P^7!
# ----------------------------------------------------------------------
print("\n" + "=" * 78)
print("3. EXACT JACOBIAN RANK OF THE 72 DEGREE-10 EQUATIONS AT GENERIC H_7 POINTS")
print("=" * 78)

# Generate all 72 degree-10 equations by applying F_21 (21 elements: alpha^r * gal^s) to the 4 orbit reps!
# Build all 21 permutations of F_21
def compose_perm(p1, p2):
    return [p1[p2[i]] for i in range(8)]

f21_perms = []
p_g = list(range(8))
for s in range(3):
    p_a = p_g
    for r in range(7):
        f21_perms.append(p_a)
        p_a = compose_perm(PERM_ALPHA, p_a)
    p_g = compose_perm(PERM_GAL, p_g)
assert len(set(tuple(p) for p in f21_perms)) == 21

# Build full list of 72 polynomials as list of (monoms, coeffs)
all_72_polys = []
seen_weights = set()
for rep, osz in HIT_REPS:
    monoms_rep, vecs_rep = nullspaces_rep[rep]
    for perm in f21_perms:
        # Map rep monomials via perm
        m_test = apply_perm_mon(monoms_rep[0], perm)
        w_new = monom_weight(m_test)
        if w_new in seen_weights:
            continue
        seen_weights.add(w_new)
        monoms_new = [apply_perm_mon(m, perm) for m in monoms_rep]
        for vec in vecs_rep:
            all_72_polys.append((w_new, monoms_new, vec))

print(f"Generated {len(all_72_polys)} degree-10 polynomials across {len(seen_weights)} distinct weights!")
assert len(all_72_polys) == 72

# Evaluate the 72 x 8 Jacobian matrix J[eq, var] = dF_eq / du_var at 5 fresh random H_7 points!
def eval_poly_and_grad(monoms, coeffs, u_pt):
    val = 0j
    grad = np.zeros(8, dtype=np.complex128)
    for mon, c in zip(monoms, coeffs):
        if abs(c) < 1e-13: continue
        # Compute monomial value and derivatives cleanly
        # Count exponents
        exps = {}
        for idx in mon:
            exps[idx] = exps.get(idx, 0) + 1
        mval = 1.0 + 0j
        for idx, e in exps.items():
            mval *= u_pt[idx] ** e
        val += c * mval
        for idx, e in exps.items():
            grad[idx] += c * e * (mval / u_pt[idx])
    return val, grad

for pt_i in range(3):
    z = rng.uniform(-0.9, 0.9, size=3) + 1j * rng.uniform(0.6, 1.1, size=3)
    u_pt = eval_u8_fast(tau_from_z_fast(z))
    u_pt = u_pt / u_pt[0]
    vals = np.zeros(72, dtype=np.complex128)
    J = np.zeros((72, 8), dtype=np.complex128)
    for eq_i, (w, monoms, coeffs) in enumerate(all_72_polys):
        vals[eq_i], J[eq_i] = eval_poly_and_grad(monoms, coeffs, u_pt)
    # Check Euler's theorem: J @ u_pt == 10 * vals == 0!
    euler_err = np.linalg.norm(J @ u_pt)
    sJ = np.linalg.svd(J, compute_uv=False)
    rank_J = int(np.sum(sJ > 1e-7 * sJ[0]))
    print(f"  Fresh H_7 pt #{pt_i}: max|F(u)|={np.max(np.abs(vals)):.2e}, |J@u|={euler_err:.2e}, "
          f"JACOBIAN RANK = {rank_J} | singular values = {[float(f'{x:.2e}') for x in sJ]}")
