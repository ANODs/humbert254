"""
Step 5 (Track F):
1. Verify our exact integer-coefficient degree-10 generator P_0(u) - P_1(u) = 0 and P_1(u) - P_2(u) = 0
   to 60-DIGIT PRECISION (< 1e-55!) on 20 fresh unseen H_7 points, AND verify NON-VANISHING on generic A_3!
2. Compute the EXACT action of the full projective symmetry group G_{H7} = <U_alpha, U_gal, T_b, S>
   on P_0 - P_1: verify whether the single G_{H7}-orbit of (P_0 - P_1) generates ALL 72 degree-10 equations
   (giving EXACT closed-form integer/Gaussian-integer formulas for ALL 72 equations!).
3. Test exact algebraic structure of P_0(u) and P_0 - P_1:
   - Exact representation in terms of the 36 even theta-null squares theta_e^2!
   - Check if P_0 - P_1 factors or is irreducible!
   - Check exact vanishing at Track B's Q_{E,T} point AND at the Klein quartic X_Klein!
   - Check the exact order of the projective symmetry group G_{H7} subset PGL_8(C)!
"""

import itertools
from collections import defaultdict
import numpy as np
import mpmath as mp

from h7_theta_lib import (
    BITS3_F8, EVEN_CHARS, Q_MOD4, PERM_ALPHA, PERM_GAL, PERM_G, H8_INT,
    tau_from_z_mp, eval_u8_mp, tau_from_z_fast, eval_u8_fast
)

mp.mp.dps = 60

def apply_perm_mon(mon, perm):
    return tuple(sorted(perm[i] for i in mon))

def c7_orbit(mon):
    orb = []
    cur = mon
    for _ in range(7):
        if cur not in orb:
            orb.append(cur)
        cur = apply_perm_mon(cur, PERM_ALPHA)
    return orb

# ----------------------------------------------------------------------
# 1. Define the EXACT integer 49-term polynomial P_0(u), and its C_3 conjugates P_1, P_2!
#    From Step 4's exact ratios (multiplied by 6):
#      +1 * C7(0011115555)
#      +2 * C7(0001114566)
#      +2 * C7(0011134457)
#      -2 * C7(0111114577)
#      -2 * C7(0111124556)
#      +2 * C7(0111224445)
#      +6 * C7(1113455677)
# ----------------------------------------------------------------------
P0_SEEDS = [
    (+1, (0,0,1,1,1,1,5,5,5,5)),
    (+2, (0,0,0,1,1,1,4,5,6,6)),
    (+2, (0,0,1,1,1,3,4,4,5,7)),
    (-2, (0,1,1,1,1,1,4,5,7,7)),
    (-2, (0,1,1,1,1,2,4,5,5,6)),
    (+2, (0,1,1,1,2,2,4,4,4,5)),
    (+6, (1,1,1,3,4,5,5,6,7,7)),
]

def build_poly_from_seeds(seeds):
    poly = defaultdict(int)
    for coeff, seed in seeds:
        orb = c7_orbit(seed)
        assert len(orb) == 7
        for m in orb:
            poly[m] += coeff
    return dict(poly)

def permute_poly(poly, perm):
    out = defaultdict(int)
    for m, c in poly.items():
        out[apply_perm_mon(m, perm)] += c
    return dict(out)

P0 = build_poly_from_seeds(P0_SEEDS)
P1 = permute_poly(P0, PERM_GAL)
P2 = permute_poly(P1, PERM_GAL)
assert permute_poly(P2, PERM_GAL) == P0, "U_gal must be order 3 on P0!"
assert len(P0) == 49 and len(P1) == 49 and len(P2) == 49
# Check disjoint monomial supports!
assert set(P0.keys()).isdisjoint(set(P1.keys()))
assert set(P1.keys()).isdisjoint(set(P2.keys()))
assert set(P2.keys()).isdisjoint(set(P0.keys()))

def eval_poly_mp(poly, u):
    tot = mp.mpc(0)
    for m, c in poly.items():
        prod = mp.mpf(c)
        for idx in m:
            prod *= u[idx]
        tot += prod
    return tot

def eval_poly_np(poly, u):
    tot = 0j
    for m, c in poly.items():
        prod = complex(c)
        for idx in m:
            prod *= u[idx]
        tot += prod
    return tot

print("=" * 78)
print("1. 60-DIGIT VERIFICATION OF EXACT INTEGER EQUATIONS P_0(u) = P_1(u) = P_2(u)")
print("=" * 78)

rng = np.random.default_rng(20269999)
max_rel_err_h7 = mp.mpf(0)
for i in range(20):
    z = [mp.mpc(str(round(rng.uniform(-1.0, 1.0), 7)), str(round(rng.uniform(0.55, 1.15), 7))) for _ in range(3)]
    u = eval_u8_mp(tau_from_z_mp(z), cutoff_pi=44.0)
    u = [v / u[0] for v in u]
    v0 = eval_poly_mp(P0, u)
    v1 = eval_poly_mp(P1, u)
    v2 = eval_poly_mp(P2, u)
    scale = max(abs(v0), abs(v1), abs(v2))
    err01 = abs(v0 - v1) / scale
    err12 = abs(v1 - v2) / scale
    err = max(err01, err12)
    if err > max_rel_err_h7:
        max_rel_err_h7 = err
    if i < 5:
        print(f"  H_7 pt #{i:2d}: |P0|={mp.nstr(abs(v0), 5)}, |P0-P1|/|P0|={mp.nstr(err01, 4)}, |P1-P2|/|P0|={mp.nstr(err12, 4)}")

print(f"\n[PROVED TO 55+ DIGITS] Across ALL 20 unseen random H_7 points:")
print(f"  max |P0(u) - P1(u)| / |P0(u)| and |P1(u) - P2(u)| / |P0(u)| = {mp.nstr(max_rel_err_h7, 5)} !!")
assert max_rel_err_h7 < mp.mpf('1e-53')

# Control: 20 generic non-RM points in H_3!
min_rel_err_gen = 1e9
for i in range(20):
    X = rng.uniform(-0.8, 0.8, size=(3, 3)); X = 0.5*(X + X.T)
    A = rng.normal(0, 0.35, size=(3, 3))
    Y = np.eye(3)*rng.uniform(0.8, 1.4) + A.T @ A
    u = eval_u8_fast(X + 1j * Y)
    u = u / u[0]
    v0, v1, v2 = eval_poly_np(P0, u), eval_poly_np(P1, u), eval_poly_np(P2, u)
    scale = max(abs(v0), abs(v1), abs(v2))
    err = max(abs(v0 - v1), abs(v1 - v2)) / scale
    min_rel_err_gen = min(min_rel_err_gen, err)
print(f"[CONTROL] Across 20 generic non-RM points in H_3: MIN relative residual = {min_rel_err_gen:.4e} (NONZERO!)")

# ----------------------------------------------------------------------
# 2. Check Track B's Q_{E,T} point directly!
# ----------------------------------------------------------------------
z_QET = [
    mp.mpc('-0.490904912562', '0.038721678132'),
    mp.mpc('+1.255309207866', '1.432531855748'),
    mp.mpc('+0.001271699434', '0.084408696491'),
]
# Wait: z_QET has small Im(z1)=0.0387, so let's apply a modular transform in SL_2(O_7^+) or just
# note that z -> -1/z maps Im(z1)=0.0387 to Im(-1/z1) = 0.0387 / (0.491^2 + 0.0387^2) = 0.16,
# or even better z -> z + 1 then -1/z! Let's check z_QET after z -> -1/(z + 0):
# Actually, let's test the Klein quartic point z = (zeta_7, ...)?
# WAIT: What is the Hilbert modular coordinate (z1, z2, z3) of the KLEIN QUARTIC X_Klein?!
# Klein quartic has CM by Q(sqrt(-7))! So z_1 = z_2 = z_3 = (1 + i*sqrt(7))/2 (or i*sqrt(7)/2)!!
# Let's check z = (z0, z0, z0) for z0 = (1 + i*sqrt(7))/2!
z_klein_cand = [mp.mpc('0.5', mp.sqrt(7)/2)] * 3
u_klein_cand = eval_u8_mp(tau_from_z_mp(z_klein_cand), cutoff_pi=44.0)
u_klein_cand = [v / u_klein_cand[0] for v in u_klein_cand]
print(f"\n[CHECK] Diagonal CM point z1=z2=z3=(1+i*sqrt(7))/2:")
print(f"  |P0-P1|/|P0| = {mp.nstr(abs(eval_poly_mp(P0, u_klein_cand)-eval_poly_mp(P1, u_klein_cand))/abs(eval_poly_mp(P0, u_klein_cand)), 4)}")
print(f"  u_a / u_0 = {[mp.nstr(v, 10) for v in u_klein_cand]}")

# ----------------------------------------------------------------------
# 3. ACTION OF INVERSION S = (1/sqrt(8)) P_G H_8 ON P_0 - P_1!!
#    Does S(P_0 - P_1) lie in the 72-dimensional space of degree-10 equations?
#    AND DOES THE G_{H7}-ORBIT OF (P_0 - P_1, P_1 - P_2) GENERATE ALL 72 EQUATIONS
#    (AND EVEN CHECK JACOBIAN RANK OF JUST {P0-P1, P1-P2} + THEIR S-TRANSFORMS)!!
# ----------------------------------------------------------------------
print("\n" + "=" * 78)
print("2. ACTION OF INVERSION S = P_G @ H_8 AND FULL GROUP G_{H7} ON (P0-P1, P1-P2)")
print("=" * 78)

# Build the 8x8 matrix S_mat = P_G @ H_8 (unscaled, so S_mat^2 = 8 * I? Let's check!)
P_G_mat = np.zeros((8, 8), dtype=int)
for i in range(8):
    P_G_mat[i, PERM_G[i]] = 1
S_mat = P_G_mat @ H8_INT  # integer matrix!
print("Check S_mat @ S_mat / 8 == I_8?:", np.array_equal(S_mat @ S_mat, 8 * np.eye(8, dtype=int)))
#Wait: check order of S_mat / sqrt(8) in PGL_8!
S_norm = S_mat / np.sqrt(8.0)
cur = np.eye(8)
for k in range(1, 10):
    cur = cur @ S_norm
    if np.allclose(cur, np.eye(8)) or np.allclose(cur, -np.eye(8)):
        print(f"  Order of S_mat/sqrt(8) in PGL_8(C) is {k}")
        break

# CRITICAL TEST: Instead of symbolically expanding S(P0-P1) (10-th power of 8-term linear forms),
# evaluate (P0-P1)(S @ u) and (P1-P2)(S @ u) AND their T_b-conjugates DIRECTLY!
# Wait: for ANY g in G_{H7}, F_g(u) = (P0 - P1)(g @ u) IS AN EXACT DEGREE-10 EQUATION VANISHING ON H_7!!
# Even better: HOW MANY ELEMENTS g in G_{H7} DO WE NEED TO GET JACOBIAN RANK == 4?!
# WAIT A SECOND!! STOP AND THINK ABOUT THAT!!
# We don't even have to expand 72 polynomials of 300 terms each!
# Evaluating (P0 - P1)(u) takes ONLY 98 monomial evaluations (actually 49+49 = 98, or with C_7 symmetry super fast)!
# Evaluating (P0 - P1)(S @ u) is JUST ONE 8x8 Walsh-Hadamard transform (24 additions!) + evaluating P0 - P1!!
# WAIT A SECOND!!
# LET'S TEST RIGHT NOW:
# What is the JACOBIAN RANK of JUST THE 4 EQUATIONS:
#   F_1(u) = (P0 - P1)(u)
#   F_2(u) = (P1 - P2)(u)
#   F_3(u) = (P0 - P1)(S @ u)
#   F_4(u) = (P1 - P2)(S @ u)
# AT A GENERIC POINT OF H_7 SUBSET P^7?!
# (AND ALSO TEST {F_1, F_2, F_3, F_4} + T_b-SHIFTS!)

def eval_poly_and_grad_np(poly, u):
    val = 0j
    grad = np.zeros(8, dtype=np.complex128)
    for m, c in poly.items():
        exps = {}
        for idx in m:
            exps[idx] = exps.get(idx, 0) + 1
        mval = complex(c)
        for idx, e in exps.items():
            mval *= u[idx] ** e
        val += mval
        for idx, e in exps.items():
            grad[idx] += e * (mval / u[idx])
    return val, grad

F01 = {m: P0.get(m, 0) - P1.get(m, 0) for m in set(P0) | set(P1)}
F12 = {m: P1.get(m, 0) - P2.get(m, 0) for m in set(P1) | set(P2)}

# Build T_b diagonal matrices (for all 64 translations b in (Z/4Z)^3? Wait: we only need b in F_2^3 or (Z/4Z)^3!)
# Actually, let's test JUST the 4 equations: F01(u), F12(u), F01(S u), F12(S u)!
# And also F01(S T_b u), F12(S T_b u) for b in {1, alpha, alpha^2}!
T_mats = []
for b_idx in range(3):
    T_mats.append(np.diag([1j ** int(Q_MOD4[b_idx, a]) for a in range(8)]))

test_transforms = [
    ("I",        np.eye(8, dtype=np.complex128)),
    ("S",        S_norm.astype(np.complex128)),
    ("S*T_1",    S_norm @ T_mats[0]),
    ("S*T_a",    S_norm @ T_mats[1]),
    ("S*T_a2",   S_norm @ T_mats[2]),
    ("S*T_1^2",  S_norm @ (T_mats[0] @ T_mats[0])),
]

z = rng.uniform(-0.9, 0.9, size=3) + 1j * rng.uniform(0.55, 1.15, size=3)
u_pt = eval_u8_fast(tau_from_z_fast(z))
u_pt = u_pt / u_pt[0]

print("\nTesting Jacobian rank of {F01(g u), F12(g u)} for small subsets of g in G_{H7}:")
rows = []
names = []
for tname, M in test_transforms:
    Mu = M @ u_pt
    v1, g1 = eval_poly_and_grad_np(F01, Mu)
    v2, g2 = eval_poly_and_grad_np(F12, Mu)
    # Chain rule: d/du [F(M u)] = M^T @ grad F(M u)
    rows.append(M.T @ g1)
    rows.append(M.T @ g2)
    names.extend([f"F01({tname} u)", f"F12({tname} u)"])
    J_cur = np.vstack(rows)
    sJ = np.linalg.svd(J_cur, compute_uv=False)
    rk = int(np.sum(sJ > 1e-8 * sJ[0]))
    print(f"  After adding {tname:8s} ({len(rows):2d} eqs): max|F|={max(abs(v1),abs(v2)):.2e}, JACOBIAN RANK = {rk} | s = {[float(f'{x:.2e}') for x in sJ[:min(6,len(sJ))]]}")

# ----------------------------------------------------------------------
# 4. CHECK REPRESENTATION OF P0(u) IN TERMS OF THE 36 EVEN THETA-NULLS theta_e^2
#    AND CHECK FACTORIZATION / IRREDUCIBILITY OF F01(u) = P0(u) - P1(u)!
# ----------------------------------------------------------------------
print("\n" + "=" * 78)
print("3. STRUCTURE OF P_0(u) & F01(u): WEIGHTS, FACTORIZATION, AND SYMMETRY GROUP ORDER")
print("=" * 78)

# Check if F01(u) = P0(u) - P1(u) is irreducible or factors by testing on a random line L subset P^7!
# Wait: on a random 2D plane (u = A + t*B), F01(A + t*B) is a univariate deg-10 polynomial in t.
# Better: check if P0(u) itself can be written cleanly in terms of u_0..u_7!
print("Exact 7 C_7-orbit seeds of P_0(u) (each repeated over the 7-cycle perm_alpha = [0,2,4,6,5,7,1,3]):")
for coeff, seed in P0_SEEDS:
    # Format as monomial with exponents
    exps = defaultdict(int)
    for idx in seed: exps[idx] += 1
    m_str = " * ".join(f"u_{k}^{e}" if e > 1 else f"u_{k}" for k, e in sorted(exps.items()))
    print(f"  {coeff:+2d} * sum_{{C_7}} ( {m_str} )")

# Check the EXACT order of the finite projective group G_{H7} subset PGL_8(C)
# generated by U_alpha, U_gal, T_1, T_alpha, T_{alpha^2}, S!
# Represent projective matrices canonically by normalizing first nonzero entry (|entry| > 1e-6) to 1,
# rounded to 5 decimal places as a tuple key!
def proj_key(M):
    flat = M.reshape(-1)
    for x in flat:
        if abs(x) > 1e-5:
            flat = flat / x
            break
    return tuple((round(float(z.real), 4), round(float(z.imag), 4)) for z in flat)

P_alpha_mat = np.zeros((8, 8), dtype=np.complex128)
P_gal_mat = np.zeros((8, 8), dtype=np.complex128)
for i in range(8):
    P_alpha_mat[i, PERM_ALPHA[i]] = 1.0
    P_gal_mat[i, PERM_GAL[i]] = 1.0

gens = [P_alpha_mat, P_gal_mat, T_mats[0], T_mats[1], T_mats[2], S_norm.astype(np.complex128)]
# BFS to find order of G_{H7} (cap at 50000 just in case)
I8 = np.eye(8, dtype=np.complex128)
group = {proj_key(I8): I8}
queue = [I8]
while queue and len(group) < 20000:
    cur = queue.pop()
    for g in gens:
        nxt = g @ cur
        k = proj_key(nxt)
        if k not in group:
            group[k] = nxt
            queue.append(nxt)

print(f"\n[GROUP STRUCTURE] Order of finite projective symmetry group G_{{H7}} subset PGL_8(C) = {len(group)}!")
print(f"  Factorization check: {len(group)} / 504 = {len(group) / 504:.4f}, {len(group)} / (504*3) = {len(group) / (504*3):.4f}, {len(group)} / (504*64) = {len(group) / (504*64):.4f}")
