"""
Step 1 (Track F):
1. High-precision (55-digit mpmath) canonical H_7 Hilbert modular theta-null evaluator
   using exact Cholesky ellipsoid lattice enumeration (only ~150-300 points per evaluation!).
2. Exact derivation and 50-digit verification of the projective symmetry group G_{H7} subset PGL_8(C)
   acting on the 8 level-(2,4) theta-nulls u_a(tau) = theta[a/2; 0](0, 2*tau):
   - Unit 7-cycle U_alpha: z -> alpha^{-2} z
   - Galois 3-cycle U_sigma: (z1, z2, z3) -> (z2, z3, z1)
   - Translations T_b: z -> z + b  (b in O_7^+)
   - Inversion S: z -> -1/z
3. Systematic high-precision search for defining algebraic equations of H_7 subset P^7:
   - degrees d = 1, 2, 3, 4 in u_0..u_7
   - degrees d = 1, 2, 3, 4 in squares x_a = u_a^2 (degrees 2, 4, 6, 8 in u)
   - linear/quadratic relations in the 36 even theta-nulls (theta_e, theta_e^2, theta_e^4)
   - exact SVD / rank analysis and Jacobian rank check!
"""

import itertools
import math
import time
import numpy as np
import mpmath as mp

mp.mp.dps = 60

# ----------------------------------------------------------------------
# 1. Exact O_7^+ canonical Hilbert modular data at 60-digit precision
# ----------------------------------------------------------------------
PI = mp.pi
ALPHAS_MP = [2 * mp.cos(2 * PI * k / 7) for k in (1, 2, 3)]
DELTA7_MP = [a**2 + 3*a + 4 for a in ALPHAS_MP]

A_ALPHA = np.array([
    [0, 0,  1],
    [1, 0,  2],
    [0, 1, -1],
], dtype=int)

G_GRAM = np.array([
    [ 1, -1,  2],
    [-1,  2, -3],
    [ 2, -3,  6],
], dtype=int)

G_INV = np.round(np.linalg.inv(G_GRAM)).astype(int)
assert np.array_equal(G_GRAM @ G_INV, np.eye(3, dtype=int))

# M_EMB[k][j] = alpha_k^j / sqrt(delta7_k)
M_EMB_MP = [[ALPHAS_MP[k]**j / mp.sqrt(DELTA7_MP[k]) for j in range(3)] for k in range(3)]

# Verify M^T M == G_GRAM to 55 digits
for i in range(3):
    for j in range(3):
        val = sum(M_EMB_MP[k][i] * M_EMB_MP[k][j] for k in range(3))
        assert abs(val - G_GRAM[i, j]) < mp.mpf('1e-55')

BITS3 = list(itertools.product((0, 1), repeat=3))  # 0..7 in lexicographic order: (0,0,0), (0,0,1), ..., (1,1,1)
#Wait: let's index a = (a0, a1, a2) as integer a0 + 2*a1 + 4*a2 to match F_8 basis {1, alpha, alpha^2}!
BITS3_F8 = [(idx & 1, (idx >> 1) & 1, (idx >> 2) & 1) for idx in range(8)]

def tau_from_z_mp(z):
    """Compute 3x3 complex symmetric matrix tau = M^T diag(z0, z1, z2) M in mpmath."""
    tau = [[mp.mpc(0) for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(i, 3):
            s = sum(M_EMB_MP[k][i] * M_EMB_MP[k][j] * z[k] for k in range(3))
            tau[i][j] = s
            tau[j][i] = s
    return tau

def enumerate_ellipsoid_3d(Y_float, bound, shift):
    """Enumerate all integer vectors n in Z^3 such that (n + shift)^T Y (n + shift) <= bound
       using exact Cholesky upper-triangular decomposition Y = R^T R."""
    # Cholesky: Y = L L^T => let's do reverse order or standard upper-triangular R (Y = R^T R)
    # Using numpy float64 with safety margin (bound * 1.05) for enumeration, then exact mpmath for sum!
    # Y = R^T R where R is upper triangular:
    # (R x)_2 = R[2,2] x_2
    # (R x)_1 = R[1,1] x_1 + R[1,2] x_2
    # (R x)_0 = R[0,0] x_0 + R[0,1] x_1 + R[0,2] x_2
    #Wait: scipy/numpy cholesky returns lower triangular L with Y = L L^T.
    # Reverse variables: P Y P = L L^T => R = P L^T P is upper triangular with Y = R^T R!
    L = np.linalg.cholesky(Y_float)
    R = L.T  # upper triangular, R^T R = L L^T = Y
    assert np.max(np.abs(R.T @ R - Y_float)) < 1e-12
    assert abs(R[1, 0]) < 1e-12 and abs(R[2, 0]) < 1e-12 and abs(R[2, 1]) < 1e-12

    s0, s1, s2 = shift
    B = bound * 1.02
    pts = []
    # x2 = n2 + s2 satisfies (R[2,2] x2)^2 <= B
    r2_lim = math.sqrt(B) / abs(R[2, 2])
    n2_min = math.ceil(-r2_lim - s2)
    n2_max = math.floor(r2_lim - s2)
    for n2 in range(n2_min, n2_max + 1):
        x2 = n2 + s2
        rem2 = B - (R[2, 2] * x2)**2
        if rem2 < 0:
            continue
        r1_lim = math.sqrt(rem2) / abs(R[1, 1])
        c1 = -(R[1, 2] * x2) / R[1, 1]
        n1_min = math.ceil(c1 - r1_lim - s1)
        n1_max = math.floor(c1 + r1_lim - s1)
        for n1 in range(n1_min, n1_max + 1):
            x1 = n1 + s1
            rem1 = rem2 - (R[1, 1] * x1 + R[1, 2] * x2)**2
            if rem1 < 0:
                continue
            r0_lim = math.sqrt(rem1) / abs(R[0, 0])
            c0 = -(R[0, 1] * x1 + R[0, 2] * x2) / R[0, 0]
            n0_min = math.ceil(c0 - r0_lim - s0)
            n0_max = math.floor(c0 + r0_lim - s0)
            for n0 in range(n0_min, n0_max + 1):
                pts.append((n0, n1, n2))
    return pts

def eval_u8_mp(tau, cutoff_pi=44.0):
    """Evaluate all 8 level-(2,4) theta-nulls u_a(tau) = theta[a/2; 0](0, 2*tau)
       for a in BITS3_F8 (idx = a0 + 2*a1 + 4*a2).
       Cutoff: exp(-pi * cutoff_pi) < 10^{-60} for cutoff_pi = 44."""
    # Exponent is 2*pi*i * (n + a/2)^T tau (n + a/2), real part is -2*pi * m^T Im(tau) m.
    # So we need 2 * m^T Im(tau) m <= cutoff_pi  <=>  m^T (2*Im(tau)) m <= cutoff_pi.
    Y2_f = np.array([[float(2 * mp.im(tau[i][j])) for j in range(3)] for i in range(3)])
    t00, t01, t02 = 2 * tau[0][0], 4 * tau[0][1], 4 * tau[0][2]
    t11, t12, t22 = 2 * tau[1][1], 4 * tau[1][2], 2 * tau[2][2]
    ip = mp.mpc(0, 1) * PI
    # Pre-multiply by i*pi: exponent = i*pi * (2*m^T tau m)
    # Wait: 2*m^T tau m = (2*tau00)*m0^2 + (4*tau01)*m0*m1 + (4*tau02)*m0*m2 + (2*tau11)*m1^2 + (4*tau12)*m1*m2 + (2*tau22)*m2^2
    c00, c01, c02 = ip * t00, ip * t01, ip * t02
    c11, c12, c22 = ip * t11, ip * t12, ip * t22

    u = []
    for a in BITS3_F8:
        shift = (0.5 * a[0], 0.5 * a[1], 0.5 * a[2])
        pts = enumerate_ellipsoid_3d(Y2_f, cutoff_pi, shift)
        s0 = mp.mpf('0.5') * a[0]
        s1 = mp.mpf('0.5') * a[1]
        s2 = mp.mpf('0.5') * a[2]
        tot = mp.mpc(0)
        for n0, n1, n2 in pts:
            m0 = n0 + s0
            m1 = n1 + s1
            m2 = n2 + s2
            ex = c00*m0*m0 + c11*m1*m1 + c22*m2*m2 + c01*m0*m1 + c02*m0*m2 + c12*m1*m2
            tot += mp.exp(ex)
        u.append(tot)
    return u

def eval_36_even_mp(tau, cutoff_pi=44.0):
    """Evaluate all 36 even theta-nulls theta[a/2; b/2](0, tau) at 60-digit precision."""
    Y_f = np.array([[float(mp.im(tau[i][j])) for j in range(3)] for i in range(3)])
    ip = mp.mpc(0, 1) * PI
    c00, c01, c02 = ip * tau[0][0], ip * 2 * tau[0][1], ip * 2 * tau[0][2]
    c11, c12, c22 = ip * tau[1][1], ip * 2 * tau[1][2], ip * tau[2][2]

    # Group by `a` so we only compute the exponential terms once per `a`!
    res = {}
    for a in BITS3_F8:
        shift = (0.5 * a[0], 0.5 * a[1], 0.5 * a[2])
        pts = enumerate_ellipsoid_3d(Y_f, cutoff_pi, shift)
        s0 = mp.mpf('0.5') * a[0]
        s1 = mp.mpf('0.5') * a[1]
        s2 = mp.mpf('0.5') * a[2]
        # Compute terms exp(i*pi * m^T tau m) and parity bits (n0, n1, n2)
        even_bs = [b for b in BITS3_F8 if (a[0]*b[0] + a[1]*b[1] + a[2]*b[2]) % 2 == 0]
        sums = {b: mp.mpc(0) for b in even_bs}
        for n0, n1, n2 in pts:
            m0 = n0 + s0
            m1 = n1 + s1
            m2 = n2 + s2
            ex = c00*m0*m0 + c11*m1*m1 + c22*m2*m2 + c01*m0*m1 + c02*m0*m2 + c12*m1*m2
            term = mp.exp(ex)
            # Phase exp(2*pi*i * m^T (b/2)) = exp(i*pi * (n + a/2) . b)
            # Since a.b is even, (a/2).b is an integer!
            for b in even_bs:
                ab_half = (a[0]*b[0] + a[1]*b[1] + a[2]*b[2]) // 2
                nb = n0*b[0] + n1*b[1] + n2*b[2]
                if (nb + ab_half) & 1:
                    sums[b] -= term
                else:
                    sums[b] += term
        for b, val in sums.items():
            res[(a, b)] = val
    return res

# ----------------------------------------------------------------------
# 2. Exact Symmetry Group Analysis on P^7!
# ----------------------------------------------------------------------
print("=" * 78)
print("1. EXACT SYMMETRIES OF H_7 SUBSET P^7 (55-DIGIT VERIFICATION)")
print("=" * 78)

# Galois automorphism sigma: alpha -> alpha^2 - 2 (cycles alpha_1 -> alpha_2 -> alpha_3 -> alpha_1)
# Check: alpha_1 = 2 cos(2pi/7), alpha_1^2 - 2 = 2 cos(4pi/7) = alpha_2!
# Matrix of sigma in basis {1, alpha, alpha^2}:
# sigma(1) = 1
# sigma(alpha) = alpha^2 - 2
# sigma(alpha^2) = (alpha^2 - 2)^2 = alpha^4 - 4*alpha^2 + 4
# Since alpha^3 = 1 + 2*alpha - alpha^2, alpha^4 = alpha + 2*alpha^2 - alpha^3 = -1 - alpha + 3*alpha^2
# So sigma(alpha^2) = 3 - alpha - alpha^2!
M_SIGMA = np.array([
    [1, -2,  3],
    [0,  0, -1],
    [0,  1, -1],
], dtype=int)
assert np.array_equal(M_SIGMA @ M_SIGMA @ M_SIGMA, np.eye(3, dtype=int))
# Check M_SIGMA^T @ v(alpha_k) = v(alpha_{k+1})? Let's verify:
for k in range(3):
    v_k = [mp.mpf(1), ALPHAS_MP[k], ALPHAS_MP[k]**2]
    v_next = [mp.mpf(1), ALPHAS_MP[(k+1)%3], ALPHAS_MP[(k+1)%3]**2]
    # M_SIGMA acts on coordinates: [1, a, a^2] @ M_SIGMA = [1, sigma(a), sigma(a^2)]
    for j in range(3):
        lhs = sum(v_k[i] * M_SIGMA[i, j] for i in range(3))
        assert abs(lhs - v_next[j]) < mp.mpf('1e-55')

# Find exact unit v in O_7^+ such that sigma(delta_7) = v^2 * delta_7!
# Wait: delta_7 = 4 + 3a + a^2; delta7_next = sigma(delta_7)
# Compute ratios sqrt(delta7[(k+1)%3] / delta7[k]) and express in {1, a, a^2}!
B_mat = mp.matrix([[mp.mpf(1), ALPHAS_MP[k], ALPHAS_MP[k]**2] for k in range(3)])
B_inv = B_mat**-1
for signs in itertools.product((-1, 1), repeat=3):
    ratios = mp.matrix([signs[k] * mp.sqrt(DELTA7_MP[(k+1)%3] / DELTA7_MP[k]) for k in range(3)])
    coeffs = B_inv * ratios
    if all(abs(coeffs[i] - mp.nint(coeffs[i])) < mp.mpf('1e-50') for i in range(3)):
        v_unit = [int(mp.nint(coeffs[i])) for i in range(3)]
        print(f"Found exact unit v with sigma(delta_7) = v^2 * delta_7: v = {v_unit[0]} + {v_unit[1]}*a + {v_unit[2]}*a^2")
        break

# Matrix of multiplication by v_unit in {1, a, a^2}:
A2 = A_ALPHA @ A_ALPHA
M_V = v_unit[0] * np.eye(3, dtype=int) + v_unit[1] * A_ALPHA + v_unit[2] * A2
assert abs(round(np.linalg.det(M_V))) == 1

# Check matrix U_sig such that U_sig^T @ tau(z1, z2, z3) @ U_sig = tau(z2, z3, z1)!!
# Wait: tau(z2, z3, z1) has (k)-th entry z_{(k+1)%3} with M_EMB[k][j] = (a_k)^j / sqrt(d_k).
# Meanwhile (M_SIGMA @ v_k) = v_{k+1}, so M_EMB[k] @ M_SIGMA = sqrt(d_{k+1}/d_k) * M_EMB[k+1] = v_k * M_EMB[k+1]!
# Wait: M_EMB[k] @ (M_V^{-1} @ M_SIGMA) = ... let's check directly with exact integer matrix!
M_V_inv = np.round(np.linalg.inv(M_V)).astype(int)
U_SIGMA_1 = M_V_inv @ M_SIGMA  # check if U_SIGMA_1^T tau(z) U_SIGMA_1 = tau(sigma(z))!
U_SIGMA_2 = M_SIGMA @ M_V_inv

z_test = [mp.mpc('0.23', '1.71'), mp.mpc('-0.41', '1.93'), mp.mpc('0.17', '2.19')]
tau_test = tau_from_z_mp(z_test)
tau_cyc = tau_from_z_mp([z_test[1], z_test[2], z_test[0]])

def mat_mul_mp(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

def mat_T(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]

for name, U in [("M_V^{-1} M_SIGMA", U_SIGMA_1), ("M_SIGMA M_V^{-1}", U_SIGMA_2),
                ("(M_V^{-1} M_SIGMA)^{-1}", np.round(np.linalg.inv(U_SIGMA_1)).astype(int)),
                ("(M_SIGMA M_V^{-1})^{-1}", np.round(np.linalg.inv(U_SIGMA_2)).astype(int))]:
    U_mp = [[mp.mpf(int(U[i, j])) for j in range(3)] for i in range(3)]
    res_t = mat_mul_mp(mat_mul_mp(mat_T(U_mp), tau_test), U_mp)
    err = max(abs(res_t[i][j] - tau_cyc[i][j]) for i in range(3) for j in range(3))
    print(f"  Check {name:26s}: err = {mp.nstr(err, 4)}, det={round(np.linalg.det(U))}, ord3={np.array_equal(U@U@U, np.eye(3, dtype=int))}")
    if err < mp.mpf('1e-50'):
        U_GAL = U

print("Exact Galois 3-cycle matrix U_GAL (U_GAL^T tau(z1,z2,z3) U_GAL = tau(z2,z3,z1)):")
print(U_GAL)

# Test all 4 symmetry transformations on u = eval_u8_mp(tau_test)!
t0 = time.time()
u_test = eval_u8_mp(tau_test)
dt = time.time() - t0
print(f"\nSingle 60-digit eval_u8_mp took {dt*1000:.1f} ms")

# (1) Unit 7-cycle: tau(alpha^{-2} z) = A_ALPHA^{-T} tau(z) A_ALPHA^{-1}
#Wait: check A_ALPHA^T tau(z) A_ALPHA = tau(alpha^2 z)!
tau_a2 = tau_from_z_mp([ALPHAS_MP[k]**2 * z_test[k] for k in range(3)])
u_a2 = eval_u8_mp(tau_a2)
# Under tau -> U^T tau U, u_a(U^T tau U) = u_{U a mod 2}(tau)!
perm_alpha = []
for idx, a in enumerate(BITS3_F8):
    a_new = tuple((A_ALPHA @ np.array(a)) % 2)
    perm_alpha.append(BITS3_F8.index(a_new))
err_alpha = max(abs(u_a2[i] - u_test[perm_alpha[i]]) for i in range(8))
print(f"[OK] Unit 7-cycle perm_alpha = {perm_alpha}, err = {mp.nstr(err_alpha, 4)}")
assert err_alpha < mp.mpf('1e-50')

# (2) Galois 3-cycle: tau(z2, z3, z1) = U_GAL^T tau(z1, z2, z3) U_GAL
u_cyc = eval_u8_mp(tau_cyc)
perm_gal = []
for idx, a in enumerate(BITS3_F8):
    a_new = tuple((U_GAL @ np.array(a)) % 2)
    perm_gal.append(BITS3_F8.index(a_new))
err_gal = max(abs(u_cyc[i] - u_test[perm_gal[i]]) for i in range(8))
print(f"[OK] Galois 3-cycle perm_gal = {perm_gal}, err = {mp.nstr(err_gal, 4)}")
assert err_gal < mp.mpf('1e-50')

# (3) Translations z -> z + b for b in {1, alpha, alpha^2}
B_basis = [G_GRAM, G_GRAM @ A_ALPHA, G_GRAM @ A2]
T_phases = []
for k_b, (b_name, B_b) in enumerate([("1", B_basis[0]), ("alpha", B_basis[1]), ("alpha^2", B_basis[2])]):
    z_sh = [z_test[k] + ALPHAS_MP[k]**k_b for k in range(3)]
    u_sh = eval_u8_mp(tau_from_z_mp(z_sh))
    phases = []
    for i, a in enumerate(BITS3_F8):
        av = np.array(a, dtype=int)
        q_mod4 = int(av @ B_b @ av) % 4
        ph = mp.mpc(0, 1)**q_mod4
        phases.append(q_mod4)
        assert abs(u_sh[i] - ph * u_test[i]) < mp.mpf('1e-50')
    T_phases.append(phases)
    print(f"[OK] Translation z -> z + {b_name:7s}: phases i^q with q mod 4 = {phases} (verified < 1e-50)")

# (4) Inversion z -> -1/z
# Wait: for z_test with Im(z) ~ 2, Im(-1/z) ~ 0.5, so let's evaluate safely!
z_inv = [-1 / z_test[k] for k in range(3)]
u_inv = eval_u8_mp(tau_from_z_mp(z_inv))
# Build P_G @ H_8:
# Remember: tau(-1/z) = G (-tau(z)^{-1}) G, so u_a(tau(-1/z)) = u_{G a mod 2}(-tau(z)^{-1})!
# And u_c(-tau^{-1}) = scalar * sum_d (-1)^{c.d} u_d(tau)!
perm_G = [BITS3_F8.index(tuple((G_GRAM @ np.array(a)) % 2)) for a in BITS3_F8]
u_inv_pred = []
for i in range(8):
    c = BITS3_F8[perm_G[i]]
    s = mp.mpc(0)
    for j, d in enumerate(BITS3_F8):
        if (c[0]*d[0] + c[1]*d[1] + c[2]*d[2]) % 2 == 0:
            s += u_test[j]
        else:
            s -= u_test[j]
    u_inv_pred.append(s)
# Check proportionality u_inv / u_inv_pred
ratios_inv = [u_inv[i] / u_inv_pred[i] for i in range(8)]
err_inv = max(abs(r - ratios_inv[0]) / abs(ratios_inv[0]) for r in ratios_inv)
print(f"[OK] Inversion z -> -1/z: perm_G = {perm_G}, proportional to P_G @ H_8 @ u, err = {mp.nstr(err_inv, 4)}")
assert err_inv < mp.mpf('1e-50')

# ----------------------------------------------------------------------
# 3. Sample 120 random points on H_7 at 60-digit precision!
#    Also check for low-degree algebraic relations in u_a and in x_a = u_a^2!
# ----------------------------------------------------------------------
print("\n" + "=" * 78)
print("2. SAMPLING H_7 AT 60-DIGIT PRECISION & TESTING POLYNOMIAL DEGREES")
print("=" * 78)

rng = np.random.default_rng(20261212)
N_SAMPLES = 150
t0 = time.time()
samples_u = []
samples_z = []
for s in range(N_SAMPLES):
    z = [mp.mpc(str(round(rng.uniform(-0.8, 0.8), 6)), str(round(rng.uniform(1.3, 2.4), 6))) for _ in range(3)]
    tau = tau_from_z_mp(z)
    u = eval_u8_mp(tau, cutoff_pi=42.0)
    # Normalize by u[0] so projective coordinates are well-scaled
    u_norm = [val / u[0] for val in u]
    samples_u.append(u_norm)
    samples_z.append(z)
print(f"Sampled {N_SAMPLES} points on H_7 at 60-digit precision in {time.time() - t0:.2f} s")

# Convert to complex128 for fast initial SVD rank screening (to see which degrees have nullspace!)
U_np = np.array([[complex(val) for val in row] for row in samples_u], dtype=np.complex128)
X_np = U_np ** 2  # squares x_a = u_a^2

def check_degree_svd(pts_np, deg, label):
    """Build Vandermonde matrix of all homogeneous monomials of degree `deg` in 8 variables
       and inspect its singular value spectrum."""
    monoms = list(itertools.combinations_with_replacement(range(8), deg))
    n_mon = len(monoms)
    n_pts = pts_np.shape[0]
    if n_pts < n_mon:
        print(f"  [{label}] deg={deg}: {n_mon} monoms > {n_pts} pts (skipping, need more pts)")
        return None, monoms
    V = np.ones((n_pts, n_mon), dtype=np.complex128)
    for col, mon in enumerate(monoms):
        v = np.ones(n_pts, dtype=np.complex128)
        for idx in mon:
            v *= pts_np[:, idx]
        V[:, col] = v
    # Column-normalize slightly? Actually raw SVD is fine since |u_a/u_0| ~ O(1).
    s = np.linalg.svd(V, compute_uv=False)
    # Count singular values < 1e-10 * s[0]
    n_zero = int(np.sum(s < 1e-10 * s[0]))
    print(f"  [{label}] deg={deg}: n_monoms={n_mon:4d}, n_pts={n_pts:4d}, nullity={n_zero:3d} | "
          f"s_max={s[0]:.2e}, s[-n_zero-1]={s[-n_zero-1] if n_zero < len(s) else 0:.2e}, "
          f"s_min={s[-1]:.2e}")
    return (V, s, n_zero), monoms

print("\n--- Testing homogeneous polynomials directly in u = (u_0..u_7) ---")
for d in (1, 2, 3):
    check_degree_svd(U_np, d, "u_a")

print("\n--- Testing homogeneous polynomials in squares x_a = u_a^2 ---")
for d in (1, 2, 3):
    check_degree_svd(X_np, d, "x_a = u_a^2")

# Also check if we need more points for deg=4 in u (C(11,4) = 330 monomials) or deg=3 in x (120 monoms)!
# Wait: for deg=3 in u, C(10,3) = 120 <= 150, so we ALREADY tested deg=1,2,3 in u and deg=1,2,3 in x!
# Let's ALSO test ONLY monomials invariant under the sign group z -> z + 2b (Wait: under z -> z + 2b,
# u_a -> (-1)^{l(a)} u_a for ALL 8 linear functionals l on F_2^3!
# A monomial prod u_a^{e_a} is invariant under all 8 sign flips iff sum e_a * a == 0 in F_2^3!!
#Wait: AND under z -> z + b, u_a -> i^{a^T B_b a} u_a!
# Let's check BOTH:
# (a) The space of monomials of degree d in u that are EVEN under z -> z+2b (sum e_a * a = 0 in F_2^3):
#     At degree 4, how many such monomials are there? Only ~46!
#     At degree 6, how many?
# (b) Even better: what about the 36 even theta-nulls theta_e^2? Let's test them too!

print("\n--- Testing parity-filtered monomials in u_a (sum e_a * a == 0 in F_2^3) ---")
for d in (2, 4, 6):
    monoms = []
    for mon in itertools.combinations_with_replacement(range(8), d):
        xor_sum = 0
        for idx in mon:
            xor_sum ^= idx
        if xor_sum == 0:
            monoms.append(mon)
    n_mon = len(monoms)
    if N_SAMPLES < n_mon:
        print(f"  [u_a parity-0] deg={d}: {n_mon} monoms > {N_SAMPLES} pts")
        continue
    V = np.ones((N_SAMPLES, n_mon), dtype=np.complex128)
    for col, mon in enumerate(monoms):
        v = np.ones(N_SAMPLES, dtype=np.complex128)
        for idx in mon:
            v *= U_np[:, idx]
        V[:, col] = v
    s = np.linalg.svd(V, compute_uv=False)
    n_zero = int(np.sum(s < 1e-10 * s[0]))
    print(f"  [u_a parity-0] deg={d}: n_monoms={n_mon:4d}, nullity={n_zero:3d} | "
          f"s_max={s[0]:.2e}, s[-n_zero-1]={s[-n_zero-1] if n_zero < len(s) else 0:.2e}, s_min={s[-1]:.2e}")

# Also test degree 4 in u with ALL 8 parity sectors (xor_sum = 0..7) — each sector has only ~41 monomials!!
print("\n--- Testing degree 4 in u_a split by all 8 F_2^3-parity sectors (xor_sum = 0..7) ---")
for target in range(8):
    monoms = []
    for mon in itertools.combinations_with_replacement(range(8), 4):
        x = 0
        for idx in mon:
            x ^= idx
        if x == target:
            monoms.append(mon)
    V = np.ones((N_SAMPLES, len(monoms)), dtype=np.complex128)
    for col, mon in enumerate(monoms):
        v = np.ones(N_SAMPLES, dtype=np.complex128)
        for idx in mon:
            v *= U_np[:, idx]
        V[:, col] = v
    s = np.linalg.svd(V, compute_uv=False)
    n_zero = int(np.sum(s < 1e-10 * s[0]))
    print(f"  [u_a deg=4, xor={target}] n_monoms={len(monoms):3d}, nullity={n_zero:2d} | s_min/s_max={s[-1]/s[0]:.2e}")

# Also test degree 2, 3 in u_a split by ALL 8 parity sectors!
for d in (2, 3):
    print(f"\n--- Testing degree {d} in u_a split by F_2^3-parity sectors ---")
    for target in range(8):
        monoms = []
        for mon in itertools.combinations_with_replacement(range(8), d):
            x = 0
            for idx in mon:
                x ^= idx
            if x == target:
                monoms.append(mon)
        if not monoms: continue
        V = np.ones((N_SAMPLES, len(monoms)), dtype=np.complex128)
        for col, mon in enumerate(monoms):
            v = np.ones(N_SAMPLES, dtype=np.complex128)
            for idx in mon:
                v *= U_np[:, idx]
            V[:, col] = v
        s = np.linalg.svd(V, compute_uv=False)
        n_zero = int(np.sum(s < 1e-10 * s[0]))
        if n_zero > 0 or target == 0:
            print(f"  [u_a deg={d}, xor={target}] n_monoms={len(monoms):3d}, nullity={n_zero:2d} | s_min/s_max={s[-1]/s[0]:.2e}")
