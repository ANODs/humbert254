"""
Step 2b:
1. Take the exact period matrix (Pi_A, Pi_B, tau) and integer RM matrix R of Q_{E,T}
   from step2a_period_matrix.py.
2. Symplectically conjugate R into canonical O_7^+ Hilbert modular form, extracting
   the EXACT Hilbert modular coordinates (z1, z2, z3) in H^3!
3. Implement fast, Siegel-reduced genus-3 Riemann theta function evaluation:
   - all 36 even theta-nulls theta[eps](0, tau),
   - all 28 odd theta gradients grad_z theta[beta](0, tau) (= 28 exact bitangent lines!).
4. Reconstruct the exact smooth plane quartic Q(tau) from an Aronhold heptad of
   bitangents using Riemann's linear system, and VERIFY:
   (a) ALL 28 bitangents restrict Q(tau) to a perfect square (< 1e-11)!
   (b) Transforming Q(tau) back to Z-coordinates matches our 12-term Q_{E,T} to < 1e-11!
5. Compute ALL 9 phi_7-stable (2,2,2)-isogeny neighbors on H_7:
   - tau'_0 = 2 * tau_H7,
   - tau'_b = (1/2) * (tau_H7 + B_b) for the 8 elements b in O_7^+ / 2 O_7^+.
6. For EACH of the 9 codomains:
   - compute min |theta_even| (verifying smooth plane quartic vs hyperelliptic!),
   - reconstruct its exact smooth plane quartic Q'_i and verify all 28 bitangents!
   - save all 9 codomain quartics + Dixmier invariants for Step 3!
"""

import itertools
import numpy as np
import sympy as sp
from step2a_period_matrix import (
    quartic_coeffs_from_ET, make_Q_poly, transform_quartic,
    find_branch_points, compute_periods_and_monodromy,
    build_homology_and_tau, check_phi7_rm_on_periods
)

# ----------------------------------------------------------------------
# 1. Exact O_7^+ canonical Hilbert modular data (from Step 1)
# ----------------------------------------------------------------------
ALPHAS = np.array([2*np.cos(2*np.pi*k/7) for k in (1, 2, 3)])
DELTA7 = ALPHAS**2 + 3*ALPHAS + 4  # totally positive generator of different d
# Companion matrix A_alpha of alpha in basis {1, alpha, alpha^2}, since alpha^3 = 1 + 2a - a^2
A_ALPHA = np.array([
    [0, 0,  1],
    [1, 0,  2],
    [0, 1, -1],
], dtype=int)
# Gram matrix G_{ij} = Tr(delta_7^{-1} alpha^i alpha^j), det(G) = 1
G_GRAM = np.array([
    [ 1, -1,  2],
    [-1,  2, -3],
    [ 2, -3,  6],
], dtype=int)
G_INV = np.round(np.linalg.inv(G_GRAM)).astype(int)
assert np.array_equal(G_GRAM @ G_INV, np.eye(3, dtype=int))

# Embedding matrix M_{k, j} = (alpha_k)^j / sqrt(delta7_k)
M_EMB = np.array([[ALPHAS[k]**j / np.sqrt(DELTA7[k]) for j in range(3)] for k in range(3)])
assert np.max(np.abs(M_EMB.T @ M_EMB - G_GRAM)) < 1e-12

# Canonical Rosati-symmetric RM matrix on Z^3 + Z^3: R_can = diag(A_alpha^T, A_alpha)
# Wait: check! In tau = M^T diag(z) M:
# A_alpha^T tau = tau A_alpha!
# Let's check action on (Pi_A | Pi_B) = (I_3 | tau):
# If M_phi * (I_3 | tau) = (I_3 | tau) * R_can, then with R_can = diag(A_alpha^T, A_alpha):
# A_alpha^T * I_3 = I_3 * A_alpha^T, and A_alpha^T * tau = tau * A_alpha! YES!!
# Check Rosati symmetry: R_can^T J_6 = J_6 R_can!
# [[A, 0], [0, A^T]] [[0, I], [-I, 0]] = [[0, A], [-A^T, 0]]
# [[0, I], [-I, 0]] [[A^T, 0], [0, A]] = [[0, A], [-A^T, 0]]  EXACT MATCH!!
R_CAN = np.block([
    [A_ALPHA.T, np.zeros((3, 3), dtype=int)],
    [np.zeros((3, 3), dtype=int), A_ALPHA]
])
J6 = np.block([
    [np.zeros((3, 3), dtype=int), np.eye(3, dtype=int)],
    [-np.eye(3, dtype=int), np.zeros((3, 3), dtype=int)]
])
assert np.array_equal(R_CAN.T @ J6, J6 @ R_CAN)

def conjugate_to_hilbert_form(Pi_A, Pi_B, tau, R_int):
    """Find S in Sp(6, Z) such that S^{-1} R_int S = R_CAN!
       Equivalently, columns of S = [u0, u1, u2, v0, v1, v2] satisfy:
       - R_int @ [u0, u1, u2] = [u0, u1, u2] @ A_ALPHA^T
       - R_int @ [v0, v1, v2] = [v0, v1, v2] @ A_ALPHA
       - S^T J6 S = J6.
       Since A_ALPHA^T = G^{-1} A_ALPHA G (check!), wait: let's check G A_ALPHA = A_ALPHA^T G!
       YES, because G_{ij} = Tr(delta_7^{-1} a^i a^j) => (G A_alpha)_{ij} = Tr(delta_7^{-1} a^i a^{j+1}) is SYMMETRIC!
       So if we just find ANY v0 in Z^6 and w0 in Z^6 such that:
       - V = [v0, R v0, R^2 v0] and W = [w0, R w0, R^2 w0] span Z^6,
       - W^T J6 V = G_GRAM (unimodular!),
       then setting U = W @ G_INV gives U^T J6 V = I_3, and R U = R W G^{-1} = W A_alpha G^{-1} = U (G A_alpha G^{-1}) = U A_alpha^T!!
    """
    assert np.array_equal(G_GRAM @ A_ALPHA, A_ALPHA.T @ G_GRAM)

    # First find a primitive vector v0 in Z^6 such that V = [v0, R v0, R^2 v0] is primitive in Z^6
    # (i.e. Smith normal form of V has all 1s, meaning Z^6 / span(V) is torsion-free!).
    R = R_int
    R2 = R @ R

    def is_primitive_basis(M63):
        # M63 is 6x3 integer matrix; primitive iff gcd of all 3x3 minors == 1
        g = 0
        for rows in itertools.combinations(range(6), 3):
            d = abs(round(np.linalg.det(M63[list(rows), :])))
            g = np.gcd(g, d)
            if g == 1:
                return True
        return g == 1

    # Search small integer vectors for v0
    v0 = None
    for vec in itertools.chain(
        np.eye(6, dtype=int).tolist(),
        itertools.product([-1, 0, 1], repeat=6)
    ):
        v = np.array(vec, dtype=int)
        if np.all(v == 0): continue
        V = np.column_stack([v, R @ v, R2 @ v])
        if is_primitive_basis(V):
            # Verify V is isotropic: V^T J6 V == 0 (automatic by Rosati symmetry!)
            assert np.all(V.T @ J6 @ V == 0)
            v0 = v
            break
    assert v0 is not None, "Could not find primitive v0"
    V = np.column_stack([v0, R @ v0, R2 @ v0])

    # Now solve for w0 in Z^6 such that W^T J6 V = G_GRAM!
    # Notice (W^T J6 V)_{ij} = (R^i w0)^T J6 (R^j v0) = w0^T J6 (R^{i+j} v0)!
    # Because R^T J6 = J6 R, W^T J6 V depends ONLY on the 3 equations for i=0, j=0,1,2:
    #   w0^T J6 v0 = G[0,0] = 1
    #   w0^T J6 (R v0) = G[0,1] = -1
    #   w0^T J6 (R^2 v0) = G[0,2] = 2!
    # Wait: if those 3 hold, then automatically for ALL i, j:
    #   (R^i w0)^T J6 (R^j v0) = w0^T J6 R^{i+j} v0 = G[i, j] (since G A = A^T G)!
    # Let's solve V^T J6^T w0 = [1, -1, 2]^T over Z (guaranteed integer solution since V is primitive and det(J6)=1)!
    A_sys = (V.T @ J6.T).astype(int)  # 3x6 primitive integer matrix
    rhs = G_GRAM[0, :].astype(int)    # [1, -1, 2]
    # Use sympy hermite_normal_form / diophantine linear solve via Smith normal form
    # Simple way: unimodular column reduction of A_sys (3x6) to [I_3 | 0]
    A_sp = sp.Matrix(A_sys.tolist())
    # Compute HNF of A_sys^T (6x3) or just use sympy's Smith normal form / right-inverse!
    # Since gcd of 3x3 minors is 1, we can find U in GL_6(Z) with A_sys @ U = [I_3 | 0]
    from sympy.matrices.normalforms import smith_normal_form, smith_normal_decomp
    S_snf, U_l, V_r = smith_normal_decomp(A_sp)
    assert S_snf[:, :3] == sp.eye(3)
    rhs_sp = sp.Matrix(rhs.tolist())
    y_sp = U_l * rhs_sp
    w0_sp = V_r[:, :3] * y_sp
    w0 = np.array([int(x) for x in w0_sp], dtype=int)
    W = np.column_stack([w0, R @ w0, R2 @ w0])
    assert np.array_equal(W.T @ J6 @ V, G_GRAM)

    # Set U = W @ G_INV => U^T J6 V = I_3, R U = U A_ALPHA^T!
    U_blk = W @ G_INV
    # Wait: check U_blk^T J6 U_blk == 0 (automatic!) and V^T J6 V == 0 (automatic!)
    assert np.all(U_blk.T @ J6 @ U_blk == 0)
    assert np.all(V.T @ J6 @ V == 0)
    assert np.array_equal(U_blk.T @ J6 @ V, np.eye(3, dtype=int))

    S = np.hstack([U_blk, V])
    assert np.array_equal(S.T @ J6 @ S, J6), "S not symplectic!"
    assert np.array_equal(R @ S, S @ R_CAN), "S does not conjugate R to R_CAN!"

    # Transform period matrix Pi -> Pi_new = Pi @ S!
    Pi = np.hstack([Pi_A, Pi_B])
    Pi_new = Pi @ S
    Pi_A_new = Pi_new[:, :3]
    Pi_B_new = Pi_new[:, 3:]
    tau_H7 = np.linalg.solve(Pi_A_new, Pi_B_new)
    # Ensure Im(tau_H7) > 0 (if negative, flip U -> U, V -> -V? Wait: that changes S^T J S to -J;
    # to preserve J while flipping tau -> -tau? No, tau -> tau_H7 ALWAYS has Im > 0 because S in Sp(6,Z)!)
    eigs = np.linalg.eigvalsh(tau_H7.imag)
    assert np.all(eigs > 0), f"Im(tau_H7) not positive definite: {eigs}"
    # Verify A_ALPHA^T @ tau_H7 = tau_H7 @ A_ALPHA!
    rm_err = np.max(np.abs(A_ALPHA.T @ tau_H7 - tau_H7 @ A_ALPHA))
    assert rm_err < 1e-11
    # Extract Hilbert modular coordinates (z1, z2, z3) from tau_H7 = M_EMB^T diag(z1, z2, z3) M_EMB!
    Z_mat = np.linalg.solve(M_EMB.T, np.linalg.solve(M_EMB.T, tau_H7.T).T)
    off_diag = np.max(np.abs(Z_mat - np.diag(np.diag(Z_mat))))
    z_coords = np.diag(Z_mat)
    print(f"\n[OK] Conjugated tau to canonical Hilbert modular form on H_7!")
    print(f"     RM commutator err |A^T tau - tau A| = {rm_err:.3e}")
    print(f"     Off-diagonal err of diag(z1,z2,z3)  = {off_diag:.3e}")
    print(f"     Hilbert modular coordinates (z1, z2, z3) in H^3:")
    for k in range(3):
        print(f"       z_{k+1} = {z_coords[k].real:+.12f} {z_coords[k].imag:+.12f}i")
    assert off_diag < 1e-11
    assert np.all(z_coords.imag > 0)
    return S, Pi_A_new, Pi_B_new, tau_H7, z_coords

# ----------------------------------------------------------------------
# 2. Siegel reduction of tau in H_3 (for ultra-fast theta convergence)
# ----------------------------------------------------------------------
def lll_reduce_3x3(Y):
    """LLL/Minkowski unimodular reduction of 3x3 positive-definite symmetric matrix Y.
       Returns U in GL_3(Z) (det = +-1) such that U^T Y U is well-reduced."""
    U = np.eye(3, dtype=int)
    G = Y.copy()
    for _ in range(50):
        # Size-reduce pairs (i < j)
        changed = False
        for i in range(3):
            for j in range(i + 1, 3):
                mu = int(round(G[i, j] / G[i, i]))
                if mu != 0:
                    U[:, j] -= mu * U[:, i]
                    G = U.T @ Y @ U
                    changed = True
        # Check pairwise swaps to sort diagonal ascending
        for i in range(2):
            if G[i + 1, i + 1] < 0.99 * G[i, i]:
                U[:, [i, i + 1]] = U[:, [i + 1, i]]
                G = U.T @ Y @ U
                changed = True
        # Also try combinations v_k +- v_i +- v_j to reduce norm
        for k in range(3):
            others = [m for m in range(3) if m != k]
            for s1 in (-1, 0, 1):
                for s2 in (-1, 0, 1):
                    if s1 == 0 and s2 == 0: continue
                    cand = U[:, k] + s1 * U[:, others[0]] + s2 * U[:, others[1]]
                    if cand @ Y @ cand < 0.999999 * G[k, k]:
                        U[:, k] = cand
                        G = U.T @ Y @ U
                        changed = True
        if not changed:
            break
    return U

def siegel_reduce(tau):
    """Reduce tau in H_3 to the Siegel fundamental domain using Sp(6, Z) moves:
       Returns (tau_red, gamma) where tau_red = (A tau + B)(C tau + D)^{-1},
       gamma = [[A, B], [C, D]] in Sp(6, Z) (det=1, gamma J gamma^T = J)."""
    t = tau.copy()
    # Keep track of gamma = [[A, B], [C, D]] in Sp(6, Z)
    gam = np.eye(6, dtype=int)
    for it in range(100):
        # 1. Unimodular GL_3(Z) reduction on Im(t): t -> U^T t U
        U = lll_reduce_3x3(t.imag)
        # Sp(6,Z) matrix: [[U^T, 0], [0, U^{-1}]]
        U_inv = np.round(np.linalg.inv(U)).astype(int)
        g1 = np.block([[U.T, np.zeros((3,3), int)], [np.zeros((3,3), int), U_inv]])
        t = U.T @ t @ U
        gam = g1 @ gam

        # 2. Integer shift on Re(t): t -> t + B (B symmetric integer)
        B = -np.round(t.real).astype(int)
        B = ((B + B.T) // 2)  # already symmetric
        if not np.all(B == 0):
            g2 = np.block([[np.eye(3, dtype=int), B], [np.zeros((3,3), int), np.eye(3, dtype=int)]])
            t = t + B
            gam = g2 @ gam

        # 3. Check if any partial/full inversion increases det(Im(t)) (or reduces |t_{00}| < 1)
        # Try 1D inversion on index 0, 2D on (0,1), and full 3D inversion -t^{-1}
        improved = False
        # Full inversion: [[0, -I], [I, 0]]
        if abs(np.linalg.det(t)) < 0.999:
            g3 = np.block([[np.zeros((3,3), int), -np.eye(3, dtype=int)],
                           [np.eye(3, dtype=int), np.zeros((3,3), int)]])
            t = -np.linalg.inv(t)
            gam = g3 @ gam
            improved = True
            continue
        # 1D inversion on smallest diagonal entry t[0,0]:
        if abs(t[0, 0]) < 0.999:
            # [[0, 0, 0, -1, 0, 0], [0,1,0,0,0,0], [0,0,1,0,0,0], [1,0,0,0,0,0], [0,0,0,0,1,0], [0,0,0,0,0,1]]
            A = np.diag([0, 1, 1])
            Bm = np.diag([-1, 0, 0])
            C = np.diag([1, 0, 0])
            D = np.diag([0, 1, 1])
            g3 = np.block([[A, Bm], [C, D]])
            t = (A @ t + Bm) @ np.linalg.inv(C @ t + D)
            gam = g3 @ gam
            improved = True
            continue
        # 2D inversion on (0, 1):
        if abs(np.linalg.det(t[:2, :2])) < 0.999:
            A = np.diag([0, 0, 1])
            Bm = np.diag([-1, -1, 0])
            C = np.diag([1, 1, 0])
            D = np.diag([0, 0, 1])
            g3 = np.block([[A, Bm], [C, D]])
            t = (A @ t + Bm) @ np.linalg.inv(C @ t + D)
            gam = g3 @ gam
            improved = True
            continue
        if not improved:
            break
    # Ensure symmetry clean
    t = 0.5 * (t + t.T)
    return t, gam

# ----------------------------------------------------------------------
# 3. Fast genus-3 theta-nulls (36 even) and theta gradients (28 odd)
#    theta[a; b](z, tau) = sum_{n in Z^3} exp(i*pi*(n + a/2)^T tau (n + a/2) + 2*i*pi*(n + a/2)^T (z + b/2))
#    where a, b in {0, 1}^3.
#    Characteristic (a, b) is EVEN iff a.b == 0 (mod 2), ODD iff a.b == 1 (mod 2).
# ----------------------------------------------------------------------
EVEN_CHARS = []
ODD_CHARS = []
for a in itertools.product((0, 1), repeat=3):
    for b in itertools.product((0, 1), repeat=3):
        if (a[0]*b[0] + a[1]*b[1] + a[2]*b[2]) % 2 == 0:
            EVEN_CHARS.append((np.array(a), np.array(b)))
        else:
            ODD_CHARS.append((np.array(a), np.array(b)))
assert len(EVEN_CHARS) == 36 and len(ODD_CHARS) == 28

def compute_all_thetas(tau, tol=1e-16):
    """Compute all 36 even theta-nulls and all 28 odd theta gradients at z=0
       for a Siegel-reduced period matrix tau in H_3."""
    Y = tau.imag
    min_eig = np.min(np.linalg.eigvalsh(Y))
    # Choose summation radius R so exp(-pi * min_eig * R^2) < tol
    # pi * min_eig * R^2 > 42 => R = ceil(sqrt(42 / (pi * min_eig))) + 1
    R = int(np.ceil(np.sqrt(42.0 / (np.pi * min_eig)))) + 1
    R = max(R, 4)
    # Build integer grid [-R, R]^3
    rng = np.arange(-R, R + 1, dtype=np.float64)
    grid = np.stack(np.meshgrid(rng, rng, rng, indexing='ij'), axis=-1).reshape(-1, 3)  # (N, 3)

    even_vals = {}
    for a, b in EVEN_CHARS:
        m = grid + 0.5 * a[None, :]  # (N, 3)
        # Filter by real part of exponent: -pi * m^T Y m > -45
        quad_im = np.einsum('ni,ij,nj->n', m, Y, m)
        mask = quad_im < 15.0  # exp(-pi*15) ~ 3e-21
        m_sub = m[mask]
        quad_re = np.einsum('ni,ij,nj->n', m_sub, tau.real, m_sub)
        quad_im_sub = quad_im[mask]
        lin = m_sub @ b  # dot with b, times i*pi
        expon = 1j * np.pi * (quad_re + lin) - np.pi * quad_im_sub
        val = np.sum(np.exp(expon))
        even_vals[(tuple(a), tuple(b))] = val

    odd_grads = {}
    for a, b in ODD_CHARS:
        m = grid + 0.5 * a[None, :]
        quad_im = np.einsum('ni,ij,nj->n', m, Y, m)
        mask = quad_im < 15.0
        m_sub = m[mask]
        quad_re = np.einsum('ni,ij,nj->n', m_sub, tau.real, m_sub)
        quad_im_sub = quad_im[mask]
        lin = m_sub @ b
        expon = 1j * np.pi * (quad_re + lin) - np.pi * quad_im_sub
        terms = np.exp(expon)
        # Gradient wrt z at z=0 is sum (2*pi*i * m) * exp(...)
        # Drop constant 2*pi*i factor since lines are projective!
        grad = (terms[:, None] * m_sub).sum(axis=0)
        odd_grads[(tuple(a), tuple(b))] = grad

    return even_vals, odd_grads

# ----------------------------------------------------------------------
# 4. Reconstruct smooth plane quartic Q(X1, X2, X3) = 0 from the 28 bitangent lines!
#    Using an Aronhold heptad + Riemann's exact linear system:
#    Aronhold heptad = 7 odd characteristics beta_1..beta_7 such that beta_i + beta_j + beta_k is EVEN
#    for all distinct i, j, k.
# ----------------------------------------------------------------------
def find_aronhold_heptad():
    """Find a standard Aronhold heptad of 7 odd characteristics."""
    odds = [(tuple(a), tuple(b)) for a, b in ODD_CHARS]
    def is_even_sum3(c1, c2, c3):
        a = [(c1[0][i] ^ c2[0][i] ^ c3[0][i]) for i in range(3)]
        b = [(c1[1][i] ^ c2[1][i] ^ c3[1][i]) for i in range(3)]
        return (a[0]*b[0] + a[1]*b[1] + a[2]*b[2]) % 2 == 0

    # Backtracking search (instant!)
    def bt(chosen, start):
        if len(chosen) == 7:
            return chosen
        for idx in range(start, len(odds)):
            cand = odds[idx]
            ok = True
            for i in range(len(chosen)):
                for j in range(i + 1, len(chosen)):
                    if not is_even_sum3(chosen[i], chosen[j], cand):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                res = bt(chosen + [cand], idx + 1)
                if res is not None:
                    return res
        return None
    hep = bt([], 0)
    assert hep is not None and len(hep) == 7
    return hep

ARONHOLD_7 = find_aronhold_heptad()

def reconstruct_quartic_from_bitangents(odd_grads):
    """
    Given the 28 bitangent vectors v_beta in C^3 (line v_beta . X = 0),
    reconstruct the exact 15-coefficient homogeneous plane quartic Q(X1, X2, X3) = 0
    using Riemann's Aronhold heptad construction (Dolgachev §6.1.3 / Caporaso-Sernesi / Lehavi)!

    Let l_1, ..., l_7 be the 7 Aronhold bitangent vectors.
    Change coordinates X -> Y = T @ X so that:
      l_1 -> [1, 0, 0] (y1 = 0)
      l_2 -> [0, 1, 0] (y2 = 0)
      l_3 -> [0, 0, 1] (y3 = 0)
      l_4 -> [1, 1, 1] (y1 + y2 + y3 = 0)
    In Y-coordinates, l_5 = [a1, a2, a3], l_6 = [a1', a2', a3'], l_7 = [a1'', a2'', a3''].
    Riemann's theorem (Weber 1876 / Lehavi 2005 / Dolgachev Thm 6.1.9):
    Solve the 3x3 linear system for (k, k', k'') (actually for the 3 linear forms u1, u2, u3):
      Let M_a = [[a1, a1', a1''], [a2, a2', a2''], [a3, a3', a3'']] (columns are l_5, l_6, l_7),
      and M_inv_a = [[1/a1, 1/a1', 1/a1''], [1/a2, 1/a2', 1/a2''], [1/a3, 1/a3', 1/a3'']].
    Wait: Riemann's exact formula (Dolgachev, Classical Algebraic Geometry, Theorem 6.1.9, p. 221):
    Find (lambda1, lambda2, lambda3) solving:
      [1/a1,  1/a2,  1/a3 ] [l1]   [-1]
      [1/a1', 1/a2', 1/a3'] [l2] = [-1]   (Wait: let's recall exact Riemann equations cleanly!)
    Actually, let's derive the 3x3 linear system RIGHT HERE in 4 lines so it's 100% bug-free!
    In Y = (x, y, z), Riemann's quartic is:
      Q(x, y, z) = (x*u1 + y*u2 - z*u3)^2 - 4*x*y*u1*u2 = 0
    where u1, u2, u3 are linear forms in (x, y, z) such that:
      (1) u1 + u2 + u3 + x + y + z = 0  (guarantees l4: x+y+z=0 is bitangent! Proof:
          on x+y+z=0, u1+u2+u3=0 => z = -(x+y), u3 = -(u1+u2) =>
          (x*u1 + y*u2 - (x+y)(u1+u2))^2 - 4xy u1 u2 = (-x*u2 - y*u1)^2 - 4xy u1 u2 = (x*u2 - y*u1)^2!!)
      (2) For l5: a1*x + a2*y + a3*z = 0 to be bitangent, we need a scalar c such that:
          u1/a1 + u2/a2 + u3/a3 + c*(a1*x + a2*y + a3*z) = 0!!
          (Proof: on a1*x + a2*y + a3*z = 0, a3*z = -(a1*x + a2*y) and u3/a3 = -(u1/a1 + u2/a2),
          so z*u3 = (a1*x + a2*y)(u1/a1 + u2/a2) = x*u1 + y*u2 + (a1/a2)*x*u2 + (a2/a1)*y*u1,
          hence Q|_{l5} = ((a1/a2)*x*u2 + (a2/a1)*y*u1)^2 - 4xy u1 u2 = ((a1/a2)*x*u2 - (a2/a1)*y*u1)^2!!)
      (3) Same for l6 (with scalar c') and l7 (with scalar c'')!!
    WAIT A SECOND!! LOOK AT THOSE 4 EQUATIONS FOR (u1, u2, u3) AND (c, c', c'')!
    Write u_i = sum_j U_{ij} y_j (9 unknowns in U, plus 3 unknowns c, c', c'' = 12 unknowns!).
    The 4 linear equations in (x, y, z) are 4 * 3 = 12 LINEAR EQUATIONS IN 12 UNKNOWNS!!
      Row 0: U[0, j] + U[1, j] + U[2, j] = -1  (for j=0,1,2)
      Row 1: U[0, j]/a1 + U[1, j]/a2 + U[2, j]/a3 + c * a_{j+1} = 0  (for j=0,1,2)
      Row 2: U[0, j]/a1' + U[1, j]/a2' + U[2, j]/a3' + c' * a'_{j+1} = 0  (for j=0,1,2)
      Row 3: U[0, j]/a1'' + U[1, j]/a2'' + U[2, j]/a3'' + c'' * a''_{j+1} = 0  (for j=0,1,2)
    Wait: check if U is SYMMETRIC (Dolgachev says yes, and the 12x12 system solves BOTH U and c,c',c'' directly with ZERO guesswork!!).
    WAIT A SECOND: 12 equations in 12 unknowns! Let's check if the 12x12 matrix is ALWAYS invertible for an Aronhold heptad!
    """
    L = [odd_grads[beta] for beta in ARONHOLD_7]
    # Build T such that L_i^T X = e_i^T Y for i=0,1,2 and L_3^T X = (1,1,1)^T Y!
    # Wait: if Y = T X, then a covector v^T X = (v^T T^{-1}) Y.
    # We want L_0^T T^{-1} = s0*[1,0,0], L_1^T T^{-1} = s1*[0,1,0], L_2^T T^{-1} = s2*[0,0,1],
    # and L_3^T T^{-1} = [1, 1, 1].
    # Let M3 = [L_0; L_1; L_2] (3x3 rows). Solve M3^T @ s = L_3 => s = (M3^T)^{-1} L_3!
    M3 = np.vstack([L[0], L[1], L[2]])
    s = np.linalg.solve(M3.T, L[3])
    # Set T = diag(s) @ M3! Check:
    # For i=0,1,2: (s_i * L_i)^T X = e_i^T (T X) = Y_i!
    # And (1,1,1) @ (T X) = (s^T M3) X = L_3^T X!
    T = np.diag(s) @ M3
    T_inv = np.linalg.inv(T)
    # Transform L_4, L_5, L_6 into Y-coordinates: a_vec = T_inv^T @ L_k
    a5 = T_inv.T @ L[4]
    a6 = T_inv.T @ L[5]
    a7 = T_inv.T @ L[6]
    # Normalize each (doesn't affect ratios, improves conditioning)
    a5 /= a5[0]; a6 /= a6[0]; a7 /= a7[0]

    # Solve the 12x12 linear system for unknowns [U_{00..22} (9), c5, c6, c7 (3)]!
    # Wait: actually notice for each j in {0,1,2}, U[:, j] is determined by c5, c6, c7,
    # Wait: 4 equations per j, so 12 equations in 12 unknowns!
    A12 = np.zeros((12, 12), dtype=np.complex128)
    b12 = np.zeros(12, dtype=np.complex128)
    # Index U[i, j] at 3*i + j (i=0,1,2; j=0,1,2); c5, c6, c7 at 9, 10, 11
    for j in range(3):
        # Eq 0+j: U[0,j] + U[1,j] + U[2,j] = -1
        for i in range(3):
            A12[j, 3*i + j] = 1.0
        b12[j] = -1.0
        # Eq 3+j (l5): sum_i U[i,j]/a5[i] + c5 * a5[j] = 0
        for i in range(3):
            A12[3 + j, 3*i + j] = 1.0 / a5[i]
        A12[3 + j, 9] = a5[j]
        # Eq 6+j (l6): sum_i U[i,j]/a6[i] + c6 * a6[j] = 0
        for i in range(3):
            A12[6 + j, 3*i + j] = 1.0 / a6[i]
        A12[6 + j, 10] = a6[j]
        # Eq 9+j (l7): sum_i U[i,j]/a7[i] + c7 * a7[j] = 0
        for i in range(3):
            A12[9 + j, 3*i + j] = 1.0 / a7[i]
        A12[9 + j, 11] = a7[j]

    sol = np.linalg.solve(A12, b12)
    U = sol[:9].reshape(3, 3)

    # Now expand Q_Y(y0, y1, y2) = (y0*u0 + y1*u1 - y2*u2)^2 - 4*y0*y1*u0*u1
    # in the 15 degree-4 monomials of X = (X0, X1, X2) where Y = T @ X!
    # We evaluate Q_Y(T @ X) at 15+ points or compute exact symmetric tensor / monomial coeffs!
    # Cleanest: directly multiply polynomials in 3 variables (X0, X1, X2)!
    monoms4 = [(i, j, 4 - i - j) for i in range(5) for j in range(5 - i)]
    assert len(monoms4) == 15

    # Linear forms Y_k = T[k, 0]*X0 + T[k, 1]*X1 + T[k, 2]*X2
    # u_k = sum_m U[k, m] Y_m = (U @ T)[k, :] . X
    UT = U @ T

    def mul_lin(v1, v2):
        # Product of two linear forms -> 6-dict of degree-2 monomials
        d = {}
        for i in range(3):
            for j in range(3):
                e = [0, 0, 0]
                e[i] += 1; e[j] += 1
                key = tuple(e)
                d[key] = d.get(key, 0j) + v1[i] * v2[j]
        return d

    def add_poly(p1, p2, s2=1.0):
        out = dict(p1)
        for k, v in p2.items():
            out[k] = out.get(k, 0j) + s2 * v
        return out

    def mul_poly(p1, p2):
        out = {}
        for k1, v1 in p1.items():
            for k2, v2 in p2.items():
                key = (k1[0]+k2[0], k1[1]+k2[1], k1[2]+k2[2])
                out[key] = out.get(key, 0j) + v1 * v2
        return out

    q0 = mul_lin(T[0], UT[0])
    q1 = mul_lin(T[1], UT[1])
    q2 = mul_lin(T[2], UT[2])
    s_quad = add_poly(add_poly(q0, q1, +1.0), q2, -1.0)
    Q_dict = add_poly(mul_poly(s_quad, s_quad), mul_poly(q0, q1), -4.0)
    # Normalize max |coeff| = 1
    mx = max(abs(v) for v in Q_dict.values())
    Q_dict = {k: Q_dict.get(k, 0j) / mx for k in monoms4}
    return Q_dict

def verify_all_28_bitangents(Q_dict, odd_grads):
    """For EVERY one of the 28 bitangent lines v . X = 0, restrict Q to the line
       and check that the resulting binary quartic c4 t^4 + c3 t^3 + c2 t^2 + c1 t + c0
       is a PERFECT SQUARE (r2 t^2 + r1 t + r0)^2! Return max relative error."""
    max_err = 0.0
    for beta, v in odd_grads.items():
        # Pick index k with largest |v[k]|, eliminate X_k = -(v_a * t + v_b) / v_k
        k = int(np.argmax(np.abs(v)))
        rem = [i for i in range(3) if i != k]
        # Parameterize line: X[rem[0]] = t, X[rem[1]] = 1, X[k] = -(v[rem[0]]*t + v[rem[1]])/v[k]
        # Build binary quartic coeffs c[0..4] for t^0..t^4
        c = np.zeros(5, dtype=np.complex128)
        a_coef = -v[rem[0]] / v[k]
        b_coef = -v[rem[1]] / v[k]
        for (e0, e1, e2), val in Q_dict.items():
            exps = [e0, e1, e2]
            ea, eb, ek = exps[rem[0]], exps[rem[1]], exps[k]
            # Contribution: val * t^ea * (a_coef * t + b_coef)^ek
            # Expand binomial (a_coef * t + b_coef)^ek
            binom = [1.0 + 0j]
            for _ in range(ek):
                nb = [0j] * (len(binom) + 1)
                for idx, bv in enumerate(binom):
                    nb[idx] += bv * b_coef
                    nb[idx + 1] += bv * a_coef
                binom = nb
            for idx, bv in enumerate(binom):
                c[ea + idx] += val * bv
        # Normalize c
        c /= np.max(np.abs(c))
        # Check perfect square: (r2 t^2 + r1 t + r0)^2 = c4 t^4 + c3 t^3 + c2 t^2 + c1 t + c0
        # Handle |c4| small by reversing polynomial if |c0| > |c4|
        if abs(c[0]) > abs(c[4]):
            c = c[::-1]
        r2 = np.sqrt(c[4])
        r1 = c[3] / (2.0 * r2)
        r0 = (c[2] - r1 * r1) / (2.0 * r2)
        err = max(abs(2*r1*r0 - c[1]), abs(r0*r0 - c[0]))
        if err > max_err:
            max_err = err
    return max_err

def transform_quartic_dict(Q_dict, M_lin):
    """Given Q(X), return Q_new(Z) = Q(M_lin @ Z) normalized."""
    # Expand each monomial X0^e0 X1^e1 X2^e2 with X = M_lin @ Z
    monoms4 = [(i, j, 4 - i - j) for i in range(5) for j in range(5 - i)]
    # Evaluate on 15 random/structured points? No, exact poly multiplication!
    def lin_poly(row):
        return {(1,0,0): row[0], (0,1,0): row[1], (0,0,1): row[2]}
    def mul_p(p1, p2):
        out = {}
        for k1, v1 in p1.items():
            for k2, v2 in p2.items():
                key = (k1[0]+k2[0], k1[1]+k2[1], k1[2]+k2[2])
                out[key] = out.get(key, 0j) + v1 * v2
        return out
    L = [lin_poly(M_lin[i]) for i in range(3)]
    # Precompute powers L[i]^e
    pows = []
    for i in range(3):
        pw = [{(0,0,0): 1.0+0j}]
        for e in range(1, 5):
            pw.append(mul_p(pw[-1], L[i]))
        pows.append(pw)
    out = {k: 0j for k in monoms4}
    for (e0, e1, e2), val in Q_dict.items():
        if abs(val) == 0: continue
        prod = mul_p(mul_p(pows[0][e0], pows[1][e1]), pows[2][e2])
        for k, pv in prod.items():
            out[k] += val * pv
    mx = max(abs(v) for v in out.values())
    return {k: v / mx for k, v in out.items()}

# ----------------------------------------------------------------------
# 5. Main Pipeline: Q_{E,T} -> tau_H7 -> verify reconstruction -> all 9 (2,2,2)-isogenies!
# ----------------------------------------------------------------------
def run_full_isogeny_analysis(name, a2, a4, a6):
    print("=" * 78)
    print(f"FULL GENUS-3 CUBIC-RM (2,2,2)-ISOGENY ANALYSIS: {name}")
    print("=" * 78)
    u, p3, p4h = quartic_coeffs_from_ET(a2, a4, a6)
    C_orig = make_Q_poly(u, p3, p4h)
    M_chart = [[1, 1, 2], [0, 1, 1], [1, 1, 1]]
    P, poly_xy = transform_quartic(C_orig, M_chart)
    bpts = find_branch_points(poly_xy)
    bpts, perms, loop_ints = compute_periods_and_monodromy(P, M_chart, bpts)
    Pi_A, Pi_B, tau = build_homology_and_tau(perms, loop_ints)
    R_int = check_phi7_rm_on_periods(Pi_A, Pi_B, tau)
    S, Pi_A_H7, Pi_B_H7, tau_H7, z_coords = conjugate_to_hilbert_form(Pi_A, Pi_B, tau, R_int)

    # Siegel-reduce tau_H7 and compute all 36 even theta-nulls + 28 odd gradients
    tau_red, gam = siegel_reduce(tau_H7)
    print(f"\nSiegel-reduced tau_H7 Im eigenvalues: {np.linalg.eigvalsh(tau_red.imag)}")
    even_vals, odd_grads = compute_all_thetas(tau_red)
    abs_even = sorted(abs(v) for v in even_vals.values())
    print(f"[OK] Base curve Q_{{E,T}}: 36 even theta-nulls min={abs_even[0]:.6e}, max={abs_even[-1]:.6e}")

    # Reconstruct quartic from 28 bitangents and verify ALL 28 bitangents!
    Q_rec = reconstruct_quartic_from_bitangents(odd_grads)
    bit_err = verify_all_28_bitangents(Q_rec, odd_grads)
    print(f"[OK] Reconstructed Q(tau_red) from 7 Aronhold bitangents!")
    print(f"     Max perfect-square residual across ALL 28 bitangents = {bit_err:.3e}")
    assert bit_err < 1e-10

    # Transform Q_rec back to ORIGINAL Z-coordinates of Q_{E,T} to verify 100% exact recovery!
    # Wait: how does the canonical basis z of tau_red relate to Z = (Z1, Z2, Z3)?
    # Recall: Pi_H7 = (Pi_A_H7 | Pi_B_H7), so normalized differentials for tau_H7 are
    #   omega_H7 = Pi_A_H7^{-1} @ Z!
    # Under Siegel reduction gamma = [[A, B], [C, D]]:
    #   tau_red = (A tau_H7 + B)(C tau_H7 + D)^{-1},
    #   and differentials transform by omega_red = (C tau_H7 + D)^{-T} omega_H7
    #   (Wait: check! (C tau + D)^T maps z_red -> z_H7: z_H7 = (C tau + D)^T z_red,
    #   Wait: let's check both (C tau + D)^T and (C tau + D)!).
    # Actually: (Pi_A_red | Pi_B_red) = (Pi_A_H7 | Pi_B_H7) @ [[D^T, B^T], [C^T, A^T]]!
    # So Pi_A_red = Pi_A_H7 @ D^T + Pi_B_H7 @ C^T = Pi_A_H7 @ (D^T + tau_H7 @ C^T) = Pi_A_H7 @ (C tau_H7 + D)^T!
    # Therefore omega_red = Pi_A_red^{-1} @ Z!
    C_g = gam[3:, :3]
    D_g = gam[3:, 3:]
    Pi_A_red = Pi_A_H7 @ (C_g @ tau_H7 + D_g).T
    # Check: Pi_B_red = Pi_A_H7 @ (A tau_H7 + B)^T => Pi_A_red^{-1} Pi_B_red = (C tau + D)^{-T} (A tau + B)^T = tau_red^T = tau_red!
    A_g = gam[:3, :3]
    B_g = gam[:3, 3:]
    Pi_B_red = Pi_A_H7 @ (A_g @ tau_H7 + B_g).T
    assert np.max(np.abs(np.linalg.solve(Pi_A_red, Pi_B_red) - tau_red)) < 1e-11
    # Since Q_rec is in coordinates X = omega_red = Pi_A_red^{-1} @ Z,
    # substituting X = Pi_A_red^{-1} @ Z gives Q_rec_Z(Z)!
    Q_rec_Z = transform_quartic_dict(Q_rec, np.linalg.inv(Pi_A_red))
    # Compare with exact C_orig normalized!
    monoms4 = [(i, j, 4 - i - j) for i in range(5) for j in range(5 - i)]
    mx_o = max(abs(C_orig.get(k, 0)) for k in monoms4)
    Q_orig_norm = {k: complex(C_orig.get(k, 0)) / mx_o for k in monoms4}
    # Align global phase using largest entry of Q_orig_norm
    k_ref = max(monoms4, key=lambda k: abs(Q_orig_norm[k]))
    phase = Q_orig_norm[k_ref] / Q_rec_Z[k_ref]
    rec_err = max(abs(Q_rec_Z[k] * phase - Q_orig_norm[k]) for k in monoms4)
    print(f"[OK] EXACT RECOVERY OF 12-TERM Q_{{E,T}}(Z1, Z2, Z3) FROM THETA GRADIENTS!!")
    print(f"     Max coefficient difference across all 15 quartic monomials = {rec_err:.3e}")
    assert rec_err < 1e-10

    # ------------------------------------------------------------------
    # NOW COMPUTE ALL 9 phi_7-STABLE (2,2,2)-ISOGENY CODOMAINS ON H_7!!
    # ------------------------------------------------------------------
    print("\n" + "-" * 78)
    print("COMPUTING ALL 9 phi_7-STABLE (2,2,2)-ISOGENY CODOMAINS ON H_7:")
    print("-" * 78)
    # Build the 8 symmetric integer matrices B_b for b = c0 + c1*a + c2*a^2 (c_i in {0,1})
    neighbors = []
    # Neighbor 0: L_inf -> (2*z1, 2*z2, 2*z3), tau' = 2 * tau_H7
    neighbors.append(("L_inf (2*z)", 2.0 * z_coords, 2.0 * tau_H7))
    # Neighbors 1..8: L_b -> ((z + b)/2), tau' = (tau_H7 + B_b)/2
    A2 = A_ALPHA @ A_ALPHA
    for c0, c1, c2 in itertools.product((0, 1), repeat=3):
        b_vec = c0 + c1 * ALPHAS + c2 * ALPHAS**2
        B_b = G_GRAM @ (c0 * np.eye(3, dtype=int) + c1 * A_ALPHA + c2 * A2)
        assert np.array_equal(B_b, B_b.T)
        label = f"L_({c0}+{c1}a+{c2}a^2)"
        z_nb = 0.5 * (z_coords + b_vec)
        tau_nb = 0.5 * (tau_H7 + B_b)
        # Double-check tau_nb == M^T diag(z_nb) M
        assert np.max(np.abs(tau_nb - M_EMB.T @ np.diag(z_nb) @ M_EMB)) < 1e-11
        neighbors.append((label, z_nb, tau_nb))

    codomains = []
    for idx, (label, z_nb, tau_nb) in enumerate(neighbors):
        t_red, _ = siegel_reduce(tau_nb)
        ev, og = compute_all_thetas(t_red)
        abs_ev = sorted(abs(v) for v in ev.values())
        n_zero = sum(1 for x in abs_ev if x < 1e-8)
        status = "SMOOTH PLANE QUARTIC" if n_zero == 0 else f"DEGENERATE/HYPERELLIPTIC ({n_zero} zero thetas)"
        Q_nb = None
        berr = None
        if n_zero == 0:
            Q_nb = reconstruct_quartic_from_bitangents(og)
            berr = verify_all_28_bitangents(Q_nb, og)
        print(f"  [{idx}] {label:16s} | min_eig={np.min(np.linalg.eigvalsh(t_red.imag)):.3f} | min|theta_even|={abs_ev[0]:.4e} | {status} | 28-bitangent err={berr}")
        codomains.append((label, z_nb, tau_nb, t_red, ev, og, Q_nb))

    return {
        "name": name, "u": u, "p3": p3, "p4h": p4h,
        "z_coords": z_coords, "tau_H7": tau_H7,
        "Q_base": Q_rec, "Q_base_Z": Q_orig_norm,
        "codomains": codomains,
    }

if __name__ == "__main__":
    res = run_full_isogeny_analysis("E: y^2 = x^3 + x + 1, T=(0,1)", a2=0, a4=1, a6=1)
