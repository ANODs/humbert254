"""
Step 2a: Compute the exact period matrix tau in H_3 and Hilbert modular coordinates
(z1, z2, z3) in H^3 of our smooth plane quartic Q_{E,T}(Z1, Z2, Z3) = 0!

Method:
Direct Riemann surface integration on the 4-sheeted branched cover Q(x, y, 1) = 0
(after a generic unimodular PGL_3 change of coordinates if needed so no branch point is at inf).
Wait: we keep track of the ORIGINAL canonical differentials omega_k = Z_k * dx / Q_y
so we simultaneously verify that (omega_1, omega_2, omega_3) is the EXACT phi_7 eigenbasis!

Let's use a rock-solid homology basis algorithm:
1. Find all 12 branch points b_1, ..., b_12 of Q(x, y, 1) = 0 (roots of Disc_y(Q) = 0).
2. Pick a base point x0 far from all branch points; compute the 4 sheets y_0, y_1, y_2, y_3 at x0.
3. Order branch points radially around x0 (star of rays from x0 to each b_j).
4. For each branch point b_j, integrate the 3 holomorphic differentials omega_1, omega_2, omega_3
   along a teardrop loop gamma_j starting at x0, going to b_j, circling b_j CCW (swapping 2 sheets!),
   and returning to x0, using Gauss-Legendre quadrature (high accuracy ~ 1e-13!).
5. Compute the monodromy permutations sigma_j in S_4 of the 12 loops gamma_j, build the
   full integral homology H_1(Q, Z) ~= Z^6 and exact intersection pairing matrix I (skew-sym, det=1)
   using the Tretkoff-Tretkoff / Hurwitz spanning-tree method!
6. Symplectically reduce I to standard J_6 = [[0, I_3], [-I_3, 0]], obtaining the 3x6 period matrix
   (Pi_A | Pi_B) and tau = Pi_A^{-1} Pi_B in H_3!
7. Verify:
   - tau = tau^T to < 1e-12, Im(tau) > 0!
   - Find the exact integer 6x6 matrix R of phi_7 on H_1(Q, Z) from Pi_B and Pi_A using
     M_phi7 * (Pi_A | Pi_B) = (Pi_A | Pi_B) * R!
   - Check R^3 + R^2 - 2*R - I_6 = 0 and R^T J_6 = J_6 R (Rosati-symmetric)!
   - Symplectically conjugate R into standard O_7^+ Hilbert modular form, extracting
     the exact Hilbert modular point (z1, z2, z3) in H^3!
"""

import numpy as np
from scipy.special import roots_legendre
import sympy as sp

# ----------------------------------------------------------------------
# 1. Exact equation of p3 * Q_{E,T}(Z1, Z2, Z3) = 0
# From HIGHER_GENUS_RM_REPORT.md:
# p5 = p2^4 * p4h - p3^3
# p3 * Q_{E,T}(Z1, Z2, Z3) =
#   -p2^2*p3*Z1^3*Z3 + p2^4*p3*Z1^2*Z3^2 - 2*p2^2*p3*p4h*Z1*Z3^3 + p3*p5*Z3^4
#   - p3^2*Z1^2*Z2^2 - p3*p4h*Z1*Z2^3 + p3^3*Z2^4
#   + 2*p2^2*p3^2*Z1*Z2^2*Z3 - 2*p3^3*Z1*Z2*Z3^2 - 2*p2^2*p3*p4h*Z2^3*Z3
#   - p3^2*p4h*Z2^2*Z3^2 + p2^2*(p4h^2 + p5)*Z2*Z3^3
#Wait: let's double check p2*p4 = p2^2*p4h since p4h = psi_4/psi_2 = p4/p2!
# Let's verify against verify_phi7_jacobian_fp.py first!
# ----------------------------------------------------------------------
def quartic_coeffs_from_ET(a2, a4, a6):
    """For E: y^2 = x^3 + a2*x^2 + a4*x + a6 with T = (0, sqrt(a6)), return (u, p3, p4h)
       where u = p2^2 = 4*a6."""
    # f'(0) = a4, y_T^2 = a6 => p2^2 = 4*a6
    u = 4 * a6
    fp0 = a4
    p3 = a2 * u - fp0**2
    p4h = 2 * fp0 * p3 - u**2
    return u, p3, p4h

def make_Q_poly(u, p3, p4h):
    """Return function Q(Z1, Z2, Z3) and its Z1,Z2,Z3 derivatives, using exact p3*Q."""
    p5 = u**2 * p4h - p3**3
    # Monomial dict (i, j, k) -> coeff of Z1^i Z2^j Z3^k
    C = {
        (3, 0, 1): -u * p3,
        (2, 0, 2): u**2 * p3,
        (1, 0, 3): -2 * u * p3 * p4h,
        (0, 0, 4): p3 * p5,
        (2, 2, 0): -p3**2,
        (1, 3, 0): -p3 * p4h,
        (0, 4, 0): p3**3,
        (1, 2, 1): 2 * u * p3**2,
        (1, 1, 2): -2 * p3**3,
        (0, 3, 1): -2 * u * p3 * p4h,
        (0, 2, 2): -p3**2 * p4h,
        (0, 1, 3): u * (p4h**2 + p5),
    }
    return C

def transform_quartic(C, M):
    """Apply linear substitution Z = M @ W (W = [x, y, 1]^T) to quartic C.
       Returns polynomial in (x, y) as array of coeffs P[i][j] for x^i y^j."""
    x, y = sp.symbols('x y')
    W = sp.Matrix([x, y, 1])
    Z = sp.Matrix(M) * W
    expr = 0
    for (i, j, k), coeff in C.items():
        expr += sp.Rational(coeff) * (Z[0]**i) * (Z[1]**j) * (Z[2]**k)
    poly = sp.Poly(sp.expand(expr), x, y)
    # Extract coeffs[i, j] for x^i y^j (degree <= 4)
    P = np.zeros((5, 5), dtype=np.complex128)
    for (i, j), c in poly.terms():
        P[i, j] = complex(float(c), 0.0)
    return P, poly

def eval_poly_y_coeffs(P, x):
    """Return polynomial in y: [c4(x), c3(x), c2(x), c1(x), c0(x)] for np.roots."""
    c = np.zeros(5, dtype=np.complex128)
    for j in range(5):
        val = 0j
        xp = 1.0 + 0j
        for i in range(5 - j):
            val += P[i, j] * xp
            xp *= x
        c[4 - j] = val
    return c

def eval_Qy(P, x, y):
    c = eval_poly_y_coeffs(P, x)
    # derivative wrt y of c[0]*y^4 + c[1]*y^3 + c[2]*y^2 + c[3]*y + c[4]
    return 4*c[0]*y**3 + 3*c[1]*y**2 + 2*c[2]*y + c[3]

def find_branch_points(poly_xy):
    """Compute exact discriminant wrt y and find all 12 complex roots."""
    x, y = poly_xy.gens
    disc = sp.discriminant(poly_xy.as_expr(), y)
    disc_poly = sp.Poly(sp.expand(disc), x)
    print(f"Discriminant degree = {disc_poly.degree()} (expected 12 for smooth plane quartic)")
    assert disc_poly.degree() == 12
    coeffs = [complex(float(c), 0.0) for c in disc_poly.all_coeffs()]
    roots = np.roots(coeffs)
    # Polish roots with Newton's method on disc_poly
    dcoeffs = np.polyder(coeffs)
    for _ in range(10):
        f = np.polyval(coeffs, roots)
        df = np.polyval(dcoeffs, roots)
        roots = roots - f / df
    # Check distinctness
    min_sep = min(abs(roots[i] - roots[j]) for i in range(12) for j in range(i+1, 12))
    print(f"12 branch points found; min separation = {min_sep:.6e}")
    assert min_sep > 1e-6
    return roots

def newton_y(P, x, y0, iters=6):
    c = eval_poly_y_coeffs(P, x)
    y = y0
    for _ in range(iters):
        f = (((c[0]*y + c[1])*y + c[2])*y + c[3])*y + c[4]
        df = ((4*c[0]*y + 3*c[1])*y + 2*c[2])*y + c[3]
        y -= f / df
    return y

def track_sheets(P, path_pts, y_start):
    """Analytically continue all 4 sheets along a sequence of x points."""
    ys = np.array(y_start, dtype=np.complex128).copy()
    for x in path_pts:
        c = eval_poly_y_coeffs(P, x)
        roots = np.roots(c)
        # Match each sheet to nearest root greedily / Hungarian (4x4 is tiny)
        # Try all 24 permutations to find minimum total distance!
        import itertools
        best_p = None
        best_d = 1e300
        for perm in itertools.permutations(range(4)):
            d = sum(abs(ys[k] - roots[perm[k]]) for k in range(4))
            if d < best_d:
                best_d = d
                best_p = perm
        ys = np.array([roots[best_p[k]] for k in range(4)])
    return ys

def integrate_segment_gl(P, M, x_a, x_b, y_start, n_sub=8, gl_deg=16):
    """Integrate (omega_1, omega_2, omega_3) along straight segment x_a -> x_b for all 4 sheets.
       Returns (integrals[4, 3], y_end[4]).
       Here Z = M @ [x, y, 1]^T, and omega_k = (Z_k / Q_y) dx."""
    nodes, weights = roots_legendre(gl_deg)
    # Transform nodes from [-1, 1] to [0, 1]
    t_nodes = 0.5 * (nodes + 1.0)
    t_weights = 0.5 * weights
    ys = np.array(y_start, dtype=np.complex128).copy()
    integrals = np.zeros((4, 3), dtype=np.complex128)
    M_c = np.array(M, dtype=np.complex128)
    for s in range(n_sub):
        xa = x_a + (x_b - x_a) * (s / n_sub)
        xb = x_a + (x_b - x_a) * ((s + 1) / n_sub)
        dx = xb - xa
        y_curr = ys.copy()
        for t, w in zip(t_nodes, t_weights):
            x = xa + t * dx
            # Track from previous node to x
            y_curr = track_sheets(P, [x], y_curr)
            # Polish each sheet with Newton
            for k in range(4):
                y_curr[k] = newton_y(P, x, y_curr[k], iters=3)
                Qy = eval_Qy(P, x, y_curr[k])
                Z = M_c @ np.array([x, y_curr[k], 1.0])
                integrals[k] += (w * dx / Qy) * Z
        # Advance ys to xb
        ys = track_sheets(P, [xb], y_curr)
        for k in range(4):
            ys[k] = newton_y(P, xb, ys[k], iters=3)
    return integrals, ys

def integrate_arc_gl(P, M, center, radius, theta_a, theta_b, y_start, n_sub=8, gl_deg=16):
    """Integrate along circular arc center + radius * exp(i*theta) from theta_a to theta_b."""
    nodes, weights = roots_legendre(gl_deg)
    t_nodes = 0.5 * (nodes + 1.0)
    t_weights = 0.5 * weights
    ys = np.array(y_start, dtype=np.complex128).copy()
    integrals = np.zeros((4, 3), dtype=np.complex128)
    M_c = np.array(M, dtype=np.complex128)
    for s in range(n_sub):
        ta = theta_a + (theta_b - theta_a) * (s / n_sub)
        tb = theta_a + (theta_b - theta_a) * ((s + 1) / n_sub)
        dth = tb - ta
        y_curr = ys.copy()
        for t, w in zip(t_nodes, t_weights):
            th = ta + t * dth
            x = center + radius * np.exp(1j * th)
            dxdt = 1j * radius * np.exp(1j * th) * dth
            y_curr = track_sheets(P, [x], y_curr)
            for k in range(4):
                y_curr[k] = newton_y(P, x, y_curr[k], iters=3)
                Qy = eval_Qy(P, x, y_curr[k])
                Z = M_c @ np.array([x, y_curr[k], 1.0])
                integrals[k] += (w * dxdt / Qy) * Z
        xb = center + radius * np.exp(1j * tb)
        ys = track_sheets(P, [xb], y_curr)
        for k in range(4):
            ys[k] = newton_y(P, xb, ys[k], iters=3)
    return integrals, ys

def compute_periods_and_monodromy(P, M, branch_pts):
    """Compute teardrop loop integrals and monodromy permutations around all 12 branch points."""
    # Pick x0 as centroid shifted slightly so no two branch points have same angle from x0
    x0 = np.mean(branch_pts) + 0.12345 + 0.23456j
    # Sort branch points by angle around x0
    angles = np.angle(branch_pts - x0)
    order = np.argsort(angles)
    bpts = branch_pts[order]
    angles = angles[order]
    # Check all angles distinct and well-separated
    diffs = np.diff(np.append(angles, angles[0] + 2*np.pi))
    assert np.min(diffs) > 1e-3, "Branch points nearly collinear from x0"

    # Initial 4 sheets at x0
    y0 = np.roots(eval_poly_y_coeffs(P, x0))

    # Radius of small circle around each branch point: 0.25 * min dist to other branch points and x0
    loop_ints = []   # list of (4, 3) arrays: integral of loop j starting on sheet k
    perms = []       # list of length-4 tuples: perm[k] = end sheet after CCW loop around b_j
    for j, bj in enumerate(bpts):
        d_other = min([abs(bj - bpts[m]) for m in range(12) if m != j] + [abs(bj - x0)])
        r = 0.22 * d_other
        u = (bj - x0) / abs(bj - x0)
        x_entry = bj - r * u
        th_entry = np.angle(x_entry - bj)
        # Check distance from segment [x0, x_entry] to all other branch points
        # Subdivide proportionally to length / min_dist
        # 1) Go x0 -> x_entry (subdivide adaptively near branch points!)
        int1, y_mid = integrate_segment_gl(P, M, x0, x_entry, y0, n_sub=28, gl_deg=24)
        # 2) Circle CCW around bj from th_entry to th_entry + 2*pi
        int2, y_aft = integrate_arc_gl(P, M, bj, r, th_entry, th_entry + 2*np.pi, y_mid, n_sub=20, gl_deg=24)
        # 3) Return x_entry -> x0
        int3, y_end = integrate_segment_gl(P, M, x_entry, x0, y_aft, n_sub=28, gl_deg=24)
        # Match y_end to y0
        perm = []
        for k in range(4):
            dists = [abs(y_end[k] - y0[m]) for m in range(4)]
            m_best = int(np.argmin(dists))
            assert dists[m_best] < 1e-9, f"Loop {j} sheet {k} failed to return: err={dists[m_best]}"
            perm.append(m_best)
        assert len(set(perm)) == 4
        # Check it's a single transposition!
        moved = [k for k in range(4) if perm[k] != k]
        assert len(moved) == 2, f"Expected simple branch point, got perm {perm}"
        loop_ints.append(int1 + int2 + int3)
        perms.append(tuple(perm))

    # Sanity check: product of all 12 permutations in cyclic order must be identity!
    comp = list(range(4))
    for p in perms:
        comp = [p[comp[k]] for k in range(4)]
    assert comp == [0, 1, 2, 3], f"Product of monodromies != id: {comp}"
    # Sanity check: sum of integrals around boundary (composed) = 0
    total = np.zeros((4, 3), dtype=np.complex128)
    cur = list(range(4))
    for j in range(12):
        for k in range(4):
            total[k] += loop_ints[j][cur[k]]
        cur = [perms[j][cur[k]] for k in range(4)]
    print(f"[OK] Monodromy product = id; total boundary integral max err = {np.max(np.abs(total)):.3e}")
    assert np.max(np.abs(total)) < 1e-10
    return bpts, perms, loop_ints

def build_homology_and_tau(perms, loop_ints):
    """
    Build exact H_1(Q, Z) ~= Z^6 and intersection matrix using the Tretkoff-Tretkoff
    bipartite spanning tree on (4 sheets) U (12 branch points)!
    Wait: even simpler and 100% explicit!
    Consider the 12 slits from x0 to b_0, ..., b_11 ordered CCW around x0.
    Each branch point b_j is a simple transposition (s_a, s_b) swapping two sheets.
    An elementary loop e_{j, s} is: leave x0 on sheet s, go to b_j, cross into sheet perm_j(s), return to x0.
    Wait: for simple transposition (a, b) at b_j, the ONLY non-trivial cycle at b_j is
    c_j = (path x0 -> b_j on sheet a) - (path x0 -> b_j on sheet b).
    Notice loop_ints[j][a] IS the integral of (x0 -> b_j on a) + (b_j -> x0 on b) = c_j!
    Wait: check! For sheet a, going x0 -> b_j on sheet a, circling b_j (tiny circle integral -> 0
    since omega is holomorphic at b_j!), and returning b_j -> x0 on sheet b!
    Let's verify loop_ints[j][a] + loop_ints[j][b] == 0 and loop_ints[j][c] == 0 for c not in {a, b}!
    """
    pairs = []
    c_ints = []
    for j, perm in enumerate(perms):
        a, b = [k for k in range(4) if perm[k] != k]
        # Verify loop_ints[j][a] + loop_ints[j][b] == 0 and others == 0
        err1 = np.max(np.abs(loop_ints[j][a] + loop_ints[j][b]))
        other = [k for k in range(4) if k not in (a, b)]
        err2 = max(np.max(np.abs(loop_ints[j][k])) for k in other)
        assert err1 < 1e-10 and err2 < 1e-10, f"Loop {j} sanity fail: {err1}, {err2}"
        pairs.append((a, b))
        # c_j is an oriented edge from sheet a to sheet b (value = integral along c_j = loop_ints[j][a])
        c_ints.append(loop_ints[j][a])

    # Now view the 4 sheets as vertices V = {0, 1, 2, 3} and the 12 branch points as edges
    # E_j : a_j -> b_j (ordered CCW around x0 in the cyclic order j = 0..11!).
    # A 1-chain sum_j n_j c_j is a CLOSED 1-cycle on the Riemann surface iff
    # at each sheet vertex v in {0,1,2,3}, the net flow (sum of out - in) is 0!
    # Wait: that gives a space of cycles of dimension 12 - (4 - 1) = 9!
    # Why 9 instead of 6? Because there are 3 relations from the 4 sheets at infinity
    # (going around the outer circle at infinity on each sheet s = 0,1,2,3, sum of all 4 is 0)!
    # Let's check exact intersection numbers of closed cycles directly on the ribbon graph at x0!
    # Around x0, the 12 half-edges leave in CCW order j = 0, 1, ..., 11.
    # For each edge j = (a_j -> b_j), the loop c_j:
    #   - leaves x0 on sheet a_j at angle theta_j^- (just before cut j)
    #   - returns to x0 on sheet b_j at angle theta_j^+ (just after cut j)
    # Wait: let's be 100% precise about the cyclic ordering of the 24 half-edges around x0 on each sheet!
    # For each j = 0..11, edge j has:
    #   - outgoing half-edge at sheet a_j at cyclic position 2*j (say)
    #   - incoming half-edge at sheet b_j at cyclic position 2*j + 1
    # Wait: when going CCW around b_j, the ray from x0 to b_j approaches on the RIGHT side of the ray
    # (angle theta_j - eps), circles CCW around b_j (crossing the cut from sheet a to sheet b),
    # and returns along the LEFT side of the ray (angle theta_j + eps)!
    # Let's verify the intersection number formula for two cycles on a fat graph (ribbon graph)
    # where at each vertex v (sheet v), the incident half-edges are cyclically ordered by angle!
    # For two chords/paths passing through vertex v:
    # A cycle z = sum_j n_j c_j enters v along incoming half-edges and leaves along outgoing half-edges.
    # Even cleaner: use the exact Tretkoff-Tretkoff intersection matrix on the 9-dim cycle space!
    # For each j in 0..11, boundary(c_j) = b_j - a_j in Z^4.
    # Let's form the 4x12 incidence matrix D: D[b_j, j] = +1, D[a_j, j] = -1.
    D = np.zeros((4, 12), dtype=int)
    for j, (a, b) in enumerate(pairs):
        D[a, j] = -1
        D[b, j] = 1

    # Find integer basis of ker(D) (rank 9) using a spanning tree of the graph (V=4, E=12)!
    # Pick 3 tree edges connecting {0,1,2,3}
    parent = list(range(4))
    def find(u):
        while parent[u] != u: u = parent[u]
        return u
    tree_edges = []
    non_tree = []
    for j, (a, b) in enumerate(pairs):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
            tree_edges.append(j)
        else:
            non_tree.append(j)
    assert len(tree_edges) == 3 and len(non_tree) == 9

    # For each non-tree edge e, find unique fundamental cycle in Z^12
    # Solve D[:, tree_edges] * x = -D[:, e]
    # Drop row 0 from D
    D_tree = D[1:, tree_edges]
    assert abs(round(np.linalg.det(D_tree))) == 1
    D_tree_inv = np.round(np.linalg.inv(D_tree)).astype(int)
    cycles = np.zeros((9, 12), dtype=int)
    for idx, e in enumerate(non_tree):
        cycles[idx, e] = 1
        x = -D_tree_inv @ D[1:, e]
        for k, te in enumerate(tree_edges):
            cycles[idx, te] = x[k]
    assert np.all(D @ cycles.T == 0)

    # Compute the EXACT intersection matrix K (9x9 skew-symmetric) of these 9 cycles!
    # Recall the universal formula for intersection number of two closed 1-cycles on a ribbon graph
    # whose vertices v have cyclically ordered half-edges (here ordered by j = 0, 1, ..., 11,
    # with outgoing at 2*j and incoming at 2*j + 1? Wait: outgoing from a_j is at angle theta_j - eps,
    # incoming to b_j is at angle theta_j + eps, so around x0 on sheet s, the half-edges of c_j
    # appear in cyclic order of angle theta_j! Since a_j != b_j, edge j touches sheet a_j ONCE (out)
    # and sheet b_j ONCE (in), so at any sheet s, every incident edge j has a DISTINCT angle theta_j!).
    # Wait: let's verify the sign of the ribbon-graph intersection pairing!
    # At a single vertex v with cyclically ordered (CCW) incident edges e_1 < e_2 < ... < e_m:
    # For two cycles u, w (given by signed weights u_r, w_r on edges incident to v, with
    # sign = +1 if edge LEAVES v, -1 if edge ENTERS v; so sum_r u_r = sum_r w_r = 0):
    # What is the algebraic intersection number (u . w)_v at vertex v?
    # Draw v as a small disk; edges leave radially in CCW order 1, 2, ..., m.
    # A simple path entering at r1 and leaving at r2 is a chord from r1 to r2.
    # Two chords (r1 -> r2) and (s1 -> s2) intersect +1 if r1 < s1 < r2 < s2 (CCW), -1 if reversed!
    # Wait: by bilinearity, for ANY two zero-sum vectors u, w on {1..m}:
    #   (u . w)_v = (1/2) * sum_{p < q} (u_p * w_q - u_q * w_p)  (Wait: check!)
    # Let's check with chord u = e_r2 - e_r1 (leaves r2, enters r1, so u_{r2}=+1, u_{r1}=-1)
    # and w = e_s2 - e_s1 (w_{s2}=+1, w_{s1}=-1) when r1 < s1 < r2 < s2:
    # sum_{p < q} (u_p w_q - u_q w_p):
    #   (r1, s1): (-1)(-1) - 0 = +1
    #   (r1, s2): (-1)(+1) - 0 = -1
    #   (s1, r2): 0 - (-1)(+1) = +1
    #   (r2, s2): (+1)(+1) - 0 = +1
    # Sum = +2, times 1/2 = +1!!
    # Check non-intersecting r1 < r2 < s1 < s2:
    #   (r1, s1): +1; (r1, s2): -1; (r2, s1): -1; (r2, s2): +1 -> Sum = 0!
    # Check opposite orientation r1 < s2 < r2 < s1:
    #   (r1, s2): -1; (r1, s1): +1; (s2, r2): -1; (r2, s1): -1 -> Sum = -2, times 1/2 = -1!
    # THAT FORMULA IS EXACT AND UNIVERSAL!!
    K2 = np.zeros((9, 9), dtype=int)
    for v in range(4):
        # Incident edges at vertex v in CCW order j = 0..11
        # weight(c_j at v) = +1 if c_j leaves v (a_j == v), -1 if c_j enters v (b_j == v)
        inc = []
        for j, (a, b) in enumerate(pairs):
            if a == v: inc.append((j, +1))
            elif b == v: inc.append((j, -1))
        m = len(inc)
        # Extract weight matrix W[r, idx] for r in 0..m-1, idx in 0..8
        W = np.zeros((m, 9), dtype=int)
        for r, (j, sgn) in enumerate(inc):
            W[r, :] = sgn * cycles[:, j]
        # Verify zero-sum at vertex v
        assert np.all(np.sum(W, axis=0) == 0)
        for p in range(m):
            for q in range(p + 1, m):
                K2 += np.outer(W[p], W[q]) - np.outer(W[q], W[p])
    assert np.all(K2 % 2 == 0)
    K = K2 // 2

    # K is 9x9 skew-symmetric of rank 6 (nullspace = 3 loops at infinity)!
    # Compute exact Smith/Frobenius symplectic basis of K over Z!
    # Let's use sympy or simple integer symplectic reduction!
    K_sp = sp.Matrix(K.tolist())
    rk = K_sp.rank()
    print(f"[OK] 9x9 ribbon-graph intersection matrix rank = {rk} (expected 2g = 6)!")
    assert rk == 6

    # Verify that the 3 nullspace vectors of K have ZERO period integrals (exact check!)
    null_vecs = K_sp.nullspace()
    c_mat = np.array(c_ints)  # (12, 3)
    cyc_periods = cycles @ c_mat  # (9, 3)
    for nv in null_vecs:
        nv_np = np.array([float(x) for x in nv])
        err = np.max(np.abs(nv_np @ cyc_periods))
        print(f"     Nullspace cycle period residual = {err:.3e}")
        assert err < 1e-10

    # Integer symplectic reduction of K to diag(J_6, 0_3) over Z
    # Standard Gram-Schmidt over Z for skew-symmetric unimodular form:
    # First get an integer basis of Z^9 / ker(K) using HNF / Smith normal form of K
    # Actually: find unimodular U in GL_9(Z) such that U K U^T = [[0, I_3, 0], [-I_3, 0, 0], [0, 0, 0]]!
    U = np.eye(9, dtype=int)
    M_k = K.copy()
    # Simple Frobenius symplectic reduction algorithm over Z:
    for p in range(3):
        # Work on submatrix M_k[2p:, 2p:]
        while True:
            sub = M_k[2*p:, 2*p:]
            nz = np.argwhere(sub != 0)
            # Pick smallest |entry|
            best = min(nz, key=lambda ij: abs(sub[ij[0], ij[1]]))
            i0, j0 = best[0] + 2*p, best[1] + 2*p
            # Swap i0 to 2*p, j0 to 2*p+1
            if i0 != 2*p:
                M_k[[2*p, i0], :] = M_k[[i0, 2*p], :]
                M_k[:, [2*p, i0]] = M_k[:, [i0, 2*p]]
                U[[2*p, i0], :] = U[[i0, 2*p], :]
                if j0 == 2*p: j0 = i0
            if j0 != 2*p + 1:
                M_k[[2*p+1, j0], :] = M_k[[j0, 2*p+1], :]
                M_k[:, [2*p+1, j0]] = M_k[:, [j0, 2*p+1]]
                U[[2*p+1, j0], :] = U[[j0, 2*p+1], :]
            if M_k[2*p, 2*p+1] < 0:
                M_k[2*p+1, :] *= -1
                M_k[:, 2*p+1] *= -1
                U[2*p+1, :] *= -1
            piv = M_k[2*p, 2*p+1]
            # Eliminate remaining entries in row 2*p and row 2*p+1
            changed = False
            for r in range(2*p + 2, 9):
                q1 = int(round(M_k[2*p, r] / piv))
                if q1 != 0:
                    M_k[r, :] -= q1 * M_k[2*p+1, :]
                    M_k[:, r] -= q1 * M_k[:, 2*p+1]
                    U[r, :] -= q1 * U[2*p+1, :]
                    changed = True
                q2 = int(round(M_k[2*p+1, r] / (-piv)))
                if q2 != 0:
                    M_k[r, :] -= q2 * M_k[2*p, :]
                    M_k[:, r] -= q2 * M_k[:, 2*p]
                    U[r, :] -= q2 * U[2*p, :]
                    changed = True
            if not changed and all(M_k[2*p, r] == 0 and M_k[2*p+1, r] == 0 for r in range(2*p+2, 9)):
                break
        assert M_k[2*p, 2*p+1] == 1, f"Non-unimodular pivot {M_k[2*p, 2*p+1]}!"

    # Permute [0,2,4, 1,3,5] so M_k[:6,:6] becomes J_6 = [[0, I_3], [-I_3, 0]]
    perm6 = [0, 2, 4, 1, 3, 5]
    U6 = U[perm6, :]
    J6_check = U6 @ K @ U6.T
    J6 = np.block([[np.zeros((3,3), int), np.eye(3, dtype=int)],
                   [-np.eye(3, dtype=int), np.zeros((3,3), int)]])
    assert np.array_equal(J6_check, J6)

    # Compute 3x6 period matrix (columns are cycles A1, A2, A3, B1, B2, B3; rows are omega_1, omega_2, omega_3)
    Pi = (U6 @ cyc_periods).T  # shape (3, 6)
    Pi_A = Pi[:, :3]
    Pi_B = Pi[:, 3:]
    tau = np.linalg.solve(Pi_A, Pi_B)
    sym_err = np.max(np.abs(tau - tau.T))
    # Ensure Im(tau) > 0 (if negative definite, flip sign of B cycles and A cycles? Wait: (A, B) -> (A, -B) flips J_6 -> -J_6,
    # which simply reflects the orientation of our ribbon graph sign convention!)
    eigs = np.linalg.eigvalsh(tau.imag)
    if np.all(eigs < 0):
        # Flip orientation: B -> -B
        Pi_B = -Pi_B
        tau = -tau
        eigs = np.linalg.eigvalsh(tau.imag)
    print(f"[OK] Riemann period matrix tau computed!")
    print(f"     Symmetry error |tau - tau^T| = {sym_err:.3e}")
    print(f"     Eigenvalues of Im(tau)       = {eigs}")
    assert sym_err < 1e-10
    assert np.all(eigs > 0)
    return Pi_A, Pi_B, tau

def check_phi7_rm_on_periods(Pi_A, Pi_B, tau):
    """Verify that M_phi7 = diag(alpha_1, alpha_2, alpha_3) acts as a Rosati-symmetric
       integer endomorphism R in M_6(Z) on H_1(Q, Z)!"""
    alphas = [2*np.cos(2*np.pi*k/7) for k in (1, 2, 3)]
    M_phi = np.diag(alphas)
    Pi = np.hstack([Pi_A, Pi_B])  # (3, 6)
    # Real 6x6 representation: [Re(Pi); Im(Pi)]
    Pi_R = np.vstack([Pi.real, Pi.imag])  # (6, 6)
    MPi = M_phi @ Pi
    MPi_R = np.vstack([MPi.real, MPi.imag])
    # Solve Pi_R @ R = MPi_R
    R_float = np.linalg.solve(Pi_R, MPi_R)
    R_int = np.round(R_float).astype(int)
    err = np.max(np.abs(R_float - R_int))
    print(f"\n[OK] Recovered integer RM action matrix R of phi_7 on H_1(Q, Z)!")
    print(f"     Integrality error |R - round(R)| = {err:.3e}")
    assert err < 1e-10
    # Verify R^3 + R^2 - 2*R - I = 0
    poly_R = R_int @ R_int @ R_int + R_int @ R_int - 2*R_int - np.eye(6, dtype=int)
    assert np.all(poly_R == 0), "R does not satisfy cubic RM equation!"
    # Verify Rosati symmetry: R^T J_6 = J_6 R
    J6 = np.block([[np.zeros((3,3), int), np.eye(3, dtype=int)],
                   [-np.eye(3, dtype=int), np.zeros((3,3), int)]])
    assert np.array_equal(R_int.T @ J6, J6 @ R_int), "R is not Rosati-symmetric!"
    print("[OK] R^3 + R^2 - 2*R - I_6 = 0 AND R^T J_6 = J_6 R (EXACT Rosati-symmetric O_7^+ RM!!)")
    print("R =\n", R_int)
    return R_int

def test_curve(name, a2, a4, a6):
    print("=" * 72)
    print(f"Testing Q_{{E,T}} for {name}: E: y^2 = x^3 + {a2}*x^2 + {a4}*x + {a6}, T = (0, sqrt({a6}))")
    u, p3, p4h = quartic_coeffs_from_ET(a2, a4, a6)
    print(f"Parameters: u = p2^2 = {u}, p3 = {p3}, p4h = {p4h}")
    C = make_Q_poly(u, p3, p4h)
    # Pick a clean unimodular matrix M in SL_3(Z) so deg_y = 4 and disc_y has deg 12
    M = [[1, 1, 2],
         [0, 1, 1],
         [1, 1, 1]]
    assert abs(round(np.linalg.det(M))) == 1
    P, poly_xy = transform_quartic(C, M)
    bpts = find_branch_points(poly_xy)
    bpts, perms, loop_ints = compute_periods_and_monodromy(P, M, bpts)
    Pi_A, Pi_B, tau = build_homology_and_tau(perms, loop_ints)
    R_int = check_phi7_rm_on_periods(Pi_A, Pi_B, tau)
    print("tau =\n", np.round(tau, 8))
    return Pi_A, Pi_B, tau, R_int

if __name__ == "__main__":
    # Curve 1: E: y^2 = x^3 + x + 1, T = (0, 1) (our exact curve from HIGHER_GENUS_RM_REPORT!)
    test_curve("E: y^2 = x^3 + x + 1, T=(0,1)", a2=0, a4=1, a6=1)
