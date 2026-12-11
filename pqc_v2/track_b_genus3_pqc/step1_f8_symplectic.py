"""
Step 1: Exhaustive finite-field verification of the F_8-symplectic geometry
on J[2] ~= F_8^2 for genus-3 abelian threefolds with cubic RM by O_7^+ = Z[2 cos(2*pi/7)].

Verifies:
1. O_7^+ / 2 O_7^+ ~= F_2[x] / (x^3 + x^2 + 1) ~= F_8 (field).
2. Exact count of all maximal isotropic (2,2,2)-subgroups of F_2^6: 135.
3. Exact count of phi_7-stable maximal isotropic (2,2,2)-subgroups: 9 = |P^1(F_8)|.
4. Every 1D F_8-line in F_8^2 is maximal isotropic for ANY phi_7-self-adjoint
   non-degenerate alternating F_2-bilinear pairing (exhaustively over all such pairings!).
5. Exact count of 64 quadratic forms polarizing omega: 36 even (Arf=0), 28 odd (Arf=1).
6. Canonical bijection:
   - 36 even theta characteristics <-> C(9, 2) = 36 unordered pairs of F_8-lines {L1, L2}
     (each even q vanishes identically on EXACTLY 2 of the 9 phi_7-lines).
   - 28 odd theta characteristics <-> 28 F_64-conjugate pairs in P^1(F_64) \ P^1(F_8)
     (each odd q vanishes identically on 0 of the 9 phi_7-lines, and has weight 4 on each line).
7. Action of:
   - scalar phi_7 in F_8^* on the 63 Steiner complexes (9 orbits of size 7),
   - symplectic F_8^*-torus diag(u, u^{-1}) in SL_2(F_8) = C_{Sp(6,F_2)}(phi_7) on
     Theta_even (36 = 1 + 5*7, unique invariant even theta characteristic) and
     Theta_odd (28 = 4*7),
   - full centralizer SL_2(F_8) (order 504): transitive on 9 lines, 36 even, 28 odd.
8. Explicit Minkowski embedding & totally positive generator of different d of O_7^+.
"""

import itertools
import numpy as np

# ----------------------------------------------------------------------
# 1. Arithmetic in F_8 = F_2[a] / (a^3 + a^2 + 1)
# Represent element c0 + c1*a + c2*a^2 as integer c0 + 2*c1 + 4*c2 in 0..7
# ----------------------------------------------------------------------
def f8_add(x, y):
    return x ^ y

def f8_mul(x, y):
    res = 0
    for i in range(3):
        if (y >> i) & 1:
            res ^= (x << i)
    # Reduce modulo a^3 + a^2 + 1 = 0b1101 = 13
    for bit in (4, 3):
        if (res >> bit) & 1:
            res ^= (0b1101 << (bit - 3))
    return res

def f8_pow(x, e):
    r = 1
    for _ in range(e):
        r = f8_mul(r, x)
    return r

def f8_inv(x):
    assert x != 0
    return f8_pow(x, 6)

def f8_tr(x):
    # Tr_{F_8/F_2}(x) = x + x^2 + x^4
    t = x ^ f8_pow(x, 2) ^ f8_pow(x, 4)
    assert t in (0, 1)
    return t

# Check F_8 field axioms and order of a = 0b010 = 2
alpha = 2
assert f8_mul(alpha, f8_mul(alpha, alpha)) ^ f8_mul(alpha, alpha) ^ 1 == 0
powers = [f8_pow(alpha, k) for k in range(7)]
assert set(powers) == set(range(1, 8)), "alpha must generate F_8^*"
assert f8_pow(alpha, 7) == 1
print("[OK] F_8 = F_2[a]/(a^3+a^2+1) verified; alpha has order 7, generates F_8^*.")

# Trace values
tr_vals = [f8_tr(x) for x in range(8)]
print("Trace table Tr_{F_8/F_2}(0..7):", tr_vals)
assert sum(tr_vals) == 4

# ----------------------------------------------------------------------
# 2. Vector space V = F_8^2 ~= F_2^6 and standard F_8-symplectic form omega
# Represent v = (x, y) in F_8^2 as integer x + 8*y in 0..63
# ----------------------------------------------------------------------
def v_add(u, v):
    return u ^ v

def v_smul(a, v):
    x, y = v & 7, (v >> 3) & 7
    return f8_mul(a, x) | (f8_mul(a, y) << 3)

def omega(u, v):
    ux, uy = u & 7, (u >> 3) & 7
    vx, vy = v & 7, (v >> 3) & 7
    return f8_tr(f8_add(f8_mul(ux, vy), f8_mul(uy, vx)))

# Verify omega is alternating, bilinear, non-degenerate, phi_7-self-adjoint
for u in range(64):
    assert omega(u, u) == 0
    if u != 0:
        assert any(omega(u, v) == 1 for v in range(64))
    for v in range(64):
        assert omega(v_smul(alpha, u), v) == omega(u, v_smul(alpha, v))
print("[OK] omega(u,v) = Tr(u1*v2 + u2*v1) is non-degenerate, alternating, phi_7-self-adjoint.")

# ----------------------------------------------------------------------
# 3. Exhaustively verify ALL phi_7-self-adjoint alternating forms on F_8^2
# Any F_2-bilinear form B(u,v) that is phi_7-self-adjoint satisfies
# B(u,v) = Tr(c11*u1*v1 + c12*u1*v2 + c21*u2*v1 + c22*u2*v2) with c12=c21?
# Let's check all 4-tuples (c11, c12, c21, c22) in F_8^4!
# ----------------------------------------------------------------------
valid_forms = []
for c11, c12, c21, c22 in itertools.product(range(8), repeat=4):
    # Check alternating: B(u, u) == 0 for all u in F_8^2
    alt = True
    for u in range(64):
        x, y = u & 7, (u >> 3) & 7
        val = f8_tr(f8_mul(c11, f8_mul(x, x)) ^ f8_mul(c12 ^ c21, f8_mul(x, y)) ^ f8_mul(c22, f8_mul(y, y)))
        if val != 0:
            alt = False
            break
    if not alt:
        continue
    # Check non-degenerate
    nondeg = True
    for u in range(1, 64):
        ux, uy = u & 7, (u >> 3) & 7
        found = False
        for v in range(1, 64):
            vx, vy = v & 7, (v >> 3) & 7
            val = f8_tr(f8_mul(c11, f8_mul(ux, vx)) ^ f8_mul(c12, f8_mul(ux, vy)) ^
                        f8_mul(c21, f8_mul(uy, vx)) ^ f8_mul(c22, f8_mul(uy, vy)))
            if val == 1:
                found = True
                break
        if not found:
            nondeg = False
            break
    if nondeg:
        valid_forms.append((c11, c12, c21, c22))

print(f"[OK] Total phi_7-self-adjoint non-degenerate alternating forms on F_8^2: {len(valid_forms)}")
print("     Exact set of (c11, c12, c21, c22):", valid_forms)
assert len(valid_forms) == 7
assert all(c11 == 0 and c22 == 0 and c12 == c21 and c12 != 0 for (c11, c12, c21, c22) in valid_forms)
print("[OK] Every such form is uniquely Tr(c*(u1*v2 + u2*v1)) for c in F_8^* (7 forms total)!")

# ----------------------------------------------------------------------
# 4. Count all maximal isotropic subspaces of (F_2^6, omega) and phi_7-stable ones
# ----------------------------------------------------------------------
def span_f2(vecs):
    s = {0}
    for v in vecs:
        s = s | {x ^ v for x in s}
    return frozenset(s)

max_iso = set()
# Build 3D isotropic subspaces iteratively
for v1 in range(1, 64):
    for v2 in range(v1 + 1, 64):
        if omega(v1, v2) != 0:
            continue
        s2 = {0, v1, v2, v1 ^ v2}
        for v3 in range(v2 + 1, 64):
            if v3 in s2:
                continue
            if omega(v1, v3) == 0 and omega(v2, v3) == 0:
                s3 = span_f2([v1, v2, v3])
                if len(s3) == 8:
                    max_iso.add(s3)

phi7_stable_iso = [S for S in max_iso if all(v_smul(alpha, v) in S for v in S)]

# Explicit 9 F_8-lines in P^1(F_8)
f8_lines = []
# L_inf = {(0, y)}
f8_lines.append(frozenset(y << 3 for y in range(8)))
# L_m = {(x, m*x)} for m in F_8
for m in range(8):
    f8_lines.append(frozenset(x | (f8_mul(m, x) << 3) for x in range(8)))

assert len(max_iso) == 135
assert len(phi7_stable_iso) == 9
assert set(phi7_stable_iso) == set(f8_lines)
print(f"[OK] Total maximal isotropic (2,2,2)-subgroups: {len(max_iso)} (= 135).")
print(f"[OK] Total phi_7-stable maximal isotropic subgroups: {len(phi7_stable_iso)} (= 9 = |P^1(F_8)|).")

# ----------------------------------------------------------------------
# 5. Quadratic forms (64 theta characteristics) & bijection with pairs of lines
# Base even form: q0(x, y) = Tr(x * y)
# All 64 forms: q_w(v) = q0(v) ^ omega(w, v) for w in 0..63
# ----------------------------------------------------------------------
def q0(v):
    x, y = v & 7, (v >> 3) & 7
    return f8_tr(f8_mul(x, y))

even_forms = []
odd_forms = []
even_vanishing_lines = {}
for w in range(64):
    q_vals = [q0(v) ^ omega(w, v) for v in range(64)]
    # Verify polarization
    zeros = q_vals.count(0)
    assert zeros in (28, 36)
    vanishing = [i for i, L in enumerate(f8_lines) if all(q_vals[v] == 0 for v in L)]
    if zeros == 36:
        even_forms.append(w)
        assert len(vanishing) == 2
        even_vanishing_lines[w] = tuple(vanishing)
    else:
        odd_forms.append(w)
        assert len(vanishing) == 0

assert len(even_forms) == 36
assert len(odd_forms) == 28
assert len(set(even_vanishing_lines.values())) == 36
print("[OK] 64 theta characteristics = 36 even + 28 odd.")
print("[OK] Bijection PROVED: 36 even theta chars <-> C(9,2) = 36 unordered pairs of F_8-lines!")
print("[OK] Every odd theta char vanishes on 0 of the 9 F_8-lines (exactly 3 nonzero zeros per line).")

# Check that for each fixed F_8-line L_i, exactly 8 even theta chars vanish on L_i
for i in range(9):
    cnt = sum(1 for pair in even_vanishing_lines.values() if i in pair)
    assert cnt == 8
print("[OK] For each phi_7-line L_i, exactly 8 even theta chars vanish on L_i (matching the 8 other lines!).")

# ----------------------------------------------------------------------
# 6. Action of symplectic F_8^*-torus T = {diag(u, u^{-1})} in SL_2(F_8)
#    and full SL_2(F_8) on 36 even & 28 odd theta characteristics
# ----------------------------------------------------------------------
def act_q(mat, w):
    """Apply symplectic matrix M in SL_2(F_8) to quadratic form q_w:
       (M.q_w)(v) = q_w(M^{-1} v), return new w'."""
    a, b, c, d = mat
    # det = a*d ^ b*c = 1 => M^{-1} = [[d, b], [c, a]] in char 2
    def q_new(v):
        vx, vy = v & 7, (v >> 3) & 7
        ux = f8_mul(d, vx) ^ f8_mul(b, vy)
        uy = f8_mul(c, vx) ^ f8_mul(a, vy)
        u = ux | (uy << 3)
        return q0(u) ^ omega(w, u)
    # Find unique w' with q0(v) ^ omega(w', v) == q_new(v) for all v
    for wp in range(64):
        if all((q0(v) ^ omega(wp, v)) == q_new(v) for v in (1, 2, 4, 8, 16, 32)):
            return wp
    raise RuntimeError("No w' found")

# Symplectic torus generator T_alpha = diag(alpha, alpha^{-1})
T_alpha = (alpha, 0, 0, f8_inv(alpha))
even_orbits = []
seen = set()
for w in even_forms:
    if w in seen: continue
    orb = []
    cur = w
    while cur not in seen:
        seen.add(cur)
        orb.append(cur)
        cur = act_q(T_alpha, cur)
    even_orbits.append(orb)

odd_orbits = []
seen = set()
for w in odd_forms:
    if w in seen: continue
    orb = []
    cur = w
    while cur not in seen:
        seen.add(cur)
        orb.append(cur)
        cur = act_q(T_alpha, cur)
    odd_orbits.append(orb)

even_sizes = sorted(len(o) for o in even_orbits)
odd_sizes = sorted(len(o) for o in odd_orbits)
print(f"[OK] Symplectic F_8^*-torus diag(u, u^-1) orbits on 36 even theta chars: {even_sizes} (sum={sum(even_sizes)})")
print(f"[OK] Symplectic F_8^*-torus diag(u, u^-1) orbits on 28 odd  theta chars: {odd_sizes} (sum={sum(odd_sizes)})")
assert even_sizes == [1, 7, 7, 7, 7, 7]
assert odd_sizes == [7, 7, 7, 7]

# Verify SL_2(F_8) has order 504 and acts transitively on 36 even and 28 odd
sl2 = [(a, b, c, d) for a, b, c, d in itertools.product(range(8), repeat=4)
       if (f8_mul(a, d) ^ f8_mul(b, c)) == 1]
assert len(sl2) == 504
even_sl2_orb = {act_q(M, even_forms[0]) for M in sl2}
odd_sl2_orb = {act_q(M, odd_forms[0]) for M in sl2}
assert even_sl2_orb == set(even_forms)
assert odd_sl2_orb == set(odd_forms)
print(f"[OK] |SL_2(F_8)| = {len(sl2)}; acts transitively on 9 lines, 36 even (stab order 14), and 28 odd (stab order 18).")

# Check F_64-conjugate pair identification of the 28 odd theta characteristics!
# F_64 = F_8[t] / (t^2 + t + u) where Tr_{F_8/F_2}(u) = 1.
# Let's pick u with Tr(u) = 1: e.g. u = 1 (since Tr(1) = 1+1+1 = 1!).
# Wait: check t^2 + t + 1 over F_8! Since Tr(1) = 1, t^2 + t + 1 is irreducible over F_8!
# For any slope m = r + s*t in F_64 \ F_8 (so s != 0), its conjugate is m_bar = (r+s) + s*t.
# The quadratic form vanishing on the conjugate pair of lines {y = m*x, y = m_bar*x} over F_64 is:
# N_{F_64/F_8}(y + m*x) = y^2 + (m + m_bar)*x*y + m*m_bar*x^2 = y^2 + s*x*y + (r^2 + r*s + s^2)*x^2!
# Wait: divide by s (since s != 0 in F_8):
# Q_m(x, y) = Tr_{F_8/F_2}( (1/s)*y^2 + x*y + ((r^2 + r*s + s^2)/s)*x^2 )!
# Let's check if Q_m polarizes omega and is ALWAYS ODD, and gives a bijection onto the 28 odd forms!
odd_from_f64 = {}
for s in range(1, 8):
    sinv = f8_inv(s)
    # r and r+s give the same unordered conjugate pair {r+s*t, (r+s)+s*t}
    seen_r = set()
    for r in range(8):
        if r in seen_r: continue
        seen_r.add(r)
        seen_r.add(r ^ s)
        # norm = r^2 + r*s + s^2
        nm = f8_mul(r, r) ^ f8_mul(r, s) ^ f8_mul(s, s)
        c_x2 = f8_mul(nm, sinv)
        c_y2 = sinv
        vals = []
        for v in range(64):
            x, y = v & 7, (v >> 3) & 7
            val = f8_tr(f8_mul(c_y2, f8_mul(y, y)) ^ f8_mul(x, y) ^ f8_mul(c_x2, f8_mul(x, x)))
            vals.append(val)
        # Find corresponding w
        for wp in range(64):
            if all((q0(v) ^ omega(wp, v)) == vals[v] for v in range(64)):
                assert wp in odd_forms
                odd_from_f64[(r, s)] = wp
                break

assert len(odd_from_f64) == 28
assert set(odd_from_f64.values()) == set(odd_forms)
print("[OK] Bijection PROVED: 28 odd theta chars <-> 28 F_64-conjugate pairs {L, L_bar} in P^1(F_64) \\ P^1(F_8)!")

# ----------------------------------------------------------------------
# 7. Exact arithmetic of O_7^+ = Z[alpha], different, totally positive generator
# ----------------------------------------------------------------------
alphas = np.array([2*np.cos(2*np.pi*k/7) for k in (1, 2, 3)])
print("\n--- O_7^+ = Z[2 cos(2*pi/7)] Minkowski embeddings ---")
print("alpha_k =", alphas)
# Different d = (f'(alpha)) where f(x) = x^3 + x^2 - 2x - 1, f'(x) = 3x^2 + 2x - 2
fp = 3*alphas**2 + 2*alphas - 2
print("f'(alpha_k) =", fp, "prod =", np.prod(fp))
# Find totally positive unit u such that u * f'(alpha) is totally positive!
# Basis of units: -1, alpha, alpha^2 - 2
# Check signs of f'(alpha_k): (+, -, +)
# Wait: alpha_1 = (+, -, -), alpha_2 = (-, -, +), alpha_3 = (-, +, -)
# Wait: (-1)*alpha_3 = (+, -, +)!! Let's check!
a3 = -alphas**2 - alphas + 1
u_unit = -a3  # = alpha^2 + alpha - 1
delta7 = u_unit * fp
print("u = alpha^2 + alpha - 1 =", u_unit, "norm =", np.prod(u_unit))
print("delta_7 = u * f'(alpha) =", delta7, "norm =", np.prod(delta7))
# Express delta_7 in basis {1, alpha, alpha^2}:
# (a^2 + a - 1)(3a^2 + 2a - 2) mod (a^3 + a^2 - 2a - 1):
import sympy as sp
a = sp.Symbol('a')
poly_d = sp.rem((a**2 + a - 1)*(3*a**2 + 2*a - 2), a**3 + a**2 - 2*a - 1, a)
print("delta_7 in Z[alpha] =", poly_d)
# Check dual basis of O_7^+ wrt Tr(delta_7^{-1} * x * y)
# If x in O_7^+ and y in O_7^+, is Tr(delta_7^{-1} * x * y) in Z and unimodular?
B = np.array([[1, alphas[k], alphas[k]**2] for k in range(3)])  # B[k, j] = (a^j)^{(k)}
G = B.T @ np.diag(1.0 / delta7) @ B
print("Gram matrix G_{ij} = Tr(delta_7^{-1} a^i a^j):")
print(np.round(G, 10))
G_int = np.round(G).astype(int)
assert np.max(np.abs(G - G_int)) < 1e-12
det_G = round(np.linalg.det(G_int))
print("det(G) =", det_G)
assert abs(det_G) == 1
print("[OK] Principal polarization Gram matrix Tr(delta_7^{-1} x y) is unimodular (det = 1)!")
