#!/usr/bin/env python3
"""
Exact symbolic derivation of the (2,2)-isogeny Kummer point pushforward
  Phi_t : K_{a,b} -> K_{a',b'}
on the Humbert surface H_5 in Cassels-Flynn coordinates (k1, k2, k3, k4).
"""
import random
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ, GF

u1, v1, u2, v2, u3, v3 = sp.symbols('u1 v1 u2 v2 u3 v3')
k1, k2, k3, k4 = sp.symbols('k1 k2 k3 k4')
a, b, t, s = sp.symbols('a b t s')

# 1. Build universal Cassels-Flynn Richelot (2,2)-isogeny (kt1, kt2, kt3, kt4)
delta_det = sp.expand(sp.Matrix([[v1, u1, 1], [v2, u2, 1], [v3, u3, 1]]).det())
delta = -delta_det

l1 = (u3*v2 - u2*v3)*k1 + (v2 - v3)*k2 + (u2 - u3)*k3
l2 = (u1*v3 - u3*v1)*k1 + (v3 - v1)*k2 + (u3 - u1)*k3
l3 = (u2*v1 - u1*v2)*k1 + (v1 - v2)*k2 + (u1 - u2)*k3

w1 = -u2*u3*v1 - v1**2 - v1*v2 - v1*v3 - v2*v3
w2 = -u3*u1*v2 - v2**2 - v2*v3 - v2*v1 - v3*v1
w3 = -u1*u2*v3 - v3**2 - v3*v1 - v3*v2 - v1*v2

l0 = delta*k4 + w1*l1 + w2*l2 + w3*l3

R1 = sp.expand((v2 - v3)**2 + (u2 - u3)*(u2*v3 - u3*v2))
R2 = sp.expand((v3 - v1)**2 + (u3 - u1)*(u3*v1 - u1*v3))
R3 = sp.expand((v1 - v2)**2 + (u1 - u2)*(u1*v2 - u2*v1))

q1 = l0*l1 + R1*l2*l3
q2 = l0*l2 + R2*l3*l1
q3 = l0*l3 + R3*l1*l2
q0 = l0**2 + R2*R3*l1**2 + R3*R1*l2**2 + R1*R2*l3**2

kt1 = sp.expand(q1 + q2 + q3)
kt2 = sp.expand(-(u1*q1 + u2*q2 + u3*q3))
kt3 = sp.expand(v1*q1 + v2*q2 + v3*q3)

d1 = -2*(v1 - v2)*(v1 - v3)*(u1*(v2 - v3) + u2*(v1 - v3) + u3*(v2 - v1))
d2 = -2*(v2 - v3)*(v2 - v1)*(u2*(v3 - v1) + u3*(v2 - v1) + u1*(v3 - v2))
d3 = -2*(v3 - v1)*(v3 - v2)*(u3*(v1 - v2) + u1*(v3 - v2) + u2*(v1 - v3))
kt4_q, kt4_rem = sp.div(sp.expand(d1*q1 + d2*q2 + d3*q3), delta_det, u1)
assert kt4_rem == 0
kt4 = sp.expand(-q0 + kt4_q)

# 2. Polarized elementary symmetric invariants of {(u1,v1), (u2,v2), (u3,v3)}
gens = [
    ("e10", u1 + u2 + u3,                                 (1, 0), sp.Integer(-4)),
    ("e01", v1 + v2 + v3,                                 (0, 1), t),
    ("e20", u1*u2 + u2*u3 + u3*u1,                        (2, 0), -t),
    ("e11", u1*(v2+v3) + u2*(v3+v1) + u3*(v1+v2),         (1, 1), 10*a + s),
    ("e02", v1*v2 + v2*v3 + v3*v1,                        (0, 2), s + sp.Rational(1, 4)*t**2),
    ("e30", u1*u2*u3,                                     (3, 0), -s),
    ("e21", u1*u2*v3 + u2*u3*v1 + u3*u1*v2,               (2, 1), -(s + sp.Rational(1, 4)*t**2)),
    ("e12", u1*v2*v3 + u2*v3*v1 + u3*v1*v2,               (1, 2), -4*b),
    ("e03", v1*v2*v3,                                     (0, 3), 5*a**2 - 4*b),
]

def gen_monomials(du, dv):
    res = []
    bds = [g[2] for g in gens]
    def rec(idx, ru, rv, cur):
        if ru == 0 and rv == 0:
            res.append(tuple(cur + [0]*(9 - idx)))
            return
        if idx == 9:
            return
        bu, bv = bds[idx]
        max_k = min(ru // bu if bu else 99, rv // bv if bv else 99)
        for k in range(max_k + 1):
            rec(idx + 1, ru - k*bu, rv - k*bv, cur + [k])
    rec(0, du, dv, [])
    return res

# Precompute 300 random evaluation points mod prime P_MOD for fast basis reduction, then lift exact QQ!
# Better: solve directly over QQ using integer points in [-4..4] and DomainMatrix(QQ) (exact, zero lifting error!)
rng = random.Random(42)
PTS = []
for _ in range(300):
    pt = tuple(rng.randint(-5, 5) for _ in range(6))
    PTS.append(pt)

# Pre-evaluate the 9 generators at all 300 points as Python ints
def eval_gens_at(pt):
    uu1, vv1, uu2, vv2, uu3, vv3 = pt
    return [
        uu1 + uu2 + uu3,
        vv1 + vv2 + vv3,
        uu1*uu2 + uu2*uu3 + uu3*uu1,
        uu1*(vv2+vv3) + uu2*(vv3+vv1) + uu3*(vv1+vv2),
        vv1*vv2 + vv2*vv3 + vv3*vv1,
        uu1*uu2*uu3,
        uu1*uu2*vv3 + uu2*uu3*vv1 + uu3*uu1*vv2,
        uu1*vv2*vv3 + uu2*vv3*vv1 + uu3*vv1*vv2,
        vv1*vv2*vv3,
    ]

GEN_VALS = [eval_gens_at(pt) for pt in PTS]

# Cache independent basis monomials for each (du, dv)
BASIS_CACHE = {}

def get_basis(du, dv):
    if (du, dv) in BASIS_CACHE:
        return BASIS_CACHE[(du, dv)]
    mons = gen_monomials(du, dv)
    n = len(mons)
    # Use a prime mod to quickly find linearly independent subset of mons (removes syzygies!)
    P_MOD = 1000000007
    n_rows = min(len(PTS), n + 15)
    mat_mod = []
    for r in range(n_rows):
        gv = GEN_VALS[r]
        row = []
        for exps in mons:
            val = 1
            for gi, e in enumerate(exps):
                if e:
                    val = (val * pow(gv[gi], e, P_MOD)) % P_MOD
            row.append(GF(P_MOD)(val))
        mat_mod.append(row)
    dm = DomainMatrix(mat_mod, (n_rows, n), GF(P_MOD))
    _, pivs = dm.rref()
    indep_mons = [mons[i] for i in pivs]
    k = len(indep_mons)
    # Build exact k x k matrix over QQ for the independent monomials
    # Find k linearly independent rows mod P_MOD first
    sub_mat_T = []
    for c in pivs:
        sub_mat_T.append([mat_mod[r][c] for r in range(n_rows)])
    dmT = DomainMatrix(sub_mat_T, (k, n_rows), GF(P_MOD))
    _, row_pivs = dmT.rref()
    assert len(row_pivs) == k
    # Exact inverse over QQ!
    M_qq = []
    for r in row_pivs:
        gv = GEN_VALS[r]
        row = []
        for exps in indep_mons:
            val = 1
            for gi, e in enumerate(exps):
                if e:
                    val *= gv[gi] ** e
            row.append(QQ(val))
        M_qq.append(row)
    dm_qq = DomainMatrix(M_qq, (k, k), QQ)
    dm_inv = dm_qq.inv()
    # Also prebuild symbolic expressions of indep_mons in (u,v) and in (a,b,t,s)
    sym_uv = []
    sym_h5 = []
    for exps in indep_mons:
        e_uv = sp.Integer(1)
        e_h5 = sp.Integer(1)
        for gi, e in enumerate(exps):
            if e:
                e_uv *= gens[gi][1] ** e
                e_h5 *= gens[gi][3] ** e
        sym_uv.append(e_uv)
        sym_h5.append(e_h5)
    BASIS_CACHE[(du, dv)] = (indep_mons, row_pivs, dm_inv, sym_uv, sym_h5)
    return BASIS_CACHE[(du, dv)]

def to_h5_abts(poly_uv, verify=True):
    """Convert any S_3-invariant polynomial in (u1,v1,u2,v2,u3,v3) into exact polynomial in (a,b,t,s)."""
    P = sp.Poly(poly_uv, u1, v1, u2, v2, u3, v3)
    # Group terms by bidegree (du, dv)
    by_bideg = {}
    for (du1, dv1, du2, dv2, du3, dv3), c in P.terms():
        du = du1 + du2 + du3
        dv = dv1 + dv2 + dv3
        by_bideg.setdefault((du, dv), []).append(((du1, dv1, du2, dv2, du3, dv3), int(c)))
    total_h5 = sp.Integer(0)
    for (du, dv), terms in sorted(by_bideg.items()):
        indep_mons, row_pivs, dm_inv, sym_uv, sym_h5 = get_basis(du, dv)
        k = len(indep_mons)
        rhs = []
        for r in row_pivs:
            uu1, vv1, uu2, vv2, uu3, vv3 = PTS[r]
            val = 0
            for (du1, dv1, du2, dv2, du3, dv3), c in terms:
                val += c * (uu1**du1) * (vv1**dv1) * (uu2**du2) * (vv2**dv2) * (uu3**du3) * (vv3**dv3)
            rhs.append([QQ(val)])
        sol = dm_inv.matmul(DomainMatrix(rhs, (k, 1), QQ)).to_Matrix()
        # Symbolic verification in Q[u1,v1,u2,v2,u3,v3]!
        if verify:
            orig_piece = sum(c * u1**e[0] * v1**e[1] * u2**e[2] * v2**e[3] * u3**e[4] * v3**e[5] for e, c in terms)
            recon_uv = sum(sp.Rational(sol[i, 0].p, sol[i, 0].q) * sym_uv[i] for i in range(k) if sol[i, 0] != 0)
            diff = sp.expand(orig_piece - recon_uv)
            assert diff == 0, f"Verification failed for bideg ({du},{dv}): diff={diff}"
        for i in range(k):
            if sol[i, 0] != 0:
                total_h5 += sp.Rational(sol[i, 0].p, sol[i, 0].q) * sym_h5[i]
    return sp.expand(total_h5)

print("Converting all 4 Richelot Kummer forms (kt1, kt2, kt3, kt4) to exact (a, b, t, s)...")
mons = [k1**2, k1*k2, k1*k3, k1*k4, k2**2, k2*k3, k2*k4, k3**2, k3*k4, k4**2]
kt_abts = {}
# Cache already-converted exact polynomials to avoid duplicate work
cache_conv = {}
for name, expr in [("kt1", kt1), ("kt2", kt2), ("kt3", kt3), ("kt4", kt4)]:
    P = sp.Poly(expr, k1, k2, k3, k4)
    kt_abts[name] = {}
    for m in mons:
        mp = sp.Poly(m, k1, k2, k3, k4).monoms()[0]
        c = sp.expand(P.coeff_monomial(mp))
        if c == 0:
            kt_abts[name][m] = sp.Integer(0)
            continue
        if c in cache_conv:
            kt_abts[name][m] = cache_conv[c]
        elif -c in cache_conv:
            kt_abts[name][m] = -cache_conv[-c]
        else:
            res = to_h5_abts(c, verify=True)
            cache_conv[c] = res
            kt_abts[name][m] = res
    print(f"  Converted & symbolically verified {name}!")

# 3. Substitute s = s_num16 / D16 and reduce modulo R5(t; a, b)!
R5 = (t**5 - 40*a*t**3 - 160*(2*a**2 - b)*t**2
      - 80*(11*a**2 + 4*a*b - 12*b)*t
      - 128*(10*a**2 - 5*a*b + 4*b**2 - 8*b))
s_num16 = (t**4 - 2*t**3 - 40*a*t**2 + 4*t**2 + 192*b*t
           - 320*a**2*t + 40*a*t + 576*b - 640*a**2)
D16 = 16*(5*a - 4*b - 1)
s_expr = s_num16 / D16

def reduce_mod_R5(expr_abts):
    if expr_abts == 0:
        return sp.Integer(0)
    subbed = sp.together(expr_abts.subs(s, s_expr))
    num, den = sp.fraction(subbed)
    # Reduce num mod R5 in t over Q(a, b)
    num_p = sp.Poly(sp.expand(num), t, domain=sp.QQ[a, b])
    R5_p = sp.Poly(sp.expand(R5), t, domain=sp.QQ[a, b])
    rem_p = sp.rem(num_p, R5_p)
    rem_expr = sp.cancel(rem_p.as_expr() / den)
    return rem_expr

print("\nReducing modulo R5(t; a, b) and checking denominators...")
kt_abt = {}
for name in ["kt1", "kt2", "kt3", "kt4"]:
    kt_abt[name] = {}
    for m in mons:
        r = reduce_mod_R5(kt_abts[name][m])
        kt_abt[name][m] = r
        if r != 0:
            num, den = sp.fraction(sp.together(r))
            print(f"  {name}[{str(m):5s}]: den = {sp.factor(den)}, num_terms = {len(sp.Add.make_args(sp.expand(num)))}")

# Also check h_raw_6 / delta_det = [Z^6](H1*H2*H3) / delta_det in (a, b, t)!
Z = sp.Symbol('Z')
G = [Z**2 + u1*Z + v1, Z**2 + u2*Z + v2, Z**2 + u3*Z + v3]
def br(A, B): return sp.Poly(sp.expand(sp.diff(A, Z)*B - A*sp.diff(B, Z)), Z)
H = [br(G[1], G[2]), br(G[2], G[0]), br(G[0], G[1])]
Hprod = sp.Poly(sp.expand(H[0].as_expr()*H[1].as_expr()*H[2].as_expr()), Z)
print("\nChecking [Z^j](delta_det * H1*H2*H3) vs H5RichelotPQC.lean H0..H6!")
# Remember F_tilde(Z) = Hprod(Z) / delta_det = (delta_det * Hprod(Z)) / delta_det^2!
# Convert delta_det^2 and delta_det * Hprod_j into (a, b, t)!
delta2_abts = to_h5_abts(sp.expand(delta_det**2), verify=True)
delta2_abt = reduce_mod_R5(delta2_abts)
print("delta^2 mod R5:", sp.factor(delta2_abt))

for j in [6, 5, 4, 3, 2, 1, 0]:
    cj_uv = sp.expand(delta_det * Hprod.nth(j))
    cj_abts = to_h5_abts(cj_uv, verify=True)
    cj_abt = reduce_mod_R5(cj_abts)
    print(f"  [Z^{j}](delta_det * H1*H2*H3) mod R5: den={sp.factor(sp.fraction(sp.together(cj_abt))[1])}, zero={cj_abt == 0}")

# Check exact relation with H6_cod, H5_cod from H5RichelotPQC.lean!
H6_cod = (-9*a*t**4 + 9*t**4 + 8*b*t**3 + 8*a*t**3 - 16*t**3 - 144*b*t**2 + 360*a**2*t**2 - 216*a*t**2
          - 3680*a*b*t + 1728*b*t + 2880*a**3*t - 800*a**2*t - 128*a*t - 256*b**2 - 4608*a**2*b - 4864*a*b
          + 5120*b + 11520*a**3 - 6912*a**2)
H5_cod = (54*a*t**4 + 16*t**4 + 128*b*t**3 - 268*a*t**3 + 672*a*b*t**2 - 256*b*t**2 - 3000*a**2*t**2 + 64*a*t**2
          + 768*b**2*t + 6848*a*b*t + 3264*b*t - 17280*a**3*t + 240*a**2*t + 16384*b**2 - 27648*a**2*b + 10624*a*b
          + 13312*b - 17152*a**2)

c6_abt = reduce_mod_R5(to_h5_abts(sp.expand(delta_det * Hprod.nth(6)), verify=False))
c5_abt = reduce_mod_R5(to_h5_abts(sp.expand(delta_det * Hprod.nth(5)), verify=False))
print("c6_abt / H6_cod =", sp.factor(sp.cancel(c6_abt / H6_cod)))
print("c5_abt / H5_cod =", sp.factor(sp.cancel(c5_abt / H5_cod)))

# 4. Inspect common factors (e.g. factor of 5!) and save BOTH (a,b,t,s) and cleared (a,b,t) formulas!
print("\n=== Checking factor of 5 and exact cleared integer polynomials K_j = (16*(5a-4b-1)/5) * kt_j ===")
all_div5 = True
K_int = {}
for name in ["kt1", "kt2", "kt3", "kt4"]:
    K_int[name] = {}
    for m in mons:
        r = kt_abt[name][m]
        if r == 0:
            K_int[name][m] = sp.Integer(0)
            continue
        scaled = sp.expand(sp.cancel(r * 16 * (5*a - 4*b - 1)))
        # Check if integer polynomial and divisible by 5
        P_ab = sp.Poly(scaled, a, b, t)
        assert P_ab.domain == sp.ZZ, f"Not ZZ for {name}[{m}]: {P_ab.domain}"
        if not all(int(c) % 5 == 0 for c in P_ab.coeffs()):
            all_div5 = False
        K_int[name][m] = scaled

print("All 40 cleared coefficients divisible by 5?:", all_div5)
if all_div5:
    for name in K_int:
        for m in K_int[name]:
            K_int[name][m] = sp.expand(K_int[name][m] / 5)

# Also check D_pol = -16*(5a-4b-1)*delta^2 / 5
D_pol = sp.expand(sp.cancel(-delta2_abt * 16 * (5*a - 4*b - 1) / 5))
print("D_pol (should equal K_int['kt1'][k1*k4] up to sign!):")
print("  K_int['kt1'][k1*k4] == D_pol ?", sp.expand(K_int["kt1"][k1*k4] - D_pol) == 0)
print("  K_int['kt1'][k1*k4] == -D_pol ?", sp.expand(K_int["kt1"][k1*k4] + D_pol) == 0)
print("  D_pol =", D_pol)

# Print compactness of (a,b,t,s) formulas vs (a,b,t) formulas!
print("\n=== Comparing (a, b, t, s) vs (a, b, t) term counts ===")
for name in ["kt1", "kt2", "kt3", "kt4"]:
    for m in mons:
        e_s = kt_abts[name][m]
        e_t = K_int[name][m]
        if e_t != 0:
            ns = len(sp.Add.make_args(sp.expand(e_s)))
            nt = len(sp.Add.make_args(sp.expand(e_t)))
            print(f"  {name}[{str(m):5s}]: (a,b,t,s)={ns:3d} terms (deg_s={sp.Poly(e_s, s).degree()}), (a,b,t)={nt:3d} terms")

# Write out exact Python module phi_t_formulas.py!
out_path = "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v2/track_a_kummer_push/phi_t_formulas.py"
with open(out_path, "w") as f:
    f.write('"""Auto-generated exact closed-form formulas for Phi_t : K_{a,b} -> K_{a\',b\'} on H_5."""\n')
    f.write("import sympy as sp\n\n")
    f.write("a, b, t, s = sp.symbols('a b t s')\n")
    f.write("k1, k2, k3, k4 = sp.symbols('k1 k2 k3 k4')\n\n")
    f.write(f"D_POL = {repr(D_pol)}\n\n")
    f.write("K_INT_ABT = {\n")
    for name in ["kt1", "kt2", "kt3", "kt4"]:
        f.write(f"    {repr(name)}: {{\n")
        for m in mons:
            if K_int[name][m] != 0:
                f.write(f"        {repr(str(m))}: {repr(K_int[name][m])},\n")
        f.write("    },\n")
    f.write("}\n\n")
    f.write("KT_ABTS = {\n")
    for name in ["kt1", "kt2", "kt3", "kt4"]:
        f.write(f"    {repr(name)}: {{\n")
        for m in mons:
            if kt_abts[name][m] != 0:
                f.write(f"        {repr(str(m))}: {repr(kt_abts[name][m])},\n")
        f.write("    },\n")
    f.write("}\n")
print(f"\nSaved exact formulas to {out_path}")
