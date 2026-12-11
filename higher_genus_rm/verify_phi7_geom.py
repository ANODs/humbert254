import sympy as sp
from sympy.polys.domains import QQ, GF
import time

t0 = time.time()
# Symbolic variables
p2, p3, p4h, p5, fp, a = sp.symbols('p2 p3 p4h p5 fp a')
Z1, Z2, Z3, W1, W2, W3 = sp.symbols('Z1 Z2 Z3 W1 W2 W3')
p4 = p2 * p4h

# Universal quartic Q_{E,T}
def Q_poly(z1, z2, z3):
    return (
        - p2**2 * z1**3 * z3
        + p2**4 * z1**2 * z3**2
        - 2 * p2 * p4 * z1 * z3**3
        + p5 * z3**4
        - p3 * z1**2 * z2**2
        - p4h * z1 * z2**3
        + p3**2 * z2**4
        + 2 * p2**2 * p3 * z1 * z2**2 * z3
        - 2 * p3**2 * z1 * z2 * z3**2
        - 2 * p2 * p4 * z2**3 * z3
        - p3 * p4h * z2**2 * z3**2
        + (-p2**2 * p3**2 + 2 * p2 * p4 * fp) * z2 * z3**3
    )

# Candidate bidegree (2, 1) correspondence polynomial F_tilde(Z; W)
def F_tilde(z1, z2, z3, w1, w2, w3):
    return (
        p2**2 * p3 * (a * z1**2 * w3 + (a**2 + a - 1) * z1 * z3 * w1)
        + p3**2 * (a**2 * z1 * z2 * w2 + (a**2 - 1) * z2**2 * w1)
        + p2**2 * p4h * (-a * z2 * z3 * w1 + (a**2 - 1) * z1 * z3 * w2 - z1 * z2 * w3)
        + p5 * (-z3**2 * w2 + (a - 1) * z2 * z3 * w3)
    )

# Step 1: Check identity a1*Z1*L1 + a2*Z2*L2 + a3*Z3*L3 == 0 mod (a^3 + a^2 - 2*a - 1)
a1 = a
a2_r = a**2 - 2
a3_r = -a**2 - a + 1
F_zw = sp.expand(F_tilde(Z1, Z2, Z3, W1, W2, W3))
L1 = sp.diff(F_zw, W1)
L2 = sp.diff(F_zw, W2)
L3 = sp.diff(F_zw, W3)

def mod_alpha(expr):
    poly = sp.Poly(sp.expand(expr), a)
    _, rem = sp.div(poly, sp.Poly(a**3 + a**2 - 2*a - 1, a))
    return sp.expand(rem.as_expr())

id_check = mod_alpha(a1*Z1*L1 + a2_r*Z2*L2 + a3_r*Z3*L3)
print("[1] a1*Z1*L1 + a2*Z2*L2 + a3*Z3*L3 mod minpoly(a) =", id_check)
assert id_check == 0

# Step 2: Check on a concrete curve mod p=1009 whether {F(Z;W)=0, F(W;Z)=0} implies Q(W)=0 whenever Q(Z)=0!
# Wait: EVEN BETTER! For ANY Z in Q(F_p), solve L(Z; W) = 0 and C(Z; W) = F(W; Z) = 0 for the 2 points W', W'',
# and check:
#   (a) Q(W') == 0 and Q(W'') == 0!
#   (b) Wait: DOES Q(W) = 0 FOLLOW FROM Q(Z) = 0, F(Z;W) = 0, F(W;Z) = 0 WITHOUT USING p5 = p4*p2^3 - p3^3,
#       OR DOES IT NEED THE WEIERSTRASS RELATIONS AMONG (p2, p3, p4h, p5, fp)?!
# Let's check! Remember:
#   p2 = 2*yT
#   p3 = 4*a2*yT^2 - fp^2
#   p4h = 2*(fp*p3 - 8*yT^4) = 2*fp*p3 - p2^4
#   p5 = p4*p2^3 - p3^3 = p2^4*p4h - p3^3
# NOTICE THAT p4h and p5 are determined by (p2, p3, fp) via:
#   p2^4 + p4h = 2 * fp * p3  =>  2*fp*p3 = p4h + p2^4!
#   p5 = p2^4 * p4h - p3^3!
# Let's check BOTH with independent (p2, p3, p4h, p5, fp) AND with the two elliptic curve identities!

p = 1009
# Pick random a2v, a4v -> compute exact p2, p3, p4h, p5, fp mod p
a2v, a4v = 3, 7
fpv = a4v
p2v = 2
p3v = (4*a2v - a4v**2) % p
p4hv = (2*(4*a2v*a4v - a4v**3 - 8)) % p
p5v = (16*p4hv - p3v**3) % p
# Check relations:
assert (2*fpv*p3v - p4hv - p2v**4) % p == 0
assert (p5v - (p2v**4 * p4hv - p3v**3)) % p == 0

zeta = next(z for z in range(2, p) if pow(z, 7, p) == 1)
av = (zeta + pow(zeta, -1, p)) % p

subs_num = {p2: p2v, p3: p3v, p4h: p4hv, p5: p5v, fp: fpv, a: av}
Q_num = sp.Poly(sp.expand(Q_poly(Z1, Z2, Z3).subs(subs_num)), Z1, Z2, Z3, modulus=p)
F_num_ZW = sp.Poly(sp.expand(F_tilde(Z1, Z2, Z3, W1, W2, W3).subs(subs_num)), Z1, Z2, Z3, W1, W2, W3, modulus=p)
F_num_WZ = sp.Poly(sp.expand(F_tilde(W1, W2, W3, Z1, Z2, Z3).subs(subs_num)), Z1, Z2, Z3, W1, W2, W3, modulus=p)

# Pick a random point Z on Q_num (set Z3=1, Z2=10, solve Q(Z1, 10, 1)=0 or find F_p points on Q_num)
pts_Q = []
for z2v in range(1, p):
    # Q(Z1, z2v, 1) is cubic in Z1!
    q1 = sp.Poly(Q_num.as_expr().subs({Z2: z2v, Z3: 1}), Z1, modulus=p)
    roots = q1.ground_roots()
    for r in roots:
        pts_Q.append((int(r) % p, z2v, 1))
    if len(pts_Q) >= 30:
        break

print(f"[2] Found {len(pts_Q)} F_{p}-points on Q_{{E,T}} (a2={a2v}, a4={a4v}). Testing L_Z cap C_Z...")
t_var = sp.Symbol('t')
ok_count = 0
for P in pts_Q:
    # Line L_P(W) = L1*W1 + L2*W2 + L3*W3 = 0
    l1 = int(sp.expand(L1.subs(subs_num)).subs({Z1: P[0], Z2: P[1], Z3: P[2]})) % p
    l2 = int(sp.expand(L2.subs(subs_num)).subs({Z1: P[0], Z2: P[1], Z3: P[2]})) % p
    l3 = int(sp.expand(L3.subs(subs_num)).subs({Z1: P[0], Z2: P[1], Z3: P[2]})) % p
    if l3 == 0:
        continue
    # Parametrize line: W1 = t, W2 = 1, W3 = -(l1*t + l2)/l3
    inv_l3 = pow(l3, -1, p)
    w1_t = t_var
    w2_t = sp.Integer(1)
    w3_t = -((l1 * inv_l3) % p) * t_var - ((l2 * inv_l3) % p)
    # Plug into conic C_P(W) = F(W; P) = 0 -> quadratic in t!
    c_poly = sp.Poly(sp.expand(F_num_WZ.as_expr().subs({Z1: P[0], Z2: P[1], Z3: P[2], W1: w1_t, W2: w2_t, W3: w3_t})), t_var, modulus=p)
    # Plug into quartic Q(W) = 0 -> quartic in t!
    q_line = sp.Poly(sp.expand(Q_num.as_expr().subs({Z1: w1_t, Z2: w2_t, Z3: w3_t})), t_var, modulus=p)
    # Check if c_poly DIVIDES q_line EXACTLY!
    quot, rem = sp.div(q_line, c_poly)
    assert rem == 0, f"FAILED at P={P}: rem={rem}"
    ok_count += 1

print(f"*** SUCCESS!! On ALL {ok_count}/{ok_count} points P on Q(F_{p}), the quadratic C_P(W)|_{{L_P}} DIVIDES Q(W)|_{{L_P}} EXACTLY!! ***")
print(f"    (Meaning BOTH intersection points W', W'' of L_P cap C_P AUTOMATICALLY lie on Q_{{E,T}}!) ({time.time()-t0:.2f}s)")
