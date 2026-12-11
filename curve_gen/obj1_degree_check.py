import sympy as sp

a, b, Z = sp.symbols('a b Z')
Fz = Z**6 - 4*Z**5 + 10*a*Z**3 - 4*b*Z + (5*a**2 - 4*b)

# Let's check the degree of the map (a, b) -> (j1, j2, j3) over a prime p!
# Using exact Clebsch invariants A, B, C, D:
A = sp.Rational(5, 3) * (3*a**2 - 8*b)
B = sp.Rational(2, 9) * (147*a**4 - 184*a**2*b + 112*b**2)
C = -sp.Rational(2, 81) * (3969*a**6 + 14400*a**5 - 15048*a**4*b - 23040*a**3*b + 8528*a**2*b**2 + 576*a*b**3 + 9216*a*b**2 + 1024*b**3)
G = 27*a**5 - 25*a**4 - 45*a**3*b + 40*a**2*b + 20*a*b**2 - b**3 - 16*b**2
D = 12800000 * G**2

# Evaluate at (a0, b0) = (2, 3) and solve for all (a, b) with the same (j1, j2, j3) mod p = 1009!
p = 1009
a0, b0 = 2, 3
def ev(expr, av, bv):
    num, den = sp.fraction(sp.together(expr))
    return (int(num.subs({a: av, b: bv})) * pow(int(den.subs({a: av, b: bv})), -1, p)) % p

A0, B0, C0, D0 = ev(A, a0, b0), ev(B, a0, b0), ev(C, a0, b0), ev(D, a0, b0)
# Same absolute invariants <=> A^2/B == A0^2/B0, A^3/C == A0^3/C0, A^5/D == A0^5/D0!
# Wait: look at A and B! A = 5/3*(3a^2 - 8b), B = 2/9*(147a^4 - 184a^2 b + 112 b^2)!
# BOTH A and B are homogeneous in (a^2, b)!!
# Let t = b / a^2! Then A^2 / B is a function ONLY of t = b / a^2!!
t = sp.Symbol('t')
A_t = A.subs(b, t*a**2) / a**2
B_t = B.subs(b, t*a**2) / a**4
ratio_AB = sp.simplify(A_t**2 / B_t)
print("A^2 / B as function of t = b/a^2:", sp.factor(ratio_AB))

# WHOA!! A^2 / B is degree 2 in t = b/a^2!
# Now let's substitute b = t * a^2 into C and D!
C_at = sp.collect(sp.expand(C.subs(b, t*a**2)), a)
G_at = sp.collect(sp.expand(G.subs(b, t*a**2)), a)
print("C(a, t*a^2) =", C_at)
print("G(a, t*a^2) =", G_at)

# Look at C / a^6 and G / a^5!
# In C(a, t*a^2): terms are a^7 (576 t^3), a^6 (3969 - 15048 t + 8528 t^2 + 1024 t^3), a^5 (14400 - 23040 t + 9216 t^2)!!
# And in G(a, t*a^2): terms are a^6 (-t^3), a^5 (27 - 45 t + 20 t^2), a^4 (-25 + 40 t - 16 t^2)!!
# WAIT A SECOND! Look at the ratio of the coefficients of a^5 and a^4 in G, and a^6 and a^5 in C!!
c7 = sp.factor(sp.Poly(C_at, a).nth(7))
c6 = sp.factor(sp.Poly(C_at, a).nth(6))
c5 = sp.factor(sp.Poly(C_at, a).nth(5))
g6 = sp.factor(sp.Poly(G_at, a).nth(6))
g5 = sp.factor(sp.Poly(G_at, a).nth(5))
g4 = sp.factor(sp.Poly(G_at, a).nth(4))
print("\nFactored coefficients in a:")
print("  C_7 =", c7)
print("  C_6 =", c6)
print("  C_5 =", c5)
print("  G_6 =", g6)
print("  G_5 =", g5)
print("  G_4 =", g4)

# Now let's check how many (a, b) in F_p^2 have the SAME (A^2/B, A^3/C, A^5/D) as (a0, b0) = (2, 3)!
r1 = (A0*A0 * pow(B0, -1, p)) % p
r2 = (pow(A0, 3, p) * pow(C0, -1, p)) % p
r3 = (pow(A0, 5, p) * pow(D0, -1, p)) % p

# First solve ratio_AB(t) == r1 mod p!
num_r, den_r = sp.fraction(sp.together(ratio_AB))
poly_t = sp.Poly(sp.expand(num_r - r1 * den_r), t, modulus=p)
t_roots = [x for x in range(p) if poly_t.eval(x) % p == 0]
print(f"\nOver F_{p}, for (a0,b0)=({a0},{b0}), t = b/a^2 roots of A^2/B == r1: {t_roots}")

matches = []
for tv in t_roots:
    # Solve A(a, tv*a^2)^3 / C(a, tv*a^2) == r2 mod p!
    # A(a, tv*a^2) = a^2 * A_t(tv), so A^3 = a^6 * A_t(tv)^3
    # C(a, tv*a^2) = a^5 * (C_7(tv)*a^2 + C_6(tv)*a + C_5(tv))
    # So A^3/C == r2 <=> a * A_t(tv)^3 == r2 * (C_7(tv)*a^2 + C_6(tv)*a + C_5(tv))! (quadratic in a!)
    At_v = (int(sp.fraction(sp.together(A_t))[0].subs(t, tv)) * pow(int(sp.fraction(sp.together(A_t))[1].subs(t, tv)), -1, p)) % p
    c7v = ev(c7.subs(t, tv), 1, 1)
    c6v = ev(c6.subs(t, tv), 1, 1)
    c5v = ev(c5.subs(t, tv), 1, 1)
    for av in range(1, p):
        lhs = (av * pow(At_v, 3, p)) % p
        rhs = (r2 * (c7v * av * av + c6v * av + c5v)) % p
        if lhs == rhs:
            bv = (tv * av * av) % p
            Dv = ev(D, av, bv)
            Av = ev(A, av, bv)
            if Dv != 0 and (pow(Av, 5, p) * pow(Dv, -1, p)) % p == r3:
                matches.append((av, bv))
print(f"Total (a, b) in F_{p}^2 giving the EXACT SAME genus-2 curve as ({a0},{b0}): {matches} (count = {len(matches)})")
