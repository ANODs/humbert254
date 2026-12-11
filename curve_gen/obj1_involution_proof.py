import sympy as sp

a, b, t = sp.symbols('a b t')
A = sp.Rational(5, 3) * (3*a**2 - 8*b)
B = sp.Rational(2, 9) * (147*a**4 - 184*a**2*b + 112*b**2)
C = -sp.Rational(2, 81) * (3969*a**6 + 14400*a**5 - 15048*a**4*b - 23040*a**3*b + 8528*a**2*b**2 + 576*a*b**3 + 9216*a*b**2 + 1024*b**3)
G = 27*a**5 - 25*a**4 - 45*a**3*b + 40*a**2*b + 20*a*b**2 - b**3 - 16*b**2
D = 12800000 * G**2

# Test the involution: (t, a) -> (t, (4t-5)^2 / (t^3 * a))
# In (a, b) with b = t*a^2:
a_inv = (4*b - 5*a**2)**2 * a**2 / b**3
b_inv = (4*b - 5*a**2)**4 * a**2 / b**5  # wait: t * a_inv^2 = (b/a^2) * (4b-5a^2)^4 * a^4 / b^6 = (4b-5a^2)^4 * a^2 / b^5!

for name, expr in [('A^2/B', A**2/B), ('A^3/C', A**3/C), ('A^5/D', A**5/D)]:
    diff = sp.simplify(expr.subs({a: a_inv, b: b_inv}) - expr)
    print(f"Involution preserves {name}? diff = {diff}")

# ALSO check the ratio A_inv / A and G_inv / G!
print("A(inv)/A =", sp.factor(A.subs({a: a_inv, b: b_inv}) / A))
print("G(inv)/G =", sp.factor(G.subs({a: a_inv, b: b_inv}) / G))
print("D(inv)/D =", sp.factor(D.subs({a: a_inv, b: b_inv}) / D))

# WAIT A SECOND!! Check if there is ANOTHER involution (from the other root of A^2/B == r1 in t)!!
# Let's check how many (a, b) over F_1009 give the same (A^2/B, A^3/C, A^5/D) as (2, 3)!
p = 1009
def ev_p(expr, av, bv):
    num, den = sp.fraction(sp.together(expr))
    return (int(num.subs({a: av, b: bv})) * pow(int(den.subs({a: av, b: bv})), -1, p)) % p

a0, b0 = 2, 3
r1 = ev_p(A**2/B, a0, b0)
r2 = ev_p(A**3/C, a0, b0)
r3 = ev_p(A**5/D, a0, b0)

# Solve ratio_AB(t) == r1:
ratio_AB = sp.simplify((A**2/B).subs(b, t*a**2))
num_r, den_r = sp.fraction(sp.together(ratio_AB))
t_roots = [tv for tv in range(p) if (int(num_r.subs(t, tv)) - r1 * int(den_r.subs(t, tv))) % p == 0]
print(f"\nt roots for (2,3) mod {p}: {t_roots}")

matches = []
for tv in t_roots:
    for av in range(1, p):
        bv = (tv * av * av) % p
        if ev_p(C, av, bv) == 0 or ev_p(D, av, bv) == 0: continue
        if ev_p(A**3/C, av, bv) == r2 and ev_p(A**5/D, av, bv) == r3:
            matches.append((av, bv))
print(f"ALL (a, b) in F_{p}^2 matching (2, 3): {matches}")

# NOW!! Look at what happens when we let u = (t^3 * a + (4t - 5)^2 / a) / ... !!
# WAIT: The quotient of (a, b) by the involution (a, b) <-> (a_inv, b_inv) is parametrized by:
#   t = b / a^2  AND  s = t^3 * a + (4t - 5)^2 / a !!
# Let's express A^2/B, A^3/C, A^5/D in terms of (t, s)!!
s = sp.Symbol('s')
# Note: A^3/C = A_t^3 / (C_7*a + C_6 + C_5/a) = A_t^3 / (-128/9 * s + C_6)!
# And A^5/D = A_t^5 / (12800000 * (G_6*a + G_5 + G_4/a)^2) = A_t^5 / (12800000 * (-s + G_5)^2)!!
A_t = sp.Rational(5, 3) * (3 - 8*t)
C_6 = -sp.Rational(2, 81) * (1024*t**3 + 8528*t**2 - 15048*t + 3969)
G_5 = 20*t**2 - 45*t + 27

j1_ts = sp.simplify(A_t**2 / (sp.Rational(2, 9)*(147 - 184*t + 112*t**2)))
j2_ts = sp.simplify(A_t**3 / (-sp.Rational(128, 9)*s + C_6))
j3_ts = sp.simplify(A_t**5 / (12800000 * (-s + G_5)**2))
print("\n=== QUOTIENT COORDINATES (t, s) ON H_5 ===")
print("A^2/B =", j1_ts)
print("A^3/C =", j2_ts)
print("A^5/D =", j3_ts)
print("\nWAIT A SECOND!! LOOK AT A^5 / D = A_t^5 / (12800000 * (-s + G_5)^2) !!")
print("Since 12800000 = 5 * 1600^2, we have:")
print("  (A^5 / D) * A = A^6 / D = (A_t^3 / (1600*(-s + G_5)))^2 / 5 !!")
print("WAIT A SECOND!! IS THAT TRUE FOR EVERY POINT ON H_5?!")
print("Check A(X)^6 / D(X) = A_t^6 / (5 * (1600*(G_5 - s))^2) = (1/5) * (rational function of t, s)^2 !!")
