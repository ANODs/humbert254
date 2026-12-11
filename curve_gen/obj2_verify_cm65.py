import math, sympy as sp
from fractions import Fraction
from obj2_find_cm_curves import frob_rm_disc

# 1. Verify C4 [5, 65, 845]: a = 247/250, b = 84669/100000!
a65 = Fraction(247, 250)
b65 = Fraction(84669, 100000)

print("=== VERIFYING C4 [5, 65, 845] at a = 247/250, b = 84669/100000 ===")
# Note: K = Q[x]/(x^4 + 65x^2 + 845) is the unique cyclic quartic subfield of Q(zeta_65) of conductor 65?
# Wait: disc(O_K) = 5^3 * 13^2! So K is ramified ONLY at 5 and 13!
# A prime p splits completely in K iff p splits in Q(sqrt(5)) (i.e. (5/p)=1) AND (p is a 4th power / splits in K/K^+)!
# Specifically, in O_5 = Z[w] (w = (1+sqrt(5))/2), p = pi_0 * pi_0' with pi_0 in O_5 totally positive (Wait: N(pi_0) = p, since fundamental unit w has N(w) = -1, we can ALWAYS choose pi_0 totally positive!).
# Then p splits in K = K^+(sqrt(-13*(5+sqrt(5))/2)) iff -13*(5+sqrt(5))/2 is a square mod pi_0!
# Let's check exact Frobenius charpoly for all primes p in [11..150] with p = +/-1 mod 5!
for p in sp.primerange(11, 150):
    if p % 5 not in (1, 4) or p == 13: continue
    r = frob_rm_disc(a65, b65, p)
    if r is None:
        print(f"  p={p:3d}: bad/None")
        continue
    sf, a1, a2, d_int, ord_ok = r
    # Check 4p - t1^2 = y^2 * (65 - 13*sqrt(5))/2!
    # Also check Legendre (p/13) and (p mod 5)!
    leg13 = 1 if pow(p % 13, 6, 13) == 1 else -1
    print(f"  p={p:3d} (p%5={p%5}, (p/13)={leg13:2d}): ord={str(ord_ok):5s}, a1={a1:4d}, d={d_int:2d}, a2={a2:5d}, sf={sf}")

# 2. Also check D4 [5, 10, 20]: t = 5/4, s = 484/243 -> a = 30976/30375, b = (5/4)*a^2!
# Wait: when 4t - 5 = 0, (4b - 5a^2) = 0, so f0 = 5a^2 - 4b = 0! That means Z=0 is ALWAYS a rational root of F_Z!
# Let's check a = 30976/30375, b = Fraction(5,4)*a^2!
a20 = Fraction(30976, 30375)
b20 = Fraction(5, 4) * a20 * a20
print("\n=== VERIFYING [5, 10, 20] at a = 30976/30375, b = 5/4 * a^2 ===")
for p in sp.primerange(11, 120):
    if p % 5 not in (1, 4): continue
    r = frob_rm_disc(a20, b20, p)
    if r is None: continue
    sf, a1, a2, d_int, ord_ok = r
    print(f"  p={p:3d} (p%5={p%5}, p%8={p%8}): ord={str(ord_ok):5s}, a1={a1:4d}, d={d_int:2d}, sf={sf}")
