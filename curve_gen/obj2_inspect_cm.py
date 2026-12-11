import math, sympy as sp
from fractions import Fraction
from obj2_find_cm_curves import frob_rm_disc, core5

# 1. Inspect the 8 curves we already found across primes p = 11, 19, 29, 31, 41, 59, 61, 71, 79, 89, 101, 109!
cands = [
    (Fraction(-4), Fraction(26)),
    (Fraction(-1), Fraction(1)),
    (Fraction(0), Fraction(16)),
    (Fraction(-9), Fraction(-23, 2)),
    (Fraction(1), Fraction(3, 2)),
    (Fraction(-31, 4), Fraction(-3, 8)),
    (Fraction(-6, 5), Fraction(0)),
    (Fraction(-23, 6), Fraction(-2, 3)),
]

primes = [11, 19, 29, 31, 41, 59, 61, 71, 79, 89, 101, 109]
print("=== INSPECTING 8 FOUND CM CANDIDATES ===")
for a_f, b_f in cands:
    print(f"\nCurve a={a_f}, b={b_f}:")
    # Check if Aut(X) > 2 by checking if polynomial has obvious symmetry or check Clebsch invariants & CM field!
    ord_primes = []
    nonord_primes = []
    for p in primes:
        r = frob_rm_disc(a_f, b_f, p)
        if r is None: continue
        sf, a1, a2, d_int, ord_ok = r
        # Compute 4p - t1^2 in Z[(1+sqrt(5))/2]:
        # t1 = (a1 + d*sqrt(5))/2, t1^2 = (a1^2 + 5d^2)/4 + (a1*d/2)*sqrt(5)
        # 4p - t1^2 = (16p - a1^2 - 5d^2)/4 - (a1*d/2)*sqrt(5)
        # Check if simple & ordinary!
        if ord_ok and (a1 != 0 or d_int != 0):
            # Also check if t1^2 == 4p? No, ordinary means p does not divide a1 or a2.
            # Check if split Jacobian: t1 == t2 (d_int == 0) AND a1^2 - 4p = -D*sq?
            u_cm = 16*p - a1*a1 - 5*d_int*d_int # /4
            v_cm = 2*a1*d_int # /4 * sqrt(5)
            # Ratio (u_cm + v_cm*sqrt(5)) up to squares in Q(sqrt(5))!
            ord_primes.append((p, sf, a1, d_int, a2))
        else:
            nonord_primes.append((p, sf, a1, d_int))
    print(f"  Ordinary ({len(ord_primes)}): {[(p, sf, a1, d) for p, sf, a1, d, _ in ord_primes[:6]]}")
    print(f"  Non-ord  ({len(nonord_primes)}): {[(p, sf, a1, d) for p, sf, a1, d in nonord_primes[:6]]}")
    # Identify the exact CM field K = Q(sqrt(-(u + v*sqrt(5)))) from the first ordinary prime with d != 0!
    for p, sf, a1, d_int, a2 in ord_primes:
        if d_int != 0:
            # 4p - t1^2 = ((16p - a1^2 - 5d^2) - 2*a1*d*sqrt(5)) / 4
            # Check norm = ((16p - a1^2 - 5d^2)^2 - 20*a1^2*d^2) / 16
            X = 16*p - a1*a1 - 5*d_int*d_int
            Y = abs(2*a1*d_int)
            g = math.gcd(X, Y)
            X //= g; Y //= g
            N_xy = X*X - 5*Y*Y
            print(f"    at p={p}: 4p-t1^2 ~ {X} - {Y}*sqrt(5), norm={N_xy} = {sp.factorint(abs(N_xy))}")
            break
