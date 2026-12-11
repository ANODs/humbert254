import math, sympy as sp
from fractions import Fraction

# Fast Frobenius charpoly of Y^2 = Z^6 - 4Z^5 + 10a Z^3 - 4b Z + (5a^2 - 4b) mod p
def frob_rm_disc(a_frac, b_frac, p):
    if a_frac.denominator % p == 0 or b_frac.denominator % p == 0:
        return None
    av = (a_frac.numerator * pow(a_frac.denominator, -1, p)) % p
    bv = (b_frac.numerator * pow(b_frac.denominator, -1, p)) % p
    # Check smooth: G = 27a^5 - 25a^4 - 45a^3 b + 40a^2 b + 20a b^2 - b^3 - 16b^2 != 0 mod p
    G = (27*pow(av,5,p) - 25*pow(av,4,p) - 45*pow(av,3,p)*bv + 40*av*av*bv + 20*av*bv*bv - pow(bv,3,p) - 16*bv*bv) % p
    if G == 0: return None
    Fz = [(5*av*av - 4*bv)%p, (-4*bv)%p, 0, (10*av)%p, 0, (-4)%p, 1]
    # Compute N1 over F_p and N2 over F_{p^2}
    leg = [0]*p
    for x in range(1, p):
        leg[(x*x) % p] = 1
    N1 = 2
    for z in range(p):
        v = ((((z - 4)*z*z + 10*av)*z*z - 4*bv)*z + Fz[0]) % p
        if v == 0: N1 += 1
        elif leg[v]: N1 += 2
    # Find non-residue nr
    nr = 2
    while leg[nr]: nr += 1
    # Fast legendre in F_{p^2}: alpha = u + v*sqrt(nr) is square in F_{p^2} iff N(alpha) = u^2 - nr*v^2 is square in F_p!
    N2 = 2
    f0, f1, f3 = Fz[0], Fz[1], Fz[3]
    for u in range(p):
        for v in range(p):
            # Evaluate Fz(u + v*w) where w^2 = nr
            # z^2 = (u^2 + nr*v^2, 2uv)
            z2_0 = (u*u + nr*v*v) % p
            z2_1 = (2*u*v) % p
            # z^3 = z^2 * z
            z3_0 = (z2_0*u + nr*z2_1*v) % p
            z3_1 = (z2_0*v + z2_1*u) % p
            # z^5 = z^3 * z^2
            z5_0 = (z3_0*z2_0 + nr*z3_1*z2_1) % p
            z5_1 = (z3_0*z2_1 + z3_1*z2_0) % p
            # z^6 = z^3 * z^3
            z6_0 = (z3_0*z3_0 + nr*z3_1*z3_1) % p
            z6_1 = (2*z3_0*z3_1) % p
            r0 = (z6_0 - 4*z5_0 + f3*z3_0 + f1*u + f0) % p
            r1 = (z6_1 - 4*z5_1 + f3*z3_1 + f1*v) % p
            if r0 == 0 and r1 == 0:
                N2 += 1
            else:
                norm = (r0*r0 - nr*r1*r1) % p
                if norm == 0 or leg[norm]:
                    N2 += 2
    a1 = p + 1 - N1
    a2 = (N2 - p*p - 1 + a1*a1) // 2
    # Check RM disc: a1^2 - 4*(a2 - 2p) = 5*d^2
    disc_rm = a1*a1 - 4*(a2 - 2*p)
    if disc_rm < 0 or disc_rm % 5 != 0: return None
    d_int = math.isqrt(disc_rm // 5)
    if d_int * d_int != disc_rm // 5: return None
    # Norm of (4p - t1^2) = (4p - t1^2)*(4p - t2^2)
    # t1 + t2 = a1, t1*t2 = a2 - 2p
    # t1^2 + t2^2 = a1^2 - 2*(a2 - 2p)
    # (4p - t1^2)*(4p - t2^2) = 16p^2 - 4p*(t1^2 + t2^2) + (t1*t2)^2
    prod_t = a2 - 2*p
    sum_t2 = a1*a1 - 2*prod_t
    N_cm = 16*p*p - 4*p*sum_t2 + prod_t*prod_t
    if N_cm <= 0: return None
    # Squarefree part of N_cm (also divide out 5 if cyclic? Keep exact squarefree part!)
    sf = 1
    for q, e in sp.factorint(N_cm).items():
        if e & 1: sf *= q
    # Also check ordinary: p does not divide a1 or a2!
    ord_ok = (a1 % p != 0) and (a2 % p != 0)
    return (sf, a1, a2, d_int, ord_ok)

# Test scan over integer and half-integer / small-denom (a, b) using p=19, 29, 31, 41, 59!
# Note: in F_Z, we can use (a, b) = (na/da, nb/db) with small na, nb, da, db!
# Even faster: test over p=19 and p=29 first, keep only pairs where sf(19) == sf(29) (or 5*sf(19) == sf(29)) AND sf != 1!
# Wait: for cyclic CM over Q(sqrt(5)), e.g. Q(sqrt(-(a+b*sqrt(5)))) where N(a+b*sqrt(5)) = 5*q^2:
#   N_cm = (4p - t1^2)(4p - t2^2) = N(y^2 * (a+b*sqrt(5))) = N(y)^2 * 5*q^2 => squarefree part is ALWAYS 5!!
# For NON-CYCLIC CM over Q(sqrt(5)), N(a+b*sqrt(5)) = B (not 5*sq), so sf(p) is ALWAYS B (or 5*B)!!
# For SPLIT Jacobian (product of elliptic curves), t1 = t2 or a1=0, or N_cm is a square (sf = 1)!
# So ANY curve where sf(19), sf(29), sf(31), sf(41) all agree (up to factor of 5) is a CM CANDIDATE!

def core5(n):
    while n % 5 == 0: n //= 5
    return n

# Precompute frob_rm_disc for all (a, b) mod 19 and mod 29! Wait: (19^2 = 361, 29^2 = 841) — INSTANT!
def precompute_table(p):
    tbl = {}
    for av in range(p):
        for bv in range(p):
            res = frob_rm_disc(Fraction(av), Fraction(bv), p)
            if res is not None:
                tbl[(av, bv)] = res[0]
    return tbl

print("Precomputing tables for p = 19, 29, 31, 41...", flush=True)
T19 = precompute_table(19)
T29 = precompute_table(29)
T31 = precompute_table(31)
T41 = precompute_table(41)
print("Done precomputing! Scanning rational (a, b) = (na/d, nb/d^2) for d<=6, |na|<=40, |nb|<=60...", flush=True)

found = []
seen_invs = set()
for d in range(1, 7):
    for na in range(-40, 41):
        for nb in range(-60, 61):
            a_f = Fraction(na, d)
            b_f = Fraction(nb, d*d)
            if a_f == 0 and b_f == 0: continue
            # Quick lookup in T19, T29, T31, T41!
            def lk(T, p):
                if a_f.denominator % p == 0 or b_f.denominator % p == 0: return None
                av = (a_f.numerator * pow(a_f.denominator, -1, p)) % p
                bv = (b_f.numerator * pow(b_f.denominator, -1, p)) % p
                return T.get((av, bv))
            s19 = lk(T19, 19)
            s29 = lk(T29, 29)
            s31 = lk(T31, 31)
            s41 = lk(T41, 41)
            vals = [x for x in (s19, s29, s31, s41) if x is not None]
            if len(vals) < 3: continue
            c0 = core5(vals[0])
            if all(core5(x) == c0 for x in vals[1:]):
                # Check p = 59, 61, 71!
                ok = True
                extra = []
                for px in (59, 61, 71):
                    r = frob_rm_disc(a_f, b_f, px)
                    if r is not None:
                        if core5(r[0]) != c0:
                            ok = False; break
                        extra.append((px, r[0], r[1], r[2], r[3]))
                if ok and len(extra) >= 2:
                    # Deduplicate by A^2/B!
                    A = Fraction(5,3)*(3*a_f*a_f - 8*b_f)
                    B = Fraction(2,9)*(147*a_f**4 - 184*a_f**2*b_f + 112*b_f**2)
                    if B == 0: continue
                    key = (A*A/B, vals[0])
                    if key not in seen_invs:
                        seen_invs.add(key)
                        found.append((a_f, b_f, c0, vals, extra))
                        print(f"  CM CANDIDATE! a={a_f}, b={b_f}, core5(N_cm)={c0}, sfs={vals}, extra={[(x[0],x[1]) for x in extra]}", flush=True)

print(f"\nTotal distinct CM candidates found: {len(found)}")
