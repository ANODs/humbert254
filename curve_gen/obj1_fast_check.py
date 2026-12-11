import sys, math, time
from fractions import Fraction

# ----------------------------------------------------------------------
# 1. Pure modular test of map degree (a, b) -> (A^2/B, A^3/C, A^5/D)
# ----------------------------------------------------------------------
p = 1009
inv3 = pow(3, -1, p)
inv9 = pow(9, -1, p)
inv81 = pow(81, -1, p)

def clebsch_ab_mod(a, b, p):
    a2 = (a * a) % p
    a3 = (a2 * a) % p
    a4 = (a2 * a2) % p
    a5 = (a4 * a) % p
    a6 = (a3 * a3) % p
    b2 = (b * b) % p
    b3 = (b2 * b) % p
    A = (5 * inv3 * (3*a2 - 8*b)) % p
    B = (2 * inv9 * (147*a4 - 184*a2*b + 112*b2)) % p
    C = (-2 * inv81 * (3969*a6 + 14400*a5 - 15048*a4*b - 23040*a3*b + 8528*a2*b2 + 576*a*b3 + 9216*a*b2 + 1024*b3)) % p
    G = (27*a5 - 25*a4 - 45*a3*b + 40*a2*b + 20*a*b2 - b3 - 16*b2) % p
    D = (12800000 * G * G) % p
    return A, B, C, D

A0, B0, C0, D0 = clebsch_ab_mod(2, 3, p)
r1 = (A0 * A0 * pow(B0, -1, p)) % p
r2 = (pow(A0, 3, p) * pow(C0, -1, p)) % p
r3 = (pow(A0, 5, p) * pow(D0, -1, p)) % p

# Solve 25*(8t-3)^2 - 2*r1*(112t^2 - 184t + 147) == 0 mod p
t_roots = [t for t in range(p) if (25*(8*t - 3)**2 - 2*r1*(112*t*t - 184*t + 147)) % p == 0]
print(f"For (2,3) mod {p}: t_roots = {t_roots}")

matches_ts = []
matches_ab = []
for t in t_roots:
    At = (5 * inv3 * (3 - 8*t)) % p
    C6 = (-2 * inv81 * (1024*t**3 + 8528*t**2 - 15048*t + 3969)) % p
    G5 = (20*t*t - 45*t + 27) % p
    # r2 = At^3 / (-128/9 * s + C6) => -128/9 * s = At^3 / r2 - C6
    rhs = (pow(At, 3, p) * pow(r2, -1, p) - C6) % p
    s = (rhs * pow((-128 * inv9) % p, -1, p)) % p
    # Check r3 == At^5 / (12800000 * (G5 - s)^2)
    denom = (12800000 * pow(G5 - s, 2, p)) % p
    if denom != 0 and (pow(At, 5, p) * pow(denom, -1, p)) % p == r3:
        matches_ts.append((t, s))
        # Solve t^3 * a^2 - s*a + (4t - 5)^2 == 0 mod p
        for a in range(1, p):
            if (pow(t, 3, p)*a*a - s*a + pow(4*t - 5, 2, p)) % p == 0:
                b = (t * a * a) % p
                matches_ab.append((a, b))

print(f"Matching (t, s): {matches_ts}  (degree of (t,s) -> H_5 is {len(matches_ts)})")
print(f"Matching (a, b): {matches_ab}  (degree of (a,b) -> H_5 is {len(matches_ab)})")

# Test on 20 random (a, b) mod p to confirm generic degree!
deg_ts_hist = {}
deg_ab_hist = {}
for a0 in range(2, 22):
    b0 = (3*a0 + 7) % p
    A0, B0, C0, D0 = clebsch_ab_mod(a0, b0, p)
    if 0 in (A0, B0, C0, D0): continue
    r1 = (A0 * A0 * pow(B0, -1, p)) % p
    r2 = (pow(A0, 3, p) * pow(C0, -1, p)) % p
    r3 = (pow(A0, 5, p) * pow(D0, -1, p)) % p
    t_roots = [t for t in range(p) if (25*(8*t - 3)**2 - 2*r1*(112*t*t - 184*t + 147)) % p == 0]
    cnt_ts = 0; cnt_ab = 0
    for t in t_roots:
        At = (5 * inv3 * (3 - 8*t)) % p
        C6 = (-2 * inv81 * (1024*t**3 + 8528*t**2 - 15048*t + 3969)) % p
        G5 = (20*t*t - 45*t + 27) % p
        rhs = (pow(At, 3, p) * pow(r2, -1, p) - C6) % p
        s = (rhs * pow((-128 * inv9) % p, -1, p)) % p
        denom = (12800000 * pow(G5 - s, 2, p)) % p
        if denom != 0 and (pow(At, 5, p) * pow(denom, -1, p)) % p == r3:
            cnt_ts += 1
            for a in range(1, p):
                if (pow(t, 3, p)*a*a - s*a + pow(4*t - 5, 2, p)) % p == 0:
                    cnt_ab += 1
    deg_ts_hist[cnt_ts] = deg_ts_hist.get(cnt_ts, 0) + 1
    deg_ab_hist[cnt_ab] = deg_ab_hist.get(cnt_ab, 0) + 1

print("Histogram of #(t,s) per point on H_5:", deg_ts_hist)
print("Histogram of #(a,b) per point on H_5:", deg_ab_hist)
