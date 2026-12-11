import itertools, sympy as sp

p = 61
av, bv = 1, 32
O_can = (26, 10, 58, 32)
a0, b0, c0, d0 = O_can
def hadamard(P, p):
    x, y, z, t = P
    return ((x+y+z+t)%p, (x+y-z-t)%p, (x-y+z-t)%p, (x-y-z+t)%p)
A2, B2, C2, D2 = hadamard(tuple((x*x)%p for x in O_can), p)
print("Legendre of a0,b0,c0,d0:", [pow(x, (p-1)//2, p) for x in O_can])
print("Legendre of a0*b0*c0*d0:", pow((a0*b0*c0*d0)%p, (p-1)//2, p))

# Exact Clebsch ratios of (1, 32) mod 61:
inv3, inv9, inv81 = pow(3,-1,p), pow(9,-1,p), pow(81,-1,p)
A_ab = (5 * inv3 * (3*av*av - 8*bv)) % p
B_ab = (2 * inv9 * (147*av**4 - 184*av**2*bv + 112*bv**2)) % p
C_ab = (-2 * inv81 * (3969*av**6 + 14400*av**5 - 15048*av**4*bv - 23040*av**3*bv + 8528*av**2*bv**2 + 576*av*bv**3 + 9216*av*bv**2 + 1024*bv**3)) % p
G_ab = (27*av**5 - 25*av**4 - 45*av**3*bv + 40*av**2*bv + 20*av*bv**2 - bv**3 - 16*bv**2) % p
D_ab = (12800000 * G_ab * G_ab) % p
target = ((A_ab*A_ab*pow(B_ab,-1,p))%p, (pow(A_ab,3,p)*pow(C_ab,-1,p))%p, (pow(A_ab,5,p)*pow(D_ab,-1,p))%p)

# Note: In Gaudry (2007) Section 3.1 / BCHL (2013) Section 2.1:
# The Rosenhain invariants are:
#   e_num / e_den from squared theta constants a^2, b^2, c^2, d^2 AND A^2, B^2, C^2, D^2!
# Specifically, Gaudry (2007) eq. (5) (for SQUARED theta constants a,b,c,d with duals A,B,C,D = H(a,b,c,d)):
#   Wait: in our notation, a0^2, b0^2, c0^2, d0^2 ARE Gaudry's (a^2, b^2, c^2, d^2),
#   and A2, B2, C2, D2 ARE Gaudry's (A^2, B^2, C^2, D^2) = H(a0^2, b0^2, c0^2, d0^2)!!
#   WAIT A SECOND! In Gaudry (2007), the Rosenhain curve of K_can is given by:
#   First, in the SQUARED Kummer (where O = (a0^2, b0^2, c0^2, d0^2), dual = (A2, B2, C2, D2)):
#   Let's check ALL 6 roots of Fz(Z) mod 61!
Fz = [(5*av*av - 4*bv)%p, (-4*bv)%p, 0, (10*av)%p, 0, (-4)%p, 1]
roots = [z for z in range(p) if sum(c*pow(z,i,p) for i,c in enumerate(Fz)) % p == 0]
# Compute ALL possible Rosenhain triples (lam, mu, nu) of these 6 roots (up to S_6, there are 6*5*4 = 120 ordered triples):
ros_set = set()
for perm in itertools.permutations(roots):
    r0, r1, r2, r3, r4, r5 = perm
    def mob(z):
        return ((z - r1)*(r2 - r0) * pow(((z - r0)*(r2 - r1))%p, -1, p)) % p
    ros_set.add((mob(r3), mob(r4), mob(r5)))
print(f"Total distinct Rosenhain triples for our curve: {len(ros_set)}")

# Now check which simple expressions in (a0,b0,c0,d0) and (A2,B2,C2,D2) hit ros_set!
# Remember Gaudry (2007) Section 3.1:
#   Given theta constants (a, b, c, d) = (theta1, theta2, theta3, theta4) (our a0,b0,c0,d0)
#   and duals (A, B, C, D) with A^2 = a^2+b^2+c^2+d^2, ...
#   In Gaudry (2007) Theorem 1 (p. 6):
#   "Let (a,b,c,d) be fundamental theta constants, and A,B,C,D duals...
#    Then the curve is y^2 = x(x-1)(x-lambda)(x-mu)(x-nu) where:
#    lambda = (a*c)/(b*d), mu = (c*e)/(d*f), nu = (a*e)/(b*f)
#    Wait: what are (e, f)?!"
#   WAIT: in Gaudry (2007) p. 6:
#    lambda = a*c / (b*d)  IS FOR THE DUAL CURVE (with A,B,C,D) or for (a,b,c,d)?
#   Check if ANY ratio (x*y)/(z*w) of (a0,b0,c0,d0) OR of (a0^2,b0^2,c0^2,d0^2) OR of (A2,B2,C2,D2) appears in ros_set!
all_lams = {t[0] for t in ros_set}
print("\nChecking (x*y)/(z*w) of (a0,b0,c0,d0):")
for p4 in itertools.permutations(O_can):
    val = (p4[0]*p4[1]*pow((p4[2]*p4[3])%p, -1, p)) % p
    if val in all_lams: print("  a0..d0 hit:", p4, "->", val)

print("Checking (x*y)/(z*w) of (a0^2,b0^2,c0^2,d0^2):")
O_sq = tuple((x*x)%p for x in O_can)
for p4 in itertools.permutations(O_sq):
    val = (p4[0]*p4[1]*pow((p4[2]*p4[3])%p, -1, p)) % p
    if val in all_lams: print("  a0^2..d0^2 hit:", p4, "->", val)

print("Checking (x*y)/(z*w) of (A2,B2,C2,D2):")
for p4 in itertools.permutations((A2, B2, C2, D2)):
    val = (p4[0]*p4[1]*pow((p4[2]*p4[3])%p, -1, p)) % p
    if val in all_lams: print("  A2..D2 hit:", p4, "->", val)

# Also check (a0*b0 + c0*d0)/(a0*b0 - c0*d0) and (A2 + B2)... and Gaudry's EXACT Thomae formulas!
# Wait: in Gaudry (2007) Section 3.1, eq (1)-(3) (Thomae's formulas):
#   theta_i(0)^4 are proportional to products of root differences!
#   Specifically:
#   e = (A*B + C*D), f = (A*B - C*D)? No, if A2 is non-square, A*B is NOT in F_p,
#   HOWEVER the 6 roots of F_z ARE in F_61!!
#   SO THE ROSENHAIN INVARIANTS (l, m, n) MUST BE IN F_61 EVEN THOUGH A2 = 40 IS NON-SQUARE IN F_61!!
#   THINK ABOUT WHAT THAT MEANS!!
#   In Gaudry (2007), for K_can with O_can = (a0,b0,c0,d0), the 10 even theta constants SQUARED are:
#     4 of them are (a0^2, b0^2, c0^2, d0^2) ... NO! Those are theta_i(0, tau)^2 (or theta_i(0, 2*tau)^2)!
#     Wait: the Kummer quartic equation in (x,y,z,t) is:
#     x^4 + y^4 + z^4 + t^4 + 2*E*x*y*z*t - F*(x^2*t^2 + y^2*z^2) - G*(x^2*z^2 + y^2*t^2) - H*(x^2*y^2 + z^2*t^2) = 0
#     where F, G, H, E are RATIONAL functions of (a0, b0, c0, d0) ONLY!
#   Let's check BCHL (2013) Section 2.2 / Gaudry (2007) eq. (4):
#     (A^2, B^2, C^2, D^2) = H(a0^2, b0^2, c0^2, d0^2) are the squares of the 4 fundamental theta constants of the 2-ISOGENOUS curve!
#     Wait: if A2 = 40 is non-square while B2, C2, D2 are squares, then (A, B, C, D) is NOT in F_61,
#     WHEREAS (a0, b0, c0, d0) = (26, 10, 58, 32) ARE in F_61!!
#     Let's check (a0*b0 + c0*d0)/(a0*b0 - c0*d0) and sqrt(a0*b0*c0*d0)!
print("\nChecking (a*b + c*d)/(a*b - c*d) in all_lams:")
for p4 in itertools.permutations(O_can):
    num = (p4[0]*p4[1] + p4[2]*p4[3]) % p
    den = (p4[0]*p4[1] - p4[2]*p4[3]) % p
    if den == 0: continue
    val = (num * pow(den, -1, p)) % p
    if val in all_lams: print("  (ab+cd)/(ab-cd) hit:", p4, "->", val)

print("\nChecking (a^2*b^2 + c^2*d^2)/(a^2*b^2 - c^2*d^2) and sqrt(a0*b0*c0*d0):")
# Check Gaudry's e, f where lambda = (a^2*c^2)/(b^2*d^2) etc., Wait: check ALL ratios of (a0,b0,c0,d0) and (A2,B2,C2,D2):
# Remember in Gaudry (2007) Section 3.1:
#   Let (a,b,c,d) = fundamental theta constants of K (here a0,b0,c0,d0).
#   The 6 Weierstrass points in Rosenhain form are determined by:
#     lambda = (a0*c0)/(b0*d0)? We just checked ALL permutations of (a0*c0)/(b0*d0) above!
#   Let's see what printed!
