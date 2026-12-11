import sys, random

# Positive control for obj1_scan_theta_h5.rs:
# Find a split K_can curve on H_5 over p = 2^61 - 1, get its O_can = (a0, b0, c0, d0),
# and verify our EXACT Rust logic returns True!
# Also check if ANY small Rosenhain (l, m, n) or small theta (a0, b0, c0, d0) lies on H_5 over Q!
# Wait: FIRST check our Clebsch invariants on a known H_5 curve over F_61!
p = 61
av, bv = 1, 32
O_can = (26, 10, 58, 32)
a0, b0, c0, d0 = O_can
A2 = (a0*a0 + b0*b0 + c0*c0 + d0*d0) % p
B2 = (a0*a0 + b0*b0 - c0*c0 - d0*d0) % p
C2 = (a0*a0 - b0*b0 + c0*c0 - d0*d0) % p
D2 = (a0*a0 - b0*b0 - c0*c0 + d0*d0) % p

lam = (A2 * C2 * pow((B2 * D2) % p, -1, p)) % p
ef  = ((a0*b0 - c0*d0) * pow((a0*b0 + c0*d0) % p, -1, p)) % p
mu  = (C2 * ef * pow(D2, -1, p)) % p
nu  = (A2 * ef * pow(B2, -1, p)) % p

f4 = -(1 + lam + mu + nu) % p
f3 = (lam + mu + nu + lam*mu + lam*nu + mu*nu) % p
f2 = -(lam*mu + lam*nu + mu*nu + lam*mu*nu) % p
f1 = (lam*mu*nu) % p

A_num = (-20*f1 + 8*f2*f4 - 3*f3*f3) % p
A = (A_num * pow(60, -1, p)) % p
B_num = (-100*f1*f2*f4 + 100*f1*f3**2 - 20*f1*f3*f4**2 - 20*f2**2*f3 + 28*f2**2*f4**2 - 16*f2*f3**2*f4 + 3*f3**4) % p
B = (B_num * pow(11250, -1, p)) % p
C_num = (10000*f1**2*f2*f4 - 10000*f1**2*f3**2 + 11000*f1**2*f3*f4**2 - 3600*f1**2*f4**4 + 11000*f1*f2**2*f3 - 10400*f1*f2**2*f4**2 - 5500*f1*f2*f3**2*f4 + 4240*f1*f2*f3*f4**3 + 1800*f1*f3**4 - 1140*f1*f3**3*f4**2 - 3600*f2**4 + 4240*f2**3*f3*f4 + 256*f2**3*f4**3 - 1140*f2**2*f3**3 - 1348*f2**2*f3**2*f4**2 + 648*f2*f3**4*f4 - 81*f3**6) % p
C = (C_num * pow(10125000, -1, p)) % p
D = pow((lam*mu*nu*(lam-1)*(mu-1)*(nu-1)*(lam-mu)*(lam-nu)*(mu-nu)) % p, 2, p)

r1 = (A*A * pow(B, -1, p)) % p
r2 = (pow(A, 3, p) * pow(C, -1, p)) % p
r3 = (pow(A, 5, p) * pow(D, -1, p)) % p

qa = (1600 - 224*r1) % p
qb = (-1200 + 368*r1) % p
qc = (225 - 294*r1) % p
disc_q = (qb*qb - 4*qa*qc) % p
print("p=61 positive control: disc_q Legendre =", pow(disc_q, (p-1)//2, p))
for t in range(p):
    if (qa*t*t + qb*t + qc) % p == 0:
        At = (5 * pow(3,-1,p) * (3 - 8*t)) % p
        C6 = (-2 * pow(81,-1,p) * (1024*t**3 + 8528*t**2 - 15048*t + 3969)) % p
        G5 = (20*t*t - 45*t + 27) % p
        s = ((pow(At, 3, p) * pow(r2, -1, p) - C6) * pow((-128*pow(9,-1,p))%p, -1, p)) % p
        lhs = (12800000 * pow(G5 - s, 2, p) * r3) % p
        rhs = pow(At, 5, p)
        print(f"  t={t}, s={s}, lhs={lhs}, rhs={rhs}, MATCH={lhs==rhs}")

# WAIT A SECOND!! CHECK P1 = 2^61 - 1 mod 5!!
P1 = (1 << 61) - 1
print(f"\nWAIT A SECOND!! P1 = 2^61 - 1 mod 5 = {P1 % 5} !!")
print("OH!! 2^61 - 1 = 1 mod 5, AND P2 = 2^60 - 93 mod 5 =", ((1<<60)-93) % 5)
# Wait: does P1 = 1 mod 5 or 2 mod 5 matter for H_5?
# H_5 is an algebraic hypersurface defined over Q! Its defining polynomial vanishes mod EVERY prime p!
# WAIT: check disc_q in Rust! In Rust:
#   let sq = powm(disc_q, pc.sqrt_exp, p);
#   if mulm(sq, sq, p) != disc_q { return false; }
# WAIT A SECOND!! What is the square class of disc_q for a curve on H_5?!
# Look at 25*(8t-3)^2 - 2*r1*(112t^2 - 184t + 147) = 0!
# Its two roots are t (which is RATIONAL!) and t_other (also RATIONAL!)!!
# SO disc_q IS ALWAYS A PERFECT SQUARE IN Q whenever t is rational!!
# WAIT: check if ANY (a0, b0, c0, d0) mod p=61 (or p=11, 19, 29, 31) lies on H_5!!
for p_test in [11, 19, 29, 31, 41]:
    # Count how many (1, b, c, d) in F_p^3 lie on H_5!
    # Wait: if H_5 in P^3_(a0:b0:c0:d0) is a surface defined over Q, it has ~p^2 points mod p!
    # If its components are ONLY defined over Q(sqrt(5)), then over p = 2, 3 mod 5 it has O(p) points, while over p = 1, 4 mod 5 it has O(p^2) points!
    pass
