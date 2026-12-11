def check_h5_mod(a0, b0, c0, d0, p):
    A2 = (a0*a0 + b0*b0 + c0*c0 + d0*d0) % p
    B2 = (a0*a0 + b0*b0 - c0*c0 - d0*d0) % p
    C2 = (a0*a0 - b0*b0 + c0*c0 - d0*d0) % p
    D2 = (a0*a0 - b0*b0 - c0*c0 + d0*d0) % p
    if 0 in (A2, B2, C2, D2): return False
    ef_n = (a0*b0 - c0*d0) % p
    ef_d = (a0*b0 + c0*d0) % p
    if ef_n == 0 or ef_d == 0: return False
    lam = (A2 * C2 * pow((B2 * D2) % p, -1, p)) % p
    ef = (ef_n * pow(ef_d, -1, p)) % p
    mu = (C2 * ef * pow(D2, -1, p)) % p
    nu = (A2 * ef * pow(B2, -1, p)) % p
    if len({0, 1, lam, mu, nu}) < 5: return False
    f4 = -(1 + lam + mu + nu) % p
    f3 = (lam + mu + nu + lam*mu + lam*nu + mu*nu) % p
    f2 = -(lam*mu + lam*nu + mu*nu + lam*mu*nu) % p
    f1 = (lam*mu*nu) % p
    A = ((-20*f1 + 8*f2*f4 - 3*f3*f3) * pow(60, -1, p)) % p
    B = ((-100*f1*f2*f4 + 100*f1*f3**2 - 20*f1*f3*f4**2 - 20*f2**2*f3 + 28*f2**2*f4**2 - 16*f2*f3**2*f4 + 3*f3**4) * pow(11250, -1, p)) % p
    if A == 0 or B == 0: return False
    r1 = (A*A * pow(B, -1, p)) % p
    qa = (1600 - 224*r1) % p
    qb = (-1200 + 368*r1) % p
    qc = (225 - 294*r1) % p
    if qa == 0: return False
    disc_q = (qb*qb - 4*qa*qc) % p
    if pow(disc_q, (p-1)//2, p) != 1: return False
    C = ((10000*f1**2*f2*f4 - 10000*f1**2*f3**2 + 11000*f1**2*f3*f4**2 - 3600*f1**2*f4**4 + 11000*f1*f2**2*f3 - 10400*f1*f2**2*f4**2 - 5500*f1*f2*f3**2*f4 + 4240*f1*f2*f3*f4**3 + 1800*f1*f3**4 - 1140*f1*f3**3*f4**2 - 3600*f2**4 + 4240*f2**3*f3*f4 + 256*f2**3*f4**3 - 1140*f2**2*f3**3 - 1348*f2**2*f3**2*f4**2 + 648*f2*f3**4*f4 - 81*f3**6) * pow(10125000, -1, p)) % p
    D = pow((lam*mu*nu*(lam-1)*(mu-1)*(nu-1)*(lam-mu)*(lam-nu)*(mu-nu)) % p, 2, p)
    if C == 0 or D == 0: return False
    r2 = (pow(A, 3, p) * pow(C, -1, p)) % p
    r3 = (pow(A, 5, p) * pow(D, -1, p)) % p
    # Find roots of qa*t^2 + qb*t + qc == 0
    inv3 = pow(3,-1,p); inv81 = pow(81,-1,p); inv_m = pow((-128*pow(9,-1,p))%p, -1, p)
    inv_r2 = pow(r2, -1, p)
    for t in range(p):
        if (qa*t*t + qb*t + qc) % p == 0:
            At = (5 * inv3 * (3 - 8*t)) % p
            C6 = (-2 * inv81 * (1024*pow(t,3,p) + 8528*pow(t,2,p) - 15048*t + 3969)) % p
            G5 = (20*t*t - 45*t + 27) % p
            s = ((pow(At, 3, p) * inv_r2 - C6) * inv_m) % p
            if (12800000 * pow(G5 - s, 2, p) * r3) % p == pow(At, 5, p):
                return True
    return False

print("=== Point counts of H_5(2,4) in P^3_(a0:b0:c0:d0)(F_p) ===")
for p in [11, 13, 17, 19, 23, 29, 31, 37]:
    cnt = 0
    for b in range(1, p):
        for c in range(1, p):
            for d in range(1, p):
                if check_h5_mod(1, b, c, d, p):
                    cnt += 1
    print(f"  p={p:2d} (p mod 5 = {p%5}, p mod 4 = {p%4}): #points = {cnt:5d}  (cnt / p^2 = {cnt/(p*p):.3f})")
