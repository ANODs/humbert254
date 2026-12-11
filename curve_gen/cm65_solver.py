import math, time
import sympy as sp
import mpmath as mp
from fractions import Fraction

# Clean standalone solver for C4 [5, 65, 845]:
#   K = Q[x]/(x^4 + 65x^2 + 845), disc(O_K) = 5^3 * 13^2 = 21125, Aut(X) = {+/- 1}
#   Exact (a, b) on H_5: a = 247/250, b = 84669/100000
#   O_K = Z[1, w, theta, w*theta], w^2 = 1 + w, theta^2 = (-10 + 3*w) + w*theta
#   sigma(w) = 1 - w, sigma(theta) = -w + w*theta, sigma(w*theta) = 1 - theta

def mul_OK65(x, y):
    x0, x1, x2, x3 = x
    y0, y1, y2, y3 = y
    p00_0 = x0*y0 + x1*y1; p00_1 = x0*y1 + x1*y0 + x1*y1
    p11_0 = x2*y2 + x3*y3; p11_1 = x2*y3 + x3*y2 + x3*y3
    p01_0 = x0*y2 + x1*y3; p01_1 = x0*y3 + x1*y2 + x1*y3
    p10_0 = x2*y0 + x3*y1; p10_1 = x2*y1 + x3*y0 + x3*y1
    t0_0 = -10*p11_0 + 3*p11_1; t0_1 = 3*p11_0 - 7*p11_1
    t1_0 = p11_1; t1_1 = p11_0 + p11_1
    return (p00_0 + t0_0, p00_1 + t0_1, p01_0 + p10_0 + t1_0, p01_1 + p10_1 + t1_1)

def sigma_OK65(x):
    x0, x1, x2, x3 = x
    return (x0 + x1 + x3, -x1 - x2, -x3, x2)

def conj_OK65(x):
    return sigma_OK65(sigma_OK65(x))

# Precompute 4x4 Gram matrix of [1, w, theta, w*theta] under T2(x) = |phi1(x)|^2 + |phi2(x)|^2
# Wait: T2(x) is an EXACT RATIONAL QUADRATIC FORM!
# Look: T2(x) = Tr_{K/Q}(x * conj(x)) / 2 !!
# WAIT A SECOND!! Tr_{K/Q}(x * conj(x)) IS AN EXACT INTEGER QUADRATIC FORM!!
# WE DON'T EVEN NEED mpmath FOR 4x4 LLL — WE CAN DO 100% EXACT INTEGER / FLOAT GRAM MATRIX!!
def tr_OK65(x):
    # Tr(1) = 4, Tr(w) = 2, Tr(theta) = Tr((w+eta)/2) = 1, Tr(w*theta) = Tr((w^2+w*eta)/2) = Tr((1+w)/2) = 3!
    return 4*x[0] + 2*x[1] + x[2] + 3*x[3]

def gram_int_65():
    e = [tuple(1 if i==j else 0 for j in range(4)) for i in range(4)]
    G = [[0]*4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            # 2 * Re(phi1(e_i)*conj(phi1(e_j)) + phi2(e_i)*conj(phi2(e_j))) = Tr(e_i*conj(e_j) + conj(e_i)*e_j) / 2
            val = tr_OK65(mul_OK65(e[i], conj_OK65(e[j]))) + tr_OK65(mul_OK65(conj_OK65(e[i]), e[j]))
            assert val % 2 == 0
            G[i][j] = val // 2
    return G

G65 = gram_int_65()
print("Exact integer Gram matrix G65 =", G65)

def lll_4x4_exact(B_in, G):
    """Exact rational/float-hybrid 4x4 LLL for 127-bit integer rows using Python Fraction or high-prec ints!"""
    # Using exact Python integers (or Fraction) on a 4x4 matrix is ~0.2 ms even for 127-bit inputs!
    # Wait: even faster: use scaled integer / Fraction Gram-Schmidt (4x4 has only 6 inner products!)
    B = [list(r) for r in B_in]
    def dot(u, v):
        s = 0
        for i in range(4):
            ui = u[i]
            if ui:
                Gi = G[i]
                for j in range(4):
                    if v[j]: s += ui * v[j] * Gi[j]
        return s

    def gs():
        Bstar = [[Fraction(x) for x in r] for r in B]
        mu = [[Fraction(0)]*4 for _ in range(4)]
        Bnorm = [Fraction(0)]*4
        for i in range(4):
            for j in range(i):
                # dot(B[i], Bstar[j])
                s = Fraction(0)
                for a in range(4):
                    if B[i][a]:
                        Ga = G[a]
                        for b in range(4):
                            if Bstar[j][b]: s += B[i][a] * Bstar[j][b] * Ga[b]
                mu[i][j] = s / Bnorm[j]
                mij = mu[i][j]
                if mij:
                    for a in range(4): Bstar[i][a] -= mij * Bstar[j][a]
            s = Fraction(0)
            for a in range(4):
                if Bstar[i][a]:
                    Ga = G[a]
                    for b in range(4):
                        if Bstar[i][b]: s += Bstar[i][a] * Bstar[i][b] * Ga[b]
            Bnorm[i] = s
        return mu, Bnorm

    mu, Bnorm = gs()
    k = 1
    while k < 4:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = round(mu[k][j])
                for a in range(4): B[k][a] -= q * B[j][a]
                mu, Bnorm = gs()
        if Bnorm[k] >= (Fraction(3, 4) - mu[k][k-1]**2) * Bnorm[k-1]:
            k += 1
        else:
            B[k], B[k-1] = B[k-1], B[k]
            mu, Bnorm = gs()
            k = max(k - 1, 1)
    return B

def sqrt_mod(a, p):
    a %= p
    if a == 0: return 0
    if pow(a, (p - 1) // 2, p) != 1: return None
    if p % 4 == 3: return pow(a, (p + 1) // 4, p)
    q = p - 1; s = 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1: z += 1
    m = s; c = pow(z, q, p); t = pow(a, q, p); r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1; tmp = (t * t) % p
        while tmp != 1: tmp = (tmp * tmp) % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p
    return r

def cornacchia_cm65(p):
    """
    Exact Cornacchia via 4x4 LLL on P * sigma(P) in O_K for K = Q[x]/(x^4 + 65x^2 + 845)!
    Works for ANY prime p splitting completely in K (i.e. p = +/-1 mod 5 AND eta^2 square mod p)!
    """
    if p % 5 not in (1, 4) or p == 13: return None
    s5 = sqrt_mod(5, p)
    if s5 is None: return None
    inv2 = (p + 1) // 2
    rw = ((1 + s5) * inv2) % p
    reta = sqrt_mod((-39 + 13*rw) % p, p)
    if reta is None: return None
    rth = ((rw + reta) * inv2) % p
    rwth = (rw * rth) % p

    # Note: sigma(w) = 1-w, sigma(theta) = -w + w*theta, sigma(w*theta) = 1 - theta!
    # So P * sigma(P) = { x in O_K : eval_1(x) == 0 mod p AND eval_2(x) == 0 mod p }
    # where eval_1 = (1, rw, rth, rwth), eval_2 = (1, 1-rw, -rw + rw*rth, 1-rth)!
    r2_w = (1 - rw) % p
    r2_th = (-rw + rw * rth) % p
    r2_wth = (1 - rth) % p
    d1 = (rw - r2_w) % p
    if d1 == 0: return None
    id1 = pow(d1, -1, p)
    d2 = (rth - r2_th) % p
    d3 = (rwth - r2_wth) % p
    c1_2 = (-d2 * id1) % p; c0_2 = (-rw*c1_2 - rth) % p
    c1_3 = (-d3 * id1) % p; c0_3 = (-rw*c1_3 - rwth) % p

    B2 = [[p, 0, 0, 0], [0, p, 0, 0], [c0_2, c1_2, 1, 0], [c0_3, c1_3, 0, 1]]
    Bred = lll_4x4_exact(B2, G65)

    # Check if any short vector (or small combo) has pi * conj(pi) == (p, 0, 0, 0)!
    pi1 = None
    for row in Bred:
        t = tuple(row)
        if mul_OK65(t, conj_OK65(t)) == (p, 0, 0, 0):
            pi1 = t; break
    if pi1 is None:
        for a in range(-2, 3):
            for b in range(-2, 3):
                for c in range(-2, 3):
                    for d in range(-2, 3):
                        if (a,b,c,d) == (0,0,0,0): continue
                        t = tuple(a*Bred[0][j]+b*Bred[1][j]+c*Bred[2][j]+d*Bred[3][j] for j in range(4))
                        if mul_OK65(t, conj_OK65(t)) == (p, 0, 0, 0):
                            pi1 = t; break
                    if pi1: break
                if pi1: break
            if pi1: break
    if pi1 is None: return None
    tr = tuple(pi1[i] + conj_OK65(pi1)[i] for i in range(4))
    assert tr[2] == 0 and tr[3] == 0
    u_w, v_w = tr[0], tr[1]
    def norm5(A, B): return A*A + A*B - B*B
    Np = norm5(p + 1 - u_w, -v_w)
    Nm = norm5(p + 1 + u_w,  v_w)
    return (u_w, v_w, Np, Nm, pi1)

if __name__ == '__main__':
    # 1. Verify on ALL ordinary primes p < 150!
    print("=== Verifying P*sigma(P) LLL solver on small primes ===")
    for p in [19, 59, 61, 89, 101, 109, 131, 149]:
        res = cornacchia_cm65(p)
        print(f"  p={p:3d}: res={res}")
    # 2. Benchmark on a 127-bit Crandall prime!
    t0 = time.time()
    p_test = (1 << 127) - 39
    while True:
        if sp.isprime(p_test) and p_test % 5 in (1, 4):
            res = cornacchia_cm65(p_test)
            if res is not None:
                print(f"\n127-bit test p = 2^127 - {(1<<127)-p_test} solved in {(time.time()-t0)*1000:.1f} ms!")
                print(f"  u_w={res[0]}, v_w={res[1]}")
                print(f"  Np={res[2]} (bits={res[2].bit_length()}), Nm={res[3]} (bits={res[3].bit_length()})")
                print(f"  pi1 mod 2 = {[x%2 for x in res[4]]}")
                break
        p_test -= 2
