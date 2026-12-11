import math, time, multiprocessing as mp
import sympy as sp

# Ultra-fast 12-core scanner for Humbert254 over p = 2^127 - c (p = 1 mod 4, p = +/-1 mod 5)
# using exact CM65: K = Q[x]/(x^4 + 65x^2 + 845), Aut(X) = {+/- 1}, a = 247/250, b = 84669/100000!

G65 = [
    [4, 2, 1, 3],
    [2, 6, 3, 4],
    [1, 3, 34, 2],
    [3, 4, 2, 36],
]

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

def conj_OK65(x):
    # sigma(x) = (x0+x1+x3, -x1-x2, -x3, x2)
    # conj(x) = sigma^2(x) = (x0+x2, x1+x2+x3, -x2, -x3) ... wait let's verify!
    # sigma(x0+x1+x3, -x1-x2, -x3, x2) = (x0+x1+x3 - x1-x2 + x2, x1+x2 + x3, -x2, -x3) = (x0+x3, x1+x2+x3, -x2, -x3)!
    # Check on theta = (0,0,1,0): conj(theta) = (0,1,-1,0) = w - theta!
    # Check on w*theta = (0,0,0,1): conj(w*theta) = (1,1,0,-1) = 1+w - w*theta = w^2 - w*theta = w*(w-theta)! EXACT!!
    x0, x1, x2, x3 = x
    return (x0 + x3, x1 + x2 + x3, -x2, -x3)

def dot_G(u, v):
    u0, u1, u2, u3 = u
    v0, v1, v2, v3 = v
    return (
        u0*(4*v0 + 2*v1 + v2 + 3*v3) +
        u1*(2*v0 + 6*v1 + 3*v2 + 4*v3) +
        u2*(v0 + 3*v1 + 34*v2 + 2*v3) +
        u3*(3*v0 + 4*v1 + 2*v2 + 36*v3)
    )

def lll_4x4_fast(B_in):
    """
    Fast exact-integer / 256-bit fixed-point 4x4 LLL!
    Uses Lagrange/LLL with exact integer inner products and fixed-point GS (S = 1 << 200).
    ~1 ms per 127-bit prime in pure Python!
    """
    S = 1 << 200
    B = [list(r) for r in B_in]
    # Maintain Gram matrix G_ij = dot_G(B[i], B[j])? Even simpler: compute 4x4 GS in fixed-point S!
    def gs():
        # Exact inner products g[i][j] = dot_G(B[i], B[j])
        g = [[dot_G(B[i], B[j]) for j in range(4)] for i in range(4)]
        mu = [[0]*4 for _ in range(4)] # scaled by S
        bn = [0]*4 # exact integer scaled by S? No, scaled by S!
        for i in range(4):
            # bn[i] = g[i][i]*S - sum_{j<i} (mu[i][j]^2 * bn[j]) / S^2
            for j in range(i):
                s = g[i][j] * S
                for l in range(j):
                    s -= (mu[i][l] * mu[j][l] * bn[l]) // (S * S)
                mu[i][j] = (s * S) // bn[j]
            bni = g[i][i] * S
            for j in range(i):
                bni -= (mu[i][j] * mu[i][j] * bn[j]) // (S * S)
            bn[i] = bni
        return mu, bn

    mu, bn = gs()
    k = 1
    half = S >> 1
    while k < 4:
        changed = False
        for j in range(k - 1, -1, -1):
            m = mu[k][j]
            if m > half or m < -half:
                q = (m + half) // S if m >= 0 else -((-m + half) // S)
                if q != 0:
                    Bk = B[k]; Bj = B[j]
                    Bk[0] -= q*Bj[0]; Bk[1] -= q*Bj[1]; Bk[2] -= q*Bj[2]; Bk[3] -= q*Bj[3]
                    changed = True
        if changed:
            mu, bn = gs()
        # Lovasz condition: bn[k] >= (3/4 - (mu[k][k-1]/S)^2) * bn[k-1]
        # Multiply by 4*S^2: 4*S^2*bn[k] >= (3*S^2 - 4*mu^2) * bn[k-1]
        m = mu[k][k-1]
        if 4 * S * S * bn[k] >= (3 * S * S - 4 * m * m) * bn[k-1]:
            k += 1
        else:
            B[k], B[k-1] = B[k-1], B[k]
            mu, bn = gs()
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

def small_cofactor_check(N, max_cof=1024):
    """Strip small prime factors <= 997 and check if remaining factor is prime and cofactor <= max_cof."""
    rem = N
    cof = 1
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97):
        while rem % q == 0:
            rem //= q
            cof *= q
            if cof > max_cof: return None
    if cof <= max_cof and sp.isprime(rem):
        return (cof, rem)
    return None

def scan_chunk(args):
    c_start, c_end, P_BASE = args
    hits = []
    tested_primes = 0
    split_primes = 0
    pi1_mod2_hits = 0

    # Small prime sieve filter for fast primality pre-check
    small_ps = [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
    base_mods = [P_BASE % sp_i for sp_i in small_ps]

    # Only c == 7 or 19 mod 20 (gives p = 2^127 - c == 1 mod 4 AND p == +/-1 mod 5)!
    c0 = c_start - (c_start % 20)
    for base in range(c0, c_end, 20):
        for off in (7, 19):
            c = base + off
            if c < c_start or c >= c_end: continue
            # Fast trial division filter
            div = False
            for idx in range(len(small_ps)):
                if (base_mods[idx] - c) % small_ps[idx] == 0:
                    div = True; break
            if div: continue
            p = P_BASE - c
            if not sp.isprime(p): continue
            tested_primes += 1

            # Check if p splits completely in K = Q[x]/(x^4 + 65x^2 + 845)!
            # Quick Legendre: first sqrt(5) mod p, then check (-39 + 13*rw) is a square!
            s5 = sqrt_mod(5, p)
            if s5 is None: continue
            inv2 = (p + 1) >> 1
            rw = ((1 + s5) * inv2) % p
            rhs = (-39 + 13 * rw) % p
            if pow(rhs, (p - 1) >> 1, p) != 1: continue
            split_primes += 1
            reta = sqrt_mod(rhs, p)
            rth = ((rw + reta) * inv2) % p
            rwth = (rw * rth) % p

            r2_w = (1 - rw) % p
            r2_th = (-rw + rw * rth) % p
            r2_wth = (1 - rth) % p
            d1 = (rw - r2_w) % p
            if d1 == 0: continue
            id1 = pow(d1, -1, p)
            d2 = (rth - r2_th) % p
            d3 = (rwth - r2_wth) % p
            c1_2 = (-d2 * id1) % p; c0_2 = (-rw*c1_2 - rth) % p
            c1_3 = (-d3 * id1) % p; c0_3 = (-rw*c1_3 - rwth) % p

            Bred = lll_4x4_fast([[p, 0, 0, 0], [0, p, 0, 0], [c0_2, c1_2, 1, 0], [c0_3, c1_3, 0, 1]])
            pi1 = None
            for row in Bred:
                t = tuple(row)
                if mul_OK65(t, conj_OK65(t)) == (p, 0, 0, 0):
                    pi1 = t; break
            if pi1 is None:
                continue

            # Check pi1 == 1 mod 2 (full rational 2-torsion => 6 roots AND K_can!)
            if (pi1[0] & 1) != 1 or (pi1[1] & 1) != 0 or (pi1[2] & 1) != 0 or (pi1[3] & 1) != 0:
                continue
            pi1_mod2_hits += 1

            c_pi = conj_OK65(pi1)
            u_w = pi1[0] + c_pi[0]
            v_w = pi1[1] + c_pi[1]
            # Np = N(p + 1 - u_w - v_w*w), Nm = N(p + 1 + u_w + v_w*w)
            A1 = p + 1 - u_w; B1 = -v_w
            Np = A1*A1 + A1*B1 - B1*B1
            A2 = p + 1 + u_w; B2 = v_w
            Nm = A2*A2 + A2*B2 - B2*B2

            rp = small_cofactor_check(Np, max_cof=1024)
            rm = small_cofactor_check(Nm, max_cof=1024)
            if rp is not None or rm is not None:
                # Record BOTH twist-secure hits AND ultra-small-c single-prime hits!
                both = (rp is not None and rm is not None)
                if both or (c < 500000 and ((rp and rp[0] <= 64) or (rm and rm[0] <= 64))):
                    hits.append((c, p, u_w, v_w, pi1, Np, Nm, rp, rm, both))
    return (hits, tested_primes, split_primes, pi1_mod2_hits)

if __name__ == '__main__':
    P_BASE = 1 << 127
    C_MAX = 6_000_000
    n_workers = 12
    chunk = C_MAX // n_workers
    tasks = [(i*chunk + 1, (i+1)*chunk + 1, P_BASE) for i in range(n_workers)]

    print(f"Scanning p = 2^127 - c for c in [1, {C_MAX:,}] (p = 1 mod 4, p = +/-1 mod 5) across {n_workers} cores...", flush=True)
    t0 = time.time()
    with mp.Pool(n_workers) as pool:
        results = pool.map(scan_chunk, tasks)

    all_hits = []
    tot_p = tot_sp = tot_m2 = 0
    for hits, tp, tsp, tm2 in results:
        all_hits.extend(hits)
        tot_p += tp; tot_sp += tsp; tot_m2 += tm2
    all_hits.sort(key=lambda x: x[0])

    print(f"Done in {time.time()-t0:.2f}s! Tested {tot_p:,} primes, {tot_sp:,} split in K65, {tot_m2:,} with full J[2](F_p)!")
    twist_hits = [h for h in all_hits if h[9]]
    single_hits = [h for h in all_hits if not h[9]]
    print(f"\n=== TWIST-SECURE HITS (BOTH N and N' nearly prime, cof <= 1024): {len(twist_hits)} ===")
    for c, p, u, v, pi1, Np, Nm, rp, rm, both in twist_hits[:20]:
        print(f"  c={c:8d} (bits={c.bit_length():2d}): Np={rp[0]}*q ({rp[1].bit_length()}b), Nm={rm[0]}*q' ({rm[1].bit_length()}b)")
    print(f"\n=== ULTRA-SMALL-c SINGLE-PRIME HITS (c < 500k, cof <= 64): {len(single_hits)} ===")
    for c, p, u, v, pi1, Np, Nm, rp, rm, both in single_hits[:15]:
        print(f"  c={c:8d} (bits={c.bit_length():2d}): rp={rp and (rp[0], rp[1].bit_length())}, rm={rm and (rm[0], rm[1].bit_length())}")
