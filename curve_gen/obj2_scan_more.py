import time, multiprocessing as mp, sympy as sp
from obj2_scan_cm65_127bit import scan_chunk, small_cofactor_check, mul_OK65, conj_OK65, lll_4x4_fast, sqrt_mod

# First check twist of c = 4299, 14199, 112299, 411859, 4076047!
P_BASE = 1 << 127
def check_one_c(c):
    p = P_BASE - c
    s5 = sqrt_mod(5, p); inv2 = (p+1)>>1; rw = ((1+s5)*inv2)%p
    reta = sqrt_mod((-39+13*rw)%p, p); rth = ((rw+reta)*inv2)%p; rwth = (rw*rth)%p
    r2_w = (1-rw)%p; r2_th = (-rw+rw*rth)%p; r2_wth = (1-rth)%p
    id1 = pow((rw-r2_w)%p, -1, p)
    c1_2 = (-(rth-r2_th)*id1)%p; c0_2 = (-rw*c1_2 - rth)%p
    c1_3 = (-(rwth-r2_wth)*id1)%p; c0_3 = (-rw*c1_3 - rwth)%p
    Bred = lll_4x4_fast([[p,0,0,0],[0,p,0,0],[c0_2,c1_2,1,0],[c0_3,c1_3,0,1]])
    pi1 = next(tuple(r) for r in Bred if mul_OK65(tuple(r), conj_OK65(tuple(r))) == (p,0,0,0))
    c_pi = conj_OK65(pi1); u_w = pi1[0]+c_pi[0]; v_w = pi1[1]+c_pi[1]
    Np = (p+1-u_w)**2 - (p+1-u_w)*v_w - v_w**2
    Nm = (p+1+u_w)**2 + (p+1+u_w)*v_w - v_w**2
    # Trial divide up to 10^5
    def fac_small(N):
        rem = N; cof = 1; facs = []
        for q in sp.primerange(2, 100000):
            while rem % q == 0: rem //= q; cof *= q; facs.append(q)
        return (cof, rem, sp.isprime(rem), facs)
    fp = fac_small(Np); fm = fac_small(Nm)
    print(f"c={c:8d}: Np = {fp[0]} * ({fp[1].bit_length()}b prime={fp[2]}) {fp[3]}")
    print(f"            Nm = {fm[0]} * ({fm[1].bit_length()}b prime={fm[2]}) {fm[3]}")

if __name__ == '__main__':
    print("=== Checking factorizations of best small-c hits ===")
    for c in [4299, 14199, 112299, 411859, 4076047]:
        check_one_c(c)

    # Scan c in [6_000_001, 24_000_000] across 12 cores for twist-secure hits with small cofactors!
    C_LO, C_HI = 6_000_001, 24_000_001
    n_workers = 12
    chunk = (C_HI - C_LO) // n_workers
    tasks = [(C_LO + i*chunk, C_LO + (i+1)*chunk, P_BASE) for i in range(n_workers)]
    print(f"\nScanning c in [{C_LO:,}, {C_HI:,}] across 12 cores...", flush=True)
    t0 = time.time()
    with mp.Pool(n_workers) as pool:
        results = pool.map(scan_chunk, tasks)

    twist_hits = []
    for hits, tp, tsp, tm2 in results:
        for h in hits:
            if h[9]: twist_hits.append(h)
    twist_hits.sort(key=lambda x: min(x[7][0], x[8][0]) * 10000 + max(x[7][0], x[8][0]))
    print(f"Done in {time.time()-t0:.2f}s! Found {len(twist_hits)} twist-secure hits:")
    for c, p, u, v, pi1, Np, Nm, rp, rm, both in twist_hits:
        print(f"  c={c:8d} ({c.bit_length():2d}b): Np={rp[0]:4d}*q ({rp[1].bit_length()}b), Nm={rm[0]:4d}*q' ({rm[1].bit_length()}b)")
