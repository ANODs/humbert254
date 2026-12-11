from obj1_point_counts import check_h5_mod
import sympy as sp

# Check primes 11..79 (sample or exact for <=47, random 20000 points for >47 to detect if >0 or =0!)
import random
rng = random.Random(1)
print(f"{'p':>3s} | {'p%5':>3s} | {'(-1/p)':>6s} {'(2/p)':>5s} {'(3/p)':>5s} {'(5/p)':>5s} | {'hits':>6s} | {'rate*p':>6s}")
for p in sp.primerange(11, 100):
    if p <= 37:
        cnt = 0
        for b in range(1, p):
            for c in range(1, p):
                for d in range(1, p):
                    if check_h5_mod(1, b, c, d, p): cnt += 1
        rate = cnt / (p * p)
    else:
        cnt = 0
        N = 40000
        for _ in range(N):
            b = rng.randrange(1, p); c = rng.randrange(1, p); d = rng.randrange(1, p)
            if check_h5_mod(1, b, c, d, p): cnt += 1
        rate = cnt * p / N
    def leg(a): return 1 if pow(a % p, (p-1)//2, p) == 1 else -1
    print(f"{p:3d} | {p%5:3d} | {leg(-1):6d} {leg(2):5d} {leg(3):5d} {leg(5):5d} | {cnt:6d} | {rate:6.2f}")
