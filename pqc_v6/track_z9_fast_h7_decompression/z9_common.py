"""
z9_common.py — Zero-dependency pure-Python helpers for Track Z9:
  - Fp2Any (for any p == 3 mod 4)
  - Exact Z6 integer polynomial bases: W_10 (72), W_11^new (216), V_12^Heis (48), V_12^diag (63)
  - check_full10, step_h7, real P130_C11 / P194_C19 / F_{131^2} test vectors.
"""
import json
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import comb, gcd

sys.path.insert(0, "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z6_h7_ideal_deg11_12")
from seeds_d11_d12 import D12_F21_SEEDS, H11_C3_SEEDS, K12_HEIS_SEEDS

J = range(8)
R = range(3)
ALPHA = (0, 2, 4, 6, 5, 7, 1, 3)
GAL = (0, 3, 4, 7, 6, 5, 2, 1)
PIG = (0, 3, 5, 6, 2, 1, 7, 4)

PHASE_TABLE = [
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 2, 1, 2, 3, 2, 1],
    [0, 3, 1, 0, 2, 3, 3, 0],
    [0, 0, 3, 1, 0, 2, 1, 1],
    [0, 2, 2, 2, 3, 1, 1, 1],
    [0, 3, 0, 3, 1, 0, 3, 2],
    [0, 1, 3, 2, 1, 0, 0, 1],
    [0, 2, 1, 3, 3, 3, 2, 2],
]

P0_SEEDS = [
    (1, (2, 4, 0, 0, 0, 4, 0, 0)),
    (2, (3, 3, 0, 0, 1, 1, 2, 0)),
    (2, (2, 3, 0, 1, 2, 1, 0, 1)),
    (-2, (1, 5, 0, 0, 1, 1, 0, 2)),
    (-2, (1, 4, 1, 0, 1, 2, 1, 0)),
    (2, (1, 3, 2, 0, 3, 1, 0, 0)),
    (6, (0, 3, 0, 1, 1, 2, 1, 2)),
]


def A_fn(x):
    a, b, c = x
    return (c, a + 2 * c, b - c)


def G_fn(x):
    a, b, c = x
    return (a - b + 2 * c, -a + 2 * b - 3 * c, 2 * a - 3 * b + 6 * c)


def Q_fn(x):
    return tuple(sum(i * j for i, j in zip(x, G_fn(y))) for y in (x, A_fn(x), A_fn(A_fn(x))))


BITS = [tuple((a >> j) & 1 for j in R) for a in J]
WEIGHTS = [Q_fn(x) for x in BITS]


@lru_cache(None)
def weight(e):
    return tuple(sum(e[j] * WEIGHTS[j][k] for j in J) % 4 for k in R)


def perm(e, p):
    z = [0] * 8
    for j in J:
        z[p[j]] = e[j]
    return tuple(z)


def shift_mon(e, c):
    z = [0] * 8
    for j in J:
        z[j ^ c] = e[j]
    return tuple(z)


def prim_poly(d):
    d = {e: c for e, c in d.items() if c}
    g = 0
    for c in d.values():
        g = gcd(g, abs(c))
    return {e: c // g for e, c in d.items()} if g > 1 else d


def diff(x, y):
    r = Counter(x)
    r.subtract(y)
    return {e: c for e, c in r.items() if c}


@lru_cache(None)
def butterfly(a, b):
    co = Counter()
    for i in range(a + 1):
        for j in range(b + 1):
            co[i + j] += comb(a, i) * comb(b, j) * (-1) ** j
    return tuple((a + b - t, t, k) for t, k in co.items() if k)


def applyS(f):
    h = {perm(e, PIG): c for e, c in f.items() if c}
    for step in (1, 2, 4):
        for i in J:
            if i & step:
                continue
            j = i + step
            nxt = defaultdict(int)
            for e, c in h.items():
                v = list(e)
                for a, b, k in butterfly(e[i], e[j]):
                    v[i], v[j] = a, b
                    nxt[tuple(v)] += k * c
            h = {e: c for e, c in nxt.items() if c}
    return h


def split_wt(f):
    blocks = defaultdict(dict)
    for e, c in f.items():
        if c:
            blocks[weight(e)][e] = c
    return blocks


def build_Q_rref(polys):
    pivs = {}
    selected = []
    for idx, poly in enumerate(polys):
        cur = {e: Fraction(c) for e, c in poly.items() if c}
        while cur:
            lead = min(cur.keys())
            c = cur[lead]
            if lead not in pivs:
                inv = Fraction(1) / c
                pivs[lead] = {k: v * inv for k, v in cur.items()}
                selected.append(idx)
                break
            pv = pivs[lead]
            for k, v in pv.items():
                nv = cur.get(k, Fraction(0)) - c * v
                if nv:
                    cur[k] = nv
                elif k in cur:
                    del cur[k]
    return pivs, selected


def close_under_S_Q(seed, wt0):
    pivs_Q = defaultdict(dict)
    basis_Z = defaultdict(list)
    queue = []

    def try_add(poly, wt):
        poly = prim_poly(poly)
        cur = {e: Fraction(c) for e, c in poly.items() if c}
        pv = pivs_Q[wt]
        while cur:
            lead = min(cur.keys())
            c = cur[lead]
            if lead not in pv:
                inv = Fraction(1) / c
                pv[lead] = {k: v * inv for k, v in cur.items()}
                basis_Z[wt].append(poly)
                queue.append((wt, poly))
                return True
            row = pv[lead]
            for k, v in row.items():
                nv = cur.get(k, Fraction(0)) - c * v
                if nv:
                    cur[k] = nv
                elif k in cur:
                    del cur[k]
        return False

    try_add(seed, wt0)
    while queue:
        batch = list(queue)
        queue.clear()
        for _, poly in batch:
            for wt2, bp in split_wt(applyS(poly)).items():
                try_add(bp, wt2)
    return basis_Z


def build_p012():
    P0 = Counter()
    for c, e in P0_SEEDS:
        cur = e
        for _ in range(7):
            P0[cur] += c
            cur = perm(cur, ALPHA)
    P0 = dict(P0)
    P1 = {perm(e, GAL): c for e, c in P0.items()}
    P2 = {perm(e, GAL): c for e, c in P1.items()}
    return P0, P1, P2


P0_POLY, P1_POLY, P2_POLY = build_p012()


def build_z6_bases(verbose=True):
    t0 = time.perf_counter()
    F1, F2 = diff(P0_POLY, P1_POLY), diff(P1_POLY, P2_POLY)
    F3, F4 = applyS(F1), applyS(F2)
    B10, C10 = split_wt(F3), split_wt(F4)
    W10 = []
    for wt in sorted(B10):
        W10.extend([prim_poly(B10[wt]), prim_poly(C10[wt])])
    assert len(W10) == 72

    H11 = {}
    for c, e in H11_C3_SEEDS:
        cur = e
        for _ in range(3):
            H11[cur] = c
            cur = perm(cur, GAL)
    by_old11 = defaultdict(list)
    for j in J:
        for h in W10:
            mh = {tuple(e[t] + (1 if t == j else 0) for t in J): c for e, c in h.items()}
            by_old11[weight(next(iter(mh)))].append(mh)
    orb11_w0 = []
    cur = H11
    for _ in range(6):
        orb11_w0.append(cur)
        cur = {perm(e, ALPHA): c for e, c in cur.items()}
    by_new11_raw = defaultdict(list)
    for h in orb11_w0:
        for wt, bp in split_wt(applyS(h)).items():
            by_new11_raw[wt].append(prim_poly(bp))
    W11_new = []
    for wt in sorted(by_old11):
        old_l = by_old11[wt]
        cand = old_l + (orb11_w0 if wt == (0, 0, 0) else []) + by_new11_raw[wt]
        _, sel = build_Q_rref(cand)
        W11_new.extend([cand[i] for i in sel if i >= len(old_l)])
    assert len(W11_new) == 216

    K12 = {}
    for c, e in K12_HEIS_SEEDS:
        for s in J:
            K12[shift_mon(e, s)] = c
    V12_heis_map = close_under_S_Q(K12, (2, 2, 0))
    V12_heis = [h for wt in sorted(V12_heis_map) for h in V12_heis_map[wt]]
    assert len(V12_heis) == 48

    D12 = {}
    for c, e in D12_F21_SEEDS:
        cur = e
        for _ in range(3):
            c2 = cur
            for _ in range(7):
                D12[c2] = c
                c2 = perm(c2, ALPHA)
            cur = perm(cur, GAL)
    V12_diag_map = close_under_S_Q(D12, (0, 0, 0))
    V12_diag = [h for wt in sorted(V12_diag_map) for h in V12_diag_map[wt]]
    assert len(V12_diag) == 63

    if verbose:
        print(f"Built Z6 exact integer bases in {time.perf_counter()-t0:.2f}s: "
              f"W10={len(W10)}, W11_new={len(W11_new)}, V12_heis={len(V12_heis)}, V12_diag={len(V12_diag)}")
    return W10, W11_new, V12_heis, V12_diag


class Fp2Any:
    def __init__(self, p):
        assert p % 4 == 3, f"Need p == 3 (mod 4), got {p % 4}"
        self.p = p
        self.zero = (0, 0)
        self.one = (1, 0)
        self.inv2 = (p + 1) // 2
        self.sqrt_exp = (p + 1) // 4

    def is_zero(self, a):
        return a[0] == 0 and a[1] == 0

    def add(self, a, b):
        return ((a[0] + b[0]) % self.p, (a[1] + b[1]) % self.p)

    def sub(self, a, b):
        return ((a[0] - b[0]) % self.p, (a[1] - b[1]) % self.p)

    def neg(self, a):
        return ((-a[0]) % self.p, (-a[1]) % self.p)

    def mul(self, a, b):
        return ((a[0] * b[0] - a[1] * b[1]) % self.p, (a[0] * b[1] + a[1] * b[0]) % self.p)

    def sqr(self, a):
        return ((a[0] * a[0] - a[1] * a[1]) % self.p, (2 * a[0] * a[1]) % self.p)

    def mul_i(self, a, c):
        return ((a[0] * c) % self.p, (a[1] * c) % self.p)

    def mul_phase(self, a, q):
        q &= 3
        if q == 0:
            return a
        if q == 1:
            return ((-a[1]) % self.p, a[0])
        if q == 2:
            return ((-a[0]) % self.p, (-a[1]) % self.p)
        return (a[1], (-a[0]) % self.p)

    def inv(self, a):
        n = (a[0] * a[0] + a[1] * a[1]) % self.p
        inv_n = pow(n, -1, self.p)
        return ((a[0] * inv_n) % self.p, (-a[1] * inv_n) % self.p)

    def div(self, a, b):
        return self.mul(a, self.inv(b))

    def fp_sqrt(self, x):
        x %= self.p
        if x == 0:
            return 0
        r = pow(x, self.sqrt_exp, self.p)
        return r if (r * r) % self.p == x else None

    def sqrt(self, a):
        if a == (0, 0):
            return (0, 0)
        if a[1] == 0:
            r = self.fp_sqrt(a[0])
            if r is not None:
                return (r, 0)
            r = self.fp_sqrt((-a[0]) % self.p)
            return (0, r) if r is not None else None
        d = self.fp_sqrt((a[0] * a[0] + a[1] * a[1]) % self.p)
        if d is None:
            return None
        x = self.fp_sqrt(((a[0] + d) * self.inv2) % self.p)
        if x is None:
            x = self.fp_sqrt(((a[0] - d) * self.inv2) % self.p)
        if x is None:
            return None
        y = (a[1] * pow((2 * x) % self.p, -1, self.p)) % self.p
        res = (x, y)
        neg = self.neg(res)
        return res if res <= neg else neg


def wht8(F, v):
    a = list(v)
    for s in (1, 2, 4):
        for i in range(0, 8, 2 * s):
            for j in range(i, i + s):
                u, w = a[j], a[j + s]
                a[j] = F.add(u, w)
                a[j + s] = F.sub(u, w)
    return a


def eval_poly_fp2(F, poly, u):
    p = F.p
    pws = [[F.one] * 13 for _ in range(8)]
    for k in range(8):
        for e in range(1, 13):
            pws[k][e] = F.mul(pws[k][e - 1], u[k])
    s0 = s1 = 0
    for m, cf in poly.items():
        pr = F.one
        for k in range(8):
            if m[k]:
                pr = F.mul(pr, pws[k][m[k]])
        s0 += cf * pr[0]
        s1 += cf * pr[1]
    return (s0 % p, s1 % p)


def eval_p012(F, u):
    p = F.p
    pws = [[F.one] * 6 for _ in range(8)]
    for k in range(8):
        for e in range(1, 6):
            pws[k][e] = F.mul(pws[k][e - 1], u[k])
    out = []
    for poly in (P0_POLY, P1_POLY, P2_POLY):
        s0 = s1 = 0
        for m, cf in poly.items():
            pr = F.one
            for k in range(8):
                if m[k]:
                    pr = F.mul(pr, pws[k][m[k]])
            s0 += cf * pr[0]
            s1 += cf * pr[1]
        out.append((s0 % p, s1 % p))
    return tuple(out)


def check_full10(F, u):
    v0, v1, v2 = eval_p012(F, u)
    if not (v0 == v1 == v2):
        return False
    for b in (0, 1, 2, 4):
        tu = [F.mul_phase(u[a], PHASE_TABLE[b][a]) for a in range(8)]
        ht = wht8(F, tu)
        st = [ht[PIG[k]] for k in range(8)]
        w0, w1, w2 = eval_p012(F, st)
        if not (w0 == w1 == w2):
            return False
    return True


def norm_proj8(F, u):
    lead = next(i for i in range(8) if not F.is_zero(u[i]))
    if u[lead] == F.one:
        return tuple(u)
    inv_l = F.inv(u[lead])
    return tuple(F.mul(x, inv_l) for x in u)


def step_h7(F, u, b, full_filter=False):
    tu = [F.mul_phase(u[a], PHASE_TABLE[b][a]) for a in range(8)]
    u2 = wht8(F, [F.sqr(x) for x in wht8(F, tu)])
    lead = next((a for a in range(8) if not F.is_zero(u2[a])), None)
    if lead is None:
        return None
    inv_l = F.inv(u2[lead])
    r = [
        F.one if a == lead else (F.zero if F.is_zero(u2[a]) else F.sqrt(F.mul(u2[a], inv_l)))
        for a in range(8)
    ]
    if any(x is None for x in r):
        return None
    cands = []
    for s in range(16):
        c = list(r)
        if s & 1:
            c[3] = F.neg(c[3])
        if s & 2:
            c[5] = F.neg(c[5])
        if s & 4:
            c[6] = F.neg(c[6])
        if s & 8:
            c[7] = F.neg(c[7])
        v0, v1, v2 = eval_p012(F, c)
        if v0 == v1 == v2 and (not full_filter or check_full10(F, c)):
            cands.append(tuple(c))
    return cands[0] if len(cands) == 1 else (cands[0] if (full_filter and cands) else None)


def get_smooth_f131_pts(n=3, seed=2026):
    F131 = Fp2Any(131)
    rng = random.Random(seed)
    pts = []
    while len(pts) < n:
        t = (rng.randrange(1, 131), rng.randrange(1, 131))
        t2 = F131.sqr(t)
        t3 = F131.mul(t2, t)
        u = (F131.one, t, t2, t, t2, t3, t2, t)
        u1 = step_h7(F131, u, rng.randrange(2, 8), True)
        if not u1:
            continue
        u2 = step_h7(F131, u1, rng.randrange(0, 8), True)
        if not u2:
            continue
        u3 = step_h7(F131, u2, rng.randrange(0, 8), False)
        if u3 and all(not F131.is_zero(x) for x in u3) and check_full10(F131, u3):
            pt = norm_proj8(F131, u3)
            if pt not in pts:
                pts.append(pt)
    return F131, pts


def load_real_crypto_curves():
    vec_path = "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_u_genus3_6dkani_and_higher_g/output/kani6d_vectors_p130_p192.json"
    vecs = json.load(open(vec_path))
    out = {}
    for key_id in ("P130_C11", "P194_C19"):
        vd = vecs[key_id]
        p_c = int(vd["p_hex"], 16)
        F_c = Fp2Any(p_c)
        out[key_id] = (F_c, {})
        for lbl in ("u_pk", "u_auxp", "u_ch_aligned"):
            u_raw = tuple(
                (int.from_bytes(bytes.fromhex(a), "little"), int.from_bytes(bytes.fromhex(b), "little"))
                for a, b in vd[lbl]
            )
            out[key_id][1][lbl] = norm_proj8(F_c, u_raw)
    return out


def shifts_of_deg4(d):
    return [
        (a, b, c, d - a - b - c)
        for a in range(d + 1)
        for b in range(d - a + 1)
        for c in range(d - a - b + 1)
    ]
