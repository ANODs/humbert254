#!/usr/bin/env python3
"""
Track Z9:
  1. Measure exact Two-Stage Markowitz mul count for W_10 ODD cap=11 (656 x 784) & W_10+W_11+V_12
     ODD cap=11 (660 x 784) for our complete honest comparison table.
  2. Dump explicit 8-var exact-Z polynomials for all 133 equations (132 I_13 + 1 I_14) to
     output/z9_133x197_polys.txt for C++17 Borisov-Gunnells 4*Tr(v*eta)<=22 8-cusp certification!
"""
import time
from collections import defaultdict
from reconstruct_and_verify_133x197 import (
    reconstruct_i13_all,
    reconstruct_i14_b26,
)
from z9_common import (
    Fp2Any,
    build_z6_bases,
    get_smooth_f131_pts,
    shifts_of_deg4,
)


def measure_markowitz_w10_odd11():
    W10, W11_new, V12_heis, V12_diag = build_z6_bases(verbose=False)
    F, pts = get_smooth_f131_pts(n=1)
    c3 = pts[0][1:4]
    p = F.p

    cols = []
    for dg in (11, 9, 7, 5, 3, 1):
        cols.extend(shifts_of_deg4(dg))
    c2i = {m: i for i, m in enumerate(cols)}
    hi_cols = {i for i, m in enumerate(cols) if sum(m) >= 9}
    lo_cols = {i for i, m in enumerate(cols) if sum(m) <= 7}

    pws = [[F.one] * 13 for _ in range(3)]
    for k in range(3):
        for e in range(1, 13):
            pws[k][e] = F.mul(pws[k][e - 1], c3[k])

    for label, pset in [("W10 only (ODD cap=11)", W10), ("W10+W11+V12h+V12d (ODD cap=11)", W10 + W11_new + V12_heis + V12_diag)]:
        rows = []
        for poly in pset:
            by_k4 = defaultdict(lambda: [0, 0])
            for m, cf in poly.items():
                v = F.mul(F.mul(pws[0][m[1]], pws[1][m[2]]), pws[2][m[3]])
                a = by_k4[(m[4], m[5], m[6], m[7])]
                a[0] += cf * v[0]
                a[1] += cf * v[1]
            base = {k: (v[0] % p, v[1] % p) for k, v in by_k4.items() if (v[0] % p) or (v[1] % p)}
            if not base:
                continue
            f_par = sum(next(iter(base.keys()))) & 1
            md = max(sum(k) for k in base)
            if md > 11:
                continue
            start_sd = 0 if f_par == 1 else 1
            for sd in range(start_sd, 11 - md + 1, 2):
                for sh in shifts_of_deg4(sd):
                    rows.append({c2i[(k[0]+sh[0], k[1]+sh[1], k[2]+sh[2], k[3]+sh[3])]: val for k, val in base.items()})

        order_low = sorted(range(len(rows)), key=lambda i: (-min(rows[i].keys()), len(rows[i])))
        pivs_ref = {}
        used = []
        for ri in order_low:
            row = dict(rows[ri])
            while row:
                c = min(row.keys())
                if c in pivs_ref:
                    f0, f1 = row.pop(c)
                    for jc, (b0, b1) in pivs_ref[c].items():
                        p0 = (f0 * b0 - f1 * b1) % p
                        p1 = (f0 * b1 + f1 * b0) % p
                        cur = row.get(jc)
                        if cur is None:
                            row[jc] = ((-p0) % p, (-p1) % p)
                        else:
                            n0, n1 = (cur[0] - p0) % p, (cur[1] - p1) % p
                            if n0 or n1: row[jc] = (n0, n1)
                            else: del row[jc]
                else:
                    iv = F.inv(row.pop(c))
                    pivs_ref[c] = {jc: F.mul(v, iv) for jc, v in row.items()}
                    used.append(ri)
                    break
        b64 = sorted(c for c in lo_cols if c not in pivs_ref)
        b64_set = set(b64)
        assert len(b64) == 64

        active = {i: dict(rows[ri]) for i, ri in enumerate(used)}
        col_rows = defaultdict(set)
        for ri, r in active.items():
            for c in r:
                col_rows[c].add(ri)

        def run_stage(allowed):
            muls = 0
            out = []
            while True:
                best_sc = 10**18
                best_rc = None
                for c in allowed:
                    rs = col_rows.get(c)
                    if not rs: continue
                    cd = len(rs)
                    if cd - 1 > best_sc: continue
                    mr = min(rs, key=lambda ri: len(active[ri]))
                    sc = (cd - 1) * (len(active[mr]) - 1)
                    if sc < best_sc:
                        best_sc = sc; best_rc = (mr, c)
                        if sc == 0: break
                if best_rc is None: break
                pr, pc = best_rc
                prow = active.pop(pr)
                for c in prow: col_rows[c].discard(pr)
                iv = F.inv(prow.pop(pc))
                pnorm = {jc: F.mul(v, iv) for jc, v in prow.items()}
                muls += len(pnorm)
                out.append((pc, pnorm))
                for tr in list(col_rows.pop(pc, ())):
                    trow = active[tr]
                    f0, f1 = trow.pop(pc)
                    for jc, (b0, b1) in pnorm.items():
                        p0 = (f0 * b0 - f1 * b1) % p
                        p1 = (f0 * b1 + f1 * b0) % p
                        muls += 1
                        cur = trow.get(jc)
                        if cur is None:
                            trow[jc] = ((-p0) % p, (-p1) % p); col_rows[jc].add(tr)
                        else:
                            n0, n1 = (cur[0] - p0) % p, (cur[1] - p1) % p
                            if n0 or n1: trow[jc] = (n0, n1)
                            else: del trow[jc]; col_rows[jc].discard(tr)
            return muls, out

        m1, hp = run_stage(hi_cols)
        m2, lp = run_stage(lo_cols - b64_set)
        # Backsub
        b2idx = {c: i for i, c in enumerate(b64)}
        nf = {c: [F.one if k == b2idx[c] else F.zero for k in range(64)] for c in b64}
        m3 = 0
        for pc, pnorm in reversed(lp):
            v = [F.zero] * 64
            for jc, pv in pnorm.items():
                nj = nf[jc]
                for k in range(64):
                    if nj[k] != (0, 0):
                        v[k] = F.sub(v[k], F.mul(pv, nj[k]))
                        m3 += 1
            nf[pc] = v
        print(f"  [{label:<32s}] rk={len(used)}/784 (S1={len(hp)} + S2={len(lp)}) | muls: S1={m1:,} + S2={m2:,} + BS={m3:,} = TOTAL {m1+m2+m3:,} (+ {len(used)} invs)")


def dump_133_polys():
    p14 = reconstruct_i14_b26()
    i13_list = reconstruct_i13_all()
    F131, pts131 = get_smooth_f131_pts(n=1)
    pure7 = {(7, 0, 0, 0), (0, 7, 0, 0), (0, 0, 7, 0), (0, 0, 0, 7)}
    cols196 = [m for dg in (7, 5, 3, 1) for m in shifts_of_deg4(dg) if m not in pure7]
    c2i196 = {m: i for i, m in enumerate(cols196)}
    pws = [[F131.one] * 14 for _ in range(3)]
    for k in range(3):
        for e in range(1, 14): pws[k][e] = F131.mul(pws[k][e - 1], pts131[0][1 + k])
    i13_sorted_idx = sorted(range(len(i13_list)), key=lambda i: (max(abs(c) for c in i13_list[i][1].values()), len(i13_list[i][1])))
    pivs = {}
    sel132_polys = []
    for idx in i13_sorted_idx:
        acc = defaultdict(lambda: [0, 0])
        for m, cf in i13_list[idx][1].items():
            v = F131.mul(F131.mul(pws[0][m[1]], pws[1][m[2]]), pws[2][m[3]])
            ci = c2i196[(m[4], m[5], m[6], m[7])]
            acc[ci][0] += cf * v[0]; acc[ci][1] += cf * v[1]
        row = {ci: (a[0] % 131, a[1] % 131) for ci, a in acc.items() if (a[0] % 131) or (a[1] % 131)}
        while row:
            c = min(row.keys())
            if c in pivs:
                f0, f1 = row.pop(c)
                for jc, (b0, b1) in pivs[c].items():
                    p0, p1 = (f0*b0 - f1*b1) % 131, (f0*b1 + f1*b0) % 131
                    cur = row.get(jc)
                    if cur is None: row[jc] = ((-p0)%131, (-p1)%131)
                    else:
                        n0, n1 = (cur[0]-p0)%131, (cur[1]-p1)%131
                        if n0 or n1: row[jc] = (n0, n1)
                        else: del row[jc]
            else:
                iv = F131.inv(row.pop(c))
                pivs[c] = {jc: F131.mul(v, iv) for jc, v in row.items()}
                sel132_polys.append(i13_list[idx][1])
                break
    assert len(sel132_polys) == 132
    all133 = sel132_polys + [p14]
    with open("output/z9_133x197_polys.txt", "w") as fh:
        fh.write(f"{len(all133)}\n")
        for poly in all133:
            fh.write(f"{len(poly)}\n")
            for m, cf in sorted(poly.items()):
                fh.write(" ".join(map(str, m)) + f" {cf}\n")
    print("Dumped 133 exact-Z polynomials -> output/z9_133x197_polys.txt")


if __name__ == "__main__":
    print("=== Measuring W_10 ODD cap=11 (656 x 784) Two-Stage Markowitz Baselines ===")
    measure_markowitz_w10_odd11()
    print("\n=== Dumping 133 exact-Z polynomials for Borisov-Gunnells Jet Certification ===")
    dump_133_polys()
