#!/usr/bin/env python3
"""
Track Z9 — Experiment 1b:
Test affine shifting capped by u_{4..7} degree (EVEN cap = 8, 10, 12; ODD cap = 7, 9, 11)
using Track Z6 exact integer generators W_10 (72), W_11^new (216), V_12^Heis (48), V_12^diag (63),
PLUS check if Stickelberger M_{u4^2} closes at cap <= 10 (581 cols) or ODD cap <= 9 (420 cols)!!
AND check what symbolic u_{4..7}-degree drops exist inside W_10, W_11^new, V_12^Heis, V_12^diag,
and in full I_12 (from Track Z6 null12_w0_65537.txt / null12_w10_65537.txt)!
"""
import time
from collections import Counter, defaultdict

from z9_common import (
    build_z6_bases,
    get_smooth_f131_pts,
    load_real_crypto_curves,
    shifts_of_deg4,
)


def sparse_rank_and_pivs(F, rows):
    p = F.p
    pivs = {}
    used = []
    order = sorted(range(len(rows)), key=lambda i: (-min(rows[i].keys()) if rows[i] else -10**9, len(rows[i])))
    for ridx in order:
        row = dict(rows[ridx])
        while row:
            c = min(row.keys())
            if c in pivs:
                f0, f1 = row.pop(c)
                for jc, (b0, b1) in pivs[c].items():
                    p0 = (f0 * b0 - f1 * b1) % p
                    p1 = (f0 * b1 + f1 * b0) % p
                    cur = row.get(jc)
                    if cur is None:
                        row[jc] = ((-p0) % p, (-p1) % p)
                    else:
                        n0 = (cur[0] - p0) % p
                        n1 = (cur[1] - p1) % p
                        if n0 or n1:
                            row[jc] = (n0, n1)
                        else:
                            del row[jc]
            else:
                iv0, iv1 = F.inv(row.pop(c))
                pivs[c] = {
                    jc: ((v0 * iv0 - v1 * iv1) % p, (v0 * iv1 + v1 * iv0) % p)
                    for jc, (v0, v1) in row.items()
                }
                used.append(ridx)
                break
    return len(pivs), pivs, used


def test_affine_cap(F, coords3, name, polys, parity, cap):
    """
    Substitute u_0=1, u_1..u_3=coords3 into all `polys`, and apply ALL parity-compatible
    monomial shifts in (u_4..u_7) such that max deg_{u4..u7} <= cap.
    (Because every polynomial in I(H_7) vanishes on the fiber, ANY monomial multiple
     in u_4..u_7 vanishes on the fiber!)
    """
    cols = []
    for deg in range(cap, -1, -2):
        cols.extend(shifts_of_deg4(deg))
    c2i = {m: i for i, m in enumerate(cols)}
    p = F.p
    pws = [[F.one] * 13 for _ in range(3)]
    for k in range(3):
        for e in range(1, 13):
            pws[k][e] = F.mul(pws[k][e - 1], coords3[k])

    rows = []
    for poly in polys:
        by_k4 = defaultdict(lambda: [0, 0])
        for m, cf in poly.items():
            v = F.mul(F.mul(pws[0][m[1]], pws[1][m[2]]), pws[2][m[3]])
            acc = by_k4[(m[4], m[5], m[6], m[7])]
            acc[0] += cf * v[0]
            acc[1] += cf * v[1]
        base = {k: (v[0] % p, v[1] % p) for k, v in by_k4.items() if (v[0] % p) or (v[1] % p)}
        if not base:
            continue
        f_par = sum(next(iter(base.keys()))) & 1
        md = max(sum(k) for k in base)
        if md > cap:
            continue
        start_sd = 0 if f_par == parity else 1
        for sd in range(start_sd, cap - md + 1, 2):
            for sh in shifts_of_deg4(sd):
                r = {c2i[(k[0] + sh[0], k[1] + sh[1], k[2] + sh[2], k[3] + sh[3])]: val for k, val in base.items()}
                rows.append(r)

    t0 = time.perf_counter()
    rk, pivs, used = sparse_rank_and_pivs(F, rows)
    dt = time.perf_counter() - t0
    non_piv = [cols[i] for i in range(len(cols)) if i not in pivs]
    np_by_deg = dict(sorted(Counter(sum(m) for m in non_piv).items()))
    # Check if B = low-deg non-pivots (deg <= cap-2) is closed under multiplication by u_4^2!
    low_non_piv = [m for m in non_piv if sum(m) <= cap - 2]
    # Specifically check if EVERY (m + (2,0,0,0)) for m in low_non_piv is either in low_non_piv or has a pivot in pivs
    # AND its pivot expansion only involves deg <= cap-2? Wait: just check if all deg == cap-2 or <= cap-2?
    # Better: check if all monomials in low_non_piv * {u4^2, u5^2, u6^2, u7^2} have degree <= cap-2 OR are pivoted into <= cap-2!
    print(f"  [{name:<44s}] rows={len(rows):5d}, cols={len(cols):4d}, rk={rk:4d}, "
          f"nul={len(cols)-rk:4d} | non_piv={np_by_deg} ({dt:.2f}s)")
    return rk, pivs, cols, rows, non_piv


def check_stickelberger_closure(F, pivs, cols, low_max_deg):
    """
    Check if the non-pivot monomials B of degree <= low_max_deg form a closed commuting
    quotient algebra under M_{u4^2}, M_{u5^2}, M_{u6^2}!
    """
    c2i = {m: i for i, m in enumerate(cols)}
    low_cols = [i for i, m in enumerate(cols) if sum(m) <= low_max_deg]
    low_set = set(low_cols)
    B_cols = sorted(i for i in low_cols if i not in pivs)
    B_set = set(B_cols)
    # Check if every pivot in low_cols reduces purely into low_cols (actually since cols are ordered
    # high-to-low, every pivot c in low_cols ONLY has entries jc > c, which ALWAYS have deg(jc) <= deg(c) <= low_max_deg!)
    # So we ONLY need to check whether for every m in B, m + (2,0,0,0) (etc.) is in low_cols!
    max_b_deg = max(sum(cols[i]) for i in B_cols) if B_cols else -1
    if max_b_deg + 2 > low_max_deg:
        return False, len(B_cols), f"max_b_deg={max_b_deg} + 2 > low_max_deg={low_max_deg}"

    # Back-substitute ONLY the pivots in low_cols (all entries are > c, so strictly inside low_cols!)
    b2idx = {c: idx for idx, c in enumerate(B_cols)}
    dimB = len(B_cols)
    nf = {}
    for c in B_cols:
        v = [F.zero] * dimB
        v[b2idx[c]] = F.one
        nf[c] = v
    p = F.p
    # Process low pivots in DECREASING column index (= increasing degree!)
    lo_piv_cols = sorted((c for c in low_cols if c in pivs), reverse=True)
    for pc in lo_piv_cols:
        v = [F.zero] * dimB
        for jc, (p0, p1) in pivs[pc].items():
            nj = nf[jc]
            for k in range(dimB):
                n0, n1 = nj[k]
                if n0 or n1:
                    v0, v1 = v[k]
                    v[k] = ((v0 - (p0 * n0 - p1 * n1)) % p, (v1 - (p0 * n1 + p1 * n0)) % p)
        nf[pc] = v

    def build_M(sh):
        M = [[F.zero] * dimB for _ in range(dimB)]
        for j, c in enumerate(B_cols):
            m = cols[c]
            tc = c2i[(m[0] + sh[0], m[1] + sh[1], m[2] + sh[2], m[3] + sh[3])]
            vec = nf[tc]
            for i in range(dimB):
                M[i][j] = vec[i]
        return M

    Mx = build_M((2, 0, 0, 0))
    My = build_M((0, 2, 0, 0))
    Mz = build_M((0, 0, 2, 0))

    def mm(A, B):
        C = [[F.zero] * dimB for _ in range(dimB)]
        for i in range(dimB):
            for k in range(dimB):
                a0, a1 = A[i][k]
                if not (a0 or a1):
                    continue
                for j in range(dimB):
                    b0, b1 = B[k][j]
                    if b0 or b1:
                        c0, c1 = C[i][j]
                        C[i][j] = ((c0 + a0 * b0 - a1 * b1) % p, (c1 + a0 * b1 + a1 * b0) % p)
        return C

    comm_xy = mm(Mx, My) == mm(My, Mx)
    comm_xz = mm(Mx, Mz) == mm(Mz, Mx)
    return (comm_xy and comm_xz), dimB, f"comm_xy={comm_xy}, comm_xz={comm_xz}, max_b_deg={max_b_deg}"


def check_null12_u47_degrees():
    print("\n=== Checking Symbolic u_{4..7} Degrees in Track Z6 Full I_12 Blocks (mod 65537) ===")
    for fname in ["null12_w0_65537.txt", "null12_w10_65537.txt"]:
        path = f"/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v6/track_z6_h7_ideal_deg11_12/{fname}"
        with open(path) as fh:
            P, cols, nul = map(int, fh.readline().split())
            mons = [tuple(map(int, fh.readline().split())) for _ in range(cols)]
            vecs = [list(map(int, fh.readline().split())) for _ in range(nul)]
        # Split by u_{4..7} parity!
        even_idx = [j for j, m in enumerate(mons) if (sum(m[4:]) & 1) == 0]
        odd_idx = [j for j, m in enumerate(mons) if (sum(m[4:]) & 1) == 1]
        # Order columns by DECREASING deg_{u4..u7} and do mod-P RREF to count exact dimension of
        # subspace with max_deg_{u4..u7} <= 10, <= 8, <= 6!
        col_order = sorted(range(cols), key=lambda j: (-sum(mons[j][4:]), j))
        pivs = {}
        for v in vecs:
            row = {pos: v[j] for pos, j in enumerate(col_order) if v[j]}
            while row:
                c = min(row.keys())
                if c in pivs:
                    f = row.pop(c)
                    for jc, b in pivs[c].items():
                        nv = (row.get(jc, 0) - f * b) % P
                        if nv:
                            row[jc] = nv
                        elif jc in row:
                            del row[jc]
                else:
                    inv = pow(row.pop(c), -1, P)
                    pivs[c] = {jc: (val * inv) % P for jc, val in row.items()}
                    break
        lead_degs = Counter(sum(mons[col_order[c]][4:]) for c in pivs)
        print(f"  {fname}: total_cols={cols} (even={len(even_idx)}, odd={len(odd_idx)}), "
              f"nullity={nul}, exact lead deg_{{u4..u7}} dist = {dict(sorted(lead_degs.items()))}")


def main():
    W10, W11_new, V12_heis, V12_diag = build_z6_bases()
    F131, pts131 = get_smooth_f131_pts(n=2)
    c3 = pts131[0][1:4]

    print("\n=== 1. EVEN Subring with Proper Affine Shifting (cap = 8, 10, 12) over F_{131^2} ===")
    for cap in (8, 10, 12):
        print(f"  --- EVEN cap = {cap} ---")
        for lbl, pset in [
            ("W10 only", W10),
            ("W10 + W11_new", W10 + W11_new),
            ("W10 + W11_new + V12_heis", W10 + W11_new + V12_heis),
            ("W10 + W11_new + V12_heis + V12_diag", W10 + W11_new + V12_heis + V12_diag),
        ]:
            rk, pivs, cols, rows, non_piv = test_affine_cap(F131, c3, f"EVEN cap={cap}: {lbl}", pset, 0, cap)
            if cap >= 10:
                ok, dimB, msg = check_stickelberger_closure(F131, pivs, cols, cap - 2)
                if ok:
                    print(f"      >>> STICKELBERGER CLOSED!! dimB={dimB} ({msg}) <<<")
                elif dimB <= 80:
                    print(f"      ... close: dimB={dimB} ({msg})")

    print("\n=== 2. ODD Subring with Proper Affine Shifting (cap = 7, 9, 11) over F_{131^2} ===")
    for cap in (7, 9, 11):
        print(f"  --- ODD cap = {cap} ---")
        for lbl, pset in [
            ("W10 only", W10),
            ("W10 + W11_new", W10 + W11_new),
            ("W10 + W11_new + V12_heis", W10 + W11_new + V12_heis),
            ("W10 + W11_new + V12_heis + V12_diag", W10 + W11_new + V12_heis + V12_diag),
        ]:
            rk, pivs, cols, rows, non_piv = test_affine_cap(F131, c3, f"ODD  cap={cap}: {lbl}", pset, 1, cap)
            if cap >= 9:
                ok, dimB, msg = check_stickelberger_closure(F131, pivs, cols, cap - 2)
                if ok:
                    print(f"      >>> STICKELBERGER CLOSED!! dimB={dimB} ({msg}) <<<")
                elif dimB <= 80:
                    print(f"      ... close: dimB={dimB} ({msg})")

    check_null12_u47_degrees()


if __name__ == "__main__":
    main()
