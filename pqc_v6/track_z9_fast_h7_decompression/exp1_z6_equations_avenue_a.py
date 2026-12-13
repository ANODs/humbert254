#!/usr/bin/env python3
"""
Track Z9 — Experiment 1:
Adjoining Track Z6 Equations (W_10, W_11^new, V_12^Heis, V_12^diag) to Avenue A
(affine-plane projection pi_{(0,1,2,3)}: [u_0:...:u_7] -> [u_0:u_1:u_2:u_3]).
"""
import time
from collections import Counter, defaultdict

from z9_common import (
    build_z6_bases,
    eval_poly_fp2,
    get_smooth_f131_pts,
    load_real_crypto_curves,
    shifts_of_deg4,
)


def sparse_rank_and_basis(F, rows):
    p = F.p
    pivs = {}
    used = []
    # Eliminate highest-degree columns first (lowest column index)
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


def analyze_system(F, coords3, name, poly_groups, D_total, parity=0, max_u47_cap=None):
    if max_u47_cap is None:
        max_u47_cap = D_total if (D_total % 2 == parity) else D_total - 1
    cols = []
    for deg in range(max_u47_cap, -1, -2):
        cols.extend(shifts_of_deg4(deg))
    c2i = {m: i for i, m in enumerate(cols)}
    p = F.p
    pws = [[F.one] * 13 for _ in range(3)]
    for k in range(3):
        for e in range(1, 13):
            pws[k][e] = F.mul(pws[k][e - 1], coords3[k])

    rows = []
    nnz_list = []
    for deg_f, poly in poly_groups:
        by_k4 = defaultdict(lambda: [0, 0])
        for m, cf in poly.items():
            v = F.mul(F.mul(pws[0][m[1]], pws[1][m[2]]), pws[2][m[3]])
            acc = by_k4[(m[4], m[5], m[6], m[7])]
            acc[0] += cf * v[0]
            acc[1] += cf * v[1]
        base = {k: (v[0] % p, v[1] % p) for k, v in by_k4.items() if (v[0] % p) or (v[1] % p)}
        if not base:
            continue
        pars = set(sum(k) & 1 for k in base)
        assert len(pars) == 1, f"Mixed parity in {name}!"
        f_par = next(iter(pars))
        md_u47 = max(sum(k) for k in base)
        max_sd = min(D_total - deg_f, max_u47_cap - md_u47)
        start_sd = 0 if f_par == parity else 1
        for sd in range(start_sd, max_sd + 1, 2):
            for sh in shifts_of_deg4(sd):
                r = {c2i[(k[0] + sh[0], k[1] + sh[1], k[2] + sh[2], k[3] + sh[3])]: val for k, val in base.items()}
                rows.append(r)
                nnz_list.append(len(r))

    t0 = time.perf_counter()
    rk, pivs, used = sparse_rank_and_basis(F, rows)
    dt = time.perf_counter() - t0
    non_piv = [cols[i] for i in range(len(cols)) if i not in pivs]
    non_piv_by_deg = dict(sorted(Counter(sum(m) for m in non_piv).items()))
    avg_nnz = sum(nnz_list) / len(nnz_list) if nnz_list else 0
    print(f"  [{name:<44s}] rows={len(rows):5d}, cols={len(cols):4d}, rank={rk:4d}, "
          f"nul={len(cols)-rk:4d} | non_piv={non_piv_by_deg} | nnz={avg_nnz:.1f} ({dt:.2f}s)")
    return rk, pivs, cols, rows, non_piv_by_deg


def main():
    W10, W11_new, V12_heis, V12_diag = build_z6_bases()

    print("\n=== 1. T_{alpha^2}^2 Parity & max deg_{u4..u7} Distribution ===")
    for lbl, fam in [
        ("W_10 (72)", W10),
        ("W_11^new (216)", W11_new),
        ("V_12^Heis (48)", V12_heis),
        ("V_12^diag (63)", V12_diag),
    ]:
        par_cnt = Counter()
        md_cnt = Counter()
        nterms = [len(h) for h in fam]
        for h in fam:
            pars = set(sum(m[4:]) & 1 for m in h)
            assert len(pars) == 1, f"Mixed parity in {lbl}: {pars}"
            par = next(iter(pars))
            md = max(sum(m[4:]) for m in h)
            par_cnt[par] += 1
            md_cnt[(par, md)] += 1
        print(f"  {lbl:16s}: even={par_cnt[0]:3d}, odd={par_cnt[1]:3d} | "
              f"terms min/avg/max={min(nterms)}/{sum(nterms)/len(nterms):.1f}/{max(nterms)} | "
              f"(par, max_u47)={dict(sorted(md_cnt.items()))}")

    print("\n=== 2. Exact Vanishing Verification on REAL P130_C11 & P194_C19 + F_{131^2} ===")
    crypto = load_real_crypto_curves()
    for key_id, (F_c, pts_dict) in crypto.items():
        for lbl, u_pt in pts_dict.items():
            for fname, fam in [("W10", W10), ("W11_new", W11_new), ("V12_heis", V12_heis), ("V12_diag", V12_diag)]:
                nz = sum(1 for h in fam if not F_c.is_zero(eval_poly_fp2(F_c, h, u_pt)))
                assert nz == 0, f"FAILED vanishing: {key_id} {lbl} {fname} nz={nz}"
        print(f"  {key_id} (3/3 real curves): W10(72), W11_new(216), V12_heis(48), V12_diag(63) -> 100% ZERO!")

    F131, pts131 = get_smooth_f131_pts(n=2)
    u131 = pts131[0]
    for fname, fam in [("W10", W10), ("W11_new", W11_new), ("V12_heis", V12_heis), ("V12_diag", V12_diag)]:
        nz = sum(1 for h in fam if not F131.is_zero(eval_poly_fp2(F131, h, u131)))
        assert nz == 0, f"F131 {fname} nz={nz}"
    print("  F_{131^2} smooth point: W10, W11_new, V12_heis, V12_diag -> 100% ZERO!")

    print("\n=== 3. Avenue A Macaulay Audit over F_{131^2} (u_0..u_3 fixed) ===")
    g10 = [(10, h) for h in W10]
    g11 = [(11, h) for h in W11_new]
    g12h = [(12, h) for h in V12_heis]
    g12d = [(12, h) for h in V12_diag]
    c3 = u131[1:4]

    print("  -- D = 10 --")
    analyze_system(F131, c3, "D=10 EVEN: W10 only", g10, 10, parity=0)

    print("  -- D = 11 (EVEN subring: max deg_{u4..u7} = 10 -> ONLY 581 cols!) --")
    analyze_system(F131, c3, "D=11 EVEN: W10 shifted only", g10, 11, parity=0)
    analyze_system(F131, c3, "D=11 EVEN: W10 + W11_new", g10 + g11, 11, parity=0)
    analyze_system(F131, c3, "D=11 ODD : W10 + W11_new", g10 + g11, 11, parity=1)

    print("  -- D = 12 (EVEN subring: 1,036 cols) --")
    analyze_system(F131, c3, "D=12 EVEN: W10 only (Track Z7 baseline)", g10, 12, parity=0)
    analyze_system(F131, c3, "D=12 EVEN: W10 + W11_new", g10 + g11, 12, parity=0)
    analyze_system(F131, c3, "D=12 EVEN: W10 + W11_new + V12_heis", g10 + g11 + g12h, 12, parity=0)
    analyze_system(F131, c3, "D=12 EVEN: W10+W11_new+V12_heis+V12_diag", g10 + g11 + g12h + g12d, 12, parity=0)

    print("  -- D = 12 (EVEN subring, u_{4..7} degree CAPPED at 10 -> 581 cols!) --")
    analyze_system(F131, c3, "D=12 EVEN cap<=10: W10+W11+V12h+V12d", g10 + g11 + g12h + g12d, 12, parity=0, max_u47_cap=10)
    analyze_system(F131, c3, "D=12 EVEN cap<=10: W10+W11 only", g10 + g11, 12, parity=0, max_u47_cap=10)

    print("  -- D = 12 (ODD subring: 784 cols) --")
    analyze_system(F131, c3, "D=12 ODD : W10 only", g10, 12, parity=1)
    analyze_system(F131, c3, "D=12 ODD : W10+W11_new+V12_heis+V12_diag", g10 + g11 + g12h + g12d, 12, parity=1)

    print("\n=== 4. Spot-Check on REAL P130_C11 u_pk ===")
    F130, pts130 = crypto["P130_C11"]
    u130 = pts130["u_pk"]
    analyze_system(F130, u130[1:4], "P130 D=11 EVEN: W10 + W11_new", g10 + g11, 11, parity=0)
    analyze_system(F130, u130[1:4], "P130 D=12 EVEN cap<=10: W10+W11+V12h+V12d", g10 + g11 + g12h + g12d, 12, parity=0, max_u47_cap=10)
    analyze_system(F130, u130[1:4], "P130 D=12 EVEN: W10+W11+V12h+V12d", g10 + g11 + g12h + g12d, 12, parity=0)


if __name__ == "__main__":
    main()
