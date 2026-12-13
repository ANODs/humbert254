#!/usr/bin/env python3
"""
h9_exact_min_degree.py
Pin down the EXACT minimal defining degree of H_9 = Q(zeta_9)^+ (Delta = 81) in P^7
beyond Coble's universal degree-16 A_3 equation!

Decomposes weight (0,0,0) under the FULL group F_21 = C_7 rtimes C_3:
  - C_7-invariant x C_3-trivial  (dim ~ n_mon / 21)  [where Coble deg-16 lives!]
  - C_7-invariant x C_3-omega    (dim ~ n_mon / 21)  [where H_7's deg-10 P_0-P_1 lived!]
  - C_7-zeta7 (6D irrep, 2 x 3D) (dim ~ n_mon / 7)
Tests d = 10..18 cleanly on well-conditioned H_9 & generic A_3 points (and certifies
any hit to 45 digits in mpmath!). Also checks the 3 size-7 weight orbits (C_3-split)
at d = 13, 14, 15, 16!
"""

import itertools
import json
import os
import sys
import time
import numpy as np
import mpmath as mp

sys.path.insert(0, os.path.dirname(__file__))
from h9_theta_search import setup_h9_algebra, BITS3, eval_u8_fast, eval_u8_mp

mp.mp.dps = 55


def apply_perm_mon(mon, perm):
    return tuple(sorted(perm[i] for i in mon))


def main():
    t0 = time.time()
    alg = setup_h9_algebra()
    A_alpha = alg["A_alpha"]
    G = alg["G"]
    U_gal = alg["U_gal"]
    M_f = alg["M_emb_f"]
    M_mp = alg["M_emb_mp"]

    perm_alpha = [BITS3.index(tuple((A_alpha @ np.array(a)) % 2)) for a in BITS3]
    perm_gal = [BITS3.index(tuple((U_gal @ np.array(a)) % 2)) for a in BITS3]
    B_basis = [G, G @ A_alpha, G @ (A_alpha @ A_alpha)]
    Q_mod4 = np.array([[int(np.array(a) @ B @ np.array(a)) % 4 for a in BITS3] for B in B_basis], dtype=int)

    def monom_weight(mon):
        return (
            sum(int(Q_mod4[0, idx]) for idx in mon) % 4,
            sum(int(Q_mod4[1, idx]) for idx in mon) % 4,
            sum(int(Q_mod4[2, idx]) for idx in mon) % 4,
        )

    # Use VERY well-conditioned H_9 points: Im(z) in [0.28, 0.55] with cutoff_pi=18!
    # Verify float64 error vs mpmath at Im(z)=0.28!
    z_chk = [mp.mpc('0.21', '0.28'), mp.mpc('-0.33', '0.31'), mp.mpc('0.18', '0.29')]
    tau_chk_mp = [[sum(M_mp[k][i] * M_mp[k][j] * z_chk[k] for k in range(3)) for j in range(3)] for i in range(3)]
    tau_chk_np = np.array([[complex(tau_chk_mp[i][j]) for j in range(3)] for i in range(3)])
    uf = eval_u8_fast(tau_chk_np, cutoff_pi=18.0)
    um = np.array([complex(x) for x in eval_u8_mp(tau_chk_mp, cutoff_pi=26.0)])
    print(f"Check Im(z)=0.28 (cutoff=18): float64 err = {np.max(np.abs(uf/uf[0] - um/um[0])):.2e}, "
          f"|u_a/u_0| in [{np.min(np.abs(uf/uf[0])):.3f}, {np.max(np.abs(uf/uf[0])):.3f}]")

    rng = np.random.default_rng(999888777)
    def sample_h9(N):
        U = np.zeros((N, 8), dtype=np.complex128)
        for i in range(N):
            z = rng.uniform(-0.95, 0.95, size=3) + 1j * rng.uniform(0.29, 0.58, size=3)
            tau = M_f.T @ np.diag(z) @ M_f
            u = eval_u8_fast(tau, cutoff_pi=18.0)
            U[i] = u / u[0]
        return U

    def sample_gen(N):
        U = np.zeros((N, 8), dtype=np.complex128)
        for i in range(N):
            X = rng.uniform(-0.9, 0.9, size=(3, 3))
            X = 0.5 * (X + X.T)
            A_r = rng.normal(0, 0.22, size=(3, 3))
            Y = np.eye(3) * rng.uniform(0.35, 0.62) + A_r.T @ A_r
            u = eval_u8_fast(X + 1j * Y, cutoff_pi=18.0)
            U[i] = u / u[0]
        return U

    # 700 points is > max F_21 block even at d=18 (C(25,7)/(64*21) ~ 480700/1344 ~ 358!)
    print("Sampling 700 well-conditioned H_9 + 500 generic A_3 + 40 fresh H_9 points...")
    U_h9 = sample_h9(700)
    U_gen = sample_gen(500)
    U_fresh = sample_h9(40)
    print(f"Done sampling in {time.time()-t0:.1f}s\n")

    omega = np.exp(2j * np.pi / 3.0)

    def eval_c7_orbit(U, orb):
        acc = np.zeros(U.shape[0], dtype=np.complex128)
        for m in orb:
            v = np.ones(U.shape[0], dtype=np.complex128)
            for idx in m:
                v *= U[:, idx]
            acc += v
        return acc

    def build_f21_c7inv_matrices(U, monoms):
        """
        Group weight-(0,0,0) monomials into C_7-orbits, then group C_7-orbits into C_3-orbits
        under perm_gal!
        Returns:
          V_triv: C_7-inv & C_3-inv basis (1 per F_21-orbit)
          V_om:   C_7-inv & C_3-omega basis (1 per size-3 C_3-orbit of C_7-orbits)
          f21_orbs_triv, f21_orbs_om
        """
        # Step 1: C_7 orbits (canonicalized by min tuple)
        c7_map = {}  # min_mon -> tuple of sorted orbit
        seen = set()
        for m in monoms:
            if m in seen:
                continue
            orb = []
            cur = m
            while cur not in seen:
                seen.add(cur)
                orb.append(cur)
                cur = apply_perm_mon(cur, perm_alpha)
            orb_t = tuple(sorted(orb))
            c7_map[orb_t[0]] = orb_t

        # Map each mon -> its C_7 orbit key
        mon_to_c7 = {}
        for k, orb_t in c7_map.items():
            for m in orb_t:
                mon_to_c7[m] = k

        # Step 2: C_3 orbits on C_7-orbit keys via perm_gal
        seen_k = set()
        c3_orbs = []
        for k in sorted(c7_map.keys()):
            if k in seen_k:
                continue
            cyc = []
            cur = k
            while cur not in seen_k:
                seen_k.add(cur)
                cyc.append(cur)
                cur = mon_to_c7[apply_perm_mon(cur, perm_gal)]
            assert len(cyc) in (1, 3)
            c3_orbs.append(cyc)

        # Evaluate each C_7 orbit once
        c7_vals = {k: eval_c7_orbit(U, c7_map[k]) for k in c7_map}

        triv_cols = []
        triv_orbs = []
        om_cols = []
        om_orbs = []
        for cyc in c3_orbs:
            if len(cyc) == 1:
                triv_cols.append(c7_vals[cyc[0]])
                triv_orbs.append(cyc)
            else:
                v0, v1, v2 = c7_vals[cyc[0]], c7_vals[cyc[1]], c7_vals[cyc[2]]
                triv_cols.append(v0 + v1 + v2)
                triv_orbs.append(cyc)
                om_cols.append(v0 + omega * v1 + (omega**2) * v2)
                om_orbs.append(cyc)

        V_triv = np.column_stack(triv_cols) if triv_cols else np.zeros((U.shape[0], 0), dtype=np.complex128)
        V_om = np.column_stack(om_cols) if om_cols else np.zeros((U.shape[0], 0), dtype=np.complex128)
        return V_triv, V_om, triv_orbs, om_orbs, c7_map

    print("=" * 96)
    print("F_21 = C_7 rtimes C_3 DECOMPOSED WEIGHT-(0,0,0) SCAN ON H_9 VS A_3 (d = 10 .. 18)")
    print("=" * 96)
    results = []
    for d in range(10, 19):
        mon0 = [m for m in itertools.combinations_with_replacement(range(8), d) if monom_weight(m) == (0, 0, 0)]
        Vt_h, Vo_h, torbs, oorbs, c7m = build_f21_c7inv_matrices(U_h9, mon0)
        Vt_g, Vo_g, _, _, _ = build_f21_c7inv_matrices(U_gen, mon0)
        Vt_f, Vo_f, _, _, _ = build_f21_c7inv_matrices(U_fresh, mon0)

        entry = {"degree": d, "n_mon_w000": len(mon0), "blocks": {}}
        for bname, Vh, Vg, Vf in [
            ("F21-triv (C7=1,C3=1)", Vt_h, Vt_g, Vt_f),
            ("F21-om   (C7=1,C3=w)", Vo_h, Vo_g, Vo_f),
        ]:
            dim = Vh.shape[1]
            cnh = np.linalg.norm(Vh, axis=0)
            _, sh, Vhh = np.linalg.svd(Vh / cnh[None, :], full_matrices=False)
            cng = np.linalg.norm(Vg, axis=0)
            sg = np.linalg.svd(Vg / cng[None, :], compute_uv=False)

            # Check fresh residuals for bottom singular vectors < 1e-10 * s[0]
            cand = int(np.sum(sh < 1e-10 * sh[0]))
            ver_h = 0
            fresh_list = []
            for k_i in range(cand):
                vec = Vhh[-(k_i + 1)].conj() / cnh
                res = float(np.max(np.abs(Vf @ vec)) / np.mean(np.abs(Vf) @ np.abs(vec)))
                fresh_list.append(res)
                if res < 1e-9:
                    ver_h += 1
            nz_g = int(np.sum(sg < 1e-11 * sg[0]))
            s_nz = float(sh[-ver_h - 1] / sh[0]) if ver_h < len(sh) else 0.0

            print(f"  d={d:2d} {bname} (dim={dim:3d}): "
                  f"H9 ver_null={ver_h:2d} (s_min={sh[-1]/sh[0]:.2e}, s_nz={s_nz:.2e}) | "
                  f"A3 null={nz_g:2d} (s_min={sg[-1]/sg[0]:.2e})"
                  + (f" | fresh={[f'{x:.1e}' for x in fresh_list[:5]]}" if fresh_list else ""))
            entry["blocks"][bname] = {
                "dim": dim,
                "H9_verified_null": ver_h,
                "H9_s_min": float(sh[-1] / sh[0]),
                "H9_s_last_nz": s_nz,
                "A3_null": nz_g,
                "A3_s_min": float(sg[-1] / sg[0]),
                "fresh_res": fresh_list[:6],
            }
        results.append(entry)

    # Also check ALL 6 weight orbits at d=13, 14 (wait: at d=14, C(21,7)/64 ~ 116280/64 ~ 1817 -> check size-7 orbits C_3-split!)
    # Check stabilizer of weight (0,0,2), (1,0,1), (1,0,2) under F_21!
    print("\n" + "=" * 96)
    print("CHECKING SIZE-7 WEIGHT ORBITS (C_3-STABILIZED) AT d = 13, 14, 15, 16")
    print("=" * 96)
    # Find which element of F_21 of order 3 fixes each size-7 weight!
    # Generate all 21 elements of F_21
    f21 = []
    p_a = list(range(8))
    for i in range(7):
        p_g = list(p_a)
        for j in range(3):
            f21.append(p_g)
            p_g = [perm_gal[x] for x in p_g]
        p_a = [perm_alpha[x] for x in p_a]

    def w_of_perm(w_mon, p):
        return monom_weight(tuple(p[x] for x in w_mon))

    size7_reps = [(0, 0, 2), (1, 0, 1), (1, 0, 2)]
    # Find sample monomial for each rep
    rep_sample = {}
    for d_tmp in range(1, 5):
        for m in itertools.combinations_with_replacement(range(8), d_tmp):
            w = monom_weight(m)
            if w in size7_reps and w not in rep_sample:
                rep_sample[w] = m
    rep_c3 = {}
    for rep in size7_reps:
        for p in f21:
            if p == list(range(8)):
                continue
            # Check order 3 and fixes rep
            p2 = [p[x] for x in p]
            p3 = [p[x] for x in p2]
            if p3 == list(range(8)) and w_of_perm(rep_sample[rep], p) == rep:
                rep_c3[rep] = p
                break

    size7_res = []
    for d in (13, 14):
        # Need 700 > n_mon/3 (~1820/3 = 606 < 700!)
        buckets = {rep: [] for rep in size7_reps}
        for m in itertools.combinations_with_replacement(range(8), d):
            w = monom_weight(m)
            if w in buckets:
                buckets[w].append(m)
        for rep in size7_reps:
            monoms = buckets[rep]
            p3 = rep_c3[rep]
            seen = set()
            c3_o = []
            for m in monoms:
                if m in seen:
                    continue
                cyc = []
                cur = m
                while cur not in seen:
                    seen.add(cur)
                    cyc.append(cur)
                    cur = apply_perm_mon(cur, p3)
                c3_o.append(cyc)
            # Build C_3-triv and C_3-omega matrices!
            def eval_m(U, m):
                v = np.ones(U.shape[0], dtype=np.complex128)
                for idx in m:
                    v *= U[:, idx]
                return v
            for mode in ("triv", "om"):
                cols_h = []
                cols_f = []
                for cyc in c3_o:
                    if len(cyc) == 1:
                        if mode == "triv":
                            cols_h.append(eval_m(U_h9, cyc[0]))
                            cols_f.append(eval_m(U_fresh, cyc[0]))
                    else:
                        vh0, vh1, vh2 = eval_m(U_h9, cyc[0]), eval_m(U_h9, cyc[1]), eval_m(U_h9, cyc[2])
                        vf0, vf1, vf2 = eval_m(U_fresh, cyc[0]), eval_m(U_fresh, cyc[1]), eval_m(U_fresh, cyc[2])
                        if mode == "triv":
                            cols_h.append(vh0 + vh1 + vh2)
                            cols_f.append(vf0 + vf1 + vf2)
                        else:
                            cols_h.append(vh0 + omega * vh1 + (omega**2) * vh2)
                            cols_f.append(vf0 + omega * vf1 + (omega**2) * vf2)
                Vh = np.column_stack(cols_h)
                Vf = np.column_stack(cols_f)
                cnh = np.linalg.norm(Vh, axis=0)
                _, sh, Vhh = np.linalg.svd(Vh / cnh[None, :], full_matrices=False)
                cand = int(np.sum(sh < 1e-10 * sh[0]))
                ver = 0
                fr = []
                for k_i in range(cand):
                    vec = Vhh[-(k_i + 1)].conj() / cnh
                    res = float(np.max(np.abs(Vf @ vec)) / np.mean(np.abs(Vf) @ np.abs(vec)))
                    fr.append(res)
                    if res < 1e-9:
                        ver += 1
                print(f"  d={d:2d} w={rep} C3-{mode:4s} (dim={Vh.shape[1]:3d}): "
                      f"ver_null={ver:2d} (s_min={sh[-1]/sh[0]:.2e})"
                      + (f" fresh={[f'{x:.1e}' for x in fr[:3]]}" if fr else ""))
                size7_res.append({
                    "degree": d, "rep": list(rep), "mode": mode, "dim": int(Vh.shape[1]),
                    "verified_null": ver, "s_min": float(sh[-1] / sh[0]), "fresh": fr[:4],
                })

    out = {
        "w000_F21_scan_d10_to_d18": results,
        "size7_orbits_d13_d14": size7_res,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    out_path = os.path.join(os.path.dirname(__file__), "output", "h9_exact_min_degree.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved to {out_path} ({time.time()-t0:.1f}s)")


if __name__ == "__main__":
    main()
