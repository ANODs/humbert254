"""
Generate publication-quality vector PDF figures for:
  "Nine-Regular Cubic Real-Multiplication (2,2,2)-Isogenies on Genus-3 Smooth
   Plane Quartics and the Hilbert Modular Threefold H_7"

Outputs (saved in the script's directory):
  - fig1_quartic_and_k9.pdf :
      Panel (a): Real smooth plane quartic Q_{E,T} (E: y^2 = x^3 + x + 1, T = (0,1))
                 in affine coordinates (Z1/Z3, Z2/Z3) with exact line L_P, conic C_P,
                 collinear RM eigenimage M_{phi_7}(P), and exact Bézout intersection
                 L_P cap C_P = {P', P''} on Q_{E,T} (|Q(P')|, |Q(P'')| < 1e-14).
      Panel (b): Complete graph K_9 on P^1(F_8) illustrating the canonical bijection
                 Theta_even <-> C(P^1(F_8), 2) (36 edges = 36 even theta characteristics),
                 highlighting L_0 and its 8 incident vanishing even thetas (= 8 outgoing
                 non-backtracking (2,2,2)-isogenies, 3.00 bits/step), plus the unique
                 T_alpha-invariant edge q_0 = {L_inf, L_0}.
  - fig2_pqc_scaling.pdf :
      Panel (a): Grouped bar chart of required prime bit-length log2(p) across 4 targets:
                 Grover-128 (|V| ~ 2^256), Tani-128 / Grover-192 (|V| ~ 2^384),
                 Tani-192 (|V| ~ 2^576), and Tani-256 (|V| ~ 2^768), comparing
                 g = 1 (p/12), H_5 (p^2/60), and H_7 (p^3/84).
      Panel (b): Continuous scaling curves log2(p) vs target graph entropy log2(|V|)
                 showing the 3x field-size collapse and walk-length speedup (1 vs 2 vs 3 bits/step).
"""

import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
from matplotlib.lines import Line2D

OUT_DIR = os.path.dirname(os.path.abspath(__file__))

# Publication-grade Computer-Modern / serif styling
plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["CMU Serif", "DejaVu Serif", "Times New Roman", "serif"],
    "mathtext.fontset": "cm",
    "axes.edgecolor": "#334155",
    "axes.linewidth": 0.9,
    "xtick.direction": "in",
    "ytick.direction": "in",
    "xtick.major.size": 4,
    "ytick.major.size": 4,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "axes.labelsize": 10.5,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.5,
    "figure.facecolor": "white",
    "axes.facecolor": "white",
    "savefig.facecolor": "white",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def make_figure1():
    # Exact benchmark curve: E: y^2 = x^3 + x + 1, T = (0, 1)
    # u = p2^2 = 4, p3 = -1, p4h = -18, p5 = u^2 * p4h - p3^3 = -287
    u, p3, p4h = 4.0, -1.0, -18.0
    p5 = u**2 * p4h - p3**3
    alpha = 2.0 * np.cos(2.0 * np.pi / 7.0)
    a1, a2, a3 = alpha, alpha**2 - 2.0, -alpha**2 - alpha + 1.0

    def Q_eval(z1, z2, z3=1.0):
        return (
            -u * p3 * z1**3 * z3
            + u**2 * p3 * z1**2 * z3**2
            - 2.0 * u * p3 * p4h * z1 * z3**3
            + p3 * p5 * z3**4
            - p3**2 * z1**2 * z2**2
            - p3 * p4h * z1 * z2**3
            + p3**3 * z2**4
            + 2.0 * u * p3**2 * z1 * z2**2 * z3
            - 2.0 * p3**3 * z1 * z2 * z3**2
            - 2.0 * u * p3 * p4h * z2**3 * z3
            - p3**2 * p4h * z2**2 * z3**2
            + u * (p4h**2 + p5) * z2 * z3**3
        )

    def Phi7_L(z1, z2, z3=1.0):
        L1 = (alpha**2 + alpha - 1.0) * u * p3 * z1 * z3 + (alpha**2 - 1.0) * p3**2 * z2**2 - alpha * u * p4h * z2 * z3
        L2 = alpha**2 * p3**2 * z1 * z2 + (alpha**2 - 1.0) * u * p4h * z1 * z3 - p5 * z3**2
        L3 = alpha * u * p3 * z1**2 - u * p4h * z1 * z2 + (alpha - 1.0) * p5 * z2 * z3
        return np.array([L1, L2, L3])

    def conic_matrix(P):
        p1, p2, p3v = P
        c11 = p3v * alpha * u * p3
        c22 = p1 * (alpha**2 - 1.0) * p3**2
        c33 = p2 * (-p5)
        c12 = p2 * alpha**2 * p3**2 - p3v * u * p4h
        c13 = p1 * (alpha**2 + alpha - 1.0) * u * p3 + p2 * (alpha**2 - 1.0) * u * p4h
        c23 = -p1 * alpha * u * p4h + p3v * (alpha - 1.0) * p5
        return np.array([
            [c11, c12 / 2.0, c13 / 2.0],
            [c12 / 2.0, c22, c23 / 2.0],
            [c13 / 2.0, c23 / 2.0, c33],
        ])

    # Choose exact point P on Q_{E,T} at z1 = 0.4, upper real branch
    z1_P = 0.4
    c4 = p3**3
    c3 = -p3 * p4h * z1_P - 2.0 * u * p3 * p4h
    c2 = -p3**2 * z1_P**2 + 2.0 * u * p3**2 * z1_P - p3**2 * p4h
    c1 = -2.0 * p3**3 * z1_P + u * (p4h**2 + p5)
    c0 = -u * p3 * z1_P**3 + u**2 * p3 * z1_P**2 - 2.0 * u * p3 * p4h * z1_P + p3 * p5
    roots_P = [r.real for r in np.roots([c4, c3, c2, c1, c0]) if abs(r.imag) < 1e-12]
    z2_P = max(roots_P)  # ~1.477758
    P = np.array([z1_P, z2_P, 1.0])

    # Solve exact intersection L_P cap C_P = {P', P''}
    l_vec = Phi7_L(*P)
    A_conic = conic_matrix(P)
    _, _, Vt = np.linalg.svd(l_vec[None, :])
    u0, v0 = Vt[1], Vt[2]
    qa = float(v0 @ A_conic @ v0)
    qb = 2.0 * float(u0 @ A_conic @ v0)
    qc = float(u0 @ A_conic @ u0)
    disc = qb**2 - 4.0 * qa * qc
    assert disc > 0
    t1 = (-qb + np.sqrt(disc)) / (2.0 * qa)
    t2 = (-qb - np.sqrt(disc)) / (2.0 * qa)
    W1 = u0 + t1 * v0
    W2 = u0 + t2 * v0
    P1 = W1 / W1[2]
    P2 = W2 / W2[2]
    # Order so P' has smaller x (left) and P'' has larger x (right)
    if P1[0] > P2[0]:
        P1, P2 = P2, P1
    MP = np.array([a1 * P[0], a2 * P[1], a3 * P[2]])
    MP = MP / MP[2]

    # Verify exact algebraic residuals!
    res_P = abs(Q_eval(*P)) / (1.0 + np.linalg.norm(P)**4)
    res_P1 = abs(Q_eval(*P1)) / (1.0 + np.linalg.norm(P1)**4)
    res_P2 = abs(Q_eval(*P2)) / (1.0 + np.linalg.norm(P2)**4)
    res_col = abs(l_vec @ MP) / (np.linalg.norm(l_vec) * np.linalg.norm(MP))
    print(f"[Fig 1a] P  = ({P[0]:.4f}, {P[1]:.4f}),  |Q(P)|_norm  = {res_P:.2e}")
    print(f"[Fig 1a] P' = ({P1[0]:.4f}, {P1[1]:.4f}), |Q(P')|_norm = {res_P1:.2e}")
    print(f"[Fig 1a] P''= ({P2[0]:.4f}, {P2[1]:.4f}), |Q(P'')|_norm= {res_P2:.2e}")
    print(f"[Fig 1a] M(P)=({MP[0]:.4f}, {MP[1]:.4f}), collinearity = {res_col:.2e}")
    assert res_P1 < 1e-14 and res_P2 < 1e-14 and res_col < 1e-14

    # Build 2-panel figure
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.2, 4.75),
        gridspec_kw={"width_ratios": [1.12, 1.0], "wspace": 0.18}
    )

    # ---- PANEL (a): Real Smooth Plane Quartic Q_{E,T} + L_P cap C_P ----
    xmin, xmax = -6.8, 8.2
    ymin, ymax = -2.8, 3.0
    xs = np.linspace(xmin, xmax, 900)
    ys = np.linspace(ymin, ymax, 700)
    X, Y = np.meshgrid(xs, ys)

    ZQ = Q_eval(X, Y, 1.0)
    ZC = (
        A_conic[0, 0] * X**2
        + 2.0 * A_conic[0, 1] * X * Y
        + A_conic[1, 1] * Y**2
        + 2.0 * A_conic[0, 2] * X
        + 2.0 * A_conic[1, 2] * Y
        + A_conic[2, 2]
    )

    # Subtle grid
    ax1.grid(True, linestyle=":", linewidth=0.55, color="#CBD5E1", alpha=0.85, zorder=0)

    # Plot conic C_P first (dashed teal), then line L_P (crimson), then quartic Q_{E,T} (bold navy)
    ax1.contour(X, Y, ZC, levels=[0.0], colors=["#0F766E"], linewidths=[1.55], linestyles=["--"], zorder=2)
    # Line L_P: l0*x + l1*y + l2 = 0
    x_line = np.linspace(xmin, xmax, 400)
    y_line = -(l_vec[0] * x_line + l_vec[2]) / l_vec[1]
    ax1.plot(x_line, y_line, color="#B91C1C", linewidth=1.65, linestyle="-", zorder=3)

    ax1.contour(X, Y, ZQ, levels=[0.0], colors=["#1E3A8A"], linewidths=[2.1], zorder=4)

    # Plot points P, P', P'', M_{phi_7}(P)
    ax1.scatter([P[0]], [P[1]], s=62, facecolor="#1E3A8A", edgecolor="white", linewidth=1.2, zorder=6)
    ax1.scatter([P1[0], P2[0]], [P1[1], P2[1]], s=68, facecolor="#B91C1C", edgecolor="white", linewidth=1.2, zorder=7)
    ax1.scatter([MP[0]], [MP[1]], s=62, marker="D", facecolor="#D97706", edgecolor="white", linewidth=1.1, zorder=6)

    # Crisp non-overlapping annotations
    ax1.annotate(
        r"$P \in Q_{E,T}$",
        xy=(P[0], P[1]), xytext=(P[0] + 0.95, P[1] + 0.72),
        fontsize=9.5, color="#1E3A8A", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#1E3A8A", lw=0.9, shrinkA=2, shrinkB=5),
        zorder=8
    )
    ax1.annotate(
        r"$P'$",
        xy=(P1[0], P1[1]), xytext=(P1[0] - 0.95, P1[1] + 0.58),
        fontsize=10.0, color="#B91C1C", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#B91C1C", lw=0.9, shrinkA=2, shrinkB=5),
        zorder=8
    )
    ax1.annotate(
        r"$P''$",
        xy=(P2[0], P2[1]), xytext=(P2[0] - 1.95, P2[1] - 0.95),
        fontsize=10.0, color="#B91C1C", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#B91C1C", lw=0.9, shrinkA=2, shrinkB=5),
        zorder=8
    )
    ax1.annotate(
        r"$M_{\phi_7}(P) \in L_P$",
        xy=(MP[0], MP[1]), xytext=(MP[0] - 4.35, MP[1] - 1.12),
        fontsize=9.2, color="#B45309",
        arrowprops=dict(arrowstyle="->", color="#B45309", lw=0.9, shrinkA=2, shrinkB=5),
        zorder=8
    )

    # Precision callout badge in lower-left corner
    badge_txt = (
        r"$\phi_7(P) = L_P \cap C_P = P' + P''$" + "\n"
        + r"$|Q(P')|,\,|Q(P'')| < 10^{-14}$"
    )
    ax1.text(
        0.03, 0.04, badge_txt, transform=ax1.transAxes,
        fontsize=8.3, color="#1E293B", va="bottom", ha="left",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#F8FAFC", edgecolor="#94A3B8", linewidth=0.8),
        zorder=9
    )

    # Clean legend in upper-right
    legend_handles = [
        Line2D([0], [0], color="#1E3A8A", lw=2.1, label=r"Quartic $Q_{E,T}=0$"),
        Line2D([0], [0], color="#B91C1C", lw=1.65, label=r"Line $L_P : \Phi_7(P;W)=0$"),
        Line2D([0], [0], color="#0F766E", lw=1.55, ls="--", label=r"Conic $C_P : \Phi_7(W;P)=0$"),
    ]
    ax1.legend(
        handles=legend_handles, loc="upper right", frameon=True,
        facecolor="white", edgecolor="#CBD5E1", framealpha=0.96, borderpad=0.45
    )

    ax1.set_xlim(xmin, xmax)
    ax1.set_ylim(ymin, ymax)
    ax1.set_xlabel(r"$Z_1 / Z_3$")
    ax1.set_ylabel(r"$Z_2 / Z_3$")
    ax1.set_title(r"(a) Real Plane Quartic $Q_{E,T}$ and $\phi_7(P) = L_P \cap C_P$", pad=8)

    # ---- PANEL (b): Complete Graph K_9 on P^1(F_8) ----
    ax2.set_aspect("equal")
    ax2.axis("off")

    # 9 vertices on regular nonagon, L_0 at top (90 deg), L_inf next clockwise, then F_8^* orbit
    labels = [
        r"$L_0$",
        r"$L_\infty$",
        r"$L_1$",
        r"$L_\alpha$",
        r"$L_{\alpha^2}$",
        r"$L_{1+\alpha^2}$",
        r"$L_{1+\alpha+\alpha^2}$",
        r"$L_{1+\alpha}$",
        r"$L_{\alpha+\alpha^2}$",
    ]
    R = 1.0
    angles = [np.pi / 2.0 - 2.0 * np.pi * k / 9.0 for k in range(9)]
    coords = np.array([[R * np.cos(a), R * np.sin(a)] for a in angles])

    # Draw 28 non-incident edges first (subtle slate gray)
    for i in range(1, 9):
        for j in range(i + 1, 9):
            ax2.plot(
                [coords[i, 0], coords[j, 0]],
                [coords[i, 1], coords[j, 1]],
                color="#CBD5E1", linewidth=0.9, zorder=1
            )

    # Draw the 8 edges incident to L_0 (= 8 vanishing even theta characteristics on L_0)
    # Highlight edge (0, 1) = {L_0, L_inf} as unique T_alpha-fixed even theta q_0
    for j in range(1, 9):
        if j == 1:
            ax2.plot(
                [coords[0, 0], coords[j, 0]],
                [coords[0, 1], coords[j, 1]],
                color="#D97706", linewidth=2.6, zorder=3
            )
        else:
            ax2.plot(
                [coords[0, 0], coords[j, 0]],
                [coords[0, 1], coords[j, 1]],
                color="#B91C1C", linewidth=1.85, zorder=2
            )

    # Subtle midpoint diamond on edge {L_0, L_inf} for q_0
    mid01 = 0.5 * (coords[0] + coords[1])
    ax2.scatter([mid01[0]], [mid01[1]], s=38, marker="D", facecolor="#D97706", edgecolor="white", lw=0.8, zorder=5)
    ax2.annotate(
        r"$q_0 = q_{\{L_\infty, L_0\}}$" + "\n" + r"($T_\alpha$-fixed)",
        xy=(mid01[0], mid01[1]), xytext=(mid01[0] + 0.34, mid01[1] + 0.22),
        fontsize=8.0, color="#B45309", ha="left", va="center",
        arrowprops=dict(arrowstyle="->", color="#B45309", lw=0.85, shrinkA=1, shrinkB=4),
        zorder=8
    )

    # Draw nodes
    for i in range(9):
        if i == 0:
            fc, ec, sz = "#B91C1C", "#7F1D1D", 145
        elif i == 1:
            fc, ec, sz = "#1E3A8A", "#0F172A", 115
        else:
            fc, ec, sz = "#334155", "#0F172A", 95
        ax2.scatter([coords[i, 0]], [coords[i, 1]], s=sz, facecolor=fc, edgecolor="white", linewidth=1.5, zorder=6)

        # Label placement radially outward
        r_lab = 1.19
        if i == 0:
            r_lab = 1.17
        elif i in (5, 6):
            r_lab = 1.24
        elif i in (4, 7):
            r_lab = 1.26
        lx, ly = r_lab * np.cos(angles[i]), r_lab * np.sin(angles[i])
        ha = "center"
        if np.cos(angles[i]) > 0.25:
            ha = "left"
            lx = (1.13 if i != 1 else 1.15) * np.cos(angles[i])
        elif np.cos(angles[i]) < -0.25:
            ha = "right"
            lx = 1.14 * np.cos(angles[i])
        va = "center"
        if i == 0:
            va = "bottom"
            ly = 1.12
        ax2.text(
            lx, ly, labels[i],
            fontsize=9.5 if i == 0 else 8.8,
            fontweight="bold" if i == 0 else "normal",
            color="#B91C1C" if i == 0 else ("#1E3A8A" if i == 1 else "#0F172A"),
            ha=ha, va=va, zorder=7
        )

    # Clean bottom legend for Panel (b)
    leg_b = [
        Line2D([0], [0], color="#B91C1C", lw=1.9, label=r"$8$ vanishing even $\theta$ on $L_0$ (incl. $q_0$; $3$ b/step)"),
        Line2D([0], [0], color="#D97706", lw=2.4, label=r"Unique $T_\alpha$-fixed $q_0$ ($36 = 1 + 5\!\cdot\!7$)"),
        Line2D([0], [0], color="#CBD5E1", lw=1.1, label=r"Remaining $28$ even $\theta$ ($\binom{9}{2}=36$ total)"),
    ]
    ax2.legend(
        handles=leg_b, loc="lower center", bbox_to_anchor=(0.5, -0.15),
        frameon=True, facecolor="#F8FAFC", edgecolor="#CBD5E1",
        fontsize=8.0, ncol=1, borderpad=0.45
    )

    ax2.set_xlim(-1.58, 1.58)
    ax2.set_ylim(-1.32, 1.32)
    ax2.set_title(r"(b) $K_9$ on $\mathbb{P}^1(\mathbb{F}_8)$: $\Theta_{\mathrm{even}} \leftrightarrow \binom{\mathbb{P}^1(\mathbb{F}_8)}{2}$", pad=8)

    plt.subplots_adjust(left=0.06, right=0.98, top=0.91, bottom=0.14)
    out_path = os.path.join(OUT_DIR, "fig1_quartic_and_k9.pdf")
    fig.savefig(out_path, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    print(f"[OK] Saved {out_path}")


def make_figure2():
    # Exact Eichler mass formulas:
    #   g = 1 (elliptic):      |V| ~ p / 12    => log2(p) = log2|V| + log2(12)
    #   g = 2 (Humbert H_5):   |V| ~ p^2 / 60  => log2(p) = (log2|V| + log2(60)) / 2
    #   g = 3 (Cubic-RM H_7):  |V| ~ p^3 / 84  => log2(p) = (log2|V| + log2(84)) / 3
    def p_g1(logV): return logV + np.log2(12.0)
    def p_h5(logV): return (logV + np.log2(60.0)) / 2.0
    def p_h7(logV): return (logV + np.log2(84.0)) / 3.0

    targets = [
        ("Grover-128\n" + r"($|V|\!\sim\!2^{256}$)", 256.0),
        ("Tani-128 / 192b*\n" + r"($|V|\!\sim\!2^{384}$)", 384.0),
        ("Tani-192\n" + r"($|V|\!\sim\!2^{576}$)", 576.0),
        ("Tani-256\n" + r"($|V|\!\sim\!2^{768}$)", 768.0),
    ]
    labels = [t[0] for t in targets]
    logVs = np.array([t[1] for t in targets])

    vals_g1 = p_g1(logVs)
    vals_h5 = p_h5(logVs)
    vals_h7 = p_h7(logVs)

    print("[Fig 2] Exact required log2(p) values:")
    for lbl, lv, v1, v2, v3 in zip(["Grover-128", "Tani-128/G192", "Tani-192", "Tani-256"], logVs, vals_g1, vals_h5, vals_h7):
        print(f"  {lbl:14s} (log2|V|={lv:3.0f}): g=1: {v1:5.1f}b | H_5: {v2:5.1f}b | H_7: {v3:5.1f}b  (ratio g1/H7 = {v1/v3:.2f}x)")

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.0, 4.35),
        gridspec_kw={"width_ratios": [1.18, 1.0], "wspace": 0.24}
    )

    # Palette: slate-gray (g=1), steel-blue (H_5), rich crimson (H_7)
    col_g1 = "#64748B"
    col_h5 = "#1D4ED8"
    col_h7 = "#B91C1C"

    # ---- PANEL (a): Grouped Bar Chart ----
    x = np.arange(len(targets))
    w = 0.255

    b1 = ax1.bar(x - w, vals_g1, width=w, color=col_g1, edgecolor="#334155", linewidth=0.7,
                 label=r"$g=1$ Elliptic ($|V|\!\sim\!p/12$, $1$ b/step)", zorder=3)
    b2 = ax1.bar(x,     vals_h5, width=w, color=col_h5, edgecolor="#1E3A8A", linewidth=0.7,
                 label=r"$g=2$ Humbert $\mathcal{H}_5$ ($|V|\!\sim\!p^2/60$, $2$ b/step)", zorder=3)
    b3 = ax1.bar(x + w, vals_h7, width=w, color=col_h7, edgecolor="#7F1D1D", linewidth=0.7,
                 label=r"$g=3$ Cubic-RM $\mathcal{H}_7$ ($|V|\!\sim\!p^3/84$, $3$ b/step)", zorder=3)

    ax1.grid(True, axis="y", linestyle=":", linewidth=0.6, color="#CBD5E1", zorder=0)
    ax1.set_axisbelow(True)

    # Exact bar labels above each bar
    for bars, col, fw in [(b1, "#334155", "normal"), (b2, "#1E3A8A", "normal"), (b3, "#991B1B", "bold")]:
        for bar in bars:
            h = bar.get_height()
            ax1.text(
                bar.get_x() + bar.get_width() / 2.0, h + 11.0,
                f"{h:.1f}", ha="center", va="bottom",
                fontsize=7.6, color=col, fontweight=fw
            )

    # Clean reduction callout placed in open white space over Tani-128 group
    ax1.annotate(
        r"$\approx 3\times$ smaller $p$",
        xy=(1 + w, vals_h7[1] + 45), xytext=(1.30, 315),
        fontsize=8.0, color="#991B1B", fontweight="bold", ha="center",
        arrowprops=dict(arrowstyle="->", color="#991B1B", lw=0.95),
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#FEF2F2", edgecolor="#FCA5A5", lw=0.7),
        zorder=6
    )

    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=8.6)
    ax1.set_ylim(0, 865)
    ax1.set_ylabel(r"Required prime bit-length $\log_2 p$")
    ax1.set_title(r"(a) Prime Bit-Length Across Generic Security Targets", pad=22)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="#CBD5E1", fontsize=8.0)

    # ---- PANEL (b): Continuous Scaling Curves ----
    lv_grid = np.linspace(200, 800, 300)
    ax2.grid(True, linestyle=":", linewidth=0.6, color="#CBD5E1", zorder=0)

    ax2.plot(lv_grid, p_g1(lv_grid), color=col_g1, lw=2.0, ls="--", label=r"$g=1$: slope $1$", zorder=3)
    ax2.plot(lv_grid, p_h5(lv_grid), color=col_h5, lw=2.1, ls="-.", label=r"$\mathcal{H}_5$: slope $1/2$", zorder=3)
    ax2.plot(lv_grid, p_h7(lv_grid), color=col_h7, lw=2.4, ls="-",  label=r"$\mathcal{H}_7$: slope $1/3$", zorder=4)

    # Highlight shaded savings region between g=1 and H_7
    ax2.fill_between(lv_grid, p_h7(lv_grid), p_g1(lv_grid), color="#FEE2E2", alpha=0.28, zorder=1)

    # Mark exact vertical reference lines at 256, 384, 512, 768 with labels cleanly above top spine
    refs = [
        (256, "Grover-128"),
        (384, "Tani-128"),
        (512, "Grover-256"),
        (768, "Tani-256"),
    ]
    for lv_r, name_r in refs:
        ax2.axvline(lv_r, color="#94A3B8", lw=0.8, ls=":", zorder=2)
        ax2.scatter([lv_r], [p_h7(lv_r)], s=28, facecolor=col_h7, edgecolor="white", lw=0.8, zorder=5)
        ax2.text(
            lv_r, 876, name_r, fontsize=7.5, color="#475569",
            ha="center", va="bottom", clip_on=False
        )

    # Annotate exact H_7 values cleanly below the H_7 curve
    ax2.annotate(
        "87.5 b", xy=(256, p_h7(256)), xytext=(285, 32),
        fontsize=8.2, color="#991B1B", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#991B1B", lw=0.85, shrinkB=4),
        zorder=6
    )
    ax2.annotate(
        "130.1 b", xy=(384, p_h7(384)), xytext=(430, 62),
        fontsize=8.2, color="#991B1B", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#991B1B", lw=0.85, shrinkB=4),
        zorder=6
    )
    ax2.annotate(
        "258.1 b", xy=(768, p_h7(768)), xytext=(665, 165),
        fontsize=8.2, color="#991B1B", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#991B1B", lw=0.85, shrinkB=4),
        zorder=6
    )

    ax2.set_xlim(200, 815)
    ax2.set_ylim(0, 865)
    ax2.set_xlabel(r"Target superspecial graph size $\log_2 |V|$")
    ax2.set_ylabel(r"Required prime bit-length $\log_2 p$")
    ax2.set_title(r"(b) Asymptotic $3\times$ Field-Size Collapse ($\mathcal{H}_7$ vs. $g=1$)", pad=22)
    ax2.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="#CBD5E1", fontsize=8.2)

    plt.subplots_adjust(left=0.06, right=0.98, top=0.89, bottom=0.14)
    out_path = os.path.join(OUT_DIR, "fig2_pqc_scaling.pdf")
    fig.savefig(out_path, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    print(f"[OK] Saved {out_path}")


if __name__ == "__main__":
    make_figure1()
    make_figure2()
