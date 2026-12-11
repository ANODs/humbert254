#!/usr/bin/env python3
"""
Generate publication-grade vector PDF figures for the standalone HumbertSign paper:
  - fig1_protocol.pdf: HumbertSign Dual-Compressed Protocol & Verification Flow on H_5
  - fig2_benchmarks_spectral.pdf: (a) pk+sig Byte-Size Comparison (log scale),
                                  (b) Measured Ramanujan Spectral Gaps across p = 11..53
"""
import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
import numpy as np

OUT_DIR = os.path.dirname(os.path.abspath(__file__))

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["STIXGeneral", "DejaVu Serif", "Times New Roman"],
    "mathtext.fontset": "cm",
    "axes.edgecolor": "#334155",
    "axes.linewidth": 0.85,
    "xtick.color": "#1E293B",
    "ytick.color": "#1E293B",
    "text.color": "#0F172A",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def make_fig1_protocol():
    fig, ax = plt.subplots(figsize=(11.0, 4.65))
    ax.set_xlim(0, 11.0)
    ax.set_ylim(0, 4.65)
    ax.axis("off")

    NAVY = "#1B365D"
    TEAL = "#0F766E"
    BLUE = "#1D4ED8"
    CRIMSON = "#B91C1C"
    SLATE = "#475569"
    BG_NODE = "#F8FAFC"
    BG_PK = "#EFF6FF"
    BG_COM = "#F0FDFA"
    BG_CH = "#FEF3C7"
    BG_PANEL = "#F8FAFC"

    # Left panel frame
    left_frame = FancyBboxPatch(
        (0.10, 0.14), 6.72, 4.38,
        boxstyle="round,pad=0.05,rounding_size=0.14",
        facecolor="#FFFFFF", edgecolor="#CBD5E1", linewidth=1.0
    )
    ax.add_patch(left_frame)
    ax.text(
        3.46, 4.26,
        r"$\mathbf{HumbertSign}$ Commutative Diagram on $\mathcal{G}_2(\mathcal{H}_5^{\mathrm{ssp}}, p)$",
        ha="center", va="center", fontsize=10.2, color=NAVY, fontweight="bold"
    )

    def draw_node(cx, cy, w, h, title, sub, fc, ec, title_color=NAVY):
        box = FancyBboxPatch(
            (cx - w / 2, cy - h / 2), w, h,
            boxstyle="round,pad=0.04,rounding_size=0.10",
            facecolor=fc, edgecolor=ec, linewidth=1.35, zorder=4
        )
        ax.add_patch(box)
        ax.text(cx, cy + 0.14, title, ha="center", va="center",
                fontsize=9.4, color=title_color, fontweight="bold", zorder=5)
        ax.text(cx, cy - 0.14, sub, ha="center", va="center",
                fontsize=7.4, color="#334155", zorder=5)

    # Carefully spaced node coordinates for zero collisions
    xL, xR = 1.48, 5.14
    yT, yB = 3.34, 1.24
    nw, nh = 1.94, 0.76

    draw_node(
        xL, yT, nw, nh,
        r"$X_{\mathrm{seed}} = X_{1,3/2}$",
        r"Known $\mathcal{O}_{\mathrm{seed}}$ (via $C_5$)",
        BG_NODE, SLATE, SLATE
    )
    draw_node(
        xR, yT, nw, nh,
        r"$X_{\mathrm{pk}} = (a_{\mathrm{pk}}, b_{\mathrm{pk}})$",
        r"Public key: $68\,\mathrm{B}$ / $128\,\mathrm{B}$",
        BG_PK, NAVY, NAVY
    )
    draw_node(
        xL, yB, nw, nh,
        r"$X_{\mathrm{com}}$ (omitted)",
        r"$\mathbf{0\ bytes\ on\ wire}$",
        BG_COM, TEAL, TEAL
    )
    draw_node(
        xR, yB, nw, nh,
        r"$X_{\mathrm{ch}}$",
        r"Non-backtracking join",
        BG_CH, "#B45309", "#92400E"
    )

    xMid = 0.5 * (xL + xR)

    # Arrow 1: X_seed -> X_pk
    ax.add_patch(FancyArrowPatch(
        (xL + nw / 2 + 0.08, yT), (xR - nw / 2 - 0.08, yT),
        arrowstyle="-|>,head_length=5.5,head_width=3.2",
        linestyle=(0, (4, 2.5)), linewidth=1.45, color=CRIMSON, zorder=3
    ))
    ax.text(xMid, yT + 0.22, r"Secret KeyGen: $I_{\mathrm{sk}}$",
            ha="center", va="center", fontsize=8.1, color=CRIMSON, fontweight="bold")
    ax.text(xMid, yT - 0.18, r"(never revealed)",
            ha="center", va="center", fontsize=7.1, color=CRIMSON, style="italic")

    # Arrow 2: X_seed -> X_com
    ax.add_patch(FancyArrowPatch(
        (xL, yT - nh / 2 - 0.07), (xL, yB + nh / 2 + 0.07),
        arrowstyle="-|>,head_length=5.5,head_width=3.2",
        linestyle=(0, (4, 2.5)), linewidth=1.35, color=SLATE, zorder=3
    ))
    ax.text(xL - 0.12, 0.5 * (yT + yB) + 0.11, r"Secret Commit",
            ha="right", va="center", fontsize=7.8, color=SLATE, fontweight="bold")
    ax.text(xL - 0.12, 0.5 * (yT + yB) - 0.11, r"walk $I_{\mathrm{com}}$",
            ha="right", va="center", fontsize=7.3, color=SLATE)

    # Arrow 3: X_pk -> X_ch
    ax.add_patch(FancyArrowPatch(
        (xR, yT - nh / 2 - 0.07), (xR, yB + nh / 2 + 0.07),
        arrowstyle="-|>,head_length=6.0,head_width=3.4",
        linewidth=1.85, color=NAVY, zorder=3
    ))
    ax.text(xR + 0.12, 0.5 * (yT + yB) + 0.24, r"$\mathbf{1.\ Response}\ \psi_{\mathrm{resp}}$",
            ha="left", va="center", fontsize=7.9, color=NAVY, fontweight="bold")
    ax.text(xR + 0.12, 0.5 * (yT + yB) + 0.01, r"$I_{\mathrm{resp}} \sim I_{\mathrm{ch}} I_{\mathrm{com}} \overline{I_{\mathrm{sk}}}$",
            ha="left", va="center", fontsize=7.5, color=NAVY)
    ax.text(xR + 0.12, 0.5 * (yT + yB) - 0.22, r"$\mathtt{resp\_bits}$ ($L_{\mathrm{resp}}$)",
            ha="left", va="center", fontsize=7.2, color="#334155")

    # Center badge (comfortably clear of dual reverse text)
    badge = FancyBboxPatch(
        (xMid - 0.84, 2.18), 1.68, 0.56,
        boxstyle="round,pad=0.04,rounding_size=0.08",
        facecolor="#F1F5F9", edgecolor="#94A3B8", linewidth=0.85, zorder=3
    )
    ax.add_patch(badge)
    ax.text(xMid, 2.55, r"$\mathcal{O}_5$-KLPT / $\pi_5$-coprime",
            ha="center", va="center", fontsize=7.4, color=NAVY, fontweight="bold")
    ax.text(xMid, 2.33, r"$\mathcal{O}_5 = \mathbb{Z}[\phi],\ h^+ = 1$",
            ha="center", va="center", fontsize=7.2, color="#334155")

    # Arrow 4a (upper curve): X_ch -> X_com
    ax.add_patch(FancyArrowPatch(
        (xR - nw / 2 - 0.08, yB + 0.16), (xL + nw / 2 + 0.08, yB + 0.16),
        connectionstyle="arc3,rad=0.18",
        arrowstyle="-|>,head_length=5.5,head_width=3.2",
        linewidth=1.7, color=TEAL, zorder=3
    ))
    ax.text(xMid, yB + 0.65, r"$\mathbf{2.\ Dual\ Reverse}\ \widehat{\psi}_{\mathrm{ch}}$",
            ha="center", va="center", fontsize=7.7, color=TEAL, fontweight="bold")
    ax.text(xMid, yB + 0.45, r"$\mathtt{dual\_ch\_bits}$ ($2L_{\mathrm{ch}}$ bits)",
            ha="center", va="center", fontsize=7.0, color=TEAL)

    # Arrow 4b (lower curve): X_com -> X_ch
    ax.add_patch(FancyArrowPatch(
        (xL + nw / 2 + 0.08, yB - 0.16), (xR - nw / 2 - 0.08, yB - 0.16),
        connectionstyle="arc3,rad=0.18",
        arrowstyle="-|>,head_length=5.5,head_width=3.2",
        linewidth=1.7, color=BLUE, zorder=3
    ))
    ax.text(xMid, yB - 0.56, r"$\mathbf{4.\ Forward\ Replay}\ \psi_{\mathrm{ch}}$",
            ha="center", va="center", fontsize=7.7, color=BLUE, fontweight="bold")
    ax.text(xMid, yB - 0.78, r"$c = \mathrm{SHAKE256}(\mathrm{pk} \parallel X_{\mathrm{com}} \parallel \mathrm{msg})$",
            ha="center", va="center", fontsize=7.0, color=BLUE)

    # Right panel: Wire Format & 4-Step Verify
    right_frame = FancyBboxPatch(
        (7.00, 0.14), 3.90, 4.38,
        boxstyle="round,pad=0.05,rounding_size=0.14",
        facecolor=BG_PANEL, edgecolor="#CBD5E1", linewidth=1.0
    )
    ax.add_patch(right_frame)
    ax.text(
        8.95, 4.26,
        r"Dual-Compressed Wire Format & Verify",
        ha="center", va="center", fontsize=9.6, color=NAVY, fontweight="bold"
    )

    wf_box = FancyBboxPatch(
        (7.18, 3.40), 3.54, 0.62,
        boxstyle="round,pad=0.03,rounding_size=0.07",
        facecolor="#FFFFFF", edgecolor=NAVY, linewidth=1.0
    )
    ax.add_patch(wf_box)
    ax.text(8.95, 3.84,
            r"Signature $\sigma = (\mathtt{resp\_bits}\;\|\;\mathtt{dual\_ch\_bits})$",
            ha="center", va="center", fontsize=7.9, color=NAVY, fontweight="bold")
    ax.text(8.95, 3.58,
            r"$3 + 2(L_{\mathrm{resp}}-1) + 2L_{\mathrm{ch}}$ bits  $\cdot$  $0$ $\mathbb{F}_{p^2}$ elements",
            ha="center", va="center", fontsize=7.3, color=TEAL)

    steps = [
        ("1", NAVY, r"Walk $X_{\mathrm{pk}} \to X_{\mathrm{ch}}$ ($\mathtt{resp\_bits}$)",
         r"$L_{\mathrm{resp}}$ Ferrari 2-bit steps + $t_{\mathrm{back}}$"),
        ("2", TEAL, r"Recover $X_{\mathrm{com}}$ from $X_{\mathrm{ch}}$",
         r"$L_{\mathrm{ch}}$ non-backtracking $\mathtt{dual\_ch\_bits}$"),
        ("3", "#6D28D9", r"Recompute Fiat–Shamir $c$",
         r"$c \leftarrow \mathrm{SHAKE256}(\mathrm{pk}\parallel X_{\mathrm{com}}\parallel\mathrm{msg})$"),
        ("4", BLUE, r"Replay $X_{\mathrm{com}} \to X'_{\mathrm{ch}}$ (challenge $c$)",
         r"Accept iff exact reverse & $X'_{\mathrm{ch}} = X_{\mathrm{ch}}$"),
    ]
    y_cursor = 3.00
    for num, col, head, desc in steps:
        circ = patches.Circle((7.40, y_cursor - 0.08), 0.145, facecolor=col, edgecolor="none", zorder=5)
        ax.add_patch(circ)
        ax.text(7.40, y_cursor - 0.085, num, ha="center", va="center",
                fontsize=7.8, color="white", fontweight="bold", zorder=6)
        ax.text(7.64, y_cursor, head, ha="left", va="center",
                fontsize=8.0, color=col, fontweight="bold")
        ax.text(7.64, y_cursor - 0.21, desc, ha="left", va="center",
                fontsize=7.2, color="#334155")
        y_cursor -= 0.70

    ax.text(
        8.95, 0.31,
        r"$P_{136}$: $\mathrm{pk}_{ab}+\sigma = 198\,\mathrm{B}$ (raw) / $153\,\mathrm{B}$ (Kani)",
        ha="center", va="center", fontsize=7.3, color=NAVY, fontweight="bold"
    )

    out_pdf = os.path.join(OUT_DIR, "fig1_protocol.pdf")
    fig.savefig(out_pdf, bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)
    print(f"Saved {out_pdf}")


def make_fig2_benchmarks_spectral():
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.4, 4.45),
        gridspec_kw={"width_ratios": [1.06, 1.16], "wspace": 0.27}
    )

    # =========================================================================
    # Panel (a): Horizontal Log-Scale pk + sig Byte-Size Comparison
    # =========================================================================
    labels = [
        "HumbertSign $P_{136}$\n(2D-Kani bound)",
        "HumbertSign $P_{136}$\n(Raw $\\mathcal{O}_5$-KLPT)",
        "SQIsign-NIST-R2\n(Level 1 ref.)",
        "HumbertSign $P_{256}$\n(2D-Kani bound)",
        "HumbertSign $P_{256}$\n(Raw $\\mathcal{O}_5$-KLPT)",
        "ML-DSA-44\n(FIPS 204 ref.)",
    ]

    pk_sizes = np.array([68, 68, 65, 128, 128, 1312], dtype=float)
    sig_sizes = np.array([85, 130, 148, 145, 219, 2420], dtype=float)
    tot_sizes = pk_sizes + sig_sizes

    y_pos = np.arange(len(labels))
    bar_h = 0.56

    fill_colors = ["#14B8A6", "#2563EB", "#CBD5E1", "#0D9488", "#1E40AF", "#CBD5E1"]
    edge_colors = ["#0F766E", "#1B365D", "#475569", "#0F766E", "#1B365D", "#64748B"]
    hatches = ["", "", "///", "", "", "///"]

    for i in range(len(labels)):
        kw = {"hatch": hatches[i]} if hatches[i] else {}
        ax1.barh(
            y_pos[i], tot_sizes[i] - 30.0, left=30.0, height=bar_h,
            color=fill_colors[i], edgecolor=edge_colors[i],
            linewidth=1.15, alpha=0.92, zorder=3, **kw
        )

    ax1.set_xscale("log")
    ax1.set_xlim(30, 75000)
    ax1.set_ylim(5.65, -0.78)
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(labels, fontsize=8.2)
    ax1.set_xlabel("Combined Public Key + Signature Size (Bytes, log scale)", fontsize=8.8)
    ax1.set_title(r"(a) Combined $\mathrm{pk}_{ab} + \sigma$ Wire Size", fontsize=10.0,
                  fontweight="bold", color="#1B365D", pad=8)

    # Reference line at SQIsign-NIST-R2 (213 B)
    ax1.axvline(213, color="#B91C1C", linestyle="--", linewidth=1.1, alpha=0.85, zorder=2)
    ax1.text(235, -0.58, "SQIsign-R2 (213 B)", color="#B91C1C", fontsize=7.4,
             va="center", ha="left", fontweight="bold")

    # Exact annotations cleanly to the right of every bar
    for i, (pk, sg, tot) in enumerate(zip(pk_sizes, sig_sizes, tot_sizes)):
        txt = f"{int(tot):,} B ({int(pk):,}+{int(sg):,})"
        weight = "bold" if i in (0, 1, 3, 4) else "normal"
        col = "#0F172A" if i in (0, 1, 3, 4) else "#475569"
        ax1.text(tot * 1.15, i, txt, va="center", ha="left", fontsize=7.6, fontweight=weight, color=col)

    # Legend cleanly in upper-right empty whitespace!
    p_kani = patches.Patch(facecolor="#14B8A6", edgecolor="#0F766E", label="HumbertSign (2D-Kani)")
    p_raw = patches.Patch(facecolor="#2563EB", edgecolor="#1B365D", label=r"HumbertSign (Raw $\mathcal{O}_5$-KLPT)")
    p_ref = patches.Patch(facecolor="#CBD5E1", edgecolor="#475569", hatch="///", label="Reference schemes")
    ax1.legend(handles=[p_kani, p_raw, p_ref], loc="upper right", bbox_to_anchor=(0.99, 0.90),
               fontsize=7.2, frameon=True, facecolor="white", edgecolor="#CBD5E1", framealpha=0.96)

    ax1.grid(axis="x", which="major", linestyle=":", linewidth=0.65, color="#CBD5E1", zorder=0)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # =========================================================================
    # Panel (b): Measured Ramanujan Spectral Gaps lambda_2 / (2*sqrt(k-1))
    # =========================================================================
    primes_str = ["11", "19", "29", "31", "13", "17", "23", "37", "53"]
    x_idx = np.arange(len(primes_str))

    b2 = 4.0
    b5 = 2.0 * math.sqrt(5.0)
    b11 = 2.0 * math.sqrt(11.0)

    lam2 = np.array([3.3723, 4.0000, 3.9754, 3.9521, 3.1563, 3.9819, 3.9151, 4.0000, 3.9962]) / b2
    lam5 = np.array([4.3723, 4.1554, 4.3723, 4.4675, 4.4286, 3.4006, 4.1407, 4.2203, 4.4332]) / b5
    lam11 = np.array([np.nan, 5.8730, 6.3723, 6.0000, 3.6751, 3.8472, 5.2361, 5.6983, 6.1638]) / b11

    # Shaded optimal Ramanujan region <= 1.00
    ax2.axhspan(0.48, 1.00, color="#F0FDF4", alpha=0.72, zorder=0)
    ax2.axhline(1.00, color="#B91C1C", linestyle="--", linewidth=1.25, zorder=2,
                label=r"Ramanujan bound $\lambda_2 = 2\sqrt{k-1}$")

    # Vertical dotted separator between Split and Inert regimes
    ax2.axvline(3.5, color="#94A3B8", linestyle=":", linewidth=1.15, zorder=1)

    # Clean group badges above the threshold line (zero collision with data!)
    ax2.text(1.5, 1.062, r"Split $p \equiv 1,4\ (\mathrm{mod}\ 5)$: $B_{p,\infty}\!\otimes\!\mathbb{Q}(\sqrt{5})$",
             ha="center", va="center", fontsize=7.4, color="#1E293B", fontweight="bold",
             bbox=dict(boxstyle="round,pad=0.22", facecolor="#F8FAFC", edgecolor="#CBD5E1"))
    ax2.text(6.0, 1.062, r"Inert $p \equiv 2,3\ (\mathrm{mod}\ 5)$: Icosian $\mathcal{O}_0(p)$",
             ha="center", va="center", fontsize=7.4, color="#1E293B", fontweight="bold",
             bbox=dict(boxstyle="round,pad=0.22", facecolor="#F8FAFC", edgecolor="#CBD5E1"))

    # Plot split (0..3) and inert (4..8) as separate connected segments so no artificial line crosses divider!
    s_sl, i_sl = slice(0, 4), slice(4, 9)
    ax2.plot(x_idx[s_sl], lam2[s_sl], marker="o", markersize=6.0, linewidth=1.6, color="#1B365D",
             label=r"$T_2$ (deg $5$, bound $4.000$)", zorder=4)
    ax2.plot(x_idx[i_sl], lam2[i_sl], marker="o", markersize=6.0, linewidth=1.6, color="#1B365D", zorder=4)

    ax2.plot(x_idx[s_sl], lam5[s_sl], marker="s", markersize=5.6, linewidth=1.6, color="#0F766E",
             label=r"$T_{\pi_5}$ (deg $6$, bound $4.472$)", zorder=5)
    ax2.plot(x_idx[i_sl], lam5[i_sl], marker="s", markersize=5.6, linewidth=1.6, color="#0F766E", zorder=5)

    ax2.plot(x_idx[1:4], lam11[1:4], marker="^", markersize=6.2, linewidth=1.6, color="#D97706",
             label=r"$T_{\pi_{11}}$ (deg $12$, bound $6.633$)", zorder=4)
    ax2.plot(x_idx[i_sl], lam11[i_sl], marker="^", markersize=6.2, linewidth=1.6, color="#D97706", zorder=4)

    # Note ramified p=11 cleanly
    ax2.text(0.0, 0.785, r"($\pi_{11}$ ram.)", ha="center", va="center",
             fontsize=6.8, color="#B45309", style="italic")

    ax2.set_xticks(x_idx)
    ax2.set_xticklabels([f"${p}$" for p in primes_str], fontsize=8.3)
    ax2.set_ylim(0.50, 1.115)
    ax2.set_xlim(-0.5, 8.5)
    ax2.set_ylabel(r"Normalized Spectral Ratio $\lambda_2 / (2\sqrt{k-1})$", fontsize=8.8)
    ax2.set_xlabel("Prime Characteristic $p$ (Exact Quaternion Brandt Matrices)", fontsize=8.8)
    ax2.set_title(r"(b) Certified Ramanujan Expansion ($T_2, T_{\pi_5}, T_{\pi_{11}}$)", fontsize=10.0,
                  fontweight="bold", color="#1B365D", pad=8)

    # Legend cleanly in the completely empty lower-left quadrant!
    ax2.legend(loc="lower left", bbox_to_anchor=(0.015, 0.02), fontsize=7.2, frameon=True,
               facecolor="white", edgecolor="#CBD5E1", framealpha=0.96)
    ax2.grid(axis="y", linestyle=":", linewidth=0.65, color="#CBD5E1", zorder=0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    out_pdf = os.path.join(OUT_DIR, "fig2_benchmarks_spectral.pdf")
    fig.savefig(out_pdf, bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)
    print(f"Saved {out_pdf}")


if __name__ == "__main__":
    make_fig1_protocol()
    make_fig2_benchmarks_spectral()
