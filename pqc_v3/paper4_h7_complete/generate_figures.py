#!/usr/bin/env python3
"""
Generate publication-grade vector PDF figures for Paper 4:
  "Explicit Degree-10 Defining Equations of the Genus-3 Hilbert Modular Threefold H_7 subset P^7,
   Cryptographic-Scale Cubic O_7^+-KLPT, and H1 2027 Hybrid Post-Quantum Signatures"

Outputs (saved in the script's directory):
  - fig1_h7_deg10_and_135.pdf
      (a) 135-neighbor (2,2,2)-isogeny discrimination (9 phi_7-stable vs 126 non-phi_7)
          + inset Jacobian rank-4 singular-value spectrum
      (b) WHT-16 3-bit/step Rust measured hash latency & cross-track Humbert7Sign Verify projections
  - fig2_cubic_klpt_and_hybrid.pdf
      (a) Top: Degree-independence / genus-invariance scaling (e_2 / log_2 p across g=2,3 and split/inert)
          Bottom: O_7^+[i] Voronoi deep-hole (R_3^2 = 53/28) vs 1-hop facet check norm bounds
      (b) H1 2027 hybrid wire footprint (ML-DSA-44 baseline vs +HumbertSign / +Humbert7Sign / +SLH-DSA / +LWE)
"""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec, GridSpecFromSubplotSpec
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

NAVY = "#1B365D"
TEAL = "#0F766E"
TEAL_LIGHT = "#CCFBF1"
BLUE = "#1D4ED8"
AMBER = "#B45309"
CRIMSON = "#B91C1C"
SLATE = "#475569"
BG_PANEL = "#F8FAFC"


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.5, 4.65),
        gridspec_kw={"width_ratios": [1.15, 1.0], "wspace": 0.25}
    )

    # ------------------------------------------------------------------
    # Panel (a): 135-Neighbor Discrimination + Jacobian Rank-4 Inset
    # ------------------------------------------------------------------
    classes = [
        r"$\phi_7$-stable" + "\n" + r"($L_\infty, L_0\mathrm{-}L_7$)" + "\n" + r"$n=9$",
        r"Non-$\phi_7$ ($r=0$)" + "\n" + r"Complementary" + "\n" + r"$n=56$",
        r"Non-$\phi_7$ ($r=1,2$)" + "\n" + r"Schubert cells" + "\n" + r"$n=70$",
    ]
    x_pos = np.array([0.0, 1.0, 2.0])

    # Separation corridor between max_pass = 2.18e-14 and min_fail = 0.642
    ax1.axhspan(2.18e-14, 0.642, color="#F1F5F9", alpha=0.85, zorder=1)
    ax1.axhline(1e-8, color=SLATE, linestyle="--", linewidth=0.95, zorder=2)
    ax1.text(
        2.44, 2.4e-8, r"Acceptance threshold ($10^{-8}$)",
        ha="right", va="bottom", fontsize=7.5, color=SLATE, style="italic", zorder=3
    )

    # 1) 9 phi_7-stable: <= 2.18e-14
    ax1.bar(
        x_pos[0], 2.18e-14, bottom=1e-17, width=0.46,
        color=TEAL, edgecolor="#064E3B", linewidth=1.0, alpha=0.90, zorder=3
    )
    ax1.scatter([x_pos[0]], [2.18e-14], color="#064E3B", s=34, zorder=5)
    ax1.text(
        x_pos[0], 7.0e-14, "9 / 9 ACCEPTED\n" + r"$\max = 2.18\times 10^{-14}$",
        ha="center", va="bottom", fontsize=7.8, fontweight="bold", color=TEAL
    )

    # 2) 56 non-phi_7 complementary: min = 0.750
    ax1.bar(
        x_pos[1], 18.0 - 0.750, bottom=0.750, width=0.46,
        color=CRIMSON, edgecolor="#7F1D1D", linewidth=1.0, alpha=0.86, zorder=3
    )
    ax1.scatter([x_pos[1]], [0.750], color="#7F1D1D", s=34, zorder=5)
    ax1.text(
        x_pos[1], 0.25, "0 / 56\n" + r"$\min = 0.750$",
        ha="center", va="top", fontsize=7.8, fontweight="bold", color=CRIMSON
    )

    # 3) 70 non-phi_7 Schubert: min = 0.642
    ax1.bar(
        x_pos[2], 18.0 - 0.642, bottom=0.642, width=0.46,
        color=AMBER, edgecolor="#78350F", linewidth=1.0, alpha=0.86, zorder=3
    )
    ax1.scatter([x_pos[2]], [0.642], color="#78350F", s=34, zorder=5)
    ax1.text(
        x_pos[2], 0.21, "0 / 70\n" + r"$\min = 0.642$",
        ha="center", va="top", fontsize=7.8, fontweight="bold", color=AMBER
    )

    # Double-headed gap arrow on the left-center
    ax1.annotate(
        "", xy=(0.43, 0.642), xytext=(0.43, 2.18e-14),
        arrowprops=dict(arrowstyle="<->", color=NAVY, lw=1.35), zorder=6
    )
    ax1.text(
        0.50, 2.2e-5, r"$\mathbf{3 \times 10^{13}\times}$" + "\nseparation gap\n(0 false positives)",
        ha="left", va="center", fontsize=7.9, color=NAVY,
        bbox=dict(boxstyle="round,pad=0.28", fc="white", ec="#CBD5E1", lw=0.85),
        zorder=6
    )

    ax1.set_yscale("log")
    ax1.set_ylim(1e-17, 50.0)
    ax1.set_xlim(-0.48, 2.52)
    ax1.set_xticks(x_pos)
    ax1.set_xticklabels(classes, fontsize=8.0)
    ax1.set_ylabel(r"Normalized 4-Equation Residual $\max_{k \leq 4} |F_k(u)| / |P_0(u)|$", fontsize=8.6)
    ax1.set_title(r"(a) Exact 9-vs-126 Discrimination Across All 135 $(2,2,2)$-Neighbors", fontsize=9.6, fontweight="bold", color=NAVY, pad=9)
    ax1.grid(axis="y", which="major", linestyle=":", alpha=0.45, zorder=0)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # Cleanly placed inset strictly below the 10^-8 dashed line (y in [0.06..0.38] of axes height)
    ax_in = ax1.inset_axes([0.50, 0.08, 0.47, 0.30])
    sv_idx = np.arange(1, 7)
    sv_6 = [0.358, 0.178, 0.126, 0.0648, 2.08e-16, 8.59e-17]
    bar_cols = [NAVY, NAVY, NAVY, NAVY, "#94A3B8", "#94A3B8"]
    ax_in.bar(sv_idx, sv_6, width=0.56, color=bar_cols, edgecolor="#1E293B", linewidth=0.6, zorder=3)
    ax_in.set_yscale("log")
    ax_in.set_ylim(1e-17, 3.0)
    ax_in.set_xticks(sv_idx)
    ax_in.set_xticklabels([r"$\sigma_1$", r"$\sigma_2$", r"$\sigma_3$", r"$\sigma_4$", r"$\sigma_5$", r"$\sigma_6$"], fontsize=6.9)
    ax_in.set_yticks([1e-16, 1e-8, 1e0])
    ax_in.tick_params(axis="y", labelsize=6.5)
    ax_in.set_title(r"Jacobian $J(u)$: Rank $4$ ($\dim = 7-4=3$)", fontsize=7.0, fontweight="bold", color=NAVY, pad=2.5)
    ax_in.axvline(4.5, color=CRIMSON, linestyle=":", linewidth=0.95)
    ax_in.text(5.5, 4e-11, r"$\approx 2\times 10^{-16}$", ha="center", va="bottom", fontsize=6.3, color=CRIMSON)
    ax_in.set_facecolor("#FFFFFF")
    ax_in.patch.set_alpha(0.98)
    ax_in.grid(axis="y", linestyle=":", alpha=0.4, zorder=0)
    for sp in ("top", "right"):
        ax_in.spines[sp].set_visible(False)
    for sp in ("bottom", "left"):
        ax_in.spines[sp].set_color("#475569")
        ax_in.spines[sp].set_linewidth(0.75)

    # ------------------------------------------------------------------
    # Panel (b): WHT-16 3-Bit/Step Rust Benchmarks & Humbert7Sign Verify
    # ------------------------------------------------------------------
    groups = [
        r"Grover-128 ($p_{88}=2^{87}+243$)" + "\n" + r"$|V|\sim 2^{256}$, $25.7\,\mu\mathrm{s/step}$",
        r"Tani-128 ($p_{130}=2^{129}+75$)" + "\n" + r"$|V|\sim 2^{384}$, $44.1\,\mu\mathrm{s/step}$",
    ]
    gx = np.arange(len(groups))
    w = 0.25

    hash_ms = [2.210, 5.641]
    kani_ms = [6.73, 15.25]   # 262 * 25.70 us; 346 * 44.07 us
    raw_ms  = [9.95, 22.52]   # 387 * 25.70 us; 511 * 44.07 us

    b1 = ax2.bar(
        gx - w, hash_ms, width=w, color=TEAL, edgecolor="#064E3B", linewidth=0.95,
        label=r"$\mathcal{H}_7$-CGL Hash (Rust Measured: 258b / 384b)", zorder=3
    )
    b2 = ax2.bar(
        gx, kani_ms, width=w, color="#93C5FD", edgecolor=NAVY, linewidth=0.95,
        hatch="///", label=r"$\mathsf{Humbert7Sign}$ Verify (3D-Kani, Cross-Track Proj.)", zorder=3
    )
    b3 = ax2.bar(
        gx + w, raw_ms, width=w, color="#FDE68A", edgecolor=AMBER, linewidth=0.95,
        hatch="xxx", label=r"$\mathsf{Humbert7Sign}$ Verify (Raw KLPT, Cross-Track Proj.)", zorder=3
    )

    for rect, val in zip(b1, hash_ms):
        ax2.text(
            rect.get_x() + rect.get_width() / 2, val + 0.45,
            f"{val:.2f} ms", ha="center", va="bottom",
            fontsize=8.0, fontweight="bold", color=TEAL
        )
    for rect, val, lbl in zip(b2, kani_ms, ["~6.7 ms\n(262 st)", "~15.3 ms\n(346 st)"]):
        ax2.text(
            rect.get_x() + rect.get_width() / 2, val + 0.45,
            lbl, ha="center", va="bottom",
            fontsize=7.4, fontweight="bold", color=NAVY
        )
    for rect, val, lbl in zip(b3, raw_ms, ["~10.0 ms\n(387 st)", "~22.5 ms\n(511 st)"]):
        ax2.text(
            rect.get_x() + rect.get_width() / 2, val + 0.45,
            lbl, ha="center", va="bottom",
            fontsize=7.4, fontweight="bold", color=AMBER
        )

    ax2.text(
        0.02, 0.72,
        "WHT-16 Rust vs Python:\n"
        r"$\bullet\; p_{88}$: $25.7\,\mu\mathrm{s}$ vs $390\,\mu\mathrm{s}$ ($\mathbf{15.2\times}$)" + "\n"
        r"$\bullet\; p_{130}$: $44.1\,\mu\mathrm{s}$ vs $600\,\mu\mathrm{s}$ ($\mathbf{13.6\times}$)" + "\n"
        r"$\bullet$ Bit-exact Py $\leftrightarrow$ Rust (0 warnings)",
        transform=ax2.transAxes, ha="left", va="top", fontsize=7.3, color="#1E293B",
        bbox=dict(boxstyle="round,pad=0.35", fc=BG_PANEL, ec="#CBD5E1", lw=0.85),
        zorder=5
    )

    ax2.set_ylim(0, 29.2)
    ax2.set_xticks(gx)
    ax2.set_xticklabels(groups, fontsize=8.2)
    ax2.set_ylabel("Single-Core Latency on Apple M4 Pro (ms)", fontsize=8.6)
    ax2.set_title(r"(b) WHT-16 3-Bit/Step Rust Hash & Cross-Track Verify Latency", fontsize=9.6, fontweight="bold", color=NAVY, pad=9)
    ax2.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="#CBD5E1", fontsize=7.25)
    ax2.grid(axis="y", linestyle=":", alpha=0.45, zorder=0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    fig.subplots_adjust(left=0.075, right=0.985, top=0.90, bottom=0.16, wspace=0.25)
    out = os.path.join(OUT_DIR, "fig1_h7_deg10_and_135.pdf")
    fig.savefig(out, format="pdf", bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2():
    fig = plt.figure(figsize=(11.6, 5.05))
    gs = GridSpec(1, 2, figure=fig, width_ratios=[1.05, 1.15], wspace=0.36)

    # Left column split cleanly into two non-overlapping stacked panels (a1) and (a2)
    gs_left = GridSpecFromSubplotSpec(2, 1, subplot_spec=gs[0], height_ratios=[1.35, 1.0], hspace=0.52)
    ax1a = fig.add_subplot(gs_left[0])
    ax1b = fig.add_subplot(gs_left[1])
    ax2  = fig.add_subplot(gs[1])

    # ------------------------------------------------------------------
    # Panel (a1): Degree-Independence / Genus-Invariance (e_2 / log_2 p)
    # ------------------------------------------------------------------
    labels = [
        r"$g=2$ $\mathcal{H}_5$" + "\n" + r"$P_{136}$",
        r"$g=2$ $\mathcal{H}_5$" + "\n" + r"$P_{256}$",
        r"$g=3$ $\mathcal{H}_7$" + "\n" + r"$P_{88}$ Split",
        r"$g=3$ $\mathcal{H}_7$" + "\n" + r"$P_{88}$ Inert",
        r"$g=3$ $\mathcal{H}_7$" + "\n" + r"$P_{130}$ Split",
        r"$g=3$ $\mathcal{H}_7$" + "\n" + r"$P_{130}$ Inert",
    ]
    ratios = [3.28, 3.15, 3.35, 3.36, 3.25, 3.24]
    colors = [SLATE, SLATE, TEAL, "#14B8A6", NAVY, BLUE]
    xp = np.arange(len(labels))

    ax1a.axhline(3.0, color=CRIMSON, linestyle="--", linewidth=1.2, zorder=4)
    ax1a.axhline(2.0, color=AMBER, linestyle=":", linewidth=1.1, zorder=4)

    bars = ax1a.bar(xp, ratios, width=0.52, color=colors, edgecolor="#0F172A", linewidth=0.8, alpha=0.92, zorder=3)
    for r, val in zip(bars, ratios):
        ax1a.text(
            r.get_x() + r.get_width() / 2, val + 0.08, f"{val:.2f}×",
            ha="center", va="bottom", fontsize=7.4, fontweight="bold", color="#0F172A"
        )

    # Put the theory annotation cleanly ABOVE the bars at y=3.92 so zero overlap!
    ax1a.text(
        2.5, 4.02,
        r"Theory: $e_2/\log_2 p \to 3.0$ (red dashed)  $\cdot$  Ideal $g\mathrm{D}$-Kani: $2.0$ (amber dotted)",
        ha="center", va="center", fontsize=7.0, color="#1E293B",
        bbox=dict(boxstyle="round,pad=0.22", fc="#FFF7ED", ec="#FDBA74", lw=0.7),
        zorder=5
    )

    ax1a.set_ylim(1.5, 4.35)
    ax1a.set_xlim(-0.55, 5.55)
    ax1a.set_xticks(xp)
    ax1a.set_xticklabels(labels, fontsize=7.3)
    ax1a.set_yticks([2.0, 2.5, 3.0, 3.5])
    ax1a.set_ylabel(r"$e_2 / \log_2 p$", fontsize=8.4)
    ax1a.set_title(r"(a) Genus-Invariance Law ($g\cdot e_2 \approx 3\log_2|V|$) & $\mathcal{O}_7^+[i]$ Rounding", fontsize=9.4, fontweight="bold", color=NAVY, pad=8)
    ax1a.grid(axis="y", linestyle=":", alpha=0.45, zorder=0)
    ax1a.spines["top"].set_visible(False)
    ax1a.spines["right"].set_visible(False)

    # ------------------------------------------------------------------
    # Panel (a2): O_7^+[i] Voronoi Deep Hole R_3^2 = 53/28 vs 1-Hop Facet
    # ------------------------------------------------------------------
    v_labels = [
        r"1-Hop Facet (0/10k fail)",
        r"$\ell_2$-Voronoi ($R_3^2=\frac{53}{28}$)",
        r"Reduced basis box",
        r"Naive $\{1,\alpha,\alpha^2\}$ box",
    ]
    v_vals = [0.985, 1.907, 21.125, 35.125]
    v_cols = [TEAL, AMBER, "#94A3B8", CRIMSON]
    vy = np.arange(len(v_labels))
    ax1b.barh(vy, v_vals, height=0.58, color=v_cols, edgecolor="#1E293B", linewidth=0.7, zorder=3)
    ax1b.axvline(1.0, color=NAVY, linestyle="--", linewidth=1.05, zorder=4)
    ax1b.text(1.06, 3.45, r"$N=1$ threshold", fontsize=7.0, color=NAVY, fontweight="bold", va="bottom", ha="left")
    for y_i, v, extra in zip(vy, v_vals, [" (PASS: < 1)", " (0.12% fail)", "", ""]):
        ax1b.text(
            v * 1.12, y_i, f"{v:.3g}{extra}",
            va="center", ha="left", fontsize=7.1, fontweight="bold",
            color=TEAL if y_i == 0 else "#0F172A"
        )
    ax1b.set_xscale("log")
    ax1b.set_xlim(0.45, 130.0)
    ax1b.set_ylim(-0.55, 3.85)
    ax1b.set_yticks(vy)
    ax1b.set_yticklabels(v_labels, fontsize=7.4)
    ax1b.set_xlabel(r"Max Remainder Norm $N_{K_6/\mathbb{Q}}(\delta)$ in $\mathcal{O}_7^+[i]$-Cornacchia", fontsize=8.0)
    ax1b.tick_params(axis="x", labelsize=7.3)
    ax1b.grid(axis="x", linestyle=":", alpha=0.45, zorder=0)
    ax1b.spines["top"].set_visible(False)
    ax1b.spines["right"].set_visible(False)

    # ------------------------------------------------------------------
    # Panel (b): H1 2027 Hybrid Wire Footprint (pk + sig in Bytes)
    # ------------------------------------------------------------------
    hyb_names = [
        r"$\mathsf{ML\mathrm{-}DSA\mathrm{-}44}$ (FIPS 204)",
        r"$+\,\mathsf{HumbertSign}$ ($P_{136}$ Kani)",
        r"$+\,\mathsf{HumbertSign}$ ($P_{136}$ Raw)",
        r"$+\,\mathsf{Humbert7Sign}$ ($P_{88}$ Raw*)",
        r"$+\,\mathsf{SQIsign\mathrm{-}R2}$ (L1)",
        r"$+\,\mathsf{HumbertSign}$ ($P_{256}$ Kani)",
        r"$+\,\mathsf{HumbertSign}$ ($P_{256}$ Raw)",
        r"$+\,\mathsf{SLH\mathrm{-}DSA\mathrm{-}128s}$ (FIPS 205)",
        r"$+\,\mathsf{Unstructured\mathrm{-}LWE}$",
    ]
    base_bytes = np.array([3732] * len(hyb_names))
    total_bytes = np.array([3732, 3889, 3934, 3932, 3949, 4009, 4083, 11624, 21208])
    extra_bytes = total_bytes - base_bytes
    overheads = [
        "baseline",
        "+4.2%",
        "+5.4%",
        "+5.4%",
        "+5.8%",
        "+7.4%",
        "+9.4%",
        "+211.5%",
        "+468.3%",
    ]
    add_colors = [
        SLATE, TEAL, TEAL, BLUE, "#64748B", NAVY, NAVY, AMBER, CRIMSON
    ]

    hy = np.arange(len(hyb_names))[::-1]
    ax2.barh(
        hy, base_bytes, height=0.64, color="#E2E8F0", edgecolor="#64748B",
        linewidth=0.7, label=r"$\mathsf{ML\mathrm{-}DSA\mathrm{-}44}$ base ($3{,}732\,\mathrm{B}$)", zorder=3
    )
    ax2.barh(
        hy, extra_bytes, left=base_bytes, height=0.64, color=add_colors,
        edgecolor="#0F172A", linewidth=0.7, label="Added 2nd PQ family + 4 B framing", zorder=3
    )

    for yi, tot, ov, col in zip(hy, total_bytes, overheads, add_colors):
        txt_col = col if col != "#64748B" else "#334155"
        ax2.text(
            tot + 320, yi, f"{tot:,} B ({ov})",
            va="center", ha="left", fontsize=7.55,
            fontweight="bold" if ov != "baseline" and ov != "+5.8%" else "normal",
            color=txt_col
        )

    ax2.axvline(3732, color=SLATE, linestyle=":", linewidth=0.9, zorder=2)
    ax2.set_xlim(0, 31500)
    ax2.set_yticks(hy)
    ax2.set_yticklabels(hyb_names, fontsize=7.8)
    ax2.set_xlabel(r"Total Wire Footprint $\mathsf{pk} + \mathsf{sig}$ (Bytes)", fontsize=8.5)
    ax2.set_title(r"(b) H1 2027 Strong-Nesting Hybrid Footprint vs. $\mathsf{ML\mathrm{-}DSA\mathrm{-}44}$", fontsize=9.4, fontweight="bold", color=NAVY, pad=8)
    # Place legend cleanly in upper right (huge empty space above the bottom two long bars!)
    ax2.legend(loc="upper right", frameon=True, facecolor="white", edgecolor="#CBD5E1", fontsize=7.3)
    ax2.grid(axis="x", linestyle=":", alpha=0.45, zorder=0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    # Callout box cleanly below the legend in middle-right whitespace
    ax2.text(
        0.975, 0.72,
        "Cross-family hedging\n(Mod-LWE + Isogeny):\n"
        r"$\mathbf{+4.2\%\ \mathrm{to}\ +9.4\%}$ wire" + "\n"
        r"($20\times$–$50\times$ less overhead" + "\n"
        r"than SLH-DSA / LWE)",
        transform=ax2.transAxes, ha="right", va="top", fontsize=7.3, color=NAVY,
        bbox=dict(boxstyle="round,pad=0.35", fc=TEAL_LIGHT, ec=TEAL, lw=0.85),
        zorder=5
    )

    fig.subplots_adjust(left=0.08, right=0.985, top=0.91, bottom=0.12)
    out = os.path.join(OUT_DIR, "fig2_cubic_klpt_and_hybrid.pdf")
    fig.savefig(out, format="pdf", bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
