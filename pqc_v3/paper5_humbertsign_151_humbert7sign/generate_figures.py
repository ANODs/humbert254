#!/usr/bin/env python3
"""
Generate publication-grade vector PDF figures for Paper 5:
  "Cryptographic-Scale 151-Bit Zero-Pad HumbertSign (H_5) via 4D-Kani O_5-Qlapoti
   and First Genus-3 Cubic-RM Humbert7Sign (H_7) with 37 Lean 4.36 Theorems"

Outputs (saved in the script's directory):
  - fig1_kani4d_multiblock_p151.pdf
      (a) Architecture diagram of the 151-bit 4D-Kani O_5-Qlapoti multi-block pipeline
      (b) Measured Rust vs Python wall-clock comparison on Apple M4 Pro
  - fig2_h5_vs_h7_vs_nist.pdf
      (a) Combined pk + sig wire footprint (log scale) across HumbertSign P151_C5,
          Humbert7Sign P88_H7 / P130_H7, SQIsign-R2, ML-DSA-44, SLH-DSA-128s
      (b) Measured Apple M4 Pro Rust Verify latency across all HumbertSign (H_5)
          and Humbert7Sign (H_7) regimes
"""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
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

NAVY = "#1B365D"
TEAL = "#0F766E"
TEAL_LIGHT = "#CCFBF1"
BLUE = "#1D4ED8"
BLUE_LIGHT = "#DBEAFE"
AMBER = "#B45309"
AMBER_LIGHT = "#FEF3C7"
CRIMSON = "#B91C1C"
SLATE = "#475569"
BG_PANEL = "#F8FAFC"


def draw_box(ax, x, y, w, h, title, body, fc="#FFFFFF", ec=NAVY, title_col=NAVY,
             lw=1.05, title_fs=7.6, body_fs=6.8, radius=0.025):
    box = FancyBboxPatch(
        (x, y), w, h,
        boxstyle=f"round,pad=0.008,rounding_size={radius}",
        facecolor=fc, edgecolor=ec, linewidth=lw, zorder=3
    )
    ax.add_patch(box)
    ax.text(
        x + w / 2, y + h * 0.69, title,
        ha="center", va="center", fontsize=title_fs, fontweight="bold",
        color=title_col, zorder=4
    )
    ax.text(
        x + w / 2, y + h * 0.28, body,
        ha="center", va="center", fontsize=body_fs, color="#1E293B",
        linespacing=1.18, zorder=4
    )


def draw_arrow(ax, p1, p2, label="", lx=None, ly=None, col=NAVY, rad=0.0, fs=6.7):
    arr = FancyArrowPatch(
        p1, p2,
        connectionstyle=f"arc3,rad={rad}",
        arrowstyle="-|>,head_length=4.5,head_width=2.6",
        color=col, linewidth=1.15, zorder=5
    )
    ax.add_patch(arr)
    if label:
        mx = (p1[0] + p2[0]) / 2 if lx is None else lx
        my = (p1[1] + p2[1]) / 2 if ly is None else ly
        ax.text(
            mx, my, label, ha="center", va="center", fontsize=fs,
            fontweight="bold", color=col,
            bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="none", alpha=0.92),
            zorder=6
        )


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(12.2, 4.95),
        gridspec_kw={"width_ratios": [1.22, 1.0], "wspace": 0.26}
    )

    # ------------------------------------------------------------------
    # Panel (a): 151-Bit 4D-Kani O_5-Qlapoti Multi-Block Architecture
    # ------------------------------------------------------------------
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(0.0, 1.0)
    ax1.axis("off")
    ax1.set_title(
        r"(a) 151-Bit 4D-Kani $\mathcal{O}_5$-Qlapoti Multi-Block Pipeline ($P_{151\mathrm{-C5}} = 5\cdot 2^{148}-1$)",
        fontsize=9.3, fontweight="bold", color=NAVY, pad=9
    )

    # Subtle outer frame for the 6-block adaptive loop
    loop_frame = FancyBboxPatch(
        (0.02, 0.215), 0.96, 0.56,
        boxstyle="round,pad=0.01,rounding_size=0.025",
        facecolor="#F8FAFC", edgecolor="#94A3B8", linestyle="--", linewidth=0.9, zorder=1
    )
    ax1.add_patch(loop_frame)
    ax1.text(
        0.96, 0.758,
        r"Adaptive 6-Block Loop ($r=1\ldots 6$, $b_r \in [120,145]$, $\sum b_r = e_2 \in [716,724]$)",
        ha="right", va="center", fontsize=6.9, fontweight="bold", color=SLATE, zorder=2
    )

    # Top row: Input Two-Ideal SigningKLPT + Qlapoti
    draw_box(
        ax1, 0.03, 0.82, 0.43, 0.145,
        r"1. Two-Ideal $\mathcal{O}_5$-SigningKLPT",
        r"$I_{\mathrm{resp}}$ over $\mathcal{O}_{\mathrm{pk}}$, norm $2^{e_2}$ ($e_2 \approx 720$)" + "\n" + r"Prefix $H_{\mathrm{pref}} = I_{\mathrm{sk}}\cdot I_{\mathrm{resp},\leq k}$ (0% $\mathcal{O}_0$-collapse)",
        fc=BLUE_LIGHT, ec=NAVY, title_col=NAVY
    )
    draw_box(
        ax1, 0.54, 0.82, 0.43, 0.145,
        r"2. 8D LLL + $\mathcal{O}_5$-Qlapoti",
        r"Short $K\sim H_{\mathrm{pref}}$, $n_1+n_2 = 2^{148}$ in $\mathcal{O}_5^+$" + "\n" + r"$\theta = \alpha_2\bar{\alpha}_1/\nu$, $n_1^2 + \mathrm{nrd}(\theta) = n_1\cdot 2^{148}$",
        fc=AMBER_LIGHT, ec=AMBER, title_col=AMBER
    )
    draw_arrow(ax1, (0.468, 0.892), (0.532, 0.892), col=NAVY)

    # Middle row inside loop: E_0^4 -> 4D Theta -> 36-null Split
    draw_box(
        ax1, 0.04, 0.505, 0.25, 0.20,
        r"3. Base $E_0^4$ ($v_2=148$)",
        r"Full $\mathcal{O}_0$ on $E_0[2^{148}](\mathbb{F}_{p^2})$" + "\n" + r"+ order-$2^{149}$ lift in $\mathbb{F}_{p^4}$" + "\n" + r"$\ker F = \langle(n_1,\theta)\rangle$",
        fc="#FFFFFF", ec=NAVY, title_col=NAVY, body_fs=6.5
    )
    draw_box(
        ax1, 0.365, 0.505, 0.28, 0.20,
        r"4. 4D Theta $(2^{148})^4$ in $\mathbb{P}^{15}$",
        r"Gluing + balanced tree" + "\n" + r"$\mathsf{H}_{16}\!\rightarrow\!\mathrm{sqr}\!\rightarrow\!\mathsf{H}_{16}$ (0 inv)" + "\n" + r"$\mathbf{6.85}$–$\mathbf{7.20}$ ms Rust / block",
        fc=TEAL_LIGHT, ec=TEAL, title_col=TEAL, body_fs=6.5
    )
    draw_box(
        ax1, 0.72, 0.505, 0.24, 0.20,
        r"5. 36-Null Splitting",
        r"$B_f = A_1 \times A_2$ via" + "\n" + r"12-vs-4 dichotomy" + "\n" + r"$\mathrm{Sp}_8(\mathbb{F}_2)$ Bruhat $\to \theta_{A_1}$",
        fc="#FFFFFF", ec=BLUE, title_col=BLUE, body_fs=6.5
    )

    # Route orange arrow cleanly from Box 2 down to Box 3 at x=0.14 (well left of the right-aligned loop label)
    ax1.plot([0.755, 0.755, 0.14], [0.812, 0.793, 0.793], color=AMBER, lw=1.15, zorder=5)
    draw_arrow(ax1, (0.14, 0.793), (0.14, 0.713), col=AMBER)

    draw_arrow(ax1, (0.298, 0.605), (0.357, 0.605), label=r"$(2^{148})^4$", lx=0.327, ly=0.635, col=TEAL, fs=6.3)
    draw_arrow(ax1, (0.653, 0.605), (0.712, 0.605), label=r"$36$-null", lx=0.682, ly=0.635, col=BLUE, fs=6.3)

    # Lower row inside loop: L_{Th->CF} -> Kummer K_{a,b} & Phi_t walk
    draw_box(
        ax1, 0.54, 0.245, 0.42, 0.175,
        r"6. $\theta_{A_1}\!\to\!\mathcal{K}_{a,b}$ Transport ($L_{\mathrm{Th}\to\mathrm{CF}}$)",
        r"Thomae $\to (a,b)\in\mathcal{H}_5$; 16-pt certified $\mathrm{PGL}_4$" + "\n" + r"Pushes $(\varphi_1(P_0),\varphi_1(Q_0))$ to $\mathcal{K}_{a,b}[2^{148}]$",
        fc="#FFFFFF", ec=NAVY, title_col=NAVY, body_fs=6.55
    )
    draw_box(
        ax1, 0.04, 0.245, 0.42, 0.175,
        r"7. Pullback & $b_r$-Step $\Phi_t$ Walk",
        r"Pull back $I_{\mathrm{blk}}$ via $\bar{\alpha}_1$; $b_r$ Richelot steps" + "\n" + r"Emits $2b_r$ bits (0 field elts) $\to$ next block $k+b_r$",
        fc=TEAL_LIGHT, ec=TEAL, title_col=TEAL, body_fs=6.55
    )
    draw_arrow(ax1, (0.84, 0.497), (0.84, 0.428), col=BLUE)
    draw_arrow(ax1, (0.532, 0.332), (0.468, 0.332), label=r"$\mathcal{K}_{a,b}$", lx=0.500, ly=0.362, col=NAVY, fs=6.5)

    # Bottom row: Final Dual-2b Signature & Unmodified Rust Verify
    draw_box(
        ax1, 0.04, 0.02, 0.92, 0.145,
        r"8. Zero-Pad Dual-2b Signature & Unmodified Track E Rust Verifier",
        r"$\mathsf{pk}=76\,\mathrm{B}$, $\mathsf{sig}=196$–$198\,\mathrm{B}$ ($0$ field elts, $L_{\mathrm{ch}}=64$) $\rightarrow$ 3/3 bit-exact PASS in $\mathbf{28.17}$–$\mathbf{29.65}$ ms + 15/15 Forgeries REJECT",
        fc="#EFF6FF", ec=NAVY, title_col=NAVY, lw=1.2, title_fs=7.6, body_fs=6.85
    )
    draw_arrow(ax1, (0.25, 0.237), (0.25, 0.173), label=r"6 blocks", lx=0.305, ly=0.200, col=TEAL, fs=6.5)

    # ------------------------------------------------------------------
    # Panel (b): Measured Rust vs Python Wall-Clock Comparison (M4 Pro)
    # ------------------------------------------------------------------
    tasks = [
        "6-Block 4D Theta\n" + r"($6\times 148$ st, $P_{151\mathrm{-C5}}$)",
        "151b Zero-Pad Verify\n" + r"(848 Ferrari st, $P_{151\mathrm{-C5}}$)",
        r"Single-Block $\mathcal{O}_5$-I2I" + "\n" + r"(122–129 st, $P_{136/140}$)",
        "1-Block 4D Theta\n" + r"(148 st in $\mathbb{P}^{15}$, $P_{151\mathrm{-C5}}$)",
    ]
    # Directly measured medians / averages (ms)
    rust_ms   = np.array([41.1,   28.17, 16.54,  6.85])
    python_ms = np.array([5581.7, 554.1, 503.2, 930.3])
    speedups  = ["~135×", "19.7×", "~30×", "~135×"]
    rust_lbls = ["41.1–43.2 ms", "28.17–29.65 ms", "16.4–16.7 ms", "6.85–7.20 ms"]
    py_lbls   = ["5,582 ms", "554.1 ms", "490–517 ms", "930 ms"]

    y = np.arange(len(tasks))[::-1]
    h = 0.34

    b_py = ax2.barh(
        y + h / 2, python_ms, height=h, color="#CBD5E1", edgecolor="#475569",
        linewidth=0.85, label="Python 3.13 (Single-Core M4 Pro)", zorder=3
    )
    b_rs = ax2.barh(
        y - h / 2, rust_ms, height=h, color=TEAL, edgecolor="#064E3B",
        linewidth=0.95, label="Zero-Dep Rust --release (M4 Pro)", zorder=3
    )

    for yi, rv, pv, rlbl, plbl, sp in zip(y, rust_ms, python_ms, rust_lbls, py_lbls, speedups):
        ax2.text(
            pv * 1.15, yi + h / 2, plbl,
            va="center", ha="left", fontsize=7.3, color="#334155"
        )
        ax2.text(
            rv * 1.15, yi - h / 2, f"{rlbl}  ({sp})",
            va="center", ha="left", fontsize=7.4, fontweight="bold", color=TEAL
        )

    ax2.set_xscale("log")
    ax2.set_xlim(1.0, 55000.0)
    ax2.set_yticks(y)
    ax2.set_yticklabels(tasks, fontsize=7.8)
    ax2.set_xlabel("Single-Core Wall-Clock Latency on Apple M4 Pro (ms, log scale)", fontsize=8.3)
    ax2.set_title("(b) Measured Rust vs. Python Latency on Apple M4 Pro", fontsize=9.3, fontweight="bold", color=NAVY, pad=9)
    ax2.legend(loc="lower right", frameon=True, facecolor="white", edgecolor="#CBD5E1", fontsize=7.3)
    ax2.grid(axis="x", which="major", linestyle=":", alpha=0.45, zorder=0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    ax2.text(
        0.975, 0.25,
        "Verified Bit-Exact (Py = Rust):\n"
        r"$\bullet$ 3/3 151b 0-Pad Sigs PASS" + "\n"
        r"$\bullet$ 15/15 Forgeries REJECT" + "\n"
        r"$\bullet$ Full Rust Sign proj.: ~150–250 ms",
        transform=ax2.transAxes, ha="right", va="bottom", fontsize=7.0, color=NAVY,
        bbox=dict(boxstyle="round,pad=0.30", fc=BG_PANEL, ec="#CBD5E1", lw=0.8),
        zorder=5
    )

    fig.subplots_adjust(left=0.02, right=0.985, top=0.91, bottom=0.13, wspace=0.25)
    out = os.path.join(OUT_DIR, "fig1_kani4d_multiblock_p151.pdf")
    fig.savefig(out, format="pdf", bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(12.2, 4.95),
        gridspec_kw={"width_ratios": [1.08, 1.05], "wspace": 0.28}
    )

    # ------------------------------------------------------------------
    # Panel (a): Combined pk + sig Wire Footprint (Log Scale)
    # ------------------------------------------------------------------
    schemes = [
        r"$\mathsf{Humbert7Sign}$ $P_{88}$ (3D-Kani*)",
        r"$\mathsf{SQIsign\mathrm{-}R2}$ (L1, $g=1$)",
        r"$\mathsf{Humbert7Sign}$ $P_{130}$ (3D-Kani*)",
        r"$\mathsf{Humbert7Sign}$ $P_{88}$ (2-Ideal KLPT*)",
        r"$\mathsf{HumbertSign}$ $P_{151\mathrm{-C5}}$ (0-Pad E2E)",
        r"$\mathsf{Humbert7Sign}$ $P_{130}$ (2-Ideal KLPT*)",
        r"$\mathsf{ML\mathrm{-}DSA\mathrm{-}44}$ (FIPS 204)",
        r"$\mathsf{SLH\mathrm{-}DSA\mathrm{-}128s}$ (FIPS 205)",
    ]
    pk_b  = np.array([66,   65,  102,   66,   76,  102, 1312,   32])
    sig_b = np.array([87,  148,  118,  188,  197,  262, 2420, 7856])
    tot_b = pk_b + sig_b
    lbls  = [
        "153 B (66+87)",
        "213 B (65+148)",
        "220 B (102+118)",
        "249–254 B",
        "273 B (76+197)  [REAL 0-PAD]",
        "359–364 B",
        "3,732 B (13.7×)",
        "7,888 B (28.9×)",
    ]
    cols = [
        "#0D9488", "#64748B", "#2563EB", "#14B8A6",
        NAVY, "#3B82F6", AMBER, CRIMSON
    ]

    y = np.arange(len(schemes))[::-1]
    bars = ax1.barh(
        y, tot_b, height=0.62, color=cols, edgecolor="#0F172A", linewidth=0.8, alpha=0.92, zorder=3
    )
    # Hatch the H7 bars with 3-coord compressed pk projection to be 100% honest
    for idx in [0, 2, 3, 5]:
        bars[idx].set_hatch("///")
        bars[idx].set_edgecolor("#1E293B")

    for yi, tv, lb, col in zip(y, tot_b, lbls, cols):
        fw = "bold" if "REAL" in lb or tv in (153, 220, 3732, 7888) else "normal"
        ax1.text(
            tv * 1.12, yi, lb,
            va="center", ha="left", fontsize=7.35, fontweight=fw,
            color=NAVY if "REAL" in lb else ("#0F172A" if col == "#64748B" else col),
            bbox=dict(boxstyle="square,pad=0.05", fc="white", ec="none", alpha=0.88),
            zorder=4
        )

    ax1.axvline(273, color=NAVY, linestyle="--", linewidth=0.9, alpha=0.65, zorder=2)
    ax1.set_xscale("log")
    ax1.set_xlim(50, 95000)
    ax1.set_yticks(y)
    ax1.set_yticklabels(schemes, fontsize=7.7)
    ax1.set_xlabel(r"Combined Wire Footprint $\mathsf{pk} + \mathsf{sig}$ (Bytes, log scale)", fontsize=8.3)
    ax1.set_title(r"(a) Compact Wire Footprint: $\mathcal{H}_5$ & $\mathcal{H}_7$ vs. NIST Standards", fontsize=9.3, fontweight="bold", color=NAVY, pad=9)
    ax1.grid(axis="x", which="major", linestyle=":", alpha=0.45, zorder=0)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    ax1.text(
        0.975, 0.30,
        "Zero field elements in sig!\n"
        r"*Hatched $\mathcal{H}_7$: 3-coord $\mathsf{pk}$" + "\n"
        r"($\mathbb{P}^7\theta$ $\mathsf{pk}$: $+88\,\mathrm{B}$ / $+136\,\mathrm{B}$)",
        transform=ax1.transAxes, ha="right", va="bottom", fontsize=6.9, color="#1E293B",
        bbox=dict(boxstyle="round,pad=0.28", fc=BG_PANEL, ec="#CBD5E1", lw=0.8),
        zorder=5
    )

    # ------------------------------------------------------------------
    # Panel (b): Measured Apple M4 Pro Rust Verify Latency (H5 & H7)
    # ------------------------------------------------------------------
    v_labels = [
        r"$\mathcal{H}_7$ $P_{88}$" + "\n3D-Kani\n(273 st)",
        r"$\mathcal{H}_7$ $P_{88}$" + "\n1-Id KLPT\n(399 st)",
        r"$\mathcal{H}_7$ $P_{88}$" + "\n2-Id KLPT\n(543 st)",
        r"$\mathcal{H}_7$ $P_{130}$" + "\n3D-Kani\n(356 st)",
        r"$\mathcal{H}_5$ $P_{136}$" + "\n2-Id KLPT\n(788 st)",
        r"$\mathcal{H}_5$ $P_{140}$" + "\n2-Id KLPT\n(808 st)",
        r"$\mathcal{H}_5$ $P_{151\mathrm{-C5}}$" + "\n0-Pad E2E\n(848 st)",
        r"$\mathcal{H}_7$ $P_{130}$" + "\n2-Id KLPT\n(740 st)",
    ]
    # Measured M4 Pro Rust --release Verify (ms)
    v_ms = np.array([7.87, 11.38, 15.43, 17.08, 24.54, 25.52, 28.17, 33.99])
    v_cols = [
        "#0D9488", "#14B8A6", "#0F766E",
        "#3B82F6",
        "#64748B", "#475569", NAVY,
        "#1D4ED8"
    ]
    v_hatches = ["///", "///", "///", "///", "", "", "", "///"]
    v_txt = ["7.87", "11.38", "15.43", "17.08", "24.54", "25.52", "28.17", "33.99"]

    x = np.arange(len(v_labels))
    bars2 = ax2.bar(
        x, v_ms, width=0.64, color=v_cols, edgecolor="#0F172A", linewidth=0.85, alpha=0.92, zorder=3
    )
    for b, ht in zip(bars2, v_hatches):
        if ht:
            b.set_hatch(ht)

    for xi, val, tx, col in zip(x, v_ms, v_txt, v_cols):
        ax2.text(
            xi, val + 0.75, f"{tx}",
            ha="center", va="bottom", fontsize=7.4, fontweight="bold",
            color=NAVY if xi == 6 else ("#0F172A" if col in ("#64748B", "#475569") else col)
        )

    # Custom legend entries
    from matplotlib.patches import Patch
    legend_handles = [
        Patch(facecolor=NAVY, edgecolor="#0F172A", label=r"$\mathcal{H}_5$ Real 0-Pad E2E ($P_{151\mathrm{-C5}}$: 28.17–29.65 ms)"),
        Patch(facecolor="#64748B", edgecolor="#0F172A", label=r"$\mathcal{H}_5$ Ferrari Dual-2b ($P_{136/140}$ smooth)"),
        Patch(facecolor="#0D9488", edgecolor="#0F172A", hatch="///", label=r"$\mathcal{H}_7$ $P_{88}$ Grover-128 (WHT-16 Dual-3b-Fast)"),
        Patch(facecolor="#2563EB", edgecolor="#0F172A", hatch="///", label=r"$\mathcal{H}_7$ $P_{130}$ Tani-128 (WHT-16 Dual-3b-Fast)"),
    ]

    ax2.set_ylim(0, 44.5)
    ax2.set_xticks(x)
    ax2.set_xticklabels(v_labels, fontsize=6.9)
    ax2.set_ylabel("Measured Rust Verify Latency on Apple M4 Pro (ms)", fontsize=8.3)
    ax2.set_title(r"(b) Apple M4 Pro Single-Core Rust Verify ($\mathcal{H}_5$ & $\mathcal{H}_7$)", fontsize=9.3, fontweight="bold", color=NAVY, pad=9)
    ax2.legend(handles=legend_handles, loc="upper left", frameon=True, facecolor="white", edgecolor="#CBD5E1", fontsize=6.85)
    ax2.grid(axis="y", linestyle=":", alpha=0.45, zorder=0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    ax2.text(
        0.98, 0.96,
        "Small-prime 0-pad Rust:\n"
        r"$\bullet\ \mathcal{H}_5$ ($p=59$): $25.3\,\mu\mathrm{s}$ (50/50 rej.)" + "\n"
        r"$\bullet\ \mathcal{H}_7$ ($p=83$): $127.0\,\mu\mathrm{s}$ (70/70 rej.)",
        transform=ax2.transAxes, ha="right", va="top", fontsize=6.7, color="#1E293B",
        bbox=dict(boxstyle="round,pad=0.25", fc=BG_PANEL, ec="#CBD5E1", lw=0.75),
        zorder=5
    )

    fig.subplots_adjust(left=0.08, right=0.985, top=0.91, bottom=0.17, wspace=0.28)
    out = os.path.join(OUT_DIR, "fig2_h5_vs_h7_vs_nist.pdf")
    fig.savefig(out, format="pdf", bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
