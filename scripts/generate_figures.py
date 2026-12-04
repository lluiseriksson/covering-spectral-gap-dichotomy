#!/usr/bin/env python3
"""
Generate 3 publication-quality 300-DPI figures for covering-spectral-gap-dichotomy.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9.5,
    "axes.titlesize": 11,
    "axes.titleweight": "bold",
    "axes.labelsize": 10,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "legend.fontsize": 8.5,
    "figure.dpi": 300,
})


def make_fig1() -> None:
    """Figure 1: O(1/k^2) Sawtooth Collapse vs Exact Cycle Gaps & Tree Rigidity."""
    c08 = json.loads((CERT_DIR / "C08_sawtooth_collapse_theorem.json").read_text(encoding="utf-8"))
    recs = c08["records"]
    ks = np.array([r["sheets_k"] for r in recs], dtype=float)
    saw_ub = np.array([float(Fraction(r["rayleigh_upper_bound"])) for r in recs])
    # Exact lambda_1 of cyclic cover of C_3 (k-fold -> C_{3k}) vs sawtooth bound on C_3
    c3_exact = 2.0 * (1.0 - np.cos(2.0 * np.pi / (3.0 * ks)))
    c3_saw = 48.0 / (3.0 * (ks ** 2 + 8.0))
    diam_lb_k4 = 1.0 / (4.0 * ks * (ks // 2 + 1))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), gridspec_kw={"width_ratios": [1.15, 1.0]})
    fig.subplots_adjust(wspace=0.28, left=0.075, right=0.97, top=0.85, bottom=0.15)

    # Panel A: Log-log decay of sawtooth upper bound vs exact cycle gap vs diameter lower bound
    ax1.loglog(ks, saw_ub, "o-", color="#d73027", lw=1.8, ms=5, label="Sawtooth bound on $K_4^{(k)}$: $48/(4(k^2+8))$")
    ax1.loglog(ks, c3_saw, "s--", color="#fc8d59", lw=1.5, ms=4.5, label="Sawtooth bound on $C_{3k}$: $48/(3(k^2+8))$")
    ax1.loglog(ks, c3_exact, "^-", color="#4575b4", lw=1.8, ms=5, label="Exact cycle gap $\\lambda_1(C_{3k})=2(1-\\cos\\frac{2\\pi}{3k})$")
    ax1.loglog(ks, diam_lb_k4, "d:", color="#1b7837", lw=1.5, ms=4.5, label="Diameter positivity bound $1/(|\\hat V|\\hat D)>0$")
    ax1.axhline(0.5858, color="#555555", linestyle="-.", lw=1.2, label="Tree $P_4$ ($b_1=0$): constant $\\lambda_1(P_4)=2-\\sqrt{2}$")

    ax1.set_xlabel("Covering Sheet Count $k = 4q$")
    ax1.set_ylabel("Spectral Gap / Rayleigh Quotient")
    ax1.set_title("(A) $\\Theta(k^{-2})$ Collapse ($b_1\\geq 1$) vs. Tree Rigidity ($b_1=0$)")
    ax1.grid(True, which="both", linestyle=":", alpha=0.45)
    ax1.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.92, fontsize=7.8)

    # Panel B: First-Betti-Number Dichotomy on All 6 Connected Graphs (n=4)
    c10 = json.loads((CERT_DIR / "C10_betti_positive_collapse_census.json").read_text(encoding="utf-8"))
    names = ["$P_4$", "$K_{1,3}$", "$C_4$", "Paw", "Diamond", "$K_4$"]
    b1s = [r["b1"] for r in c10["census"]]
    cols = ["#1b7837" if b == 0 else "#d73027" for b in b1s]
    x = np.arange(len(names))
    ax2.bar(x, [b + 0.15 for b in b1s], color=cols, edgecolor="#222", lw=0.8, zorder=3)
    for i, b in enumerate(b1s):
        tag = "$b_1=0$\n(Rigid)" if b == 0 else f"$b_1={b}$\n($\\to 0$)"
        ax2.text(i, b + 0.25, tag, ha="center", va="bottom", fontsize=8.2, fontweight="bold",
                 color="#1b7837" if b == 0 else "#b2182b")
    ax2.set_xticks(x)
    ax2.set_xticklabels(names)
    ax2.set_ylim(0, 4.1)
    ax2.set_yticks([0, 1, 2, 3])
    ax2.set_ylabel("First Betti Number $b_1(G) = |E| - |V| + 1$")
    ax2.set_xlabel("Connected Graphs on $n=4$ Vertices")
    ax2.set_title("(B) Topological Dichotomy: $b_1(G)=0 \\Leftrightarrow \\inf \\lambda_1 > 0$")
    ax2.grid(axis="y", linestyle=":", alpha=0.5, zorder=0)

    fig.suptitle("Finite-Cover Spectral Gap Collapse and the First-Betti-Number Dichotomy", fontsize=12.2, fontweight="bold", y=0.96)
    fig.savefig(FIG_DIR / "fig1_betti_sawtooth_dichotomy.png", dpi=300)
    plt.close(fig)


def make_fig2() -> None:
    """Figure 2: Bilu-Linial Exhaustive 64-Signing Census of K_4 & Optimal Q_3 2-Lift."""
    c04 = json.loads((CERT_DIR / "C04_exhaustive_K4_64_signings_census.json").read_text(encoding="utf-8"))
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), gridspec_kw={"width_ratios": [1.05, 1.05]})
    fig.subplots_adjust(wspace=0.28, left=0.075, right=0.97, top=0.85, bottom=0.15)

    # Panel A: Spectral classes of all 64 signings of K_4
    labels = ["Balanced\n($2K_4$, 0 frust. $\\triangle$)", "1-Edge Frustrated\n(2 frust. $\\triangle$)", "Optimal All-Minus\n($Q_3$, 4 frust. $\\triangle$)"]
    counts = [8, 48, 8]
    lam0_vals = [0.0, 3.0 - np.sqrt(5.0), 2.0]
    x = np.arange(3)
    w = 0.36

    ax1_r = ax1.twinx()
    b1 = ax1.bar(x - w / 2, counts, width=w, color="#4575b4", edgecolor="#222", lw=0.8, label="Number of signings (of 64)", zorder=3)
    b2 = ax1_r.bar(x + w / 2, lam0_vals, width=w, color="#d73027", edgecolor="#222", lw=0.8, label="Signed gap $\\lambda_0(L_{K_4}^{(s)})$", zorder=3)

    for i, (cnt, lv) in enumerate(zip(counts, lam0_vals)):
        ax1.text(x[i] - w / 2, cnt + 1.2, str(cnt), ha="center", va="bottom", fontsize=8.8, fontweight="bold", color="#2c5282")
        ltxt = "0" if i == 0 else ("$3-\\sqrt{5}$\n$\\approx 0.764$" if i == 1 else "2 (opt)")
        ax1_r.text(x[i] + w / 2, lv + 0.08, ltxt, ha="center", va="bottom", fontsize=8.3, fontweight="bold", color="#b2182b")

    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=8.5)
    ax1.set_ylim(0, 60)
    ax1_r.set_ylim(0, 2.75)
    ax1.set_ylabel("Signing Count (Total = 64)", color="#2c5282")
    ax1_r.set_ylabel("Signed Laplacian Bottom $\\lambda_0(L_{K_4}^{(s)})$", color="#b2182b")
    ax1.set_title("(A) Exhaustive Bilu–Linial Census of $K_4$ ($2^6=64$ Signings)")
    ax1.grid(axis="y", linestyle=":", alpha=0.45, zorder=0)
    h1, l1 = ax1.get_legend_handles_labels()
    h2, l2 = ax1_r.get_legend_handles_labels()
    ax1.legend(h1 + h2, l1 + l2, loc="upper right", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.0)

    # Panel B: Spectrum splitting diagram for K_4 -> Q_3 (even vs odd subspaces) and S_3 cover
    y_pos = [2.0, 1.0, 0.0]
    spec_k4 = [0, 4, 4, 4]
    spec_s = [2, 2, 2, 6]
    spec_q3 = [0, 2, 2, 2, 4, 4, 4, 6]

    ax2.scatter([0, 4], [2.0, 2.0], s=[70, 180], color="#4575b4", edgecolor="#111", zorder=4, label="Even (Base $L_{K_4}$): $\\{0^1, 4^3\\}$")
    ax2.scatter([2, 6], [1.0, 1.0], s=[180, 70], color="#d73027", edgecolor="#111", zorder=4, label="Odd (Signed $L_{K_4}^{(-1)}$): $\\{2^3, 6^1\\}$")
    ax2.scatter([0, 2, 4, 6], [0.0, 0.0, 0.0, 0.0], s=[70, 180, 180, 70], color="#1b7837", edgecolor="#111", zorder=4, label="2-Lift $L_{Q_3}$: $\\{0^1, 2^3, 4^3, 6^1\\}$")

    for ev, mult in [(0, 1), (4, 3)]:
        ax2.text(ev, 2.18, f"$\\lambda={ev}$ ($\\times {mult}$)", ha="center", va="bottom", fontsize=8.2, color="#2c5282", fontweight="bold")
    for ev, mult in [(2, 3), (6, 1)]:
        ax2.text(ev, 1.18, f"$\\lambda={ev}$ ($\\times {mult}$)", ha="center", va="bottom", fontsize=8.2, color="#b2182b", fontweight="bold")
    for ev, mult in [(0, 1), (2, 3), (4, 3), (6, 1)]:
        ax2.text(ev, 0.18, f"${ev}$ ($\\times {mult}$)", ha="center", va="bottom", fontsize=8.2, color="#1b7837", fontweight="bold")

    ax2.set_yticks([0.0, 1.0, 2.0])
    ax2.set_yticklabels(["$L_{Q_3}$", "$L_{K_4}^{(-1)}$", "$L_{K_4}$"])
    ax2.set_xlim(-0.7, 6.8)
    ax2.set_ylim(-0.45, 3.45)
    ax2.set_xlabel("Laplacian Eigenvalue $\\lambda$")
    ax2.set_title("(B) Exact Bilu–Linial Splitting $\\sigma(L_{Q_3})=\\sigma(L_{K_4})\\sqcup\\sigma(L_{K_4}^{(-1)})$")
    ax2.grid(axis="x", linestyle=":", alpha=0.5)
    ax2.legend(loc="upper center", bbox_to_anchor=(0.5, 0.99), frameon=True, facecolor="white", framealpha=0.95, fontsize=7.8)

    fig.suptitle("Bilu–Linial 2-Lift Spectral Decomposition and Optimal Ramanujan Signing of $K_4$", fontsize=12.0, fontweight="bold", y=0.96)
    fig.savefig(FIG_DIR / "fig2_bilu_linial_K4_census.png", dpi=300)
    plt.close(fig)


def make_fig3() -> None:
    """Figure 3: Infinite Covering Dichotomy (Kesten-McKay Non-Amenable Trees vs Amenable Z)."""
    c13 = json.loads((CERT_DIR / "C13_kesten_mckay_infinite_trees.json").read_text(encoding="utf-8"))
    c14 = json.loads((CERT_DIR / "C14_amenable_Z_infinite_cover_collapse.json").read_text(encoding="utf-8"))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), gridspec_kw={"width_ratios": [1.1, 1.0]})
    fig.subplots_adjust(wspace=0.28, left=0.075, right=0.97, top=0.85, bottom=0.15)

    # Panel A: Kesten-McKay bottom of spectrum lambda_0(T_d) = d - 2*sqrt(d-1) vs certified exact-Q LB
    ds = np.array([r["degree_d"] for r in c13["trees"]])
    exact_km = ds - 2.0 * np.sqrt(ds - 1.0)
    cert_lb = np.array([float(Fraction(r["lambda0_certified_lb"])) for r in c13["trees"]])

    ax1.plot(ds, exact_km, "o-", color="#1b7837", lw=2.0, ms=6, label="Exact Kesten–McKay $\\lambda_0(T_d)=d-2\\sqrt{d-1}$")
    ax1.plot(ds, cert_lb, "s--", color="#4575b4", lw=1.4, ms=4.5, label="Certified exact-$\\mathbb{Q}$ lower bound")
    ax1.scatter([2], [0], s=110, color="#d73027", zorder=5, label="Amenable $d=2$ ($\\mathbb{Z}$): $\\lambda_0(\\mathbb{Z})=0$")
    ax1.annotate("Amenable collapse\n$d=2$: $\\Delta=(d-2)^2=0$", xy=(2, 0.08), xytext=(2.4, 1.55),
                 arrowprops=dict(arrowstyle="->", color="#d73027", lw=1.2),
                 fontsize=8.3, fontweight="bold", color="#d73027",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#fff5f5", ec="#d73027", lw=0.8))

    ax1.set_xticks(ds)
    ax1.set_ylim(-0.2, 4.6)
    ax1.set_xlabel("Tree Degree $d$ (Universal Cover of $d$-Regular Base)")
    ax1.set_ylabel("Bottom of Spectrum $\\lambda_0(T_d)$")
    ax1.set_title("(A) Non-Amenable Tree Gap ($d\\geq 3$) vs. Amenable $\\mathbb{Z}$ ($d=2$)")
    ax1.grid(True, linestyle=":", alpha=0.5)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.0)

    # Panel B: Amenable Z-cover tent-function Rayleigh decay 6/(2R^2+1)
    Rs = np.array([r["radius_R"] for r in c14["records"]], dtype=float)
    rays = np.array([float(Fraction(r["rayleigh_Z"])) for r in c14["records"]])
    R_dense = np.linspace(1.0, 20.0, 200)
    ax2.semilogy(R_dense, 6.0 / (2.0 * R_dense ** 2 + 1.0), "-", color="#d73027", lw=1.6, label="Exact law $R_{\\mathbb{Z}}(f_R)=6/(2R^2+1)$")
    ax2.semilogy(Rs, rays, "o", color="#b2182b", ms=6.5, zorder=4, label="Exact-$\\mathbb{Q}$ certified witnesses ($R\\in\\{1..20\\}$)")
    ax2.axhline(3.0 - 2.0 * np.sqrt(2.0), color="#1b7837", linestyle="--", lw=1.4, label="Non-amenable $T_3$ floor: $\\lambda_0(T_3)=3-2\\sqrt{2}\\approx 0.172$")

    ax2.set_xlabel("Compact Support Radius $R$ on Infinite Cover $\\mathbb{Z}$")
    ax2.set_ylabel("Rayleigh Quotient (log scale)")
    ax2.set_title("(B) Amenable $\\mathbb{Z}$-Cover Tent Collapse vs. $T_3$ Floor")
    ax2.grid(True, which="both", linestyle=":", alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.0)

    fig.suptitle("Infinite Covering Dichotomy: Non-Amenable Expansion vs. Amenable Collapse", fontsize=12.0, fontweight="bold", y=0.96)
    fig.savefig(FIG_DIR / "fig3_infinite_cover_kesten_mckay.png", dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("FIGURES2_GENERATED_OK")
