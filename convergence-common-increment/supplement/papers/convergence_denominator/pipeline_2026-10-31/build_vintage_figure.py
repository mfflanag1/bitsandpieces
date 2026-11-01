#!/usr/bin/env python3
"""One-figure summary of the matched-release result from already verified outputs.

Top row: conventional, denominator and residual slopes with 95% country-bootstrap intervals in the
fixed 60-country production core, by PWT release, for 1979-1999 and 1999-2019
(``vintage_attribution_output/fixed60_release_bootstrap.csv``).
Bottom row: the largest exact country contributions c_i to the residual-beta change between
releases in 1999-2019, with all other countries aggregated (``country_contributions.csv``).
"""

from __future__ import annotations

from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.ticker
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

HERE = Path(__file__).resolve().parent
OUT = HERE / "vintage_attribution_output"
BLUE, ORANGE, AQUA = "#2a78d6", "#eb6834", "#1baf7a"   # validated categorical slots 1-3 (light surface)
INK, MUTED, GRID = "#0b0b0b", "#52514e", "#e6e5e1"
VERSIONS = ["10.0", "10.01", "11.0"]
SERIES = [("actual_beta", "Conventional $\\hat\\beta$", BLUE, "o"),
          ("denominator_beta", "Denominator $\\hat\\beta^D$", ORANGE, "s"),
          ("residual_beta", "Residual $\\hat\\beta^R$", AQUA, "^")]


def main() -> None:
    boot = pd.read_csv(OUT / "fixed60_release_bootstrap.csv", dtype={"version": str})
    contrib = pd.read_csv(OUT / "country_contributions.csv")
    plt.rcParams.update({"font.size": 9, "axes.edgecolor": MUTED, "axes.labelcolor": INK, "xtick.color": INK,
                         "ytick.color": INK, "axes.titlesize": 10, "legend.fontsize": 8.5})
    fig, axes = plt.subplots(2, 2, figsize=(10, 6.6), gridspec_kw={"height_ratios": [1.15, 1]})

    for ax, window in zip(axes[0], ["1979-1999", "1999-2019"]):
        sub = boot[boot.window.eq(window)].set_index("version")
        x = np.arange(len(VERSIONS))
        for k, (col, label, color, marker) in enumerate(SERIES):
            offs = (k - 1) * 0.2
            lo, hi = sub.loc[VERSIONS, f"{col}_p025"], sub.loc[VERSIONS, f"{col}_p975"]
            pt = sub.loc[VERSIONS, col]
            ax.vlines(x + offs, lo, hi, color=color, linewidth=1.6)
            ax.plot(x + offs, pt, marker=marker, color=color, linestyle="none", markersize=6.5,
                    markeredgecolor="white", markeredgewidth=0.8, label=label, zorder=3)
        ax.axhline(0, color=MUTED, linewidth=0.8)
        ax.set_xticks(x, [f"PWT {v}" for v in VERSIONS])
        ax.set_title(f"Fixed 60 countries, production TFP, {window.replace('-', chr(8211))}")
        ax.grid(axis="y", color=GRID, linewidth=0.6); ax.set_axisbelow(True)
        for s in ["top", "right"]: ax.spines[s].set_visible(False)
        ax.set_ylim(-0.020, 0.012)
    axes[0][0].set_ylabel("Slope on log initial TFP (annual)")
    axes[0][0].legend(frameon=False, loc="lower left", ncol=1)

    for ax, pair, title in zip(axes[1], ["10.01 minus 10.0", "11.0 minus 10.01"],
                               ["PWT 10.0 → 10.01", "PWT 10.01 → 11.0"]):
        g = contrib[contrib.window.eq("1999-2019") & contrib.pair.eq(pair)].sort_values("abs_contribution", ascending=False)
        top = g.head(8)
        other = g.iloc[8:].contribution_residual_beta.sum()
        labels = list(top.country) + [f"Other {len(g) - 8} countries"]
        values = list(top.contribution_residual_beta) + [other]
        total = g.contribution_residual_beta.sum()
        y = np.arange(len(labels))[::-1]
        ax.barh(y, values, color=BLUE, height=0.62, edgecolor="white", linewidth=0.8)
        ax.axvline(0, color=MUTED, linewidth=0.8)
        ax.set_yticks(y, labels)
        ax.set_title(f"{title}: contributions to $\\Delta\\hat\\beta^R$ = {total:+.4f}", fontsize=9.5)
        ax.grid(axis="x", color=GRID, linewidth=0.6); ax.set_axisbelow(True)
        for s in ["top", "right"]: ax.spines[s].set_visible(False)
        for yy, v, c in zip(y[:2], values[:2], labels[:2]):
            ax.text(v + (0.00004 if v >= 0 else -0.00004), yy, f"{v:+.4f}", va="center",
                    ha="left" if v >= 0 else "right", fontsize=8, color=INK)
        ax.set_xlim(min(values) - 0.0006, max(values) + 0.0006)
        ax.xaxis.set_major_locator(matplotlib.ticker.MaxNLocator(5))
        ax.xaxis.set_major_formatter(matplotlib.ticker.FuncFormatter(lambda v, _: f"{v:+.4f}" if v else "0"))
        ax.set_xlabel("Exact contribution $c_i$ (annual slope units)")
    fig.tight_layout(h_pad=2.0)
    fig.savefig(HERE / "figure_vintage_summary.png", dpi=200)
    print("wrote", HERE / "figure_vintage_summary.png")


if __name__ == "__main__":
    main()
