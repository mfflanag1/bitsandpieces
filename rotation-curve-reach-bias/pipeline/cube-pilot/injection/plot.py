"""Plot recovered rises in survey-noise simulations of the DDO 168 field."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import pandas as pd


ROOT = Path(__file__).resolve().parent
METHODS = {"centroid": ("Centroid", "#176884"), "3DBarolo": ("3DBarolo", "#A44827")}


def main():
    data = pd.read_csv(ROOT/"trials.csv").query("seed >= 0 and supported")
    fig, panels = plt.subplots(1, 2, figsize=(10, 4.8), sharey=True, sharex=True)
    for ax, (geometry, title) in zip(panels, [("circular", "Circular rotation"),
                                             ("asymmetric", "Asymmetric halves")]):
        ax.axvline(50, linestyle=(0, (3, 3)), color="#383838", lw=1, zorder=0)
        for row, truth in enumerate([.55, .45]):
            for method, offset in zip(METHODS, [.12, -.12]):
                sample = data.loc[(data.geometry == geometry) & (data.method == method) &
                                  (data.true_rise == truth), "rise"] * 100
                lo, mid, hi = sample.quantile([.16, .5, .84])
                y = row+offset
                color = METHODS[method][1]
                ax.plot([lo, hi], [y, y], color=color, lw=3, solid_capstyle="round")
                ax.scatter(mid, y, s=54, color=color, zorder=3)
            ax.scatter(truth*100, row, marker="D", s=35, facecolor="white",
                       edgecolor="#282828", linewidth=1.2, zorder=3)
        ax.set_title(title, loc="left", fontsize=13, weight="bold", pad=12)
        ax.set_ylim(-.46, 1.49)
        ax.set_yticks([0, 1], labels=["55% input", "45% input"])
        ax.set_xlabel("Recovered speed rise (%)", labelpad=7)
        ax.spines[["left", "top", "right"]].set_visible(False)
        ax.spines["bottom"].set_color("#9A9A9A")
        ax.tick_params(axis="both", length=0, pad=5)
        ax.set_axisbelow(True)
        ax.grid(axis="x", color="#DBDDDB", lw=.6)
    handles = [Line2D([], [], color=color, marker="o", lw=2, label=label)
               for label, color in METHODS.values()]
    handles.append(Line2D([], [], color="#282828", marker="D", markerfacecolor="white",
                          lw=0, label="Injected rise"))
    handles.append(Line2D([], [], color="#383838", linestyle=(0, (3, 3)), lw=1,
                          label="50% threshold"))
    fig.subplots_adjust(left=.105, right=.98, top=.69, bottom=.18, wspace=.2)
    fig.text(.037, .925, "Recovering DDO 168’s rotation-speed rise at 165″", weight="bold", fontsize=18)
    fig.text(.038, .855, "Dots show median fits. Bars span the 16th–84th percentiles across noise draws.",
             fontsize=11)
    fig.legend(handles=handles, loc="lower center", ncol=4, frameon=False, bbox_to_anchor=(.52, -.008))
    fig.savefig(ROOT/"recovery.png", dpi=180, facecolor="white")
    plt.close(fig)


if __name__ == "__main__":
    main()
