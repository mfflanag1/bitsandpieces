"""Draw figure.png: (a) paired change in outer rise when curves are shortened;
(b) recovered rise for a known 45% DDO 168 injection at the 30-arcsec apparent beam;
(c) 3DBarolo inner-speed error vs rotation of DDO 168's map in the disk plane.

Run after pipeline/galaxies/pilot.py and pipeline/galaxies/apertif/check.py have
regenerated their per-galaxy tables (those tables are not shipped; see README).
"""
import csv
import json
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
P = HERE / "pipeline"
sys.path.insert(0, str(P / "cube-pilot/followup/config-scan"))
from plot_orientation import draw as draw_orientation
INK, MUTED, GRID = "#0b0b0b", "#52514e", "#d9d8d4"
BLUE, ORANGE, AQUA = "#2a78d6", "#eb6834", "#1baf7a"


def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def strip(ax, y, values, color, rng):
    jitter = rng.uniform(-0.13, 0.13, len(values))
    ax.scatter(values, y + jitter, s=12, color=color, alpha=0.55, linewidths=0, zorder=2)


rng = np.random.default_rng(1)
fig, (a, b, c) = plt.subplots(1, 3, figsize=(16, 3.9), gridspec_kw=dict(wspace=0.55, width_ratios=[1, 1, 0.9]))
fig.patch.set_facecolor("#fcfcfb")

# (a) radial-reach experiment
sparc = rows(P / "galaxies/paired_curves.csv")
awes = rows(P / "galaxies/apertif/paired_curves.csv")
s = json.loads((P / "galaxies/summary.json").read_text())["measurements"]
w = json.loads((P / "galaxies/apertif/summary.json").read_text())["measurements"]
series = [
    ("SPARC, shortened\n(41 disks)", [100 * float(r["short_minus_full_rise_fraction"]) for r in sparc],
     s["short_minus_full_rise_fraction"]["median"], s["short_minus_full_rise_fraction"]["galaxy_bootstrap_percentile_95"], BLUE),
    ("SPARC, thinned\n(same extent)", [100 * float(r["thin_minus_full_rise_fraction"]) for r in sparc],
     s["thin_minus_full_rise_fraction"]["median"], s["thin_minus_full_rise_fraction"]["galaxy_bootstrap_percentile_95"], MUTED),
    ("Apertif, shortened\n(37 disks)", [100 * float(r["dq"]) for r in awes],
     w["dq"]["median"], w["dq"]["galaxy_bootstrap_95"], BLUE),
]
for i, (label, vals, med, ci, color) in enumerate(series):
    y = len(series) - 1 - i
    strip(a, y, vals, color, rng)
    a.plot([100 * ci[0], 100 * ci[1]], [y - 0.3, y - 0.3], color=INK, lw=2, solid_capstyle="round")
    a.plot([100 * med], [y - 0.3], "o", ms=6, color=INK, mec="#fcfcfb", mew=1.5)
    a.text(100 * ci[1] + 2, y - 0.3, f"{100*med:+.2f}", va="center", fontsize=8.5, color=INK)
a.set_yticks(range(len(series)))
a.set_yticklabels([t[0] for t in reversed(series)], fontsize=8.5, color=INK)
a.axvline(0, color=MUTED, lw=1, zorder=0)
a.set_xlabel("Change in outer rise S (percentage points)", fontsize=9, color=INK)
a.set_title("(a) Shortening a curve to 75% of its extent", fontsize=10, loc="left", color=INK, pad=24)
a.text(0.0, -0.2, "Dots: galaxies. Bar: median and 95% galaxy-bootstrap interval.",
       transform=a.transAxes, fontsize=7.5, color=MUTED)

# (b) DDO 168 known-answer test
inj = rows(P / "cube-pilot/injection/trials.csv")
fc = rows(P / "cube-pilot/followup/forward-control/trials.csv")


def pick(method):
    return [100 * float(r["rise"]) for r in inj
            if r["geometry"] == "circular" and float(r["true_rise"]) == 0.45
            and r["method"] == method and int(r["seed"]) >= 0 and r["supported"] == "True"]


galmod = [100 * float(r["rise"]) for r in fc
          if r["control"] == "axisymmetric" and float(r["truth"]) == 0.45 and int(r["seed"]) >= 0]
panel = [("Centroid fit,\nDDO 168 gas map", pick("centroid"), ORANGE),
         ("3DBarolo,\nDDO 168 gas map", pick("3DBarolo"), BLUE),
         ("3DBarolo,\nits own GALMOD disk", galmod, AQUA)]
for i, (label, vals, color) in enumerate(panel):
    y = len(panel) - 1 - i
    strip(b, y, vals, color, rng)
    above = sum(v > 50 for v in vals)
    b.text(1.02, y, f"{above}/{len(vals)} > 50%\nmedian {np.median(vals):.1f}%",
           va="center", fontsize=8, color=INK, transform=b.get_yaxis_transform())
b.axvline(45, color=INK, lw=1.2, zorder=1)
b.axvline(50, color=MUTED, lw=1, ls=(0, (3, 2)), zorder=1)
b.text(45, len(panel) - 0.45, "truth 45%", ha="right", fontsize=7.5, color=INK)
b.text(50, len(panel) - 0.45, " threshold 50%", ha="left", fontsize=7.5, color=MUTED)
b.set_yticks(range(len(panel)))
b.set_yticklabels([t[0] for t in reversed(panel)], fontsize=8.5, color=INK)
b.set_xlim(20, 125)
b.set_ylim(-0.6, len(panel) - 0.3)
b.set_xlabel("Recovered rise V(165″)/V(82.5″) − 1 (%)", fontsize=9, color=INK)
b.set_title("(b) Known 45% rise, 30″ beam, 128 noise draws", fontsize=10, loc="left", color=INK, pad=24)

# (c) orientation scan
draw_orientation(c)
c.set_title("(c) 3DBarolo, DDO 168 map rotated in the disk plane", fontsize=10, loc="left", color=INK, pad=24)
c.text(0.0, -0.31, "Numbers: S > 0.5 out of 128 (archived settings), true 45% rise.",
       transform=c.transAxes, fontsize=7.5, color=MUTED)

for ax in (a, b, c):
    ax.set_facecolor("#fcfcfb")
    if ax is not c:
        ax.grid(axis="x", color=GRID, lw=0.6)
    ax.set_axisbelow(True)
    for side in ("top", "right") + (("left",) if ax is not c else ()):
        ax.spines[side].set_visible(False)
    ax.spines["bottom"].set_color(MUTED)
    ax.tick_params(colors=MUTED, labelsize=8, length=0)

fig.savefig(HERE / "figure.png", dpi=200, bbox_inches="tight", facecolor=fig.get_facecolor())
print("wrote", HERE / "figure.png")
