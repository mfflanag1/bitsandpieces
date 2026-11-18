"""Draw results/orientation.png: 3DBarolo inner-speed error vs disk-plane rotation of DDO 168's map.

Reads only results/orientation_summary.csv. draw(ax) is reused by the note's make_figure.py.
Dashed lines mark the rotations that put the map's m = 2 elongation on the kinematic minor
axis, dotted lines on the major axis (from the measured m = 2 phases).
Usage: python plot_orientation.py
"""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

HERE = Path(__file__).resolve().parent
INK, MUTED = "#0b0b0b", "#52514e"
BLUE, AQUA = "#2a78d6", "#1baf7a"

def draw(ax, rise=45, fontsize=8):
    s = pd.read_csv(HERE/"results"/"orientation_summary.csv")
    s = s[s.true_rise_pct == rise]
    base = s[s.config == "base"].sort_values("angle_deg")
    # The m = 2 phase (deg from the major axis, mod 180) moves by minus the rotation, so
    # phase + rotation is constant; its circular mean gives the alignment angles.
    c = np.deg2rad(2*(base.m2_phase_deg + base.angle_deg))
    psi0 = np.rad2deg(np.angle(np.exp(1j*c).mean()))/2
    for k in range(4):
        major = (psi0 + 90*k) % 360
        ax.axvline(major, color=MUTED, lw=0.8, ls=(0, (1, 2)) if k % 2 == 0 else (0, (4, 2)), zorder=0)
    ax.text((psi0 + 90) % 180, 1.0, "m=2 on\nminor axis", transform=ax.get_xaxis_transform(),
            ha="center", va="bottom", fontsize=fontsize-1.5, color=MUTED)
    ax.text(psi0 % 180, 1.0, "m=2 on\nmajor axis", transform=ax.get_xaxis_transform(),
            ha="center", va="bottom", fontsize=fontsize-1.5, color=MUTED)
    for config, color, label in [("base", BLUE, "archived settings"), ("rings_beam", AQUA, "rings one beam wide")]:
        g = s[s.config == config].sort_values("angle_deg")
        if g.empty:
            continue
        ax.plot(np.r_[g.angle_deg, 360.], np.r_[g.inner_err_mean, g.inner_err_mean.iloc[0]],
                "-o", color=color, ms=3.5, lw=1.5, label=label)
    for x, y, n in zip(base.angle_deg, base.inner_err_mean, base.strong):
        ax.annotate(str(n), (x, y), textcoords="offset points", xytext=(0, -10),
                    ha="center", fontsize=fontsize-2, color=BLUE)
    ax.axhline(0, color=INK, lw=0.8)
    ax.set_xlim(-8, 368)
    ax.set_ylim(-10.2, 3.6)
    ax.set_xticks(np.arange(0, 361, 90))
    ax.set_xlabel("Rotation of the map in the disk plane (deg)", fontsize=fontsize+1, color=INK)
    ax.set_ylabel("Mean inner-speed error (km/s)", fontsize=fontsize+1, color=INK)
    ax.legend(fontsize=fontsize-0.5, loc="upper center", bbox_to_anchor=(0.5, -0.17), ncol=2, frameon=False)

if __name__ == "__main__":
    fig, ax = plt.subplots(figsize=(5.4, 3.4))
    draw(ax)
    ax.set_title("True 45% rise, 30″ beam; numbers: S > 0.5 out of 128 (archived settings)",
                 fontsize=8, color=INK, loc="left", pad=22)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    fig.savefig(HERE/"results"/"orientation.png", dpi=200, bbox_inches="tight")
