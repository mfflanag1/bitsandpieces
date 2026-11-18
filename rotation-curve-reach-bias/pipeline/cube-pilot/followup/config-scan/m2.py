"""Azimuthal Fourier content of DDO 168's brightness template in the disk plane (45-135" native)."""
import sys
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"injection"))
import model

t = model.prepare_template()
native, g = t["native"], t["geometry"]
east, north, R = native["east_arcsec"], native["north_arcsec"], t["radius"]
pa = np.deg2rad(np.interp(R, g["radius"], g["pa"]))
inc = np.deg2rad(np.interp(R, g["radius"], g["inc"]))
X = east*np.sin(pa) + north*np.cos(pa)                  # along receding major axis
Y = (east*np.cos(pa) - north*np.sin(pa))/np.cos(inc)
theta = np.arctan2(Y, X)                                # 0 = receding major axis
b = np.nan_to_num(t["brightness"])
print("annulus_native_arcsec  m=1 amp/m0  m=1 phase  m=2 amp/m0  m=2 phase(deg from major axis)")
for lo, hi in [(0, 45), (45, 90), (90, 135), (135, 180), (45, 135)]:
    s = (R >= lo) & (R < hi)
    m0 = b[s].sum()
    out = []
    for m in (1, 2):
        c = (b[s]*np.exp(-1j*m*theta[s])).sum()/m0
        out += [abs(c), np.rad2deg(np.angle(c))/m]
    print(f"{lo:3d}-{hi:3d}  {out[0]:.3f}  {out[1]:7.1f}  {out[2]:.3f}  {out[3]:7.1f}")
