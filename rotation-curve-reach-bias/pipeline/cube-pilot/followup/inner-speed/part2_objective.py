"""Approximate objective check (seeds -1, 0): sum |model - data| over the search mask for the converged
38-start model and for the model with VROT held at the injected curve (VDISP free). FTYPE 2 = |m-o|;
this ignores 3DBarolo's WFUNC=2 azimuthal weights and per-ring bookkeeping, so it is indicative only."""
import sys
from pathlib import Path
import numpy as np
from astropy.io import fits

HERE = Path(__file__).resolve().parent
PILOT = HERE.parents[1]
sys.path[:0] = [str(PILOT), str(PILOT / "injection")]
from fit import _geometry_maps, get_geometry  # noqa: E402
from model import make_observation, prepare_template  # noqa: E402

obs = make_observation(prepare_template(), .45, "circular")
radius, _, _ = _geometry_maps(obs["east_arcsec"], obs["north_arcsec"], get_geometry("DDO168"))
zones = {"all mask": np.ones_like(radius, bool), "native 60-120\" (rings 75,105)": (radius >= 60) & (radius < 120),
         "native 150-180\" (ring 165)": (radius >= 150) & (radius < 180)}
print("seed, zone, L1(38-start fit), L1(VROT=truth, VDISP free), ratio truth/fit")
for seed in (-1, 0):
    root = HERE / "work" / f"circular_0.45_seed{seed}"
    data = fits.getdata(root / "trial.fits").astype(float)
    mask = fits.getdata(root / "init38" / "model" / "mask.fits").squeeze() > 0
    fit = fits.getdata(root / "init38" / "model" / "DDO168_injectionmod_local.fits").squeeze().astype(float)
    tru = fits.getdata(root / "truth_fixed_vrot_check" / "model" / "DDO168_injectionmod_local.fits").squeeze().astype(float)
    for name, z in zones.items():
        sel = mask & z[None]
        a, b = np.nansum(np.abs(fit - data)[sel]), np.nansum(np.abs(tru - data)[sel])
        print(f"{seed}, {name}, {a:.5f}, {b:.5f}, {b/a:.4f}")
