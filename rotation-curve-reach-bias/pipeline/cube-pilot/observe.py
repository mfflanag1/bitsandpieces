"""Observe native LITTLE THINGS data at AWES-like beam coverage and sensitivity.

Point the 30 arcsec beam at a simulated distance where the published outer diameter
subtends 225 arcsec. Spatial coordinates in outputs remain native-equivalent arcsec.
"""
import argparse
import csv
import json
from pathlib import Path

import numpy as np
from scipy.signal import fftconvolve

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results"
OUT.mkdir(exist_ok=True)
PUBLISHED_RADIUS = {"DDO154": 390., "DDO168": 225.}
MODEL_BEAM = 30.0
CHANNEL = 7.7
REFERENCE_RADIUS = 112.5
RMS_K = 7.8e19 / (1.823e18 * 3 * np.sqrt(3) * CHANNEL)
RMS_JY = RMS_K * (1.42040575**2 * MODEL_BEAM**2) / 1.222e6
SIDES = ("vrot", "vapp", "vrec")


def cov_beam(major, minor, pa):
    """FWHM ellipse -> covariance matrix in east and north coordinates."""
    theta = np.deg2rad(pa)
    rot = np.array([[np.sin(theta), np.cos(theta)], [np.cos(theta), -np.sin(theta)]])
    return (rot * (np.array([major, minor])**2 / (8*np.log(2)))) @ rot.T


def spatial_kernel(cov, east, north):
    dx = np.median(np.diff(east, axis=1))
    dy = np.median(np.diff(north, axis=0))
    sigma = np.sqrt(np.linalg.eigvalsh(cov).max())
    limit = int(np.ceil(4.5 * sigma / min(abs(dx), abs(dy))))
    i = np.arange(-limit, limit+1)
    ex, no = np.meshgrid(i * dx, i * dy)
    inv = np.linalg.inv(cov)
    kernel = np.exp(-0.5 * (inv[0, 0]*ex**2 + 2*inv[0, 1]*ex*no + inv[1, 1]*no**2))
    return kernel / kernel.sum()


def bin_spectra(cube, velocity, vsys):
    """Integrate overlap with 7.7 km/s top-hat bins; require full spectral coverage."""
    order = np.argsort(velocity)
    velocity = np.asarray(velocity)[order]
    inner_edges = (velocity[:-1] + velocity[1:])/2
    edges = np.r_[2*velocity[0]-inner_edges[0], inner_edges, 2*velocity[-1]-inner_edges[-1]]
    first = int(np.ceil((edges[0]-vsys)/CHANNEL + 0.5))
    last = int(np.floor((edges[-1]-vsys)/CHANNEL - 0.5))
    centers = vsys + CHANNEL*np.arange(first, last+1)
    rebinned = []
    for center in centers:
        widths = np.maximum(0., np.minimum(edges[1:], center+CHANNEL/2) -
                            np.maximum(edges[:-1], center-CHANNEL/2))
        use = np.flatnonzero(widths > 0)
        rebinned.append(np.einsum("k,kij->ij", (widths[use]/CHANNEL).astype("f4"), cube[order[use]]))
    return np.stack(rebinned), centers


def prepare_observation(galaxy, native, vsys):
    east, north = native["east_arcsec"], native["north_arcsec"]
    beam_local = MODEL_BEAM * PUBLISHED_RADIUS[galaxy] / REFERENCE_RADIUS
    source_beam = native["beam_fwhm_arcsec"]
    cov = cov_beam(beam_local, beam_local, 0) - cov_beam(*source_beam)
    kernel = spatial_kernel(cov, east, north)
    spectra, velocity = bin_spectra(native["cube"], native["vel_kms"], vsys)
    step = max(1, round(beam_local / (6*abs(np.median(np.diff(east, axis=1))))))
    y0, x0 = np.unravel_index(np.argmin(east**2 + north**2), east.shape)
    sl = (slice(y0 % step, None, step), slice(x0 % step, None, step))
    result = []
    for channel in spectra:
        valid = np.isfinite(channel)
        weight = fftconvolve(valid.astype("f4"), kernel, mode="same")[sl]
        flux = fftconvolve(np.where(valid, channel, 0), kernel, mode="same")[sl]
        result.append(np.divide(flux, weight, where=weight>0.9,
                                out=np.full_like(flux, np.nan)))
    # Coordinate compression preserves brightness. A smoothed pixel represents the
    # apparent 30 arcsec beam at the simulated distance, not the larger local beam.
    area_ratio = MODEL_BEAM**2 / (source_beam[0]*source_beam[1])
    data = np.stack(result) * area_ratio
    edge = max(2, len(data)//7)
    linefree = np.concatenate([data[:edge], data[-edge:]])
    inherited = 1.4826*np.nanmedian(abs(linefree-np.nanmedian(linefree)))
    if inherited >= RMS_JY:
        raise ValueError(f"Existing line-free rms exceeds requested survey level: {inherited}")
    return dict(cube=data, vel_kms=velocity, east_arcsec=east[sl], north_arcsec=north[sl],
                beam_fwhm_arcsec=(beam_local, beam_local, 0.0), rms=inherited)


def noise_sample(obs, rng):
    """Gaussian thermal field with beam-width Gaussian spatial autocorrelation."""
    b = obs["beam_fwhm_arcsec"][0]
    kernel = spatial_kernel(cov_beam(b/np.sqrt(2), b/np.sqrt(2), 0),
                            obs["east_arcsec"], obs["north_arcsec"])
    nz, ny, nx = obs["cube"].shape
    pad = kernel.shape[0]//2
    white = rng.standard_normal((nz, ny+2*pad, nx+2*pad))
    return fftconvolve(white, kernel[None,:,:], mode="valid", axes=(1,2)) / np.sqrt((kernel**2).sum())


def export_fits(galaxy, obs, geom, seed=0, path=None):
    """Write the selected noise realization on the compressed apparent sky (Jy / 30 arcsec beam)."""
    from astropy.io import fits
    noise = noise_sample(obs, np.random.default_rng(71000 + seed))
    scale = PUBLISHED_RADIUS[galaxy] / REFERENCE_RADIUS
    data = obs["cube"] + noise*np.sqrt(RMS_JY**2 - obs["rms"]**2)
    x = obs["east_arcsec"][0] / scale
    y = obs["north_arcsec"][:,0] / scale
    dx, dy = np.median(np.diff(x)), np.median(np.diff(y))
    v = obs["vel_kms"] * 1000.
    h = fits.Header()
    for i, (coord, unit, crval, crpix, cdelt) in enumerate([
        ("RA---TAN", "deg", geom["ra"], 1-x[0]/dx, dx/3600),
        ("DEC--TAN", "deg", geom["dec"], 1-y[0]/dy, dy/3600),
        ("VOPT", "m/s", v[0], 1., np.median(np.diff(v)))], start=1):
        for name, val in [("CTYPE",coord),("CUNIT",unit),("CRVAL",crval),("CRPIX",crpix),("CDELT",cdelt)]:
            h[f"{name}{i}"] = val
    h["BUNIT"] = "Jy/beam"
    h["SPECSYS"] = "HELIOCEN"
    h["RESTFRQ"] = 1.42040575177e9
    h["OBJECT"] = galaxy
    h["BMAJ"] = MODEL_BEAM/3600
    h["BMIN"] = MODEL_BEAM/3600
    h["BPA"] = 0.0
    h["RMSJY"] = (RMS_JY, "Target per-channel rms Jy/beam")
    h["LOCSCALE"] = (scale, "Native angular radius / apparent radius")
    h["HISTORY"] = f"Seed {71000 + seed}. Brightness-preserving angular compression, no peculiar redshift."
    verbose = path is None
    if verbose:
        path = OUT / (galaxy + f"_seed{seed}.fits")
    fits.writeto(path, data.astype("f4"), h, overwrite=True, checksum=True)
    if verbose:
        print(path, flush=True)
    return path


def read_native(galaxy):
    with (ROOT / "native" / (galaxy + ".csv")).open() as stream:
        values = list(csv.DictReader(stream))
    profile = {k:np.array([float(r[k]) for r in values]) for k in ("radius", *SIDES)}
    profile["reliable"] = np.array([str(r["reliable"]).lower() in ("true", "1", "1.0") for r in values])
    return profile


def connected_profile(profile):
    """Longest connected good interval which covers half its outer radius (>=3 rings)."""
    idx = np.flatnonzero(profile["reliable"])
    if not len(idx):
        return np.array([], dtype=int)
    groups = np.split(idx, np.flatnonzero(np.diff(idx) != 1)+1)
    radius = profile["radius"]
    usable = [g for g in groups if len(g) >= 3 and radius[g[0]] <= radius[g[-1]] / 2]
    return max(usable, key=lambda g:(len(g), radius[g[-1]]), default=np.array([], dtype=int))


def rise(profile, subset, key, endpoint):
    r = profile["radius"][subset]
    v = profile[key][subset]
    if endpoint/2 < r[0] or endpoint > r[-1]:
        return np.nan
    vhalf, vend = np.interp([endpoint/2,endpoint], r, v)
    return vend/vhalf - 1 if min(vhalf, vend) > 0 else np.nan


def measure(native, degraded, galaxy, mode, seed):
    n = connected_profile(native)
    d = connected_profile(degraded)
    rows = []
    for key in SIDES:
        row = dict(galaxy=galaxy, mode=mode, seed=seed, profile=key, native_rings=len(n),
                   degraded_rings=len(d))
        if not len(n) or not len(d):
            rows.append(row)
            continue
        rn, rd = native["radius"][n[-1]], degraded["radius"][d[-1]]
        common = min(rn, rd)
        nf, nc = (rise(native,n,key,r) for r in (rn,common))
        df, dc = (rise(degraded,d,key,r) for r in (rd,common))
        row.update(native_radius=rn, degraded_radius=rd, common_radius=common, native_full=nf,
                   native_common=nc, degraded_common=dc, degraded_full=df, fixed_delta=dc-nc,
                   native_extent_delta=nc-nf, degraded_extent_delta=df-dc, total_delta=df-nf)
        rows.append(row)
    return rows


def write_table(filename, rows):
    keys = list(dict.fromkeys(k for row in rows for k in row))
    with (OUT / filename).open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=keys, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def run(galaxy, seeds, export_only=False):
    from fit import fit_cube, get_geometry, load_native
    geom = get_geometry(galaxy)
    native = load_native(galaxy)
    obs = prepare_observation(galaxy, native, geom["vsys"])
    del native
    if export_only:
        export_fits(galaxy, obs, geom)
        return
    original = read_native(galaxy)
    b = obs["beam_fwhm_arcsec"][0]
    half_field = min(np.nanmax(abs(obs["east_arcsec"])), np.nanmax(abs(obs["north_arcsec"])))
    # Extend the search beyond the published radius. Leave half a restoring beam
    # at the grid boundary and require the fit's own, data-derived emission mask.
    rings = np.arange(b/4, half_field-b/2, b/2)
    inherited = obs["rms"]
    extra = np.sqrt(RMS_JY**2 - inherited**2)
    diagnostics = dict(galaxy=galaxy, target_awes="AHCJ022500.0+360216", reference_radius_arcsec=REFERENCE_RADIUS,
                       reference_mean_mask_snr=10.5, reference_beam_arcsec=MODEL_BEAM,
                       target_rms_jy=RMS_JY, target_rms_K=RMS_K, inherited_rms_jy=inherited,
                       noise_added_rms_jy=extra, target_channel_kms=CHANNEL, native_equivalent_beam_arcsec=b,
                       published_radius_arcsec=PUBLISHED_RADIUS[galaxy], searched_ring_radii=rings.tolist(),
                       seeds=seeds, cube_shape=list(obs['cube'].shape))
    results, profiles = [], []
    for mode, rounds in [("smoothed",1),("noise_only",seeds),("survey",seeds)]:
        for seed in range(rounds):
            noise = noise_sample(obs, np.random.default_rng(71000+seed))
            signal = obs["cube"]
            if mode=="smoothed":
                data, rms = signal.copy(), inherited
            elif mode=="noise_only":
                data, rms = np.where(np.isfinite(signal),noise*RMS_JY,np.nan), RMS_JY
            else:
                data, rms = signal + noise*extra, RMS_JY
            profile = fit_cube(data, obs["vel_kms"], obs["east_arcsec"], obs["north_arcsec"],
                               obs["beam_fwhm_arcsec"], geom, rings, rms)
            results.extend(measure(original,profile,galaxy,mode,seed))
            for i,r in enumerate(rings):
                record = dict(galaxy=galaxy,mode=mode,seed=seed,radius=r)
                for k in ("vrot","vapp","vrec","coverage","nbeam","reliable"):
                    record[k] = profile[k][i]
                profiles.append(record)
    write_table(galaxy+"_seeds.csv",results)
    write_table(galaxy+"_rings.csv",profiles)
    (OUT/(galaxy+"_observation.json")).write_text(json.dumps(diagnostics,indent=2)+"\n")
    print(json.dumps(diagnostics),flush=True)
    for mode in ("smoothed","noise_only","survey"):
        sample=[r for r in results if r["profile"]=="vrot" and r["mode"]==mode and np.isfinite(r.get("total_delta",np.nan))]
        print(mode, len(sample), {k:np.percentile([r[k] for r in sample],[16,50,84]).round(4).tolist() for k in
                                 ("native_radius","degraded_radius","fixed_delta","native_extent_delta","degraded_extent_delta","total_delta") if sample},flush=True)


def summarize(galaxy):
    """Summarize repeated observations and revisit the *original* SPARC angular apertures."""
    with (OUT / (galaxy+"_seeds.csv")).open() as f:
        seeded = list(csv.DictReader(f))
    with (OUT / (galaxy+"_rings.csv")).open() as f:
        rings = list(csv.DictReader(f))
    with (ROOT.parent / "galaxies/paired_curves.csv").open() as f:
        sparc = next(r for r in csv.DictReader(f) if r["galaxy"] == galaxy)
    distances = {"DDO154": 4.04, "DDO168": 4.25}  # Adopted Mpc, SPARC Table 1.
    arcsec_per_kpc = np.rad2deg(1.)*3600/(1000*distances[galaxy])
    apertures = {k: float(sparc[k])*arcsec_per_kpc for k in ("r_full_kpc","r_short_kpc")}
    native = read_native(galaxy)
    native_valid = connected_profile(native)
    fixed = []
    for seed in sorted({int(r["seed"]) for r in rings if r["mode"] == "survey"}):
        group = [r for r in rings if r["mode"] == "survey" and int(r["seed"]) == seed]
        profile = {k: np.array([float(r[k]) for r in group]) for k in ("radius", *SIDES)}
        profile["reliable"] = np.array([r["reliable"] == "True" for r in group])
        valid = connected_profile(profile)
        for k, aperture in apertures.items():
            for side in SIDES:
                nrise = rise(native, native_valid, side, aperture)
                drise = rise(profile, valid, side, aperture) if len(valid) else np.nan
                fixed.append(dict(seed=seed, aperture=k, native_arcsec=aperture, profile=side,
                                  native=nrise, degraded=drise, delta=drise-nrise))
    write_table(galaxy+"_fixed_apertures.csv",fixed)
    def stats(values):
        finite = np.asarray([v for v in values if np.isfinite(v)])
        if not len(finite):
            return {}
        return dict(n=len(finite), p16=float(np.percentile(finite,16)),median=float(np.median(finite)),
                    p84=float(np.percentile(finite,84)))
    summary = {}
    for side in SIDES:
        sample = [r for r in seeded if r["mode"]=="survey" and r["profile"]==side and r["total_delta"]]
        sample = [r for r in sample if np.isfinite(float(r["total_delta"]))]
        table = {}
        for k in ("native_radius","degraded_radius","native_full","native_common","degraded_common",
                  "degraded_full","fixed_delta","native_extent_delta","degraded_extent_delta","total_delta"):
            table[k] = stats([float(r[k]) for r in sample])
        table["strong_degraded_full"] = sum(float(r["degraded_full"])>0.5 for r in sample)
        table["classification_changed_at_common_radius"] = sum(
            (float(r["native_common"])>0.5) != (float(r["degraded_common"])>0.5) for r in sample)
        summary[side] = table
    for name in apertures:
        sample=[r for r in fixed if r["aperture"]==name and r["profile"]=="vrot" and np.isfinite(r["degraded"])]
        summary[name]=dict(native_arcsec=apertures[name], native_rise=rise(native, native_valid, "vrot", apertures[name]),
                           degraded=stats([r["degraded"] for r in sample]),
                           strong_degraded=int(sum(r["degraded"]>0.5 for r in sample)),
                           fixed_delta=stats([r["delta"] for r in sample]))
    (OUT/(galaxy+"_summary.json")).write_text(json.dumps(summary,indent=2,allow_nan=False)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("galaxy", choices=PUBLISHED_RADIUS)
    parser.add_argument("--seeds",type=int,default=128)
    parser.add_argument("--export-only",action="store_true",help="export apparent-sky survey seed 0 FITS cube and stop")
    parser.add_argument("--summarize-only",action="store_true",help="derive numerical summaries from the saved seed and ring tables")
    args=parser.parse_args()
    if not args.summarize_only:
        run(args.galaxy,args.seeds,args.export_only)
    if not args.export_only:
        summarize(args.galaxy)
