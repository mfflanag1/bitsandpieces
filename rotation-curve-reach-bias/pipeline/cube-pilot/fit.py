"""Fixed-geometry H I rotation fits to masked cube centroids with beam mixing.

Coordinates, beam widths and ring centers are in arcsec. Velocities use km/s.
The model predicts the intensity-weighted velocity, conditional on the observed
integrated-intensity distribution. It fits rotation speed before pressure support.
"""
import argparse
import csv
import json
from pathlib import Path
import re
import warnings

import numpy as np
from astropy.io import fits
from astropy.wcs import FITSFixedWarning, WCS
from scipy import ndimage, signal

ROOT = Path(__file__).resolve().parent
TARGETS = {
    # Center in J2000 deg, systemic velocity in km/s (Iorio et al. Table 2).
    "DDO154": (15*(12+54/60+6.2/3600), 27+9/60+2/3600, 375.2, 555, 510, 67.9, 226.1),
    "DDO168": (15*(13+14/60+27.9/3600), 45+55/60+24/3600, 191.9, 390, 345, 62.0, 272.7),
}


def get_geometry(galaxy):
    ra, dec, vsys = TARGETS[galaxy][:3]
    path = ROOT / "reference" / (galaxy + "_geometry.csv")
    g = np.genfromtxt(path, names=True, delimiter=",")
    return dict(radius=g["radius_arcsec"], pa=g["pa_receding_deg"],
                inc=g["inclination_deg"], vsys=vsys, ra=ra, dec=dec)


def sigma_mad(x):
    x = np.asarray(x)
    return 1.4826 * np.nanmedian(np.abs(x - np.nanmedian(x)))


def _linefree(vel):
    # Both ends of each native or rechannelized cube, well beyond both galaxies.
    width = max(2, len(vel) // 12)
    return np.r_[0:width, len(vel)-width:len(vel)]


def load_native(galaxy):
    ra, dec, _, halfwidth, _, _, _ = TARGETS[galaxy]
    with fits.open(ROOT/"data"/(galaxy+".fits"), memmap=True) as hdul:
        h = hdul[0].header
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", FITSFixedWarning)
            wcs = WCS(h)
        xc, yc = wcs.celestial.world_to_pixel_values(ra, dec)
        pix = abs(h["CDELT2"]) * 3600
        assert np.isclose(abs(h["CDELT1"])*3600, pix) and h.get("CROTA2",0) == 0
        d = int(halfwidth/pix)
        x0, y0 = int(xc)-d, int(yc)-d
        assert x0 >= 0 and y0 >= 0
        block = hdul[0].data[0, :, y0:y0+2*d, x0:x0+2*d]
        nc, ny, nx = block.shape
        # Keep 3 arcsec pixels at a 11–14 arcsec native FWHM; preserve Jy/beam.
        cube = block.reshape(nc, ny//2, 2, nx//2, 2).mean(axis=(2,4))
        xaxis = (x0 + 2*np.arange(nx//2) + .5 - xc) * h["CDELT1"] * 3600
        yaxis = (y0 + 2*np.arange(ny//2) + .5 - yc) * h["CDELT2"] * 3600
        x, y = np.meshgrid(xaxis, yaxis)
        vel = wcs.sub(["spectral"]).all_pix2world(np.arange(nc)[:,None], 0)[:,0]/1000.
        history = "\n".join(h.get("HISTORY", []))
        m = re.findall(r"CLEAN BMAJ=\s*([\d.+Ee-]+) BMIN=\s*([\d.+Ee-]+) BPA=\s*([\d.+Ee-]+)", history)
        bmaj, bmin, pa = map(float, m[-1])
    rms = float(sigma_mad(cube[_linefree(vel)]))
    return dict(cube=cube, vel_kms=vel, east_arcsec=x, north_arcsec=y,
                beam_fwhm_arcsec=(bmaj*3600,bmin*3600,pa), rms=rms)


def _moments(cube, vel, rms, pix, beam, mask):
    cube = np.nan_to_num(cube, copy=False)
    if mask is None:
        smooth = ndimage.gaussian_filter(cube, (.8, .18*beam/pix, .18*beam/pix), mode="nearest")
        srms = sigma_mad(smooth[_linefree(vel)])
        mask = ndimage.binary_propagation(smooth > 4.5*srms, mask=smooth > 2.25*srms)
        # Include wing and boundary voxels in the flux and centroid, with their signs.
        mask = ndimage.maximum_filter(mask, size=(3,3,3))
    nchan = np.count_nonzero(mask, axis=0)
    line = np.where(mask, cube, 0)
    flux = line.sum(axis=0)
    centroid = np.einsum("ijk,i->jk", line, vel, optimize=True) / np.where(flux>0, flux, np.nan)
    # Nominal integrated S/N is a mask diagnostic; Hanning smoothing correlates channels.
    snr = flux/(rms*np.sqrt(np.maximum(nchan,1)))
    valid = (snr >= 5) & (nchan >= 3)
    labels, number = ndimage.label(valid, structure=np.ones((3,3)))
    if number:
        island = 1 + np.bincount(labels.ravel())[1:].argmax()
        valid = labels == island
    return np.where(valid,flux,0), centroid, snr, valid


def _geometry_maps(east, north, geometry):
    radius = np.hypot(east, north)
    for _ in range(20):
        inc = np.deg2rad(np.interp(radius,geometry["radius"],geometry["inc"]))
        pa = np.deg2rad(np.interp(radius,geometry["radius"],geometry["pa"]))
        major = east*np.sin(pa)+north*np.cos(pa)
        minor = east*np.cos(pa)-north*np.sin(pa)
        new_radius = np.hypot(major, minor/np.cos(inc))
        radius = .5*(radius + new_radius)
    costheta = np.divide(major, radius, out=np.zeros_like(radius), where=radius>0)
    return radius, costheta, np.sin(inc)*costheta


def _beam_kernel(x, y, major, minor, pa):
    dx, dy = x[0,1]-x[0,0], y[1,0]-y[0,0]
    pix = abs(dx)
    n = int(np.ceil(1.7*major/pix))
    ex, ny = np.meshgrid(np.arange(-n,n+1)*dx, np.arange(-n,n+1)*dy)
    theta = np.deg2rad(pa)
    a = ex*np.sin(theta) + ny*np.cos(theta)
    b = ex*np.cos(theta) - ny*np.sin(theta)
    kernel = np.exp(-4*np.log(2)*((a/major)**2+(b/minor)**2))
    return kernel / kernel.sum()


def endpoint(profile):
    valid = np.asarray(profile["reliable"], bool)
    runs = np.split(np.flatnonzero(valid), np.flatnonzero(np.diff(np.flatnonzero(valid)) != 1)+1)
    eligible = [run for run in runs if len(run)>=2 and profile["radius"][run[0]] <= profile["radius"][run[-1]]/2]
    if not eligible:
        return np.nan
    chosen = max(eligible, key=lambda run: len(run))
    return float(profile["radius"][chosen[-1]])


def _solve(matrix, measured, weight, pixels_per_beam):
    if len(measured) < matrix.shape[1]:
        return np.full(matrix.shape[1],np.nan)
    # Weak second-difference regularization at half-beam ring spacing. In the
    # objective, one independent beam has unit weight and each curvature has 0.04.
    curv = np.diff(np.eye(matrix.shape[1]), n=2, axis=0)
    penalty = .04*(curv.T@curv) + 1e-7*np.eye(matrix.shape[1])
    effective = weight.copy()
    for _ in range(3):
        a = matrix.T * (effective / pixels_per_beam)
        v = np.linalg.solve(a@matrix + penalty, a@measured)
        residual = measured-matrix@v
        robust_scale = max(2, sigma_mad(residual))
        effective = weight * np.minimum(1., 2.5*robust_scale/np.maximum(abs(residual),1e-6))
    return v


def fit_cube(cube, vel_kms, east_arcsec, north_arcsec, beam_fwhm_arcsec, geometry,
             ring_radii_arcsec, rms, *, mask=None):
    x, y = np.broadcast_arrays(east_arcsec,north_arcsec)
    if x.ndim != 2:
        raise ValueError("Supply two 2D east/north coordinate grids")
    if np.isscalar(beam_fwhm_arcsec):
        major, minor, pa = beam_fwhm_arcsec, beam_fwhm_arcsec, 0.
    else:
        major, minor, pa = beam_fwhm_arcsec
    pix = abs(x[0,1]-x[0,0])
    npixbeam = np.pi/(4*np.log(2))*major*minor/pix**2
    flux, measured, snr, valid = _moments(cube, np.asarray(vel_kms), rms,pix,np.sqrt(major*minor),mask)
    radius,costheta,projection = _geometry_maps(x,y,geometry)
    rings = np.asarray(ring_radii_arcsec, float)
    if len(rings)<2 or not np.all(np.diff(rings)>0) or rings[0] <= 0:
        raise ValueError("At least two positive increasing ring centers are required")
    edges = np.r_[max(0.,rings[0]-.5*(rings[1]-rings[0])), .5*(rings[:-1]+rings[1:]), rings[-1]+.5*(rings[-1]-rings[-2])]
    index = np.digitize(radius, edges)-1
    major_axis = abs(costheta) > .35
    inside = major_axis & (index>=0) & (index<len(rings))
    idx = index[inside]
    def bincount(w):
        return np.bincount(idx, weights=w[inside], minlength=len(rings))
    pixels = bincount(np.ones_like(x))
    nrec = bincount(valid & (costheta>0)) / npixbeam
    napp = bincount(valid & (costheta<0)) / npixbeam
    nbeam = nrec + napp
    coverage = nbeam*npixbeam/np.maximum(pixels,1)
    reliable = (coverage>=.3) & (nbeam>=.7) & (np.minimum(nrec,napp)>=.15)
    out = dict(radius=rings, nbeam=nbeam, coverage=coverage, reliable=reliable,
               vrot=np.full(len(rings),np.nan), vapp=np.full(len(rings),np.nan),
               vrec=np.full(len(rings),np.nan), error=np.full(len(rings),np.nan),
               residual_rms=np.nan, vsys=geometry["vsys"])
    if not np.any(reliable):
        return out
    nfit = int(np.flatnonzero(reliable)[-1])+1
    node = rings[:nfit]
    good = inside & valid & (radius<=edges[nfit])
    kernel = _beam_kernel(x,y,major,minor,pa)
    denominator = signal.fftconvolve(flux,kernel,mode="same")[good].clip(min=1e-12)
    matrix = np.empty((good.sum(),nfit))
    for j in range(nfit):
        # Velocity is zero at the center, linearly interpolated at intermediate
        # radii, and constant beyond the last constrained node for convolution.
        basis = np.r_[0.,np.eye(nfit)[j]]
        template = np.interp(radius, np.r_[0.,node], basis)
        line1 = signal.fftconvolve(flux*projection*template,kernel,mode="same")
        matrix[:,j] = line1[good]/denominator
    obs = measured[good] - geometry["vsys"]
    weight = np.minimum(snr[good]/12.,1.)
    side = costheta[good] > 0
    for key, sel in [("vrot",np.ones_like(side,bool)),("vrec",side),("vapp",~side)]:
        out[key][:nfit] = _solve(matrix[sel],obs[sel],weight[sel],npixbeam)
    residual = obs-matrix@out["vrot"][:nfit]
    out["residual_rms"] = float(np.sqrt(np.average(residual**2,weights=weight)))
    halfspan = .5*np.abs(out["vapp"]-out["vrec"])
    res_index = index[good]
    dv = abs(np.median(np.diff(vel_kms)))
    for j in range(nfit):
        use = res_index==j
        if reliable[j] and np.any(use):
            leverage = np.sqrt(np.mean(projection[good][use]**2))
            noise = sigma_mad(residual[use]) / np.sqrt(max(nbeam[j],1)) / leverage
            out["error"][j] = max(halfspan[j], .5*dv, noise)
    return out


def native_fit(galaxy):
    data = load_native(galaxy)
    geom = get_geometry(galaxy)
    rings = np.arange(15., TARGETS[galaxy][4]+1, 15.)
    profile = fit_cube(**data, geometry=geom, ring_radii_arcsec=rings)
    dest = ROOT/"native"
    dest.mkdir(exist_ok=True)
    keys = ["radius","vrot","vapp","vrec","nbeam","coverage","error","reliable"]
    with (dest/(galaxy+".csv")).open("w",newline="") as f:
        writer = csv.writer(f)
        writer.writerow(keys)
        writer.writerows(zip(*(profile[k] for k in keys)))
    ref = np.loadtxt(ROOT/"reference"/(galaxy.lower()+"_onlinetab.txt"))
    with (dest/(galaxy+"_comparison.csv")).open("w",newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["radius_arcsec","fit_vrot_kms","reference_vrot_kms","residual_kms","fit_error_kms","reference_error_kms"])
        records = []
        for row in ref:
            radius, _, vrot, err = row[:4]
            match = np.flatnonzero(np.isclose(rings, radius) & profile["reliable"])
            if len(match):
                i = match[0]
                records.append([radius,profile["vrot"][i],vrot,profile["vrot"][i]-vrot,profile["error"][i],err])
        writer.writerows(records)
    val = np.array(records)
    if not len(val):
        raise RuntimeError("No common reliable rings")
    consistent = abs(val[:,3]) <= np.hypot(val[:,4],val[:,5])
    last = ref[-1,0]
    short = ref[ref[:,0] <= .75*last,0][-1]
    offsets = []
    for r in (last, short):
        keep = profile["reliable"]
        def rise(rr, vv):
            if not rr[0] <= r/2 <= r <= rr[-1]:
                raise ValueError("Unsupported threshold comparison")
            return float(np.interp(r, rr, vv) / np.interp(r/2, rr, vv) - 1)
        measures = {key:rise(rings[keep],profile[key][keep]) for key in ("vrot","vapp","vrec")}
        measures["published_vrot"] = rise(ref[:,0],ref[:,2])
        offsets.append(dict(radius_arcsec=float(r),fractional_rise=measures))
    stats = dict(galaxy=galaxy, beam_arcsec_PA_deg=data["beam_fwhm_arcsec"],
                 field_shape=list(data["cube"].shape), native_rms_Jy_beam=data["rms"],
                 native_endpoint_arcsec=endpoint(profile), published_endpoint_arcsec=float(ref[-1,0]),
                 common_rings=len(records), median_offset_kms=float(np.median(val[:,3])),
                 median_abs_offset_kms=float(np.median(abs(val[:,3]))),
                 rms_offset_kms=float(np.sqrt(np.mean(val[:,3]**2))),
                 combined_error_consistent=int(sum(consistent)),
                 centroid_residual_rms_kms=profile["residual_rms"],
                 same_aperture_threshold_checks=offsets)
    (dest/(galaxy+"_summary.json")).write_text(json.dumps(stats,indent=2)+"\n")
    return stats


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("galaxy", choices=list(TARGETS))
    print(json.dumps(native_fit(parser.parse_args().galaxy),indent=2))
