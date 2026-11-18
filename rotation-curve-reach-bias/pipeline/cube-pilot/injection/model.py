"""Inject DDO 168 velocity laws into a common measured H I brightness template."""
import csv
import json
from pathlib import Path
import sys

import numpy as np
from scipy.signal import fftconvolve
from scipy.special import ndtr

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from fit import _geometry_maps, _moments, get_geometry, load_native
from observe import (CHANNEL, MODEL_BEAM, PUBLISHED_RADIUS, REFERENCE_RADIUS,
                     cov_beam, prepare_observation, spatial_kernel)

GALAXY = "DDO168"
APERTURE = 165.0
SIDE_RISE_OFFSET = 0.15
PUBLISHED = np.loadtxt(HERE.parent / "reference/ddo168_onlinetab.txt")
RINGS = np.arange(15., 226., 30.)
RADII = np.r_[0., RINGS]
BASE_SPEEDS = np.r_[0., np.interp(RINGS, PUBLISHED[:, 0], PUBLISHED[:, 2])]
HALF_SPEED = float(np.interp(APERTURE / 2, RADII, BASE_SPEEDS))


def rotation_speed(radius, true_rise, geometry_case, side="mean"):
    """Arithmetic-mean or individual half-disk speed in km/s at native sky radius."""
    if geometry_case not in ("circular", "asymmetric"):
        raise ValueError("Unknown geometry case")
    side_sign = {"mean": 0., "approaching": 1., "receding": -1.}[side]
    shift = HALF_SPEED * (1 + true_rise) - np.interp(APERTURE, RADII, BASE_SPEEDS)
    if geometry_case == "asymmetric":
        shift += side_sign * SIDE_RISE_OFFSET * HALF_SPEED
    radial_window = np.maximum(0., 1 - np.abs(np.asarray(radius) - APERTURE) / 60.)
    return np.interp(radius, RADII, BASE_SPEEDS) + shift * radial_window


def channel_bounds(vel):
    """Top-hat bounds in original channel order, including descending velocity axes."""
    midpoints = (vel[:-1] + vel[1:]) / 2
    edges = np.r_[2 * vel[0] - midpoints[0], midpoints, 2 * vel[-1] - midpoints[-1]]
    return np.minimum(edges[:-1], edges[1:]), np.maximum(edges[:-1], edges[1:])


def prepare_template():
    """Measure one native-resolution brightness map and fix the disk geometry."""
    native = load_native(GALAXY)
    geometry = get_geometry(GALAXY)
    vel = native["vel_kms"]
    east, north = native["east_arcsec"], native["north_arcsec"]
    beam = native["beam_fwhm_arcsec"]
    flux, _, _, _ = _moments(native.pop("cube"), vel, native["rms"],
                             abs(east[0, 1] - east[0, 0]), np.sqrt(beam[0]*beam[1]), None)
    # The pilot's masked moment sums channel flux densities. Its integrated
    # brightness uses one representative native channel width at the line center.
    brightness = flux * abs(np.median(np.diff(vel)))
    radius, cos_theta, projection = _geometry_maps(east, north, geometry)
    dispersion = np.interp(radius, PUBLISHED[:, 0], PUBLISHED[:, 8])
    lower, upper = channel_bounds(vel)
    return dict(native=native, geometry=geometry, brightness=brightness, radius=radius,
                cos_theta=cos_theta, projection=projection, dispersion=dispersion,
                lower=lower, upper=upper,
                native_kernel=spatial_kernel(cov_beam(*beam), east, north))


def make_observation(template, true_rise, geometry_case, *, diagnostics=None):
    """Return a noise-free beam-convolved cube in the pilot's observing coordinates."""
    radius = template["radius"]
    approach = rotation_speed(radius, true_rise, geometry_case, "approaching")
    recede = rotation_speed(radius, true_rise, geometry_case, "receding")
    rotation = np.where(template["cos_theta"] < 0, approach, recede)
    vsys = template["geometry"]["vsys"]
    center = vsys + template["projection"] * rotation
    dispersion = template["dispersion"]
    brightness = template["brightness"]
    native = template["native"]
    lower, upper = template["lower"], template["upper"]
    cube = np.empty((len(lower), *brightness.shape), dtype=np.float32)
    if diagnostics is not None:
        brightness_check = np.zeros_like(center)
        first_moment = np.zeros_like(center)
    for k, (lo, hi) in enumerate(zip(lower, upper)):
        fractions = ndtr((hi-center)/dispersion) - ndtr((lo-center)/dispersion)
        channel_flux = brightness * fractions
        if diagnostics is not None:
            brightness_check += channel_flux
            first_moment += channel_flux * native["vel_kms"][k]
        # Pixels in the intrinsic brightness template are unresolved emitters.
        # Apply the native restoring beam here and the remaining covariance in
        # prepare_observation so the final spectral PSF is exactly the target.
        cube[k] = fftconvolve(channel_flux / (hi-lo), template["native_kernel"], mode="same")
    observation = prepare_observation(GALAXY, dict(native, cube=cube), vsys)
    observation["rms"] = 0.0
    if diagnostics is not None:
        support = brightness > 0
        flux = brightness[support]
        measured_center = first_moment[support] / brightness_check[support]
        diagnostics.update(
            max_fractional_intrinsic_flux_error=float(np.max(abs(brightness_check[support]/flux - 1))),
            rms_intrinsic_centroid_error_kms=float(np.sqrt(np.average(
                (measured_center-center[support])**2, weights=flux))),
            observed_flux_map_sum_jy_beam_kms=float(np.nansum(observation["cube"])*CHANNEL))
    return observation


def save_model_checks():
    template = prepare_template()
    native = template["native"]
    np.savez_compressed(HERE / "brightness_template.npz", east_arcsec=native["east_arcsec"][0],
                        north_arcsec=native["north_arcsec"][:, 0],
                        intensity_jy_nativebeam_kms=template["brightness"])
    records = []
    checks = []
    integrated_maps = []
    for case in ("circular", "asymmetric"):
        for target in (.45, .55):
            for r in np.sort(np.r_[RADII, APERTURE/2]):
                records.append([case, target, r] + [float(rotation_speed(r, target, case, s))
                               for s in ("mean", "approaching", "receding")])
            check = dict(geometry_case=case, true_rise=target)
            obs = make_observation(template, target, case, diagnostics=check)
            integrated_maps.append(np.sum(obs["cube"], axis=0)*CHANNEL)
            checks.append(check)
            assert check["max_fractional_intrinsic_flux_error"] < 1e-8
            assert check["rms_intrinsic_centroid_error_kms"] < .001
            for side in ("mean", "approaching", "receding"):
                speeds = rotation_speed(np.array([APERTURE/2, APERTURE]), target, case, side)
                gridded = np.interp([APERTURE/2, APERTURE], RINGS, rotation_speed(RINGS, target, case, side))
                np.testing.assert_allclose(speeds, gridded, atol=1e-12, rtol=0.)
            mean = rotation_speed(np.array([APERTURE/2, APERTURE]), target, case)
            assert abs(mean[1]/mean[0] - 1 - target) < 1e-12
    with (HERE / "truth.csv").open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["geometry_case", "target_rise", "radius_native_arcsec",
                         "mean_speed_kms", "approaching_speed_kms", "receding_speed_kms"])
        writer.writerows(records)
    common = np.isfinite(integrated_maps[0])
    assert all(np.array_equal(np.isfinite(m), common) for m in integrated_maps)
    peak = np.nanmax(integrated_maps[0])
    consistency = max(float(np.nanmax(abs(m-integrated_maps[0]))/peak) for m in integrated_maps)
    assert consistency < 1e-5
    beam_area = np.pi / (4*np.log(2))
    pixel = abs(np.diff(native["east_arcsec"][0, :2]).item())
    intrinsic_flux = float(template["brightness"].sum() * pixel**2 /
                           (beam_area * np.prod(native["beam_fwhm_arcsec"][:2])))
    scale = PUBLISHED_RADIUS[GALAXY] / REFERENCE_RADIUS
    apparent_pixel = abs(np.diff(obs["east_arcsec"][0, :2]).item()) / scale
    apparent_flux = float(np.nansum(integrated_maps[0]) * apparent_pixel**2 /
                          (beam_area * MODEL_BEAM**2))
    assert abs(apparent_flux/(intrinsic_flux/scale**2) - 1) < 1e-5
    approaching_flux_fraction = {}
    for r in (APERTURE/2, APERTURE):
        annulus = abs(template["radius"] - r) < 15.
        approach = template["cos_theta"] < 0
        approaching_flux_fraction[str(r)] = float(template["brightness"][annulus & approach].sum() /
                                                  template["brightness"][annulus].sum())
    summary = dict(aperture_native_arcsec=APERTURE, inner_speed_kms=HALF_SPEED,
                   input_dispersion_range_kms=[float(PUBLISHED[:, 8].min()), float(PUBLISHED[:, 8].max())],
                   brightness_pixels=int((template["brightness"]>0).sum()),
                   side_offset_at_165_kms=SIDE_RISE_OFFSET*HALF_SPEED,
                   native_beam_major_minor_pa=list(native["beam_fwhm_arcsec"]),
                   mock_beam_native_arcsec=obs["beam_fwhm_arcsec"][0],
                   native_template_flux_jy_kms=intrinsic_flux, compressed_flux_jy_kms=apparent_flux,
                   approaching_brightness_fraction_in_30_arcsec_annulus=approaching_flux_fraction,
                   max_observed_integrated_map_difference_over_peak=consistency,
                   noiseless_checks=checks)
    (HERE / "model_checks.json").write_text(json.dumps(summary, indent=2, allow_nan=False)+"\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    save_model_checks()
