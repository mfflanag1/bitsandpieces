"""Hold the noisy centroid detection mask fixed while removing thermal noise."""
import numpy as np
from scipy import ndimage

from run import RADII_CENTROID, RMS_JY, connected_profile, fit_cube, measure
from fit import _linefree, _moments, sigma_mad


def replay(obs, noisy, clean, geometry):
    velocity = obs["vel_kms"]
    east, north = obs["east_arcsec"], obs["north_arcsec"]
    beam = obs["beam_fwhm_arcsec"]
    width = np.sqrt(beam[0] * beam[1])
    pixel = abs(east[0, 1] - east[0, 0])
    smooth = ndimage.gaussian_filter(np.nan_to_num(noisy), (.8, .18*width/pixel, .18*width/pixel),
                                     mode="nearest")
    srms = sigma_mad(smooth[_linefree(velocity)])
    grown = ndimage.binary_propagation(smooth > 4.5*srms, mask=smooth > 2.25*srms)
    mask = ndimage.maximum_filter(grown, size=(3, 3, 3))

    def fit(data, fixed_mask):
        return fit_cube(data.copy(), velocity, east, north, beam, geometry,
                        RADII_CENTROID, RMS_JY, mask=fixed_mask)

    baseline = fit(noisy, None)
    result = {"mask_voxels": int(mask.sum())}
    for key, data in (("noisy", noisy), ("clean", clean)):
        profile = fit(data, mask)
        if key == "noisy":
            for field in baseline:
                np.testing.assert_array_equal(profile[field], baseline[field], err_msg=field)
        subset = connected_profile(profile)
        result[key] = measure(profile["radius"][subset], profile["vrot"][subset])
        _, _, _, retained = _moments(data.copy(), velocity, RMS_JY, pixel, width, mask)
        result[f"{key}_sky_pixels"] = int(retained.sum())
    return result
