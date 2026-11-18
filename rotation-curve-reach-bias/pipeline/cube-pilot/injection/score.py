"""Score the DDO 168 fits at the prespecified two radii from the saved trials."""
from pathlib import Path

import numpy as np
import pandas as pd


ROOT = Path(__file__).resolve().parent
GROUP = ["geometry", "true_rise", "method"]


def score_trials(trials):
    output = []
    for key, group in trials.groupby(GROUP, sort=False):
        truth = key[1]
        noisy = group[group.seed >= 0]
        measured = noisy.loc[noisy.supported, "rise"].dropna()
        control = group.loc[group.seed == -1, "rise"].item()
        strong = int((measured > .5).sum())
        errors = strong if truth < .5 else len(measured) - strong
        quantiles = measured.quantile([.16, .5, .84]).to_numpy() * 100
        output.append(dict(zip(GROUP, key)) | dict(
            trials=len(noisy), supported=len(measured), above_threshold=strong,
            wrong_class=errors, noise_free_pct=100*control, p16_pct=quantiles[0],
            median_pct=quantiles[1], p84_pct=quantiles[2],
            bias_pp=quantiles[1]-100*truth,
            median_abs_error_pp=100*(measured-truth).abs().median(),
            median_inner_kms=noisy.loc[noisy.supported, "vhalf_kms"].median(),
            median_outer_kms=noisy.loc[noisy.supported, "vouter_kms"].median()))
    return pd.DataFrame(output)


def paired_effects(trials):
    """Compare fits, injected slopes, and half-disk patterns within the same noise draw."""
    noisy = trials[(trials.seed >= 0) & trials.supported]
    comparisons = [
        ("method", "centroid", "3DBarolo", "spectral minus centroid"),
        ("true_rise", .45, .55, "55% minus 45% input"),
        ("geometry", "circular", "asymmetric", "asymmetric minus circular"),
    ]
    rows = []
    for column, baseline, alternative, label in comparisons:
        fixed = [name for name in GROUP if name != column]
        for key, group in noisy.groupby(fixed, sort=False):
            pairs = group.pivot(index="seed", columns=column, values="rise").reindex(
                columns=[baseline, alternative]).dropna()
            diff = (pairs[alternative] - pairs[baseline])*100
            q = diff.quantile([.16, .5, .84]).to_numpy()
            strong_a, strong_b = pairs[baseline] > .5, pairs[alternative] > .5
            rows.append(dict(zip(fixed, key)) | dict(comparison=label, paired=len(pairs),
                p16_diff_pp=q[0], median_diff_pp=q[1], p84_diff_pp=q[2],
                positive_diff=int((diff > 0).sum()),
                below_to_above=int((~strong_a & strong_b).sum()),
                above_to_below=int((strong_a & ~strong_b).sum())))
    return pd.DataFrame(rows)


def score_halves(trials, rings, profiles):
    """Compare separate half-disk fits on the asymmetric cases with disk-wide support."""
    keys = GROUP + ["seed"]
    selected = trials[trials.supported & (trials.geometry == "asymmetric")]
    subset = rings.merge(selected[keys], on=keys, validate="many_to_one")
    rows = []
    for speed, side in [("vapp_kms", "approaching"), ("vrec_kms", "receding")]:
        at = subset.pivot(index=keys, columns="radius_arcsec", values=speed)[[75., 105., 165.]]
        at = at.where(at > 0)
        rise = at[165.] / (.75*at[75.] + .25*at[105.])-1
        for (geometry, truth, method), group in rise.groupby(level=GROUP):
            data = group.droplevel(GROUP)
            noisy = data[data.index >= 0].dropna()
            source = profiles[(profiles.geometry_case == geometry) & (profiles.target_rise == truth)]
            inner, outer = np.interp([82.5, 165.], source.radius_native_arcsec, source[side+"_speed_kms"])
            side_truth = outer/inner - 1
            q = noisy.quantile([.16, .5, .84]).to_numpy() * 100
            rows.append(dict(geometry=geometry, true_rise=truth, method=method, side=side,
                             true_side_pct=100*side_truth, supported=len(noisy),
                             above_threshold=int((noisy > .5).sum()),
                             noise_free_pct=100*data.get(-1, np.nan),
                             p16_pct=q[0], median_pct=q[1], p84_pct=q[2],
                             median_abs_error_pp=100*(noisy-side_truth).abs().median()))
    return pd.DataFrame(rows)


def main():
    trials = pd.read_csv(ROOT/"trials.csv")
    seeds = set(range(-1, 128))
    if trials.duplicated(GROUP+["seed"]).any() or len(trials) != 8*len(seeds):
        raise ValueError("Expected four conditions, two methods and unique seed records")
    for key, group in trials.groupby(GROUP):
        if set(group.seed) != seeds:
            raise ValueError(f"Incomplete seed records for {key}")
    use = trials.supported
    assert np.isfinite(trials.loc[use, "rise"]).all()
    np.testing.assert_allclose(trials.loc[use, "rise"],
        trials.loc[use, "vouter_kms"]/trials.loc[use, "vhalf_kms"]-1)
    score_trials(trials).to_csv(ROOT/"summary.csv", index=False, float_format="%.8f")
    paired_effects(trials).to_csv(ROOT/"paired.csv", index=False, float_format="%.8f")
    rings = pd.read_csv(ROOT/"rings.csv")
    profiles = pd.read_csv(ROOT/"truth.csv")
    score_halves(trials, rings, profiles).to_csv(ROOT/"halves.csv", index=False, float_format="%.8f")


if __name__ == "__main__":
    main()
