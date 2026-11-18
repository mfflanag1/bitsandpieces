"""Recompute the paired radial-coverage test using SPARC Tables 1 and 2."""

import argparse
import bisect
import csv
import hashlib
import json
import math
import random
import statistics
import urllib.request
from collections import Counter, defaultdict
from pathlib import Path


ROOT = Path(__file__).resolve().parent
SOURCE = "https://astroweb.case.edu/SPARC/"
TABLES = {
    "SPARC_Lelli2016c.mrt": "5aa0501f6b0d881fa579030e315e7b5b6ef561a5bd3a07472f9929c7e5728243",
    "MassModels_Lelli2016c.mrt": "9108994b12cc401b94a1768beca61c53ec354779385c9c9cc571049f3043244c",
}
REPLICATES = 20000
SEED = 42017


def table_rows(filename, fetch):
    path = ROOT / "data" / filename
    data = urllib.request.urlopen(SOURCE + filename, timeout=30).read() if fetch else path.read_bytes()
    if hashlib.sha256(data).hexdigest() != TABLES[filename]:
        raise ValueError(f"Unexpected release content in {filename}")
    if fetch:
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(data)
    lines = data.decode("ascii").splitlines()
    last_ruler = max(i for i, line in enumerate(lines) if line.startswith("--------"))
    return [line.split() for line in lines[last_ruler + 1:] if line.strip()]


def profile(curve, indices):
    """Rise from half-radius to endpoint, using interpolation on retained rows."""
    end = indices[-1]
    half = curve[end][0] / 2
    radii = [curve[i][0] for i in indices]
    if not radii[0] <= half <= radii[-1]:
        return None
    upper = bisect.bisect_left(radii, half)
    if radii[upper] == half:
        weights = {indices[upper]: 1.0}
    else:
        lower = upper - 1
        fraction = (half - radii[lower]) / (radii[upper] - radii[lower])
        weights = {indices[lower]: 1 - fraction, indices[upper]: fraction}
    v_half = sum(weight * curve[i][1] for i, weight in weights.items())
    v_outer = curve[end][1]
    delta_v = v_outer - v_half
    gradient = {i: -v_outer * w / v_half**2 for i, w in weights.items()}
    gradient[end] = gradient.get(end, 0) + 1 / v_half
    return {
        "v_half_kms": v_half, "v_outer_kms": v_outer,
        "rise_kms": delta_v, "rise_fraction": delta_v / v_half,
    }, gradient


def measure(galaxies, curves):
    counts = Counter()
    rows = []
    for galaxy in galaxies:
        name = galaxy[0]
        inclination = float(galaxy[5])
        quality = int(galaxy[17])
        curve = curves[name]
        assert all(a[0] < b[0] for a, b in zip(curve, curve[1:]))
        assert all(radius > 0 and velocity > 0 and err >= 0 for radius, velocity, err in curve)
        vmax = max(point[1] for point in curve)
        counts["galaxies"] += 1
        if quality > 2:
            continue
        counts["quality_at_most_2"] += 1
        if not 35 <= inclination <= 80:
            continue
        counts["inclination_35_to_80_deg"] += 1
        if not 40 <= vmax <= 100:
            continue
        counts["full_vmax_40_to_100_kms"] += 1
        if len(curve) < 8:
            continue
        counts["eight_or_more_velocity_rows"] += 1
        full = list(range(len(curve)))
        # Table 2 publishes radii to 0.01 kpc. Compare in integer units at the boundary.
        radii_centikpc = [round(point[0] * 100) for point in curve]
        short = [i for i in full if 4 * radii_centikpc[i] <= 3 * radii_centikpc[-1]]
        # Keep both endpoints while discarding alternate interior measurements.
        thin = sorted(set(full[::2] + [full[-1]]))
        if not short:
            continue
        profiles = {label: profile(curve, indices)
                    for label, indices in [("full", full), ("short", short), ("thin", thin)]}
        if any(value is None for value in profiles.values()):
            continue
        counts["both_half_radii_bracketed"] += 1
        row = {
            "galaxy": name, "Q": quality, "Inc_deg": inclination, "vmax_kms": vmax,
            "n_full": len(full), "n_short": len(short), "n_thin": len(thin),
            "r_full_kpc": curve[-1][0], "r_short_kpc": curve[short[-1]][0],
            "radius_ratio": curve[short[-1]][0] / curve[-1][0],
        }
        for label, (values, _) in profiles.items():
            row.update({f"{label}_{key}": value for key, value in values.items()})
        for label in ("short", "thin"):
            for observable in ("rise_fraction", "rise_kms"):
                row[f"{label}_minus_full_{observable}"] = row[f"{label}_{observable}"] - row[f"full_{observable}"]
            g_first = profiles[label][1]
            g_full = profiles["full"][1]
            # Conditional first-order error. A reused measured velocity is one draw.
            variance = sum(((g_first.get(i, 0) - g_full.get(i, 0)) * curve[i][2])**2
                           for i in g_first.keys() | g_full.keys())
            row[f"{label}_minus_full_fraction_se_independent_radii"] = math.sqrt(variance)
        rows.append(row)
    return rows, counts


def percentile95(values):
    limits = statistics.quantiles(values, n=1000, method="inclusive")
    return [limits[24], limits[974]]


def summarize(rows, counts, curves):
    names = [
        "full_rise_fraction", "short_rise_fraction", "thin_rise_fraction",
        "short_minus_full_rise_fraction", "short_minus_full_rise_kms",
        "thin_minus_full_rise_fraction", "thin_minus_full_rise_kms",
    ]
    values = {key: [row[key] for row in rows] for key in names}
    medians = {key: [] for key in names}
    rng = random.Random(SEED)
    for _ in range(REPLICATES):
        sample = rng.choices(range(len(rows)), k=len(rows))
        for key in names:
            medians[key].append(statistics.median(values[key][i] for i in sample))
    measurements = {
        key: {"median": statistics.median(values[key]),
              "galaxy_bootstrap_percentile_95": percentile95(medians[key])}
        for key in names
    }
    return {
        "cut_flow_cumulative": dict(counts),
        "input_velocity_rows": sum(map(len, curves.values())),
        "cohort_velocity_rows": sum(r["n_full"] for r in rows),
        "retained_short_rows": sum(r["n_short"] for r in rows),
        "retained_thin_rows": sum(r["n_thin"] for r in rows),
        "positive_short_minus_full": sum(r["short_minus_full_rise_fraction"] > 0 for r in rows),
        "strongly_rising_full": sum(r["full_rise_fraction"] > 0.5 for r in rows),
        "strongly_rising_short": sum(r["short_rise_fraction"] > 0.5 for r in rows),
        "median_realized_short_over_full_radius": statistics.median(r["radius_ratio"] for r in rows),
        "bootstrap_unit": "galaxy, with paired measurements kept together",
        "bootstrap_replicates": REPLICATES,
        "bootstrap_seed": SEED,
        "measurements": measurements,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="redownload both official tables and check their SHA-256")
    args = parser.parse_args()
    galaxies = table_rows("SPARC_Lelli2016c.mrt", args.fetch)
    curves = defaultdict(list)
    for row in table_rows("MassModels_Lelli2016c.mrt", args.fetch):
        curves[row[0]].append(tuple(map(float, row[2:5])))
    assert {g[0] for g in galaxies} == set(curves)
    rows, counts = measure(galaxies, curves)
    summary = summarize(rows, counts, curves)
    with (ROOT / "paired_curves.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)
    result = json.dumps(summary, indent=2, allow_nan=False) + "\n"
    (ROOT / "summary.json").write_text(result)
    print(result, end="")


if __name__ == "__main__":
    main()
