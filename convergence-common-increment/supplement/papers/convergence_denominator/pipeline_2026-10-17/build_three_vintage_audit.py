#!/usr/bin/env python3
"""Reproduce matched-country PWT 10.0/10.01/11.0 comparisons.

Raw workbooks are read from caller-supplied paths and never copied to output.
The archived ``data/pwt100.xlsx`` is PWT 10.0, despite older paper labels.
"""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import sys

import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from src.convergence_denominator import bridge_pwt_levels, decompose_endpoints, denominator_decomposition  # noqa: E402
from src.data_loader import load_bcl_data, load_penn_world_tables  # noqa: E402

HASHES = {
    "10.0": "1a13ca27ada7bcab29c15430b3fe7f4d6c3cf0d2ee3eef3aed31d0fc0a2085d3",
    "10.01": "bf2b66c5fd8b465870eeab8bbfa3a57e73253a3236a933286259efbbb5fb67a2",
    "11.0": "7b337e94f39dfe304bc459e433f8ce0624496c812707ae0c924888f5142b3ab3",
}
BCL_HASHES = {
    "2.6": "e35e1b91ab4f799b6a10b45050af820237d6f859ea712dc879f276e434024a98",
    "2.7": "0942674fec8ee88929c1bd16f8ddd25ccc4828eaf5c37c9a38a1b3bf497bd28c",
}


def checked(path: Path, version: str) -> Path:
    observed = hashlib.sha256(path.read_bytes()).hexdigest()
    if observed != HASHES[version]:
        raise ValueError(f"PWT {version}: expected {HASHES[version]}, got {observed}")
    return path


def endpoint(frame: pd.DataFrame, start: int, end: int, countries: set[str], ts: str, cs: str):
    panel = bridge_pwt_levels(frame, start, time_series_column=ts,
                              cross_section_column=cs, output_column="level")
    sample, stats = denominator_decomposition(
        panel.loc[panel.country.isin(countries)], start, end, level_column="level")
    if set(sample.country) != countries:
        raise AssertionError(f"Matched-country failure: {start}-{end}")
    if abs(stats["actual_beta"] - stats["denominator_beta"] - stats["residual_beta"]) > 1e-10:
        raise AssertionError("Coefficient identity failed")
    return sample, stats


def paired_differences(endpoints: dict[str, pd.DataFrame], draws: int) -> pd.DataFrame:
    versions = ["10.0", "10.01", "11.0"]
    ordered = {v: endpoints[v].sort_values("country").reset_index(drop=True) for v in versions}
    country_order = ordered[versions[0]].country.tolist()
    if len(country_order) != 60 or any(ordered[v].country.tolist() != country_order for v in versions):
        raise AssertionError("Paired draws require identical ordered 60-country core")
    rng = np.random.default_rng(261013)
    samples = {v: np.empty(draws) for v in versions}
    for draw in range(draws):
        indices = rng.integers(0, 60, 60)
        for version in versions:
            sample = ordered[version].iloc[indices][["country", "initial_level", "final_level"]].copy()
            sample["country"] = [f"draw_{j}" for j in range(60)]
            _, stats = decompose_endpoints(sample, years=20)
            samples[version][draw] = stats["residual_beta"]
    rows = []
    for earlier, later in [("10.0", "10.01"), ("10.01", "11.0"), ("10.0", "11.0")]:
        delta = samples[later] - samples[earlier]
        rows.append({"estimand": f"{later} minus {earlier}", "draws": draws,
                     "p025": np.quantile(delta, .025), "median": np.median(delta),
                     "p975": np.quantile(delta, .975), "prob_ge_zero": np.mean(delta >= 0)})
    return pd.DataFrame(rows)


def figure(rows: pd.DataFrame, output: Path) -> None:
    subset = rows.loc[rows.start_year.eq(1999)]
    categories = [("Production", "expanding"), ("Production", "fixed 60"),
                  ("Welfare", "expanding"), ("Welfare", "fixed 60")]
    fig, ax = plt.subplots(figsize=(8.6, 3.8))
    for version, shift, color, marker in [("10.0", -.14, "#426788", "o"),
                                          ("10.01", 0, "#9b7629", "^"),
                                          ("11.0", .14, "#ad5239", "s")]:
        values, errors = [], []
        for concept, group in categories:
            row = subset.loc[subset.concept.eq(concept) & subset["sample"].eq(group)
                             & subset.version.eq(version)].squeeze()
            values.append(row.residual_beta)
            errors.append(1.96 * row.residual_beta_hc1_se)
        ax.errorbar(np.arange(4) + shift, values, yerr=errors, fmt=marker, color=color,
                    markersize=6, capsize=2, label=f"PWT {version}")
    ax.axhline(0, color="#333333", linewidth=.8)
    ax.set_xticks(range(4), [f"{c}\n{s}" for c, s in categories])
    ax.set_ylabel("Residual beta (annual log-growth slope)")
    ax.set_title("Post-1999 residual beta by PWT release (HC1 intervals)")
    ax.legend(frameon=False, ncol=3)
    ax.grid(axis="y", color="#dddddd", linewidth=.6)
    fig.tight_layout()
    fig.savefig(output, dpi=180)
    plt.close(fig)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pwt1001", type=Path, required=True)
    parser.add_argument("--pwt11", type=Path, required=True)
    parser.add_argument("--bcl27", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--draws", type=int, default=1999)
    args = parser.parse_args()
    paths = {"10.0": ROOT / "data/pwt100.xlsx", "10.01": args.pwt1001, "11.0": args.pwt11}
    frames = {v: load_penn_world_tables(checked(path, v)) for v, path in paths.items()}
    rows = []
    paired = {}
    for concept, ts, cs in [("Production", "tfp", "tfp_cross"),
                            ("Welfare", "tfp_welfare", "tfp_welfare_cross")]:
        early = bridge_pwt_levels(frames["10.0"], 1959, time_series_column=ts,
                                  cross_section_column=cs, output_column="level")
        core, _ = denominator_decomposition(early, 1959, 1979, level_column="level")
        core_set = set(core.country)
        if len(core_set) != 60:
            raise AssertionError(f"Expected fixed 60; got {len(core_set)}")
        for start, end in [(1959, 1979), (1979, 1999), (1999, 2019)]:
            panel = bridge_pwt_levels(frames["10.0"], start, time_series_column=ts,
                                      cross_section_column=cs, output_column="level")
            available, _ = denominator_decomposition(panel, start, end, level_column="level")
            for group, countries in [("expanding", set(available.country)), ("fixed 60", core_set)]:
                for version, frame in frames.items():
                    sample, stats = endpoint(frame, start, end, countries, ts, cs)
                    rows.append({"source": "PWT", "concept": concept, "start_year": start,
                                 "end_year": end, "sample": group, "version": version,
                                 "countries": len(countries),
                                 "mean_absolute_increment": stats["mean_absolute_increment"],
                                 "beta": stats["actual_beta"], "denominator_beta": stats["denominator_beta"],
                                 "residual_beta": stats["residual_beta"],
                                 "residual_beta_hc1_se": stats["residual_beta_hc1_se"],
                                 "denominator_share": stats["denominator_share_of_negative_beta"]})
                    if concept == "Production" and start == 1999 and group == "fixed 60":
                        paired[version] = sample
    output = args.output_dir
    output.mkdir(parents=True, exist_ok=True)
    result = pd.DataFrame(rows)
    result.to_csv(output / "pwt_three_vintage_comparison.csv", index=False)
    bcl_paths = {"2.6": ROOT / "data/bcl_database.xlsx", "2.7": args.bcl27}
    bcl = {}
    for version, path in bcl_paths.items():
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
        if observed != BCL_HASHES[version]:
            raise ValueError(f"BCL {version}: expected {BCL_HASHES[version]}, got {observed}")
        bcl[version] = load_bcl_data(path)
    bcl_countries = set(bcl["2.6"].country)
    if len(bcl_countries) != 23 or "ZE" in bcl_countries:
        raise AssertionError("Unexpected BCL primary country set")
    bcl_rows = []
    for start, end in [(1960, 1980), (1980, 2000), (2000, 2020)]:
        for version, frame in bcl.items():
            sample, stats = denominator_decomposition(
                frame.loc[frame.country.isin(bcl_countries)], start, end, level_column="tfp")
            if set(sample.country) != bcl_countries:
                raise AssertionError(f"Matched BCL failure: {start}-{end} {version}")
            bcl_rows.append({"source": "BCL", "concept": "TFP", "start_year": start,
                             "end_year": end, "sample": "fixed 23", "version": version,
                             "countries": len(bcl_countries),
                             "mean_absolute_increment": stats["mean_absolute_increment"],
                             "beta": stats["actual_beta"], "denominator_beta": stats["denominator_beta"],
                             "residual_beta": stats["residual_beta"],
                             "residual_beta_hc1_se": stats["residual_beta_hc1_se"],
                             "denominator_share": stats["denominator_share_of_negative_beta"]})
    pd.concat([result, pd.DataFrame(bcl_rows)], ignore_index=True).to_csv(
        output / "source_vintage_comparison.csv", index=False)
    paired_differences(paired, args.draws).to_csv(output / "pwt_three_vintage_paired_bootstrap.csv", index=False)
    figure(result, output / "figure_pwt_three_vintages.png")
    print(f"Verified {len(result)} PWT and {len(bcl_rows)} BCL matched-vintage rows; outputs in {output}")


if __name__ == "__main__":
    main()
