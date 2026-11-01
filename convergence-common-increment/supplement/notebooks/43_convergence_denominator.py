"""Execute the convergence-denominator research gate."""

from pathlib import Path
import sys

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.convergence_denominator import bridge_pwt_levels, denominator_decomposition, window_atlas
from src.data_loader import load_bcl_data, load_penn_world_tables

OUT = ROOT / "output" / "convergence_denominator"
OUT.mkdir(parents=True, exist_ok=True)

bcl = load_bcl_data()
bcl_atlas = window_atlas(bcl, list(range(1950, 2001, 5)), horizon=20)
bcl_atlas.insert(0, "dataset", "BCL")

pwt = load_penn_world_tables()
pwt_rows = []
pwt_country_rows = []
for start in range(1960, 2000, 5):
    end = start + 20
    bridged = bridge_pwt_levels(pwt, start)
    try:
        countries, stats = denominator_decomposition(
            bridged, start, end, level_column="level"
        )
    except ValueError:
        continue
    if stats["countries"] >= 25:
        stats["dataset"] = "PWT-bridged"
        pwt_rows.append(stats)
        countries.insert(0, "dataset", "PWT-bridged")
        countries.insert(1, "start_year", start)
        countries.insert(2, "end_year", end)
        pwt_country_rows.append(countries)

pwt_atlas = pd.DataFrame(pwt_rows)
atlas = pd.concat([bcl_atlas, pwt_atlas], ignore_index=True, sort=False)
atlas.to_csv(OUT / "window_atlas.csv", index=False)
if pwt_country_rows:
    pd.concat(pwt_country_rows, ignore_index=True).to_csv(OUT / "pwt_country_windows.csv", index=False)

eligible = atlas[(atlas.actual_beta < 0) & atlas.denominator_share_of_negative_beta.notna()].copy()
median_share = float(eligible.denominator_share_of_negative_beta.median())
median_attenuation = float(
    (1 - eligible.residual_beta.abs() / eligible.actual_beta.abs()).median()
)
median_switch = float(eligible.growth_quintile_switch_share.median())
gate_pass = bool(len(eligible) >= 8 and median_share >= 0.5 and median_attenuation >= 0.5)

simulation_rows = []
rng = np.random.default_rng(260806)
for draw in range(1000):
    initial = np.exp(rng.normal(0, 0.5, 60))
    final = initial + 20 * 0.015 + rng.normal(0, 0.03, 60)
    sim = pd.DataFrame({
        "country": np.repeat(np.arange(60), 2),
        "year": np.tile([2000, 2020], 60),
        "tfp": np.column_stack([initial, final]).ravel(),
    })
    _, result = denominator_decomposition(sim, 2000, 2020)
    simulation_rows.append(result)
simulation = pd.DataFrame(simulation_rows)
simulation.to_csv(OUT / "common_increment_simulation.csv", index=False)

summary = pd.DataFrame([{
    "eligible_windows": len(eligible),
    "median_denominator_share": median_share,
    "median_residual_beta_attenuation": median_attenuation,
    "median_growth_quintile_switch_share": median_switch,
    "simulation_median_actual_beta": simulation.actual_beta.median(),
    "simulation_median_residual_beta": simulation.residual_beta.median(),
    "gate_pass": gate_pass,
}])
summary.to_csv(OUT / "summary.csv", index=False)

verdict = "PASS — proceed to a standalone convergence-denominator paper" if gate_pass else "FAIL — retain as a companion section to sectoral additivity"
# The expanded-audit paragraph mirrors output/convergence_denominator_paper/;
# update both together if that package is regenerated.
(OUT / "RESULTS.md").write_text(f"""# The convergence denominator

## Gate verdict (superseded pooled screen)

**{verdict}.** This was a discovery gate, not a formal estimate. The original screen pooled overlapping windows and data families. The expanded paper package in `output/convergence_denominator_paper/` supersedes the pooled headline below.

## Results

- Eligible 20-year windows in the original pooled screen: **{len(eligible)}**.
- Original pooled median share of conventional negative beta reproduced by the denominator benchmark: **{median_share:.1%}**. This number is descriptive and should not be quoted as a universal result.
- Median attenuation of beta after removing the benchmark: **{median_attenuation:.1%}**.
- Median share of countries changing growth quintile after the correction: **{median_switch:.1%}**.
- In 1,000 common-increment simulations, the median conventional beta was **{simulation.actual_beta.median():.4f}**, while median residual beta was **{simulation.residual_beta.median():.4f}**.

In the expanded audit, the median denominator share for negative-beta 20-year rolling windows is **119.2% in BCL**, **49.3% for PWT production TFP**, and **48.8% for PWT welfare TFP**. Non-overlapping-window country bootstraps show meaningful regime variation: the denominator component dominates before 1980, opposes convergence in PWT during 1979--1999, and contributes about half after 1999.

## Interpretation

The benchmark is deliberately non-causal. It asks how much apparent percentage convergence is implied by a common absolute increment before invoking diffusion, institutions, or catch-up. PWT paths are anchored to cross-country-comparable `ctfp` at each window start and grown using `rtfpna`; the expanded package also repeats the exercise with welfare-relevant `cwtfp` and `rwtfpna`. BCL is a long-run robustness panel. Ratios above one and negative ratios are retained rather than truncated, since they reveal offsetting residual catch-up and sign reversals.
""")
print(summary.to_string(index=False))
