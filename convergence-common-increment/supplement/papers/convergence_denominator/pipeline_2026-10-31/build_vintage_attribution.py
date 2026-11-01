#!/usr/bin/env python3
"""Attribute matched-release changes in the fixed-core PWT decomposition to countries and channels.

Companion to ``../pipeline_2026-10-17/build_three_vintage_audit.py``. Raw workbooks are read
from caller-supplied paths, hash-gated, and never copied to output. Production TFP by default (``--concept welfare`` for the welfare concept), the fixed
60-country core defined by PWT 10.0 availability at 1959/1979/1999/2019, windows 1979-1999 and
1999-2019, releases 10.0, 10.01, 11.0.

Exact identities used (x_i = log initial level, w_i = (x_i - xbar) / sum_j (x_j - xbar)^2):
  beta^R = sum_i w_i g^R_i
  beta^R(B) - beta^R(A) = sum_i [w_i^B g_i^{R,B} - w_i^A g_i^{R,A}]                  (country contributions)
                        = sum_i (w_i^B - w_i^A) g_i^{R,A} + sum_i w_i^B (g_i^{R,B} - g_i^{R,A})  (weight vs growth)
Channel split: hybrid endpoints take the start-year ``ctfp`` anchor from one release and the
``rtfpna`` growth ratio from another; ``anchor_only`` and ``growth_only`` are the changes from
switching one channel with the other held at release A, ``interaction`` is the remainder, and the
Shapley columns average the two switching orders.
"""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import sys

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from src.convergence_denominator import (  # noqa: E402
    bridge_pwt_levels,
    common_country_sample,
    decompose_endpoints,
    denominator_decomposition,
)
from src.data_loader import load_penn_world_tables  # noqa: E402

HASHES = {
    "10.0": "1a13ca27ada7bcab29c15430b3fe7f4d6c3cf0d2ee3eef3aed31d0fc0a2085d3",
    "10.01": "bf2b66c5fd8b465870eeab8bbfa3a57e73253a3236a933286259efbbb5fb67a2",
    "11.0": "7b337e94f39dfe304bc459e433f8ce0624496c812707ae0c924888f5142b3ab3",
}
VERSIONS = ["10.0", "10.01", "11.0"]
PAIRS = [("10.0", "10.01"), ("10.01", "11.0"), ("10.0", "11.0")]
WINDOWS = [(1959, 1979), (1979, 1999), (1999, 2019)]
TABLE_WINDOWS = {"1979-1999", "1999-2019"}  # Table 8 shows only the windows discussed in the text
CONCEPTS = {"production": ("tfp", "tfp_cross"), "welfare": ("tfp_welfare", "tfp_welfare_cross")}
TS, CS = CONCEPTS["production"]


def checked(path: Path, version: str) -> Path:
    observed = hashlib.sha256(path.read_bytes()).hexdigest()
    if observed != HASHES[version]:
        raise ValueError(f"PWT {version}: expected {HASHES[version]}, got {observed}")
    return path


def raw_parts(frame: pd.DataFrame, start: int, end: int, countries: list[str]) -> pd.DataFrame:
    """Start-year anchor and growth ratio for each country in one release."""
    sub = frame[frame.country.isin(countries)]
    a = sub[sub.year.eq(start)].set_index("country")[[TS, CS]].rename(columns={TS: "ts0", CS: "anchor"})
    b = sub[sub.year.eq(end)].set_index("country")[[TS]].rename(columns={TS: "ts1"})
    out = a.join(b, how="inner").dropna().sort_index()
    if len(out) != len(countries):
        raise AssertionError(f"Matched-country failure: {start}-{end}, {len(out)} of {len(countries)}")
    out["growth_ratio"] = out.ts1 / out.ts0
    return out


def hybrid_endpoints(frames: dict, anchor_release: str, growth_release: str, start: int, end: int,
                     countries: list[str]) -> pd.DataFrame:
    anchor = raw_parts(frames[anchor_release], start, end, countries)
    growth = raw_parts(frames[growth_release], start, end, countries)
    return pd.DataFrame({
        "country": anchor.index,
        "initial_level": anchor.anchor.to_numpy(),
        "final_level": (anchor.anchor * growth.growth_ratio.reindex(anchor.index)).to_numpy(),
    })


def decompose(endpoints: pd.DataFrame, years: int) -> tuple[pd.DataFrame, dict]:
    sample, stats = decompose_endpoints(endpoints.copy(), years=years)
    sample = sample.set_index("country").sort_index()
    x = sample.log_initial_level
    sample["w"] = (x - x.mean()) / ((x - x.mean()) ** 2).sum()
    if abs((sample.w * sample.residual_log_growth).sum() - stats["residual_beta"]) > 1e-12:
        raise AssertionError("Weight identity failed")
    return sample, stats


def bridged_check(frames: dict, version: str, start: int, end: int, countries: list[str]) -> dict:
    """The audit's own construction, used to assert the hybrid path reproduces it exactly."""
    panel = bridge_pwt_levels(frames[version], start, time_series_column=TS, cross_section_column=CS,
                              output_column="level")
    _, stats = denominator_decomposition(panel[panel.country.isin(countries)], start, end, level_column="level")
    return stats


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pwt1001", type=Path, required=True)
    parser.add_argument("--pwt11", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--draws", type=int, default=1999)
    parser.add_argument("--table-dir", type=Path, default=ROOT / "papers/convergence_denominator/tables")
    parser.add_argument("--concept", choices=sorted(CONCEPTS), default="production",
                        help="TFP concept; manuscript tables are written for production only")
    args = parser.parse_args()
    global TS, CS
    TS, CS = CONCEPTS[args.concept]
    paths = {"10.0": ROOT / "data/pwt100.xlsx", "10.01": args.pwt1001, "11.0": args.pwt11}
    frames = {v: load_penn_world_tables(checked(p, v)) for v, p in paths.items()}
    core = common_country_sample(frames["10.0"], [1959, 1979, 1999, 2019], columns=[TS, CS])
    if len(core) != 60:
        raise AssertionError(f"Expected fixed 60; got {len(core)}")
    out = args.output_dir
    out.mkdir(parents=True, exist_ok=True)

    release_rows, contrib_rows, loo_rows, channel_rows, boot_rows = [], [], [], [], []
    rng = np.random.default_rng(261031)
    for start, end in WINDOWS:
        years = end - start
        samples, stats = {}, {}
        for v in VERSIONS:
            samples[v], stats[v] = decompose(hybrid_endpoints(frames, v, v, start, end, core), years)
            audit = bridged_check(frames, v, start, end, core)
            for key in ["actual_beta", "denominator_beta", "residual_beta", "mean_absolute_increment"]:
                if abs(audit[key] - stats[v][key]) > 1e-12:
                    raise AssertionError(f"Hybrid construction differs from audit: {v} {start} {key}")
            release_rows.append({"window": f"{start}-{end}", "version": v, "countries": stats[v]["countries"],
                                 **{k: stats[v][k] for k in ["mean_absolute_increment", "actual_beta",
                                                             "denominator_beta", "residual_beta",
                                                             "residual_beta_hc1_se"]}})
        # Country bootstrap with identical index draws across releases (within a window).
        base = {v: samples[v].reset_index()[["country", "initial_level", "final_level"]] for v in VERSIONS}
        n_core = len(core)
        index_draws = [rng.integers(0, n_core, n_core) for _ in range(args.draws)]
        for v in VERSIONS:
            inc, den, res, act, failed = [], [], [], [], 0
            for idx in index_draws:
                draw = base[v].iloc[idx].copy()
                draw["country"] = [f"d{j}" for j in range(n_core)]
                try:
                    _, s = decompose_endpoints(draw, years=years)
                except (ValueError, np.linalg.LinAlgError):
                    failed += 1  # e.g. a draw whose common increment makes a benchmark endpoint non-positive
                    continue
                inc.append(s["mean_absolute_increment"]); den.append(s["denominator_beta"]); res.append(s["residual_beta"]); act.append(s["actual_beta"])
            if len(inc) < 0.95 * args.draws:
                raise AssertionError(f"Too many failed bootstrap draws: {failed} of {args.draws} ({start}-{end}, {v})")
            inc, den, res, act = map(np.asarray, (inc, den, res, act))
            boot_rows.append({"window": f"{start}-{end}", "version": v, "draws": args.draws, "successful_draws": len(inc),
                              "actual_beta": stats[v]["actual_beta"],
                              "actual_beta_p025": np.quantile(act, .025), "actual_beta_p975": np.quantile(act, .975),
                              "prob_actual_beta_negative": float(np.mean(act < 0)),
                              "mean_increment": stats[v]["mean_absolute_increment"],
                              "mean_increment_p025": np.quantile(inc, .025), "mean_increment_p975": np.quantile(inc, .975),
                              "prob_mean_increment_positive": float(np.mean(inc > 0)),
                              "denominator_beta": stats[v]["denominator_beta"],
                              "denominator_beta_p025": np.quantile(den, .025), "denominator_beta_p975": np.quantile(den, .975),
                              "residual_beta": stats[v]["residual_beta"],
                              "residual_beta_p025": np.quantile(res, .025), "residual_beta_p975": np.quantile(res, .975),
                              "prob_residual_beta_negative": float(np.mean(res < 0))})
        for a, b in PAIRS:
            A, B = samples[a], samples[b]
            total = stats[b]["residual_beta"] - stats[a]["residual_beta"]
            c = pd.DataFrame({
                "window": f"{start}-{end}", "pair": f"{b} minus {a}", "country": A.index,
                "contribution_residual_beta": (B.w * B.residual_log_growth - A.w * A.residual_log_growth).to_numpy(),
                "weight_change_part": ((B.w - A.w) * A.residual_log_growth).to_numpy(),
                "growth_change_part": (B.w * (B.residual_log_growth - A.residual_log_growth)).to_numpy(),
                "log_initial_A": A.log_initial_level.to_numpy(),
                "d_log_anchor": (B.log_initial_level - A.log_initial_level).to_numpy(),
                "d_actual_growth": (B.actual_log_growth - A.actual_log_growth).to_numpy(),
                "d_residual_growth": (B.residual_log_growth - A.residual_log_growth).to_numpy(),
                "increment_A": ((A.final_level - A.initial_level) / years).to_numpy(),
                "increment_B": ((B.final_level - B.initial_level) / years).to_numpy(),
            })
            if abs(c.contribution_residual_beta.sum() - total) > 1e-12:
                raise AssertionError("Country contributions do not sum to the release difference")
            c["abs_contribution"] = c.contribution_residual_beta.abs()
            c = c.sort_values("abs_contribution", ascending=False)
            c["cumulative_share_of_abs"] = c.abs_contribution.cumsum() / c.abs_contribution.sum()
            contrib_rows.append(c)
            for omitted in core:
                keep = [k for k in core if k != omitted]
                _, sa = decompose(hybrid_endpoints(frames, a, a, start, end, keep), years)
                _, sb = decompose(hybrid_endpoints(frames, b, b, start, end, keep), years)
                loo_rows.append({"window": f"{start}-{end}", "pair": f"{b} minus {a}", "omitted": omitted,
                                 "residual_beta_A": sa["residual_beta"], "residual_beta_B": sb["residual_beta"],
                                 "d_residual_beta": sb["residual_beta"] - sa["residual_beta"],
                                 "denominator_beta_A": sa["denominator_beta"], "denominator_beta_B": sb["denominator_beta"],
                                 "mean_increment_A": sa["mean_absolute_increment"], "mean_increment_B": sb["mean_absolute_increment"]})
            _, anchor_switched = decompose(hybrid_endpoints(frames, b, a, start, end, core), years)
            _, growth_switched = decompose(hybrid_endpoints(frames, a, b, start, end, core), years)
            for key in ["residual_beta", "denominator_beta", "actual_beta", "mean_absolute_increment"]:
                aa, bb = stats[a][key], stats[b][key]
                anchor_only, growth_only = anchor_switched[key] - aa, growth_switched[key] - aa
                channel_rows.append({"window": f"{start}-{end}", "pair": f"{b} minus {a}", "statistic": key,
                                     "release_A": aa, "anchor_B_growth_A": anchor_switched[key],
                                     "anchor_A_growth_B": growth_switched[key], "release_B": bb,
                                     "total_change": bb - aa, "anchor_only": anchor_only, "growth_only": growth_only,
                                     "interaction": bb - aa - anchor_only - growth_only,
                                     "shapley_anchor": 0.5 * (anchor_only + (bb - growth_switched[key])),
                                     "shapley_growth": 0.5 * (growth_only + (bb - anchor_switched[key]))})

    releases = pd.DataFrame(release_rows); contributions = pd.concat(contrib_rows, ignore_index=True)
    loo = pd.DataFrame(loo_rows); channels = pd.DataFrame(channel_rows); boot = pd.DataFrame(boot_rows)
    releases.to_csv(out / f"fixed60_{args.concept}_by_release.csv", index=False)
    contributions.to_csv(out / "country_contributions.csv", index=False)
    loo.to_csv(out / "leave_one_out_release_differences.csv", index=False)
    channels.to_csv(out / "channel_split.csv", index=False)
    boot.to_csv(out / "fixed60_release_bootstrap.csv", index=False)

    # Revision-breadth summary (verified data facts, no attribution of provider motives).
    breadth = []
    for (w, p), g in contributions.groupby(["window", "pair"], sort=False):
        l = loo[(loo.window == w) & (loo.pair == p)]
        breadth.append({"window": w, "pair": p, "total_d_residual_beta": g.contribution_residual_beta.sum(),
                        "weight_change_part": g.weight_change_part.sum(), "growth_change_part": g.growth_change_part.sum(),
                        "countries_with_lower_growth_in_B": int((g.d_actual_growth < 0).sum()),
                        "median_d_actual_growth": g.d_actual_growth.median(), "sd_d_actual_growth": g.d_actual_growth.std(),
                        "corr_d_actual_growth_log_initial": np.corrcoef(g.d_actual_growth, g.log_initial_A)[0, 1],
                        "median_abs_d_log_anchor": g.d_log_anchor.abs().median(), "max_abs_d_log_anchor": g.d_log_anchor.abs().max(),
                        "max_abs_d_log_anchor_country": g.loc[g.d_log_anchor.abs().idxmax(), "country"],
                        "countries_for_half_of_abs_contributions": int((g.cumulative_share_of_abs < 0.5).sum()) + 1,
                        "top1_country": g.country.iloc[0], "top1_contribution": g.contribution_residual_beta.iloc[0],
                        "top2_country": g.country.iloc[1], "top2_contribution": g.contribution_residual_beta.iloc[1],
                        "loo_d_residual_min": l.d_residual_beta.min(), "loo_d_residual_max": l.d_residual_beta.max(),
                        "loo_negative_count": int((l.d_residual_beta < 0).sum()),
                        "loo_residual_A_positive_count": int((l.residual_beta_A > 0).sum()),
                        "loo_residual_B_negative_count": int((l.residual_beta_B < 0).sum())})
    breadth = pd.DataFrame(breadth)
    breadth.to_csv(out / "revision_breadth_summary.csv", index=False)
    if args.concept != "production":
        print(releases.to_string(index=False))
        print(breadth[["window", "pair", "total_d_residual_beta", "weight_change_part", "growth_change_part",
                       "countries_with_lower_growth_in_B", "countries_for_half_of_abs_contributions",
                       "top1_country", "top2_country", "loo_negative_count"]].to_string(index=False))
        print(f"Wrote {args.concept} attribution outputs to {out}; no manuscript tables for this concept")
        return

    # Manuscript tables.
    args.table_dir.mkdir(parents=True, exist_ok=True)
    label = {"residual_beta": r"Residual $\hat\beta^R$", "denominator_beta": r"Denominator $\hat\beta^D$",
             "actual_beta": r"Conventional $\hat\beta$", "mean_absolute_increment": r"Mean increment $\bar\Delta$"}

    def arrow(pair: str) -> str:
        later, earlier = pair.split(" minus ")
        return f"{earlier} $\\to$ {later}"
    lines = [r"\noindent\textit{Panel A. Release differences split by revision channel (fixed 60 countries, production TFP)}\\[2pt]",
             r"\begin{tabular}{llrrrrr}", r"\toprule",
             r"Window & Releases & Statistic & Total & Growth path & Level anchor & Interaction \\", r"\midrule"]
    for (w, p), g in channels.groupby(["window", "pair"], sort=False):
        if p == "11.0 minus 10.0" or w not in TABLE_WINDOWS:
            continue
        first = True
        for key in ["actual_beta", "mean_absolute_increment", "denominator_beta", "residual_beta"]:
            r = g[g.statistic.eq(key)].iloc[0]
            lines.append(f"{w.replace('-', '--') if first else ''} & {arrow(p) if first else ''} & {label[key]} & "
                         f"{r.total_change:+.4f} & {r.growth_only:+.4f} & {r.anchor_only:+.4f} & {r.interaction:+.4f} \\\\")
            first = False
        lines.append(r"\addlinespace")
    lines[-1] = r"\bottomrule"
    lines += [r"\end{tabular}", "", r"\medskip",
              r"\noindent\textit{Panel B. Concentration of the residual-beta difference across countries}\\[2pt]",
              r"\begin{tabular}{llrrrrr}", r"\toprule",
              r"Window & Releases & $\Delta\hat\beta^R$ & Two largest $c_i$ & Half of $\sum|c_i|$ & LOO range & Negative \\", r"\midrule"]
    for r in breadth.itertuples():
        if r.pair == "11.0 minus 10.0" or r.window not in TABLE_WINDOWS:
            continue
        lines.append(f"{r.window.replace('-', '--')} & {arrow(r.pair)} & {r.total_d_residual_beta:+.4f} & "
                     f"{r.top1_country} {r.top1_contribution:+.4f}, {r.top2_country} {r.top2_contribution:+.4f} & "
                     f"{r.countries_for_half_of_abs_contributions:d} & [{r.loo_d_residual_min:+.4f}, {r.loo_d_residual_max:+.4f}] & {r.loo_negative_count:d}/60 \\\\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    (args.table_dir / "vintage_attribution.tex").write_text("\n".join(lines) + "\n")

    # Compact matched-release table (production TFP), reusing the audit's archived rows for the expanding samples.
    audit_csv = Path(__file__).resolve().parent.parent / "pipeline_2026-10-17/pwt_three_vintage_comparison.csv"
    audit = pd.read_csv(audit_csv, dtype={"version": str})
    prod = audit[audit.concept.eq("Production")].copy()
    for r in releases.itertuples():
        start = int(r.window.split("-")[0])
        match = prod[prod.start_year.eq(start) & prod["sample"].eq("fixed 60") & prod.version.eq(r.version)]
        if len(match) != 1:
            raise AssertionError(f"Archived audit row missing or duplicated: {r.window} fixed 60 PWT {r.version}")
        row = match.iloc[0]
        for mine, theirs in [("actual_beta", "beta"), ("denominator_beta", "denominator_beta"), ("residual_beta", "residual_beta")]:
            if abs(getattr(r, mine) - row[theirs]) > 1e-12:
                raise AssertionError(f"Fixed-60 row differs from archived audit: {r.window} {r.version} {mine}")
    boot_idx = boot.set_index(["window", "version"])
    lines = [r"\begin{tabular}{llrrrrrl}", r"\toprule",
             r"Window & Sample & Release & $N$ & $\bar\Delta$ & $\hat\beta$ & $\hat\beta^D$ & $\hat\beta^R$ [95\% interval] \\", r"\midrule"]
    for start, end in [(1959, 1979), (1979, 1999), (1999, 2019)]:
        for sample in ["expanding", "fixed 60"]:
            for i, v in enumerate(VERSIONS):
                match = prod[prod.start_year.eq(start) & prod["sample"].eq(sample) & prod.version.eq(v)]
                if len(match) != 1:
                    raise AssertionError(f"Archived audit row missing or duplicated: {start}-{end} {sample} PWT {v}")
                row = match.iloc[0]
                key = (f"{start}-{end}", v)
                interval = (f" [{boot_idx.loc[key, 'residual_beta_p025']:+.4f}, {boot_idx.loc[key, 'residual_beta_p975']:+.4f}]"
                            if sample == "fixed 60" and key in boot_idx.index else "")
                lines.append(f"{f'{start}--{end}' if (sample == 'expanding' and i == 0) else ''} & "
                             f"{sample if i == 0 else ''} & {v} & {int(row.countries):d} & {row.mean_absolute_increment:+.4f} & "
                             f"{row.beta:+.4f} & {row.denominator_beta:+.4f} & {row.residual_beta:+.4f}{interval} \\\\")
            if not (start == 1999 and sample == "fixed 60"):
                lines.append(r"\addlinespace")
    lines += [r"\bottomrule", r"\end{tabular}"]
    (args.table_dir / "matched_release_production.tex").write_text("\n".join(lines) + "\n")
    print(releases.to_string(index=False))
    print(breadth[["window", "pair", "total_d_residual_beta", "weight_change_part", "growth_change_part",
                   "countries_with_lower_growth_in_B", "countries_for_half_of_abs_contributions",
                   "top1_country", "top2_country", "loo_negative_count"]].to_string(index=False))
    print(f"Wrote attribution outputs to {out} and two tables to {args.table_dir}")


if __name__ == "__main__":
    main()
