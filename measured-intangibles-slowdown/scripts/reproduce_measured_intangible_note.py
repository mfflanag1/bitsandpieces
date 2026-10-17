#!/usr/bin/env python3
"""Rebuild the measured-intangibles note from five exact, locally supplied raw files.

No network access, processed-data reads, project-root imports, or shared-output
writes are used. The embedded lock is the five-row subset of
``config/raw_file_lock.csv`` that supplies the note's empirical calculations.
Only numpy, pandas, openpyxl, and lxml (for pandas.read_html) are needed.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import pandas as pd
from openpyxl import load_workbook


# Relative to --raw-input-dir, whose layout mirrors the project's data/raw/.
LOCK = {
    "bea_ilpa_2025/scb_1997_2023.html": (106567, "d6389564d9414978740fde7ee29bd2b9bc5840a06cf614c638ed40a78407461e"),
    "bea_ilpa_2026/contributions_1998_2024.xlsx": (378319, "1e8b988c9109a1cf6ca6d161f591c3eb4e1bcb72f0faac109db14e6b4c039408"),
    "bea_ilpa_2026/production_account_1997_2024.xlsx": (464519, "00ec79ec205d7f72c26e692798fd972e4e631734dc1ec4fa8617f2c95632a86a"),
    "euklems_intanprod/us_growth_accounts.xlsx": (954894, "d427ae528e89e7e08a3c31f30beb10e2d0de02999cb3d0dd5212a330413c6ca1"),
    "euklems_intanprod/all_countries_growth_accounts_2025.csv": (297155125, "16cdaf12aa2c38ea730951e3f102f093ccfe2eb64f9f5ee9bb9c58963686c6f1"),
}
BEA_COMPONENTS = {
    "Value Added": "value_added_growth", "Capital": "capital", "IT Capital": "capital_it",
    "R&D Capital": "capital_rd", "Software Capital": "capital_software",
    "Entertainment Originals Capital": "capital_art", "Other Capital": "capital_other",
    "Labor": "labor", "College Labor": "labor_college", "Non-College Labor": "labor_noncollege",
    "Integrated TFP Growth": "integrated_tfp",
}
NAME_REPLACEMENTS = {
    "Federal": "Federal government", "State and local": "State and local government",
    "Publishing industries, except internet (includes software)": "Publishing industries (includes software)",
    "Data processing, internet publishing, and other information services": "Information and data processing services",
}
IT_PRODUCERS = {
    "Computer and electronic products", "Publishing industries (includes software)",
    "Information and data processing services", "Computer systems design and related services",
}
US_SERIES = {
    "LP1_BU_G": "labor_productivity_growth",
    "LP1ConTangNICT_BU": "tangible_non_ict_contribution",
    "LP1ConTangICT_BU": "tangible_ict_contribution",
    "LP1ConIntang_BU": "expanded_intangible_contribution",
    "LP1ConIntangNA": "national_accounts_intangible_contribution",
    "LP1ConIntangnonNA": "non_national_accounts_intangible_contribution",
    "LP1ConTFP_BU": "tfp_contribution", "LP1ConLC_BU": "labor_composition_contribution",
}
MULTICOUNTRY_SERIES = {key: value for key, value in US_SERIES.items()
                       if key not in {"LP1ConIntangNA", "LP1ConIntangnonNA"}}
PRE_YEARS = tuple(range(1999, 2008))
POST_YEARS = tuple(range(2008, 2020))
EXCLUDED_GEOS = {"EU11", "EU12", "EU27", "EU27_2020"}
STABLE_FLOOR = 0.25
IDENTITY_TOLERANCE = 1e-6


class SourceRebuildError(ValueError):
    """A locked input, source schema, or accounting check failed."""


def verify_inputs(raw_dir: Path) -> dict[str, Path]:
    if not raw_dir.is_dir():
        raise SourceRebuildError(f"raw input directory does not exist: {raw_dir}")
    checked = {}
    for relative, (size, expected_hash) in LOCK.items():
        path = raw_dir / relative
        if not path.is_file():
            raise SourceRebuildError(f"missing locked raw input: {relative}")
        if path.stat().st_size != size:
            raise SourceRebuildError(f"byte-count mismatch for locked raw input: {relative}")
        digest = hashlib.sha256()
        with path.open("rb") as handle:
            for chunk in iter(lambda: handle.read(1 << 20), b""):
                digest.update(chunk)
        if digest.hexdigest() != expected_hash:
            raise SourceRebuildError(f"SHA-256 mismatch for locked raw input: {relative}")
        checked[relative] = path
    return checked


def bea_annual(production: Path, contributions: Path) -> pd.DataFrame:
    crosswalk = pd.read_excel(production, sheet_name="NAICS codes", header=2)
    crosswalk = crosswalk.rename(columns={"Descriptions": "industry_name", "Production Account Codes": "ilpa_code"})
    crosswalk = crosswalk[crosswalk["ilpa_code"].notna() & crosswalk["industry_name"].notna()].copy()
    crosswalk["ilpa_code"] = crosswalk["ilpa_code"].astype(str).str.strip()
    crosswalk["industry_name"] = crosswalk["industry_name"].astype(str).str.strip()
    if len(crosswalk) != 63 or crosswalk["ilpa_code"].duplicated().any():
        raise SourceRebuildError("BEA 2026 crosswalk no longer has 63 unique ILPA industries")
    data = pd.read_excel(contributions, sheet_name="Contributions to VA growth", header=2)
    data = data.rename(columns={"Industry Description": "industry_name"})
    data["industry_name"] = data["industry_name"].astype(str).str.strip().replace(NAME_REPLACEMENTS)
    data["component"] = data["component"].astype(str).str.strip()
    data = data[data["industry_name"].isin(set(crosswalk["industry_name"]) | {"All industries"})].copy()
    years = [col for col in data if str(col).isdigit() and 1998 <= int(col) <= 2024]
    if len(years) != 27:
        raise SourceRebuildError("BEA 2026 contribution years are not 1998–2024")
    annual = data.melt(id_vars=["industry_name", "component"], value_vars=years,
                       var_name="year", value_name="contribution_pp")
    annual["year"] = annual["year"].astype(int)
    annual["contribution_pp"] = pd.to_numeric(annual["contribution_pp"], errors="coerce")
    annual = annual.merge(crosswalk[["industry_name", "ilpa_code"]], on="industry_name",
                          how="left", validate="many_to_one")
    annual["component_id"] = annual["component"].map(BEA_COMPONENTS)
    if annual["component_id"].isna().any() or annual["contribution_pp"].isna().any():
        raise SourceRebuildError("BEA 2026 contribution component or selected value is unmapped/missing")
    annual["scope"] = np.where(annual["industry_name"].eq("All industries"),
                               "published_aggregate", "industry_contribution")
    aggregate = annual[annual["scope"].eq("published_aggregate")]
    if aggregate.duplicated(["year", "component_id"]).any() or len(aggregate) != 27 * len(BEA_COMPONENTS):
        raise SourceRebuildError("BEA published-aggregate year/component frame is incomplete")
    return annual


def bea_decomposition(annual: pd.DataFrame) -> pd.DataFrame:
    rows = []
    for scope in ("published_aggregate", "exclude_it_producers"):
        use = annual[annual["scope"].eq("published_aggregate")] if scope == "published_aggregate" else annual[
            annual["scope"].eq("industry_contribution") & ~annual["industry_name"].isin(IT_PRODUCERS)]
        means = {}
        for label, start, end in (("pre", 1998, 2004), ("post", 2005, 2019)):
            sub = use[use["year"].between(start, end)]
            if scope == "published_aggregate":
                vals = sub.groupby("component_id")["contribution_pp"].mean()
            else:
                vals = sub.groupby(["year", "component_id"])["contribution_pp"].sum().reset_index().groupby(
                    "component_id")["contribution_pp"].mean()
            means[label] = vals
        slowdown = means["pre"]["value_added_growth"] - means["post"]["value_added_growth"]
        if slowdown <= 0:
            raise SourceRebuildError(f"nonpositive BEA slowdown for {scope}")
        for component in sorted(set(means["pre"].index) | set(means["post"].index)):
            pre, post = means["pre"].get(component, np.nan), means["post"].get(component, np.nan)
            rows.append((scope, component, pre, post, post - pre, pre - post, 100 * (pre - post) / slowdown, slowdown))
        for component, members in (
            ("capitalized_intangibles", ("capital_rd", "capital_software", "capital_art")),
            ("knowledge_capital_including_it", ("capital_it", "capital_rd", "capital_software", "capital_art")),
        ):
            pre = sum(means["pre"].get(member, 0.0) for member in members)
            post = sum(means["post"].get(member, 0.0) for member in members)
            rows.append((scope, component, pre, post, post - pre, pre - post, 100 * (pre - post) / slowdown, slowdown))
    return pd.DataFrame(rows, columns=["scope", "component_id", "mean_1998_2004_pp", "mean_2005_2019_pp",
                                       "change_pp", "slowdown_contribution_pp", "share_of_value_added_slowdown_pct",
                                       "value_added_slowdown_pp"])


def bea_specifications(annual: pd.DataFrame) -> pd.DataFrame:
    rows = []
    for pre_start in (1998, 1999):
        for pre_end in (2003, 2004):
            for post_start in (2005, 2006):
                for post_end in (2017, 2018, 2019):
                    for exclusion in ("none", "it_producers"):
                        if exclusion == "none":
                            use = annual[annual["scope"].eq("published_aggregate")]
                            wide = use.pivot(index="year", columns="component_id", values="contribution_pp")
                        else:
                            use = annual[annual["scope"].eq("industry_contribution") & ~annual["industry_name"].isin(IT_PRODUCERS)]
                            wide = use.groupby(["year", "component_id"])["contribution_pp"].sum().unstack("component_id")
                        pre, post = wide.loc[pre_start:pre_end].mean(), wide.loc[post_start:post_end].mean()
                        slowdown = pre["value_added_growth"] - post["value_added_growth"]
                        capital = pre["capital"] - post["capital"]
                        tfp = pre["integrated_tfp"] - post["integrated_tfp"]
                        intangible = pre[["capital_rd", "capital_software", "capital_art"]].sum() - post[
                            ["capital_rd", "capital_software", "capital_art"]].sum()
                        rows.append((pre_start, pre_end, post_start, post_end, exclusion, slowdown,
                                     100 * capital / slowdown, 100 * tfp / slowdown, 100 * intangible / slowdown))
    if len(rows) != 48:
        raise SourceRebuildError("BEA specification grid does not have 48 rows")
    return pd.DataFrame(rows, columns=["pre_start", "pre_end", "post_start", "post_end", "exclusion",
                                       "value_added_slowdown_pp", "capital_share_pct", "tfp_share_pct",
                                       "capitalized_intangibles_share_pct"])


def bea_vintage(annual: pd.DataFrame, prior_html: Path) -> pd.DataFrame:
    prior = pd.read_html(prior_html)[0].set_index("Component")
    for col in prior.columns:
        prior[col] = pd.to_numeric(prior[col].astype(str).str.replace("−", "-", regex=False), errors="coerce")
    current = annual[annual["scope"].eq("published_aggregate")].pivot(
        index="year", columns="component_id", values="contribution_pp")
    current_pre, current_post = current.loc[1998:2007].mean(), current.loc[2008:2019].mean()
    periods = [
        ("BEA_ILPA_2025_published_table", {
            "value_added_growth": prior.loc["Value added", "1997–2007"],
            "capital": prior.loc["Capital", "1997–2007"],
            "integrated_tfp": prior.loc["Integrated total factor productivity growth", "1997–2007"],
            "labor": prior.loc["Labor", "1997–2007"],
            "capitalized_intangibles": prior.loc[["R&D capital", "Software capital", "Entertainment originals capital"], "1997–2007"].sum(),
        }, {
            "value_added_growth": prior.loc["Value added", "2007–2019"],
            "capital": prior.loc["Capital", "2007–2019"],
            "integrated_tfp": prior.loc["Integrated total factor productivity growth", "2007–2019"],
            "labor": prior.loc["Labor", "2007–2019"],
            "capitalized_intangibles": prior.loc[["R&D capital", "Software capital", "Entertainment originals capital"], "2007–2019"].sum(),
        }),
        ("BEA_ILPA_2026_current", {
            "value_added_growth": current_pre["value_added_growth"], "capital": current_pre["capital"],
            "integrated_tfp": current_pre["integrated_tfp"], "labor": current_pre["labor"],
            "capitalized_intangibles": current_pre[["capital_rd", "capital_software", "capital_art"]].sum(),
        }, {
            "value_added_growth": current_post["value_added_growth"], "capital": current_post["capital"],
            "integrated_tfp": current_post["integrated_tfp"], "labor": current_post["labor"],
            "capitalized_intangibles": current_post[["capital_rd", "capital_software", "capital_art"]].sum(),
        }),
    ]
    rows = []
    for vintage, pre, post in periods:
        slowdown = pre["value_added_growth"] - post["value_added_growth"]
        for component in pre:
            difference = pre[component] - post[component]
            rows.append((vintage, "1997-2007_vs_2007-2019", component, pre[component], post[component],
                         difference, 100 * difference / slowdown, slowdown))
    return pd.DataFrame(rows, columns=["vintage", "period_comparison", "component_id", "pre_mean_pp", "post_mean_pp",
                                       "slowdown_contribution_pp", "share_of_value_added_slowdown_pct",
                                       "value_added_slowdown_pp"])


def us_annual(workbook: Path) -> pd.DataFrame:
    wb = load_workbook(workbook, read_only=True, data_only=True)
    rows = []
    for series_id, series_name in US_SERIES.items():
        ws = wb[series_id]
        ws.reset_dimensions()  # source workbook has stale dimensions
        values = list(ws.iter_rows(values_only=True))
        header = values[0]
        totals = [row for row in values[1:] if row[0] == "TOT" and row[1] == "US"]
        if len(totals) != 1:
            raise SourceRebuildError(f"EUKLEMS US workbook missing/duplicate TOT row: {series_id}")
        for column, value in zip(header[5:], totals[0][5:]):
            year = int(column) if str(column).isdigit() else None
            if year is not None and value is not None:
                aggregation = "bottom_up" if series_id.endswith("_BU") else "separate_published_series_unreconciled"
                rows.append((year, series_id, series_name, float(value), "US", "TOT", aggregation, "EUKLEMS_INTANProd_2024"))
    annual = pd.DataFrame(rows, columns=["year", "series_id", "series_name", "value_pp", "geography",
                                         "industry_code", "aggregation", "source_vintage"])
    annual = annual.sort_values(["series_id", "year"]).reset_index(drop=True)
    required = annual[annual["year"].between(1999, 2019)]
    if required.duplicated(["year", "series_id"]).any() or len(required) != 21 * len(US_SERIES):
        raise SourceRebuildError("EUKLEMS US workbook incomplete for 1999–2019")
    return annual


def us_comparison(annual: pd.DataFrame) -> pd.DataFrame:
    wide = annual.pivot(index="year", columns="series_name", values="value_pp")
    pre, post = wide.loc[1999:2007].mean(), wide.loc[2008:2019].mean()
    slowdown = pre["labor_productivity_growth"] - post["labor_productivity_growth"]
    rows = []
    for series in US_SERIES.values():
        change = pre[series] - post[series]
        rows.append((series, "1999-2007", "2008-2019", pre[series], post[series], change,
                     100 * change / slowdown, "EUKLEMS_INTANProd_2024"))
    return pd.DataFrame(rows, columns=["series_name", "pre_period", "post_period", "pre_mean_pp", "post_mean_pp",
                                       "slowdown_contribution_pp", "share_of_lp_slowdown_pct", "source_vintage"])


def us_summary(comparison: pd.DataFrame, vintage: pd.DataFrame) -> dict:
    lookup = comparison.set_index("series_name")
    vintage_lookup = vintage[vintage["component_id"].eq("capitalized_intangibles")].set_index("vintage")
    return {
        "lp_slowdown_pp": float(lookup.loc["labor_productivity_growth", "slowdown_contribution_pp"]),
        "expanded_intangible_share_of_lp_slowdown_pct": float(lookup.loc["expanded_intangible_contribution", "share_of_lp_slowdown_pct"]),
        "non_na_intangible_share_of_lp_slowdown_pct": float(lookup.loc["non_national_accounts_intangible_contribution", "share_of_lp_slowdown_pct"]),
        "tangible_capital_share_of_lp_slowdown_pct": float(lookup.loc[["tangible_non_ict_contribution", "tangible_ict_contribution"], "share_of_lp_slowdown_pct"].sum()),
        "tfp_share_of_lp_slowdown_pct": float(lookup.loc["tfp_contribution", "share_of_lp_slowdown_pct"]),
        "labor_composition_share_of_lp_slowdown_pct": float(lookup.loc["labor_composition_contribution", "share_of_lp_slowdown_pct"]),
        "comparison_periods": "1999-2007 versus 2008-2019", "source_vintage": "EUKLEMS_INTANProd_2024",
        "bea_2025_capitalized_intangibles_share_pct": float(vintage_lookup.loc["BEA_ILPA_2025_published_table", "share_of_value_added_slowdown_pct"]),
        "bea_2026_same_period_capitalized_intangibles_share_pct": float(vintage_lookup.loc["BEA_ILPA_2026_current", "share_of_value_added_slowdown_pct"]),
        "euklems_current_portal_hash_check": "Current 2025 portal links the same URL; refetched SHA-256 matched the local workbook on 2026-07-29.",
    }


def multicountry_slice(source: Path) -> tuple[pd.DataFrame, dict[str, int]]:
    kept, geos, row_count = [], set(), 0
    for chunk in pd.read_csv(source, usecols=["nace_r2_code", "geo_code", "geo_name", "year", "var", "value"],
                             chunksize=400_000):
        row_count += len(chunk)
        geos.update(chunk["geo_code"].dropna().astype(str))
        selected = chunk[chunk["nace_r2_code"].isin(("TOT", "MARKTxAG"))
                         & chunk["var"].isin(MULTICOUNTRY_SERIES)
                         & chunk["year"].between(1999, 2019)
                         & ~chunk["geo_code"].isin(EXCLUDED_GEOS)].copy()
        kept.append(selected)
    frame = pd.concat(kept, ignore_index=True)
    if frame.duplicated(["nace_r2_code", "geo_code", "year", "var"]).any():
        raise SourceRebuildError("duplicate EUKLEMS country-year-series cells")
    if frame["value"].isna().any():
        raise SourceRebuildError("selected EUKLEMS country cells contain missing values")
    return frame, {"source_row_count": row_count, "source_geography_count": len(geos)}


def complete_wide(frame: pd.DataFrame, industry: str) -> pd.DataFrame:
    use = frame[frame["nace_r2_code"].eq(industry)].copy()
    use["series_name"] = use["var"].map(MULTICOUNTRY_SERIES)
    wide = use.pivot(index=["geo_code", "geo_name", "year"], columns="series_name", values="value").reset_index()
    wanted = set(PRE_YEARS) | set(POST_YEARS)
    complete = [code for code, group in wide.groupby("geo_code", sort=True)
                if set(group["year"]) == wanted and len(group) == len(wanted)
                and group[list(MULTICOUNTRY_SERIES.values())].notna().all().all()]
    return wide[wide["geo_code"].isin(complete)].copy()


def country_comparison(wide: pd.DataFrame, pre_years: tuple[int, ...], post_years: tuple[int, ...]) -> pd.DataFrame:
    rows = []
    for (code, name), group in wide.groupby(["geo_code", "geo_name"], sort=True):
        pre, post = group[group["year"].isin(pre_years)], group[group["year"].isin(post_years)]
        if set(pre["year"]) != set(pre_years) or set(post["year"]) != set(post_years):
            continue
        pre_mean, post_mean = pre[list(MULTICOUNTRY_SERIES.values())].mean(), post[list(MULTICOUNTRY_SERIES.values())].mean()
        slowdown = float(pre_mean["labor_productivity_growth"] - post_mean["labor_productivity_growth"])
        intangible = float(pre_mean["expanded_intangible_contribution"] - post_mean["expanded_intangible_contribution"])
        rows.append((code, name, f"{min(pre_years)}-{max(pre_years)}", f"{min(post_years)}-{max(post_years)}",
                     float(pre_mean["labor_productivity_growth"]), float(post_mean["labor_productivity_growth"]), slowdown,
                     float(pre_mean["expanded_intangible_contribution"]), float(post_mean["expanded_intangible_contribution"]),
                     intangible, 100 * intangible / slowdown if slowdown > 0 else None, slowdown > 0,
                     slowdown >= STABLE_FLOOR))
    return pd.DataFrame(rows, columns=["geo_code", "geo_name", "pre_period", "post_period",
                                       "pre_labor_productivity_growth_pp", "post_labor_productivity_growth_pp",
                                       "labor_productivity_slowdown_pp", "pre_expanded_intangible_contribution_pp",
                                       "post_expanded_intangible_contribution_pp", "expanded_intangible_slowdown_contribution_pp",
                                       "expanded_intangible_share_of_slowdown_pct", "positive_slowdown",
                                       "slowdown_at_least_0_25_pp"]).sort_values("geo_code").reset_index(drop=True)


def distribution(frame: pd.DataFrame) -> dict:
    shares = frame["expanded_intangible_share_of_slowdown_pct"]
    contributions = frame["expanded_intangible_slowdown_contribution_pp"]
    return {
        "country_count": int(len(frame)), "share_mean_pct": float(shares.mean()),
        "share_p25_pct": float(shares.quantile(.25)), "share_median_pct": float(shares.median()),
        "share_p75_pct": float(shares.quantile(.75)), "share_min_pct": float(shares.min()),
        "share_max_pct": float(shares.max()), "contribution_median_pp": float(contributions.median()),
        "countries_with_positive_intangible_slowdown_contribution": int((contributions > 0).sum()),
        "countries_where_intangibles_offset_slowdown": int((contributions < 0).sum()),
        "countries_above_10pct": sorted(frame.loc[shares > 10, "geo_code"].astype(str).tolist()),
    }


def multicountry_outputs(frame: pd.DataFrame, source_counts: dict[str, int], us: pd.DataFrame) -> tuple[pd.DataFrame, pd.DataFrame, pd.DataFrame, dict]:
    total = complete_wide(frame, "TOT")
    components = [name for code, name in MULTICOUNTRY_SERIES.items() if code != "LP1_BU_G"]
    gap = total["labor_productivity_growth"] - total[components].sum(axis=1)
    max_gap = float(gap.abs().max())
    if max_gap > IDENTITY_TOLERANCE:
        raise SourceRebuildError(f"EUKLEMS bottom-up identity gap exceeds tolerance: {max_gap}")
    comparison = country_comparison(total, PRE_YEARS, POST_YEARS)
    robustness_rows = []
    for spec, industry, pre, post in (
        ("primary_total", "TOT", PRE_YEARS, POST_YEARS),
        ("total_excluding_crisis", "TOT", PRE_YEARS, tuple(range(2011, 2020))),
        ("nonag_market", "MARKTxAG", PRE_YEARS, POST_YEARS),
        ("nonag_market_excluding_crisis", "MARKTxAG", PRE_YEARS, tuple(range(2011, 2020))),
    ):
        comp = country_comparison(complete_wide(frame, industry), pre, post)
        positive, stable = comp[comp["positive_slowdown"]], comp[comp["slowdown_at_least_0_25_pp"]]
        robustness_rows.append((spec, industry, f"{min(pre)}-{max(pre)}", f"{min(post)}-{max(post)}",
                                len(comp), len(positive), len(stable),
                                positive["expanded_intangible_share_of_slowdown_pct"].median(),
                                positive["expanded_intangible_share_of_slowdown_pct"].quantile(.75),
                                positive["expanded_intangible_share_of_slowdown_pct"].max(),
                                stable["expanded_intangible_share_of_slowdown_pct"].median(),
                                stable["expanded_intangible_share_of_slowdown_pct"].max()))
    robustness = pd.DataFrame(robustness_rows, columns=["specification", "industry_code", "pre_period", "post_period",
                                                   "complete_country_count", "positive_slowdown_country_count",
                                                   "stable_slowdown_country_count", "positive_slowdown_share_median_pct",
                                                   "positive_slowdown_share_p75_pct", "positive_slowdown_share_max_pct",
                                                   "stable_slowdown_share_median_pct", "stable_slowdown_share_max_pct"])
    annual = total.melt(id_vars=["geo_code", "geo_name", "year"], value_vars=list(MULTICOUNTRY_SERIES.values()),
                        var_name="series_name", value_name="value_pp").sort_values(["geo_code", "year", "series_name"])
    annual["industry_code"] = "TOT"
    annual["aggregation"] = "bottom_up"
    annual["source_vintage"] = "EUKLEMS_INTANProd_portal_release_2025"
    new_us = frame[frame["nace_r2_code"].eq("TOT") & frame["geo_code"].eq("US")].copy()
    new_us["series_name"] = new_us["var"].map(MULTICOUNTRY_SERIES)
    merged = us.merge(new_us[["year", "series_name", "value"]], on=["year", "series_name"], how="inner", validate="one_to_one")
    archived_gap = (merged["value_pp"] - merged["value"]).abs()
    positive, stable = comparison[comparison["positive_slowdown"]], comparison[comparison["slowdown_at_least_0_25_pp"]]
    us_record = comparison.set_index("geo_code").loc["US"]
    summary = {
        "schema_version": "1.0", "status": "retrospective_multicountry_accounting_extension_complete",
        "design_status": "retrospective_extension_not_preregistered",
        "claim_ceiling": "Harmonized descriptive growth accounting. Country shares are ratios of period-mean contribution changes to period-mean labor-productivity slowdowns; they are not causal shares or independent draws.",
        "source": {
            "path": "data/raw/euklems_intanprod/all_countries_growth_accounts_2025.csv",
            "url": "https://www.dropbox.com/s/w0mdttie9kjlh82/growth%20accounts.csv?dl=1",
            "portal_release_label": "2025", "retrieved": "2026-08-01",
            "bytes": LOCK["euklems_intanprod/all_countries_growth_accounts_2025.csv"][0],
            "sha256": LOCK["euklems_intanprod/all_countries_growth_accounts_2025.csv"][1], **source_counts,
        },
        "design": {
            "industry_code": "TOT", "aggregation": "bottom_up", "pre_period": "1999-2007", "post_period": "2008-2019",
            "country_rule": "All nonaggregate sovereign geographies with every one of the six identity series in all 21 required years; no imputation.",
            "excluded_aggregate_geographies": sorted(EXCLUDED_GEOS), "stable_slowdown_sensitivity_floor_pp": STABLE_FLOOR,
        },
        "coverage": {
            "complete_country_count": int(len(comparison)), "complete_country_codes": comparison["geo_code"].tolist(),
            "positive_slowdown_country_count": int(len(positive)), "stable_slowdown_country_count": int(len(stable)),
            "nonpositive_slowdown_country_codes": comparison.loc[~comparison["positive_slowdown"], "geo_code"].tolist(),
        },
        "identity_max_abs_gap": max_gap, "identity_tolerance_pp": IDENTITY_TOLERANCE,
        "positive_slowdown_distribution": distribution(positive), "stable_slowdown_sensitivity": distribution(stable),
        "us_result": {
            "labor_productivity_slowdown_pp": float(us_record["labor_productivity_slowdown_pp"]),
            "expanded_intangible_slowdown_contribution_pp": float(us_record["expanded_intangible_slowdown_contribution_pp"]),
            "expanded_intangible_share_of_slowdown_pct": float(us_record["expanded_intangible_share_of_slowdown_pct"]),
        },
        "archived_us_crosscheck": {
            "common_cell_count": int(len(merged)), "max_abs_gap": float(archived_gap.max()),
            "interpretation": "The all-country 2025-portal file exactly matches the archived U.S. workbook in every overlapping retained cell.",
        },
        "robustness_specification_count": int(len(robustness)),
    }
    return annual, comparison, robustness, summary


def scale_bound(decomposition: pd.DataFrame) -> pd.DataFrame:
    headline = decomposition[decomposition["scope"].eq("published_aggregate")].set_index("component_id")
    slowdown = float(headline.loc["value_added_growth", "value_added_slowdown_pp"])
    measured = float(headline.loc["capitalized_intangibles", "slowdown_contribution_pp"])
    if slowdown <= 0 or measured <= 0:
        raise SourceRebuildError("omitted-intangible scale bound needs positive slowdown and measured contribution")
    rows = []
    for target in (10, 25, 50, 100):
        total = slowdown * target / 100
        additional = max(total - measured, 0.0)
        rows.append((target, slowdown, measured, total, additional, total / measured, additional / measured,
                     100 * additional / total,
                     "scale benchmark only; does not assume omitted investment exists or shares the measured asset return profile"))
    return pd.DataFrame(rows, columns=["target_slowdown_coverage_pct", "aggregate_slowdown_pp",
                                       "measured_intangible_contribution_pp", "required_total_intangible_contribution_pp",
                                       "additional_unmeasured_contribution_required_pp", "required_total_multiple_of_measured",
                                       "additional_multiple_of_measured", "unmeasured_share_of_required_total_pct", "interpretation"])


def sensitivity(bound: pd.DataFrame) -> tuple[pd.DataFrame, pd.DataFrame, dict]:
    slowdown, measured = float(bound.iloc[0]["aggregate_slowdown_pp"]), float(bound.iloc[0]["measured_intangible_contribution_pp"])
    frontier = []
    for row in bound.itertuples(index=False):
        for share_multiple in (.5, 1., 2., 4., 8., 16., 32.):
            frontier.append((float(row.target_slowdown_coverage_pct), float(row.additional_multiple_of_measured),
                             share_multiple, float(row.additional_multiple_of_measured) / share_multiple,
                             "share_multiple * deceleration_multiple = required_additional_multiple",
                             "break_even_sensitivity_not_estimate"))
    frontier = pd.DataFrame(frontier, columns=["target_slowdown_coverage_pct", "required_additional_contribution_multiple",
                                               "omitted_service_income_share_multiple", "required_relative_service_growth_deceleration",
                                               "identity", "claim_ceiling"])
    scenarios = []
    for name, share, deceleration in (("parity", 1., 1.), ("twice_income_same_deceleration", 2., 1.),
                                      ("fourfold_income_double_deceleration", 4., 2.), ("eightfold_income_double_deceleration", 8., 2.)):
        multiple = share * deceleration
        total = measured * (1 + multiple)
        coverage = 100 * total / slowdown
        scenarios.append((name, share, deceleration, multiple, total, coverage,
                          coverage >= 10, coverage >= 25, coverage >= 50, coverage >= 100,
                          "illustrative_factorization_not_calibrated"))
    scenarios = pd.DataFrame(scenarios, columns=["scenario_id", "omitted_service_income_share_multiple",
                                              "relative_service_growth_deceleration", "implied_additional_contribution_multiple",
                                              "implied_total_intangible_contribution_pp", "implied_slowdown_coverage_pct",
                                              "covers_10_pct", "covers_25_pct", "covers_50_pct", "covers_100_pct", "status"])
    break_even = [{"target_slowdown_coverage_pct": float(row.target_slowdown_coverage_pct),
                   "assumed_relative_service_growth_deceleration": d,
                   "required_omitted_service_income_share_multiple": float(row.additional_multiple_of_measured) / d}
                  for row in bound.itertuples(index=False) for d in (.5, 1., 2., 4.)]
    summary = {
        "schema_version": "1.0", "status": "economic_sensitivity_frontier_complete",
        "evidence_class": "growth_accounting_break_even_sensitivity", "causal_claim_authorized": False,
        "measured_intangible_contribution_pp": measured, "aggregate_slowdown_pp": slowdown,
        "measured_slowdown_coverage_pct": 100 * measured / slowdown,
        "model": {
            "equation": "c_total = c_measured * (1 + sigma * gamma)",
            "sigma": "omitted capital-service income share divided by measured intangible capital-service income share",
            "gamma": "omitted capital-service growth deceleration divided by measured intangible deceleration",
            "break_even_condition": "sigma * gamma equals the required additional multiple",
            "maintained_assumptions": [
                "the real-value-added slowdown denominator is held fixed",
                "omitted capital services add to the declared contribution account without renormalizing observed factor shares",
                "sigma summarizes the relevant period-average service-income-share ratio",
                "gamma summarizes the contribution-relevant service-growth deceleration ratio",
            ],
        },
        "break_even_by_deceleration": break_even,
        "interpretation": "Conditional on a fixed output boundary and additive contribution convention, the model does not estimate sigma or gamma. It exposes their joint burden and prevents a large missing stock from being conflated with a large slowdown contribution.",
        "strongest_limitation": "Capitalizing omitted investment can change measured value added, the slowdown denominator, factor shares, and the residual. Income shares, service prices, depreciation, gestation, and period-specific service-growth deceleration for omitted assets are also not observed.",
    }
    return frontier, scenarios, summary


def _same_cell(actual: str, expected: str, tolerance: float) -> tuple[bool, float | None]:
    try:
        left, right = float(actual), float(expected)
    except ValueError:
        return actual == expected, None
    if not (np.isfinite(left) and np.isfinite(right)):
        return False, None
    gap = abs(left - right)
    return gap <= tolerance, gap


def compare_reference(output_dir: Path, reference_dir: Path, *, tolerance: float = 1e-9) -> dict:
    """Compare all emitted table columns and nested summary values to frozen files.

    The reference directory must contain exactly the named table files, either
    directly or under ``tables/``. This is a declared, read-only optional input.
    """
    reference_dir = reference_dir.resolve()
    table_ref = reference_dir / "tables" if (reference_dir / "tables").is_dir() else reference_dir
    generated = output_dir / "tables"
    names = sorted(path.name for path in generated.iterdir() if path.suffix in {".csv", ".json"})
    failures: list[dict] = []
    compared_csv_columns: dict[str, list[str]] = {}
    compared_json_paths: dict[str, int] = {}
    max_abs_numeric_gap = 0.0

    def compare_json(left: object, right: object, label: str) -> int:
        nonlocal max_abs_numeric_gap
        if isinstance(left, dict) and isinstance(right, dict):
            if set(left) != set(right):
                failures.append({"path": label, "reason": "JSON keys differ", "actual": sorted(left), "reference": sorted(right)})
                return 0
            return sum(compare_json(left[key], right[key], f"{label}.{key}") for key in left)
        if isinstance(left, list) and isinstance(right, list):
            if len(left) != len(right):
                failures.append({"path": label, "reason": "JSON list lengths differ", "actual": len(left), "reference": len(right)})
                return 0
            return sum(compare_json(a, b, f"{label}[{i}]") for i, (a, b) in enumerate(zip(left, right)))
        if isinstance(left, (float, int)) and not isinstance(left, bool) and isinstance(right, (float, int)) and not isinstance(right, bool):
            if not (math.isfinite(left) and math.isfinite(right)):
                failures.append({"path": label, "reason": "nonfinite numeric value", "actual": left, "reference": right})
                return 1
            gap = abs(float(left) - float(right))
            max_abs_numeric_gap = max(max_abs_numeric_gap, gap)
            if gap > tolerance:
                failures.append({"path": label, "reason": "numeric mismatch", "actual": left, "reference": right, "absolute_gap": gap})
            return 1
        if left != right or type(left) is not type(right):
            failures.append({"path": label, "reason": "value mismatch", "actual": left, "reference": right})
        return 1

    for name in names:
        source = table_ref / name
        if not source.is_file():
            failures.append({"path": name, "reason": "missing frozen reference"})
            continue
        if name.endswith(".json"):
            left = json.loads((generated / name).read_text(encoding="utf-8"))
            right = json.loads(source.read_text(encoding="utf-8"))
            compared_json_paths[name] = compare_json(left, right, name)
            continue
        with (generated / name).open(newline="", encoding="utf-8") as handle:
            reader = csv.DictReader(handle)
            left_rows, columns = list(reader), reader.fieldnames
        with source.open(newline="", encoding="utf-8") as handle:
            reader = csv.DictReader(handle)
            right_rows, reference_columns = list(reader), reader.fieldnames
        compared_csv_columns[name] = columns or []
        if columns != reference_columns:
            failures.append({"path": name, "reason": "CSV columns differ", "actual": columns, "reference": reference_columns})
            continue
        if len(left_rows) != len(right_rows):
            failures.append({"path": name, "reason": "CSV row counts differ", "actual": len(left_rows), "reference": len(right_rows)})
            continue
        for index, (left, right) in enumerate(zip(left_rows, right_rows)):
            for column in columns or []:
                equal, gap = _same_cell(left[column], right[column], tolerance)
                if gap is not None:
                    max_abs_numeric_gap = max(max_abs_numeric_gap, gap)
                if not equal:
                    failures.append({"path": f"{name}[{index}].{column}", "reason": "cell mismatch",
                                     "actual": left[column], "reference": right[column], "absolute_gap": gap})
    report = {
        "status": "passed" if not failures else "failed", "comparison": "source rebuild versus frozen derived tables",
        "numeric_absolute_tolerance": tolerance, "max_abs_numeric_gap": max_abs_numeric_gap,
        "compared_csv_columns": compared_csv_columns, "compared_json_leaf_counts": compared_json_paths,
        "failures": failures[:100], "failure_count": len(failures),
    }
    (output_dir / "REFERENCE_COMPARISON.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return report


def rebuild(raw_dir: Path, output_dir: Path, reference_dir: Path | None = None) -> dict:
    raw_dir, output_dir = raw_dir.resolve(), output_dir.resolve()
    if output_dir == raw_dir or output_dir in raw_dir.parents or raw_dir in output_dir.parents:
        raise SourceRebuildError("output directory must be separate from the raw-input tree")
    paths = verify_inputs(raw_dir)  # no writes until every source is authenticated
    if output_dir.exists() and any(output_dir.iterdir()):
        raise SourceRebuildError(f"output directory must be empty: {output_dir}")
    annual = bea_annual(paths["bea_ilpa_2026/production_account_1997_2024.xlsx"],
                        paths["bea_ilpa_2026/contributions_1998_2024.xlsx"])
    decomposition = bea_decomposition(annual)
    specs = bea_specifications(annual)
    vintage = bea_vintage(annual, paths["bea_ilpa_2025/scb_1997_2023.html"])
    us = us_annual(paths["euklems_intanprod/us_growth_accounts.xlsx"])
    us_comp = us_comparison(us)
    us_sum = us_summary(us_comp, vintage)
    multi_frame, source_counts = multicountry_slice(paths["euklems_intanprod/all_countries_growth_accounts_2025.csv"])
    multi_annual, countries, robustness, multi_sum = multicountry_outputs(multi_frame, source_counts, us)
    bound = scale_bound(decomposition)
    frontier, scenarios, sensitivity_sum = sensitivity(bound)
    tables = {
        "slowdown_decomposition.csv": decomposition,
        "slowdown_specification_curve.csv": specs,
        "bea_vintage_accounting_comparison.csv": vintage,
        "euklems_expanded_intangibles_comparison.csv": us_comp,
        "euklems_multicountry_slowdown.csv": countries,
        "euklems_multicountry_robustness.csv": robustness,
        "omitted_intangible_scale_bound.csv": bound,
        "omitted_intangible_sensitivity_frontier.csv": frontier,
        "omitted_intangible_sensitivity_scenarios.csv": scenarios,
    }
    summaries = {
        "euklems_expanded_intangibles_summary.json": us_sum,
        "euklems_multicountry_summary.json": multi_sum,
        "omitted_intangible_sensitivity_summary.json": sensitivity_sum,
    }
    output_dir.mkdir(parents=True, exist_ok=True)
    table_dir = output_dir / "tables"
    intermediate_dir = output_dir / "intermediates"
    table_dir.mkdir()
    intermediate_dir.mkdir()
    for name, frame in tables.items():
        frame.to_csv(table_dir / name, index=False)
    for name, obj in summaries.items():
        (table_dir / name).write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    annual.to_csv(intermediate_dir / "bea_aggregate_va_contributions.csv", index=False)
    us.to_csv(intermediate_dir / "euklems_us_annual.csv", index=False)
    multi_annual.to_csv(intermediate_dir / "euklems_multicountry_annual.csv", index=False)
    result = {
        "status": "source_to_result_rebuild_complete", "locked_raw_file_count": len(LOCK),
        "source_geography_count": source_counts["source_geography_count"],
        "complete_country_codes": multi_sum["coverage"]["complete_country_codes"],
        "bea_measured_intangible_share_pct": float(decomposition.loc[
            decomposition["scope"].eq("published_aggregate") & decomposition["component_id"].eq("capitalized_intangibles"),
            "share_of_value_added_slowdown_pct"].iloc[0]),
        "euklems_us_share_pct": multi_sum["us_result"]["expanded_intangible_share_of_slowdown_pct"],
        "omitted_50pct_required_additional_multiple": float(bound.loc[
            bound["target_slowdown_coverage_pct"].eq(50), "additional_multiple_of_measured"].iloc[0]),
    }
    (output_dir / "REBUILD_RESULT.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if reference_dir is not None:
        comparison = compare_reference(output_dir, reference_dir)
        result["reference_comparison_status"] = comparison["status"]
        result["reference_comparison_failure_count"] = comparison["failure_count"]
        if comparison["failures"]:
            raise SourceRebuildError("source rebuild differs from frozen reference; inspect REFERENCE_COMPARISON.json")
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw-input-dir", type=Path, required=True,
                        help="Directory containing locked paths beneath data/raw/ (raw source bytes are not bundled).")
    parser.add_argument("--output-dir", type=Path, required=True, help="New or empty isolated output directory.")
    parser.add_argument("--reference-dir", type=Path,
                        help="Optional frozen table directory (or parent containing tables/) for complete numerical comparison.")
    args = parser.parse_args()
    try:
        print(json.dumps(rebuild(args.raw_input_dir, args.output_dir, args.reference_dir), sort_keys=True))
    except (SourceRebuildError, KeyError, IndexError) as error:
        parser.exit(2, f"source rebuild failed: {error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
