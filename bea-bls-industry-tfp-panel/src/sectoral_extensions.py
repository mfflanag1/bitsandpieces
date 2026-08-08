"""Historical splice and weight decomposition for the sectoral additivity panel.

This module extends :mod:`src.sectoral_additivity` without modifying it. Three
capabilities are added:

1. a Tornqvist reconstruction of gross-output TFP from underlying KLEMS
   components, which lets the experimental 1947--2016 historical workbook be
   placed on the same construction as the official 1997--2024 account;
2. an exact within/between/cross decomposition of Domar-weighted aggregate TFP
   growth, separating weight evolution from within-industry dynamics; and
3. leave-one-industry-out diagnostics for the composition-effect RMS share.

The historical workbook is labelled experimental by its publisher. Nothing here
splices it silently: :func:`overlap_diagnostics` produces the per-industry
agreement statistics that a splice decision has to clear first.
"""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np
import pandas as pd

from src.sectoral_additivity import SectoralKlems, domar_weights


# The historical workbook and the current account disagree on one industry label.
HISTORICAL_LABEL_FIXES = {
    "Hospitals and Nursing and residential care": (
        "Hospitals and nursing and residential care facilities"
    ),
}

# Underlying historical columns: (nominal value, quantity index) by input.
HISTORICAL_INPUT_COLUMNS = (
    ("ii.", "iiqi."),
    ("vkit.", "qkit."),
    ("vksoft.", "qks."),
    ("vkRD.", "qkrd."),
    ("vkart.", "qka."),
    ("vkoth.", "qko."),
    ("vlcol.", "qlindexcol_merge."),
    ("vln.", "qlindexn_merge."),
)

# Current production-account sheets: (compensation sheet, quantity sheet).
CURRENT_INPUT_SHEETS = (
    ("Energy Compensation", "Energy_Quantity"),
    ("Materials Compensation", "Materials_Quantity"),
    ("Service Compensation", "Services_Quantity"),
    ("Capital_IT Compensation", "Capital_IT_Quantity"),
    ("Capital_Software Compensation", "Capital_Software_Quantity"),
    ("Capital_R&D Compensation", "Capital_R&D_Quantity"),
    ("Capital_Art Compensation", "Capital_Art_Quantity"),
    ("Capital_Other Compensation", "Capital_Other_Quantity"),
    ("Labor_Col Compensation", "Labor_Col_Quantity"),
    ("Labor_NoCol Compensation", "Labor_NoCol_Quantity"),
)


@dataclass(frozen=True)
class SpliceDiagnostics:
    """Per-industry overlap agreement and the pre-registered gate verdict."""

    industry: pd.DataFrame
    median_correlation: float
    share_correlation_above: float
    median_abs_mean_drift: float
    gate_pass: bool


def tornqvist_tfp_growth(
    output_quantity: pd.DataFrame,
    output_value: pd.DataFrame,
    input_quantities: dict[str, pd.DataFrame],
    input_values: dict[str, pd.DataFrame],
    *,
    share_tolerance: float = 1e-6,
) -> pd.DataFrame:
    """Return log TFP growth from gross output and cost-share-weighted inputs.

    The index is Tornqvist: an input's growth is weighted by the mean of its
    adjacent-year share in nominal gross output. An input whose share is at or
    below ``share_tolerance`` contributes nothing even when its quantity index is
    degenerate, which is how the historical workbook records assets that did not
    exist in early years.
    """

    if set(input_quantities) != set(input_values):
        raise ValueError("input quantities and values must cover the same inputs")
    if not input_quantities:
        raise ValueError("at least one input is required")
    industries, years = output_quantity.index, output_quantity.columns
    frames = [output_value, *input_quantities.values(), *input_values.values()]
    for frame in frames:
        if not frame.index.equals(industries) or not frame.columns.equals(years):
            raise ValueError("all component panels must share index and columns")
    if (output_quantity <= 0).any().any() or (output_value <= 0).any().any():
        raise ValueError("gross output quantity and value must be strictly positive")

    growth = np.log(output_quantity).diff(axis=1)
    for name, quantity in input_quantities.items():
        share = input_values[name] / output_value
        mean_share = 0.5 * (share + share.shift(1, axis=1))
        positive = quantity.where(quantity > 0)
        input_growth = np.log(positive).diff(axis=1)
        material = mean_share > share_tolerance
        if (material & input_growth.isna() & mean_share.notna()).any().any():
            missing = int((material & input_growth.isna() & mean_share.notna()).sum().sum())
            raise ValueError(
                f"input {name} has {missing} materially weighted but unusable growth cells"
            )
        growth = growth - mean_share * input_growth.where(material, 0.0)
    growth.index.name = output_quantity.index.name
    growth.columns.name = output_quantity.columns.name
    return growth


def load_historical_underlying(path, sheet: str) -> pd.DataFrame:
    """Load one sheet of the experimental 1947--2016 underlying KLEMS workbook."""

    frame = pd.read_excel(path, sheet_name=sheet, header=1)
    frame.columns = [str(column).strip() for column in frame.columns]
    required = {"yr", "indnum", "Description", "go.", "goqi."}
    required |= {column for pair in HISTORICAL_INPUT_COLUMNS for column in pair}
    missing = required - set(frame.columns)
    if missing:
        raise ValueError(f"historical sheet {sheet} is missing columns: {sorted(missing)}")
    frame["Description"] = (
        frame["Description"].astype(str).str.strip().replace(HISTORICAL_LABEL_FIXES)
    )
    frame["yr"] = frame["yr"].astype(int)
    return frame


def historical_tfp_growth(frame: pd.DataFrame) -> pd.DataFrame:
    """Reconstruct industry log TFP growth from underlying historical components."""

    def panel(column: str) -> pd.DataFrame:
        wide = frame.pivot(index="Description", columns="yr", values=column).astype(float)
        wide.index.name = "industry"
        wide.columns.name = "year"
        return wide.sort_index().sort_index(axis=1)

    quantities = {value: panel(quantity) for value, quantity in HISTORICAL_INPUT_COLUMNS}
    values = {value: panel(value) for value, _ in HISTORICAL_INPUT_COLUMNS}
    return tornqvist_tfp_growth(panel("goqi."), panel("go."), quantities, values)


def historical_nominal_panels(frame: pd.DataFrame) -> tuple[pd.DataFrame, pd.DataFrame]:
    """Return historical nominal gross output and value added (output less inputs)."""

    def panel(column: str) -> pd.DataFrame:
        wide = frame.pivot(index="Description", columns="yr", values=column).astype(float)
        wide.index.name = "industry"
        wide.columns.name = "year"
        return wide.sort_index().sort_index(axis=1)

    gross_output = panel("go.")
    return gross_output, gross_output - panel("ii.")


def historical_boundary_agreement(
    early: pd.DataFrame, late: pd.DataFrame, *, boundary_year: int
) -> dict[str, float]:
    """Compare the two historical sheets on the year they both report.

    The sheets are separate extracts, so their shared year is the only direct
    evidence that their quantity indices sit on a common base. A large deviation
    would make concatenating growth across the boundary indefensible.
    """

    columns = [column for pair in HISTORICAL_INPUT_COLUMNS for column in pair]
    columns = ["go.", "goqi.", *columns]
    left = early[early["yr"] == boundary_year].set_index("Description")
    right = late[late["yr"] == boundary_year].set_index("Description")
    industries = left.index.intersection(right.index)
    if industries.empty:
        raise ValueError("the two sheets share no industry at the boundary year")
    a = left.loc[industries, columns].astype(float)
    b = right.loc[industries, columns].astype(float)
    scale = b.abs().where(b.abs() > 1e-12)
    relative = ((a - b).abs() / scale).to_numpy()
    return {
        "boundary_year": int(boundary_year),
        "n_industries": int(len(industries)),
        "max_relative_deviation": float(np.nanmax(relative)),
        "median_relative_deviation": float(np.nanmedian(relative)),
    }


def concatenate_growth_panels(
    early: pd.DataFrame, late: pd.DataFrame, *, tolerance: float = 1e-8
) -> pd.DataFrame:
    """Join two growth panels that share a boundary year, verifying agreement.

    The 1947--1963 and 1963--2016 historical sheets restate their shared year.
    Concatenation is only defensible if the restated cells agree, so any overlap
    is checked rather than silently resolved in favour of one sheet.
    """

    industries = early.index.intersection(late.index)
    if industries.empty:
        raise ValueError("panels share no industries")
    shared_years = early.columns.intersection(late.columns)
    if len(shared_years):
        left = early.loc[industries, shared_years]
        right = late.loc[industries, shared_years]
        both = left.notna() & right.notna()
        if both.any().any():
            deviation = float((left - right).abs().where(both).max().max())
            if deviation > tolerance:
                raise ValueError(
                    f"overlapping years disagree by up to {deviation:.3e}"
                )
    joined = early.loc[industries].combine_first(late.loc[industries])
    joined = joined.sort_index(axis=1)
    joined.index.name = early.index.name
    joined.columns.name = "year"
    return joined


def current_tfp_growth_from_components(path, reader) -> pd.DataFrame:
    """Rebuild current-account TFP growth with the historical construction.

    ``reader`` is a ``(path, sheet) -> DataFrame`` loader. Comparing the result to
    the published Integrated TFP Index validates the Tornqvist code before the
    same code is applied to the experimental historical workbook.
    """

    values = {sheet: reader(path, sheet) for sheet, _ in CURRENT_INPUT_SHEETS}
    quantities = {
        sheet: reader(path, quantity) for sheet, quantity in CURRENT_INPUT_SHEETS
    }
    output_quantity = reader(path, "Gross Output_Quantity")
    output_value = reader(path, "Gross Output")
    industries = output_quantity.index
    years = output_quantity.columns
    for frame in [output_value, *values.values(), *quantities.values()]:
        industries = industries.intersection(frame.index)
        years = years.intersection(frame.columns)
    trim = lambda frame: frame.loc[industries, years]
    return tornqvist_tfp_growth(
        trim(output_quantity),
        trim(output_value),
        {name: trim(frame) for name, frame in quantities.items()},
        {name: trim(frame) for name, frame in values.items()},
    )


def overlap_diagnostics(
    historical_growth: pd.DataFrame,
    current_growth: pd.DataFrame,
    *,
    min_correlation: float = 0.50,
    median_correlation_gate: float = 0.70,
    share_gate: float = 0.80,
    drift_gate: float = 0.005,
) -> SpliceDiagnostics:
    """Compare vintages on their overlapping years before any splice is made.

    The gate is pre-registered: the median industry correlation must clear
    ``median_correlation_gate``, at least ``share_gate`` of industries must clear
    ``min_correlation``, and the median absolute mean growth drift must stay
    below ``drift_gate`` in log points per year.
    """

    industries = historical_growth.index.intersection(current_growth.index)
    years = historical_growth.columns.intersection(current_growth.columns)
    left = historical_growth.loc[industries, years]
    right = current_growth.loc[industries, years]
    usable = left.notna() & right.notna()
    if usable.sum(axis=1).min() < 5:
        raise ValueError("every industry needs at least five overlapping observations")

    rows = []
    for industry in industries:
        mask = usable.loc[industry]
        a = left.loc[industry][mask]
        b = right.loc[industry][mask]
        rows.append(
            {
                "industry": industry,
                "n_overlap_years": int(mask.sum()),
                "correlation": float(np.corrcoef(a, b)[0, 1]),
                "rms_difference": float(np.sqrt(((a - b) ** 2).mean())),
                "rms_current": float(np.sqrt((b**2).mean())),
                "mean_drift": float((a - b).mean()),
            }
        )
    industry_frame = pd.DataFrame(rows)
    industry_frame["relative_rms_difference"] = (
        industry_frame["rms_difference"] / industry_frame["rms_current"]
    )
    median_correlation = float(industry_frame["correlation"].median())
    share_above = float((industry_frame["correlation"] >= min_correlation).mean())
    median_drift = float(industry_frame["mean_drift"].abs().median())
    gate = bool(
        median_correlation >= median_correlation_gate
        and share_above >= share_gate
        and median_drift <= drift_gate
    )
    return SpliceDiagnostics(
        industry=industry_frame.sort_values("correlation"),
        median_correlation=median_correlation,
        share_correlation_above=share_above,
        median_abs_mean_drift=median_drift,
        gate_pass=gate,
    )


def splice_levels_backward(
    current_levels: pd.DataFrame,
    historical_growth: pd.DataFrame,
    *,
    link_year: int,
) -> pd.DataFrame:
    """Chain historical growth backwards onto current levels at ``link_year``.

    Levels from ``link_year`` onward are the current vintage untouched. Earlier
    levels are the link-year level divided by the cumulative historical growth
    between the two dates, so the spliced path reproduces historical growth rates
    before the link and current growth rates after it.
    """

    if link_year not in current_levels.columns:
        raise ValueError("link_year must exist in the current level panel")
    industries = current_levels.index.intersection(historical_growth.index)
    if industries.empty:
        raise ValueError("no industries are common to both vintages")
    back_years = sorted(
        int(year) for year in historical_growth.columns if int(year) <= link_year
    )
    if link_year not in back_years:
        raise ValueError("historical growth must cover the link year")
    growth = historical_growth.loc[industries, back_years]
    if growth.iloc[:, 1:].isna().any().any():
        raise ValueError("historical growth has gaps before the link year")

    anchor = current_levels.loc[industries, link_year]
    # Cumulative growth from each earlier year up to the link year.
    cumulative = growth.iloc[:, 1:].iloc[:, ::-1].cumsum(axis=1).iloc[:, ::-1]
    early = pd.DataFrame(
        anchor.to_numpy()[:, None] * np.exp(-cumulative.to_numpy()),
        index=industries,
        columns=cumulative.columns,
    )
    # ``cumulative`` is indexed by the later year of each difference, so the level
    # implied for year t-1 sits in column t; shift the labels back by one year.
    early.columns = pd.Index([int(year) - 1 for year in early.columns], name="year")
    later = current_levels.loc[industries, [c for c in current_levels.columns if int(c) >= link_year]]
    spliced = pd.concat([early, later], axis=1)
    spliced = spliced.loc[:, ~spliced.columns.duplicated()].sort_index(axis=1)
    spliced.index.name = current_levels.index.name
    spliced.columns.name = "year"
    return spliced


def ratio_link_nominal(
    current: pd.DataFrame, historical: pd.DataFrame, *, link_year: int
) -> pd.DataFrame:
    """Scale each historical nominal series to meet the current vintage at the link.

    Domar weights are ratios, so a common vintage revision cancels; an
    industry-specific one does not. Ratio linking removes the industry-specific
    jump at the seam without altering historical year-to-year movement.
    """

    industries = current.index.intersection(historical.index)
    factor = current.loc[industries, link_year] / historical.loc[industries, link_year]
    if not np.isfinite(factor).all():
        raise ValueError("link-year ratio is undefined for at least one industry")
    early_years = [c for c in historical.columns if int(c) < link_year]
    early = historical.loc[industries, early_years].mul(factor, axis=0)
    later = current.loc[industries, [c for c in current.columns if int(c) >= link_year]]
    linked = pd.concat([early, later], axis=1).sort_index(axis=1)
    linked.index.name = current.index.name
    linked.columns.name = "year"
    return linked


def build_spliced_klems(
    current: SectoralKlems,
    historical_growth: pd.DataFrame,
    historical_gross_output: pd.DataFrame,
    historical_value_added: pd.DataFrame,
    *,
    link_year: int,
) -> SectoralKlems:
    """Assemble a long ``SectoralKlems`` panel from the two vintages."""

    tfp = splice_levels_backward(current.tfp, historical_growth, link_year=link_year)
    gross_output = ratio_link_nominal(
        current.gross_output, historical_gross_output, link_year=link_year
    )
    value_added = ratio_link_nominal(
        current.value_added, historical_value_added, link_year=link_year
    )
    industries = tfp.index.intersection(gross_output.index).intersection(value_added.index)
    years = tfp.columns.intersection(gross_output.columns).intersection(value_added.columns)
    panels = [frame.loc[industries, years] for frame in (tfp, gross_output, value_added)]
    if any(frame.isna().any().any() for frame in panels):
        raise ValueError("the spliced panel must be complete")
    if any((frame <= 0).any().any() for frame in panels):
        raise ValueError("the spliced panel must be strictly positive")
    return SectoralKlems(*panels)


def effective_domar_weights(
    klems: SectoralKlems, *, fixed_weight_year: int | None = None
) -> pd.DataFrame:
    """Return the adjacent-year mean Domar weights used to aggregate growth.

    This reproduces the weighting inside
    :func:`src.sectoral_additivity.aggregate_log_growth` as a standalone object so
    that alternative fixed-weight vectors can be substituted.
    """

    weights = domar_weights(klems)
    if fixed_weight_year is None:
        return 0.5 * (weights + weights.shift(1, axis=1))
    if fixed_weight_year not in weights.columns:
        raise ValueError("fixed_weight_year is not in the panel")
    fixed = weights[fixed_weight_year]
    return pd.DataFrame(
        np.repeat(fixed.to_numpy()[:, None], len(weights.columns), axis=1),
        index=weights.index,
        columns=weights.columns,
    )


def mean_domar_weights(klems: SectoralKlems) -> pd.DataFrame:
    """Return time-averaged Domar weights broadcast across all years."""

    weights = domar_weights(klems)
    average = weights.mean(axis=1)
    return pd.DataFrame(
        np.repeat(average.to_numpy()[:, None], len(weights.columns), axis=1),
        index=weights.index,
        columns=weights.columns,
    )


def weight_growth_decomposition(
    weights: pd.DataFrame, log_growth: pd.DataFrame
) -> pd.DataFrame:
    """Split weighted aggregate growth into level, within, between, and cross terms.

    With :math:`\\bar w_i` and :math:`\\bar g_i` the industry time means,

    .. math::

        \\sum_i w_{it} g_{it} = \\underbrace{\\sum_i \\bar w_i \\bar g_i}_{level}
        + \\underbrace{\\sum_i \\bar w_i (g_{it}-\\bar g_i)}_{within}
        + \\underbrace{\\sum_i (w_{it}-\\bar w_i) \\bar g_i}_{between}
        + \\underbrace{\\sum_i (w_{it}-\\bar w_i)(g_{it}-\\bar g_i)}_{cross}

    holds exactly in every year. ``between`` is the part attributable purely to
    weight evolution and ``within`` the part attributable purely to industry
    dynamics; the residual interaction is reported rather than assigned.
    """

    if not weights.index.equals(log_growth.index) or not weights.columns.equals(
        log_growth.columns
    ):
        raise ValueError("weights and growth must share index and columns")
    usable = weights.notna().all(axis=0) & log_growth.notna().all(axis=0)
    if usable.sum() < 3:
        raise ValueError("at least three complete years are required")
    w = weights.loc[:, usable]
    g = log_growth.loc[:, usable]
    mean_w = w.mean(axis=1)
    mean_g = g.mean(axis=1)
    dw = w.sub(mean_w, axis=0)
    dg = g.sub(mean_g, axis=0)

    frame = pd.DataFrame(
        {
            "aggregate": (w * g).sum(axis=0),
            "level": float((mean_w * mean_g).sum()),
            "within": (dg.mul(mean_w, axis=0)).sum(axis=0),
            "between": (dw.mul(mean_g, axis=0)).sum(axis=0),
            "cross": (dw * dg).sum(axis=0),
        }
    )
    frame.index.name = "year"
    return frame


def decomposition_variance_shares(decomposition: pd.DataFrame) -> dict[str, float]:
    """Return variance and covariance shares of the time-varying components.

    The three variance shares and three doubled covariance shares sum to one by
    construction, so no component's importance can be read without its
    covariances.
    """

    required = {"aggregate", "within", "between", "cross"}
    if not required.issubset(decomposition.columns):
        raise ValueError(f"decomposition missing columns: {required - set(decomposition)}")
    total = float(decomposition["aggregate"].var(ddof=0))
    if total <= 0:
        raise ValueError("aggregate growth has no variance to decompose")
    parts = ["within", "between", "cross"]
    shares: dict[str, float] = {}
    for name in parts:
        shares[f"var_share_{name}"] = float(decomposition[name].var(ddof=0) / total)
    for i, first in enumerate(parts):
        for second in parts[i + 1 :]:
            covariance = float(
                np.cov(decomposition[first], decomposition[second], ddof=0)[0, 1]
            )
            shares[f"cov_share_{first}_{second}"] = 2.0 * covariance / total
    shares["aggregate_variance"] = total
    shares["share_sum"] = float(
        sum(value for key, value in shares.items() if key.startswith(("var_", "cov_")))
    )
    # Everything that vanishes when weights are held at their time means.
    weight_evolution = decomposition["between"] + decomposition["cross"]
    shares["var_share_weight_evolution"] = float(weight_evolution.var(ddof=0) / total)
    shares["sd_ratio_weight_evolution"] = float(
        np.sqrt(shares["var_share_weight_evolution"])
    )
    return shares


def composition_rms_share(
    klems: SectoralKlems, *, fixed_weight_year: int
) -> dict[str, float]:
    """Return the composition-effect RMS relative to observed aggregate RMS.

    This is the headline statistic of the original result. The composition effect
    is the difference between observed-weight and fixed-weight aggregate growth.
    """

    log_growth = np.log(klems.tfp).diff(axis=1)
    observed = effective_domar_weights(klems)
    fixed = effective_domar_weights(klems, fixed_weight_year=fixed_weight_year)
    observed_growth = (observed * log_growth).sum(axis=0, min_count=1)
    fixed_growth = (fixed * log_growth).sum(axis=0, min_count=1)
    composition = observed_growth - fixed_growth
    usable = observed_growth.notna() & composition.notna()
    if usable.sum() < 3:
        raise ValueError("at least three usable growth years are required")
    observed_rms = float(np.sqrt((observed_growth[usable] ** 2).mean()))
    composition_rms = float(np.sqrt((composition[usable] ** 2).mean()))
    composition_mean = float(composition[usable].mean())
    composition_sd = float(composition[usable].std(ddof=0))
    return {
        "fixed_weight_year": int(fixed_weight_year),
        "n_years": int(usable.sum()),
        "observed_mean": float(observed_growth[usable].mean()),
        "observed_rms": observed_rms,
        "composition_mean": composition_mean,
        "composition_sd": composition_sd,
        "composition_rms": composition_rms,
        "composition_rms_share": composition_rms / observed_rms,
        # An uncentred RMS mixes a persistent level gap with year-to-year
        # variation; this is the level gap's share of the mean square, undefined
        # when weights never move and there is no composition effect at all.
        "composition_mean_square_share": (
            composition_mean**2 / composition_rms**2 if composition_rms > 0 else np.nan
        ),
    }


def leave_one_out_composition_share(
    klems: SectoralKlems, *, fixed_weight_year: int
) -> tuple[pd.DataFrame, dict[str, float]]:
    """Leave each industry out of the composition-share statistic in turn.

    Dropping an industry removes its contribution from both the observed and the
    fixed-weight aggregate, so the recomputed share answers "what would the
    headline be if this industry had never existed in the panel".
    """

    log_growth = np.log(klems.tfp).diff(axis=1)
    observed = effective_domar_weights(klems)
    fixed = effective_domar_weights(klems, fixed_weight_year=fixed_weight_year)
    observed_terms = observed * log_growth
    composition_terms = (observed - fixed) * log_growth
    observed_growth = observed_terms.sum(axis=0, min_count=1)
    composition = composition_terms.sum(axis=0, min_count=1)
    usable = observed_growth.notna() & composition.notna()
    if usable.sum() < 3:
        raise ValueError("at least three usable growth years are required")

    def share(numerator: pd.Series, denominator: pd.Series) -> float:
        return float(
            np.sqrt((numerator[usable] ** 2).mean())
            / np.sqrt((denominator[usable] ** 2).mean())
        )

    baseline = share(composition, observed_growth)
    weights = domar_weights(klems)
    rows = []
    for industry in klems.tfp.index:
        left_out = share(
            composition - composition_terms.loc[industry],
            observed_growth - observed_terms.loc[industry],
        )
        rows.append(
            {
                "industry": industry,
                "baseline_composition_rms_share": baseline,
                "leave_out_composition_rms_share": left_out,
                "influence_on_share": baseline - left_out,
                "mean_domar_weight": float(weights.loc[industry].mean()),
                "weight_change": float(
                    weights.loc[industry].iloc[-1] - weights.loc[industry].iloc[0]
                ),
            }
        )
    frame = pd.DataFrame(rows)
    values = frame["leave_out_composition_rms_share"].to_numpy()
    n = len(values)
    jackknife_mean = float(values.mean())
    jackknife_se = float(np.sqrt((n - 1) / n * ((values - jackknife_mean) ** 2).sum()))
    summary = {
        "baseline_composition_rms_share": baseline,
        "n_industries": n,
        "jackknife_mean": jackknife_mean,
        "jackknife_standard_error": jackknife_se,
        "leave_out_min": float(values.min()),
        "leave_out_max": float(values.max()),
    }
    frame = frame.reindex(frame["influence_on_share"].abs().sort_values(ascending=False).index)
    return frame.reset_index(drop=True), summary
