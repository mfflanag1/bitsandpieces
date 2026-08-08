# Copied from the source repository; the input-output propagation tests were
# removed because that module is not part of this folder.
"""Math tests for the sectoral additivity extensions.

These tests exercise identities, degenerate cases, and failure modes on
constructed inputs. They deliberately assert nothing about BEA or BLS data
values, which change with every vintage.
"""

import numpy as np
import pandas as pd
import pytest

from src.sectoral_additivity import SectoralKlems
from src.sectoral_extensions import (
    composition_rms_share,
    concatenate_growth_panels,
    decomposition_variance_shares,
    effective_domar_weights,
    leave_one_out_composition_share,
    mean_domar_weights,
    overlap_diagnostics,
    ratio_link_nominal,
    splice_levels_backward,
    tornqvist_tfp_growth,
    weight_growth_decomposition,
)


YEARS = list(range(2000, 2012))
INDUSTRIES = ["a", "b", "c"]


def frame(values) -> pd.DataFrame:
    return pd.DataFrame(values, index=INDUSTRIES, columns=YEARS, dtype=float)


def constant_growth_panel(rates) -> pd.DataFrame:
    """Levels that grow at a fixed rate per industry."""

    steps = np.arange(len(YEARS))
    return frame([np.exp(rate * steps) for rate in rates])


# --- Tornqvist construction -------------------------------------------------


def test_tornqvist_returns_zero_when_output_is_the_weighted_input_index():
    inputs = constant_growth_panel([0.02, 0.02, 0.02])
    other = constant_growth_panel([0.05, 0.05, 0.05])
    # Cost shares of 0.6 and 0.4 make the exact input index grow at 0.032.
    output = constant_growth_panel([0.032, 0.032, 0.032])
    values = frame(np.full((3, len(YEARS)), 60.0))
    other_values = frame(np.full((3, len(YEARS)), 40.0))
    output_value = frame(np.full((3, len(YEARS)), 100.0))
    growth = tornqvist_tfp_growth(
        output,
        output_value,
        {"x": inputs, "y": other},
        {"x": values, "y": other_values},
    )
    assert growth.iloc[:, 1:].abs().to_numpy().max() == pytest.approx(0.0, abs=1e-12)


def test_tornqvist_recovers_a_known_residual():
    inputs = constant_growth_panel([0.01, 0.01, 0.01])
    output = constant_growth_panel([0.04, 0.04, 0.04])
    growth = tornqvist_tfp_growth(
        output,
        frame(np.full((3, len(YEARS)), 100.0)),
        {"x": inputs},
        {"x": frame(np.full((3, len(YEARS)), 50.0))},
    )
    # Half the cost is the single input, so TFP growth is 0.04 - 0.5 * 0.01.
    assert growth.iloc[:, 1:].to_numpy() == pytest.approx(0.035, abs=1e-12)


def test_tornqvist_ignores_a_degenerate_input_with_no_cost_share():
    inputs = constant_growth_panel([0.01, 0.01, 0.01])
    dead = frame(np.zeros((3, len(YEARS))))
    output = constant_growth_panel([0.04, 0.04, 0.04])
    growth = tornqvist_tfp_growth(
        output,
        frame(np.full((3, len(YEARS)), 100.0)),
        {"x": inputs, "dead": dead},
        {
            "x": frame(np.full((3, len(YEARS)), 50.0)),
            "dead": frame(np.zeros((3, len(YEARS)))),
        },
    )
    assert growth.iloc[:, 1:].to_numpy() == pytest.approx(0.035, abs=1e-12)


def test_tornqvist_rejects_a_weighted_input_with_unusable_growth():
    output = constant_growth_panel([0.04, 0.04, 0.04])
    dead = frame(np.zeros((3, len(YEARS))))
    with pytest.raises(ValueError, match="materially weighted"):
        tornqvist_tfp_growth(
            output,
            frame(np.full((3, len(YEARS)), 100.0)),
            {"dead": dead},
            {"dead": frame(np.full((3, len(YEARS)), 50.0))},
        )


def test_tornqvist_rejects_mismatched_panels():
    output = constant_growth_panel([0.01, 0.01, 0.01])
    other = output.iloc[:, :-1]
    with pytest.raises(ValueError, match="share index and columns"):
        tornqvist_tfp_growth(output, output, {"x": other}, {"x": other})


# --- Splice -----------------------------------------------------------------


def test_splice_preserves_the_link_level_and_historical_growth():
    current = constant_growth_panel([0.02, 0.03, 0.01]) * 100.0
    historical = frame(np.full((3, len(YEARS)), 0.05))
    historical.iloc[:, 0] = np.nan
    link = YEARS[6]
    spliced = splice_levels_backward(current, historical, link_year=link)

    assert spliced[link].to_numpy() == pytest.approx(current[link].to_numpy())
    spliced_growth = np.log(spliced).diff(axis=1)
    before = [year for year in YEARS if YEARS[0] < year <= link]
    assert spliced_growth[before].to_numpy() == pytest.approx(
        historical[before].to_numpy()
    )
    after = [year for year in YEARS if year > link]
    assert spliced_growth[after].to_numpy() == pytest.approx(
        np.log(current).diff(axis=1)[after].to_numpy()
    )


def test_splice_covers_the_full_span_without_duplicating_years():
    current = constant_growth_panel([0.02, 0.02, 0.02]) * 100.0
    historical = frame(np.full((3, len(YEARS)), 0.01))
    historical.iloc[:, 0] = np.nan
    spliced = splice_levels_backward(current, historical, link_year=YEARS[5])
    assert list(spliced.columns) == YEARS
    assert not spliced.isna().to_numpy().any()


def test_splice_rejects_a_gap_before_the_link():
    current = constant_growth_panel([0.02, 0.02, 0.02]) * 100.0
    historical = frame(np.full((3, len(YEARS)), 0.01))
    historical.iloc[:, 0] = np.nan
    historical.iloc[1, 3] = np.nan
    with pytest.raises(ValueError, match="gaps before the link year"):
        splice_levels_backward(current, historical, link_year=YEARS[5])


def test_ratio_link_matches_at_the_link_and_keeps_historical_ratios():
    current = frame(np.outer([100.0, 200.0, 50.0], np.ones(len(YEARS))))
    historical = frame(np.outer([50.0, 400.0, 50.0], np.ones(len(YEARS))))
    link = YEARS[4]
    linked = ratio_link_nominal(current, historical, link_year=link)
    assert linked[link].to_numpy() == pytest.approx(current[link].to_numpy())
    early = [year for year in YEARS if year < link]
    historical_ratio = historical[early].div(historical[link], axis=0)
    linked_ratio = linked[early].div(linked[link], axis=0)
    assert linked_ratio.to_numpy() == pytest.approx(historical_ratio.to_numpy())


def test_overlap_gate_passes_on_agreement_and_fails_on_noise():
    generator = np.random.default_rng(0)
    signal = generator.normal(scale=0.02, size=(3, len(YEARS)))
    left = frame(signal)
    right = frame(signal + generator.normal(scale=0.001, size=signal.shape))
    assert overlap_diagnostics(left, right).gate_pass

    unrelated = frame(generator.normal(scale=0.02, size=signal.shape))
    assert not overlap_diagnostics(left, unrelated).gate_pass


def test_overlap_gate_fails_on_persistent_drift_despite_perfect_correlation():
    generator = np.random.default_rng(1)
    signal = generator.normal(scale=0.02, size=(3, len(YEARS)))
    left = frame(signal)
    right = frame(signal + 0.05)
    diagnostics = overlap_diagnostics(left, right)
    assert diagnostics.median_correlation == pytest.approx(1.0)
    assert not diagnostics.gate_pass


def test_concatenate_growth_panels_rejects_disagreeing_overlap():
    early = frame(np.full((3, len(YEARS)), 0.01))
    late = frame(np.full((3, len(YEARS)), 0.02))
    with pytest.raises(ValueError, match="overlapping years disagree"):
        concatenate_growth_panels(early, late)


def test_concatenate_growth_panels_prefers_neither_when_they_agree():
    early = frame(np.full((3, len(YEARS)), 0.01))
    late = early.copy()
    late.iloc[:, :4] = np.nan
    joined = concatenate_growth_panels(early, late)
    assert joined.to_numpy() == pytest.approx(0.01)


# --- Weight decomposition ---------------------------------------------------


def synthetic_klems(seed: int = 7) -> SectoralKlems:
    generator = np.random.default_rng(seed)
    growth = generator.normal(loc=0.01, scale=0.02, size=(3, len(YEARS)))
    tfp = frame(100.0 * np.exp(np.cumsum(growth, axis=1)))
    gross_output = frame(
        np.abs(generator.normal(loc=500.0, scale=20.0, size=(3, len(YEARS))))
    )
    value_added = gross_output * 0.4
    return SectoralKlems(tfp=tfp, gross_output=gross_output, value_added=value_added)


def test_decomposition_is_an_exact_identity():
    klems = synthetic_klems()
    log_growth = np.log(klems.tfp).diff(axis=1)
    weights = effective_domar_weights(klems)
    decomposition = weight_growth_decomposition(weights, log_growth)
    parts = decomposition[["level", "within", "between", "cross"]].sum(axis=1)
    assert parts.to_numpy() == pytest.approx(
        decomposition["aggregate"].to_numpy(), abs=1e-15
    )


def test_constant_weights_leave_no_between_or_cross_term():
    klems = synthetic_klems()
    log_growth = np.log(klems.tfp).diff(axis=1)
    weights = mean_domar_weights(klems)
    decomposition = weight_growth_decomposition(weights, log_growth)
    assert decomposition["between"].abs().max() == pytest.approx(0.0, abs=1e-15)
    assert decomposition["cross"].abs().max() == pytest.approx(0.0, abs=1e-15)


def test_constant_growth_leaves_no_within_or_cross_term():
    klems = synthetic_klems()
    log_growth = pd.DataFrame(
        np.outer([0.01, 0.02, 0.03], np.ones(len(YEARS))),
        index=INDUSTRIES,
        columns=YEARS,
    )
    weights = effective_domar_weights(klems)
    decomposition = weight_growth_decomposition(weights, log_growth)
    assert decomposition["within"].abs().max() == pytest.approx(0.0, abs=1e-15)
    assert decomposition["cross"].abs().max() == pytest.approx(0.0, abs=1e-15)


def test_variance_shares_sum_to_one():
    klems = synthetic_klems()
    log_growth = np.log(klems.tfp).diff(axis=1)
    decomposition = weight_growth_decomposition(
        effective_domar_weights(klems), log_growth
    )
    shares = decomposition_variance_shares(decomposition)
    assert shares["share_sum"] == pytest.approx(1.0)
    assert shares["sd_ratio_weight_evolution"] == pytest.approx(
        np.sqrt(shares["var_share_weight_evolution"])
    )


def test_decomposition_rejects_mismatched_inputs():
    klems = synthetic_klems()
    log_growth = np.log(klems.tfp).diff(axis=1)
    weights = effective_domar_weights(klems).iloc[:, :-1]
    with pytest.raises(ValueError, match="share index and columns"):
        weight_growth_decomposition(weights, log_growth)


# --- Composition share and leave-one-out ------------------------------------


def test_composition_share_is_zero_when_weights_never_move():
    klems = synthetic_klems()
    constant = klems.gross_output.iloc[:, [0]].to_numpy() * np.ones(len(YEARS))
    frozen = SectoralKlems(
        tfp=klems.tfp,
        gross_output=pd.DataFrame(constant, index=INDUSTRIES, columns=YEARS),
        value_added=pd.DataFrame(constant * 0.4, index=INDUSTRIES, columns=YEARS),
    )
    result = composition_rms_share(frozen, fixed_weight_year=YEARS[0])
    assert result["composition_rms"] == pytest.approx(0.0, abs=1e-15)
    assert result["composition_rms_share"] == pytest.approx(0.0, abs=1e-12)


def test_composition_share_splits_mean_and_variation_consistently():
    klems = synthetic_klems()
    result = composition_rms_share(klems, fixed_weight_year=YEARS[0])
    implied = result["composition_mean"] ** 2 + result["composition_sd"] ** 2
    assert implied == pytest.approx(result["composition_rms"] ** 2)
    assert result["composition_mean_square_share"] == pytest.approx(
        result["composition_mean"] ** 2 / result["composition_rms"] ** 2
    )


def test_leave_one_out_reports_the_same_baseline_for_every_industry():
    klems = synthetic_klems()
    frame_out, summary = leave_one_out_composition_share(klems, fixed_weight_year=YEARS[0])
    direct = composition_rms_share(klems, fixed_weight_year=YEARS[0])
    assert summary["baseline_composition_rms_share"] == pytest.approx(
        direct["composition_rms_share"]
    )
    assert frame_out["baseline_composition_rms_share"].nunique() == 1
    assert len(frame_out) == len(INDUSTRIES)
    assert frame_out["influence_on_share"].to_numpy() == pytest.approx(
        (
            frame_out["baseline_composition_rms_share"]
            - frame_out["leave_out_composition_rms_share"]
        ).to_numpy()
    )


def test_leave_one_out_bounds_contain_every_leave_out_value():
    klems = synthetic_klems()
    frame_out, summary = leave_one_out_composition_share(klems, fixed_weight_year=YEARS[0])
    values = frame_out["leave_out_composition_rms_share"]
    assert summary["leave_out_min"] == pytest.approx(values.min())
    assert summary["leave_out_max"] == pytest.approx(values.max())
    assert summary["jackknife_standard_error"] >= 0.0
