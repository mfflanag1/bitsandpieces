#!/usr/bin/env python3
"""Check the corrected note against four frozen aggregate result files.

This verifies transcribed results, not the original raw benchmark pipeline.
"""

from __future__ import annotations

import csv
import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
EXPECTED = {
    "crossfit_attempt_splits_summary.csv":
        "0143f805a5fed9438a99f2323db834f9c661bf7f5e12a813f3bca7e18c3ca569",
    "decomposition.csv":
        "91284a214a0f29659d02dc1f3be6aa2a4f268a2a89e32deb722e3c55b92a85b6",
    "information_set_sensitivity.csv":
        "51b87cf4dba5f4fc0289ecbd419bb5b9da8115cf72b508eb3b6363efe3cb0abc",
    "two_stage_bootstrap_summary.csv":
        "7dd20c78e5b773cb7f8541385f9aeaac4045f708d8529d1a9754c3facff5105d",
    "family_block_bootstrap_summary.csv":
        "ace05e4adba63415b1e7ff8cd9d98170fc9d939a01323217f054d27dbb687c75",
    "marginal_entrant_bounds.json":
        "5d1ec153782564f8600e4892fc7e4062120d4a83e87af1288697b3a8c901e1ae",
    "marginal_entrant_bounds.csv":
        "bcebea6dbe60a192952a5c7014b5d09b8d50b70a27b7e7893bf19bf3929d956d",
}


def verified_path(name: str) -> Path:
    path = ROOT / "support" / name
    observed = hashlib.sha256(path.read_bytes()).hexdigest()
    assert observed == EXPECTED[name], f"{name}: hash mismatch"
    return path


def rows(name: str) -> list[dict[str, str]]:
    path = verified_path(name)
    with path.open(newline="") as handle:
        return list(csv.DictReader(handle))


def select(data: list[dict[str, str]], **filters: str) -> dict[str, str]:
    found = [row for row in data if all(row[key] == value for key, value in filters.items())]
    assert len(found) == 1, f"Expected exactly one row for {filters}; found {len(found)}"
    return found[0]


def near(actual: str, expected: float, tolerance: float = 0.0001) -> None:
    assert abs(float(actual) - expected) < tolerance, (actual, expected)


def main() -> None:
    decomposition = select(rows("decomposition.csv"), developer_wage="200.0")
    assert int(decomposition["common_tasks"]) == 154
    near(decomposition["common_support_success_change"], 0.15688775510204078, 1e-12)
    near(decomposition["within_old_basket"], 0.0756340579710145, 1e-12)
    near(decomposition["deployment_composition"], -0.07886904761904759, 1e-12)
    near(decomposition["selected_success_change"], -0.0032349896480331486, 1e-12)
    near(decomposition["successful_coverage_change"], 0.15986394557823136, 1e-12)
    assert int(decomposition["entrant_tasks"]) == 31
    assert int(decomposition["exit_tasks"]) == 3

    intervals = rows("two_stage_bootstrap_summary.csv")
    within = select(intervals, developer_wage="200.0", outcome="within_old_basket")
    composition = select(intervals, developer_wage="200.0", outcome="deployment_composition")
    net = select(intervals, developer_wage="200.0", outcome="selected_success_change")
    near(within["low"], 0.0140311127280567, 1e-12)
    near(within["high"], 0.08623899159302104, 1e-12)
    near(composition["low"], -0.09790795994360511, 1e-12)
    near(composition["high"], -0.016336722883597932, 1e-12)
    assert float(net["low"]) < 0 < float(net["high"])

    crossfit = rows("crossfit_attempt_splits_summary.csv")
    for rule, expected in {
        "raw": {"eligibility_share_change": 0.17481006493506493,
                "within_old_basket": 0.08165859713742193,
                "composition": -0.06865665270169655,
                "selected_success_change": 0.013001944435725367},
        "laplace": {"eligibility_share_change": 0.0929155844155844,
                    "within_old_basket": 0.1092104585404889,
                    "composition": 0.007223280339906478,
                    "selected_success_change": 0.11643373888039539},
    }.items():
        for outcome, value in expected.items():
            row = select(crossfit, belief_rule=rule, developer_wage="200.0", outcome=outcome)
            near(row["mean"], value, 1e-12)

    information = rows("information_set_sensitivity.csv")
    for rule, value in {
        "configuration_specific_oracle": -0.0032349896480331486,
        "baseline_success_belief": 0.08269050958391788,
        "cost_only_ceiling": 0.1306842556842558,
        "leave_family_out_forecast": -0.1419679828453121,
    }.items():
        row = select(information, information_set=rule, developer_wage="200.0")
        near(row["selected_success_change"], value, 1e-12)

    family = rows("family_block_bootstrap_summary.csv")
    for wage, low, high in (("100.0", -0.10354486860533682,
                             -0.008775748471225635),
                            ("200.0", -0.11855408647804559,
                             -0.01343387763030617)):
        row = select(family, developer_wage=wage, outcome="composition")
        near(row["low"], low, 1e-12)
        near(row["high"], high, 1e-12)

    entrant = json.loads(verified_path("marginal_entrant_bounds.json").read_text())
    for key, expected in {
        "before_wage": 1.86658875908844,
        "after_wage": 20.375453832123792,
        "before_adoption": 0.22,
        "after_adoption": 0.394,
        "before_selected_success": 0.9340909090909092,
        "after_selected_success": 0.8197969543147208,
        "exact_entrant_success": 0.675287356321839,
    }.items():
        near(str(entrant[key]), expected, 1e-12)
    implied = ((entrant["after_adoption"] * entrant["after_selected_success"]
                - entrant["before_adoption"] * entrant["before_selected_success"])
               / (entrant["after_adoption"] - entrant["before_adoption"]))
    near(str(implied), entrant["exact_entrant_success"], 1e-12)
    sensitivity = select(rows("marginal_entrant_bounds.csv"),
                         exit_mass_cap="0.1", stayer_drift_cap="0.05")
    near(sensitivity["entrant_success_upper"], 0.8156934306569342, 1e-12)
    print("PASS: seven frozen source hashes; 25 original checks plus supplementary family and entrant checks")


if __name__ == "__main__":
    main()
