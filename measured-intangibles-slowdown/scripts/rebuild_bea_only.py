#!/usr/bin/env python3
"""Rebuild the BEA-only result tables from the three public-domain BEA inputs.

Uses the unchanged functions of reproduce_measured_intangible_note.py, but
checks and reads only the three BEA files, so no EUKLEMS input is needed.
Writes the seven BEA tables to --output-dir and compares them byte-for-byte
with results/tables/.

    python3 scripts/rebuild_bea_only.py --raw-input-dir raw --output-dir rebuild_bea
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import reproduce_measured_intangible_note as r  # noqa: E402

REFERENCE = HERE.parent / "results" / "tables"
BEA_FILES = [name for name in r.LOCK if name.startswith("bea_")]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw-input-dir", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args()

    paths = {}
    for name in BEA_FILES:
        size, expected = r.LOCK[name]
        path = args.raw_input_dir / name
        data = path.read_bytes()
        if len(data) != size or hashlib.sha256(data).hexdigest() != expected:
            raise SystemExit(f"locked input missing or changed: {name}")
        paths[name] = path

    annual = r.bea_annual(paths["bea_ilpa_2026/production_account_1997_2024.xlsx"],
                          paths["bea_ilpa_2026/contributions_1998_2024.xlsx"])
    decomposition = r.bea_decomposition(annual)
    bound = r.scale_bound(decomposition)
    frontier, scenarios, sensitivity_summary = r.sensitivity(bound)
    tables = {
        "slowdown_decomposition.csv": decomposition,
        "slowdown_specification_curve.csv": r.bea_specifications(annual),
        "bea_vintage_accounting_comparison.csv": r.bea_vintage(
            annual, paths["bea_ilpa_2025/scb_1997_2023.html"]),
        "omitted_intangible_scale_bound.csv": bound,
        "omitted_intangible_sensitivity_frontier.csv": frontier,
        "omitted_intangible_sensitivity_scenarios.csv": scenarios,
    }
    args.output_dir.mkdir(parents=True, exist_ok=True)
    for name, frame in tables.items():
        frame.to_csv(args.output_dir / name, index=False)
    (args.output_dir / "omitted_intangible_sensitivity_summary.json").write_text(
        json.dumps(sensitivity_summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    results = {}
    for ref in sorted(REFERENCE.iterdir()):
        new = args.output_dir / ref.name
        results[ref.name] = "identical" if new.read_bytes() == ref.read_bytes() else "DIFFERS"
    share = decomposition.loc[decomposition["scope"].eq("published_aggregate")
                              & decomposition["component_id"].eq("capitalized_intangibles"),
                              "share_of_value_added_slowdown_pct"].iloc[0]
    multiple = bound.loc[bound["target_slowdown_coverage_pct"].eq(50),
                         "additional_multiple_of_measured"].iloc[0]
    print(json.dumps({"bea_measured_intangible_share_pct": float(share),
                      "omitted_50pct_required_additional_multiple": float(multiple),
                      "byte_comparison": results}, indent=2))
    return 0 if all(v == "identical" for v in results.values()) else 1


if __name__ == "__main__":
    raise SystemExit(main())
