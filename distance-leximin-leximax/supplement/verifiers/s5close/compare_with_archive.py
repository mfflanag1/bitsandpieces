#!/usr/bin/env python3
"""Compare the re-run five-player verdicts (batch3_1_2_noanch_<k>.json, k = 0..5)
with the archived ones in archived_verdicts/.  Exit 0 only if both cover the same
2961 configurations, every verdict agrees, and none is feasible or an error."""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load(directory):
    rows = {}
    for k in range(6):
        for r in json.loads((directory / f"batch3_1_2_noanch_{k}.json").read_text()):
            rows[json.dumps([r["lmin"], r["lmax"], r["tbl"]])] = (r.get("feasible"), r.get("error"))
    return rows


new, old = load(HERE), load(HERE / "archived_verdicts")
summary = {
    "configurations_rerun": len(new),
    "configurations_archived": len(old),
    "same_configuration_set": set(new) == set(old),
    "all_verdicts_agree": set(new) == set(old) and all(new[k] == old[k] for k in new),
    "feasible_rerun": sum(1 for v in new.values() if v[0]),
    "errors_rerun": sum(1 for v in new.values() if v[1]),
}
print(json.dumps(summary, indent=2))
ok = (summary["configurations_rerun"] == 2961 and summary["all_verdicts_agree"]
      and summary["feasible_rerun"] == 0 and summary["errors_rerun"] == 0)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
