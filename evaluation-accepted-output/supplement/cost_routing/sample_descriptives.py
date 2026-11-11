#!/usr/bin/env python
"""Descriptive facts about the Section 5 cost sample quoted in the manuscript's Data section.

Quoted in Section 4 and Table 6: human-baseline range, dollars per baseline hour, runs per cell.
Uses the unmodified routing module (63_metr_accepted_output_routing.py, same directory)
to load and filter the pinned run file, then prints the facts.

Usage: python sample_descriptives.py --runs /path/to/time-horizon-1-1/runs.jsonl
"""
import argparse
import importlib.util
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
spec = importlib.util.spec_from_file_location("m", HERE / "63_metr_accepted_output_routing.py")
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

parser = argparse.ArgumentParser()
parser.add_argument("--runs", required=True, type=Path)
args = parser.parse_args()
runs, digest, _ = m.load_runs(args.runs)
s = m.analysis_sample(runs)
per_hour = s["human_cost"] / (s["human_minutes"] / 60.0)
cells = s.groupby(["alias", "task_id"]).size()
print(f"input sha256 {digest}")
print(f"analysis rows {len(s)}; cells {len(cells)}; runs per cell min {cells.min()} max {cells.max()}")
print(f"tasks by alias {s.groupby('alias')['task_id'].nunique().to_dict()}")
print(f"human baseline minutes min {s['human_minutes'].min():.4f} max {s['human_minutes'].max():.3f}")
print(f"human_cost per baseline hour min {per_hour.min():.6f} max {per_hour.max():.6f}")
