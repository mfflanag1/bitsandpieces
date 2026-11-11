#!/usr/bin/env python
"""Token-priced update (11 Nov 2026): Section 5 estimands for the 18 configurations
without recorded generation cost, plus a calibration on the two that have both.

Reads: the pinned METR TH1.1 run file (digest checked by the shipped loader) and
price_table.csv. Reuses the shipped policy code unchanged (imported read-only from
../accepted_output/as_shipped/). Writes only into ./results/.

Run:  <venv>/bin/python token_update.py --runs <path to runs.jsonl>
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import sys
from itertools import combinations
from pathlib import Path

import numpy as np
import pandas as pd

HERE = Path(__file__).resolve().parent
SHIPPED = HERE.parent / "cost_routing"  # routing module and its results/
OUT = HERE / "results"
sys.path.insert(0, str(SHIPPED))
spec = importlib.util.spec_from_file_location(
    "routing", SHIPPED / "63_metr_accepted_output_routing.py")
routing = importlib.util.module_from_spec(spec)
spec.loader.exec_module(routing)
from accepted_output_cost import accepted_output_saving, optimal_route  # noqa: E402

COST_CONFIGS = ("GPT-4 0314", "o1-preview")
SCENARIOS = ("floor", "input", "blend", "output")
BLEND_OUTPUT_SHARE = 0.1387  # o1-preview: (21.241 - 15) / (60 - 15), calibration below
V_GDPVAL = 0.24


def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def price_runs(sample: pd.DataFrame, prices: pd.DataFrame, scenario: str) -> pd.DataFrame:
    """Replace generation_cost by tokens_count x a per-token list price."""
    p = prices.set_index("alias")
    s = sample.copy()
    inp = s.alias.map(p.input_usd_per_m)
    out = s.alias.map(p.long_output_usd_per_m.fillna(p.output_usd_per_m))
    cache = s.alias.map(p.cache_read_usd_per_m.fillna(p.input_usd_per_m))
    blend = inp + BLEND_OUTPUT_SHARE * (s.alias.map(p.output_usd_per_m) - inp)
    rate = {"floor": cache, "input": inp, "blend": blend, "output": out}[scenario]
    s["generation_cost"] = s.tokens_count * rate / 1e6
    return s


def depth_table(sample: pd.DataFrame, ks=(1, 2, 3), v: float = 0.0) -> pd.DataFrame:
    """Shipped validation_depth_frontier logic (every subset of k other runs), with
    review share v, on the common set of cells with more than max(ks) runs, and the
    E2 break-even against the better constant policy on that same task set.
    G = k * mean attempt cost (paper convention); G_rev also charges review on the
    validation runs, k * (mean c + v H)."""
    rows = []
    kmax = max(ks)
    for alias, agent in sample.groupby("alias", sort=True):
        tasks = [t for _, t in agent.groupby("task_id", sort=True)]
        kept = [t for t in tasks if len(t) > kmax]
        for k in ks:
            H = K = G = Grev = KF = 0.0
            for task in kept:
                y = task.score_binarized.to_numpy(float)
                c = task.generation_cost.to_numpy(float)
                h = float(task.human_cost.iloc[0])
                n = len(task)
                costs = []
                for held in range(n):
                    pool = [i for i in range(n) if i != held]
                    sav = float(accepted_output_saving(y[held], c[held], h, verification_cost=v * h))
                    for tr in combinations(pool, k):
                        tr = list(tr)
                        a = bool(optimal_route(y[tr].mean(), c[tr].mean(), h, verification_cost=v * h))
                        costs.append(h - a * sav)
                H += h
                K += float(np.mean(costs))
                G += k * float(c.mean())
                Grev += k * (float(c.mean()) + v * h)
                KF += float(np.mean(h - accepted_output_saving(y, c, h, verification_cost=v * h)))
            gain = (H - K) - max(0.0, H - KF)
            rows.append(dict(alias=alias, v=v, k=k, tasks=len(kept), tasks_dropped=len(tasks) - len(kept),
                             cost_ratio=K / H, attempt_every_ratio=KF / H,
                             best_constant_ratio=min(1.0, KF / H),
                             gain_over_best_constant=gain / H,
                             validation_cost_share=G / H,
                             break_even_vs_best_constant=(G / gain if gain > 0 else np.inf),
                             break_even_with_review_of_validation=(Grev / gain if gain > 0 else np.inf)))
    return pd.DataFrame(rows)


def depth_all(sample: pd.DataFrame) -> pd.DataFrame:
    out = []
    for v in (0.0, V_GDPVAL):
        out.append(depth_table(sample, (1, 2, 3), v))
        # k = 4 only for configurations whose every cell has at least five runs
        full = sample.groupby("alias").filter(
            lambda a: a.groupby("task_id").size().min() >= 5)
        if len(full):
            d4 = depth_table(full, (4,), v)
            out.append(d4)
    return pd.concat(out, ignore_index=True)


def summary_rows(cells: pd.DataFrame, cells_v: pd.DataFrame) -> pd.DataFrame:
    rows = []
    for alias, g in cells.groupby("alias", sort=True):
        H = g.human_cost
        hours = H / 143.61
        gv = cells_v[cells_v.alias == alias]
        p, c = g.success_probability, g.attempt_cost
        r = {k: g[k].sum() / H.sum() for k in routing.POLICIES[1:]}
        rv = {k: gv[k].sum() / gv.human_cost.sum() for k in
              ("deploy_all_then_fallback", "repeated_task_plugin", "perfect_outcome_information")}
        oracle = 1 - r["perfect_outcome_information"]
        rows.append(dict(
            alias=alias, tasks=len(g), runs=int(g.attempts.sum()),
            mean_p=p.mean(), H_weighted_p=(p * H).sum() / H.sum(),
            share_H_ge_1h=H[hours >= 1].sum() / H.sum(),
            sum_c_over_sum_H=c.sum() / H.sum(),
            mean_cost_per_run=(g.attempt_cost * g.attempts).sum() / g.attempts.sum(),
            **{f"R_{k}": v for k, v in r.items()},
            gap_attempt_minus_sc=r["deploy_all_then_fallback"] - r["source_success_contingent"],
            plugin_realization=((1 - r["repeated_task_plugin"]) / oracle if oracle > 0 else np.nan),
            R_attempt_every_v024=rv["deploy_all_then_fallback"],
            saving_plugin_v024=1 - rv["repeated_task_plugin"],
            at_means_attempt_every_v024=(c.mean() + V_GDPVAL * H.mean() + (1 - p.mean()) * H.mean()) / H.mean(),
        ))
    return pd.DataFrame(rows)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs", type=Path, required=True)
    args = ap.parse_args()
    OUT.mkdir(exist_ok=True)
    runs, digest, nbytes = routing.load_runs(args.runs)
    prices = pd.read_csv(HERE / "price_table.csv")
    log = {"runs_sha256": digest, "runs_bytes": nbytes,
           "shipped_routing_sha256": sha(SHIPPED / "63_metr_accepted_output_routing.py"),
           "shipped_cost_sha256": sha(SHIPPED / "accepted_output_cost.py"),
           "price_table_sha256": sha(HERE / "price_table.csv")}

    base = runs[runs.alias.ne("human") & runs.score_binarized.notna()
                & runs.human_source.eq("baseline")]
    # Same cell definition as the paper: alias x task_id. Check no cell mixes agents.
    tok = base[base.tokens_count.gt(0)].copy()
    agent = tok.scaffold.str.contains("triframe")
    mixed = tok.assign(tri=agent).groupby(["alias", "task_id"]).tri.nunique().gt(1).sum()
    log["cells_mixing_react_and_triframe"] = int(mixed)

    # ---- 1. Calibration on the two configurations with both fields --------------
    cal_lines = []
    cal = tok[tok.alias.isin(COST_CONFIGS) & tok.generation_cost.gt(0)].copy()
    for a, g in cal.groupby("alias"):
        per_m = g.generation_cost / g.tokens_count * 1e6
        pr = prices.set_index("alias").loc[a]
        cal_lines.append(
            f"{a}: runs={len(g)} tasks={g.task_id.nunique()} recorded $/Mtok aggregate="
            f"{g.generation_cost.sum() / g.tokens_count.sum() * 1e6:.3f} run-level min/median/max="
            f"{per_m.min():.2f}/{per_m.median():.2f}/{per_m.max():.2f}; list in/out/cache="
            f"{pr.input_usd_per_m}/{pr.output_usd_per_m}/{pr.cache_read_usd_per_m}; "
            f"runs with recorded $/Mtok in [floor, output]: "
            f"{((per_m >= (pr.cache_read_usd_per_m if pd.notna(pr.cache_read_usd_per_m) else pr.input_usd_per_m) - 1e-9) & (per_m <= pr.output_usd_per_m + 1e-9)).mean():.4f}; "
            f"implied output-token share at aggregate (no caching) = "
            f"{(g.generation_cost.sum() / g.tokens_count.sum() * 1e6 - pr.input_usd_per_m) / (pr.output_usd_per_m - pr.input_usd_per_m):.4f}")
    cal_rows = []
    variants = {"recorded": cal}
    variants.update({s: price_runs(cal, prices, s) for s in SCENARIOS})
    for name, s in variants.items():
        cells = routing.build_task_cells(s)
        for a, g in cells.groupby("alias"):
            H = g.human_cost.sum()
            cal_rows.append(dict(alias=a, cost=name, tasks=len(g),
                                 **{k: g[k].sum() / H for k in routing.POLICIES[1:]}))
    cal_df = pd.DataFrame(cal_rows)
    cal_df.to_csv(OUT / "calibration_policy_ratios.csv", index=False)
    cal_dep = []
    for name, s in variants.items():
        d = depth_all(s)
        d.insert(1, "cost", name)
        cal_dep.append(d)
    cal_dep = pd.concat(cal_dep)
    cal_dep.to_csv(OUT / "calibration_validation_depths.csv", index=False)

    # ---- 2. The 18 configurations ------------------------------------------------
    priced = prices[prices.role.eq("priced")].alias.tolist()
    sample18 = tok[tok.alias.isin(priced)].copy()
    assert sample18.generation_cost.eq(0).all()
    log["sample18_rows"] = len(sample18)
    paper_tasks = set(routing.analysis_sample(runs).task_id)
    tasks18 = set(sample18.task_id)
    log["task_overlap"] = {"paper_cost_sample_tasks": len(paper_tasks), "sample18_tasks": len(tasks18),
                           "common": len(paper_tasks & tasks18)}
    log["sample18_tasks_by_alias"] = sample18.groupby("alias").task_id.nunique().to_dict()
    all_summ, all_dep = [], []
    for scen in SCENARIOS:
        s = price_runs(sample18, prices, scen)
        cells = routing.build_task_cells(s)
        cells_v = routing.build_task_cells(s, verification_share=V_GDPVAL)
        summ = summary_rows(cells, cells_v)
        summ.insert(1, "scenario", scen)
        all_summ.append(summ)
        dep = depth_all(s)
        dep.insert(1, "scenario", scen)
        all_dep.append(dep)
        if scen in ("input", "blend"):
            cells.to_csv(OUT / f"task_policy_cells_{scen}.csv", index=False)
            _, intervals = routing.bootstrap_primary(cells)
            intervals.to_csv(OUT / f"bootstrap_intervals_{scen}.csv", index=False)
    summ = pd.concat(all_summ, ignore_index=True)
    dep = pd.concat(all_dep, ignore_index=True)
    summ.to_csv(OUT / "policy_summary_18.csv", index=False)
    dep.to_csv(OUT / "validation_depths_18.csv", index=False)

    # Same task set as the cost configurations: HCAST + RE-Bench only (no SWAA).
    s = price_runs(sample18[sample18.task_source.ne("SWAA")], prices, "input")
    cells = routing.build_task_cells(s)
    cells_v = routing.build_task_cells(s, verification_share=V_GDPVAL)
    ns = summary_rows(cells, cells_v)
    ns.to_csv(OUT / "policy_summary_18_noSWAA_input.csv", index=False)

    (OUT / "run_log.json").write_text(json.dumps(log, indent=2, default=str) + "\n")
    pd.set_option("display.width", 250)
    pd.set_option("display.max_columns", 40)
    pd.set_option("display.max_rows", 200)
    print(json.dumps(log, indent=2, default=str))
    print("\n== Calibration\n" + "\n".join(cal_lines))
    print(cal_df.round(4).to_string(index=False))
    print(cal_dep.round(4).to_string(index=False))
    print("\n== 18 configurations")
    print(summ.round(4).to_string(index=False))
    print(dep.round(4).to_string(index=False))
    print("\n== 18 configurations, no SWAA, input price")
    print(ns.round(4).to_string(index=False))


if __name__ == "__main__":
    main()
