"""Run the pre-registered outcomes O1–O5 for the 23 BCL countries (EXPLORATORY).

Usage: python run_countries.py <repo_root> <out_dir>
"""
from __future__ import annotations

import json
import sys
import time
import warnings
from pathlib import Path

import numpy as np
import pandas as pd

sys.path.insert(0, str(Path(__file__).resolve().parent))
import jlp_models as J  # noqa: E402

warnings.filterwarnings("ignore")
BCL = Path(sys.argv[1])  # bcl_database.xlsx (v2.6); see ../data/fetch_inputs.py
REPO = Path(__file__).resolve().parents[2]  # folder root, for src/
OUT = Path(sys.argv[2])
OUT.mkdir(parents=True, exist_ok=True)
H = 10
TABLE_C2 = {"AUS": 0.606, "AUT": 0.470, "BEL": 0.587, "CAN": 0.629, "CHE": 0.607, "CHL": 0.692, "DEU": 0.376,
            "DNK": 0.591, "ESP": 0.418, "FIN": 0.822, "FRA": 0.560, "GBR": 0.642, "GRC": 0.590, "IRL": 1.276,
            "ITA": 0.581, "JPN": 0.452, "MEX": 0.799, "NLD": 0.580, "NOR": 0.788, "NZL": 0.507, "PRT": 0.553,
            "SWE": 0.580, "USA": 0.588}
MH = dict(n_burn=10000, n_keep=30000, thin=30)  # pre-registered lengths

log = open(OUT / "run_log.txt", "a")


def say(msg: str) -> None:
    print(msg, flush=True)
    log.write(msg + "\n"); log.flush()


data = J.load_bcl_tfp(str(BCL))
countries = sorted(TABLE_C2)

# ---------------------------------------------------------------- US check (V1)
t0 = time.time()
yrs, yus = J.make_series(data["USA"], 1890, 2022, omit=tuple(range(1942, 1947)))
pl = J.plugin_comparison(yus, H, True)
bay = J.bayesian_comparison(yus, H, True, seed=100, **MH)
us = {"mle_A": pl["A"], "mle_G": pl["G"], "plugin_log_bf": pl["log_bf"], "plugin_mse_ratio": pl["mse_ratio"],
      "bayes_log_bf_median": bay["log_bf_median"], "bayes_log_bf_pooled": bay["log_bf_pooled"],
      "bayes_draw_q05_q95": [bay["log_bf_draw_q05"], bay["log_bf_draw_q95"]],
      "bayes_weight_A_median": bay["weight_A_median"], "bayes_mse_ratio_postmedian": bay["mse_ratio_postmedian"],
      "post_median_A": bay["A"]["median"], "post_median_G": bay["G"]["median"],
      "acc_A": bay["A"]["acc"], "acc_G": bay["G"]["acc"], "split_ok": [bay["A"]["split_ok"], bay["G"]["split_ok"]],
      "n_origins": bay["n_origins"], "targets": {"table2": {"s_u": 0.005, "s_a": 0.069, "s_nu": 0.001, "s_g": 0.032},
                                                   "bayes_log_bf": 31.52, "mse_ratio": 0.43}}
json.dump(us, open(OUT / "us_check.json", "w"), indent=1)
say(f"US check: plug-in logBF {pl['log_bf']:.2f}; Bayesian median {bay['log_bf_median']:.2f} pooled {bay['log_bf_pooled']:.2f} "
    f"[{bay['log_bf_draw_q05']:.1f},{bay['log_bf_draw_q95']:.1f}]; MSE ratio post-median {bay['mse_ratio_postmedian']:.3f}; "
    f"acc A {bay['A']['acc']:.2f} G {bay['G']['acc']:.2f}; {time.time()-t0:.0f}s")

# ---------------------------------------------------------------- scout's exact design (ladder rung a)
sys.path.insert(0, str(REPO))
from src.additive_growth import prepare_annual_series, compare_predictive_performance  # noqa: E402

rows = []
for c in countries:
    t0 = time.time()
    d = data[c]
    r = {"country": c}
    # rung a: scout's design (repo module, 1890 start, normalised at 1890, unconstrained, full-sample MLE)
    s = pd.Series({y: v for y, v in d.items() if 1890 <= y <= 2022})
    a = prepare_annual_series(s, omit_years=(), normalize=True)
    sc = compare_predictive_performance(a, horizon=H)
    r["a_scout_logbf_1890_nobarrier_module"] = sc.cumulative_log_bayes_factor
    r["a_scout_rmse_ratio"] = sc.additive_rmse / sc.geometric_rmse
    # rung b: own code, same design
    _, y1890 = J.make_series(d, 1890, 2022)
    pb = J.plugin_comparison(y1890, H, False)
    r["b_logbf_1890_nobarrier"] = pb["log_bf"]; r["b_mse_ratio_1890_nobarrier"] = pb["mse_ratio"]
    # rung b': 1890 with barrier
    pb2 = J.plugin_comparison(y1890, H, True)
    r["b2_logbf_1890_barrier"] = pb2["log_bf"]; r["b2_mse_ratio_1890_barrier"] = pb2["mse_ratio"]
    # rung c: 1950 sample, no barrier
    _, y = J.make_series(d, 1950, 2022)
    pc = J.plugin_comparison(y, H, False)
    r["c_logbf_1950_nobarrier"] = pc["log_bf"]; r["c_mse_ratio_1950_nobarrier"] = pc["mse_ratio"]
    # rung d = O2: 1950 sample, barrier, plug-in
    pdg = J.plugin_comparison(y, H, True)
    r["d_logbf_1950_barrier_plugin"] = pdg["log_bf"]; r["d_mse_ratio_1950_barrier_plugin"] = pdg["mse_ratio"]
    r["mle_A_s_level"], r["mle_A_s_trend"] = pdg["A"]["s_level"], pdg["A"]["s_trend"]
    r["mle_G_s_level"], r["mle_G_s_trend"] = pdg["G"]["s_level"], pdg["G"]["s_trend"]
    r["mle_converged"] = bool(pdg["A"]["converged"] and pdg["G"]["converged"])
    r["n_origins"] = pdg["n_origins"]
    # O4: calibrated-variance log BF (plug-in states)
    r["o4_logbf_calibrated_variance"] = J.calibrated_variance_log_bf(y, pdg["paths"]["A"]["sp"], pdg["paths"]["G"]["sp"], H)
    # rung e = O1: Bayesian
    by = J.bayesian_comparison(y, H, True, seed=1000 + 7 * countries.index(c), **MH)
    r["e_logbf_bayes_median"] = by["log_bf_median"]; r["e_logbf_bayes_pooled"] = by["log_bf_pooled"]
    r["e_logbf_draw_q05"], r["e_logbf_draw_q95"] = by["log_bf_draw_q05"], by["log_bf_draw_q95"]
    r["o1_weight_A_median"], r["o1_weight_A_pooled"] = by["weight_A_median"], by["weight_A_pooled"]
    r["post_A_s_level"], r["post_A_s_trend"] = by["A"]["median"]
    r["post_G_s_level"], r["post_G_s_trend"] = by["G"]["median"]
    r["acc_A"], r["acc_G"] = by["A"]["acc"], by["G"]["acc"]
    r["split_ok_A"], r["split_ok_G"] = by["A"]["split_ok"], by["G"]["split_ok"]
    # rung f = Table C2: MSE ratio with posterior-median filtered trends
    r["f_mse_ratio_postmedian"] = by["mse_ratio_postmedian"]; r["table_c2"] = TABLE_C2[c]
    r["table_c2_dev"] = by["mse_ratio_postmedian"] - TABLE_C2[c]
    np.save(OUT / f"cls_path_median_{c}.npy", by["cls_path_median"])
    # O3: recursive MLE
    rc20 = J.recursive_comparison(y, H, True, min_obs=20)
    rc15 = J.recursive_comparison(y, H, True, min_obs=15)
    r["o3_logbf_recursive20"], r["o3_mse_ratio_recursive20"], r["o3_n20"] = rc20["log_bf"], rc20["mse_ratio"], rc20["n_origins"]
    r["o3_logbf_recursive15"], r["o3_mse_ratio_recursive15"], r["o3_n15"] = rc15["log_bf"], rc15["mse_ratio"], rc15["n_origins"]
    # plug-in restricted to the recursive origins for a like-for-like comparison
    org20 = J.common_origins(y, H); org20 = org20[org20 >= rc20["first_origin_index"]]
    spA = J.score_path(y, "A", pdg["A"]["s_level"], pdg["A"]["s_trend"], H, True, org20)
    spG = J.score_path(y, "G", pdg["G"]["s_level"], pdg["G"]["s_trend"], H, True, org20)
    r["o3_logbf_plugin_same_origins20"] = float(np.sum(spA["log_score"] - spG["log_score"]))
    r["o3_weight_A_recursive20"] = J.posterior_weight(rc20["log_bf"])
    rows.append(r)
    say(f"{c}: scout {r['a_scout_logbf_1890_nobarrier_module']:+.1f} | 1890 nob {pb['log_bf']:+.1f} bar {pb2['log_bf']:+.1f} | "
        f"1950 nob {pc['log_bf']:+.1f} bar {pdg['log_bf']:+.1f} | bayes med {by['log_bf_median']:+.1f} pooled {by['log_bf_pooled']:+.1f} "
        f"w={by['weight_A_median']:.2f} | MSE C2 {by['mse_ratio_postmedian']:.3f} vs {TABLE_C2[c]:.3f} | rec20 {rc20['log_bf']:+.1f} "
        f"(plug same {r['o3_logbf_plugin_same_origins20']:+.1f}) | calvar {r['o4_logbf_calibrated_variance']:+.1f} | "
        f"acc {by['A']['acc']:.2f}/{by['G']['acc']:.2f} | {time.time()-t0:.0f}s")
    pd.DataFrame(rows).to_csv(OUT / "countries_main.csv", index=False)

df = pd.DataFrame(rows)
summary = {
    "n_countries": len(df),
    "table_c2_median_abs_dev": float(np.median(np.abs(df["table_c2_dev"]))),
    "table_c2_max_abs_dev": float(np.max(np.abs(df["table_c2_dev"]))),
    "table_c2_only_irl_above_one": bool(((df["f_mse_ratio_postmedian"] > 1) == (df["country"] == "IRL")).all()),
    "o1_countries_weight_A_ge_half_median": int((df["o1_weight_A_median"] >= 0.5).sum()),
    "o1_countries_weight_A_ge_half_pooled": int((df["o1_weight_A_pooled"] >= 0.5).sum()),
    "o1_countries_logbf_pos_median": int((df["e_logbf_bayes_median"] > 0).sum()),
    "o2_countries_logbf_pos_plugin": int((df["d_logbf_1950_barrier_plugin"] > 0).sum()),
    "o3_countries_logbf_pos_recursive20": int((df["o3_logbf_recursive20"] > 0).sum()),
    "o3_countries_weight_A_ge_half_recursive20": int((df["o3_weight_A_recursive20"] >= 0.5).sum()),
    "o3_countries_logbf_pos_recursive15": int((df["o3_logbf_recursive15"] > 0).sum()),
    "o3_median_logbf_recursive20": float(df["o3_logbf_recursive20"].median()),
    "o3_median_logbf_plugin_same_origins20": float(df["o3_logbf_plugin_same_origins20"].median()),
    "o1_median_logbf_bayes": float(df["e_logbf_bayes_median"].median()),
    "o4_variance_driven_countries": df.loc[(df["e_logbf_bayes_median"] > 0) & (df["o4_logbf_calibrated_variance"] < 0), "country"].tolist(),
    "o4_mse_above_one_but_logbf_pos": df.loc[(df["e_logbf_bayes_median"] > 0) & (df["f_mse_ratio_postmedian"] > 1), "country"].tolist(),
    "scout_geometric_countries": df.loc[df["a_scout_logbf_1890_nobarrier_module"] < 0, "country"].tolist(),
    "ladder_sign_flips": {
        "a_to_c_sample_1890_to_1950": df.loc[np.sign(df["b_logbf_1890_nobarrier"]) != np.sign(df["c_logbf_1950_nobarrier"]), "country"].tolist(),
        "c_to_d_barrier": df.loc[np.sign(df["c_logbf_1950_nobarrier"]) != np.sign(df["d_logbf_1950_barrier_plugin"]), "country"].tolist(),
        "d_to_e_posterior": df.loc[np.sign(df["d_logbf_1950_barrier_plugin"]) != np.sign(df["e_logbf_bayes_median"]), "country"].tolist(),
        "b_to_b2_barrier_at_1890": df.loc[np.sign(df["b_logbf_1890_nobarrier"]) != np.sign(df["b2_logbf_1890_barrier"]), "country"].tolist(),
    },
    "chains_failing_diagnostics": df.loc[~(df["split_ok_A"] & df["split_ok_G"]) | (df["acc_A"] < 0.15) | (df["acc_A"] > 0.5) | (df["acc_G"] < 0.15) | (df["acc_G"] > 0.5), "country"].tolist(),
}
json.dump(summary, open(OUT / "summary.json", "w"), indent=1)
say("SUMMARY " + json.dumps(summary))
say("DONE")
