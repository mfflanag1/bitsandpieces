"""Decisive table, pre-registered criteria evaluation and post hoc checks from output/countries_main.csv."""
import json, sys, numpy as np, pandas as pd
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent)); import jlp_models as J
OUT = Path(sys.argv[1]); BCL = Path(sys.argv[2])
df = pd.read_csv(OUT / 'countries_main.csv').sort_values('country'); us = json.load(open(OUT / 'us_check.json'))
# ---- decisive table
L = ["# Decisive table — JLP-matched comparison, BCL 23 countries, 1950–2022, h = 10 (EXPLORATORY; final run)", "",
     "US validation (1890–2022, omitting 1942–1946): MLE σ_u %.4f, σ_a %.4f, σ_ν %.4f, σ_g %.4f (JLP Table 2: 0.005, 0.069, 0.001, 0.032); plug-in log BF %.2f; Bayesian log BF median %.2f, pooled %.2f, 5–95%% draw range [%.1f, %.1f] (JLP Table B1 uniform prior: 31.52); MSE ratio plug-in %.3f, posterior-median states %.3f (JLP B.1: 0.43); acceptance %.2f / %.2f." % (
      us['mle_A']['s_trend'], us['mle_A']['s_level'], us['mle_G']['s_trend'], us['mle_G']['s_level'], us['plugin_log_bf'], us['bayes_log_bf_median'], us['bayes_log_bf_pooled'], us['bayes_draw_q05_q95'][0], us['bayes_draw_q05_q95'][1], us['plugin_mse_ratio'], us['bayes_mse_ratio_postmedian'], us['acc_A'], us['acc_G']), "",
     "| Country | Scout (1890, no barrier, plug-in) log BF | 1950 plug-in log BF | JLP-matched Bayesian log BF (median draw) [5–95% draws] | Weight on A (π_G=0.9, γ=0.25) | MSE ratio A/G (posterior-median states) | JLP Table C2 | Recursive MLE log BF (from 1969) | Plug-in on same origins | Calibrated-variance log BF |",
     "|---|---|---|---|---|---|---|---|---|---|"]
for _, r in df.iterrows():
    L.append(f"| {r.country} | {r.a_scout_logbf_1890_nobarrier_module:+.1f} | {r.d_logbf_1950_barrier_plugin:+.1f} | {r.e_logbf_bayes_median:+.1f} [{r.e_logbf_draw_q05:+.1f}, {r.e_logbf_draw_q95:+.1f}] | {r.o1_weight_A_median:.2f} | {r.f_mse_ratio_postmedian:.3f} | {r.table_c2:.3f} | {r.o3_logbf_recursive20:+.1f} | {r.o3_logbf_plugin_same_origins20:+.1f} | {r.o4_logbf_calibrated_variance:+.1f} |")
L += ["", f"Counts: log BF > 0 — scout {int((df.a_scout_logbf_1890_nobarrier_module>0).sum())}/23; 1950 plug-in {int((df.d_logbf_1950_barrier_plugin>0).sum())}/23; JLP-matched Bayesian {int((df.e_logbf_bayes_median>0).sum())}/23 (weight ≥ 0.5: {int((df.o1_weight_A_median>=0.5).sum())}/23 median draw, {int((df.o1_weight_A_pooled>=0.5).sum())}/23 pooled); recursive {int((df.o3_logbf_recursive20>0).sum())}/23 (weight ≥ 0.5: {int((df.o3_weight_A_recursive20>=0.5).sum())}/23). MSE ratio < 1 in {int((df.f_mse_ratio_postmedian<1).sum())}/23 (Ireland the exception, as in JLP). Table C2 median absolute deviation {np.median(np.abs(df.table_c2_dev)):.3f}, largest {df.loc[df.table_c2_dev.abs().idxmax(),'country']} ({df.table_c2_dev.abs().max():.3f}).", "",
      f"Chains: acceptance {df[['acc_A','acc_G']].min().min():.2f}–{df[['acc_A','acc_G']].max().max():.2f}; split-half check fails for model A in {', '.join(df.loc[~df.split_ok_A,'country'])} (σ_u at the zero boundary; see long-chain check) and for no model-G chain.", "",
      "All numbers are exploratory. 'Scout' is the campaign scout's design reproduced exactly by the repository module (normalised at 1890, unconstrained, full-sample MLE)."]
(OUT / 'decisive_table.md').write_text("\n".join(L))
# ---- criteria
n_o1 = int((df.o1_weight_A_median >= 0.5).sum()); n_rec = int((df.o3_weight_A_recursive20 >= 0.5).sum())
vd = df.loc[(df.e_logbf_bayes_median > 0) & (df.o4_logbf_calibrated_variance < 0), 'country'].tolist()
rev = df.loc[(df.e_logbf_bayes_median < 0) & (df.f_mse_ratio_postmedian < 1), 'country'].tolist()
nor = df[df.country == 'NOR'].iloc[0]
res = {'V1_us': {'bayes_log_bf_median': us['bayes_log_bf_median'], 'target': 31.52, 'pass': abs(us['bayes_log_bf_median'] - 31.52) < 5},
       'V2_table_c2': {'median_abs_dev': float(np.median(np.abs(df.table_c2_dev))), 'only_irl_above_one': bool(((df.f_mse_ratio_postmedian > 1) == (df.country == 'IRL')).all()), 'pass': bool(np.median(np.abs(df.table_c2_dev)) <= 0.05 and ((df.f_mse_ratio_postmedian > 1) == (df.country == 'IRL')).all())},
       'N1': {'o1_count_weight_ge_half': n_o1, 'recursive_count': n_rec, 'drop': n_o1 - n_rec, 'median_logbf_o1': float(df.e_logbf_bayes_median.median()), 'median_logbf_recursive': float(df.o3_logbf_recursive20.median()), 'holds': bool((n_o1 - n_rec >= 5) or (np.sign(df.e_logbf_bayes_median.median()) != np.sign(df.o3_logbf_recursive20.median())))},
       'N2': {'variance_driven_as_preregistered': vd, 'holds': len(vd) >= 6, 'post_hoc_reverse_pattern_density_neg_mse_lt1': rev},
       'N3': {'norway_ladder': {k: float(nor[c]) for k, c in [('a_scout', 'a_scout_logbf_1890_nobarrier_module'), ('b_1890_nobarrier', 'b_logbf_1890_nobarrier'), ('b2_1890_barrier', 'b2_logbf_1890_barrier'), ('c_1950_nobarrier', 'c_logbf_1950_nobarrier'), ('d_1950_barrier', 'd_logbf_1950_barrier_plugin'), ('e_bayes_median', 'e_logbf_bayes_median'), ('recursive20', 'o3_logbf_recursive20'), ('mse_ratio_postmedian', 'f_mse_ratio_postmedian'), ('table_c2', 'table_c2')]},
              'norway_density_sign_flips_at_any_rung': bool(any(nor[c] > 0 for c in ['a_scout_logbf_1890_nobarrier_module', 'b2_logbf_1890_barrier', 'c_logbf_1950_nobarrier', 'd_logbf_1950_barrier_plugin', 'e_logbf_bayes_median', 'o3_logbf_recursive20'])), 'holds': False,
              'sample_start_flips_others': df.loc[(df.b_logbf_1890_nobarrier < 0) & (df.c_logbf_1950_nobarrier > 0), 'country'].tolist()},
       'chains_failing_split_half': df.loc[~(df.split_ok_A & df.split_ok_G), 'country'].tolist(),
       'scout_exceptions_resolved': {c: {'scout': float(df.loc[df.country == c, 'a_scout_logbf_1890_nobarrier_module'].iloc[0]), 'jlp_matched_bayes': float(df.loc[df.country == c, 'e_logbf_bayes_median'].iloc[0]), 'mse_ratio': float(df.loc[df.country == c, 'f_mse_ratio_postmedian'].iloc[0])} for c in ['CHL', 'FIN', 'GBR', 'IRL', 'MEX', 'NOR', 'PRT', 'SWE']}}
json.dump(res, open(OUT / 'criteria_evaluation.json', 'w'), indent=1)
# ---- post hoc: decade profile and heteroskedasticity
out = {}
for c in ['NOR', 'FIN', 'GBR', 'MEX', 'IRL', 'BEL', 'DEU']:
    p = np.load(OUT / f'cls_path_median_{c}.npy'); inc = np.diff(np.concatenate([[0], p])); tgt = np.arange(1960, 1960 + len(p))
    out[c] = {'final': float(p[-1]), 'by_target_decade': {f"{d}s": float(inc[(tgt >= d) & (tgt < d + 10)].sum()) for d in range(1960, 2030, 10)}}
json.dump(out, open(OUT / 'disagreement_time_profile.json', 'w'), indent=1)
d = J.load_bcl_tfp(str(BCL)); rows = []
for c in sorted(d):
    yrs, y = J.make_series(d[c], 1950, 2022); dy = np.diff(y); dl = np.diff(np.log(y))
    rows.append(dict(country=c, level_sd_late_over_early=float(np.std(dy[yrs[1:] >= 1990]) / np.std(dy[yrs[1:] <= 1982])), log_sd_late_over_early=float(np.std(dl[yrs[1:] >= 1990]) / np.std(dl[yrs[1:] <= 1982]))))
h = pd.DataFrame(rows); h.to_csv(OUT / 'heteroskedasticity_check.csv', index=False); m = df.merge(h, on='country')
het = {'median_ratio_density_additive': float(m.loc[m.e_logbf_bayes_median > 0, 'level_sd_late_over_early'].median()), 'median_ratio_density_geometric': float(m.loc[m.e_logbf_bayes_median < 0, 'level_sd_late_over_early'].median()),
       'corr_ratio_logbf': float(np.corrcoef(m.level_sd_late_over_early, m.e_logbf_bayes_median)[0, 1]), 'ratios_density_geometric': m.loc[m.e_logbf_bayes_median < 0, ['country', 'level_sd_late_over_early']].round(2).values.tolist()}
json.dump(het, open(OUT / 'heteroskedasticity_summary.json', 'w'), indent=1)
print(json.dumps({'V1': res['V1_us'], 'V2': res['V2_table_c2'], 'N1': res['N1'], 'N2': res['N2'], 'N3_norway': res['N3']['norway_ladder'], 'N3_flips_others': res['N3']['sample_start_flips_others'], 'chains': res['chains_failing_split_half'], 'het': het, 'decades': {c: {k: round(v, 1) for k, v in out[c]['by_target_decade'].items()} for c in ['NOR', 'FIN']}}, indent=0))
