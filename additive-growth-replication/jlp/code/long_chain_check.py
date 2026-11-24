"""Longer chains for countries whose model-A split-half diagnostic failed (sigma_u at the zero boundary)."""
import sys, json, numpy as np; from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent)); import jlp_models as J
OUT = Path(sys.argv[1]); BCL = Path(sys.argv[2]); d = J.load_bcl_tfp(str(BCL))
import pandas as pd; m = pd.read_csv(OUT / 'countries_main.csv').set_index('country'); res = {}
for c in [c for c in m.index if not m.loc[c, 'split_ok_A']]:
    yrs, y = J.make_series(d[c], 1950, 2022)
    b = J.bayesian_comparison(y, 10, True, seed=5000 + len(c), n_burn=10000, n_keep=60000, thin=60)
    res[c] = {'short_logbf_median': float(m.loc[c, 'e_logbf_bayes_median']), 'long_logbf_median': b['log_bf_median'], 'long_logbf_pooled': b['log_bf_pooled'],
              'long_weight_A': b['weight_A_median'], 'long_mse_ratio': b['mse_ratio_postmedian'], 'short_mse_ratio': float(m.loc[c, 'f_mse_ratio_postmedian']),
              'long_split_ok_A': b['A']['split_ok'], 'long_acc_A': b['A']['acc'], 'post_median_A': b['A']['median']}
    print(c, {k: (round(v, 3) if isinstance(v, float) else v) for k, v in res[c].items()})
json.dump(res, open(OUT / 'long_chain_check.json', 'w'), indent=1)
