#!/usr/bin/env python3
"""Derived figures quoted in Sections 1 and 5 (aggregation at means, v = 0.27,
concentration on long tasks, break-evens against the better constant policy,
horizon ranges). Reads only results/ written by 63_metr_accepted_output_routing.py.
Run: python recompute_fixes.py"""
from pathlib import Path
import pandas as pd, numpy as np
R = str(Path(__file__).resolve().parent / 'results') + '/'
cells = pd.read_csv(R + 'task_policy_cells.csv')
pol = pd.read_csv(R + 'policy_summary.csv')
vd = pd.read_csv(R + 'validation_depths.csv')
vh = pd.read_csv(R + 'validation_horizons.csv')
vf = pd.read_csv(R + 'verification_frontier.csv')
WAGE = 143.61

print('== E1. Two aggregations of the attempt-every (try-once) cost on METR')
print('GDPval review share by cost 86/361 = %.4f; by time 109/404 = %.4f' % (86/361, 109/404))
for a, g in cells.groupby('alias'):
    H, c, p = g.human_cost, g.attempt_cost, g.success_probability
    print(f'{a}: tasks={len(g)} mean p={p.mean():.4f} human-cost-weighted p={(p*H).sum()/H.sum():.4f} '
          f'sum c/sum H={c.sum()/H.sum():.4f}')
    # check that the stored per-task column is c + (1-p)H
    assert np.allclose(g.deploy_all_then_fallback, c + (1 - p) * H)
    for v in (0.0, 0.24, 0.27):
        per_task = (c + v * H + (1 - p) * H).sum() / H.sum()          # paper: sum_t K_t / sum_t H_t
        plug = (c.mean() + v * H.mean() + (1 - p.mean()) * H.mean()) / H.mean()  # GDPval: plug-in at means
        print(f'   v={v:.2f}: per-task ratio {per_task:.4f} (human/agent {1/per_task:.3f}x) | '
              f'plug-in at means {plug:.4f} (human/agent {1/plug:.3f}x)')

print('\n== Concentration on long tasks (human time from human_cost / $143.61 per hour)')
cells['hours'] = cells.human_cost / WAGE
bins = [0, 1/60, 15/60, 1, 4, np.inf]; labels = ['<1 min', '1-15 min', '15-60 min', '1-4 h', '>=4 h']
cells['bin'] = pd.cut(cells.hours, bins, right=False, labels=labels)
pols = ['source_success_contingent', 'deploy_all_then_fallback', 'repeated_task_plugin', 'perfect_outcome_information']
for a, g in cells.groupby('alias'):
    H = g.human_cost.sum()
    print(f'{a}: share of sum H from tasks >= 1 h: {g.human_cost[g.hours >= 1].sum()/H:.4f} '
          f'({(g.hours >= 1).sum()} of {len(g)} tasks); >= 4 h: {g.human_cost[g.hours >= 4].sum()/H:.4f} ({(g.hours>=4).sum()} tasks)')
    for b, gb in g.groupby('bin', observed=True):
        Hb = gb.human_cost.sum()
        r = {k: gb[k].sum() / Hb for k in pols}
        print(f'   {b:>9}: n={len(gb):3d} shareH={Hb/H:.4f} mean p={gb.success_probability.mean():.3f} '
              + ' '.join(f'{k[:12]}={v:.3f}' for k, v in r.items()))
    for lo, name in ((g.hours < 1, '<1 h'), (g.hours >= 1, '>=1 h')):
        gb = g[lo]; Hb = gb.human_cost.sum()
        r = {k: gb[k].sum() / Hb for k in pols}
        sav = {k: (gb.human_cost - gb[k]).sum() / H for k in pols}
        print(f'   {name:>6}: n={len(gb)} ratios ' + ' '.join(f'{k[:12]}={v:.4f}' for k, v in r.items())
              + ' | contribution to total saving (share of total H): ' + ' '.join(f'{k[:12]}={v:+.4f}' for k, v in sav.items()))

print('\n== E2. Break-even against the best policy with no task-level information')
for a, g in vd.groupby('alias'):
    H = cells[cells.alias == a].human_cost.sum()
    att = pol[(pol.alias == a) & (pol.weighting == 'equal_task_weight') & (pol.policy == 'deploy_all_then_fallback')].saving_share.iloc[0]
    v0 = max(0.0, att)   # constant policies only: human-only (0) or attempt-every
    print(f'{a}: attempt-every saving {att:+.4f}; V(I_0) used = {v0:.4f}')
    for _, r in g.iterrows():
        inc = (r.gross_saving_share - v0) * H
        be = r.validation_cost / inc if inc > 0 else np.inf
        print(f'   k={int(r.validation_attempts_per_task)}: cost ratio {1-r.gross_saving_share:.4f} gross saving {r.gross_saving_share:.4f} '
              f'increment over V(I_0) {r.gross_saving_share - v0:.4f}; break-even vs human-only {r.break_even_future_cycles:.2f}, vs V(I_0) {be:.2f}')
for a in vh.alias.unique():
    g = vh[vh.alias == a].copy()
    H = cells[cells.alias == a].human_cost.sum()
    att = max(0.0, pol[(pol.alias == a) & (pol.weighting == 'equal_task_weight') & (pol.policy == 'deploy_all_then_fallback')].saving_share.iloc[0])
    g.loc[g.validation_attempts_per_task == 0, 'net_saving'] = g.future_cycles * att * H
    best = g.loc[g.groupby('future_cycles').net_saving.idxmax()].sort_values('future_cycles')
    runs = []
    for _, r in best.iterrows():
        k, N = int(r.validation_attempts_per_task), int(r.future_cycles)
        if runs and runs[-1][0] == k: runs[-1][2] = N
        else: runs.append([k, N, N])
    print(f'{a} optimal k by N (k=0 is the better constant policy), N=1..{g.future_cycles.max()}: '
          + '; '.join(f'k={k}: N={lo}-{hi}' for k, lo, hi in runs))

print('\n== Table 3 entries (routed saving, %) and the end of the Figure 1 grid')
for v in (0.0, 0.20, 0.24, 0.25):
    s = vf[(vf.weighting == 'equal_task_weight') & (vf.policy == 'repeated_task_plugin') & (np.isclose(vf.verification_share, v))]
    print(f'v={v}: ' + ' '.join(f'{r.alias}={100*r.saving_share:.2f}' for _, r in s.iterrows()))
print('grid max v =', vf.verification_share.max())
