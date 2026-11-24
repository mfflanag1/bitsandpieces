import sys, numpy as np, pandas as pd, matplotlib, textwrap; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from pathlib import Path
OUT = Path(sys.argv[1]); df = pd.read_csv(OUT / 'countries_main.csv').sort_values('e_logbf_bayes_median')
BLUE, ORANGE, AQUA, GREY = '#2a78d6', '#eb6834', '#1baf7a', '#8a8f98'
fig, axes = plt.subplots(1, 2, figsize=(12.5, 7.4), gridspec_kw={'width_ratios': [1.5, 1]}); yv = np.arange(len(df))
ax = axes[0]; ax.axvline(0, color='#444', lw=0.8)
ax.scatter(df.a_scout_logbf_1890_nobarrier_module, yv, marker='x', s=46, color=GREY, label='Campaign scout: 1890 start, no barrier, plug-in MLE', zorder=3)
ax.scatter(df.o3_logbf_recursive20, yv, marker='^', s=40, color=ORANGE, label='JLP sample 1950–2022, recursive MLE (no look-ahead)', zorder=3)
ax.hlines(yv, df.e_logbf_draw_q05, df.e_logbf_draw_q95, color=BLUE, lw=1.2, alpha=0.5)
ax.scatter(df.e_logbf_bayes_median, yv, marker='o', s=44, color=BLUE, label='JLP-matched Bayesian (median draw; 5–95% draw range)', zorder=4)
ax.set_yticks(yv); ax.set_yticklabels(df.country); ax.set_xlabel('Cumulative log Bayes factor, additive vs geometric, 10-year horizon')
ax.set_title('Which countries look geometric depends on the design', loc='left', fontsize=11); ax.grid(axis='x', alpha=0.25)
ax.legend(loc='upper right', fontsize=8, frameon=False); ax.set_xlim(-65, 105); ax.set_ylim(-0.8, len(df) + 2.2)
ax2 = axes[1]; ax2.axvline(1, color='#444', lw=0.8)
ax2.scatter(df.table_c2, yv, marker='s', s=40, facecolors='none', edgecolors='#444', label='JLP Table C2 (published)', zorder=3)
ax2.scatter(df.f_mse_ratio_postmedian, yv, marker='o', s=36, color=AQUA, label='This reconstruction (posterior-median states)', zorder=4)
ax2.set_yticks(yv); ax2.set_yticklabels([]); ax2.set_xlabel('MSE(A)/MSE(G), 10-year point forecasts, 1950–2022')
ax2.set_title('Table C2 reproduced: Ireland the only ratio above one', loc='left', fontsize=11); ax2.grid(axis='x', alpha=0.25)
ax2.legend(loc='upper right', fontsize=8, frameon=False); ax2.set_xlim(0.1, 1.6); ax2.set_ylim(-0.8, len(df) + 2.2)
fig.suptitle('EXPLORATORY — faithful comparison with Jones, López-Salido and Philippon (2026), Section 5.2 and Appendix C', fontsize=10, x=0.01, ha='left', color='#333')
note = 'BCL 23 countries. Density scores use the predictive density of the TFP level (lognormal for G). Posterior: uniform priors, Metropolis–Hastings, 1,000 draws; prior weight on G 0.9, tempering 0.25 (JLP). Recursive: parameters re-estimated at each origin with data through the origin only, first origin 1969.'
fig.text(0.01, 0.005, "\n".join(textwrap.wrap(note, 170)), fontsize=7.5, color='#444', va='bottom')
plt.tight_layout(rect=[0, 0.045, 1, 0.96]); plt.savefig(OUT / 'decisive_figure.png', dpi=160); print('figure saved')
