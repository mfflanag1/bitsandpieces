# Supplementary material: The Cost of an Accepted Output

This directory holds the code and aggregate outputs behind the numbers, tables and figures of the paper.
Every output listed here was regenerated from the public METR run files with the code in this directory,
and compared with the outputs used for the paper (see "Verification" below). The exceptions are listed under
"Not regenerated".

## Data (not included)

The analysis uses two run files from METR's public repository `METR/eval-analysis-public` at commit
`52cb829c7a2efb2d659285c4b1768d191d97f8d2`. The repository has no licence file at that commit, so the raw
files are **not redistributed** here. Download them from:

| File | URL | Size | SHA-256 |
|---|---|---|---|
| Time Horizon 1.1 | https://raw.githubusercontent.com/METR/eval-analysis-public/52cb829c7a2efb2d659285c4b1768d191d97f8d2/reports/time-horizon-1-1/data/raw/runs.jsonl | 15,008,064 bytes, 24,008 rows | 609f904f4b6ae32129388da89d036e00bac511ad94223d2be1e58fc2b45b55cd |
| Time Horizon 1.0 | https://raw.githubusercontent.com/METR/eval-analysis-public/52cb829c7a2efb2d659285c4b1768d191d97f8d2/reports/time-horizon-1-0/data/raw/runs.jsonl | 41,629 rows | f489d11728909937dad99ba1ed2d7c40efe12a766891e67dbc7c2486a3311236 |

`sh fetch_metr_runs.sh [dir]` downloads both files and checks these hashes. Every script checks the SHA-256 of its input before computing anything. The derived files here are
aggregates: per-task means, policy totals and bootstrap draws of aggregate statistics. They contain METR
task identifiers but no run-level rows.

## Environments

Two tested environments are used, because the repeated-run code depends on scikit-learn:

- `requirements-py313.txt` (Python 3.13.5): `cost_routing/`, `selection/` and `token_update/`.
- `requirements-py310.txt` (Python 3.10.14): `repeated_runs/` and `formal_checks/`.

Other versions should give the same numbers to printed precision. Byte-identity was checked only with
these versions.

## How to run

Run each command from its own directory. `TH11` and `TH10` are the paths of the two downloaded files.
The run times are on a laptop.

```
cd cost_routing
python 63_metr_accepted_output_routing.py --runs $TH11   # ~30 s; writes results/
python verify_release.py --runs $TH11                     # checks results/ against the paper's figures
python check_ex_ante_bootstrap.py                         # held-out run never trains its own route
python run_verification_24.py --runs $TH11                # Table 3, v = 0.24 row with intervals
python sample_descriptives.py --runs $TH11 > results/SAMPLE_DESCRIPTIVES_OUTPUT.txt
python recompute_fixes.py > results/recompute_fixes_output.txt   # reads results/ only

cd ../repeated_runs
python rerun_repeated_attempts.py --v11 $TH11 --v10 $TH10  # ~5 s; writes outputs/

cd ../selection
python reproduce_metr.py --raw $TH11                       # ~7 s; writes outputs/
python verify_saved_results.py                             # checks support/ (saved outputs)

cd ../formal_checks
python check_formal_statements.py                          # needs repeated_runs/outputs/ first
python gdpval_table2_arithmetic.py > GDPVAL_ARITHMETIC_OUTPUT.txt

cd ../token_update                                         # needs cost_routing/results/ first
python token_update.py --runs $TH11 > results_stdout.txt   # ~3 min; writes results/
python fig1_v030.py --runs $TH11                           # Figure 1 (v from 0 to 0.30); writes results_fig1/
python make_latex_rows.py > results/latex_rows.txt         # rows of Table 6
```

## What reproduces what

| Paper | File(s) |
|---|---|
| Table 1 (cost by policy) and its intervals; Figure 2 | `cost_routing/results/policy_summary.csv` (`equal_task_weight`), `policy_bootstrap_summary.csv`, `fig_policy_costs.pdf` |
| §5.2 share of the perfect-information saving realized (15.8%, 68.4%) and its intervals | `cost_routing/results/verdict.json`, `policy_bootstrap_summary.csv` (`*_oracle_realization` rows) |
| §5.1 concentration on long tasks; §5.2 split by task length | `cost_routing/results/recompute_fixes_output.txt` |
| Table 2 cost ratios | `cost_routing/results/validation_depths.csv` |
| Table 2 break-evens against the better constant policy; §5.3 horizon ranges | `cost_routing/results/recompute_fixes_output.txt` |
| Table 3, v = 0 and v = 0.20; α = 0.25 values in §5.4 | `cost_routing/results/verification_frontier.csv`, `joint_workflow_frontier.csv` |
| Figure 1 (v from 0 to 0.30); §5.4 routed saving at v = 0.27 (3.08%) and up to 0.30 | `token_update/results_fig1/fig_verification_frontier.pdf`, `verification_frontier_v030.csv`, `FIG1_V030_OUTPUT.txt` (its first 51 points equal `cost_routing/results/verification_frontier.csv`) |
| Table 3, v = 0.24 row and its intervals | `cost_routing/results/VERIFICATION_24_OUTPUT.txt`, `verification_24_results.csv` |
| §5.4 ratios at means (0.780 / 0.620, 0.540 / 0.380, 0.810 / 0.650), v = 0.27 ratios, review shares 0.24 and 0.27 | `cost_routing/results/recompute_fixes_output.txt` |
| §4 cost sample (1,057 / 1,221 runs, 155 / 154 tasks, 309 cells, $143.61 per hour, 0.02 to 1,112 minutes) | `cost_routing/results/SAMPLE_DESCRIPTIVES_OUTPUT.txt`, `verdict.json` |
| Appendix F sensitivity: family weights, human score below one, second bootstrap | `cost_routing/results/policy_summary.csv` (`invsqrt_task_weight`), `human_score_sensitivity.csv`, `repeated_policy_two_stage_bootstrap_summary.csv` |
| Table 7 (samples) | `selection/outputs/RAW_REPRODUCTION_RECEIPT.json` (`sample_flow`), `cost_routing/results/verdict.json`, `repeated_runs/outputs/RERUN_COMPARISON.txt` (17,784 panel runs) |
| §6.1 exact order test, both releases | `repeated_runs/outputs/phase2_order_test_v1_1.csv`, `phase2_order_test_v1_0.csv` |
| §6.2 and Appendix C: Table 5, 25.75-point excess and interval, m_eff, 0.301 | `repeated_runs/outputs/phase2_retry_curve_v1_1.csv` (Time Horizon 1.0: `_v1_0.csv`) |
| Appendix C: mean pairwise failure correlation 0.822 | `repeated_runs/outputs/phase2_failure_dependence_v1_1.csv` |
| Appendix C: pseudo-cell control (8.39); beta-binomial hold-out (52.1%, 3,819 / 627 cells) | `repeated_runs/outputs/phase2_pseudo_group_control.csv`, `phase2_beta_binomial_holdout.csv` |
| Lemma 2 lower bound 68.72% | `repeated_runs/outputs/phase2_exchangeable_union_bounds.csv` |
| §4 overlap of the two panels (528 run IDs, 155 tasks, 43 families); no within-cell variation in time limit | `repeated_runs/outputs/RERUN_COMPARISON.txt` |
| §7 fixed-task gain (15.69), Table 4 \$200 row of Panel A, Panel B means, 92 / 120 / 31 / 3 tasks, coverage change (15.99 points) | `selection/outputs/RAW_REPRODUCTION_RECEIPT.json`, `selection/outputs/independent_split_draws_200.csv` |
| §7 coverage levels 53.35% and 69.34% | `selection/support/decomposition.csv` (\$200 row; saved output, its difference matches the regenerated change) |
| §7 shares of tasks that improve, stay unchanged or worsen (37.7%, 56.5%, 5.8%) | `selection/reference_outputs/common_task_cells.csv` (checked against the regenerated cell means by `reproduce_metr.py`) |
| Table 4 other wages; §7 two-stage and family-block intervals; four signals; partition ranges | `selection/support/*.csv` (saved outputs, see "Not regenerated") |
| Propositions 1–5, Corollaries 2–3 and Lemmas 1–3 on explicit examples (Corollary 1 is not checked); Appendix D worked figures | `formal_checks/FORMAL_STATEMENTS_OUTPUT.txt`. Its labels use an earlier numbering: its "Proposition 5" is the paper's Proposition 4 (order test) and its "Proposition 4" is Proposition 5 (selection gradient) |
| §2 GDPval Table 2 ratios returned by the plug-in formulas | `formal_checks/GDPVAL_ARITHMETIC_OUTPUT.txt` |
| Appendix E and Table 6 (token-priced cost, eighteen configurations): every ratio, \$/run, H-weighted success, v = 0.24 columns | `token_update/results/policy_summary_18.csv` (`scenario == "blend"`), `results/latex_rows.txt` |
| Appendix E bootstrap interval for Claude Opus 4.6 (0.157 to 0.465) | `token_update/results/bootstrap_intervals_blend.csv` |
| Appendix E calibration (1,222 runs, \$60.04 to \$72.53 per million tokens, 0.1387, 0.991 vs 0.990, break-evens 2.6 to 7.0 vs 2.9 to 7.7, 1.4 points) | `token_update/results_stdout.txt` ("Calibration"), `results/calibration_policy_ratios.csv`, `results/calibration_validation_depths.csv` |
| Appendix E break-evens (infinite for 2025–26 configurations at v = 0) | `token_update/results/validation_depths_18.csv` |
| Appendix E sensitivity to the price scenario (input, cache-read floor, output) | `token_update/results/policy_summary_18.csv` (`scenario` column) |
| Abstract (ii), Introduction "Later configurations", Section 9, Conclusion: counts and ranges for the eighteen | the same files; see "Token-priced costs" below for how the counts are formed |

`cost_routing/results/` also holds figures the paper does not use, because the shipped code writes them:
`fig_joint_workflow_frontier`, `fig_validation_frontier`, `fig_routing_map`, and
`fig_verification_frontier`, which is the earlier version of Figure 1 on the grid 0 to 0.25.

## Token-priced costs (Appendix E)

`token_update/price_table.csv` gives the list price used for each configuration. `price_sources/PRICE_SOURCES.md`
gives each source URL, the date of its content (archive capture or access date) and the SHA-256 of the
fetched page; `ARCHIVED_PAGE_EXCERPTS.txt` holds short excerpts of the archived pages. Each run is priced
as `tokens_count` times a price, under four scenarios:
- `floor`: every token at the cache-read price;
- `input`: every token at the input price;
- `blend` (the paper's): the input price plus 0.1387 times the difference between the output and input
  prices;
- `output`: every token at the output price.

The counts quoted in the paper follow from `results/policy_summary_18.csv` (blend rows):
- gap = `R_deploy_all_then_fallback − R_source_success_contingent`;
- routing beats the better constant policy at v = 0.24 when `saving_plugin_v024 > max(0, 1 − R_attempt_every_v024)`;
- the plug-in is worse than attempting every task when `R_repeated_task_plugin > R_deploy_all_then_fallback`.

## Not regenerated

- **Not regenerated, checked by script.** The other wages of Table 4, all bootstrap intervals of Section 7,
  the four-signal comparison and the partition ranges come from saved outputs of an earlier analysis, in
  `selection/support/`. `verify_saved_results.py` checks their hashes and internal consistency; it does not
  regenerate them. The paper says this in Appendix F.
- **Not reproducible from this supplement.** Appendix D's figures (within-configuration frontiers for METR,
  GPT-5 on SWE-bench Verified, BRIDGE) are carried from earlier analyses. Only the GPT-5 entrant-bound inputs
  (`selection/support/marginal_entrant_bounds.*`) are included, and they are checked by
  `formal_checks/check_formal_statements.py`. The SWE-bench and BRIDGE run files are third-party and not
  included.

## Verification

Outputs were regenerated with the commands above and compared with those used for the paper:

- `cost_routing/results/*.csv` and `verdict.json`: byte-identical (12 files).
  - `recompute_fixes_output.txt`, `VERIFICATION_24_OUTPUT.txt` and `verification_24_results.csv`: identical.
  - `SAMPLE_DESCRIPTIVES_OUTPUT.txt`: identical.
  - The figure PDFs are regenerated by the same code; PDF metadata is not compared.
- `repeated_runs/outputs/`: all 11 CSVs byte-identical to `reference_outputs/`, and all summary values
  match, as recorded in `outputs/RERUN_COMPARISON.txt`.
- `selection/outputs/independent_split_draws_200.csv`: byte-identical to the earlier draws, and it matches
  `reference_outputs/crossfit_attempt_splits.csv` to 1e-12 (asserted by the script).
- `formal_checks/` outputs: identical.
- `token_update/results/*.csv` and `run_log.json`: byte-identical to the outputs used for the paper, as are
  `results_fig1/verification_frontier_v030.csv` and `FIG1_V030_OUTPUT.txt`. The Figure 1 PDF is regenerated
  by the same code; PDF metadata is not compared.

## Changes to the original scripts

The scripts are copies of the code used for the paper. The routing module
`63_metr_accepted_output_routing.py`, `accepted_output_cost.py`, `verify_release.py`,
`check_ex_ante_bootstrap.py`, `phase2_accepted_output.py` and `verify_saved_results.py` are unchanged.

In the drivers `run_verification_24.py`, `sample_descriptives.py`, `recompute_fixes.py`,
`rerun_repeated_attempts.py`, `reproduce_metr.py`, `check_formal_statements.py`, `token_update.py` and `fig1_v030.py`, only three kinds of
change were made:
- relative input and output paths, to fit this layout;
- docstrings and comments, reworded to refer to "the paper";
- `reproduce_metr.py`'s receipt, which now records file names instead of absolute paths.

No computation was changed, as the identical outputs show.

`SHA256SUMS` lists every file in this directory.
