"""Emit LaTeX rows for the proposed appendix table from results/policy_summary_18.csv (blend scenario)."""
import pandas as pd
s = pd.read_csv("results/policy_summary_18.csv")
rel = {"GPT-4 1106 (Inspect)": "2023-11", "Claude 3 Opus (Inspect)": "2024-03", "GPT-4 Turbo (Inspect)": "2024-04",
       "GPT-4o (Inspect)": "2024-05", "Claude 3.5 Sonnet (Old) (Inspect)": "2024-06",
       "Claude 3.5 Sonnet (New) (Inspect)": "2024-10", "o1 (Inspect)": "2024-12", "Claude 3.7 Sonnet (Inspect)": "2025-02",
       "o3 (Inspect)": "2025-04", "Claude 4 Opus (Inspect)": "2025-05", "Claude 4.1 Opus (Inspect)": "2025-08",
       "GPT-5 (Inspect)": "2025-08", "Gemini 3 Pro": "2025-11", "GPT-5.1-Codex-Max (Inspect)": "2025-11",
       "Claude Opus 4.5 (Inspect)": "2025-11", "GPT-5.2": "2025-12", "GPT-5.3-Codex": "2026-02",
       "Claude Opus 4.6 (Inspect)": "2026-02"}  # METR data/external/release_dates.yaml
for scen in ("blend", "input"):
    x = s[s.scenario == scen].set_index("alias")
    print(f"% scenario = {scen}")
    for a, d in rel.items():
        r = x.loc[a]
        name = a.replace(" (Inspect)", "")
        print(f"{name} & {d} & {r.H_weighted_p:.2f} & {r.mean_cost_per_run:.2f} & {r.R_source_success_contingent:.3f} & "
              f"{r.R_deploy_all_then_fallback:.3f} & {r.R_repeated_task_plugin:.3f} & {r.R_perfect_outcome_information:.3f} & "
              f"{r.R_attempt_every_v024:.3f} & {100*r.saving_plugin_v024:.1f} \\\\")
