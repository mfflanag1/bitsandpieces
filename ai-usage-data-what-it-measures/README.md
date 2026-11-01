# What public AI-usage data measure

Maxwell Flanagan. Prepared with AI assistance (Anthropic Claude models, including Claude Opus 5.5 for this copy; OpenAI Codex) under the author's direction; not independently refereed.

**Conflict note.** Claude is made by Anthropic, which also produces the Anthropic Economic Index (AEI) data analysed here, and Claude assisted with the analysis. Anthropic was not involved.

**New finding in this folder (26 Nov 2026): please read first.** The deployment-capital paper's sharp-bound result is fragile to the record-unit objection. That is the result that "artifact mix alone" is rejected by ≥ 9.7 pts.
- The rejection disappears at a relative record-splitting factor of only about 2.5. That factor is how many more records automated API work generates per unit of work than augmented API work, relative to the consumer side.
- The same-task gap itself is robust. It stays above 15 pts up to a factor of about 5.5–6 in the monthly releases, and above 28 pts at any factor ≤ 10 in November 2025.
- AEI does not publish records per episode, so the factor is not identified.

## What this is
`note/note.pdf` is a 5-page note that merges three lanes:

| Part | Result | Status |
|---|---|---|
| Deployment-context gap | Same-O*NET-task API-minus-consumer automation share: **43.6 pts [39.9, 47.5]** (Nov 2025, wage-bill weights), **37.8** (Apr 2026) and **37.7** (May 2026) | EMPIRICAL, descriptive, not causal |
| Artifact bound | Sharp LP set under "artifact mix is the only platform difference": API automation is **≥ 9.7 pts** above it (both months); 82% of tasks lie above their set | EXACT LP on published marginals; **conditional on records being comparable work units** (see the finding above) |
| HATCH test | Preregistered state-capacity × technology-friction test | NULL (Holm p = 1.00) |
| Record-unit objection | Missing Denominator Prop. 1, plus a new odds identity. A task's gap vanishes iff the relative splitting factor ρ reaches the task's API/consumer odds ratio. Break-even values in `record_unit/` | PROVED (elementary); sensitivity values computed |
| Survey bridge | Exposure interval s/u ≤ I^b ≤ min{1+s, s/ℓ}; S_C = M + Cov(H, r)/E[H]; an open top bracket gives no finite upper bound | PROVED (elementary) |
| Country releases | The AEI country files are not a panel: four definition breaks, a 112-country overlap, ranks stable (Spearman 0.95–0.99), changes far above sampling noise | EMPIRICAL data audit |

## What was checked (26 Nov 2026)
**Deployment-context pipeline.**
- Copied from the committed tree (git HEAD `feeb0ef`), not the live worktree; all the files involved are clean at HEAD. Today I only changed output/input paths in the two notebooks.
- All six inputs pass their SHA-256 checks.
- `notebooks/35_…` and `36_…` re-run in full, and the 13 tests pass (`test_deployment_capital.py`, `test_artifact_context.py`).
- Every CSV, JSON and TeX output is byte-identical to the committed outputs, except three regression tables, which differ by ≤ 3e-12 relative (floating point).

**Record-unit bound.** `record_unit/record_unit_bound.py` is new. At ρ = 1 it reproduces 43.6, 37.8, 37.7 and 9.7.

In Nov 2025, 809 of 1,294 overlap tasks have zero augmentation-classified API records. I checked that this is not suppression: the collaboration counts sum to the task totals, and the minimum cell is 1. These tasks are why the November gap never falls below 15 pts.

**Missing Denominator.**
- The frozen release ZIP matches the hashes from the 25 Oct audit (9e91873a…; manuscript 40b5e76c…).
- `verify_example.py`: PASS.
- I re-derived Props. 1–3 myself, as a model review.

**Country audit.** The four scripts were re-run on the hash-verified downloads, and every scripted output is byte-identical. The verdict's "Spearman 0.95–0.98" is corrected here to 0.95–0.99, because the Apr–May pair is 0.994.

**Data currency.**
- AEI: no release after 26 Jun 2026 (sweep check, 26 Nov).
- HATCH 2.0 licence: CC BY 4.0 (Zenodo record, read 26 Nov).
- FRED RPSGENAITSALL notes: still a verbal description with no executable aggregation order; latest value Q3 2026 (read 26 Nov via a fetch-model summary).

## Reproduce
```
cd deployment_context_gap && sh fetch_inputs.sh      # AEI from Hugging Face; HATCH zip by hand (see script)
python3 notebooks/35_deployment_capital.py && python3 notebooks/36_artifact_context_extension.py
python3 -m pytest -q tests
cd ../record_unit && python3 -I -B record_unit_bound.py        # runs on the shipped derived tables
cd ../missing_denominator && python3 -I -B verify_example.py
cd ../country_release_audit && sh fetch_inputs.sh              # then the four scripts, see the script header
```
Software: Python 3.10, numpy 2.2.6, pandas 2.3.3, scipy 1.15.3, statsmodels 0.14.6, matplotlib 3.10.

## Contents
- `note/`: the note (TeX and PDF).
- `deployment_context_gap/`:
  - `src/`, `notebooks/`, `tests/`;
  - `inputs/task_parity_dataset.csv`: a derived O*NET/OES/AEI task frame. The pipeline that built it is not included.
  - `outputs/`: tables, gate verdicts, PNG figures;
  - `fetch_inputs.sh` and `SHA256SUMS_inputs.txt`.
- `record_unit/`: the record-unit script and its output.
- `missing_denominator/`: the 8-page working paper, labelled **v1.1**, with its TeX, the verifier and the source ledger. Changelog:
  - v1.1: personal details removed, AI-use note added; v1.0 SHA-256 9e91873a56b736171a60419fa5e3102277f12359708eea5865e6fef8651caf52 (the frozen `ZENODO_RELEASE.zip` of 18 Oct 2026; its `Manuscript.pdf` is 40b5e76cd9b8c0bcac3082cc5f27aedc20eeffd4ef2be909d3e4795eb8b96144).
- `country_release_audit/`:
  - `code/` and `outputs/` (derived per-country tables and a run log);
  - `release_comparison_table.md`;
  - `fetch_inputs.sh` and input checksums.

## Not included, and why
- **The raw AEI releases (≈ 450 MB) and the HATCH archive.** They are redistributable (CC BY), but too large; fetch scripts and SHA-256 sums are shipped instead.
- **Anthropic's report PDFs and documentation files.** These are third-party text.
- **The 15-page deployment-capital paper.** It is superseded by the note: it has a placeholder byline and is unshortened, and it does not address the record-unit objection.
- **The original Missing Denominator release manifest and LICENSE_SCOPE.** They bind the unmodified ZIP.
- **Internal notes** (protocols, referee files, verdict and provenance notes). These are process records.
- **Lean.** This is not a finite-math result.
- **A bootstrap for the break-even ρ.** The values are point values.
- **Human review.** Same-family model reviews only.

## For Max to decide
- Are you content to publish the ρ ≈ 2.5 fragility of the 9.7-pt bound in this form? It weakens the deployment-capital paper's distinctive claim.
- Byline and conflict wording, given that Anthropic's own model helped analyse Anthropic's data.
- ~~Whether to release the Missing Denominator paper as edited here or as the frozen v1.0.~~ Decided 26 Nov: the edited copy, labelled v1.1.

Licences: code MIT; text and derived tables CC BY 4.0; third-party data under their own terms (see `LICENSE`).
