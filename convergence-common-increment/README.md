# When convergence is arithmetic: a common-increment benchmark for productivity

**Status: EMPIRICAL.** Estimates come from public data (Penn World Table, Long-Term Productivity Database, Maddison, OECD PDB, EU KLEMS). Reviewed by AI models only; no human referee has read it.

## The result
Equal absolute productivity gains imply faster percentage growth from lower levels, so a negative convergence coefficient need not mean catch-up. The paper decomposes conventional β into the coefficient implied by a common sample-mean absolute increment and a residual. It then asks how robust measured convergence is to the benchmark and to data vintage.

- In PWT TFP and a long-run advanced-country panel, the benchmark ranges from more than all measured convergence to divergence.
- Applied to the PWT team's 1990–2019 GDP-per-hour illustration, the benchmark implies six times the observed slope. Relative to equal absolute gains, that sample diverges.
- Across PWT 10.0, 10.01 and 11.0 on matched samples, β keeps its sign but the split moves. The causes are a growth revision in 10.01 and two countries (China, Venezuela) in 11.0.
- Fixed-core production residuals never separate from zero.

## Contents
- `paper/`: the anonymized manuscript (`manuscript.tex`, `references.bib`, `tables/`, `figures/`) and `manuscript.pdf` (27 pages), rebuilt with no undefined references.
- `supplement/`: the replication archive (code, 27 tests, `INPUT_MANIFEST.json` with the URL and SHA-256 of every input, and aggregate results). No provider raw files are included. The duplicate manuscript source was removed (see the note at the top of `supplement/README.md`).
- `checks/`: the 26 Nov 2026 test log and notebook logs.

## Data in `supplement/` and its licences (checked 26 Nov 2026)
The replication archive (`Convergence-Common-Increment_…_replication.zip`, 95 files, SHA-256 `dc2e8985…4de8`) is published here, minus its duplicate manuscript source. Every data file in it was checked:
- **No provider raw files.** All eight inputs (PWT 10.0/10.01/11.0, BCL v2.6/v2.7, Maddison 2020, OECD PDB, EU KLEMS 2023) are fetched by the user: URLs and SHA-256 are in `supplement/INPUT_MANIFEST.json`, and `verify_inputs.py` checks them.
- **Country-level rows exist only for PWT-derived files** (`vintage_attribution_output*/country_contributions.csv`, `leave_one_out_release_differences.csv`; PWT is CC BY 4.0) and the Productivity Institute chart data (`tpi_pwt_ga_chart_data.csv`). The chart page marks its visualisations CC BY 4.0, and its underlying data is PWT 10.01.
- **BCL, Maddison, OECD and EU KLEMS enter only as regression statistics** (betas, standard errors, bootstrap draws of those statistics, interval endpoints, RMSEs). No country rows or series from these sources are shipped. The KLEMS outputs (`focal_gate.csv`, `klems_residual_intervals.csv`) are two-row sector summaries. BCL (non-commercial, redistribution unconfirmed) and EU KLEMS (no licence stated) raw files are therefore excluded and fetched by script.
- Hygiene: no name, email or local path in the archive. The original folder name contained the surname and was dropped.

## What was checked (26 Nov 2026)
| Check | Result |
|---|---|
| `SHA256SUMS` of the original replication ZIP contents | all 95 files OK |
| Re-run after decision 3 (26 Nov): `SHA256SUMS` of the staged `supplement/` (92 files, manuscript duplicate removed); `pytest tests` on a copy | 92 OK, 0 failed; 27 passed |
| `python -m pytest tests` (27 tests on shipped files only) | 27 passed |
| PWT 10.0 and BCL v2.6 downloaded to scratch; SHA-256 equal to `INPUT_MANIFEST.json` | match |
| `notebooks/49_convergence_paper_package.py` (Tables 1, 3, A1, Figures 1–2) | all 12 output CSVs and the three generated `.tex` tables byte-identical to the shipped ones; the tables are identical to those in `paper/tables/` |
| `notebooks/51_convergence_robustness.py` (Tables 5, A2, A3) | two CSVs and three tables byte-identical; `conditional_comparison.csv` differs only in the last digit of some floats (equal after parsing) |

## Reproduce
See `supplement/README.md`, sections 2–4: download the inputs, check them with `verify_inputs.py`, then run the listed notebooks and scripts.

## Not included / not done
- Provider raw files. PWT, Maddison and OECD are left out to stay tied to the official releases. For BCL and EU KLEMS, redistribution is not confirmed.
- Not re-run: notebooks 59, 85 and 86, and the PWT-release scripts. They need Maddison, OECD PDB, the 205 MB EU KLEMS file, PWT 10.01/11.0 and BCL v2.7. The shipped tests check the tables against the shipped outputs.
- No third-party papers. The PWT team's chart data (CC BY) is included as the archive's README describes.

## Changes in this copy
The byline and its footnote (city, e-mail) were removed. The AI statement was shortened to one sentence. The data-availability sentence ("available from the author on request … not deposited") now says the replication files are in this repository, in `supplement/` (decided 26 Nov; PDF rebuilt, 27 pages, no undefined references). The replication folder was renamed (its original name contained the author's surname). In `supplement/README.md`, the sentence describing the paper was made neutral and now points to `../paper/`; `SHA256SUMS` was updated for it.

## Licence and credits
Code is MIT (`LICENSE`); text and the derived aggregate results are CC BY 4.0 (`LICENSE-TEXT`). The PWT-derived per-country diagnostics follow PWT's CC BY 4.0 terms; cite the providers. Prepared with AI assistance (Claude Code, Anthropic; Codex, OpenAI); not independently refereed.
