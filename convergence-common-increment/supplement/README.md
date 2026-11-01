# Replication archive: "When Convergence Is Arithmetic"

> **Staging copy (26 Nov 2026).** `papers/convergence_denominator/manuscript.tex`, `manuscript.pdf` and `references.bib` were removed from this copy; the anonymized manuscript is in `../paper/` (build it there). Apart from that, only the sentence below that describes the paper was changed, and `SHA256SUMS` was updated to match.

Code, tests and aggregate results for the paper
(the manuscript source is in `../paper/`). All commands run
from the directory that contains this README.

## 1. What is and is not in this archive

Included:

- analysis code (`src/`, `notebooks/`, `papers/convergence_denominator/pipeline_2026-10-17/`,
  `papers/convergence_denominator/pipeline_2026-10-31/`) and 27 tests (`tests/`);
- `INPUT_MANIFEST.json`: the download address, byte size and SHA-256 of each provider file;
- the aggregate results behind every table and figure (`output/`, and the output
  directories under the two `pipeline_*` folders);
- the chart data of the PWT team's 2023 convergence illustration
  (`pipeline_2026-10-31/pwt_blog_application/tpi_pwt_ga_chart_data.csv`, CC BY);
- per-country diagnostics for the fixed 60-country PWT sample, production and welfare TFP
  (`pipeline_2026-10-31/vintage_attribution_output*/country_contributions.csv` and
  `leave_one_out_release_differences.csv`), derived from PWT releases (CC BY 4.0);
- the manuscript source (`manuscript.tex`, `references.bib`, `tables/`, `figures/`) and
  `manuscript.pdf`.

**Not included: the providers' raw files.** None of the eight inputs below is
redistributed. For the Penn World Table, the Maddison Project Database and the OECD
Productivity Database this is a choice to keep the archive small and tied to the official
releases. For the **Long-Term Productivity Database (BCL)** and **EU KLEMS & INTANProd**
the author has not confirmed that redistribution is permitted: the BCL page allows
non-commercial use with citation and says nothing about redistribution, and the EU KLEMS
download page states no licence. These files must be obtained from the providers.

## 2. Obtaining the inputs

Download each file and save it at the path in the first column. Both the exact URL and the
expected SHA-256 are also in `INPUT_MANIFEST.json`.

| Save as | Source | Licence / terms | SHA-256 |
|---|---|---|---|
| `data/pwt100.xlsx` | PWT 10.0, https://www.rug.nl/ggdc/docs/pwt100.xlsx (release page: https://www.rug.nl/ggdc/productivity/pwt/pwt-releases/pwt100) | CC BY 4.0 | `1a13ca27ada7bcab29c15430b3fe7f4d6c3cf0d2ee3eef3aed31d0fc0a2085d3` |
| `data/pwt1001.xlsx` | PWT 10.01, https://dataverse.nl/api/access/datafile/354095 (doi:10.34894/QT5BCC) | CC BY 4.0 | `bf2b66c5fd8b465870eeab8bbfa3a57e73253a3236a933286259efbbb5fb67a2` |
| `data/pwt110.xlsx` | PWT 11.0, https://dataverse.nl/api/access/datafile/554105 (doi:10.34894/FABVLR) | CC BY 4.0 | `7b337e94f39dfe304bc459e433f8ce0624496c812707ae0c924888f5142b3ab3` |
| `data/bcl_database.xlsx` | BCL Long-Term Productivity Database v2.6, https://www.longtermproductivity.com/download/BCLDatabase_online_v2.6.xlsx (page: https://www.longtermproductivity.com/download.html) | non-commercial use with citation; redistribution not confirmed | `e35e1b91ab4f799b6a10b45050af820237d6f859ea712dc879f276e434024a98` |
| `data/bcl_database_v2_7.xlsx` | BCL v2.7, https://www.longtermproductivity.com/download/BCLDatabase_online_v2.7.xlsx | as v2.6 | `0942674fec8ee88929c1bd16f8ddd25ccc4828eaf5c37c9a38a1b3bf497bd28c` |
| `data/maddison.xlsx` | Maddison Project Database 2020, https://www.rug.nl/ggdc/historicaldevelopment/maddison/data/mpd2020.xlsx | CC BY 4.0 | `d20853c2e0930d6855fb6d8138da11f24fcf313d234e2db9773ea1f551adfec3` |
| `data/productivity/oecd_pdb_levels.csv` | OECD Productivity Database levels, SDMX archive (full URL in `INPUT_MANIFEST.json`; retrieval notes in `data/productivity/PROVENANCE_OECD_PDB.md`) | OECD terms and conditions | `b2aa6a6bd3117febef4b6275742424d32afb38640fe13e61eb1c05ef5af33aea` (byte hash; see below) |
| `data/euklems/growth_accounts.csv` | EU KLEMS & INTANProd growth accounts, 2023 release, page https://euklems-intanprod-llee.luiss.it/download/ (bulk-file URL in `INPUT_MANIFEST.json`; 205 MB) | no licence stated; redistribution not confirmed | `9d16792f82f0c30bc564c4bb341b0c535dc3dbb851518fbdae4f9a58a014fa1c` |

The OECD service can return the same rows in a different order, which changes the byte
hash; the verifier then accepts the file if its sorted-row checksum matches. The EU KLEMS
portal now distributes a later release; the analysis uses the file with the hash above.
`data/euklems/vatfp_aggregates.csv` is derived from the bulk file by
`src/klems_convergence.py` and is not a separate input.

Check the inputs before running anything:

```bash
python papers/convergence_denominator/pipeline_2026-10-17/verify_inputs.py
```

Run this first: the loaders in `src/data_loader.py` try to download a PWT, BCL or Maddison
file that is missing, without checking its hash.

## 3. Software

Python 3.10 or later; `python -m pip install -r requirements.txt` (NumPy, pandas, SciPy,
Matplotlib, openpyxl, requests, pytest). The archived outputs were produced with Python
3.10.14, NumPy 2.2.6, pandas 2.3.3, SciPy 1.15.3, Matplotlib 3.10.8, openpyxl 3.1.5,
requests 2.32.5 and pytest 9.0.1. The manuscript was built with latexmk 4.88 and pdfTeX
1.40.29 (TeX Live 2026). The requirements file has not been tested in a fresh environment.

## 4. Running the analysis

In this order, from the archive root:

```bash
python notebooks/49_convergence_paper_package.py
python notebooks/51_convergence_robustness.py
python notebooks/59_convergence_independent_replication.py
python notebooks/85_convergence_klems_replication.py
python notebooks/86_convergence_composition_mechanism.py
python papers/convergence_denominator/pipeline_2026-10-17/build_three_vintage_audit.py \
  --pwt1001 data/pwt1001.xlsx --pwt11 data/pwt110.xlsx --bcl27 data/bcl_database_v2_7.xlsx \
  --output-dir output/reproduced_three_vintage
python papers/convergence_denominator/pipeline_2026-10-17/build_focused_inference.py
python papers/convergence_denominator/pipeline_2026-10-31/build_vintage_attribution.py \
  --pwt1001 data/pwt1001.xlsx --pwt11 data/pwt110.xlsx \
  --output-dir papers/convergence_denominator/pipeline_2026-10-31/vintage_attribution_output
python papers/convergence_denominator/pipeline_2026-10-31/build_vintage_attribution.py \
  --pwt1001 data/pwt1001.xlsx --pwt11 data/pwt110.xlsx --concept welfare \
  --output-dir papers/convergence_denominator/pipeline_2026-10-31/vintage_attribution_output_welfare
python papers/convergence_denominator/pipeline_2026-10-31/build_pwt_blog_application.py --pwt1001 data/pwt1001.xlsx
python papers/convergence_denominator/pipeline_2026-10-31/build_benchmark_validation.py
python papers/convergence_denominator/pipeline_2026-10-31/build_vintage_figure.py
python -m pytest -q tests
cd papers/convergence_denominator && latexmk -pdf -interaction=nonstopmode -halt-on-error manuscript.tex
```

`build_focused_inference.py` must run after notebook 85 (it writes the final Table 11;
notebook 85 writes only a preliminary snippet). The two PWT-release scripts hash-check the
PWT workbooks before using them. Bootstrap seeds are fixed in the code: 260807 + window
index (notebooks 49 and 59; 1,999 draws per window), 261013 (three-release audit), 261017
(focused inference), 261031 (matched-release attribution) and 261101 (application).
Notebook 43 is an earlier exploratory script that the steps above do not need.

The 27 tests read only files shipped in this archive and need no raw inputs.
`tests/test_table_sources.py` checks Table 2 against `mean_increment_intervals.csv` and the
nine bootstrap draw files, Table A1 against `horizon_summary.csv`, and the Table 4
conventional-slope interval against the application JSON.

## 5. Tables and figures

Table and figure numbers are those of the 28-page manuscript; the appendix tables are numbered A1–A3. Generated `.tex` tables are
written to `papers/convergence_denominator/tables/`.

| Manuscript | File | Produced by | Inputs | Machine-readable result |
|---|---|---|---|---|
| Table 1 | `tables/primary_decomposition.tex` | notebook 49 | PWT 10.0, BCL 2.6 | `output/convergence_denominator_paper/primary_nonoverlapping_windows.csv` |
| Table 2 | `tables/mean_increment_inference.tex` | typed from the CSV in the last column (see below) | PWT 10.0, BCL 2.6 | `pipeline_2026-10-17/mean_increment_intervals.csv`, written by `build_focused_inference.py` from the nine `output/convergence_denominator_paper/bootstrap_*_<start>_<end>.csv` draw files of notebook 49 |
| Table 3 | `tables/bootstrap_inference.tex` | notebook 49 | PWT 10.0, BCL 2.6 | `output/convergence_denominator_paper/bootstrap_summary.csv` |
| Table 4 | `tables/pwt_blog_application.tex` | `build_pwt_blog_application.py` | PWT 10.01, chart data | `pipeline_2026-10-31/pwt_blog_application/reproduction_and_decomposition.json` |
| Table 5 | `tables/fixed_sample_robustness.tex` | notebook 51 | PWT 10.0, BCL 2.6 | `output/convergence_denominator_robustness/fixed_sample_comparison.csv` |
| Table 6 | `tables/composition_mechanism.tex` | notebook 86 | PWT 10.0 | `output/convergence_composition_mechanism/*.csv` |
| Table 7 | `tables/matched_release_production.tex` | `build_vintage_attribution.py` (production) | PWT 10.0, 10.01, 11.0 | `pipeline_2026-10-31/vintage_attribution_output/fixed60_production_by_release.csv`; `pipeline_2026-10-17/pwt_three_vintage_comparison.csv` |
| Table 8 | `tables/vintage_attribution.tex` | `build_vintage_attribution.py` (production) | PWT 10.0, 10.01, 11.0 | `pipeline_2026-10-31/vintage_attribution_output/channel_split.csv` |
| Table 9 | `tables/benchmark_validation.tex` | `build_benchmark_validation.py` | PWT 10.0, BCL 2.6, chart data | `pipeline_2026-10-31/benchmark_validation_output/loo_validation.csv` |
| Table 10 | `tables/independent_replication.tex` | notebook 59 | Maddison 2020, OECD PDB | `output/convergence_denominator_replication/replication_windows.csv`, `bootstrap_summary.csv` |
| Table 11 | `tables/klems_replication.tex` | `build_focused_inference.py` after notebook 85 | PWT 10.0, EU KLEMS | `output/convergence_denominator_klems/focal_gate.csv`; `pipeline_2026-10-17/klems_residual_intervals.csv` |
| Table A1 | `tables/horizon_robustness.tex` | notebook 49 | PWT 10.0, BCL 2.6 | `output/convergence_denominator_paper/horizon_summary.csv` (column `median_denominator_share`) |
| Table A2 | `tables/increment_robustness.tex` | notebook 51 | PWT 10.0, BCL 2.6 | `output/convergence_denominator_robustness/increment_method_comparison.csv` |
| Table A3 | `tables/conditional_robustness.tex` | notebook 51 | PWT 10.0, BCL 2.6 | `output/convergence_denominator_robustness/conditional_comparison.csv` |
| Figure 1 | `figures/figure_beta_decomposition.png` | notebook 49 (writes `output/convergence_denominator_paper/`) | PWT 10.0, BCL 2.6 | |
| Figure 2 | `figures/figure_rolling_share.png` | notebook 49 (writes `output/convergence_denominator_paper/`) | PWT 10.0, BCL 2.6 | |
| Figure 3 | `figures/figure_vintage_summary.png` | `build_vintage_figure.py` (writes `pipeline_2026-10-31/`) | outputs of `build_vintage_attribution.py` | |

The manuscript reads figures from `papers/convergence_denominator/figures/`; copy a
regenerated PNG there before rebuilding the PDF. No script writes the `.tex` of
Table 2: it was typed from `mean_increment_intervals.csv`, whose 27 values it matches
(checked by `tests/test_table_sources.py`). `build_focused_inference.py` writes that CSV as the
2.5th and 97.5th percentiles of the `mean_absolute_increment` column of the nine bootstrap draw
files, which are shipped so that the intervals can be recomputed without the raw inputs. The figure
`pipeline_2026-10-17/figure_pwt_three_vintages.png` is an output of the three-release audit
and is not used in the manuscript. Other numbers quoted in the text: the welfare-TFP
results in the note to Table 7 are in `vintage_attribution_output_welfare/`; the Ireland
and Luxembourg exclusion results in Section 6.3 (shares 0.92, 1.10, 0.75) are in
`output/convergence_denominator_replication/oecd_small_open_economy_sensitivity.csv`; the
bootstrap probabilities quoted in Section 6.3 (0.99 for OECD GDP per worker 1999–2019, and
1.000 in each Maddison window) are in
`output/convergence_denominator_replication/bootstrap_summary.csv`. Both are written by
notebook 59. The fixed-core conventional-beta intervals quoted in the
conclusion (six of nine include zero; the three 1959–1979 intervals exclude it) are the
`actual_beta_p025`/`actual_beta_p975` columns of
`pipeline_2026-10-31/vintage_attribution_output/fixed60_release_bootstrap.csv`.

Two generators were edited on 10 November 2026 for display only, and neither was re-run
here (PWT 10.01 and EU KLEMS are not on the machine that built this archive):
`build_pwt_blog_application.py` now prints the sign of a value that rounds to zero (the
upper bound of the conventional-slope interval in Table 4, −0.004 pp, prints as −0.00
instead of 0.00), and `build_focused_inference.py` no longer writes a comment line at the
top of `tables/klems_replication.tex`. The shipped tables match what the edited code would
write from the shipped JSON and CSV results.

## 6. Checksums

`SHA256SUMS` lists every file in this archive except itself
(`shasum -a 256 -c SHA256SUMS`).
