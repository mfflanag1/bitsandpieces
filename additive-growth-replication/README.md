# Additive growth: JLP replication, real-time vintages and a scale correction

Maxwell Flanagan, 26 November 2026. Prepared with AI assistance (Anthropic Claude: Claude Fable 5.1, Claude Opus 5.5; OpenAI Codex: gpt-5.6-sol, gpt-6.2-sol) under the author's direction; not independently refereed.

> **Correction to an earlier, unpublished claim.** The source repository said the sectoral additive-growth verdict was "sample-dependent": +8.83 on 1997–2024 against −4.77, geometric, on 1963–2024. That was an artifact of a scale error in the scorer. With the error fixed, both samples favour additive: +1.20 and +5.85. Twenty-six of 63 per-industry verdicts also change sign. The scorer was fixed only in this folder's copy (`src/additive_growth.py`). The source repository is unchanged and still contains the error.

## What is here

The short note is `note.md`, with tables. It combines:

1. **A reproduction of Jones, López-Salido and Philippon (2026), "Is Growth Additive?", international section.** It covers 23 BCL countries over 1950–2022 and gives Table C2 to a median absolute deviation of 0.045, with the US log BF at 30.5 against their 31.5. Status: CHECKED-NUMERICALLY; re-run today with identical outputs.
2. **Real-time TFP.** On 96 archived Fernald vintages (2007–2025), strict recursion selects additive in 96/96 vintages on the raw cutoff and in **82/96** at posterior weight above ½. Revisions move the score by at most 2.7. Status: EMPIRICAL, pre-registered, two independent adapters plus a model referee; re-run today, original scorer to 5e-7.
3. **Real-time output per hour.** On 111 Philadelphia Fed vintages, geometric is selected durably from the mid-2000s. Under the fix the final score is −85.2, against −90.4 before. Status: EMPIRICAL, not pre-registered.
4. **The scale error.** The original scorer fixed the Kalman initial drift prior and the variance bounds in absolute units, so the additive model's score depended on the units of the index: final TFP R was 15.09 at 1999Q4 = 1 but 0.79 at ×100. The corrected scorer is unit-free. It changes the TFP results by about 0.01 and the output-per-hour results by about 5 log points, and it reverses the sectoral 1963–2024 sign.

## Headline numbers (original scorer → corrected scorer)

| Result | Original | Corrected |
|---|---|---|
| TFP: final R; R > 0; posterior weight > ½ | 15.090; 96/96; 82/96 | 15.102; 96/96; 82/96 |
| TFP: median/max \|D\| | 0.504 / 2.704 | 0.505 / 2.705 |
| Output per hour: final R; additive vintages; durable | −90.38; 23/111; geometric from 2005Q1 | −85.20; 22/111; geometric from 2004Q2 (the decisive drop is still 2005Q1) |
| Sectoral observed-weight log BF, 1997–2024 / 1963–2024 (h = 5) | +8.83 / −4.77 | +1.20 / +5.85 |

## What was checked

| Check | Result |
|---|---|
| `data/fernald/fetch.py` and `parse.py` on the locally held workbooks | 98/98 workbook hashes match; rebuilt panel sha256 `9a2350ae…736ab9`, identical to the registered panel |
| Original-scorer mode reproduces the registered Fernald table | max \|ΔR, ΔL, ΔD, ΔF, ΔP\| ≤ 5e-7 (CSV rounding), with numpy 2.2 and scipy 1.15, not the original numpy 2.5 and scipy 1.18 |
| Original-scorer mode reproduces the published output-per-hour path | max gap 5e-7; 23/111; 2005Q1; robustness rows (rolling 10/20/30, floor 20) identical |
| Original scorer reproduces the published sectoral table at base 100 | All 10 cells match (+8.83, −4.77, −7.08, …) |
| JLP code (`jlp/code/run_countries.py`, about 15 minutes) re-run | `countries_main.csv` and `summary.json` identical (max difference 0.0) |
| Independent JLP plug-in reconstruction (`jlp/rebuild/rebuild_jlp.py`) re-run | All 7 tables identical (0.0) |
| Unit tests (`tests/`): 24 copied from the source repository plus 6 new scale tests | All 30 pass under the corrected scorer |

## Reproduce

Python 3.10+ with numpy, pandas, scipy, openpyxl, xlrd, bs4 and python-dateutil is needed.

```
python3 -I -B data/fernald/fetch.py raw/fernald           # 98 workbooks, about 53 MB, SHA-256 checked
python3 -I -B data/fernald/parse.py raw/fernald raw        # -> raw/g1_tfp_vintages.csv
python3 -I -B data/fetch_inputs.py raw                     # BCL v2.6 and Philadelphia Fed OPH
python3 -I -B scripts/run_fernald.py raw/g1_tfp_vintages.csv            # about 50 minutes on 12 cores
python3 -I -B scripts/run_oph.py raw/oph_quarterly_vintages.xlsx        # about 30 minutes on 8 cores
python3 -I -B scripts/run_sectoral.py ../bea-bls-industry-tfp-panel/panel/industry_tfp_1963_2024.csv \
                                      ../bea-bls-industry-tfp-panel/panel/industry_tfp_1947_2024_37industries.csv
python3 -I -B jlp/code/run_countries.py raw/bcl_database.xlsx jlp/output_rerun
python3 -I -B jlp/rebuild/rebuild_jlp.py raw/bcl_database.xlsx jlp/rebuild/output_rerun
python3 -m pytest -q tests
```

The Philadelphia Fed file is updated every quarter, so a fresh copy will not match the stored hash. The script uses only vintages up to 2026Q2.

## Files

- `src/`: the scorer, with the fix and a `prior="absolute"` switch that restores the original behaviour. Also two recursion modules copied from the source repository. The only change to those is that scorer options are passed through. The original `additive_growth.py` had sha256 `f089ad70…02baa` at commit `feeb0ef`.
- `scripts/`: the three runners. `results/`: their outputs, including per-origin panels for output per hour and `REGISTRATION.md`. `logs/`: run logs.
- `jlp/`: the JLP-matched code, pre-registration, verdict, independent rebuild and adversarial review from 1 Nov 2026, the original outputs (`output_original/`) and today's re-run (`output_rerun/`).
- `data/`: fetch scripts, the Fernald manifest (public links, byte counts and SHA-256 for 98 workbooks) and the parser.

## Not included, and why

- **Fernald workbooks and the derived vintage panel.** The archive carries no licence. Only the fetch script, the hashes and the parser are shipped. *Decision for Max:* whether the 96-vintage panel of cumulated log levels (1.1 MB) could be shipped with attribution.
- **BCL database.** Copyright Bergeaud, Cette and Lecat, with no licence stated. A fetch script is provided (v2.6 is still online at the same byte count).
- **Philadelphia Fed OPH vintages.** The page says "All rights reserved". A fetch script is provided.
- **JLP paper and its text extraction.** Copyrighted. The JLP notes refer to page numbers of the public PDF.
- **The two pre-registration files.** They contain local paths; their hashes are in `results/REGISTRATION.md`.
- **Not run:**
  - The utilisation-adjusted Fernald series (JLP Fig. 7). The registered rule did not trigger it, and it is optional.
  - JLP's posterior-predictive scoring on the vintage tests. That needs about 96 × 38 MCMC fits, so it is costly.
  - The source repository's other uses of the scorer, for example the BCL "recursive 30.60 → 39.93" figure. BCL TFP is near 1 at the start of the sample, but that was not checked.
- **Lean.** Not applicable. The only lemma, log BF = −(n/2)·log(MSE ratio) for calibrated Gaussians, is one line.

## Licence

Code is under the MIT licence (`LICENSE`). Text, results and manifests are under CC BY 4.0 (`LICENSE-TEXT`).
