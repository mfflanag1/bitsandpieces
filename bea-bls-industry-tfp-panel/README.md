# BEA–BLS industry TFP panel, 1963–2024 (63 industries)

Maxwell Flanagan, 26 November 2026. Prepared with AI assistance (Anthropic Claude: Claude Fable 5, Claude Opus 5.5; OpenAI Codex: gpt-5.6-sol) under the author's direction; not independently refereed.

## What this is

This is a spliced annual panel of gross-output total factor productivity, nominal gross output, nominal value added and Domar weights for the 63 industries of the BEA–BLS Integrated Industry-Level Production Account, 1963–2024. There is also a narrower 37-industry panel for 1947–2024. Two public BEA workbooks are joined:

- the official account for 1997–2024 (April 2026 release), used unchanged;
- the experimental historical "underlying data" for 1947–2016, which BEA publishes with *Toward a BEA-BLS Integrated Industry-Level Production Account for 1947–2016*.

The historical workbook does not contain a TFP index, only its components. The build script therefore rebuilds industry TFP growth as a Törnqvist index: gross-output quantity growth minus cost-share-weighted growth of the eight inputs. It chains that growth backwards from the official 1997 level, and ratio-links the nominal series at 1997.

**Status: EMPIRICAL (a data construction).** It contains no economic claim. The panel was built for the sectoral additive-growth tests in `../additive-growth-replication`.

## What was checked

All checks were re-run on 26 Nov 2026 from the BEA workbooks; the outputs are in `checks/build_checks.json`.

| Check | Result |
|---|---|
| The same Törnqvist code, applied to the official 1997–2024 account, reproduces its published Integrated TFP Index | RMS log-growth error 2.93e-05, maximum 8.97e-04, across 63 industries |
| Pre-registered splice gate on the 1998–2016 overlap (median correlation ≥ 0.70; ≥ 80% of industries above 0.50; median absolute drift ≤ 0.005 log points a year) | PASS: median correlation 0.927; 100% above 0.50; median drift 0.0022. The weakest industry is "Funds, trusts, and other financial vehicles", at 0.505. |
| Levels from 1997 on equal the official index | True |
| Panel complete and strictly positive | True (3,906 rows, no missing values) |
| The 1947–1963 and 1963–2016 historical sheets agree at the 1963 boundary (37 industries) | Maximum relative deviation 0 |
| Agreement with the source repository's panel (`output/sectoral_additivity_extensions/`) | Maximum absolute difference 2.8e-14 for the TFP index and 1.0e-16 for the Domar weights |
| Copied unit tests (`tests/`, 29) | All pass |

## Scale warning for additive-growth tests

The source repository chained the aggregate index at 100 and scored it with a model-comparison routine whose initial drift prior is fixed in absolute units. That makes the additive-vs-geometric verdict depend on the index base. Here the aggregate is shipped at 1963 = 1, and the industry indices keep BEA's 2017 = 100. Use them only with the scale-invariant scorer in `../additive-growth-replication/src/additive_growth.py`. That folder re-runs the sectoral tests on this panel and finds that the earlier "geometric on 1963–2024" result (log BF −4.77) was an artifact of the scale: with the fixed scorer it is +5.85.

## Reproduce

```
python3 -I -B data/fetch.py raw/            # downloads 2 BEA workbooks (1.6 MB) and checks SHA-256
python3 -I -B build_panel.py raw/           # writes panel/ and checks/ (about 10 s)
python3 -m pytest -q tests                  # unit tests of the splice and decomposition code
```

The code needs Python 3.10+ with numpy, pandas and openpyxl. `src/` holds the two source-repository modules, unmodified, plus the fixed scorer, which `sectoral_additivity.py` imports. Input SHA-256:

- `production_1997_2024.xlsx`: `00ec79ec…2a86a`
- `underlying_1947_2016.xlsx`: `2adcff25…66603`

## Licence and redistribution

BEA states that "unless stated otherwise, the information posted on this web site is in the public domain and may be used or reproduced without specific permission" ([BEA FAQ 147](https://www.bea.gov/help/faq/147), checked 26 Nov 2026). Neither workbook states otherwise. The derived panel can therefore be redistributed, with the credit line "Source: U.S. Bureau of Economic Analysis". The derived files and documentation are under CC BY 4.0 and the code under MIT; see `LICENSE` and `LICENSE-TEXT`.

## Not done, and why

- **Raw workbooks.** They are not shipped, though they are public domain. The fetch script plus hashes is smaller and pins the vintage.
- **All 63 industries before 1963.** Not attempted. The 1947–1963 sheet reports 26 of the 63 industries only inside 7 aggregates, and splitting them needs input-output flows the workbook lacks. The secondary panel therefore covers 37 industries.
- **The BLS industry productivity flat files.** Not used. They begin in 1987 and are built differently.
- **Independent check of the historical data's quality.** None was attempted. BEA labels the 1947–2016 data experimental, and the overlap gate is the only quality test applied.
