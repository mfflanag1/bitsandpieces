# Data dictionary

Source: U.S. Bureau of Economic Analysis and Bureau of Labor Statistics, Integrated Industry-Level Production Account. The current account (1997–2024) is the release of April 2026. The historical underlying data (1947–2016) are experimental, and their publisher describes them as lower quality than the current account.

## `panel/industry_tfp_1963_2024.csv` (main panel)

There is one row per industry and year: 63 industries × 62 years = 3,906 rows, with no missing cells.

| Column | Units | Definition |
|---|---|---|
| `industry` | text | Industry name as in the current production account (sheet "Integrated TFP Index"). One historical label is mapped to its current name: "Hospitals and Nursing and residential care" becomes "Hospitals and nursing and residential care facilities". |
| `year` | integer | Calendar year, 1963 to 2024. |
| `tfp_index` | index, 2017 = 100 | Gross-output TFP. For 1997–2024 it is the published Integrated TFP Index, unchanged. For 1963–1996 it is the 1997 published level divided by cumulated Törnqvist TFP growth rebuilt from the historical workbook's components, so growth before 1997 is historical growth and growth from 1997 on is official growth. |
| `gross_output_musd` | millions of current dollars | Nominal gross output. 1997–2024 is official. Before 1997 it is the historical series times the industry's 1997 ratio of official to historical gross output. |
| `value_added_musd` | millions of current dollars | Nominal value added, linked the same way. |
| `domar_weight` | ratio | The industry's gross output divided by the sum of value added over all 63 industries in that year. The weights sum to 1.71–1.90 across years. That is expected for Domar weights, which sum to more than 1. |

## `panel/aggregate_tfp_1963_2024.csv`

| Column | Units | Definition |
|---|---|---|
| `year` | integer | 1963 to 2024. |
| `aggregate_log_growth` | log points | Domar-weighted aggregate TFP growth, Σ_i ½(w_i,t + w_i,t−1)·Δlog TFP_i,t, with w = `domar_weight`. It is empty in 1963. |
| `aggregate_index_first_year_1` | index, 1963 = 1 | The chained aggregate. The source repository chained it at 100 instead; see the README on why the base matters for the original additive-growth scorer. |

## `panel/industry_tfp_1947_2024_37industries.csv` (secondary panel)

This file has the same columns as the main panel for the 37 industries that the 1947–1963 historical sheet reports under current names, 1947–2024 (2,886 rows). The other 26 current industries appear before 1963 only inside 7 aggregates, and splitting those would require intra-group input-output flows that the workbook does not contain. **Here `domar_weight` divides by value added summed over these 37 industries only**, so it is not comparable with the main panel's weights.

## `checks/`

| File | Content |
|---|---|
| `build_checks.json` | Input hashes, the Törnqvist validation, the splice-gate statistics, the 1963 boundary check, panel completeness, and the comparison with the source repository's panel. |
| `tornqvist_validation.csv` | By industry: the RMS and maximum absolute difference between rebuilt and published log TFP growth on the official 1997–2024 account. |
| `splice_overlap_diagnostics.csv` | By industry, over the historical and current overlap (1998–2016 growth): correlation, RMS difference and mean drift. |
