# Measured intangible capital in growth slowdowns

Maxwell Flanagan, 26 November 2026. Prepared with AI assistance (OpenAI Codex; Anthropic Claude) under the author's direction; not yet independently refereed.

**Status: EMPIRICAL (descriptive growth accounting), CHECKED-NUMERICALLY.** No causal claim.

## The result

The brief is `brief/measured_intangibles_brief.pdf` (6 pages; source `brief/measured_intangibles_brief.md`).

- **BEA–BLS integrated account (2026 release).** Real **value-added** growth slows by 1.190 pp from 1998–2004 to 2005–2019. Capitalised R&D, software and artistic originals account for 0.039 pp of that, or **3.24%**. Over a 48-case grid of windows and industry exclusions, assembled after the headline was seen, the median is 3.94% and the range 1.92–6.55%.
- **EUKLEMS & INTANProd, United States.** The expanded intangible boundary accounts for **0.86%** of a 0.922 pp **labour-productivity** slowdown (1999–2007 against 2008–2019). This has a different denominator and different windows, so it is not a second estimate of 3.24%.
- **Fifteen complete-data countries.** Thirteen have a positive slowdown. Their median share is −1.13%, i.e. about zero; only the UK exceeds 10%.
- **Break-even.** Hold output fixed and shares constant. Then omitted intangibles covering half the BEA slowdown need a contribution 14.44 times the measured one (σγ = 14.44). This is a conditional device, not an estimate.

## What changed from version 5 (17 Oct 2026)

1. **Prior art added, and the novelty claim narrowed.**
   - *van Ark, de Vries and Erumban (2024, IPM 46)* already show the EUKLEMS fact. Intangible capital deepening gave 0.1 of a 1.7 pp U.S. labour-productivity slowdown (4%), 11% in the UK, and a small offset in the EU-9.
   - The brief now says its EUKLEMS numbers are a later-vintage update of that finding, not new evidence. The "increment" sentence is cut back to three things: the BEA value-added ratio, the per-country distribution and the break-even device.
2. **BEA Working Paper WP2026-7 added** (Samuels, Santiago Calderón and Garner, March 2026). It capitalises own-account data in a modified BEA–BLS account for 2002–2024, redoing output, shares and TFP. That is the calculation the brief's fixed-output frontier does not do.
   - It does not contradict any number in the brief. It covers a single period, with no slowdown windows, so it gives no slowdown share.
   - The brief now cites it as showing that output and share changes are first-order. It also uses it as a rough σ calibration: data's capital-service share is about half that of measured intangibles, so σ ≈ 0.5 against the 7.22 needed at γ = 2.
   - Small wrinkle: its Table 1 gives +0.071 pp of value-added growth, but its text says 8.2 basis points.
3. **Appendix A added**, from the project's `final_report.md`. Each number was checked against its output table (copies in `results/appendix/`):
   - Within-industry share: 84.06% of the 0.689 pp Domar-weighted TFP-contribution slowdown. Re-run today on a copy of the source project: identical.
   - Forecast tournament: 0 of 28 model–target comparisons pass the 5% gate; the best improvement is 0.82%. Checked against `forecast_gates.csv`; not re-run.
   - Young-firm placebo: p = 0.056 (27 of 499 circular shifts; plus-one corrected, two-sided). Recomputed today from `young_firm_circular_shift_placebo.csv`.
4. The byline, date and AI-use sentence were updated. No v5 number changed.

## What was checked (26 Nov 2026, on copies)

| Check | Result |
|---|---|
| v5 release packet: full five-input rebuild, `--reference-dir` comparison | passed; 0 failing cells; max gap 0.0; 3.2381% / 0.8589% / 14.4413 |
| Same rebuild, byte level | 11 of 12 tables byte-identical. `euklems_expanded_intangibles_summary.json` differs only in key order; its values are equal |
| v5 packet tests, with raw inputs | 9 passed; 1 skipped (it needs the source project's lock file) |
| v5 PDF re-rendered from its source | byte-identical |
| **Public data alone:** BEA files downloaded today → `scripts/rebuild_bea_only.py` | the 7 BEA tables are byte-identical to `results/tables/` (`results/rerun_2026-11-26/bea_only_fresh_download.json`) |
| Figures regenerated from the tables | both PNGs byte-identical |
| v6 PDF | renders deterministically (`render_brief.py --check`) |

## Reproduce

```
python3 data/fetch_inputs.py raw                       # 2 BEA downloads + shipped BEA snapshot, SHA-256 checked
python3 scripts/rebuild_bea_only.py --raw-input-dir raw --output-dir rebuild_bea
python3 scripts/build_omitted_intangible_sensitivity.py          # figures from results/tables
python3 scripts/render_brief.py                                  # PDF (Georgia system font, macOS)
# Full route, including the EUKLEMS numbers (about 300 MB; owner's terms apply):
python3 data/fetch_inputs.py raw --euklems
python3 scripts/reproduce_measured_intangible_note.py --raw-input-dir raw --output-dir rebuild_full
(cd rebuild_full/tables && shasum -a 256 -c ../../results/REBUILD_SHA256.txt)
```

**What reproduces from public data alone.** The BEA files are public domain and still served with the locked hashes. They give the 3.24% share, the 48-case grid, the vintage comparison and the 14.44 frontier.

The EUKLEMS numbers (0.86%, −1.13%, the country distribution) need the EUKLEMS downloads. Those are free, and the U.S. workbook still matched its hash today. Their reuse terms, however, are unverified.

## Not included, and why

- **EUKLEMS raw files and all EUKLEMS-derived tables.** The v5 release shipped `euklems_*` tables; they are dropped here because no licence was found. `results/FROZEN_TABLES_SHA256.txt` keeps their hashes.
- **The Appendix A pipeline.** `scripts/analyze_innovation_visibility.py` is included, but its input panel and the forecast and young-firm runs come from the source project's 2.67 GiB raw-cache build. Only the output tables are shipped.
- **The v5 working-paper package's** email, city and Zenodo metadata, as personal or not needed.
- **Lean.** Not applicable.

## Decisions for Max

- Read the new positioning paragraphs (Sections 1 and 4). They are a model review of the two papers, not a specialist's.
- Whether to keep the BEA HTML snapshot. It is a public-domain BEA page, but it contains small inline site scripts. Without it, only the vintage-comparison table loses exact reproduction.

## Licence

Code: MIT (`LICENSE`). Text, figures and results: CC BY 4.0 (`LICENSE-TEXT`). The BEA snapshot is public domain.
