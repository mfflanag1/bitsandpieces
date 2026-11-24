# Is growth additive in real time? A replication of Jones, López-Salido and Philippon with archived TFP vintages and a scale correction

Maxwell Flanagan, 26 November 2026

*Prepared with AI assistance (Anthropic Claude: Claude Fable 5.1, Claude Opus 5.5; OpenAI Codex: gpt-5.6-sol, gpt-6.2-sol) under the author's direction; not independently refereed. All numbers in this note were produced by the scripts in this folder on 26 November 2026.*

## 1. Question and summary

Jones, López-Salido and Philippon (2026, "Is Growth Additive?", Banco de España WP 2630 / NBER WP 35415; JLP) compare two local-linear-trend models of TFP:

- **A (additive):** the trend is in levels;
- **G (geometric):** the trend is in logs.

They score both models by 10-year-ahead predictive density and conclude that US and most international TFP favour additive growth. This note does three things:

1. **Reproduces JLP's international section.** It matches their Table C2 and their US benchmark.
2. **Asks whether the US verdict holds in real time.** Each forecast is made only with the TFP data published at the time, using 96 archived vintages of Fernald's quarterly TFP (2007–2025). The same test is run on 111 Philadelphia Fed vintages of output per hour (1998–2026).
3. **Corrects a scale error in the scorer used for (2) and for an earlier sectoral exercise.** The original code fixed the initial drift prior in absolute units, so the additive model's verdict depended on the units of the index. The correction makes the score invariant to rescaling. It also overturns one earlier finding: that the sectoral verdict was "sample-dependent".

Summary of results:

- **TFP, real time.** Additive wins at every one of the 96 vintages on the raw cutoff (log BF > 0). At the registered prior it wins with posterior weight above ½ at 82 of 96. Data revisions move the score by at most 2.7 log points. The scale correction changes the final vintage's score from 15.09 to 15.10 and changes none of the counts.
- **Output per hour, real time.** Geometric is selected durably from 2004–05 on. The corrected final score is −85.2, against −90.4 before. The verdict is the opposite of TFP's on the same dates, and it is not a scale artifact.
- **Sectoral aggregate.** The 1963–2024 Domar-weighted aggregate favours additive (+5.85) once the scale error is removed. Before the correction it appeared to favour geometric (−4.77). The 1997–2024 value falls from +8.83 to +1.20. With the corrected scorer, every weighting scheme on both samples favours additive.

Status: CHECKED-NUMERICALLY / EMPIRICAL. The tests are plug-in maximum likelihood with strict recursion, not JLP's full posterior-predictive procedure, except where Section 2 says otherwise.

## 2. JLP reproduction (1950–2022, 23 countries, BCL v2.6)

The JLP-matched code is in `jlp/`:

- models with a zero barrier on the trend;
- series normalised to 1 in 1950;
- uniform priors with Metropolis–Hastings sampling (10,000 burn-in and 30,000 kept draws, thinned to 1,000);
- 10-year posterior-predictive level scores.

It was re-run on 26 Nov 2026, and its outputs are identical to those of the 1 Nov 2026 run: the maximum absolute difference across `countries_main.csv` is 0.0, and `summary.json` is identical. The independent plug-in reconstruction (`jlp/rebuild/`), written from the paper's equations, also re-runs identically (0.0 on all seven tables).

| Check | JLP | This reproduction |
|---|---|---|
| US 1890–2022 (1942–46 omitted) log BF(A,G), h = 10 | 31.5 (uniform prior) | 30.5 (posterior median draw); 30.4 (plug-in) |
| US MLE σ_u, σ_a, σ_ν, σ_g | 0.005, 0.069, 0.001, 0.032 | 0.0048, 0.0681, 0.0005, 0.0322 |
| US MSE ratio A/G | 0.43 | 0.44 |
| Table C2 MSE ratios, 23 countries | — | median absolute deviation 0.045; Ireland is the only ratio above 1 (1.25 vs 1.276) |
| Countries with log BF > 0 (Bayesian) | "most" | 18 of 23 |

Recursive estimation re-fits the parameters at each origin, using data through that origin only, with the first origin in 1969. It moves individual countries a long way (Belgium +21 → −2, Norway +2 → −25, Finland −19 → +4) but not the cross-country count (18 of 23 positive). A model adversarial review and the independent rebuild agree with these numbers to about 1e-6 (`jlp/review/ADVERSARIAL_REVIEW.md`). The record of what was compared, and why "nothing new survives" as a separate paper, is in `jlp/RESEARCH_VERDICT.md`.

These numbers are not affected by the scale correction. The JLP code normalises each series to 1 in its first year, and at that scale the original and corrected scorers coincide; `tests/test_scale_invariance.py` checks this.

## 3. The scale error and its correction

The scorer (`src/additive_growth.py`, as in the source repository) runs a Kalman filter from the state (first level, first difference). Its initial covariance is diag(1e-8, 0.25²), and the log innovation standard deviations are bounded by fixed absolute bounds.

- For the geometric model, which works in log levels, multiplying the data by c only shifts the series, and nothing changes.
- For the additive model, which works in levels, a drift prior standard deviation of 0.25 is effectively flat when the level is near 1. When the level is near 100, it is a tight prior around the first observed difference.

So the log Bayes factor depended on the units of the index.

**Correction.** The additive model is now fitted on the series divided by its first finite level. That observation belongs to every training history, so no look-ahead enters. The parameters, states and covariances are then mapped back to the original units. This is the same as letting the initial covariance, the bounds and the starting values scale with the level. The log Bayes factor becomes invariant to rescaling, up to the optimiser's tolerance: tests at ×0.01, ×100 and ×1234.5 differ by less than 1e-3. The original behaviour stays available as `prior="absolute"` and reproduces every earlier number below to 5e-7.

| Final-vintage probe | TFP (2025-03-07) | OPH (2026Q2) |
|---|---|---|
| Original scorer, registered/published scale | 15.090 | −90.38 |
| Original scorer, levels × 100 (TFP) / ÷ 100 (OPH) | 0.789 | −85.19 |
| Corrected scorer | 15.102 | −85.20 |
| Corrected scorer, levels × 100 | 15.102 | −85.20 |
| Corrected scorer, drift prior sd × 10 (2.5) | 15.094 | −85.18 |
| Corrected scorer, drift prior sd × 100 (25) | 15.092 | −85.18 |

At the corrected scale, widening the prior 10- or 100-fold moves the score by less than 0.02, so the correction also amounts to a diffuse prior.

## 4. Real-time TFP: 96 Fernald vintages

- **Data.** These are measured business-sector TFP (`dtfp`) vintages from John Fernald's dated archive, 2007-08-16 to 2025-03-07, converted to annual means of quarterly levels with 1999Q4 = 1.
- **Score.** For each vintage v, R_v is the sum over forecast origins of the 10-year log score difference. At each origin, both models are re-estimated on the vintage's data through that origin only, with at least 30 annual observations.
- **Comparison series.** L_v repeats R_v on the 2025-03-07 data restricted to the same quarters, and D = L − R isolates the effect of data revisions. F_v fits the parameters on the whole vintage instead, and P = F − R isolates parameter look-ahead.
- **Registration.** The design and decision rule were pre-registered before any TFP score was computed (hashes in `results/REGISTRATION.md`). Two independent adapters, by Claude and Codex, agreed exactly, and a model referee confirmed the result.

| Statistic | Original scorer (registered) | Corrected scorer |
|---|---|---|
| R at final vintage | 15.090 | 15.102 |
| R range over vintages | 6.64 to 15.09 | 6.65 to 15.10 |
| Vintages with R > 0 (raw cutoff) | **96 / 96** | **96 / 96** |
| Vintages with posterior weight on A > ½ (prior 0.10, tempering 0.25: R > 8.79) | **82 / 96** | **82 / 96** |
| Median \|D\| / max \|D\| | 0.504 / 2.704 | 0.505 / 2.705 |
| Sign(R) ≠ sign(L) | 0 | 0 |
| P < 0 (look-ahead lowers the additive score) | 96 / 96 | 96 / 96 |
| Rolling 20-origin window: final R; R > 0; weight > ½ | 9.13; 96 / 96; 2 / 96 | 9.14; 96 / 96; 2 / 96 |

The two counts answer different questions. "96/96" means additive has the higher predictive score. "82/96" means that the evidence also overcomes the registered 90% prior on geometric at tempering 0.25. Over the most recent 20 origins, that much evidence is reached in only 2 vintages.

The registered TFP scale (1999Q4 = 1, so levels run 0.46–1.22) already lay in the range where the old drift prior was diffuse. That is why the correction changes almost nothing here.

## 5. Real-time output per hour: 111 Philadelphia Fed vintages

The same design is applied to business-sector output per hour, using published index levels (about 20–150), vintages 1998Q4–2026Q2. Every published history starts in 1947 except one (2000Q1, from 1959). This exercise was not pre-registered.

| Statistic | Original scorer (published) | Corrected scorer |
|---|---|---|
| Final-vintage recursive log BF | −90.38 | −85.20 |
| Vintages selecting A (raw cutoff) / posterior weight > ½ | 23 / 16 | 22 / 14 |
| Selection reversals | 5 (3 within 1 log point of zero) | 1 |
| Durable selection | geometric from 2005Q1 | geometric from 2004Q2 |
| Worst single origin (final vintage) | 1995: −18.11 | 1995: −17.57 |
| Median look-ahead gain, F − R | 80.9 | 76.4 |
| Floor of 20 observations: final; durable | −66.10; geometric from 2006Q1 | −61.41; geometric from 2006Q1 |
| Rolling 10 origins: final; durable | +4.53; additive from 2020Q1 | +4.33; additive from 2020Q1 |
| Rolling 20 origins: final; durable | −48.35; geometric from 2005Q1 | −44.57; geometric from 2005Q1 |
| Rolling 30 origins: final; durable | −100.59; geometric from 2005Q1 | −94.77; geometric from 2005Q1 |

The correction moves individual vintages by up to 6.2 log points (2013Q3: −101.2 → −95.0). It does not move the verdict:

- **The verdict.** A real-time analyst would have switched to the geometric model in the mid-2000s and stayed there.
- **The switch date.** It moves from 2005Q1 to 2004Q2 only because the knife-edge 2004 vintages, which sit within 0.6 log points of zero, now fall on the geometric side. The decisive break is still 2005Q1, when the score drops to about −13. That vintage is the first whose forecasts must cover the late-1990s productivity acceleration.
- **The rolling-10 window.** The one window that excludes those origins still ends at mildly additive (+4.3), so the verdict depends on the window, as before.

TFP and output per hour therefore give opposite real-time verdicts on the same information dates, and the scale correction does not reconcile them. One reading is that additive TFP plus capital deepening makes labour productivity look geometric, but that is a hypothesis this note does not test.

## 6. Sectoral aggregate, 1963–2024: the "sample-dependent" claim

This test uses the spliced BEA–BLS 63-industry panel from `../bea-bls-industry-tfp-panel`. Aggregate TFP growth is Domar-weighted, and each sample is scored with whole-sample plug-in estimates at h = 5, as in the source repository. The source repository chained the aggregate at 100 and used the original scorer.

| Panel | Weighting | Original scorer, base 100 (as published) | Original scorer, base 1 | Corrected scorer |
|---|---|---|---|---|
| 1997–2024 | observed | **+8.83** | +1.20 | **+1.20** |
| 1997–2024 | mean weights | +7.14 | +0.84 | +0.84 |
| 1997–2024 | fixed 1997 | +9.48 | +1.60 | +1.60 |
| 1997–2024 | fixed 2024 | +4.73 | +0.50 | +0.50 |
| 1963–2024 | observed | **−4.77** | +5.85 | **+5.85** |
| 1963–2024 | mean weights | −6.53 | +5.80 | +5.80 |
| 1963–2024 | fixed 1963 | −7.08 | +5.11 | +5.11 |
| 1963–2024 | fixed 1997 | −6.94 | +6.33 | +6.33 |
| 1963–2024 | fixed 2024 | −5.22 | +4.03 | +4.03 |
| 1947–2024, 37 industries | observed | +5.57 | +8.20 | +8.20 |

The published column reproduces the source repository's numbers exactly. The earlier claim was: "+8.83 on 1997–2024, −4.77 on the spliced 1963–2024 panel, consistent across every weighting scheme." That was an artifact of the index base, so the claim that the sectoral verdict is sample-dependent should be withdrawn. Under the corrected scorer:

- both samples favour additive under every weighting scheme;
- the longer sample gives the stronger evidence;
- the 1997–2024 evidence is weak (+0.5 to +1.6), well short of the 8.79 posterior threshold.

The per-industry atlas uses BEA's indices with 2017 = 100, so it is affected too. The share of the 63 industries favouring additive moves only from 44.4% to 47.6%, but 26 industries change sign (12 from A to G, 14 from G to A). Any per-industry verdict computed with the original scorer should not be quoted.

## 7. Limitations

- **Estimation.** Sections 3–6 use plug-in maximum likelihood without JLP's zero barrier or posterior averaging. Only Section 2 matches JLP's estimator.
- **TFP series.** The TFP is measured TFP. The utilisation-adjusted series (JLP Fig. 7) was not run; the registered rule did not call for it.
- **Overlap and independence.** Forecast targets overlap heavily within a vintage, and the vintages share most of their data. The counts (96, 82) are not independent tests.
- **Registration.** The output-per-hour and sectoral results were not pre-registered. The scale correction was chosen after the scale problem had been seen. The correction itself is not tuned to any outcome: it is the unique choice that makes the score unit-free.
- **Review and code.** All review so far is by AI models: Claude, Codex, and an adversarial agent. The Kalman likelihood is shared code, so exact agreement between adapters validates the adapters but not the filter. The filter is covered by unit tests, and Section 2 provides an independent implementation for JLP's design.
- **Novelty.** JLP already report robustness to real-time estimation, meaning recursive estimation on final data. As far as a bounded search found, the vintage-data test here is new. It confirms their result rather than overturning it.
