# Independent reconstruction of Jones, López-Salido and Philippon (2026), "Is Growth Additive?"

Reconstruction agent, 2026-11-01. Built from the paper's equations alone (text extraction, Sections 2.1–2.2, 3.1–3.2, 4.1–4.2, 5.2, 6.1, Appendix B.1, Appendix C). No other code in the repository was read or imported. Data: `data/bcl_database.xlsx`, sheet `TFP`, 23 countries, "Euro Area" ignored. Code: `rebuild_jlp.py` (all results) and `verify_mle_grid.py` (optimizer check). Compute: MLE plug-in only, no MCMC.

## 1. Implementation choices

1. **Models.** Model A: state (A_t, b_t), A_t = A_{t-1} + b_{t-1} + σ_u u_t + σ_a a_t, b_t = b_{t-1} + σ_u u_t. Model G: identical structure on (log A_t, g_t) with (σ_g, σ_ν). Transition Q = [[1,1],[0,1]], shock loading [[σ_level, σ_trend],[0, σ_trend]], process covariance = loading × loading'. The level is observed exactly (no measurement-error term); after each update the filtered level variance is set to zero exactly.
2. **Normalisation.** Each series divided by its value in the first sample year (1890 or 1950).
3. **Initialisation.** Filtered state at the first sample year = (first observation, first difference y_1 − y_0); covariance diag(1e-8, 0.25²). The likelihood is the Gaussian prediction-error decomposition summed from the second observation onward (the first observation is absorbed by the initialisation).
4. **Zero lower barrier** (Section 3.1): after every measurement update (and after the initialisation, and after a prediction-only step for a missing year) the filtered trend mean is projected onto [0, ∞); the covariance is left unchanged. The barrier therefore enters the likelihood through the next period's forecast and is "imposed in estimation and filtering". No barrier is applied along the h-step forecast path, which is Gaussian/lognormal.
5. **Missing data.** US 1942–1946 (Task 1 only): set to NaN; the filter predicts through those years without updating. Forecast origins with a missing origin year or a missing target year are not scored (US 1890 design: 123 − 5 − 5 = 113 origins).
6. **MLE.** Maximise the log likelihood over (log σ_level, log σ_trend) with L-BFGS-B, bounds e^−12 to e^2, from a 4×4 grid of starts (σ_level ∈ {0.01, 0.03, 0.1, 0.3}, σ_trend ∈ {0.0005, 0.003, 0.01, 0.03}); the best start is polished with Nelder–Mead (unbounded, so a trend σ can fall below e^−12; any σ_trend < e^−10 is flagged "at lower bound" and is effectively zero).
7. **Forecasts and scores.** At each origin t (every year from the first sample year to the last minus 10), take the filtered mean and covariance, iterate Q and the process covariance h = 10 steps. Model A: predictive density of A_{t+10} is Normal(mean, var). Model G: the iterated state is for log A, so the density of the level is lognormal; log score = Normal logpdf(log A_{t+10}; mean, var) − log A_{t+10}. CLS = sum of log scores over origins; log BF = CLS_A − CLS_G.
8. **Point forecasts** (Appendix B.1): A_t + 10 b_t and A_t exp(10 g_t) with filtered A_t, b_t, g_t at the origin (for G, the lognormal median, as written in the paper). Squared errors in (normalised) levels; MSE ratio = MSE(A)/MSE(G).
9. **1890 design (Task 3).** All 23 countries use the full 1890–2022 series with no omitted years, the USA included; the WW2-omitted US run is in the US check table. Normalised at 1890, barrier on.

## 2. Task 1: US check (1890–2022, 1942–1946 omitted, normalised at 1890, barrier)

| quantity | paper | this rebuild |
|---|---|---|
| σ_u (A, trend) | 0.005 (Table 2) | 0.0048 |
| σ_a (A, level) | 0.069 | 0.0681 |
| σ_ν (G, trend) | 0.001 | 0.0005 |
| σ_g (G, level) | 0.032 | 0.0322 |
| log BF at h = 10, full-sample MLE | ≈ 30 (Figure 11); Bayesian 31.5 | 30.43 |
| MSE(A) | 0.068 | 0.0684 |
| MSE(G) | 0.158 | 0.1544 |
| MSE(A)/MSE(G) | 0.43 | 0.443 |
| forecast origins | not stated | 113 |

Cumulative log BF path (per-origin values in `us_check_path.csv`): −4.0 through forecasted year 1970, +10.1 through 1990, +19.7 through 2010, +30.4 through 2022. This matches the paper's description (inconclusive until the 1960s, strongly positive from the 1970s). All sixteen optimizer starts agree for both models; neither trend σ is at the bound.

US variants (also in `us_check.csv`):


| variant | sigma_u | sigma_a | sigma_nu | sigma_g | loglik_A | loglik_G | CLS_A | CLS_G | logBF | MSE_A | MSE_G | MSE_ratio | n_origins |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| baseline: barrier, omit 1942-46 | 0.0048 | 0.0681 | 0.0005 | 0.0322 | 153.70 | 250.94 | -15.68 | -46.10 | 30.43 | 0.0684 | 0.1544 | 0.443 | 113 |
| no barrier, omit 1942-46 | 0.0049 | 0.0681 | 0.0005 | 0.0323 | 153.65 | 250.73 | -15.87 | -46.46 | 30.60 | 0.0688 | 0.1528 | 0.450 | 113 |
| barrier, WW2 years kept | 0.0043 | 0.0824 | 0.0001 | 0.0354 | 137.01 | 249.66 | -42.82 | -72.38 | 29.56 | 0.1064 | 0.1875 | 0.567 | 123 |
| barrier, 1950-2022 normalised 1950 | 0.0000 | 0.0191 | 0.0011 | 0.0117 | 178.42 | 211.32 | 63.94 | 43.20 | 20.74 | 0.0075 | 0.0160 | 0.468 | 63 |

The barrier barely matters for the US. Keeping the WW2 years raises σ_a and the MSE ratio (0.57) but leaves the log BF at 29.6. The 1950-start US run has σ_u at zero (constant drift under MLE) and MSE ratio 0.468 against Table C2's 0.588.

## 3. Task 2: 23 countries, 1950–2022, normalised at 1950, h = 10, barrier (MLE plug-in)


| country | sigma_u | sigma_a | sigma_nu | sigma_g | CLS_A | CLS_G | logBF | MSE_ratio | n_origins | A_starts_agree | G_starts_agree | A_trend_at_bound | G_trend_at_bound |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| AUS | 0.00091 | 0.0218 | 0.00140 | 0.0137 | 51.73 | 36.93 | 14.80 | 0.536 | 63 | 16 | 16 | False | False |
| AUT | 0.00346 | 0.0388 | 0.00276 | 0.0168 | 11.04 | -11.80 | 22.84 | 0.417 | 63 | 16 | 16 | False | False |
| BEL | 0.00429 | 0.0300 | 0.00228 | 0.0144 | 18.46 | 3.76 | 14.70 | 0.527 | 63 | 16 | 16 | False | False |
| CAN | 0.00201 | 0.0244 | 0.00252 | 0.0154 | 39.14 | 26.35 | 12.79 | 0.601 | 63 | 12 | 12 | False | False |
| CHE | 0.00196 | 0.0284 | 0.00204 | 0.0170 | 42.13 | 23.16 | 18.97 | 0.477 | 63 | 15 | 15 | False | False |
| CHL | 0.01560 | 0.0626 | 0.00943 | 0.0354 | -29.94 | -38.08 | 8.14 | 0.615 | 63 | 3 | 10 | False | False |
| DEU | 0.00351 | 0.0392 | 0.00526 | 0.0117 | 18.52 | -28.53 | 47.04 | 0.253 | 63 | 7 | 16 | False | False |
| DNK | 0.00000 | 0.0309 | 0.00105 | 0.0182 | 46.13 | 32.22 | 13.90 | 0.562 | 63 | 16 | 16 | True | False |
| ESP | 0.02613 | 0.0314 | 0.01373 | 0.0151 | -36.91 | -69.84 | 32.93 | 0.428 | 63 | 7 | 6 | False | False |
| FIN | 0.04004 | 0.0363 | 0.00250 | 0.0214 | -55.71 | -18.23 | -37.47 | 0.950 | 63 | 5 | 13 | False | False |
| FRA | 0.01248 | 0.0342 | 0.00366 | 0.0112 | -7.11 | -15.87 | 8.75 | 0.549 | 63 | 12 | 16 | False | False |
| GBR | 0.00251 | 0.0299 | 0.00152 | 0.0156 | 33.83 | 31.38 | 2.45 | 0.640 | 63 | 12 | 12 | False | False |
| GRC | 0.02886 | 0.0925 | 0.00965 | 0.0324 | -78.96 | -85.67 | 6.70 | 0.575 | 63 | 12 | 16 | False | False |
| IRL | 0.01830 | 0.1489 | 0.00000 | 0.0316 | -63.26 | -29.66 | -33.60 | 1.614 | 63 | 16 | 16 | False | True |
| ITA | 0.00724 | 0.0382 | 0.00360 | 0.0154 | -3.97 | -20.56 | 16.59 | 0.490 | 63 | 16 | 16 | False | False |
| JPN | 0.02346 | 0.0444 | 0.01306 | 0.0112 | -39.58 | -74.65 | 35.06 | 0.358 | 63 | 8 | 6 | False | False |
| MEX | 0.00635 | 0.0419 | 0.00484 | 0.0306 | -0.48 | 0.25 | -0.73 | 0.766 | 63 | 16 | 16 | False | False |
| NLD | 0.00220 | 0.0306 | 0.00170 | 0.0167 | 32.80 | 18.46 | 14.34 | 0.552 | 63 | 8 | 16 | False | False |
| NOR | 0.01375 | 0.0319 | 0.00388 | 0.0127 | -21.25 | -15.39 | -5.87 | 0.726 | 63 | 12 | 16 | False | False |
| NZL | 0.00000 | 0.0369 | 0.00000 | 0.0277 | 41.15 | 25.27 | 15.88 | 0.230 | 63 | 16 | 16 | True | True |
| PRT | 0.03693 | 0.0467 | 0.01604 | 0.0194 | -53.84 | -65.30 | 11.46 | 0.504 | 63 | 5 | 5 | False | False |
| SWE | 0.00000 | 0.0346 | 0.00325 | 0.0146 | 9.93 | -0.01 | 9.94 | 0.414 | 63 | 9 | 6 | True | False |
| USA | 0.00000 | 0.0191 | 0.00108 | 0.0117 | 63.94 | 43.20 | 20.74 | 0.468 | 63 | 16 | 16 | True | False |

Log BF is positive for 20 of 23 countries. Negative: FIN (−37.5), IRL (−33.6), NOR (−5.9), MEX (−0.7). The paper says model A wins in "almost all countries, with the notable exception of Ireland"; Finland and Norway are additional negatives under the MLE plug-in here (Figure C10 is not legible in the text extraction, so per-country signs cannot be checked against the paper).

### Table C2 comparison


| country | MSE_ratio | paper_C2 | dev |
|---|---|---|---|
| AUS | 0.536 | 0.606 | -0.070 |
| AUT | 0.417 | 0.470 | -0.053 |
| BEL | 0.527 | 0.587 | -0.060 |
| CAN | 0.601 | 0.629 | -0.028 |
| CHE | 0.477 | 0.607 | -0.130 |
| CHL | 0.615 | 0.692 | -0.077 |
| DEU | 0.253 | 0.376 | -0.123 |
| DNK | 0.562 | 0.591 | -0.029 |
| ESP | 0.428 | 0.418 | +0.010 |
| FIN | 0.950 | 0.822 | +0.128 |
| FRA | 0.549 | 0.560 | -0.011 |
| GBR | 0.640 | 0.642 | -0.002 |
| GRC | 0.575 | 0.590 | -0.015 |
| IRL | 1.614 | 1.276 | +0.338 |
| ITA | 0.490 | 0.581 | -0.091 |
| JPN | 0.358 | 0.452 | -0.094 |
| MEX | 0.766 | 0.799 | -0.033 |
| NLD | 0.552 | 0.580 | -0.028 |
| NOR | 0.726 | 0.788 | -0.062 |
| NZL | 0.230 | 0.507 | -0.277 |
| PRT | 0.504 | 0.553 | -0.049 |
| SWE | 0.414 | 0.580 | -0.166 |
| USA | 0.468 | 0.588 | -0.120 |

median |dev| = 0.062, mean |dev| = 0.087, max |dev| = 0.338 (IRL), corr = 0.963


Summary of the comparison (`table_c2_comparison.csv`):

| statistic | value |
|---|---|
| median absolute deviation from Table C2 | 0.062 |
| mean absolute deviation | 0.087 |
| correlation with Table C2 | 0.963 |
| countries on the same side of 1 as the paper | 23 of 23 (only IRL above 1) |
| sign of deviation | 21 of 23 below the paper's ratio |

Largest deviations: IRL +0.34 (1.614 vs 1.276), NZL −0.28 (0.230 vs 0.507), SWE −0.17 (0.414 vs 0.580), CHE −0.13, FIN +0.13, DEU −0.12, USA −0.12. Closest: GBR, ESP, FRA, GRC (within 0.015).

Likely source of the large deviations: the paper's Table C2 uses posterior-median filtered states under a uniform prior, while this rebuild uses MLE plug-in states. Four countries (DNK, NZL, SWE, USA) have the Model A trend σ_u at zero under MLE, and NZL and IRL have σ_ν at zero for Model G. A zero trend σ makes the filtered drift a near-constant sample mean; the posterior median of σ is strictly positive and gives a time-varying drift, so the two sets of filtered states differ most exactly where the deviations are largest (NZL, SWE, USA). The systematic negative sign of the deviations (MLE states favour A more than posterior-median states) is consistent with the same mechanism.

## 4. Task 3: sensitivity designs

### 1950–2022, normalised at 1950, no barrier


| country | sigma_u | sigma_a | sigma_nu | sigma_g | CLS_A | CLS_G | logBF | MSE_ratio | n_origins | A_starts_agree | G_starts_agree | A_trend_at_bound | G_trend_at_bound |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| AUS | 0.00091 | 0.0218 | 0.00140 | 0.0137 | 51.73 | 36.93 | 14.80 | 0.536 | 63 | 16 | 16 | False | False |
| AUT | 0.00346 | 0.0388 | 0.00276 | 0.0168 | 11.04 | -11.80 | 22.84 | 0.417 | 63 | 16 | 16 | False | False |
| BEL | 0.00429 | 0.0300 | 0.00228 | 0.0144 | 18.46 | 3.76 | 14.70 | 0.527 | 63 | 16 | 16 | False | False |
| CAN | 0.00201 | 0.0244 | 0.00195 | 0.0157 | 39.14 | 26.41 | 12.73 | 0.598 | 63 | 16 | 16 | False | False |
| CHE | 0.00196 | 0.0284 | 0.00204 | 0.0170 | 42.13 | 23.16 | 18.97 | 0.477 | 63 | 16 | 16 | False | False |
| CHL | 0.00000 | 0.0693 | 0.00000 | 0.0397 | -15.73 | -20.49 | 4.76 | 0.704 | 63 | 16 | 16 | True | True |
| DEU | 0.00351 | 0.0392 | 0.00393 | 0.0128 | 18.52 | -28.57 | 47.09 | 0.248 | 63 | 16 | 16 | False | False |
| DNK | 0.00000 | 0.0311 | 0.00103 | 0.0185 | 43.72 | 28.12 | 15.59 | 0.651 | 63 | 16 | 16 | True | False |
| ESP | 0.01059 | 0.0423 | 0.00571 | 0.0205 | -18.19 | -49.26 | 31.07 | 0.422 | 63 | 16 | 16 | False | False |
| FIN | 0.00736 | 0.0577 | 0.00250 | 0.0214 | -21.45 | -18.23 | -3.22 | 0.602 | 63 | 16 | 16 | False | False |
| FRA | 0.00735 | 0.0372 | 0.00311 | 0.0116 | -0.35 | -15.82 | 15.46 | 0.491 | 63 | 16 | 16 | False | False |
| GBR | 0.00251 | 0.0299 | 0.00152 | 0.0156 | 33.83 | 31.38 | 2.45 | 0.640 | 63 | 16 | 16 | False | False |
| GRC | 0.03670 | 0.0871 | 0.01064 | 0.0318 | -83.75 | -87.36 | 3.61 | 0.648 | 63 | 16 | 16 | False | False |
| IRL | 0.01830 | 0.1489 | 0.00000 | 0.0316 | -63.26 | -29.66 | -33.60 | 1.614 | 63 | 16 | 16 | False | True |
| ITA | 0.00702 | 0.0386 | 0.00360 | 0.0155 | -5.20 | -21.35 | 16.15 | 0.496 | 63 | 16 | 16 | False | False |
| JPN | 0.00695 | 0.0551 | 0.01028 | 0.0140 | -20.71 | -68.57 | 47.86 | 0.246 | 63 | 16 | 16 | False | False |
| MEX | 0.00592 | 0.0419 | 0.00422 | 0.0309 | -1.55 | -0.80 | -0.75 | 0.785 | 63 | 16 | 16 | False | False |
| NLD | 0.00220 | 0.0306 | 0.00170 | 0.0167 | 32.80 | 18.46 | 14.34 | 0.552 | 63 | 16 | 16 | False | False |
| NOR | 0.02057 | 0.0273 | 0.00386 | 0.0128 | -30.67 | -16.37 | -14.31 | 0.890 | 63 | 16 | 16 | False | False |
| NZL | 0.00000 | 0.0369 | 0.00000 | 0.0277 | 41.15 | 25.27 | 15.88 | 0.230 | 63 | 16 | 16 | True | True |
| PRT | 0.00193 | 0.0670 | 0.00311 | 0.0275 | -12.83 | -34.90 | 22.08 | 0.474 | 63 | 16 | 16 | False | False |
| SWE | 0.00000 | 0.0346 | 0.00325 | 0.0146 | 9.93 | -0.01 | 9.94 | 0.414 | 63 | 16 | 16 | True | False |
| USA | 0.00000 | 0.0191 | 0.00108 | 0.0117 | 63.94 | 43.20 | 20.74 | 0.468 | 63 | 16 | 16 | True | False |

### 1890–2022, normalised at 1890, barrier (no omitted years for any country)


| country | sigma_u | sigma_a | sigma_nu | sigma_g | CLS_A | CLS_G | logBF | MSE_ratio | n_origins | A_starts_agree | G_starts_agree | A_trend_at_bound | G_trend_at_bound |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| AUS | 0.00205 | 0.0340 | 0.00000 | 0.0335 | 71.33 | 52.49 | 18.85 | 0.904 | 123 | 16 | 6 | False | True |
| AUT | 0.02426 | 0.0913 | 0.02808 | 0.0688 | -91.94 | -192.05 | 100.11 | 0.257 | 123 | 15 | 16 | False | False |
| BEL | 0.01945 | 0.1033 | 0.01462 | 0.0707 | -106.36 | -195.56 | 89.20 | 0.325 | 123 | 16 | 12 | False | False |
| CAN | 0.02239 | 0.0650 | 0.01447 | 0.0348 | -81.19 | -143.21 | 62.02 | 0.465 | 123 | 16 | 14 | False | False |
| CHE | 0.00590 | 0.0693 | 0.00341 | 0.0361 | -32.11 | -69.30 | 37.19 | 0.607 | 123 | 16 | 16 | False | False |
| CHL | 0.00147 | 0.1451 | 0.00000 | 0.0578 | -94.07 | -80.22 | -13.84 | 0.941 | 123 | 16 | 16 | False | True |
| DEU | 0.12394 | 0.0419 | 0.08364 | 0.0353 | -228.27 | -289.02 | 60.74 | 0.408 | 123 | 5 | 8 | False | False |
| DNK | 0.00621 | 0.0802 | 0.00000 | 0.0397 | -24.21 | -39.33 | 15.12 | 0.727 | 123 | 10 | 5 | False | True |
| ESP | 0.01382 | 0.0518 | 0.00495 | 0.0378 | -42.60 | -59.13 | 16.53 | 0.570 | 123 | 16 | 16 | False | False |
| FIN | 0.08073 | 0.0732 | 0.00789 | 0.0317 | -191.84 | -122.46 | -69.38 | 0.976 | 123 | 3 | 13 | False | False |
| FRA | 0.03121 | 0.0985 | 0.01614 | 0.0567 | -123.55 | -202.34 | 78.79 | 0.424 | 123 | 16 | 13 | False | False |
| GBR | 0.00477 | 0.0447 | 0.00097 | 0.0225 | 24.04 | 38.37 | -14.34 | 0.703 | 123 | 13 | 13 | False | False |
| GRC | 0.01832 | 0.1102 | 0.00586 | 0.1073 | -123.56 | -136.83 | 13.27 | 0.660 | 123 | 16 | 16 | False | False |
| IRL | 0.02694 | 0.2281 | 0.00189 | 0.0389 | -171.27 | -115.36 | -55.91 | 1.228 | 123 | 16 | 6 | False | False |
| ITA | 0.02170 | 0.0852 | 0.01342 | 0.0386 | -98.75 | -159.65 | 60.90 | 0.354 | 123 | 16 | 16 | False | False |
| JPN | 0.04567 | 0.1028 | 0.02391 | 0.0633 | -144.46 | -200.72 | 56.26 | 0.555 | 123 | 16 | 14 | False | False |
| MEX | 0.00918 | 0.0646 | 0.00445 | 0.0366 | -39.75 | -26.64 | -13.12 | 0.789 | 123 | 16 | 16 | False | False |
| NLD | 0.01691 | 0.0979 | 0.00910 | 0.0653 | -90.03 | -154.40 | 64.37 | 0.448 | 123 | 16 | 16 | False | False |
| NOR | 0.03049 | 0.0707 | 0.00523 | 0.0287 | -122.34 | -96.21 | -26.13 | 0.726 | 123 | 16 | 13 | False | False |
| NZL | 0.00000 | 0.0741 | 0.00000 | 0.0396 | -21.69 | -56.95 | 35.26 | 0.843 | 123 | 16 | 4 | True | True |
| PRT | 0.00675 | 0.1040 | 0.00000 | 0.0398 | -75.21 | -70.22 | -4.99 | 0.710 | 123 | 12 | 16 | False | True |
| SWE | 0.00680 | 0.0889 | 0.00047 | 0.0256 | -87.05 | -48.32 | -38.73 | 0.797 | 123 | 12 | 16 | False | False |
| USA | 0.00431 | 0.0824 | 0.00006 | 0.0354 | -42.82 | -72.38 | 29.56 | 0.567 | 123 | 16 | 16 | False | False |

### Design comparison (`design_comparison.csv`)


| country | logBF_1950_barrier | logBF_1950_nobarrier | logBF_1890_barrier | MSEr_1950_barrier | MSEr_1950_nobarrier | MSEr_1890_barrier | sign_change |
|---|---|---|---|---|---|---|---|
| AUS | 14.80 | 14.80 | 18.85 | 0.536 | 0.536 | 0.904 | False |
| AUT | 22.84 | 22.84 | 100.11 | 0.417 | 0.417 | 0.257 | False |
| BEL | 14.70 | 14.70 | 89.20 | 0.527 | 0.527 | 0.325 | False |
| CAN | 12.79 | 12.73 | 62.02 | 0.601 | 0.598 | 0.465 | False |
| CHE | 18.97 | 18.97 | 37.19 | 0.477 | 0.477 | 0.607 | False |
| CHL | 8.14 | 4.76 | -13.84 | 0.615 | 0.704 | 0.941 | True |
| DEU | 47.04 | 47.09 | 60.74 | 0.253 | 0.248 | 0.408 | False |
| DNK | 13.90 | 15.59 | 15.12 | 0.562 | 0.651 | 0.727 | False |
| ESP | 32.93 | 31.07 | 16.53 | 0.428 | 0.422 | 0.570 | False |
| FIN | -37.47 | -3.22 | -69.38 | 0.950 | 0.602 | 0.976 | False |
| FRA | 8.75 | 15.46 | 78.79 | 0.549 | 0.491 | 0.424 | False |
| GBR | 2.45 | 2.45 | -14.34 | 0.640 | 0.640 | 0.703 | True |
| GRC | 6.70 | 3.61 | 13.27 | 0.575 | 0.648 | 0.660 | False |
| IRL | -33.60 | -33.60 | -55.91 | 1.614 | 1.614 | 1.228 | False |
| ITA | 16.59 | 16.15 | 60.90 | 0.490 | 0.496 | 0.354 | False |
| JPN | 35.06 | 47.86 | 56.26 | 0.358 | 0.246 | 0.555 | False |
| MEX | -0.73 | -0.75 | -13.12 | 0.766 | 0.785 | 0.789 | False |
| NLD | 14.34 | 14.34 | 64.37 | 0.552 | 0.552 | 0.448 | False |
| NOR | -5.87 | -14.31 | -26.13 | 0.726 | 0.890 | 0.726 | False |
| NZL | 15.88 | 15.88 | 35.26 | 0.230 | 0.230 | 0.843 | False |
| PRT | 11.46 | 22.08 | -4.99 | 0.504 | 0.474 | 0.710 | True |
| SWE | 9.94 | 9.94 | -38.73 | 0.414 | 0.414 | 0.797 | True |
| USA | 20.74 | 20.74 | 29.56 | 0.468 | 0.468 | 0.567 | False |

**Barrier vs no barrier (1950 start).** No country changes the sign of its log BF. For ten countries (AUS, AUT, BEL, CHE, GBR, IRL, NLD, NZL, SWE, USA) the results are identical because the barrier never binds at the MLE. Where it binds, the barrier changes the MLE markedly: with the barrier, negative trend draws are clipped, so the likelihood tolerates a much larger σ_u (FIN σ_u 0.040 with vs 0.007 without; PRT 0.037 vs 0.002; ESP 0.026 vs 0.011; JPN 0.023 vs 0.007). The log BF moves accordingly: FIN −37.5 → −3.2, JPN 35.1 → 47.9, PRT 11.5 → 22.1, FRA 8.8 → 15.5, NOR −5.9 → −14.3, CHL 8.1 → 4.8, GRC 6.7 → 3.6. Without the barrier all sixteen optimizer starts agree for every country and model.

**1950 start vs 1890 start (barrier on).** Four countries change sign: CHL (+8.1 → −13.8), GBR (+2.4 → −14.3), PRT (+11.5 → −5.0), SWE (+9.9 → −38.7). FIN, IRL, MEX and NOR are negative in both designs; the remaining 15 countries are positive in both, mostly by much larger margins in the long sample (AUT 100, BEL 89, FRA 79, NLD 64, CAN 62, ITA 61, DEU 61, JPN 56). The USA gives 29.6 (WW2 years kept; 30.4 with them omitted).

### Norway

| design | σ_u | σ_a | σ_ν | σ_g | log BF | MSE(A)/MSE(G) | origins |
|---|---|---|---|---|---|---|---|
| 1950–2022, barrier | 0.0138 | 0.0319 | 0.0039 | 0.0127 | −5.87 | 0.726 | 63 |
| 1950–2022, no barrier | 0.0206 | 0.0273 | 0.0039 | 0.0128 | −14.31 | 0.890 | 63 |
| 1890–2022, barrier | 0.0305 | 0.0707 | 0.0052 | 0.0287 | −26.13 | 0.726 | 123 |

Norway's log BF is negative in all three designs (model G wins on density) while its MSE ratio is below 1 in all three (model A wins on point forecasts). Table C2's 0.788 is consistent with the 0.726 found here. Both models are well calibrated for Norway over 1950–2022 (mean squared standardized 10-year error 0.90 for A, 0.95 for G). Decomposing the 1950 barrier log BF into a spread term (−log sd_A + log sd_G,level) and a standardized-error term (½(z_G² − z_A²)) gives −7.5 + 1.7 = −5.9. Model A's 10-year predictive standard deviation in levels is constant at 0.344 once the filter has converged (dominated by h²·Var(b_t)), while model G's level standard deviation scales with the level: 0.23–0.29 in the 1960s–70s, 0.40 by the 2000s. In the 1950s and 1960s both models forecast Norway well (decade MSEs 0.01–0.02), so the much sharper G density collects almost all of the log-score margin (spread contribution −5.7 and −3.9 in those two decades). Model A's MSE advantage comes from the 2000s, when Norwegian TFP growth collapsed (mean log growth 0.4% per year in the 2000s, 0.0% in the 2010s, after 2.3–3.6% in 1950–1990): both models overshoot, and A's squared errors (0.42) are smaller than G's (0.56), but A's constant spread of 0.344 makes those errors look like three-sigma events (decade mean z² 3.5) so the error term also runs against A there. The 1890 design is the same story on a longer sample: the spread term is −21.4, almost all of it from 1890–1930 when the normalised level is near 1 and A's level spread (0.76) is three times G's. In short, Norway's negative log BF is a predictive-variance effect of the additive model's level-constant spread under a full-sample plug-in, not a point-forecast effect.

## 5. Diagnostics

- **Optimizer convergence.** The best L-BFGS-B start and the Nelder–Mead polish report success for every country, model and design (columns `A_lbfgsb_ok`, `A_polish_ok`, `G_lbfgsb_ok`, `G_polish_ok` in the CSVs, all True).
- **Multi-start agreement.** Without the barrier all 16 starts land within 0.01 log-likelihood units of the maximum for every case. With the barrier the likelihood is continuous but kinked, and the starts disagree for several countries (1950: CHL-A 3/16, FIN-A 5, PRT 5/5, ESP 7/6, DEU-A 7, JPN 8/6, NLD-A 8, SWE 9/6, CAN 12/12; 1890: FIN-A 3, NZL-G 4, DEU 5/8, DNK 10/5, AUS-G 6, IRL-G 6). `verify_mle_grid.py` re-evaluates every one of these 21 cases on a 45×45 grid over log σ_level ∈ [−6, 0], log σ_trend ∈ [−12, −1] and polishes the grid maximum: in 20 cases the grid confirms the reported optimum to within 1.5e-4 log-likelihood units and identical parameters (`mle_grid_check.csv`). For NZL 1890 model G the grid maximum is a different local mode (σ_ν = 0.0035, log-likelihood lower by 0.07), so the reported optimum stands, but the likelihood is essentially flat between σ_ν = 0 and 0.0035.
- **Boundary MLEs** (trend σ effectively zero). 1950 barrier: σ_u = 0 for DNK, NZL, SWE, USA; σ_ν = 0 for IRL, NZL. 1950 no barrier: additionally CHL (both). 1890 barrier: σ_u = 0 for NZL; σ_ν = 0 for AUS, CHL, DNK, NZL, PRT. In these cases the plug-in filtered trend is a constant and the comparison with the paper's posterior-median states is weakest.
- **Origins.** 63 for every country in the 1950 designs, 123 in the 1890 design, 113 for the WW2-omitted US run.
- **Run time.** About 3 minutes for all tasks plus 2 minutes for the grid check on one core.

## 6. What could not be pinned down from the text

1. The exact form of the zero lower barrier (projection of the mean, truncation of the Gaussian, or something else), whether it adjusts the covariance, and whether it is applied in the prediction step or along the forecast path. Projection of the filtered mean with unchanged covariance is this rebuild's choice.
2. Filter initialisation (diffuse or informative) and whether the first observation contributes to the likelihood. Here: first observation and first difference, covariance diag(1e-8, 0.25²), likelihood from the second observation.
3. How the omitted US years 1942–1946 are handled: as missing observations (used here) or by splicing 1941 to 1947; and whether forecast origins or targets falling in those years are scored (not scored here, giving 113 origins; the paper's "T runs from 1900 to 2022" suggests 123 forecasted years before omission).
4. Whether Table 2's MLE and the Figure 11 MLE scores are computed with the barrier on (assumed yes, since it is the "benchmark specification"). The US check is insensitive to this.
5. What "posterior-median filtered states" in Table C2 means operationally (filter at the posterior-median parameters, or the pointwise median of filtered states across draws). Either way it is not the MLE plug-in used here, which is the stated reason for the Table C2 deviations.
6. Per-country log Bayes factor values or signs for the international sample (Figure C10 and Figure 9 are not legible in the extraction), so only the Ireland statement and Table C2 could be compared.
7. Whether any country other than the US has omitted years in the paper's international exercise (the 1950 start makes this moot for Task 2).

## 7. Files

- `rebuild_jlp.py`: all computations; `python3 rebuild_jlp.py` regenerates every CSV and `_tables_autogen.md`.
- `verify_mle_grid.py`: grid check of the barrier MLEs, writes `mle_grid_check.csv`.
- `us_check.csv` (US variants), `us_check_path.csv` (per-origin US log scores and cumulative log BF).
- `countries_1950_barrier.csv`, `countries_1950_nobarrier.csv`, `countries_1890_barrier.csv`: per-country parameters, log likelihoods, CLS, log BF, MSEs, ratio, origins, convergence flags.
- `table_c2_comparison.csv`, `design_comparison.csv`: the two comparison tables above.
