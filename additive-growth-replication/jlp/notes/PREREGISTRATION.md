# Pre-registration — faithful comparison with JLP's international section (EXPLORATORY)

Written 1 November 2026, 00:59 EDT, before any JLP-matched estimate was
computed. Prompted by the author's reviewer: the campaign's backup candidate
duplicated Jones, López-Salido and Philippon (2026), "Is Growth Additive?"
(Banco de España WP 2630, September 2026; NBER WP 35415), Section 5.2 and
Appendix C, which the scout had not read. Goal: match JLP's sample,
estimation and scoring; explain the Norway discrepancy and the disagreement
between forecast-error and probability-based comparisons; then decide
whether anything new survives.

Constraints carried over: no submission, publication, messages or purchases;
the frozen Convergence candidate is untouched; nothing enters any manuscript
automatically.

## 1. JLP's design as read from the text (page numbers are the paper's)

- Models (Section 2.1, p. 7). A: A_t = A_{t−1} + b_{t−1} + σ_u u_t + σ_a a_t,
  b_t = b_{t−1} + σ_u u_t. G: log A_t = log A_{t−1} + g_{t−1} + σ_ν ν_t + σ_g ε_t,
  g_t = g_{t−1} + σ_ν ν_t. The trend innovation enters level and trend
  (G-matrix [[σ_a, σ_u],[0, σ_u]]).
- Zero lower barrier on b_t and g_t "in estimation, filtering, and smoothing"
  (p. 8); TFP normalised to one in the first sample year (p. 8; Figure C9
  note "1950=1" for the international sample).
- Estimation (Section 3.2, Appendix B.4): uniform priors on (σ_a, σ_u) and
  (σ_g, σ_ν); random-walk Metropolis–Hastings with t(12) proposals scaled by
  the inverse Hessian at the MLE, acceptance target 30 percent; 1,000
  retained draws.
- Scoring (Section 4.1–4.2): for each draw, filter the states, initialise the
  h = 10 forecast at the filtered state, compute the 10-year-ahead predictive
  density of A_{t+h} from the state-space law of motion; log predictive
  score; cumulative log score CLS; log Bayes factor = CLS_A − CLS_G; reported
  as the median across draws and as the pooled posterior predictive (average
  densities across draws, then log). Posterior weight w = π_A e^{γ·logBF} /
  (π_A e^{γ·logBF} + π_G) with π_G = 0.9 and γ = 0.25 (Del Negro et al.
  tempering).
- International (Section 5.2, Appendix C): BCL 23 countries, 1950–2022,
  country-specific posteriors, "the same uniform priors and constrained
  Kalman filters used in the U.S. baseline"; Figure C10 per-country
  posterior weights; Table C2 per-country ratio of 10-year MSE, A to G,
  using posterior-median filtered states (forecasts A_t + h·b_t and
  A_t·exp(h·g_t), errors in levels): all below one except Ireland 1.276
  (Norway 0.788).
- Recursive (expanding-window) MLE is reported for the US only (6.1.1).

Details the text does not fix, and the choices made here (to be disclosed
as interpretations, not JLP's): barrier implemented as projection of the
filtered trend mean onto [0, ∞) after each update (covariance unchanged);
initial state = (first observation, first-difference drift) with a diffuse
trend variance (0.25²); uniform prior support (0, 1] for each σ in
normalised units; MH chain 30,000 iterations after 10,000 burn-in, thinned
to 1,000; predictive density of the level (Gaussian for A; lognormal for G,
i.e. Gaussian in logs with the Jacobian), the choice under which the
repository's existing module reproduces JLP's US log BF (30.6 vs 31.5).

## 2. Data

`data/bcl_database.xlsx` (BCL v2.6 as stored in the repository; SHA-256
e35e1b91…), sheet TFP, 23 countries complete 1890–2022; sample 1950–2022,
normalised to one in 1950; no war-year omission (JLP's 1942–1946 omission
concerns the US 1890 sample only). No other data.

## 3. Validation before any comparison (must pass)

V1. US, 1890–2022 omitting 1942–1946: MLE parameters near Table 2 (σ_u 0.005,
σ_a 0.069, σ_ν 0.001, σ_g 0.032) and full-sample log BF in the neighbourhood
of 31.5 (Table B1, uniform prior) under the Bayesian median-draw statistic.
V2. Table C2: the per-country MSE ratios on 1950–2022 reproduced with median
absolute deviation ≤ 0.05 across the 23 countries, Ireland the only ratio
above one. Failure of V2 means the implementation is not faithful; then only
a "method mismatch" note is reported and no comparison is claimed.

## 4. Primary outcomes (per country, 1950–2022, h = 10, π_G = 0.9, γ = 0.25)

O1. JLP-faithful Bayesian log BF (median across draws and pooled) and final
posterior weight on A.
O2. Full-sample MLE plug-in log BF (the scout's estimator on JLP's sample,
with the barrier).
O3. Recursive expanding-window MLE log BF with parameters re-estimated at
every origin using data through the origin only (minimum 20 observations,
so first origin 1969; sensitivity at 15). This is the extension JLP ran only
for the US.
O4. Mean-versus-variance decomposition: alongside the density log BF, the
Table-C2 MSE ratio and a "calibrated-variance" log BF in which each model's
predictive variance is replaced by its own realised 10-year squared-error
mean (so only conditional-mean dynamics differ). A country where the
density log BF and the calibrated-variance log BF disagree in sign is
"variance-driven".
O5. Norway ladder: the scout's design (1890 start, unconstrained, full-sample
MLE plug-in, normalised at 1890) changed one element at a time toward JLP's
(sample 1950–2022; barrier; posterior draws; MSE instead of density),
reporting Norway's log BF or MSE ratio at each rung; the same ladder is run
for all 23 countries so that the element that flips Norway can be checked
for generality.

## 5. What counts as "something new survives" (decided now)

N1. Recursive no-look-ahead evaluation changes JLP's international
conclusion: the count of countries with final posterior weight on A ≥ 0.5
falls by at least 5 relative to O1, or the GDP-weighted (2017 real GDP
weights unavailable here; use the unweighted median) median log BF changes
sign.
N2. The density preference for A is predominantly variance-driven: in at
least 6 of 23 countries the calibrated-variance log BF favours G while the
density log BF favours A.
N3. The design element that flips Norway flips at least 4 other countries in
the same direction, implying a reportable pre-1950 versus post-1950 (or
barrier, or plug-in) contrast that JLP's post-war international sample does
not show.
If none holds, the finding is a confirmation of JLP Section 5.2 with no new
claim, and the backup candidate is closed as duplicative.

## 6. Failure and stop conditions

- V1 or V2 fails after one bounded round of implementation checks.
- MH chains for more than three country-model pairs fail diagnostics
  (acceptance outside 15–50 percent, or the two chain halves' medians differ
  by more than 20 percent of the posterior interquartile range).
- Any criterion in Section 5 holds only because of one country (drop-one
  check overturns it).

## 7. Scrutiny

An independent reconstruction from the paper's equations alone (agent given
the text extraction and the data, not this code) reproduces the MLE
parameters, filtered trends, MSE ratios and plug-in log BF for all 23
countries; disagreements beyond 1e-6 on shared quantities are diagnosed
before any outcome is reported. An adversarial reviewer then attempts to
overturn whichever of N1–N3 holds, or confirms the null.

## Deviations and diagnoses recorded after the outcome (1 November 2026)

1. **Optimizer (Section 7 diagnosis).** The first full run used three
   scale-based starts for the MLE. The independent reconstruction, from a
   4×4 grid of starts with a 45×45 grid check, found higher likelihoods under
   my own filter in five countries (Chile, Spain, Finland, Japan, Portugal):
   the zero barrier kinks the likelihood and interior modes can be narrow.
   Two intermediate fixes (a 6×6 and a 16×16 grid pre-screen) still missed
   Finland's ridge and Chile's interior mode respectively; the final
   optimizer uses the reconstruction's 4×4 scale-free starts plus the three
   scale-based starts, L-BFGS-B from each, and a Nelder–Mead polish, and
   reproduces the reconstruction's optima to four decimals in all five
   countries. Runs 1–3 are archived under `output_v1_localopt/` and
   `output_v2_coarsegrid/`; run 3 was stopped before completion. Only the
   final run is reported. The Bayesian chains were not affected in the same
   way (Finland's posterior median already sat on the higher mode), but the
   chain for Chile failed the split-half diagnostic in run 2 (bimodal
   posterior), which is reported.
2. **Material consequence of near-tied optima.** For Chile the boundary
   optimum (σ_u = 0) and the interior optimum differ by 0.015
   log-likelihood units but give plug-in log Bayes factors of +22.3 and
   +8.2; for Finland the two modes (0.7 units apart) give −3.2 and −37.5.
   Plug-in verdicts for these countries are therefore fragile to the
   parameter point, which is an argument for JLP's posterior averaging and
   is recorded as a post hoc observation, not a result.
3. **Post hoc checks not in Sections 3–5:** the initial-trend-variance and
   first-ten-origins sensitivity (`output/init_sensitivity.csv`), the
   decade profile of score differences for the disagreement countries, and
   the level-heteroskedasticity measure (standard deviation of annual level
   changes, 1990–2022 over 1950–1982) used in the verdict's Section 4. The
   heteroskedasticity measure was chosen after seeing which countries
   disagreed.
4. The pre-registration's N1 "GDP-weighted" clause was replaced by the
   unweighted median as written in its own parenthesis; no weights were
   available.
5. **Chain length (found by the adversarial review).** Runs 1–4 used
   5,000 burn-in and 15,000 kept iterations thinned to 1,000, half the
   lengths stated in Section 1; the final run uses the pre-registered
   10,000 + 30,000 thinned by 30. The proposal scale at a boundary MLE
   (trend σ = 0, Hessian undefined) was also too small in runs 1–4 and
   caused the split-half failures for Denmark, New Zealand and the United
   States; the final run uses fixed scales tied to the series there. Run 4
   is archived under `output_v4_shortchains/`.
6. **V1 tolerance.** Section 3 said "in the neighbourhood of 31.5" without
   a number; the evaluation script tests |log BF − 31.52| < 5, chosen at
   evaluation time. The observed value (about 30) would pass any tolerance
   of 2 or more.
7. **Wording corrected after review.** Finland is not a geometric exception
   in every design (positive under recursive estimation; its −37.5 plug-in
   value exists only at the higher likelihood mode, where the barrier binds
   in 11 years); the earlier draft's "artefact" for the pre-1950 sample
   presupposed that the post-war sample is the right one; the
   heteroskedasticity account is a signed correlation, not a mechanism, and
   the exact statement is that scoring both models as level Gaussians with
   calibrated constant variance gives log BF = −(n/2)·log(MSE ratio), so the
   four density-versus-MSE disagreements are variance-shape effects by
   construction (adversarial review, finding on Section 4).
