# Research verdict — faithful comparison with JLP's international section (EXPLORATORY, 1 November 2026)

Question (from the author's reviewer): the campaign's backup candidate, "is
TFP growth additive outside the US?", duplicated Jones, López-Salido and
Philippon (2026) Section 5.2 and Appendix C. Match their sample, estimation
and scoring; explain the Norway discrepancy and the disagreement between
forecast-error and probability-based comparisons; then decide whether
anything new survives. Pre-registration: `notes/PREREGISTRATION.md`
(written 00:59, before any JLP-matched estimate). Code: `code/`. Outputs:
`output/` (`decisive_table.md`, `decisive_figure.png`, `countries_main.csv`,
`us_check.json`, `criteria_evaluation.json`, `rebuild_comparison.csv`,
`long_chain_check.json`, `heteroskedasticity_summary.json`,
`disagreement_time_profile.json`; the earlier `init_sensitivity.csv` is in
`output_v1_localopt/`). Earlier runs with a deficient optimizer are archived
in `output_v1_localopt/` and `output_v2_coarsegrid/` (see the
pre-registration's deviations appendix); only the final run is reported.
Independent reconstruction: `rebuild/REBUILD_JLP.md`. Adversarial review:
`review/ADVERSARIAL_REVIEW.md`.

## 1. Verdict in one paragraph

Nothing new survives. With JLP's sample (1950–2022, normalised at 1950),
their models with the zero barrier, country-specific posteriors under
uniform priors, and their 10-year posterior-predictive scores, this
reconstruction reproduces their published Table C2 (median absolute
deviation 0.045 across 23 countries; Ireland the only MSE ratio above one)
and their US benchmark (parameters to the third decimal; log Bayes factor
30.5–30.8 against their 31.5), and agrees with an independent
reconstruction from the paper's equations to five decimals on every
post-war plug-in cell. On that design the campaign scout's eight
"geometric" countries shrink to Ireland, the only country geometric in
every design; Norway, geometric on the density criterion in full-sample
designs but additive on point forecasts; Finland, whose verdict depends on
which of two near-tied likelihood modes is used and which is additive
under recursive estimation; and two marginal cases (United Kingdom,
Mexico). None of the three pre-registered
"something new" criteria holds: recursive no-look-ahead estimation moves
individual countries but not the cross-country conclusion (N1); the
pre-registered variance-driven pattern occurs in no country (N2); Norway's
density-based verdict is negative at every rung of the design ladder, so no
design element "flips" it (N3). The backup candidate is closed as
duplicative of JLP Section 5.2. Two explanatory observations are recorded
below as post hoc, not as results; the adversarial review
(`review/ADVERSARIAL_REVIEW.md`) confirmed the null and corrected the
wording of both.

## 2. What was matched and how well (validation V1, V2: pass)

- US, 1890–2022 omitting 1942–1946: MLE σ_u 0.0048, σ_a 0.0681, σ_ν 0.0005,
  σ_g 0.0322 (JLP Table 2: 0.005, 0.069, 0.001, 0.032); plug-in log BF 30.4
  (JLP's full-sample MLE path ends near 30); Bayesian median-draw 30.5,
  pooled 30.8 (JLP uniform prior 31.5); MSE ratio 0.44 plug-in (JLP 0.43).
- Table C2 (23 countries, posterior-median filtered states): median absolute
  deviation 0.045, Ireland the only ratio above one (1.25 vs 1.276); Norway
  0.767 vs 0.788. Largest deviations: New Zealand (0.232 vs 0.507),
  Germany (0.488 vs 0.376), United Kingdom (0.804 vs 0.642), Switzerland
  (0.485 vs 0.607); the
  ratio is sensitive to the posterior trend variance, which the text's
  "posterior-median filtered states" leaves partly open.
- Chains (final run, pre-registered lengths 10,000 + 30,000 thinned to
  1,000, boundary-aware proposal): acceptance 0.27–0.33; the split-half
  check passes for all 46 chains. Relative to the earlier short-chain run
  the Bayesian log Bayes factors change sign nowhere but move by more than
  2 in four countries (Germany 26.7 to 14.6, Sweden 14.3 to 3.3, Ireland
  −33.9 to −30.5, New Zealand 12.7 to 15.0), because the repaired proposal
  explores the trend variance more widely where the MLE sits near zero;
  countries with posterior weight on A at or above one half are 14 rather
  than 16. Magnitudes for Germany and Sweden are therefore sampler-sensitive
  and only their signs should be read.
- Optimizer: the independent reconstruction found higher likelihoods than
  my first optimizer in five countries (the barrier kinks the likelihood);
  the final optimizer reproduces its optima to four decimals (pre-registration
  appendix, item 1). A consequence worth recording: near-tied optima give
  very different plug-in verdicts (Chile +22.3 against +8.1 for a 0.015
  log-likelihood gap; Finland −3.2 against −37.5 for 0.7), which is an
  argument for JLP's posterior averaging over plug-in estimates.
- The scout's numbers are reproduced exactly by this code at the scout's
  design (rung b of the ladder equals the repository module to 1e-4), so
  every difference below is a design difference, not a coding difference.

## 3. The scout's exceptions, resolved (pre-registered O5 ladder)

| Country | Scout: 1890 start, no barrier, plug-in | 1950 sample, barrier, plug-in | JLP-matched Bayesian (median draw) | MSE ratio (Table C2 style) |
|---|---|---|---|---|
| Chile | −13.8 | +8.1 | +8.6 | 0.59 |
| Portugal | −4.0 | +11.5 | +7.6 | 0.54 |
| Sweden | −40.7 | +9.9 | +3.3 | 0.70 |
| United Kingdom | −12.4 | +2.4 | −1.4 | 0.80 |
| Mexico | −12.3 | −0.7 | −1.3 | 0.79 |
| Finland | −23.5 | −37.5 | −27.9 | 0.93 |
| Norway | −39.8 | −5.9 | −8.5 | 0.77 |
| Ireland | −56.3 | −33.6 | −30.5 | 1.25 |

The 1890 start is what made Chile, Portugal, Sweden and the United Kingdom
look geometric: their pre-1950 series carry the depressions and wars in
which a level-additive model with a non-negative trend forecasts badly. On
JLP's post-war sample these four are additive or marginal. Which sample is
the right one is a substantive choice, not a correction: JLP restrict the
international exercise to 1950–2022, and the four flips are a near miss for
criterion N3 rather than a finding. The barrier
matters a great deal at 1890 (Austria +50 to +100, Belgium +52 to +89) and
changes no sign at 1950, because post-war trends are positive. Posterior
draws versus plug-in MLE change one sign (United Kingdom, +2.4 to −1.1).

**Norway.** Its 10-year MSE ratio is reproduced at 0.767 against JLP's
0.788, so there is no discrepancy on the statistic JLP publish per country.
Its density-based log Bayes factor is negative in every design here
(−40, −26, −14, −6, −8, −25 along the ladder and under recursive
estimation); the independent reconstruction finds the same (−5.9 plug-in,
−14.3 without the barrier, −26.1 at 1890) and traces the sign to the spread
term: both models are calibrated (mean standardised squared errors 0.90 and
0.95), A's 10-year level spread is constant while G's scales with the
level and is smaller in the 1960s–70s when both forecast well, so G
collects the log-score margin early; A's point-forecast advantage comes
from the 2000s growth collapse. JLP's text says "most countries ... show a positive log Bayes
factor, with the notable exception of Ireland" and publishes per-country
posterior weights only as Figure C10, which the text extraction cannot
read; whether Norway's weight in that figure is below one half cannot be
checked without their code. The "Norway discrepancy" is therefore a
disagreement between two criteria (point-forecast MSE favours A, predictive
density favours G), not a disagreement with JLP's published table.

## 4. Why forecast-error and probability-based comparisons disagree (post hoc)

In four countries the density favours G while the MSE favours A (Finland,
United Kingdom, Mexico, Norway); Ireland is geometric on both. The exact
statement, supplied by the adversarial review: if both models are scored as
Gaussians in levels with calibrated constant variances, the log Bayes
factor equals −(n/2)·log(MSE ratio) and has the sign of the MSE comparison;
so every disagreement between the density and the MSE verdicts is, by
construction, an effect of the variance shape (model A's constant level
variance against model G's level-scaling lognormal variance), not of the
conditional means. JLP make the same mean-versus-variance distinction in
their Appendix B.1 for the US. A descriptive correlate was also found and
is weaker than first written: the standard deviation of annual level
changes in 1990–2022 relative to 1950–1982 is larger in the four
disagreement countries and Ireland (1.2–5.7, median 2.1) than elsewhere
(median 0.94), and correlates −0.76 with the Bayesian log Bayes factor; but
the rank correlation without Ireland is marginal (p ≈ 0.06), a direct
variance-scaling index is insignificant without Ireland, and Sweden and
Germany have growing level variance with strongly additive verdicts. It is
a signed correlation, not a mechanism. The pre-registered N2 instrument,
which kept G's lognormal shape, could not have detected a variance-shape
effect, which is why it fired in no country.

For Finland and Norway the geometric advantage accrues in the 1960s and
1970s target years (Finland −8.1 and −8.2; Norway −5.7 and −5.8) and
reverses in the 2010s. In the first run (local-optimum parameters) the
initial trend variance (0.25², 0.1², 0.05²) changed nothing and dropping
the first ten origins moved Finland's plug-in log Bayes factor to 0.0 and
Norway's to −1.9 (`output_v1_localopt/init_sensitivity.csv`); this check
was not re-run on the final parameters.

## 5. Recursive estimation (pre-registered O3)

Re-estimating both models at every origin with data through the origin only
(first origin 1969): log Bayes factor positive in 18 of 23 countries, as
with full-sample parameters; median 12.4 against 12.3 for the plug-in on the
same origins; countries with posterior weight on A at or above one half fall
from 14 to 13. Individual countries move a lot in both directions (Belgium
+21 to −2, Germany +29 to +5, Norway +2 to −25, Greece +6 to −5, Finland
−19 to +4; Austria +26 to +38, France +15 to +34, Italy +15 to +35), which is a caution about
reading any single country's verdict from a full-sample fit, and is the
extension JLP report only for the US. It does not change their
cross-country conclusion.

## 6. Limitations

- Interpretation choices the text does not fix (barrier as projection of
  the filtered trend mean; initial state and variance; uniform prior
  support; level-density scoring with the Jacobian for G) are documented;
  the independent reconstruction made the same choices independently and
  lists the same open items; the US and Table C2 reproductions bound them.
- JLP's per-country density results (Figure C10) could not be read, so the
  Finland and Norway density verdicts are compared with their text, not
  their numbers.
- BCL v2.6 as stored in the repository; JLP may use a later vintage.
- "Faithful" holds at the aggregate level only (adversarial review): the
  barrier's form is not identified by the text and moves Finland's plug-in
  value by 34 units between near-tied modes; JLP's per-country density
  results (Figure C10) are unread; Table C2 passes on the median with four
  countries off by more than 0.15.
- Section 4 is post hoc; its heteroskedasticity measure (1990–2022 versus
  1950–1982 standard deviation of level changes) was chosen after seeing
  which countries disagreed.

## 7. Recommendation

Close the backup candidate. Record in the campaign's decision package that a
JLP-matched comparison reproduces their international section and that
the scout's exceptions came from the 1890 sample start. The only
reportable residue is methodological: the density criterion's verdict in
four countries is a variance-shape effect by construction; individual
country verdicts are unstable under recursive estimation and, for two
countries, under near-tied likelihood modes. That is a paragraph for a
referee report or a short comment, not a paper. No manuscript is proposed.

## 8. Independent reconstruction and adversarial review

Reconstruction (`rebuild/REBUILD_JLP.md`, own code from the paper's
equations, no access to this code): US check identical (30.43, 0.443, same
parameters); 23-country plug-in log Bayes factors and MSE ratios at 1950
with and without the barrier agree with the final run to 1e-5
(`output/rebuild_comparison.csv`); at 1890 the largest difference is 0.10
(Finland). Its Table C2 comparison with MLE states (median absolute
deviation 0.062, deviations negative for 21 of 23) supports reading JLP's
"posterior-median filtered states" as posterior objects, which is what the
final run uses (0.045). It found the optimizer defect described in
Section 2 and the Norway spread-term decomposition quoted in Section 3.

Adversarial review (`review/ADVERSARIAL_REVIEW.md`, own matrix-form
filter, optimizer and scorer): reproduces Norway, Finland and Chile to
about 1e-6 against both this run and the reconstruction on log Bayes
factors, MSE ratios and all twelve parameters, with an 80×80 grid finding
no higher likelihood; confirms N1–N3 fail under every accounting tried,
including a like-for-like plug-in count on the recursive origins; and
confirms the null. Its five should-fix findings and their dispositions:
(1) chains at half the pre-registered length, undisclosed: fixed, the final
run uses the pre-registered lengths and a boundary-aware proposal, and the
deviation is disclosed; (2) a stale Norway number (0.784) from an archived
run: corrected; (3) the V1 tolerance chosen at evaluation time: disclosed;
(4) Finland wrongly listed as a geometric exception (positive under
recursive estimation; its −37.5 exists only at the higher likelihood mode,
where the barrier binds in 11 years): wording corrected throughout;
(5) the heteroskedasticity account presented as a mechanism when it is a
signed correlation with counterexamples (Sweden, Germany), and the exact
variance-shape statement supplied: Section 4 rewritten. Its call on the
underselling question: the recursive-estimation instability and the
variance-shape point are real but methodological, and "nothing new
survives" is the right decision for the backup candidate. Its strongest
referee objection, that "faithful" holds at the aggregate level only, is
recorded in Section 6.
