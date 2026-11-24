# Adversarial review — JLP international comparison (1 November 2026)

Reviewer: adversarial, independent of the author and of the rebuild agent. Own filter
(matrix form), own optimizer (7×7 starts + L-BFGS-B + Nelder–Mead, then an 80×80 dense
grid check), own scoring and own sampler: `review/adv_check.py`; numbers in
`review/adv_check_results.json`, `review/adv_chain_dnk.json`. All paths below are relative
to the exploration directory. Severity: blocking / should-fix / minor / no issue.

## Findings

**1. Reproduction of the plug-in cells — no issue.**
Norway, Finland, Chile, 1950–2022 normalised at 1950, zero barrier as projection:

| country | own log BF | author (`countries_main.csv` d_logbf) | rebuild | own MSE ratio | author | rebuild |
|---|---|---|---|---|---|---|
| NOR | −5.867889 | −5.867890 | −5.867889 | 0.725574 | 0.725574 | 0.725574 |
| FIN | −37.474613 | −37.474608 | −37.474614 | 0.949812 | 0.949812 | 0.949812 |
| CHL | +8.142184 | +8.142185 | +8.142185 | 0.615331 | 0.615331 | 0.615331 |

MLE parameters agree to six decimals in all twelve cells (e.g. NOR A (0.031884, 0.013747),
G (0.012731, 0.003884)); my dense grid finds no higher likelihood. Norway's standardised
squared 10-year errors 0.897 (A) and 0.950 (G) confirm the "both calibrated" remark. The
author's calibrated-variance column also reproduces (NOR −5.653, FIN −11.216, CHL +8.014).
Three implementations written separately agree, so the numbers are not in question; the
interpretation choices they share are (finding 9).

**2. Near-tied optima — no issue on the numbers, should-fix on the framing**
(`RESEARCH_VERDICT.md` §2 last bullet; `PREREGISTRATION.md` deviations item 2).
Own filter: Chile boundary A (0.0693, 0) log-lik 87.146 vs interior 87.161, log BF +22.35
vs +8.14, MSE ratio 0.390 vs 0.615. Finland ridge (0.0363, 0.0400) log-lik 97.657 vs low
mode (0.0577, 0.0074) 96.947, log BF −37.47 vs −3.22. Confirmed. What the verdict omits:
at Finland's low mode the barrier never binds (0 of 73 years) and at the ridge it binds in
11 years, so the −37.5 verdict exists only because of the barrier's form, which the paper's
text does not fix. "An argument for posterior averaging" is the wrong lesson; the right one
is that Finland's density verdict is an artefact of an unidentified implementation detail
(Bayesian 5–95% draw range [−54.6, +12.4] says the same).

**3. Chain length deviates from the pre-registration and is not disclosed — should-fix**
(`PREREGISTRATION.md` line 51: "30,000 iterations after 10,000 burn-in, thinned to 1,000";
`code/run_countries.py` line 28: `n_burn=5000, n_keep=15000, thin=15`). Half the
pre-registered length; absent from the deviations appendix (items 1–4).

**4. Stale number in the Norway paragraph — should-fix** (`RESEARCH_VERDICT.md` line 92:
"reproduced at 0.784"). The final run's posterior-median-state ratio is 0.7734
(`countries_main.csv`, and the verdict's own §2 and table say 0.773). 0.784 is the archived
`output_v1_localopt`/`v2` value (0.7838). Conclusion unaffected.

**5. V1 pass threshold not pre-registered — minor** (`code/make_table_and_criteria.py`:
`abs(x − 31.52) < 5`). The pre-registration says "in the neighbourhood of 31.5"; the ±5
tolerance was chosen at evaluation time. 30.14 would pass any reasonable tolerance.

**6. N1, N2, N3 evaluated as written — no issue, two notes.**
N1: O1 count 16 → recursive 13 (drop 3 < 5); medians 12.8 and 12.4, same sign. Note the
mixing of estimators: O1 is a Bayesian 63-origin weight, O3 a plug-in 44-origin weight. A
like-for-like plug-in count on the recursive origins is also 16 → 13, and O2 (full-sample
plug-in) is 15 → 13; no accounting reaches 5. N2: zero countries under either the Bayesian
or the plug-in density. N3: Norway's density sign never flips, so the criterion is vacuous
as written; the sample start flips four other countries (CHL, GBR, PRT, SWE), one short of
the "at least 4 other" count that would have counted had Norway flipped. The verdict
reports this honestly but then calls the four flips a "sample-start artefact" (§7), which
presupposes that the post-war sample is the right one; "sample dependence" is the neutral
word.

**7. The heteroskedasticity explanation (§4) — survives as a correlation, fails as a
mechanism; should-fix the wording.** Own recomputation of corr(ratio, Bayesian log BF):

| measure | Pearson | Spearman | Pearson no IRL | Spearman no IRL |
|---|---|---|---|---|
| level-change sd ratio, 1990–2022 / 1950–1982 | −0.736 | −0.484 (p=.02) | −0.574 | −0.411 (p=.06) |
| log-change sd ratio, same split | −0.794 | −0.688 | −0.652 | −0.643 |
| level-change ratio, split 1985 | −0.718 | −0.418 (p=.05) | −0.510 | −0.335 (p=.13) |
| scaling index log(ratio)/log(level ratio) (0 = additive, 1 = geometric variance) | −0.521 | −0.352 (p=.10) | −0.335 (p=.13) | −0.259 (p=.24) |

The sign is robust; the rank correlation on the pre-registered measure is weak without
Ireland and the measure that actually asks "did volatility scale with the level?" is not
significant once Ireland is dropped. Counterexamples: Sweden (level ratio 1.82, scaling
index 1.1, log BF +14.3) and Germany (1.67, 0.79, +26.7) have growing level variance and
are strongly density-additive; Finland and Britain have *falling* log-change variance
(0.90, 0.85) yet are density-geometric. The correlation is also stronger with the
log-change ratio than with the level-change ratio the text names, which contradicts the
specific mechanism claimed. More decisively: if both models are scored as Gaussians in
levels with a constant variance equal to their own realised MSE, the log BF is identically
−(n/2)·log(MSE ratio), positive for all 22 countries with ratio < 1 (NOR +10.1, FIN +1.6).
So the four density-versus-MSE disagreements are, by construction, entirely a
variance-*shape* effect (constant versus level-proportional). That is a cleaner statement
than §4's and it is exactly "A's constant level variance is wrong where variance grew (and
G's constant log variance is wrong where it did not)" — nothing more. The pre-registered
calibrated-variance measure keeps G's lognormal shape, so N2 could never detect this
mechanism; the verdict's sentence juxtaposing "N2 occurs in no country" with the §4
explanation should say so.

**8. Sentences claiming more than the numbers support — should-fix.**
- §1 "shrink to Ireland, Norway, Finland and two marginal cases": Finland is +3.9 under
  recursive estimation and its verdict depends on the barrier mode (finding 2); Norway is
  +1.9 on the recursive origins with full-sample parameters. Only Ireland is geometric in
  every design.
- §3 "The barrier ... changes no sign at 1950": true of signs, but it moves Finland by 34
  units, Japan by 13, Portugal by 11, France by 7. "Changes no sign" undersells it.
- §3 "there is no discrepancy on the statistic JLP publish per country": the MSE
  statistic, yes; the per-country density weight (Figure C10) is unverified.
- §5 "does not change their cross-country conclusion": true for the counts; but 9 of 23
  countries move by more than 10 log BF units between full-sample and recursive parameters
  on identical origins and 4 change sign against the Bayesian verdict (BEL, FIN, GBR, GRC).
  That is more than "a caution".
- §2 "near-tied optima ... an argument for JLP's posterior averaging": see finding 2.
- §4 is labelled post hoc throughout; no post hoc check is presented as a result. Good.

**9. Chains — should-fix (method), no issue (verdict).** Three model-A chains (DNK, NZL,
USA) fail split-half; the condition is "more than three", so not met literally. Chile's
chain failed in run 2 and passed in the final run with the same seed because the MLE start
moved, so a fourth failure was contingent on the optimizer. Cause: the proposal is scaled
by the inverse Hessian at an MLE with σ_u ≈ 1e-10, where the finite-difference Hessian is
undefined and the code falls back to a diagonal proposal with floor 1e-4 and a single
scalar adaptation. The long-chain check reuses that proposal and still fails; it shows the
verdict is insensitive (log BF moves 0.1–2.6) but does not settle convergence. My own
random-walk sampler on σ with fixed scales (0.003, 0.0015), 60,000 iterations, acceptance
0.52, passes split-half for Denmark with posterior median σ_u 0.0019 (author 0.0018), IQR
0.0034. So the posterior is well-behaved and the failures are a sampler artefact. In
spirit the condition is at its limit for an identifiable reason; re-run the three with a
properly scaled proposal rather than a longer one, and report Chile's run-2 failure in the
chain line of `decisive_table.md`.

**10. Table C2 fidelity — minor.** Median absolute deviation 0.046 passes the 0.05 bar
narrowly; four countries deviate by more than 0.15 (NZL 0.27, SWE 0.18, IRL 0.18, GBR
0.17) and the MLE-state version fails (0.062). The pass depends on reading
"posterior-median filtered states" as the pointwise median of filtered trends across
draws. Disclosed in §2; the word "reproduces" in §1 should carry that qualifier.

## Strongest objections

*To the verdict (is the author underselling?).* For "nothing new survives": the three
pre-registered criteria fail cleanly under every accounting I tried; JLP's aggregate
claims (A wins in most countries, Ireland the exception, Table C2 within identification)
reproduce under every design; nothing here overturns Section 5.2. Against: two facts are
sharper than the verdict says and are reportable as a short note, not a paragraph —
(i) country-level exceptions are not identified: Finland, Norway, Belgium, Britain and
Greece change verdict with estimation window or barrier mode, so "which countries are
geometric" is not a stable object in JLP's international evidence; (ii) all four
density-versus-MSE disagreements are variance-shape effects by the identity in finding 7,
so the per-country density weights test variance scaling as much as mean dynamics. My
call: the bottom line (close the backup candidate, no manuscript) is right; the residue is
a methodological comment of two findings, not trivia, and the write-up should state (i)
and (ii) as such instead of calling Finland geometric and labelling the flips an artefact.

*To the whole exercise (referee).* "Faithful" is established at the aggregate level only.
The barrier's form, the initialisation and the prior support are not fixed by the text,
and finding 2 shows the barrier form alone moves Finland by 34 units; the per-country
density target (Figure C10) is unreadable, so the "Norway discrepancy" is compared with a
sentence, not a number; the Table C2 reproduction passes on the median with four countries
off by more than 0.15; the chains are half the pre-registered length. The Jacobian is the
one choice the US check does pin (omitting it would shift the US log BF by roughly
Σ log A_{t+h}, of order 100). A referee would accept "reproduces JLP's aggregate
international conclusions and Table C2 within the identification the text leaves open"
and reject "reproduces their international section".

## Verdict

The numbers are right: three independent implementations agree to 1e-6 on every plug-in
cell I recomputed, the pre-registered criteria N1–N3 fail as written under every
accounting, and the chain failures are a proposal-scaling artefact that a re-scaled
sampler removes without changing any verdict. "Nothing new survives" is the correct
decision for the backup candidate. The write-up needs five fixes before it is relied on:
disclose the halved chain length; correct the stale 0.784; stop naming Finland (and by
implication Norway) as geometric exceptions when their verdicts flip with the estimation
window and the barrier mode; replace the §4 heteroskedasticity correlation, which is
fragile in rank terms without Ireland and has clear counterexamples, with the exact
statement that the four density-versus-MSE disagreements are variance-shape effects
(mean-only scoring gives −(n/2)·log MSE ratio, positive in all four); and qualify
"reproduces" by the identification left open (barrier form, Figure C10 unread). None of
these changes the recommendation.
