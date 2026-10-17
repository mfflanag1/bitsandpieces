# Omitted-intangible economic sensitivity model

**Status:** completed break-even sensitivity; no latent asset estimate
**Evidence class:** growth-accounting boundary analysis
**Claim ceiling:** the model quantifies combinations required to explain the
observed slowdown; it does not show that omitted investment exists or caused
the slowdown.

## Question

The arithmetic bound says that total intangible contribution would need to be
15.44 times the measured contribution to account for half of the 1.190
percentage-point U.S. slowdown. That multiple conflates two objects:

- \(\sigma=s_o/s_m\): a hypothetical omitted capital-service income share
  relative to a reference measured intangible share; and
- \(\gamma=\Delta g_o/\Delta g_m\): a hypothetical omitted capital-service
  growth deceleration relative to a reference measured deceleration.

Under a constant-share scenario, choose a positive reference
\(s_m,\Delta g_m\) with product equal to the observed contribution \(c_m\),
and let \(c_o=s_o\Delta g_o\). Then

\[
c_{total}=c_m(1+\sigma\gamma).
\]

The existing accounting result identifies the required product
\(\sigma\gamma\), not either factor separately. The reference share and
deceleration are not separately calibrated from the files. This is conditional
on holding the published real-value-added slowdown denominator fixed and adding omitted
capital services without renormalizing the observed factor shares.
If service-income shares change between the two periods, an exact
decomposition also needs share-change terms and this share × deceleration
interpretation no longer follows. The frontier's numerical product remains
a contribution-equivalent break-even multiple, not a separate estimate of
income shares or growth rates.

More precisely, in an annual model \(c_y=s_y g_y\), let bars denote the
within-period means, let \(t=0,1\) index the pre and post periods, and define
the within-period *population* covariance as
\(\operatorname{Cov}_t(s,g)=\overline{sg}_t-\overline s_t\overline g_t\).
Then

\[
\overline c_0-\overline c_1
=\frac{\overline s_0+\overline s_1}{2}
  (\overline g_0-\overline g_1)
+\frac{\overline g_0+\overline g_1}{2}
  (\overline s_0-\overline s_1)
+\operatorname{Cov}_0(s,g)-\operatorname{Cov}_1(s,g).
\]

Thus even holding the output boundary fixed, the period-mean contribution
change need not equal one share times a growth deceleration. The observed
\(c_m\) is the published contribution change; the files used here do not
separately recover all the service-share, service-growth, and covariance
terms needed to carry this decomposition over to omitted assets. The simple
product frontier is deliberately a **constant-share, zero covariance-change
scenario**, not an identity for the latent economy.

## Break-even implications

| Target share | Required \(\sigma\gamma\) | Required \(\sigma\) if \(\gamma=1\) | Required \(\sigma\) if \(\gamma=2\) |
|---:|---:|---:|---:|
| 10% | 2.09 | 2.09 | 1.04 |
| 25% | 6.72 | 6.72 | 3.36 |
| 50% | 14.44 | 14.44 | 7.22 |
| 100% | 29.88 | 29.88 | 14.94 |

Within the constant-share scenario, a large omitted stock is insufficient by
itself: its service growth must also decelerate in the correct period.
Conversely, an unusually sharp deceleration cannot contribute much when the
omitted service-income share is small. Changing shares break that simple
interpretation.

![Break-even sensitivity frontier](../figures/omitted_intangible_sensitivity_frontier.png)

The curves are break-even sets, not confidence regions, identified sets,
posterior contours, or welfare calculations.

The frontier is not universal to output-mismeasurement models. Capitalizing
previously omitted investment can change measured value added, the slowdown
denominator, observed factor shares, and the residual. It can also introduce a
share-change term that this constant-share scenario omits.
The present frontier applies only to the declared fixed-boundary additive
account; it is a benchmark against which a richer J-curve remeasurement must
show its denominator and share effects explicitly.

## Identification boundary

Existing files identify the measured contribution, aggregate slowdown, required
product for each target, and a transparent factor grid. They do not identify an
omitted capital-service income share, user costs, depreciation or survival,
gestation, or period-specific service-growth deceleration. Those quantities
enter through \(\sigma\) or \(\gamma\); splitting them into additional
unmeasured factors would add notation, not identification.

## Reproduce

```bash
python3 scripts/build_omitted_intangible_sensitivity.py
```

The builder writes two CSV tables, a JSON summary, and the figure under
`results/tables` and `figures`.
