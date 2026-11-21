---
title: "Three outcome-withheld feasibility tests for small-scale dark matter: Sculptor and Draco proper motions, and the GD-1 spur"
author: Maxwell Flanagan
date: 26 November 2026 (draft, not refereed)
---

*Prepared with AI assistance (Anthropic Claude: Claude Opus 5.5; OpenAI Codex: gpt-6.2-astra) under the author's direction; not independently refereed.*

## Summary

We asked whether three public data sets can decide a dark-matter question **before** looking at the
decisive measurements. Each test fixed its model families, scoring rule and success criterion in a
written protocol, then simulated the experiment on the real sample footprint and errors. All three
fail their criterion. They are negative feasibility results, not measurements of the halos or the
perturber.

| Test | Decisive data (withheld) | Criterion | Result |
|---|---|---|---|
| Sculptor, cusp vs core | 119 HST internal proper motions | ≥ 80% correct decisive calls per family at 5% false calls | **8.6% (core), 8.7% (cusp)** |
| Draco, cusp vs core | 364 HST + 422 Gaia DR3 proper motions | same | **22.4% (core), 15.1% (cusp)** |
| GD-1 spur vs stream | DESI DR2 radial velocities, 4 spur + 13 stream stars | separate encounter models A and B | shift **+0.63 km/s (95%: −5.65 to +7.65)**; A/B power 42% |

## What "blind" means here

The protocols are local files written before the corresponding fits by the same AI-assisted
workflow. They were not registered with any external service and carry no independent timestamp, so
they are *internally pre-specified*, not pre-registered in the formal sense. For Sculptor and Draco
the measured proper-motion columns were never parsed: the extraction scripts read only positions,
proper-motion uncertainties and identifiers (fixed byte ranges or columns, checkable in
`select_hst.py` and `prepare.py`), although the published files containing the motions were
downloaded. For GD-1 the protocol, design, model templates and scoring code were SHA-256 hashed
before the velocities were read (the hashes still verify), but the hash file was written seconds
before scoring in the same session. In every case the published aggregate conclusions (Vitral et al.
2024, 2026; Jarvis et al. 2026) were known to the analysts.

## 1. Sculptor

**Design.** Two spherical Dehnen halos with inner slope 0 (core) or −1 (cusp) and outer slope −4,
an oblate self-gravitating Plummer tracer (Vitral et al. 2026 photometry, 85.8 kpc), axisymmetric
Jeans equations with constant meridional anisotropy, and log-uniform priors on halo scale, mass at
300 pc and anisotropy. Inclination is marginalised (uniform in cos i), not fixed. Each family is fit
to the 1,604 line-of-sight members of Tolstoy et al. (2023). Mock proper-motion catalogs are drawn at
the 119 released HST positions with their quoted errors (median 8.1 and 8.0 km/s per coordinate),
scored by a posterior-predictive likelihood ratio, with thresholds calibrated on 3,000 mocks per
family and power measured on 4,000 new mocks.

**Result.** Decisive correct calls: 342/4,000 cores (8.55%) and 348/4,000 cusps (8.70%); held-out
false-call rates 5.4% and 4.4%. Sensitivity runs stay below 10%: local-median subtraction
(8.3/8.9%), excluding spectra near HST stars (8.4/8.7%), a finer grid and new seed (8.5/8.8%), the
authors' 1,760-star spectroscopy (8.0/7.4%), and a wider halo-scale prior (7.8/8.0%). Perfect
astrometry at the same positions gives only 12.3/13.6%. Requiring the core to stay shallow
(|slope| ≤ 0.5) at 175 pc raises power to 24.5/27.4%.

**Relation to Vitral et al. (2026).** That paper excludes a cusp at 99.8% confidence at a fiducial
inclination of 57.1°, and states that the confidence falls sharply toward edge-on and that inclination
is a significant degeneracy. Our forecast, which marginalises inclination, largely restates that
degeneracy in forecast form. The line-of-sight data alone put the posterior median at cos i ≈ 0.31
(core) and 0.22 (cusp), i.e. i ≈ 72–77°, which is the regime where they report weak constraints. The
model families also differ from theirs, so this is not a re-analysis of their measurement.

## 2. Draco

**Design.** The same method, applied to the 364 HST stars of Vitral et al. (2024; projected radii
42–297 pc, median errors 7.1 and 7.0 km/s) plus Gaia DR3 errors for the 422 deposited
spectroscopic members matched to Walker et al. (2023) Hectochelle velocities; 786 positions in total.
Distance 75.8 kpc, axis ratio 0.75, Plummer scale 9.1′, stellar mass $4.7\times10^5\,M_\odot$.

**Result.** Decisive correct calls: 896/4,000 cores (22.4%) and 603/4,000 cusps (15.1%); false
calls 5.1% and 4.75%. An independent seed with 1,024 templates gives 22.8/17.7%; HST stars alone give
23.3/14.3%. Zero error on all 786 positions gives 61.2/56.2%; restricting cores to be shallow at the
median HST radius gives 54.2/59.9%. Neither reaches 80%.

## 3. GD-1 spur

**Design.** Bonaca et al. (2019) fitted perturbation models to the GD-1 gap and spur and published
radial-velocity predictions. We recovered the simulated particles of their examples A and B from the
vector markers of their published figures and fixed the spur and stream ridges from their public
tracks. From the 1,314 DESI DR2 candidates selected before any velocity cut (Jarvis et al. 2026), the
primary apertures (within 0.35° of either ridge, $-35.5^\circ \le \phi_1 \le -31^\circ$) hold 4 spur and 13 stream
stars. The likelihood fits a common intercept and gradient, a 4 km/s cold width and 20% broad
foreground, and compares A, B and a zero offset.

**Result.** The spur-minus-stream shift is **+0.63 km/s** (95% credible −5.65 to +7.65, flat prior
±30 km/s). Models A and B predict footprint means of +1.30 and −2.55 km/s; their likelihoods relative
to zero offset are 0.93 and 0.60. Under ideal conditions (pure membership, 4 km/s scatter) the power
to separate A from B at 5% false calls is 42% (simulated 42.4%); about three times the current
information would be needed for 80%, and about 24 times to separate A from zero. Restricting to
stars not targeted by earlier spectroscopy leaves 2 spur and 10 stream stars, on which A and B have
almost identical likelihoods (ratio 0.99).

## Conclusion

With current public astrometry, neither Sculptor nor Draco can decide cusp versus core once
inclination and anisotropy are marginalised. A related Sculptor design that pools Gaia DR3 and HST
(1,714 stars; not re-run for this note) passes only with uniform errors near 2 km/s per coordinate
(≈ 5 µas/yr); at 4 km/s one family falls just short of 80%. The DESI GD-1 spur
sample is too small to distinguish published encounter geometries. These are statements about what
the data can resolve under the stated models.

## References

- Bonaca, A. et al. 2019, ApJ 880, 38, doi:10.3847/1538-4357/ab2873, arXiv:1811.03631.
- Jarvis, E. et al. 2026, arXiv:2604.20958 (submitted to ApJ); data doi:10.5281/zenodo.19889980.
- Tolstoy, E. et al. 2023, A&A 675, A49, doi:10.1051/0004-6361/202245717.
- Vitral, E. et al. 2024, ApJ 970, 1, doi:10.3847/1538-4357/ad571c, arXiv:2407.07769; data doi:10.5281/zenodo.11111113 (Draco).
- Vitral, E. et al. 2026, ApJ 998, 206, doi:10.3847/1538-4357/ae1f8a, arXiv:2508.20711 (Sculptor).
- Walker, M. G. et al. 2023, ApJS 268, 19, doi:10.3847/1538-4365/acdd79.
