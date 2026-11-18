---
title: "Radial reach and resolution bias the 'strongly rising' classification of dwarf-galaxy rotation curves"
author: Maxwell Flanagan
date: 26 November 2026 (draft, not refereed)
---

*Prepared with AI assistance (Anthropic Claude: Opus 5.5; OpenAI Codex: gpt-6.2-astra) under the author's direction; not independently refereed.*

## 1. Question

H I surveys compare outer rotation-curve shapes through S = V(R)/V(R/2) − 1 at the last measured
radius R, and call a curve *strongly rising* when S > 0.5 (Haubner et al. 2026, Fig. 6). R is set by
observing depth, and V(R/2) is the speed most affected by beam smearing. We ask how much each moves
S, and the S > 0.5 call, when the galaxy is held fixed.

## 2. Shortening published curves

For each galaxy we recompute S at the published endpoint and at the last radius at or inside 75% of
it (paired within galaxy; 95% galaxy-bootstrap intervals). In 41 SPARC disks (Lelli et al. 2016;
quality 1–2, inclination 35–80°, peak speed 40–100 km/s, at least eight radii), shortening raises
the median S by **+12.15 points** (6.88–15.57); 35 of 41 gain, and the count with S > 0.5 goes from
4 to 7. Removing every other interior point at fixed extent changes S by only +0.11 points
(0.00–0.50), so the effect is reach, not sampling. In 37 Apertif disks (Haubner et al. 2026; standard
non-interacting fits, the same inclination and speed cuts, at least five rings) shortening raises the
pressure-corrected S by **+5.93 points** (1.51–11.15); the S > 0.5 count goes from 3 to 2. These measure the
sensitivity of one statistic within the same objects, not how much of any difference between
surveys is due to reach.

## 3. A known-answer test at Apertif-like resolution

We used the measured H I brightness map of DDO 168 (LITTLE THINGS; Hunter et al. 2012) as the
emissivity of a thin disk with the published geometry (inclination 62°; Iorio et al. 2017), injected
circular rotation curves rising by a known 45% or 55% from 82.5″ to 165″, and observed it at a 30″
apparent beam (about 7.5 beams across the disk), with 7.7 km/s channels and Apertif-like noise, in
128 noise draws. Two fits used the fixed true geometry: an intensity-weighted centroid fit that
models beam mixing between rings, and 3DBarolo 1.8 (Di Teodoro & Fraternali 2015; rings half a beam
wide, free rotation and dispersion).

A true 45% rise is called strongly rising in **96/128** centroid fits (median 56.7%) and **128/128**
3DBarolo fits (median 82.7%; Fig. 1b); for a true 55% rise the counts are 110/128 and 128/128. The
3DBarolo error is in the denominator: at 82.5″ it returns 27.1 km/s against a true 35.3 km/s. The
deficit is there without noise and when the fit starts at the true curve. It shrinks with resolution
(8.2, 4.7 and 3.0 km/s at 30″, 20″ and 15″) but the 45% rise is still called strongly rising in
128/128 draws at each beam. On cubes made by 3DBarolo's own axisymmetric GALMOD model, the same fit
gives a median 56.4% and 127/128 false calls.

No 3DBarolo setting removes the deficit on the DDO 168 cube (17 one-at-a-time changes and a
combination; the best leaves 5.6 km/s). It has two parts. About 3 km/s appears on any axisymmetric
disk; rings one beam wide reduce it to about 1 km/s. The rest comes from the map's bisymmetric
structure: deprojected, its m = 2 amplitude is 0.40 of the mean (45–135″), elongated 83° from the
kinematic major axis, close to the minor axis.

**Orientation.** We rotated the map in the disk plane in 22.5° steps, with the same noise draws
and settings (Fig. 1c). The mean inner error follows a two-fold pattern,
−3.6 + 4.6 cos 2(θ − 104°) km/s (rms residual 0.5 km/s; the one-fold term is 0.04 km/s). It runs
from −8.8 km/s when the m = 2 elongation lies near the minor axis to +0.3 km/s near the major
axis. A true 45% rise is called strongly rising in 127–128 of 128 draws at 8 of 16 orientations and
in 3–53 at the other 8: 1,203 of 2,048 fits (59%) over all 16. Beam-wide rings raise the curve (mean
−2.3 km/s) but keep the pattern: 859/2,048 (42%), from 128 to 0 per orientation. A true 55% rise
gives the same pattern.

The 3DBarolo false-call rate therefore depends on how this map's bisymmetric structure lies
relative to its kinematic axes; it is not a general rate. A correction calibrated on DDO 154 and
DDO 168 **failed** a blind transfer to three other LITTLE THINGS dwarfs (mean absolute error 0.83 → 3.00 km/s), so we
propose none.

## 4. Relation to earlier work

Beam smearing that flattens inner H I rises is long established; once it is modelled, late-type
dwarfs have outer slopes like spirals (Swaters et al. 2009). 3DBarolo recovers noise-free
exponential-disk mocks to a few per cent at 2–4 resolution elements (Di Teodoro & Fraternali 2015).
Our cases differ in a measured clumpy map, survey noise and half-beam rings. Dutton et al. (2019)
related a similar slope to galaxy size with one endpoint per galaxy. New here are the paired depth
contrast and a threshold-classification known-answer test.

## 5. Limitations and conclusion

The injections use one galaxy's map and one radial shape. We did not test whether DDO 168's
minor-axis elongation is intrinsic or reflects a kinematic inclination too high for the gas, nor
whether the centroid error depends on orientation. Counts are error rates for this case, not
abundances; survey intervals ignore correlated ring errors.

Reach alone moves the median outer rise by 6–12 points in matched samples. At an Apertif-like beam,
a true 45% rise in a real dwarf gas map is called strongly rising in three-quarters of centroid fits
and in every 3DBarolo fit at the map's actual orientation. Rotating the same map changes the
3DBarolo count from 128/128 to as few as 3/128. Counts of strongly rising curves at this resolution should be
accompanied by depth-matched comparisons and injection tests.

## References

- Di Teodoro, E. M. & Fraternali, F. 2015, MNRAS 451, 3021, doi:10.1093/mnras/stv1213.
- Dutton, A. A. et al. 2019, MNRAS (NIHAO XVII), doi:10.1093/mnras/sty3064.
- Haubner, K. et al. 2026, A&A 714, A250, doi:10.1051/0004-6361/202661305.
- Hunter, D. A. et al. 2012, AJ 144, 134, doi:10.1088/0004-6256/144/5/134.
- Iorio, G. et al. 2017, MNRAS (LITTLE THINGS in 3D), doi:10.1093/mnras/stw3285.
- Lelli, F., McGaugh, S. S. & Schombert, J. M. 2016, AJ 152, 157, doi:10.3847/0004-6256/152/6/157.
- Swaters, R. A. et al. 2009, A&A 493, 871, doi:10.1051/0004-6361:200810516.

![(a) Paired change in the outer rise S when each published curve is shortened to its last radius at or inside 75% of its extent (SPARC, Apertif), and when SPARC curves are thinned at fixed extent. (b) Recovered rise for a true 45% rise injected into DDO 168's map (centroid fit and 3DBarolo) and into 3DBarolo's own GALMOD disk; 128 noise draws, 30″ beam. (c) Mean 3DBarolo inner-speed error at 82.5″ for the same injection with DDO 168's map rotated in the disk plane; numbers are S > 0.5 counts out of 128. Vertical lines mark where the map's m = 2 elongation lies on the kinematic minor (dashed) or major (dotted) axis.](figure.png){width=100%}
