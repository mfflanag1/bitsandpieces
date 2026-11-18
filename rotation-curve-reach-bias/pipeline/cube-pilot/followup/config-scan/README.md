# Where does 3DBarolo's inner-speed deficit come from? (26 Nov 2026)

Status: CHECKED-NUMERICALLY, one galaxy template, one rotation curve shape. The fits were run on 26 Nov 2026 with the official 3DBarolo 1.8 macOS ARM binary (provenance below). The reading of the code's ring model, where stated, is a model review of the source, not an expert review.

## Setup

- `scan.py` rebuilds the archived inputs. These are the circular 45% (and 55%) DDO 168 injection from `injection/model.py`, the GALMOD axisymmetric control from `forward-control/control.py`, and the archived noise rule `RMS_JY * noise_sample(obs, default_rng(71000+seed))`, where seed −1 is noiseless. It then changes one 3DFIT setting at a time.
- The baseline parameters are copied from `spectral_check.run`: NORM LOCAL, WFUNC 2, FTYPE 2, MASK SEARCH, FREE VROT VDISP, Z0 0, LINEAR 0.3, TWOSTAGE false, fixed published geometry, and rings 15″ wide in cube coordinates (half the 30″ beam).
- **Reproduction check.** The baseline refits match the archived per-ring speeds and dispersions exactly, for all 129 seeds and all four archived conditions: injection and GALMOD, 45% and 55% (4 × 1,032 rings, maximum difference 0). The regenerated GALMOD parameter and ring files are byte-identical to the originals.
- `score.py` gives the inner speed at 82.5″ and the outer speed at 165″ (native sky) by linear interpolation of the ring speeds; on the baseline grid this is exactly the archived rule.
  - On a coarser grid, even exact ring speeds give a different rise. This "grid rise" is 46.4% (45% input) and 52.7% (55% input) for beam-wide rings.

## Result 1: no setting removes the DDO 168 deficit

Each row changes one setting, except "combo". The true input is a 45% rise and a true inner speed of 35.31 km/s. Counts are fits with S > 0.5 out of 128 noise draws.

| Setting | GALMOD inner error (km/s) | GALMOD median rise, S > 0.5 | DDO 168 inner error (km/s) | DDO 168 median rise, S > 0.5 |
|---|---:|---|---:|---|
| baseline (archived) | −2.73 | 56.4%, 127 | −8.20 | 82.7%, 128 |
| NORM AZIM | −3.08 | 56.8%, 128 | −9.35 | 92.6%, 128 |
| WFUNC 0 (uniform) | −4.30 | 64.3%, 128 | −10.86 | 99.8%, 128 |
| MASK NONE | −2.47 | 55.7%, 125 | −7.46 | 77.2%, 127 |
| VDISP fixed at the truth | −2.16 | 54.8%, 128 | −7.23 | 67.4%, 128 |
| rings beam/4 wide | −2.14 | 54.2%, 118 | −7.67 | 79.5%, 128 |
| **rings one beam wide** | **−1.10** | **48.6%, 42** | −7.32 | 74.5%, 128 |
| combo: beam-wide rings + true VDISP + MASK NONE | +0.03 | 44.4%, 7 | −5.59 | 66.5%, 127 |

**Screened on seeds 0–15 only** (`results/summary16.csv`). None of these moved the DDO 168 deficit by more than 1 km/s in the helpful direction:
- WFUNC 1, FTYPE 1, FTYPE 4, LINEAR 0 and 0.85, Z0 = 5″;
- REVERSE true, free INC and PA, a fit started at the true curve, and a centre shifted by 0.5 px;
- TWOSTAGE true, which gives output identical to the baseline when the geometry is fixed.

NORM NONE fails outright: the inner error is −28 km/s on GALMOD and −24 km/s on DDO 168.

## Result 2: what causes the deficit

Same baseline settings, 128 draws. The "analytic" cubes use the injection's own generator with only the brightness map changed, rescaled to the same total flux.

| Input brightness | Noiseless inner error (km/s) | Median inner error (km/s) | Median rise, S > 0.5 |
|---|---:|---:|---|
| GALMOD axisymmetric disk (archived control) | −2.92 | −2.73 | 56.4%, 127 |
| Analytic, published Σ(R) profile (axisymmetric) | −3.23 | −2.90 | 57.5%, 128 |
| Analytic, azimuthal average of DDO 168's map | −3.35 | −3.10 | 58.3%, 128 |
| **DDO 168's map (archived injection)** | −7.67 | −8.20 | 82.7%, 128 |
| DDO 168's map rotated 180° in the disk plane | −7.93 | −8.06 | 81.4%, 128 |
| **DDO 168's map rotated 90° in the disk plane** | −0.51 | +0.11 | 46.8%, 5 |

The deficit has two parts.

**Part 1: about 3 km/s from the ring-by-ring fit itself, on any axisymmetric disk.**
- GALMOD and our generator agree to within 0.3 km/s, so the injection generator is not at fault.
- The deficit falls with beam size. In noiseless GALMOD cubes built and fitted at the same beam (`galmod_beam.py`) it is −2.92, −2.34, −1.66 and −1.10 km/s at 30″, 20″, 15″ and 10″.
- Beam-wide rings cut it to about −1 km/s.
- Interpretation (model review of `src/Tasks/galfit.cpp`, `fit_straight`): each ring is modelled as a lone annulus of constant speed and density. It is compared only over its own projected pixels, and smeared light from neighbouring rings is not modelled.
- This part is **not fully isolated.** Rings beam/4 wide do better than rings beam/2 wide, which a pure neighbour-contamination picture would not predict.

**Part 2: about 5 km/s from DDO 168's bisymmetric brightness.**
- Deprojected with the published 62° inclination and PA profile, the map has an m = 2 amplitude of 0.40 of the mean between 45″ and 135″. Its phase lies 83° from the kinematic major axis, so the map is elongated along the minor axis (`results/m2_brightness_modes.txt`).
- Rotating the map by 90° removes the deficit; rotating it by 180° leaves it unchanged. Result 3 scans all 16 angles in 22.5° steps.
- 3DBarolo's rings assume azimuthally uniform density. NORM LOCAL rescales each spaxel's total flux, but not how the beam weights bright gas near the minor axis, which sits near systemic velocity.
- This part is a limit of the method on this input, not a wrong setting.
- Not settled here: whether the real gas disk is this elongated, or whether the 62° kinematic inclination is too high for the gas map.

## Result 3: orientation scan (16 angles, 128 draws each)

`orientation.py` rotates DDO 168's map in the disk plane every 22.5° from 0° to 337.5° (`rotated_brightness` in `scan.py`), rebuilds each cube with the injection's generator at the archived total flux, and fits it with the archived settings and noise seeds (−1, 0–127). It ran both ring grids (baseline half-beam and beam-wide) for true 45% and 55% rises: 8,256 fits, about 18 minutes on 12 workers.

Checks: the 0° cube reproduces the archived DDO 168 injection fits exactly (1,032 rings, maximum difference 0). The 90° and 180° cubes reproduce `decomp128.csv` exactly for both grids.

Mean inner-speed error at 82.5″ (km/s) and S > 0.5 count out of 128, true 45% rise. The m = 2 phase is that of the rotated map, in degrees from the receding major axis (±90 = minor axis).

| Rotation | m = 2 phase | Baseline error | Baseline S > 0.5 | Beam-wide rings error | Beam-wide S > 0.5 |
|---:|---:|---:|---:|---:|---:|
| 0° | −83 | −8.17 | 128 | −7.36 | 128 |
| 22.5° | 75 | −8.77 | 128 | −8.52 | 128 |
| 45° | 54 | −5.21 | 127 | −4.62 | 117 |
| 67.5° | 35 | −1.76 | 9 | −0.23 | 0 |
| 90° | 14 | +0.04 | 5 | +1.88 | 0 |
| 112.5° | −7 | +0.29 | 22 | +2.39 | 0 |
| 135° | −32 | −1.15 | 53 | +0.88 | 0 |
| 157.5° | −58 | −4.34 | 128 | −2.59 | 60 |
| 180° | −83 | −8.05 | 128 | −7.39 | 128 |
| 202.5° | 75 | −8.67 | 128 | −8.54 | 128 |
| 225° | 54 | −5.16 | 128 | −4.64 | 112 |
| 247.5° | 35 | −1.73 | 15 | −0.23 | 0 |
| 270° | 14 | +0.10 | 3 | +1.85 | 0 |
| 292.5° | −8 | +0.31 | 22 | +2.34 | 0 |
| 315° | −32 | −1.16 | 51 | +0.89 | 0 |
| 337.5° | −58 | −4.35 | 128 | −2.54 | 58 |
| all 16 | | mean −3.61 | 1,203/2,048 (59%) | mean −2.28 | 859/2,048 (42%) |

Least-squares fit over the 16 angles (`orientation_summary.py`, mean error in km/s):

| Rise, rings | Fit | rms residual |
|---|---|---:|
| 45%, baseline | −3.61 + 0.04 cos(θ − 212°) + 4.63 cos 2(θ − 104°) | 0.52 |
| 45%, beam-wide | −2.28 + 0.02 cos(θ − 37°) + 5.47 cos 2(θ − 106°) | 0.68 |
| 55%, baseline | −3.37 + 0.02 cos(θ − 209°) + 4.62 cos 2(θ − 104°) | 0.57 |
| 55%, beam-wide | −2.03 + 0.03 cos(θ − 112°) + 5.49 cos 2(θ − 106°) | 0.74 |

Reading:
- The dependence is two-fold: errors at θ and θ + 180° agree within 0.12 km/s, and the one-fold term is below 0.05 km/s. The m = 1 lopsidedness (amplitude 0.08–0.09) has no measurable effect here.
- The deficit is largest (−8.8 km/s) when the m = 2 elongation sits close to the minor axis. It vanishes or turns slightly positive (+0.3 km/s baseline, +2.4 km/s beam-wide) when the elongation is near the major axis. The fitted extremes (most negative at θ = 14°/194°, least at 104°/284°) lie within about 3° of the rotations that put the m = 2 axis on the minor axis (θ ≈ 11°/191°) and on the major axis (θ ≈ 101°/281°). Those alignment angles come from the measured phases (phase + rotation = −79° on average, range −75° to −83°); they are the dashed and dotted lines in `orientation.png`.
- The 16-angle mean (−3.6 km/s) is close to the azimuthally averaged map (−3.1 km/s median, Result 2).
- True 55% rise (S > 0.5 is the correct call): baseline 1,981/2,048 correct, 105–128 per angle; beam-wide rings 960/2,048, from 128 down to 0 per angle, because at favourable angles they overestimate the inner speed by 2–2.6 km/s.
- The m = 2 amplitude of the rotated maps varies from 0.36 to 0.47 with angle (0.40 unrotated). The resampling of the sky grid probably contributes; this was not isolated.

Files: `results/orient128.csv.gz` (per-ring fits, 8,256 fits), `results/orient_modes.csv` (m = 1, 2 modes of each rotated map), `results/orientation_summary.csv` (per-angle table, all four rise/grid cases), `results/orientation.png` (drawn by `plot_orientation.py`).

## Known-answer tests under beam-wide rings (128 draws)

| Cube | Baseline: median rise, S > 0.5 | Beam-wide rings: median rise, S > 0.5 | Grid rise from exact speeds |
|---|---|---|---:|
| DDO 168, true 45% | 82.7%, 128/128 | 74.5%, 128/128 | 46.4% |
| DDO 168, true 55% | 86.2%, 128/128 | 79.8%, 128/128 | 52.7% |
| GALMOD, true 45% | 56.4%, 127/128 | 48.6%, 42/128 | 46.4% |
| GALMOD, true 55% | 62.6%, 128/128 | 52.9%, 104/128 | 52.7% |

The centroid counts (96/128 and 110/128) do not involve 3DBarolo and were not re-run.

## Reproduce

These steps need the fetched DDO 168 cube and reference tables (`../../../fetch_inputs.sh --cubes`), the pinned Python environment, and the binary. Each scan runs in about 1–10 minutes on 12 cores.

```sh
python scan.py --barolo BBarolo --seeds -1 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 --out results/scan16.csv
python scan.py --barolo BBarolo --configs base rings_beam vdisp_fixed --cubes ana_axi ana_azavg --out results/gen16.csv
python scan.py --barolo BBarolo --configs base rings_beam --cubes ana_rot0 ana_rot90 ana_rot180 --out results/rot16.csv
python scan.py --barolo BBarolo --configs centre_shift combo --out results/extra16.csv
python scan.py --barolo BBarolo --configs base rings_beam rings_q wfunc0 norm_azim vdisp_fixed mask_none combo --seeds $(seq -1 127) --out results/scan128.csv
python scan.py --barolo BBarolo --configs base rings_beam --cubes ana_axi ana_azavg ana_rot90 ana_rot180 galmod55 inj55 --seeds $(seq -1 127) --out results/decomp128.csv
python galmod_beam.py --barolo BBarolo > results/galmod_beam.csv
python m2.py > results/m2_brightness_modes.txt
python score.py results/scan128.csv results/decomp128.csv > results/summary128.csv   # needs only shipped files
python orientation.py --barolo BBarolo --configs base rings_beam --rises 45 55 --seeds $(seq -1 127) \
    --out results/orient128.csv --modes results/orient_modes.csv          # ~18 min on 12 cores
gzip -n9 results/orient128.csv
python orientation_summary.py results/orient128.csv.gz results/orient_modes.csv > results/orientation_summary.csv
python plot_orientation.py                                                  # needs only shipped files
```

`scan.py` calls `forward-control/control.py`, which rewrites that folder's `input45*`/`input55*` GALMOD files. In the 26 Nov run they came out byte-identical to the originals.

## 3DBarolo provenance

- Release tag `1.8` of github.com/editeodoro/Bbarolo (commit `901d5e4e65d855be235098fb3f005a744d5c4763`).
- `BBarolo_MacOS_ARM.zip` from https://github.com/editeodoro/Bbarolo/releases/download/1.8/BBarolo_MacOS_ARM.zip.
  - Its SHA-256 is `2a8ee4960ce4728e4d190d4bee90e2cf89faf92a8b696faa2c375c79d54ea3d8`, equal to GitHub's listed digest.
  - The executable inside has SHA-256 `d10c21ba51515993deebcbb850316a0f2e4b5d12ffbf52cdf47083e8defc01c7`, the same binary recorded in `injection/run-metadata.json`.
- Source tarball https://github.com/editeodoro/Bbarolo/archive/refs/tags/1.8.tar.gz, SHA-256 `6187a0f9a79d8f38ed15b7f79f90209972933096f07c795c70012cbe34cb6d42`. It was used to read the code.
  - **Building it failed:** `./configure` stops at "Could not find the CFITSIO library". cfitsio, fftw3 and wcslib are not installed, and nothing was installed.
- No 3DBarolo source or binary is included here; it carries its own licence.
