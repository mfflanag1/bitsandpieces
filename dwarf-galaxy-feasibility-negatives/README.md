# Dwarf-galaxy feasibility negatives: Sculptor, Draco, GD-1

**Status.** These are CHECKED-NUMERICALLY simulation results. Each one is a feasibility forecast or an underpowered test with the decisive data withheld, and each failed its own pre-specified criterion. None of them measures a halo's inner slope or the nature of the GD-1 perturber. None has been refereed. The only review so far is by AI models, which is not expert review.

*Prepared with AI assistance (Anthropic Claude: Claude Opus 5.5; OpenAI Codex: gpt-6.2-astra) under the author's direction; not independently refereed.* Author: Maxwell Flanagan.

**Reproduction.** Every saved result that could be re-run was re-run on 26 Nov 2026 from copies, and all reproduced exactly; no errors were found. One Draco sensitivity row, the "ten-neighbour local median" row, has no saved output and no flag in the shipped code. It is left out of the note.

## The results

| Test | Criterion | Result |
|---|---|---|
| Sculptor: core vs cusp from 119 HST proper motions | ≥ 80% decisive correct calls for each family, with false calls calibrated to 5% | **8.55% (core), 8.70% (cusp)**; 12–14% even with perfect astrometry |
| Draco: core vs cusp from 364 HST + 422 Gaia DR3 proper motions | same | **22.4% (core), 15.1% (cusp)** |
| GD-1: spur-minus-stream radial-velocity shift (DESI DR2) | separate published encounter models A (+1.30 km/s) and B (−2.55 km/s) | **+0.63 km/s**, 95% interval −5.65 to +7.65, from 4 spur and 13 control stars; power to separate A from B is 42% |

The Sculptor negative largely restates the inclination degeneracy that Vitral et al. (arXiv:2508.20711) report themselves. Their 99.8% exclusion of a cusp is quoted at a fiducial inclination of 57.1°, whereas our forecast integrates over inclination. `note.md` and `note.pdf` give the full account, about 1,000 words.

## How blind these are (read before citing)

- **No external pre-registration.** Each protocol (`analysis/*/protocol.md`) is a local file. The same AI-assisted workflow wrote it before running the fits. Nothing was registered externally, and nothing carries an independent timestamp. Describe these as *internally pre-specified, outcome-withheld* tests, not as formally pre-registered ones.
- **Sculptor and Draco.** The measured proper-motion values were never parsed. `select_hst.py` reads fixed byte ranges, and I checked those ranges against the journal table's byte description: RA, Dec, the two proper-motion errors and the ID. `prepare.py` reads columns 1, 2, 4, 6 and 9 of `DRACO_STARS.dat`, which I checked against the file header. Both scripts regenerate the shipped design hashes exactly from the public files. The files that contain the motions were downloaded, though, and the published conclusions were known.
- **GD-1.** `pre-score.sha256` hashes the protocol, design, particle templates, scoring code and power file, and every hash still verifies. That hash file was written about 10 s before scoring, in the same session. The DESI velocities and the Jarvis et al. analysis are public.

## What was re-run on 26 Nov 2026

All runs used scratch copies and Python 3.10 with NumPy 2.2.6 and SciPy 1.15.3. The GD-1 runs also used astropy 6.1.7.

| Check | Outcome |
|---|---|
| Sculptor primary `fit.py` → `simulate.py` | `primary.json` identical (8.55% / 8.70%). About 20 s. |
| Sculptor `check.py` | `checks.json` identical. |
| Sculptor variants: perfect astrometry, 15-neighbour medians, resolved core, combined spectroscopy, disjoint spectroscopy, 12 kpc prior, fine grid with new seed | All 7 JSONs identical. |
| Draco `run.py --build` and `checks.py` | `primary.json` (22.4% / 15.1%) and `checks.json` identical. |
| Draco variants: HST-only, zero error, HST-only zero error, resolved core, repeat seed, repeat zero error | All 6 JSONs identical. |
| GD-1 `evaluate.py` and `check.py`, using the DESI Zenodo ZIP (SHA-256 `944efb59…729e`, matches) | `scores.json`, `power.json` and `checks.json` identical. |
| GD-1 `models.py`, using Bonaca's two figure PDFs | `particles.csv` identical (SHA-256 matches `pre-score.sha256`). |
| Sculptor `select_hst.py` on the journal Table 3; Draco HST projection from Zenodo | Both design files identical to the hashes below. |

**Not re-run:**
- the Sculptor + Gaia "wide" design study, cited once in the note;
- the line-of-sight training projections, which need VizieR and Gaia archive exports;
- the GD-1 `design.csv` rebuild, which needs a NOIRLab DESI DR1 TAP query.

## Reproduce

1. **Get the inputs.** Download them (see the next section) and rebuild the projections:

   ```sh
   cd analysis/sculptor && mkdir -p data
   python select_hst.py apjae1f8at3_mrt.txt        # -> data/hst-design.csv
   python select_los.py tolstoy_tableE1.tsv        # -> data/los.csv (VizieR J/A+A/675/A49, all columns, TSV)
   cd ../draco
   python prepare.py DRACO_STARS.dat DRACO_LOS.dat hectocat.tsv gaia.csv
   cd ../gd1
   python models.py param_search.pdf kinematic_predictions.pdf particles.csv
   python footprint.py desi.zip catalog.fits TdB_GD1_bestfit_sample TdB_GD1_bestfit_sample_tightPM dr1parent.csv spur_track.npz polytrack.npy
   shasum -a 256 -c pre-score.sha256
   ```

2. **Run the analyses.** Work from `analysis/` and set `OPENBLAS_NUM_THREADS=1` first. Then:

   ```sh
   python sculptor/fit.py fit.npz && python sculptor/simulate.py fit.npz primary.json
   python draco/run.py dfit.npz dprimary.json --build
   python gd1/evaluate.py desi.zip && python gd1/check.py desi.zip
   ```

   Each takes under a minute on a laptop. The variant flags are listed in each JSON and in the note.

## Data: fetched, not shipped

No third-party data or digitised figure values are included. Below are the sources, and the SHA-256 that each rebuilt input must match.

| Input | Source | Licence (as checked) | Expected SHA-256 |
|---|---|---|---|
| Sculptor HST Table 3 (positions and errors only) | [ApJ 998, 206 MRT](https://content.cld.iop.org/journals/0004-637X/998/2/206/revision1/apjae1f8at3_mrt.txt) | journal | raw `e76551a9…b10c6`; projection `cdeaa0d7…9386` |
| Sculptor line-of-sight members | Tolstoy et al. 2023, VizieR J/A+A/675/A49 (doi:10.26093/cds/vizier.36750049) | per CDS ReadMe | projection `f7183846…cb75d6d` |
| Sculptor combined spectroscopy (sensitivity run only) | [ApJ 998, 206 Table 4 MRT](https://content.cld.iop.org/journals/0004-637X/998/2/206/revision1/apjae1f8at4_mrt.txt) | journal | `36b7666f…2f6557` |
| Draco HST stars and member IDs | doi:10.5281/zenodo.11111113 | CC0 | `DRACO_STARS.dat` `b92a4a10…bb97`; projection `hst.csv` `9c0f37ab…edd0` |
| Draco line-of-sight velocities | Walker et al. 2023, VizieR J/ApJS/268/19 `hectocat`, within 120′ of (260.0684, 57.9185) | per CDS ReadMe | projection `los.csv` `ffb8990e…6fb7` |
| Draco Gaia DR3 errors | Gaia archive: `source_id, pmra_error, pmdec_error, pmra_pmdec_corr` within 1.2° of the same centre | ESA Gaia terms | (inside `los.csv`) |
| GD-1 DESI DR2 candidates | doi:10.5281/zenodo.19889980 | CC BY 4.0 | `944efb59…729e` |
| GD-1 model particles, ridge tracks, earlier spectroscopy | github.com/abonaca/gd1_spur (MIT) and abonaca/spur_rv | see repos | all in `analysis/gd1/sources.json` |
| GD-1 photometric members | github.com/tdboer/GD1_members | not checked | in `sources.json` |

## Files

- `note.md` and `note.pdf`: the combined short note.
- `analysis/sculptor/`: `jeans.py` (axisymmetric Jeans solver), `fit.py`, `simulate.py`, `check.py`, the selection scripts, `protocol.md` and 9 result JSONs. `wide/forecast.py` is needed by Draco only.
- `analysis/draco/`: `run.py`, `checks.py`, `prepare.py`, `protocol.md` and 8 result JSONs.
- `analysis/gd1/`: `evaluate.py`, `check.py`, `footprint.py`, `models.py`, `protocol.md`, `pre-score.sha256`, `sources.json`, `scores.json`, `power.json` and `checks.json`.
- `LICENSE` (MIT, code) and `LICENSE-TEXT` (text and derived results).

## Not done, and why

- **No human dynamicist has reviewed the Jeans models.** They assume a spherical Dehnen halo, constant anisotropy, Gaussian projected velocities and independent star errors. Vitral et al. use different model families.
- **The Draco ten-neighbour sensitivity row is dropped.** It has no saved output and no code path in the shipped scripts.
- **The other astro desk results are excluded.** The Sculptor outer-spectra test is excluded because it was retrospective and its shell was chosen after seeing the data. The GD-1 Sagittarius, distance and transverse sub-studies are not part of this item.

## For Max to decide

1. **Wording.** Is "internally pre-specified, outcome-withheld" acceptable? It is the honest label. "Pre-registered" would overstate it.
2. **Shipping the small projections.** Which input projections, if any, should ship? Draco HST is CC0, DESI is CC BY 4.0 and Bonaca's repo is MIT, so those three could. The Tolstoy, Walker and Gaia projections need a licence check.
3. **Note or README line.** Should this stay a standalone note, or become a short paragraph in a broader README? On its own it is minor.
