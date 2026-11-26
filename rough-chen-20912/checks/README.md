# Numerical checks

These scripts certify the numerical constants of Section 6 of `../paper/rough_chen_20912.pdf`. They were written independently of an earlier, unpublished project certificate; the words "archive" and "archived" in their comments refer to that certificate (the archived constants are h3 = 0.007561690123 and H2 = 0.019442025575). "VERIFY.md" in `model_float.py` refers to an internal working note that is not shipped; the formulas it mentions are those of the paper.

Requirements: see `requirements.txt` (Python 3.10, python-flint 0.9.0, numpy 2.2.6, mpmath 1.3.0). Run every command from this folder.

| Script | What it computes | Rigour |
|---|---|---|
| `margins.py` | Exact-rational checks of the level arithmetic: Maynard slacks (A6, A7), the Fourier-Motzkin equivalence (A8), the maximisation over groups (A9, A10), the double-sieve switch point, rank-3/4 geometry, sieve parameters of (U3) | Exact (`fractions`, standard library only) |
| `rigorous_final.py g [--h3 --H2 --n NV NA NB --bins --median]` | Directed enclosure of R - 4M + G3 + G4 + S3 + S4 - D (the constant in (5.6)) | Arb (`acb.integral`) for the one-dimensional terms; IEEE-double monotone cell bounds with safety factor 1 +/- 1e-9 for G4, S4 |
| `rigorous_recursion.py [--M --n --group --spread --archived-seeds --omega-const --no-p3]` | Directed lower bounds for the shell constants H(s), h(s) from the four rules (transfer, monotonicity, seed) | Arb for the one-dimensional parts; IEEE-double cube sums with factor 1 - 1e-9 |
| `recursion_float.py`, `recursion_float_run.py M` | Float model of the recursion; writes `recursion_float_M100.json`, which `rigorous_recursion.py` reads only to choose which valid seed pairs to use | Not rigorous (seed selection only) |
| `model_float.py g` | Float model of every term of (5.6), for comparison | Not rigorous |
| `median_band.py g` | An extra estimate on a median band, used only for the separate exponent 0.20913 (not claimed here) | Arb |

`--no-p3` switches off an optional "one-strip" term in the seed inequality. That term is **not** part of Lemma 3.1 of the paper, so the run that matches the paper is the one with `--no-p3`.

Recorded outputs (from the staging replay, see `../VERIFICATION.md`) are in `out/`, and the JSON arrays `recursion_rig_*.json` (integer lower bounds in units of 1e-15) are written by `rigorous_recursion.py`.
