# Supplementary code: "Core stability does not imply egalitarian stability: a sharp six-player counterexample"

MIT License (see `LICENSE`).

This package contains the Python program described in Section 6 ("Computational
verification") of the paper. It uses exact rational arithmetic (`fractions.Fraction`)
and only the Python standard library.

## How to run

From the package root:

```sh
python3 verification/run_checks.py
```

Requirements: Python 3.9 or later; no third-party packages (`requirements.txt` is empty
apart from a comment). No network access or solver is used. Runtime: about 6 seconds
on a 2024 Apple-silicon laptop.

The command first overwrites `verification/results/verification.json` with a `RUNNING`
record, then runs every check. On success it writes the full result to
`verification/results/verification.json` and a log to `verification/results/verification.log`,
prints the four lines below and exits with status 0. On any failed check it records
`FAIL` and exits nonzero.

Expected output:

```
ADDITIVE RAY CERTIFICATE PASSED (claim chambers 3; comparison cells 17+4+16; exact arithmetic).
stable_witness_1: 20349 bases; 102 outside-core vertices dominated.
stable_witness_2: 20349 bases; 102 outside-core vertices dominated.
PASS: claims, all ray parameters, both arrangements, and six rejected negative controls.
```

The output of the run made for this package is in `output/run_checks.stdout.txt`
(with timing in `output/run_checks.time.txt`) and in `verification/results/`.
`verify_stability.py` can also be run on its own (`python3 verification/verify_stability.py`).

## Files and what they verify

| File | What it checks | Statement in the paper |
|---|---|---|
| `verification/supplement_data.json` | Input: the complete 63-coalition table of the six-player game v (`stable_witness_1`), its two core points A and B, the stored claims, and a relabelled additive translate of v (`stable_witness_2`) used as a second test case | Game (1), Section 4 |
| `verification/verify_claims.py` | The table equals the minimum over the two generator points; A and B are core points and every worth is attained at one of them (exactness); v is monotone and superadditive; the egalitarian procedure of Section 2.2 gives the round-1 maxima, admissible collections, claims (3/2, 1/2, 1, 1/2, 3/2, 3/2) with sum 13/2 > v(N) = 6. Controls: Examples 2 and 3 of Dietzenbacher (2021) and Example 5 of Mauri Masdeu (2017); point evaluations on the additive ray, including t = 0 (the game w) | Coalition worths, Table 1, the claims (3), the claims of w, Section 2.3 |
| `verification/verify_additive_ray.py` | Splits t >= 0 into 17 + 4 + 16 = 37 cells at every crossing of two affine candidate shares, certifies each cell by endpoint and slope checks, evaluates the procedure at every cell endpoint, and checks the three excess formulas t, 1 - t/2, 1/2 | Proposition 3 (the proof relies on this computation) |
| `verification/verify_stability.py` | The core of v is the segment [A, B]; enumerates all 20,349 bases of 21 hyperplanes in the efficiency plane, finds the 104 imputation vertices, and constructs a dominating core point for each of the 102 outside the core. Repeated for the translate | Stability of the core of v (Section 6; the proof of Theorem 1 does not use this) |
| `verification/data.py` | Strict JSON loading (duplicate keys rejected), coalition parsing, and a `require` guard that stays active under `python -O` | — |
| `verification/run_checks.py` | Entry point: runs the three modules, six negative controls (missing coalition, duplicate key, duplicate coalition, wrong stored claim, guard under `-O`, arrangement parser), and writes the results with SHA-256 hashes of the inputs | — |

Propositions 1 and 2, Theorem 1 and Corollaries 1 and 2 are proved in the text. The lower
bound of six players in Corollary 1 rests on cited theorems, not on this program.

`SHA256SUMS` lists the SHA-256 hash of every file in the package; check it with
`shasum -a 256 -c SHA256SUMS`.
