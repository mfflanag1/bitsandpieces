# Supplementary code: "When does the leximin core allocation pay every richer group its worth? A classification by group sizes for zero-normalized exact games"

MIT License (see `LICENSE`).

No proof in Sections 2–7 of the paper depends on these programs. They recompute, in exact
rational arithmetic, the lower envelopes, worths and leximin core allocations of the
families of Sections 6 and 7 on grids of small parameters, and the two five-player games of
Example A.5, whose exactness and leximin core allocations were obtained by computation, and
check that two five-player games of the paper have a large core.

## How to run

```sh
pip install -r requirements.txt     # z3-solver, scipy
sh run_checks.sh                    # all programs, logs in output/
```

Tested with Python 3.10.14, z3-solver 5.0.0, scipy 1.15.3 on macOS (arm64). Total runtime
about 6 minutes. `run_checks.sh` prints `exit 0` after each program and `overall: PASS`.
Each program can also be run alone from the package root with the command shown below.

## Programs

| Program (command) | What it checks | Paper | Runtime | Expected result |
|---|---|---|---|---|
| `python3 src/verify_unique_richest_family.py --max-players 12 --exact-lmin-through 7 --output output/unique_richest_family.json` | The parametric identities of the unique-richest family through 12 players; exact Lmin by staged LP through 7 players and Lmax through 6 | Proposition 6.1 | 78 s | JSON `"status": "dimension-free unique-richest obstruction family verified"` |
| `python3 src/verify_two_poorer_rich_family.py --max-poorer-block 5 --max-rich-block 10 --exact-replay-m2-h4 --output output/two_poorer_rich_family.json` | The identities for m ≤ 5, h ≤ 10, and a generic staged Lmin/Lmax replay of the smallest case (m, h) = (2, 4) | Proposition 6.2 | 30 s | `"status": "dimension-free internal-sacrifice family verified"` |
| `python3 src/verify_three_poorer_boundary_family.py --max-poorer-side 6 --max-richer-suffix 6 --exact-replay-through-players 6 --output output/three_poorer_boundary_family.json` | The identities for m, h ≤ 6, and a generic staged Lmin/Lmax replay of every case with at most 6 players | Proposition 6.3 | 61 s | `"status": "universal three-poorer boundary family verified"` |
| `python3 verifiers/part/families_closed.py` | The 18 games of Families A, B and mirrored B with at most nine players: exactness by exact LP, Lmin by staged exact optimization, strata, slack, the two tight blocks and the split | Propositions 7.5 and 7.6 | 10 s | `ALL CHECKS PASSED` (97 checks) |
| `python3 verifiers/cc/verify_monotonicity_example.py` | Both five-player games of Example A.5 are exact at all 30 proper coalitions; Lmin(v) = (121,121,121,146,151), Lmin(v') = (136,106,136,141,141); the slacks and W = {4,5} | Example A.5 | < 1 s | last line `VERDICT: counterexample GENUINE ...` (see note) |
| `python3 independent_check/check_manuscript_claims.py` | A separately written program (z3 exact LRA and `fractions` only; imports nothing from `src/` or `verifiers/`) that recomputes every displayed worth, leximin core allocation, slack and tight coalition of Sections 2, 6 and 7 for games with at most ten players, and indecomposability by exhaustive search for at most nine players; also Example A.5 | Sections 2, 6, 7; Example A.5 | 11 s | `FAILURES: 0` (279 checks) |
| `python3 independent_check/check_large_core.py` | Exact enumeration of the vertices of {y : y(S) ≥ v(S) for all S} and, at each vertex, an exact (z3) test for a core allocation below it, for the five-player games of Example 2.7 and of Proposition 6.1 with m = 4 | Introduction (large-core remark), Section 8 | 96 s | `OVERALL: PASS` (both games have a large core) |

Library modules: `src/tugame.py` (games as coalition tables, exact LP helpers), `src/exactlp.py`
(exact two-phase simplex in `fractions.Fraction`), `src/leximin.py` (staged leximin; it imports
`scipy.optimize.linprog` for a floating-point screening variant that the programs above do
not use for any verdict), `verifiers/part/lib23.py` (z3 helpers for `families_closed.py`).

Note on wording in program output. `verify_monotonicity_example.py` prints its verdict in the
terms of the working notes: "C-C left inclusion FALSE" means that the set W of members of the
bumped coalition that lose is not contained in H* (here W = {4,5} and H* = {5}); "right
holds" means H* ⊆ S; "repair holds" means W ⊆ Ĥ. Section 7 of the paper speaks of the
"exact partition property", which the code calls PART.

The output of the run made for this package (9 November 2026) is in `output/`.
`SHA256SUMS` lists the SHA-256 hash of every file; check with `shasum -a 256 -c SHA256SUMS`.
