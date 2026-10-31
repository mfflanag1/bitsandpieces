# Supplementary code: "The distance between the leximin and leximax core allocations"

Supplementary material for the paper.
MIT License (see `LICENSE`).

The proofs in Sections 2–5 and 7 of the paper do not depend on these programs. Theorem 20 (the
upper bounds s_5 ≤ 1/2 and s_6 ≤ 2/3) is computer-assisted: its finite parts are the
systems of Appendix A.1 (six players) and A.2 (five players), decided here.

## How to run

```sh
pip install -r requirements.txt            # z3-solver
export CVC5=/path/to/cvc5                   # cvc5 1.3.3
export ETHOS=/path/to/ethos                 # Ethos 0.2.3
export CPC_SIGNATURES=/path/to/cvc5-1.3.3-source/proofs/eo/cpc
sh run_checks.sh                            # everything; logs in output/
```

`run_checks.sh` prints `exit 0` after each step and `overall: PASS`. Tested on macOS arm64
with Python 3.10.14, z3 5.0.0 (Python package and executable), cvc5 1.3.3 and Ethos 0.2.3.
Total wall time about 45 minutes on 8 cores (about 16 without the five-player proofs). The packages pin nothing beyond
`requirements.txt`; the formulas were originally produced with Z3 4.15.3.

## Contents and what each part verifies

### Sections 3–5: constructions on finite instances (exact arithmetic)

| Program | What it checks | Runtime | Expected |
|---|---|---|---|
| `python3 constructions/selectors/verification/run_checks.py` | The exact-game construction of Section 5 for (m, r) = (2,3), (2,4), (3,4), (3,5), (4,5) (8 to 14 players): the game is the lower envelope of two generator vectors, the core is the whole segment between them, and both selections and their distance are computed over all proper coalitions in exact arithmetic; a closure negative control; arithmetic checks. Writes `results/verification.json` | 9 s | `PASS all 5 cases, closure negative control, and arithmetic checks` |
| `python3 constructions/assignment/verification/run_checks.py` | Eight bounded stages for Sections 3 and 4, in exact rational arithmetic: `exact_assignment.py` (2×2 calibration), `verify_assignment_theorem.py` (the matching-game bound on small calibration cases), `calibrate_three.py` and `exact_three.py` (entire cores and both selections of small three-sided markets), `verify_gadgets.py`, `verify_family_independent.py` and `triple_recurrence_family.py` (the sparse three-sided family whose distance tends to 2), `verify_extensions.py`, `verify_priority_exclusions.py` (the exclusion certificates for the previously studied subclasses, Remark 14) and `verify_independent.py` (a second implementation of the core and selector computations). Writes `results/*.json` and logs | 59 s | `PASS all 8 bounded verification stages` |

### Section 6 and Appendix: five and six players

| Program | What it checks | Paper | Runtime | Expected |
|---|---|---|---|---|
| `python3 verifiers/lower_bound_games.py` | The two explicit games behind the lower bounds: both selections by a staged exact procedure in z3's rational optimizer | Proposition 19 | < 1 s | JSON `output/lower_bound_games.json`, status PASS |
| `python3 verifiers/s6/verify_g23_witness.py` | Rebuilds the six-player game G(2,3), recomputes both selections with the exact staged LP of `src/`, checks distance 4 out of total 6 (ratio 2/3) and exactness | Proposition 19(b) | 16 s | last line `distance=4; T=6; rho=2/3` |
| `python3 verifiers/s5close/batch3.py 1/2 6 <k> --no-anchors`, k = 0..5, then `python3 verifiers/s5close/compare_with_archive.py` | Decides each of the 2961 five-player systems (E1)–(E6) of Appendix A.2 with Z3 (target 1/2), and compares the verdicts with the archived ones in `verifiers/s5close/archived_verdicts/` | Theorem 20 (s_5), A.2 | about 4 min per shard, shards in parallel | each shard `0 FEASIBLE, 0 errors`; comparison `PASS`, 2961 configurations, all verdicts agree |
| `python3 verifiers/s5close/prove_s5_cpc.py --jobs 8` | For each of the 2961 systems of A.2 (same system as `batch3.py ... --no-anchors`): prints it as an SMT-LIB formula (QF_LRA), decides the file with the z3 executable and with cvc5, obtains a cvc5 proof in the CPC format (`--produce-proofs --proof-pedantic=1 --no-proof-allow-trust`, as for six players), and checks it with Ethos with the formula as `reference` (every assumption of the proof must be an assertion of the formula); also checks that the last proof step concludes `false` and that no `trust` step occurs. Proofs (about 2.5 GB in total) are hashed and deleted; the formulas and proofs of 13 configurations are kept, gzip-compressed, in `output/s5_cpc_sample/` | Theorem 20 (s_5), A.2, A.3 | about 26 min on 8 cores | `STATUS PASS`; per-configuration hashes and verdicts in `output/s5_cpc.json` |
| `python3 verifiers/s5close/prove_s5_cpc_controls.py` | Controls for the proof check, on the extremal configuration: sat at target 49/100; proof accepted against its formula; rejected against a formula without assertions; rejected with its final conclusion changed; with its last step deleted, accepted by Ethos but caught by the last-step test | A.3 | < 1 min | `"status": "PASS"` in `output/s5_cpc_controls.json` |
| `python3 verifiers/s6/export_strict_exchange_bound_smt.py --case <case> --output <file>` for the 15 cases `p<p>_n<m>_t<6-p-m>` | Regenerates each frozen six-player formula of Appendix A.1 from the direction sets `verifiers/s6/strict_exchange_direction_cores.json`; `run_checks.sh` compares each with the stored formula byte for byte | Theorem 20 (s_6), A.1 | about 60 s per case | `15/15` identical |
| `python3 verifiers/s6/replay_frozen_formulas.py` | For the 15 stored formulas `verifiers/s6/certificates/strict_exchange_*.smt2`: SHA-256 equals the stored record, Z3 and cvc5 both answer `unsat`, and Ethos accepts the stored cvc5 proof (`.cpc`) | A.1, A.3 | about 3 min | `STATUS PASS`; details in `output/s6_replay.json` |
| `python3 verifiers/s6/recheck_stripped_formulas.py` | Strict re-check of the 15 stored six-player proofs, with the safeguards of the five-player check: writes a copy of each frozen formula with the `:named` attributes removed and integer numerals written as decimals (`1` as `1.0`; Ethos type-checks a reference strictly), to `output/s6_stripped_formulas/`; checks with the z3 parser that the copy has the same assertions, term for term, as the frozen file; Z3 and cvc5 answer `unsat` on the copy; Ethos accepts the STORED proof with the copy as `reference`; the last step concludes `false`; no `trust` step. Controls: a reference with one assertion deleted is rejected by Ethos ("not part of the referenced assertions"; a parse or type error counts as an error, not a rejection); the proof with its last step deleted fails the last-step test. Not called by `run_checks.sh`; run it after the replay | A.1, A.3 | about 4 min | `STATUS PASS`; details in `output/s6_strict_recheck.json` |
| `python3 verifiers/controls.py` | Controls of A.3: independent count of the 2961 five-player and 37277 six-player configurations; the five-player system of the extremal configuration is feasible at target 49/100 and infeasible at 1/2; the six-player formula for (p, m) = (3, 3) becomes satisfiable when its strict-distance assertion is replaced by the selections of G(2,3) | A.3 | 58 s | `output/controls.json` |

### Section 7: seven to forty-eight players

| Program | What it checks | Paper | Runtime | Expected |
|---|---|---|---|---|
| `python3 constructions/moderate/exact_selectors.py` | Rebuilds the games v_m (m = 1..8, n = 7..14) and w_{m,r} (every m ≥ 2, r ≥ 3 with n = m+r+4 ≤ 14) of Proposition 24 from their generators, checks exactness and zero singleton worths, and computes both selections from scratch with staged lexicographic LPs over all proper coalitions, solved by an exact rational simplex (standard library only) with cutting planes; compares the selections and ρ with the closed forms. Controls: the two-generator games G(p,k) at (2,3), (2,4), (3,3), (3,4) | Proposition 24 | about 4 min | `ALL MATCH`; details in `output/moderate_selectors.json` |
| `python3 constructions/moderate/proof_steps.py` | Every numerical step of the proof of Proposition 24 (coalition values, incidence identities, derived bounds, the convex-combination and dual certificates, the positive part of x − z) for m ≤ 60 and for 2 ≤ m ≤ 40, 3 ≤ r ≤ 40; and the comparison of Remark 25 of all explicit lower bounds for 7 ≤ n ≤ 127 | Proposition 24, Remark 25 | < 1 min | `ALL PROOF STEPS OK` |

Library code: `src/tugame.py`, `src/exactlp.py` (exact rational LP), `verifiers/divergence/`
(exact staged lexicographic simplex used by the G(2,3) check and imported by the encoder).
The six-player encoder is `export_strict_exchange_bound_smt.py` together with the modules it
imports in `verifiers/s6/`; the base system (S1)–(S5) of Appendix A.1 is built in
`audit_equality_universal_exchange_relaxation.py`, the ascending/descending test and blocker
clause in `audit_starved_universal_exchange_lemma.py`. The five-player system is
`verifiers/s5close/closecfg3.py` (configuration layout in `closecfg.py`, enumeration in
`arith22.py`, catalogue data in `lib/cat/`).

Labels used in the program comments. The comments keep the labels of the working notes. In
`closecfg3.py` and `nsix.py`, "Theorem A" is the existential form of exactness (one attaining
core vector per coalition, conditions (E1)–(E3) of A.2), "Theorem B" is the staged Farkas
certificate of Lemma 23, and the anchor disjunctions are those of Lemma 21. Lemma labels such
as L1, L7 or L1'' refer to the working notes and have no counterpart in the paper. File names
beginning with `audit_` are historical; they are ordinary modules of the encoder.

A regenerated five-player proof can be compared with `output/s5_cpc.json` by its SHA-256 (40 of 40 matched between two runs). The printed formula text is not byte-stable across runs, because the names of z3's `let` variables vary, so its hash identifies only the files of one run.
In `prove_s5_cpc.py`, z3's printer would write a one-term sum as `(+ t)`, which cvc5 rejects
under `--strict-parsing`; the script therefore makes `z3.Sum` return a single term unchanged.
The proofs show that the printed formulas are unsatisfiable; that the formulas express the
systems of the Appendix rests on reading `closecfg3.py` and the six-player encoder.

Each file `verifiers/s6/certificates/strict_exchange_<case>.json` records how the formula and
its cvc5 proof were generated in October 2026 (commands, versions, hashes); the paths in those
records are those of the author's machine, with the home-directory prefix replaced by `<local>` in this copy.

The output of the run made for this package (9 November 2026; the two Section 7 programs
were added and run on 26 November 2026) is in `output/` and in the `results/` directories. `SHA256SUMS` lists the SHA-256 hash of every file; check with
`shasum -a 256 -c SHA256SUMS`.
