# Supplementary programs

Programs for the computations described in Appendix G of the paper
"The cost of destruction-proofness and withholding-proofness in production games".
None of them is part of a proof. They check particular identities, finite instances
and numerical values; the statements for all profiles and the asymptotic statements
rest on the written proofs.

## Requirements

Python 3.8 or later. Only `programs/section3_all_coalitions/` needs third-party
packages (numpy; scipy for `linprog` with HiGHS); see `requirements.txt`. Everything
else uses the standard library. The outputs in `outputs/` were produced with
Python 3.10.14, numpy 2.2.6 and scipy 1.15.3. No network access is needed.

## What each program checks

| Directory / program | Statement in the paper | Run time |
|---|---|---|
| `table2_finite_K/finite_K_values.py` | Table 2 (both columns), the finite values quoted in the abstract, Section 1 and Section 4.1, and the constant in Theorem 4.1 at the theorem's own choice of `j` | about 1 s |
| `section3_all_coalitions/check_dimension_rules.py` | Numerical tests of the rules (10) and (15) for coverage, budget, destruction-proofness and withholding-proofness on random instances (Leontief and random min-linear, d = 2, 3); also exhibits a withholding violation of rule (10) | about 20 s |
| `section3_all_coalitions/check_finite_obstruction_and_floor.py` | Proposition 3.3: exact algebra of bound (12) and an LP over the inequalities used in its proof (for d = 2 the LP returns 1 + (t-1)/(2t), the value stated after the proposition); Proposition 5.1(b): cores for g <= 4 | about 6 s |
| `appendixF_worked_example/check_worked_example.py` | The worked example of Appendix F, in exact rational arithmetic over all four deletion patterns; `WORKED_EXAMPLE_EXACT.json` is the expected output | under 1 s |
| `single_owner_replay/` (runner `paper5/truthful_cooperation/package_2026-10-14/verification/replay.py`) | Five exact finite checks: `general_production` (the capped rule of Theorem 4.1 on small production programs), `simple_dag_lower` (transport identity and coalition values of the network construction in Appendix E, small parameters), `lower_symmetry` (cut composition and owner symmetry for that construction), `core_projection` and `two_owner_scope` (finite regressions kept from an earlier version; no statement of this paper relies on them) | about 40 s |
| `single_owner_bounds/REPRODUCE.py` | Runs five exact verifiers. `verify_owner_sqrt.py` and `verify_dimension_sqrt.py` check identities in the proof of Theorem 4.3 (owner-count and dimension bounds, Appendix C). `verify_finite_mask_v2.py`, `verify_vcap_mask.py` and `verify_compressed_dimension.py` check statements of an earlier version that are not in this paper; they are kept because the runner calls them | about 60 s |

The directory names under `single_owner_replay/` are those that the runner expects;
the runner locates the other programs by these relative paths.

## How to run

From the directory that contains this README:

```
cd programs/table2_finite_K && python3 finite_K_values.py ../../out_finite_K.json
cd programs/section3_all_coalitions && python3 check_dimension_rules.py ../../out_dimension_rules.json
cd programs/section3_all_coalitions && python3 check_finite_obstruction_and_floor.py ../../out_obstruction_floor.json
cd programs/appendixF_worked_example && python3 check_worked_example.py --output ../../out_worked_example.json
cd programs/single_owner_bounds && python3 -B -O REPRODUCE.py
cd programs/single_owner_replay && python3 -B -O paper5/truthful_cooperation/package_2026-10-14/verification/replay.py --output ../../out_replay.json
```

(Each line starts from the README directory.) `REPRODUCE.py` and its verifiers write
their JSON results next to themselves, overwriting nothing outside that directory;
run them in a copy if the shipped tree should stay unchanged. `replay.py` refuses an
existing output path. Every program exits with status 0 and prints `PASS` (or a JSON
record with `"status": "PASS"`/`"pass"`) when all its checks hold.

## Outputs

`outputs/` holds the results of one run of every program above on a copy of this
tree. In `single_owner_replay.json` the absolute path of the replay root has been
replaced by `<replay-root>` and the interpreter path by `python3`; nothing else was
changed. The outputs of `finite_K_values.py`, `check_dimension_rules.py` and
`check_finite_obstruction_and_floor.py` are byte-identical to earlier runs, and the
worked-example output is byte-identical to `WORKED_EXAMPLE_EXACT.json`.

## Notes

- Some program comments refer to earlier versions of the paper's sources (for
  example "P8 manuscript.tex"); the programs were copied without change, apart from
  one comment line in `lower_symmetry_checks.py` that named a repository and now
  says "the replay root".
- `check_dimension_rules.py` uses random sampling and numerical quadrature with a
  stated tolerance; all other programs use exact rational arithmetic except the
  floating-point upper-bound column of `finite_K_values.py` (its lower-bound column
  uses exact rationals and 600-digit decimals).
- `SHA256SUMS` lists every file in this package.
