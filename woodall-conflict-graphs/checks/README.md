# Re-runs, 26 Nov 2026

All runs used copies in `../code/` and Python 3.10.14 with python-sat 1.9.dev7, on an Apple-silicon laptop. The original runs used the same environment.

Each script was run with `python -I -B`, via `pyrun.sh`. Outputs are in `out/`.

| check | command (from `code/perfection2` unless noted) | result | time |
|---|---|---|---|
| P₉ replay aggregate | `run_modular_sweep.py aggregate p9_checked/shard-*.jsonl` | `INFEASIBLE`: 1,350 terminal results, 0 missing, digest and source hashes match (`p9_aggregate.json`) | 2 s |
| P₉ fresh solve, 20 representatives | `run_modular_sweep.py run --m 9 --shard-count 135 --shard-index {0,67}` | 20/20 INFEASIBLE; status, models, clause and variable counts equal the stored records | 3 min |
| D₇/D₉ quotient certificate | `python -O dedup_sound.py` | `PASS`, same source hashes as the archived `dedup_sound_final.log` | 27 s |
| P₅ (negative control) | `run_modular_sweep.py run --m 5` + aggregate | INFEASIBLE, 12/12 | <1 s |
| P₆ (positive control) | `run_modular_sweep.py run --m 6` + aggregate | FEASIBLE; witness exactly replayed by the aggregator | 4 s |
| P₇ | `run_modular_sweep.py run --m 7` + aggregate | INFEASIBLE, 93/93 | 45 s |
| P₅, P₇ under CaDiCaL | same, `--solver cd` | INFEASIBLE, INFEASIBLE | 1 min |
| P₇, symmetry reduction off | `../../checks/p7_all877_mod.py` | INFEASIBLE on all 877 partitions, 0 models | 18 min |
| P₅ independent C brute force | `cc -O3 pm_brute.c && ./pm_brute 5` | INFEASIBLE: 2,352,161,439 leaves, 96,838,829 survivors, 0 feasible (matches the archive) | 21 min |
| Encoder control | `validate_encoder.py` | genuine C₄/C₆/C₈ configurations accepted (`PASS`) | 79 s |
| CEGAR clause-schema check | `check_schema.py` | 0 violations over 19,546 instances; all 7 pinned CNFs SAT | 2 s |
| Woodall census, simple DAGs | `exhaustive.py n` (from `code/`), n = 3..7 | 0 + 2 + 58 + 3,444 + 383,530 = 387,034 instances with τ ≥ 3, 0 counterexamples (matches the paper) | 10 min |
| Triangle-Lemma ingredients | `verify_h1proof.py 6` (from `code/`) | 0 violations over 10,105 realizer triples | 2 s |

**Note on the symmetry-off P₇ run.**

- **The retained runner `run_nodedup7.py` cannot reproduce the archive in reasonable time.** It calls `pm_sat.decide`, which builds instances with the default `gen_order=2`. That is a much larger CNF family than the `gen_order='mod'` used by every other sweep.
- **Started here, it projected to about 10 hours, and was stopped after 26 of 877 partitions** (`out/p7_nodedup_rerun_ABORTED.log`).
- **The archived `p7_nodedup_v2.log` also stops at 126 of 877.** `P7_STATUS.md` attributes that slowness to machine contention; the `gen_order` default looks like the more likely cause.
- **The complete symmetry-off run cited in the paper is `p7_nodedup.log`** (877 partitions, 3,162 s). It records neither its `gen_order` nor its source hashes.
- **`p7_all877_mod.py` was written for this round.** It solves all 877 partitions directly with `gen_order='mod'`, after cross-checking the generator against `pm_enum.set_partitions`, and reproduces INFEASIBLE.

**Not re-run here.**

- **The full P₉ sweep:** about 15 CPU-hours.
- **The n ≤ 7 perfection census** (`residual_census.py`) and the n = 7 Triangle-Lemma check: long single-core runs; their archived logs are in `../code/results/`.
- **The C̄₇ 16⁷ sweep, the Q8.1 matroid sweeps and the P₈ run:** their archived logs are included.
