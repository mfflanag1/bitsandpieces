# P₉ status (2026-08-01; replay status updated 2026-11-26)

> **Update, 26 Nov 2026.** The clean replay described below as "still pending"
> finished on 16 Aug 2026. `p9_checked/shard-{0,1,2,3}.jsonl` hold one header,
> one record per representative and one summary per shard: 1,350 of 1,350
> representatives INFEASIBLE, 0 models reaching the exact checker, no budget
> records, 0 missing, partition digest `b6a56e26…ca8a`. The recorded source
> hashes equal the SHA-256 of the shipped `pm_enum.py`, `pm_sat.py` and
> `run_modular_sweep.py`, and `run_modular_sweep.py aggregate` on the four
> shards returns `INFEASIBLE` (see `../../checks/`). The quotient dependency
> stated below is unchanged: there is still no all-21,147-partition P₉ run.

## Settled, with a quotient-dependent certificate

`p9_mod.log` records **P₉ INFEASIBLE** over all **1,350 D₉-orbit
representatives** in 42,685 seconds. These are representatives of the full
Bell(9) = **21,147** set partitions of Z₉; they are not an unsymmetrized
enumeration.

This is deliberately a different evidentiary statement from P₅ and P₇:

* P₅ has a solver-free brute-force run over all 52 partitions.
* P₇ has a SAT run over all 877 partitions with symmetry reduction disabled.
* P₉ has no all-21,147-partition run. Its verdict depends on the D₉ quotient.

Reporting the three bare verdicts as equivalent would therefore erase a
load-bearing condition of the P₉ result.

## Quotient certification

`dedup_sound.py` certifies the quotient at the level that Pₘ needs.

1. **Orbit algebra, exhausted over all 21,147 partitions.** The canonical form
   is idempotent; every canonical fibre is exactly one explicitly generated D₉
   orbit; the fibres partition the full set; and `dedup_partitions` chooses
   exactly one representative from each of the 1,350 fibres.

2. **Structural equivariance.** For every dihedral coordinate map
   phi(j)=s*j+t, the script exhausts the finite mask identities showing that
   profiles and admissible tails map bijectively, heads satisfy
   phi(T minus cv)=phi(T) minus phi(cv), hole windows map to hole windows, and
   cyclic adjacency of hole labels is preserved. Therefore the profile
   digraphs are isomorphic, with corresponding down-sets, equal cut sizes, the
   same tau, and the same condition-(B) chord verdict.

The latter is the necessary invariant. Equal SAT variable or clause counts
alone would not prove it: non-isomorphic formulas can have identical counts.

The completed certificate is in `dedup_sound_final.log`. Its header records
the exact source hashes, Python and platform, and `python_optimize=1`. The
certificate's gates are explicit control flow rather than Python `assert`
statements: an optimized-mode negative control fails as intended, and the full
optimized replay gives the same completed D₇/D₉ certificate. The earlier
assert-based script could print `PASS` without checking anything under
`python -O`; that was a fail-open certificate defect, not a counterexample to
the quotient argument, and is now repaired.

## Replayability and the historical log

`p9_mod.log` is a completed legacy run, but it is not a provenance-complete
run record.  It prints the quotient size, progress, and final verdict, but not
the invocation, solver, source hashes, or per-partition records.  In
particular, the checked-in command-line entry point of `pm_sat.py` uses its
larger default `gen_order=2`; `python pm_sat.py 9` is therefore **not** the
command that produced `p9_mod.log`.  The historical run used the modular
family `gen_order='mod'`.  Replaying its first representative with the current
code and that explicit setting reproduces the logged timing profile and gives
static UNSAT with zero models, but that one-partition control is not a replay
of the full 1,350-representative sweep.

`run_modular_sweep.py` is the retained replay path added after this defect was
found.  It fixes `gen_order='mod'` explicitly, supports deterministic sharding
and resume, records the complete quotient digest, source hashes, Python/PySAT
versions and one durable JSON result per representative, and returns no
INFEASIBLE aggregate if a shard or partition is missing, duplicated, budgeted
or malformed.  Its negative P5 control reproduces INFEASIBLE over all 12
representatives; its positive P6 control stores and independently rechecks the
known feasible witness.

A clean P9 replay under this driver is still pending [superseded: finished 16 Aug 2026, see the update at the top].  Until that finishes,
`p9_mod.log` should be described as the completed historical computation, not
as a provenance-complete replay bundle.  This is an archival/reproducibility
defect, not a failure of the D9 quotient certificate above and not presently
evidence that the P9 verdict is false.

## Consequence and dependency

By the Odd-hole Reduction Lemma, the certified P₉ infeasibility excludes an
induced C₉ from every tau=3 conflict graph, for every number of vertices.
This conclusion inherits both the Pₘ reduction/encoder proof and the D₉
quotient certificate above. It does **not** have P₇'s stronger independent
no-deduplication control.
