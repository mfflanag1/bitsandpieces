# P_7 status (2026-07-31)

## SETTLED: P_7 is INFEASIBLE, verified WITHOUT symmetry reduction

`p7_nodedup.log` records a COMPLETE run over all **877** partitions -- Bell(7),
i.e. the full set with NO symmetry reduction -- returning INFEASIBLE in 3162 s.
This is the strong form of the result: it does not depend on `dedup_partitions`
or on `canon_partition` being a sound quotient, because no partition was
quotiented away. A bug in the dedup map cannot affect it.

`pm_brute5.log` independently records P_5 INFEASIBLE by exhaustive brute force
(2,352,161,439 placements, 96,838,829 lattice survivors, 0 feasible).

## A duplicate run was dropped, and why that costs nothing

A second invocation of the same then-current script (`run_nodedup7.py`) was
started later and killed on 2026-07-31 at 101/877 partitions. It was a pure
duplicate: identical script, identical input, identical code path, and the
result it was recomputing was already in `p7_nodedup.log`. It was running ~30x
slower than the original (108 s/partition vs 3.6 s/partition) purely from
machine contention, and its RSS had reached 9.47 GB and was growing ~5 GB/hour
with ~27 hours left to run.

Dropped because it would have exhausted memory long before finishing, and was
competing with the n=13 sweep, which is the flagship result and which slowed
measurably under the contention. NOTHING was lost: no result rests on the run
that was killed, and the stronger no-dedup claim rests on a run that COMPLETED.

The retained runner was subsequently hardened: it now checks Bell(7)=877,
rejects duplicates, compares its full partition set with the independent
`pm_enum.set_partitions` generator, keeps those gates active under `python -O`,
and fails unless the replay reaches INFEASIBLE. This improves the future replay
path; it does not retroactively claim that the historical log recorded source
hashes.

Retained and still running: the m=9 decision (`p9_mod.log`), which is a NEW
result rather than a replication, is memory-stable at ~1.4 GB, and was ~8.6
hours from completion when this was written.
