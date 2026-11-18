# Two agent types, G2(d)

The finite domain has n∈{6,7}, each possible smaller group size from 1 to ⌊n/2⌋, m from 2n+1 to 2n+6 inclusive, and every weak composition of m into four chore types. The types in file order are cheap for neither agent group, the first group only, the second group only, and both. Exchanging the two groups covers larger first-group sizes. Equal-sized groups retain both orders of asymmetric item counts. Repeated identical rows and instances with fewer than four column types are included.

There are 39,183 group-size/composition pairs and 407,388 selectors after including one rational sample per open active-boundary chamber. The ratio grid is computed afresh for each (n,m), taking the midpoint of each finite open interval and one above the greatest internal endpoint for the tail.

## Implementation

The finite master chooses the lexicographically first unrefuted composition and its first unrefuted chamber. The C++ worker enumerates the four chore counts assigned to the first group. Within each group it assigns chores from highest cost down to a least-loaded agent under four deterministic tie conventions. It sorts the bundle count vectors within identical agent groups, and sorts recipient labels within each identical chore type. If this procedure cannot find an EFX witness for a selector, a full CP-SAT instance is solved. If that also returns no witness, the independent PySAT oracle is invoked. Any joint failure to find an allocation is recorded as a candidate requiring static instance certification.

On each witness the worker appends the four column counts plus the full labelled recipient string to the group-size pool, immediately flushes the file, and cuts the chambers in which this allocation is EFX. Re-running restores cuts from the saved pool. Pending heuristic misses are separately recorded before invoking fallback.

The Python verifier reconstructs every observer's row costs and intersects **every** owned-item removal versus **every** other bundle, producing the exact closed interval in r≥2 where each saved witness is EFX. It checks the union of the intervals covers [2,∞) for each composition. This direct continuous-coverage check is independent of the active-boundary theorem. A finite selector master independently certifies the discrete search domain. A bounded-width disjunction tree selects a profile and rational sample. Each active internal node requires at least one active child, and the top clause requires an active branch. A negative unit for that profile/sample is emitted only when a replayed witness satisfies it. CaDiCaL writes a DRAT proof and drat-trim must exit successfully and print `s VERIFIED`. The continuous interval comparisons, finite domain correspondence and the correctness of each negative unit are checked by the independent Python code. DRAT certifies unsatisfiability of the resulting selector formula.

## Reproduction

Run the following from the handoff directory after the relevant gate authorization.

```sh
clang++ -std=c++17 -O2 -Wall -Wextra -Werror work/g2d_generate.cpp -o work/g2d_generate
python3 -B work/g2d_run.py calibrate
python3 -B work/g2d_run.py search
```

Calibration uses (n, group sizes, m) = (3, 1+2, 6) and (4, 2+2, 8). Both complete selector masters and all corresponding real-ratio witness covers passed. The saved summary records source hashes, executable hashes and per-cell evidence. [Calibration](g2d_calibration/summary.json)

## Verified target coverage

The retained 74,520 labelled allocations cover every one of the 39,183 composition/group-size cases for all real r≥2, including interval endpoints. All 407,388 finite selectors are refuted, with 36 CaDiCaL proofs accepted by drat-trim. The per-cell pending lists are empty. The initial direct long clause produced an empty checker transcript for the first cell with 9,690 selectors. The equivalent width-33 tree passed on every cell after restoring the saved allocation pools. Each final cell retains the source truth values used for exclusions in the form of its labelled assignments. [Target summary and hashes](g2d/summary.json) · [Run log](g2d_sweep.log)
