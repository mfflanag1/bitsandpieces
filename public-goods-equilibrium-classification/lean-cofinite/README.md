# Cofinite public-goods patterns: exact high-girth SAT reduction in Lean

This standalone successor preserves all ten earlier Lean source files
byte-for-byte and adds thirteen checked modules. It establishes exact
finite-graph semantics, not an encoded complexity classification. The
setting is the homogeneous strict undirected public-goods model of
[Gilboa, ICALP 2024](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2024.73)
and [Gilboa–Nisan](https://arxiv.org/abs/2207.04238); the SAT source is
positive exact-one-in-three satisfiability, as studied by
[Schaefer, STOC 1978](https://www.khoury.northeastern.edu/home/lieber/courses/csg260/f06/materials/papers/max-sat/p216-schaefer.pdf).

## Headline checked statements
- `CofiniteGoods.high_girth_exact_one_reduction` (`BaseGirth.lean`): for any
  finite variable and **nonempty** finite clause types, every (g≥3),
  and every Boolean response pattern with (T[0..5]=101111), the
  explicitly defined finite simple undirected graph has girth at least
  (g), maximum degree at most five, and a nontrivial equilibrium iff
  the formula has a satisfying positive exact-one assignment. Maximum
  degree is expressed using the equivalent condition that every vertex's
  active-neighbor count is ≤5 in every profile. No assumptions on the
  response at counts above five. Clause positions and their AMO/OR copies
  are distinct by construction, even when variable names repeat. Empty
  formula is not part of this NTPNE theorem: an unaugmented empty graph has
  no nontrivial equilibrium. For arbitrary inputs the prose reduction
  can append a disjoint satisfiable clause on three fresh variables.
- `CofiniteGoods.eventually_one_nonmonotone_realizes_SAT`
  (`CofiniteCompose.lean`): for every eventually-one (T) with an actual
  one-before-zero inversion (T(s)=1,T(j)=0,s<j), exhibit a finite simple
  graph that has a nontrivial equilibrium under (T) iff the same
  positive exact-one instance is satisfiable. This uses the exact base
  above and the three checked last-zero branches, not an assumed hard
  high-girth base. The final transformed graph is not claimed to preserve
  the base's degree or girth.

## Proof organization
`PinCycle` and `PinTransport` build actual length-(g) private pin cycles
with two leaves per nonport hub and a sole owner edge, verify the exact
forced states, and transport equilibrium iff through their extra counts.
`CycleOps` verifies that simple cycles cannot cross a cut with one edge
and cannot contain a degree-one leaf. `PinGirth` proves these attachments
preserve a core girth lower bound.

`Wiring`, `CoreEq`, and `BaseEquiv` assemble actual clauses and separate
the distinct literal copies. They prove the visible local count equations
and both SAT directions for supplied connector graphs with exact
connectivity and degree hypotheses. `Tracks` discharges the connector
hypotheses by putting all slots of a variable on one finite linear track,
assigning distinct designated slots at multiples of (g); unused slots
are private padding wires. `Runs` and `TrackGirth` show that a core
cycle must contain a contiguous run of wires, whose distinct endpoints
are both designated ports and hence separated by at least (g).
`BaseTransfer` proves exact nontriviality and degree, and
`BaseGirth` combines all base bounds. `CofiniteCompose` verifies
existence of a last zero and composes all cases. Earlier sources check
local truth tables, twin blowups, guard banks and shared switches.

Not formalized: an encoding of strings/instances and polynomial
running time or size bound for the graph transformation, NP membership,
the monotone-case algorithm, or the end-to-end complexity dichotomy.
The companion prose establishes those matters separately. The Lean result
does not cover arbitrary infinite (e.g. nonconstant periodic) patterns.

## Replay
With elan and network access, use the specified Lean 4.32.2 and exact
Mathlib revision (905b95818eb32af7874a58b427f50c1711a5e96c). Fetch the
required cache with `lake exe cache get` and run `./replay.sh`. The
verification used a fresh extraction and isolated local outputs while
reusing the precisely pinned dependencies. The replay verifies hashes,
builds all modules, and rechecks each compiled module with Lean's kernel.
