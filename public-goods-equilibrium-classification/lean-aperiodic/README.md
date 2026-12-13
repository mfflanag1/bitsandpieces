# Aperiodic public-goods response patterns: neutral connector and arithmetic lemmas in Lean

Standalone partial companion to the broader non-eventually-periodic
public-goods proof. Four unchanged source modules from the existing
cofinite development support three new modules. Neither earlier archive
nor the staged prose theorem is modified. The context is the undirected
homogeneous strict public-goods setting of
[Gilboa, ICALP 2024](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2024.73):
each vertex has the unique Boolean response T(k) to its count of active
neighbors in a finite simple graph.

## Exact checked scope
- `neutral_connector_iff`: given a finite simple base graph, any designated
  reader set, positive b, and samples T(b) ≠ T(0),
  T(L)=T(L+b)=T(0), the constructed graph adjoins a center block and an
  auxiliary block of b independent false twins each, and L private
  unit-weight leaves, with the exact prescribed edges. All base vertices
  have unit weight. Every equilibrium forces center off, auxiliary T(0),
  private leaves off, and zero feedback into the base. It exists
  nontrivially iff the base has an equilibrium satisfying the exact
  reader count condition with built-in bias b if T(0)=1 (0 otherwise),
  and either T(0)=1 or the base profile is already nontrivial. The
  strengthened weighted profile iff checks both directions and all vertex
  equations. No assumptions about samples other than those stated.
- `aperiodic_neutral_samples`: for every T not eventually periodic
  (no positive shift d agrees with T on all indices beyond a cutoff),
  positive b and nonnegative L satisfying the above three sample
  conditions exist. The proof uses a difference-closed same-bit-set lemma:
  either it has a bounded last hit, or its unbounded part is exactly the
  multiples of the least positive index.
- `arbitrarily_large_opposite_steps`: all positive step lengths, arbitrary
  cutoff, and either starting bit admit a strictly later target bit of
  the opposite value at that step. Otherwise, along each residue the
  sequence stabilizes; taking a uniform finite cutoff yields eventual
  periodicity. `shifted_exact_one_test` covers both signs of r−1.
- `aperiodic_neutral_and_tests`: the neutral samples can be chosen together
  with three padding sizes so that the off tests accept exactly one
  among counts 0,1,2,3, with the correct built-in neutral bias. A
  separate leading-zero implication table is checked.

No global data-bit gadget, formula wiring, bounded-degree NP-hardness,
unrestricted unary-bit reductions, membership boundary, or classification
is formally claimed by this package. The arithmetic witnesses are
existential and not an effective search algorithm for arbitrary T.

## Replay
Lean 4.32.2, Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Install pinned dependencies and obtain their cache with
`lake exe cache get`; run `./replay.sh` for hashes, Lake build and
one kernel recheck per source module. Verification used a fresh
extraction plus the exact matching dependency cache.
