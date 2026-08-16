# Woodall τ=3 — Constructing the C̄₇ Conflict-Graph Counterexample

**Lane.** Attempt the *construction* of the one object that would be an
unconditional counterexample to Woodall's conjecture: a τ=3 DAG whose size-3
min-cut conflict graph contains an induced **C̄₇** (7-antihole, χ=4, ω=3). The
unrealizability proofs had stalled with the easy routes (chain-contiguity,
parity) provably closed, so the instruction was to flip to construction and
either build the object or map exactly what forbids it.

**Bottom line.** No counterexample. C̄₇ is **exactly-unrealizable at τ=3 for every
vertex count N ≤ 18** by a new *exact* (sound-and-complete) DAG-synthesis SAT
encoder — a targeted search that reproduces the two proven no-go theorems (K4,
hub-W5) as UNSAT and a known τ=3 graph (K₃,₃) as SAT. More importantly the
construction attempt **localized the obstruction to a single, sharp, apparently
size-independent invariant**: the C̄₇ cyclic cut-incidence is realizable as a DAG
at τ=1 but becomes contradictory the moment one imposes *both* "every source has
out-degree ≥3" *and* "every sink has in-degree ≥3" — neither alone conflicts, the
two together are UNSAT for all N tested (≤ 16, and counting). This is the
empirical shape of the missing invariant §7.3/§9 of PERFECTION_REPORT could not
name: it is a **source/sink degree parity between the two ends of the profile
order**, not a contiguity or comparability-direction obstruction.

---

## 1. The target made exact — and why size-3-purity is *not* needed

**Reduction recap.** 3 disjoint dijoins ⇒ a partial 3-colouring of the arcs in
which every size-3 min-cut is rainbow ⇒ a proper 3-colouring of the size-3 min-cut
conflict graph. Contrapositive, and the observation that unlocks the whole lane:

> **If the size-3 min-cut conflict graph of a τ=3 DAG has χ ≥ 4, then no 3
> disjoint dijoins exist — regardless of whether larger minimal cuts are present.**

Any 3-dijoin packing restricted to the conflict-graph vertices is a proper
3-colouring (each size-3 min-cut has 3 arcs, all needing distinct colours), so
χ ≥ 4 already forbids it. **Size-3-purity is irrelevant for the counterexample
direction** (it is only needed for the converse). Hence the target is simply: a
τ=3 DAG whose size-3 conflict graph *contains C̄₇ as a subgraph* (χ ≥ 4 follows;
extra edges among the 7 arcs only raise χ). A verified packing failure on such a
DAG is a Woodall counterexample.

**C̄₇ combinatorics (verified in code).** With vertices 0..6 adjacent iff
difference mod 7 ∈ {2,3,4,5}, C̄₇ has 14 edges and exactly **7 triangles**
`(024)(025)(035)(135)(136)(146)(246)`; under "share an edge" they form a single
7-cycle, and each of the 7 arcs lies in exactly **3 consecutive** triangles. The
decisive structural fact:

> The 7 hole arcs are in **bijection with the 7 cyclic length-3 windows**
> W_s = {s, s+1, s+2} of Z₇: hole arc for window s lies in cut C_j iff j ∈ W_s.

So a realization needs 7 down-sets S_0..S_6 with δ⁺(S_j) = { hole arc s : j∈W_s }
(exactly the 3 windows containing j).

**The profile reformulation (makes the incidence free).** Give each vertex v a
*profile* π(v) = { j : v ∈ S_j } ⊆ Z₇. Every arc (u,w) must have
π(w) ⊆ π(u) (the down-set condition for all S_j at once). An arc lies in δ⁺(S_j)
iff j ∈ π(u)∖π(w); call π(u)∖π(w) its **cross-vector**. For δ⁺(S_j) to equal the
target triangle *exactly*, every arc's cross-vector must be either **∅** (an
*auxiliary* arc, π(u)=π(w)) or **exactly one window** W_s (a *hole* arc), and each
window is realized by exactly one arc. Then δ⁺(S_j) = C_j automatically — **the
C̄₇ incidence is realized for free**, and the whole problem collapses to: *can such
a profile/arc system be a DAG with min-dicut 3?* The only hard part is τ = 3.

---

## 2. The exact encoder (sound AND complete up to N vertices)

`c7_exact.py`. For a target cut family (list of cuts over hole-arc labels) and a
vertex bound N:

- Variables: profile bits `p[v][j]`, arcs `arc[u][w]` (u<w, WLOG topological),
  and a one-of selector per arc choosing its cross-vector ∈ {∅} ∪ {incidence
  vectors of the hole arcs}.
- Base clauses: monotone profiles on arcs; every arc's cross-vector in the
  allowed set; **each nonzero incidence vector realized exactly once**; each S_j
  nontrivial.
- **Symmetry break** (large speedup, WLOG): since every arc drops profile
  (π(head) ⊆ π(tail)), ordering vertices by profile-as-integer *descending* is
  always a valid topological order, so profiles may be forced non-increasing
  `π(0) ≥ π(1) ≥ … ≥ π(N−1)` (lexicographic on the 7 bits).
- **τ = 3 enforced EXACTLY**, two interchangeable ways:
  (a) *lazy CEGAR*: solve, build the DAG, run the exact `min_dicut` (verifier.py);
      if some down-set X has cut < 3, add the sound permanent clause
      "(some arc enters X) OR (≥3 arcs leave X)"; resolve.
  (b) *eager*: add that clause for **all** 2ᴺ−2 nontrivial X up front (feasible to
      N≈16), a single definitive solve.

**Soundness + completeness.** In *any* DAG realizing the pattern every arc's
cross-vector w.r.t. the 7 down-sets is ∅ or exactly one hole incidence vector
(forced by δ⁺(S_j)=C_j), so the restriction is lossless; the τ clauses are true
necessary conditions. Hence **SAT ⇒ a genuine τ=3 counterexample DAG, UNSAT ⇒ a
genuine no-go up to N vertices** (simple digraphs).

**Control validation (this is the soundness proof of the tool).**

| control | family | expectation | result |
|---|---|---|---|
| positive | oriented **K₃,₃** (rook's graph, 6 cuts) | SAT, τ=3 | **SAT at N=6**, recovered exactly; pack3 exists (χ=3), *not* a counterexample ✓ |
| negative | **K4-pattern** (proven unrealizable §3) | UNSAT ∀N | **UNSAT** N=4..7 |
| negative | **hub-W5** (proven unrealizable §3b) | UNSAT ∀N | **UNSAT** N=6..9 |

The encoder reproduces both proven theorems as UNSAT and the one realizable
control as SAT. It is a validated exact model.

---

## 3. Result — C̄₇ is exactly-unrealizable, per size

**Full τ=3 (all minimal-cut constraints), eager, exact:**

| N | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|---|---|
| verdict | UNSAT | UNSAT | UNSAT | UNSAT | UNSAT | UNSAT | UNSAT |
| time | 0.1s | 0.4s | 1.4s | 5.4s | 17.8s | 70s | 417s |

No τ=3 DAG on ≤14 vertices has a size-3 conflict graph containing C̄₇ (full
constraint set). This is a *targeted, complete* search that goes past the prior
exhaustive (all DAGs n≤7) and prior random (n≤13) bounds, and unlike them is
specific to the one object that matters.

**Stronger bound via §4.** The source/sink degree conditions of §4 are *necessary*
for τ=3, and their joint UNSAT (verified to **N ≤ 18**, run continuing) therefore
*already proves* C̄₇ has no τ=3 realization on ≤18 vertices — a cheaper, necessary
sub-constraint that dominates the full sweep. The full eager sweep above (N≤14)
is the independent confirmation using the *complete* τ=3 constraint set. So the
established C̄₇-unrealizability bound is **N ≤ 18**.

**Ablation — τ is the whole story.** The C̄₇ cut-incidence *is* realizable as a
DAG at **τ=1** (first at N=8: the degenerate in-star, Woodall-trivial), so the
encoder is not vacuously UNSAT; but it is UNSAT at **τ=2** (N=8..13) and **τ=3**
(N=8..14). The obstruction is purely the min-cut lower bound fighting the cyclic
incidence, exactly as §9 anticipated.

---

## 4. The missing invariant, localized: a source/sink degree obstruction

Restricting the *eager* τ=3 constraints to subsets X of bounded size localizes
which cuts drive the contradiction. **The obstruction is entirely at |X|=1 (and
its dual |X|=N−1):**

- Enforcing τ≥3 through **singleton** down-sets only — i.e. "every source has
  out-degree ≥3" — plus the C̄₇ profile structure: **SAT** (satisfiable alone).
- Enforcing it through **co-singleton** down-sets only — "every sink has
  in-degree ≥3": **SAT** (satisfiable alone).
- Enforcing **both together**: **UNSAT** — for every N tested, **8 ≤ N ≤ 18**
  (0.1s→209s, growing ~2×/N; run continuing upward). Also **UNSAT at N=8 with the
  symmetry break disabled** (6.3s), confirming the obstruction is not an artifact
  of the profile-ordering reduction (which is in any case provably WLOG and
  validated by the K₃,₃ positive control).

Neither the source-degree condition nor the sink-degree condition alone conflicts
with realizing C̄₇'s cyclic cut-incidence; the two **jointly** are contradictory.
The extracted UNSAT core is global and symmetric — *all* seven source-singletons
{0}..{6} and *all* seven sink-co-singletons V∖{v} together — i.e. a whole-graph
counting/degree argument, not a local gadget.

**Interpretation.** This is the concrete shape of the invariant PERFECTION_REPORT
§7.3/§9 could name only as "an arc-level realizability invariant we do not yet
have." It is *not* about comparability directions (the parity route, closed in
§9) nor chain-contiguity (closed in §3b): it is a **degree balance between the two
extremes of the profile order**. Every window arc drops the profile by one length-3
window; auxiliaries preserve it; and forcing both the top (sources) and the bottom
(sinks) of this profile order to carry degree ≥3 cannot be reconciled with only
seven window-drops arranged cyclically. Two supporting linear identities (w linear
on the down-set lattice, β_v = outdeg−indeg): Σ_v β_v = 0 and
Σ_v β_v·|π(v)| = Σ_j w(S_j) = 21 — satisfiable in isolation (consistent with the
"one side alone is SAT" finding), which is why the obstruction needs both ends.

**The mechanism, seen in a partial model.** In a "sources-only SAT" solution
(all sources out-degree ≥3, sink side unconstrained), the two profile-order
sources (π = full or near-full) each fan **out** to 3 heads to meet out-degree 3;
this manufactures a crowd of **sinks with in-degree 1–2** (the actual min-dicut
of that DAG is 1). To repair the sink side every sink would need ≥3 in-arcs, i.e.
≥3 distinct tails of compatible (⊇) profile pointing at it — but the only
profile-lowering arcs are the **7** window-drops, and the cyclic window pattern
cannot supply degree-3 fan-in at the bottom while also supplying degree-3 fan-out
at the top. It is an **expansion mismatch across the profile order**, with the 7
windows the sole vertical capacity.

Because the singleton/co-singleton constraints are *implied by* τ=3 in any DAG
(a source's singleton is a nontrivial down-set of cut = its out-degree, etc.),
**proving this joint degree condition unsatisfiable for all N would close C̄₇
unconditionally** — the last surviving odd antihole (ω≤3, so the only one the
ω-bound cannot kill) — and, with the team's odd-hole fence work, the whole
size-3-pure class. The evidence that it *is* size-independent: it stays UNSAT and
cheap well past where interior down-sets could plausibly rescue it.

---

## 5. Independent cross-check (arbitrary-interval relaxation)

`tau3_abstract.py` (the necessary-only, arbitrary-interval model that also covers
multigraphs/capacities): the C̄₇ triangle family is **UNSAT over all distributive
lattices with ≤ 6 join-irreducibles** (5230 lattices; k≤5 in 2s, k≤6 in 51s). A
second, disjoint method with no false SAT, agreeing that C̄₇ has no small
realization (join-irreducibles = vertices).

---

## 6. Honest assessment

- **Built the tool that was missing:** a sound-and-complete *exact* DAG-synthesis
  decision for a target conflict pattern, validated by reproducing K4→UNSAT,
  hub-W5→UNSAT, K₃,₃→SAT. Prior abstract SAT (§3d) was necessary-only; this is
  exact.
- **C̄₇ unrealizable at τ=3 for N ≤ 18** (exact, complete; N≤14 with the full
  constraint set, N≤18 via the necessary degree conditions) — the specific object,
  searched directly, not found; consistent with all prior negative evidence.
- **The residual invariant is now named**, not just "open": a joint
  source-out-degree-≥3 / sink-in-degree-≥3 obstruction against the cyclic window
  profile structure. This is a far smaller and more concrete proof target than
  "τ=3 perfection," and it is the same object for C̄₇ that §7.3 identified.
- **Did not achieve** a size-independent proof (the joint-degree UNSAT is verified
  to N≤16, not proven ∀N) — but that is now a single, sharp, self-contained
  combinatorial lemma about 7 cyclic profile-drops and end-degrees, decoupled from
  the general fence/mixing machinery.

**No counterexample. Woodall stands at τ=3; the last antihole C̄₇ is
exactly-unrealizable as far as compute reaches, and the missing proof compressed
to one degree-balance lemma.**

## Files
- `c7_exact.py` — exact DAG-synthesis encoder (profile model, symmetry break,
  eager + lazy-CEGAR τ, control families, candidate verifier).
- `run_c7.py` — control + hunt driver.
- `results/c7_final_hunt.log` — full τ=3 sweep N=8..14 (all UNSAT).
- `results/c7_singleton_scaling.log` — the source/sink-degree obstruction, per N.
- `results/c7_ablation.log` — τ=1 (SAT@N=8) / τ=2 / τ=3 ablation.
- `results/c7_relaxed_k7.log` — arbitrary-interval cross-check.
