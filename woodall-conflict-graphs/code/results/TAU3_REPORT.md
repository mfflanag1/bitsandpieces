# Woodall τ=3 — Constructive Attack Report

**Question.** Does Woodall's conjecture (min dicut τ = max number of pairwise
disjoint dijoins ν) fail at its smallest open case, τ=3? Prior work reduced any
unit counterexample to a τ≥3 **critical DAG** and packed ~488k τ≥3 instances
(exhaustive to condensation ≤7 vertices) with no failure. This report is the
*constructive* follow-up: reformulate τ=3 as a coloring/realizability problem,
target the obstruction directly, and either build it or prove it can't be built.

## 1. The reduction: τ=3 packing ⇔ a graph-coloring problem

**Down-sets.** A dicut is δ⁺(S) for a nontrivial vertex set S closed under
in-neighbors. Writing S as a 0/1 vertex labelling x, "closed under
in-neighbors" is exactly `x_tail ≥ x_head` on every arc (labels
non-increasing along arcs). The dicut is the set of **descending** arcs
(`x_tail=1, x_head=0`). A dijoin is a transversal of the inclusion-**minimal**
dicuts (meeting every minimal dicut ⇒ meeting every dicut).

**Packing = partial 3-coloring.** Three disjoint dijoins = a partial 3-coloring
of the arcs (each arc ≤1 color) such that **every minimal dicut contains all
three colors**. For a minimal dicut of size exactly 3 this *forces* its three
arcs to be **rainbow** (a bijection onto the colors).

**Reduction Theorem (size-3 class).** *Let D be a DAG with τ=3 in which every
inclusion-minimal dicut has size exactly 3. Then 3 disjoint dijoins exist iff
the* **conflict graph** *G is properly 3-colorable, where V(G) = arcs occurring
in a minimal dicut and two arcs are adjacent iff they share a minimal dicut.*

*Proof.* Each size-3 min-cut is a triangle in G. A proper 3-coloring makes every
edge bichromatic, hence every triangle rainbow, hence every min-cut colorful —
so each color class is a dijoin, and they are disjoint. Conversely 3 disjoint
dijoins color each size-3 min-cut rainbow, i.e. properly on the triangle's
edges, giving a proper 3-coloring of G. ∎

So **a τ=3 counterexample in this class is exactly a DAG whose size-3 min-cut
conflict graph has χ ≥ 4.** This is the concrete, checkable target. When some
minimal cuts exceed size 3 the equivalence loosens (large cuts add
weaker constraints), and we fall back to the exact SAT/ILP packer.

The reduction was validated on **every** τ≥3 DAG at n≤7 (387,032 instances):
`pack3(SAT) == 3-colorable(conflict graph)` held with **0** violations.

## 2. Realizability — what obstruction hypergraphs a DAG can present

The value of the reduction is that not every conflict graph is realizable. The
constraint is a **lattice/modularity** law on dicuts.

**Modularity Lemma.** *For any two down-sets A, B of a DAG: (i) there is no arc
between A∖B and B∖A in either direction; (ii) as multisets of arcs,*
`δ⁺(A) ⊎ δ⁺(B) = δ⁺(A∩B) ⊎ δ⁺(A∪B)`.
(A∩B, A∪B are again down-sets.) The cut function is thus **modular** — not
merely submodular — on crossing pairs.
*Verified: 0 violations over 97,233 crossing pairs; 0 cross arcs ever found.*

**Closure Corollary.** *If τ=3 and A, B are down-sets with |δ⁺(A)|=|δ⁺(B)|=3
that cross with A∩B, A∪B both nontrivial, then |δ⁺(A∩B)|=|δ⁺(A∪B)|=3.*
*Proof.* The two cut sizes sum to 6 (modularity); each is ≥ τ = 3. ∎
So the size-3 min-cut family is **closed under crossing meet/join** — it is the
image of a distributive sublattice of down-sets. This is the realizability
skeleton: any target conflict-triangle family must be consistent with such a
lattice. *Verified on τ=3 instances: every pair of size-3 cuts sharing ≥2 arcs
collapses (meet-cut equals one of the two) — 16/16, 0 failures.*

## 3. No-go theorem for the sharpest obstruction (K4)

The cleanest χ≥4 witness is **K4**: four arcs a,b,c,d whose four 3-subsets are
all minimal dicuts. Then no 3 disjoint dijoins exist (rainbow on {a,b,c} and
{a,b,d} forces c,d the same color, killing rainbow on {a,c,d}). *Caveat that
guided the whole analysis:* the four triples are trivially realizable as an
**in-star** (four arcs into a common head) — but there τ=1, the triples are
non-minimal, and Woodall holds trivially. The real question is realizing them
**with τ=3**, where every size-3 dicut is automatically minimal.

**Theorem. The K4 pattern is unrealizable at τ=3.**

*Proof.* Suppose down-sets S_a,S_b,S_c,S_d give δ⁺(S_w) = {a,b,c,d}∖{w}.
1. **Every pair has nontrivial meet and join.** Any two of the four triples
   share exactly 2 arcs, say cuts of S_i, S_j share {x,y}. Both cuts contain
   x,y ⇒ their tails lie in S_i∩S_j (nonempty) and their heads lie outside
   S_i∪S_j (≠ V). So meet, join are nontrivial.
2. **Every pair collapses to comparable.** By the Closure Corollary the
   meet-cut has size 3. In the modularity decomposition it equals {x,y} plus
   exactly one further arc, forcing meet-cut = δ⁺(S_i) or δ⁺(S_j). Hence in the
   lattice of *distinct dicuts*, δ⁺(S_i) and δ⁺(S_j) are comparable.
3. **The four down-sets form a chain.** Pairwise comparable ⇒ a chain
   S₁ ⊂ S₂ ⊂ S₃ ⊂ S₄ (in cut order).
4. **Chain contiguity contradiction.** Along a chain, arc membership `x ∈
   δ⁺(Sᵢ)` = (`t_x ∈ Sᵢ` monotone ↑) ∧ (`h_x ∉ Sᵢ` monotone ↓), so each arc is
   in the cut for a **contiguous** run of the chain. In the K4 pattern each arc
   is absent from **exactly one** triple, so contiguity requires that omitting
   triple to sit at an **endpoint** of the length-4 chain. There are only 2
   endpoints but 4 arcs with 4 distinct omitting-triples — impossible. ∎

This rules out the entire K4 conflict-graph family as a τ=3 counterexample —
independent of the number of vertices. It explains why no search finds it.

## 3b. No-go for the hub-centered odd wheel (W₅, W₇, …)

Odd wheels are the χ=4 obstruction that is *not* a K4: a hub adjacent to an
odd induced cycle. The natural realization is **hub-centered** — a hub arc H and
rim arcs r₀,…,r_{m−1} (indices mod m) with every "pie slice" `{H, rᵢ, rᵢ₊₁}` a
size-3 min-cut, and no min-cut of the form `{H, rᵢ, rⱼ}` for non-consecutive
i,j (no "hub chord"). For odd m this presents an induced W_m, χ=4, hence would
refute Woodall.

**Theorem. The hub-centered odd wheel is unrealizable at τ=3.**

*Proof.* Let Tᵢ be a down-set with δ⁺(Tᵢ) = Cᵢ := {H, rᵢ, rᵢ₊₁}.
1. **Every pair of down-sets has nontrivial meet and join.** All Cᵢ contain H,
   so all Tᵢ contain tail(H) (meet ≠ ∅) and exclude head(H) (join ≠ V).
2. **Every pair Tₐ, T_b is comparable — else a hub chord appears.** Two slice
   cuts share H and possibly one rim arc. By the Closure Corollary both meet-cut
   and join-cut have size 3 and (modular identity) each contains H, and together
   they repartition the ≤4 non-shared rim arcs into two H-pairs. The only
   repartitions are: (a) the two original cuts — forcing Tₐ, T_b comparable; or
   (b) a cut `{H, rᵢ, rⱼ}` with i,j non-consecutive — a hub chord, excluded by
   hypothesis. So every pair is comparable.
   *(Verified: for size-3 cuts sharing exactly the arc H, meet-cut and join-cut
   are size 3, both contain H, and partition the other 4 arcs — 33/33 τ=3
   instances, 0 violations; the shared-2-arcs collapse — 16/16, 0 violations.)*
3. **Chain ⇒ contradiction.** Pairwise comparable ⇒ the Tᵢ form a chain. Along
   a chain each arc's cut-membership is a contiguous interval (§3, step 4). Rim
   arc rᵢ lies in exactly Cᵢ₋₁, Cᵢ, i.e. in cuts of exactly Tᵢ₋₁, Tᵢ; contiguity
   forces Tᵢ₋₁, Tᵢ **adjacent** in the chain order, for every i cyclically. A
   linear order in which every cyclically-consecutive pair is adjacent is
   impossible for m ≥ 3 (the wrap-around pair T_{m−1}, T₀ would be adjacent yet
   sit at opposite ends). ∎

So the entire hub-centered odd-wheel family — the natural W₅/W₇/… — is ruled out
at τ=3, at any size, by the same modularity machinery as K4. What this does *not*
yet cover: an induced odd wheel whose rim edges rᵢ—rᵢ₊₁ are realized by min-cuts
that do **not** pass through the hub (`{rᵢ, rᵢ₊₁, g}`, g ≠ H). That residual case
is the sole remaining gap for the size-3-pure class.

**Empirical closure of the gap for small n.** Over all simple DAGs with n ≤ 7:
the conflict graph's **clique number ω is always ≤ 3** (never a K4-subgraph, not
merely no K4-pattern), even though a single arc can lie in up to **12** size-3
min-cuts (hubs are abundant); and χ ≤ 3 in every one of the 387,032 τ≥3
instances. Abundant hubs never assemble into an odd wheel — consistent with the
theorem.

## 3c. The residual, correctly scoped — and its barrier

**What actually matters is χ ≤ 3, not perfection per se.** A bare induced odd
hole C₅ has χ = 3, a *valid* packing — it is harmless in isolation. Assuming
ω ≤ 3 (observed throughout; see below), a conflict graph with χ ≥ 4 is
**imperfect**, so by the Strong Perfect Graph Theorem it contains an induced
**odd hole or odd antihole**, wired into a 4-chromatic configuration. The
4-critical graphs with ω ≤ 3 are: the **odd wheels** W₅, W₇, … (odd hole + a
dominating vertex — smallest is W₅), the **odd antiholes** C̄₇, C̄₉, … (χ=4,
ω=3), and larger 4-critical graphs built from these. The residual for the
size-3-pure class is therefore: *can a τ=3 DAG realize any such 4-chromatic
conflict graph?* We attacked the smallest and most natural — the odd wheel:

> Can the size-3 min-cut conflict graph of a τ=3 DAG contain an induced **odd
> wheel** whose rim and/or spoke edges are realized by min-cuts using *auxiliary*
> third arcs (rim cut `{rᵢ,rᵢ₊₁,gᵢ}`, spoke cut `{H,rᵢ,zᵢ}`, gᵢ,zᵢ ∉ wheel)?

The hub-centered theorem (§3b) kills the case where those auxiliary arcs are
absent (rim/spoke cuts pass through the wheel). The open case is precisely when
auxiliary arcs are present — and modularity shows they are **forced**:

**Barrier Proposition (auxiliary arcs are essential and their absence is fatal).**
*In a τ=3 DAG, take two consecutive size-3 rim cuts Rᵢ=`{eᵢ,eᵢ₊₁,gᵢ}`,
Rᵢ₊₁=`{eᵢ₊₁,eᵢ₊₂,gᵢ₊₁}` sharing exactly eᵢ₊₁, with nontrivial meet/join. By
modularity the meet-cut and join-cut are size 3, contain eᵢ₊₁, and repartition
{eᵢ,gᵢ,eᵢ₊₂,gᵢ₊₁} into two eᵢ₊₁-pairs. The only options are:*
1. *the two originals ⇒ Rᵢ, Rᵢ₊₁ comparable;*
2. *the pair {eᵢ,eᵢ₊₂} ⇒ a new cut `{eᵢ,eᵢ₊₁,eᵢ₊₂}` = a **rim chord** (kills the
   induced odd hole — no longer a hole);*
3. *a **mixed** pair {eᵢ,gᵢ₊₁}, {gᵢ,eᵢ₊₂} ⇒ new non-chord cuts
   `{eᵢ,eᵢ₊₁,gᵢ₊₁}`, `{eᵢ₊₁,gᵢ,eᵢ₊₂}`.*
*Only option 3 sustains an induced odd hole, and it **requires** the auxiliary
arcs gᵢ, gᵢ₊₁ to be distinct and available as mixing partners at every rim step
(and, symmetrically, the zᵢ at every spoke step). If any consecutive pair lacks
such a distinct mixing arc, option 1 fires; forcing option 1 at every step makes
all rim down-sets comparable — a chain — whose contiguity contradicts the odd
cycle (§3b, step 3).* ∎

**Consequence.** A τ=3 odd-wheel counterexample cannot be "lean": it must carry a
whole matching of distinct auxiliary arcs, each entering as the third element of
a rim/spoke cut *and* surviving as a genuine min-cut member under all further
modular closures. Each option-3 step also *spawns* the new cuts in (3), which
re-enter closure with every other cut — so the size-3 cut family must be closed
under an expanding system of meet/join operations while (a) never producing a rim
chord, (b) never producing a K4-pattern (§3, impossible) or a hub-centered slice
(§3b, impossible), and (c) keeping τ=3. This is a tightly over-constrained fixed
point. We could neither satisfy it in any construction nor yet prove it
unsatisfiable — this is exactly where the genuine difficulty of τ=3 concentrates.

**Status of the residual:** empirically empty (no χ≥4 conflict graph in 387,032
exhaustive n≤7 instances or ~660k targeted/random instances to n=13), reduced to
a sharp over-constrained closure condition, but **not** closed by proof. It is
the honest frontier.

**Perfection census (n≤7).** Across all 147,978 conflict graphs with ≥5
vertices: **0 induced odd holes, 0 induced odd antiholes** — so by the Strong
Perfect Graph Theorem every one is **perfect**, giving χ = ω ≤ 3 directly. (The
odd holes are not merely harmless — they do not even occur; the conflict graphs
are more structured than perfection requires.) This is the empirical form of the
strengthened conjecture "the size-3 min-cut conflict graph is perfect."

## 3d. Abstract modular-cut-family decision procedure (`tau3_abstract.py`)

**Goal & soundness.** A vertex-free SAT decision for realizability, so that
UNSAT would be a size-independent no-go. The modular identity for a 0/1 function
on a finite distributive lattice L is *exactly* the indicator of a lattice
**interval** [lo,hi]. A DAG gives L = down-sets and each arc e=(u,v) the interval
{T: u∈T, v∉T}. Dropping the special endpoint shape (arcs = *arbitrary* intervals)
is a **necessary-only relaxation**: DAG ⇒ interval model, so **UNSAT ⇒ genuine
unrealizability**; SAT ⇒ inconclusive. We enumerate L as the down-sets of a
poset on k points (Birkhoff — all L with ≤k join-irreducibles) and SAT-search
arc intervals realizing the target cut family with τ=3 and the induced-wheel
exclusions. Every model is re-checked independently, including a direct
full-modularity test `cut(A)⊎cut(B)=cut(A∧B)⊎cut(A∨B)` over *all* pairs.

**A soundness bug, found by the negative control and fixed.** The first encoder
returned SAT on the K4 pattern (proven unrealizable, §3) — because it allowed an
arc's region to contain ⊥ or ⊤. In any digraph δ⁺(∅)=δ⁺(V)=∅, so **no arc lies
in the cut of a trivial element**; its absence let two cuts sharing 2 arcs dump
the shared arcs into cut(⊥) and dodge the collapse step of the §3 proof. Adding
the constraint "region ⊆ nontrivial elements" fixed it. **After the fix the
encoder reproduces both proven theorems:** K4 → UNSAT and hub-centered W5 →
UNSAT, while a genuinely realizable single 3-cut → SAT. This is the validation
that the model is now a sound necessary relaxation.

**Result.** The auxiliary-arc residual **W5 is UNSAT over all 406 lattices with
≤5 join-irreducibles** (no verified SAT), as are both controls.

**The honest limitation — why this is *not* the vertex-independent jackpot.**
The join-irreducibles of the down-set lattice are exactly the DAG's vertices, so
**k = vertex count**. This procedure is therefore vertex-*bounded*, not
vertex-*independent*, and k≤5 sits *below* the exhaustive n≤7 already in hand.
Pushing k≥8 (where it would exceed exhaustive) is infeasible here: the poset
count and the O(|L|³) convexity clauses explode. So the abstract SAT is a
**cross-check** (an independent method, covering arbitrary-interval arcs ⊇
multigraphs, that reproduces the K4 and hub-wheel theorems and finds no W5), not
a new theorem. Its deeper lesson: *modularity alone is inherently indexed by the
vertices* — the interval relaxation cannot separate the problem from vertex
count, which is why the genuinely size-independent no-gos (§3, §3b) had to use
the finer chain/contiguity structure rather than modularity in the abstract.

## 4. Constructions tried and results

| construction | outcome |
|---|---|
| Exhaustive simple DAGs n≤7 (387,032 τ≥3) | 0 χ≥4 conflict graphs; reduction holds 387,032/387,032; 0 K4 patterns; 0 packing failures |
| Random simple DAGs n≤12 (171,639 τ≥3) | 0 hits |
| Random multigraph/capacity DAGs n≤10 (80,811 τ≥3) | 0 hits |
| Twisted-prism / cyclic-cut "rings" (width 3–5) | all collapse to **τ≤2** — cross arcs shrink cuts; never reach τ=3 |
| K4-pattern targeted detector (all sizes) | only ever fires at τ=1 (in-star, non-minimal); never at τ≥3 |

Across **~639,000** τ=3-focused instances the size-3 conflict graph was
**always 3-colorable**; not one instance even *presented* a χ≥4 conflict graph
that larger cuts had to rescue. Every "interesting" candidate was auto-confirmed
against the independent ILP; 0 solver disagreements.

**Near-misses.** None in the strong sense (no χ≥4 conflict graph appeared at
all). The relevant tension surfaced structurally instead: attempts to install
cyclic (wheel-like) overlap of size-3 cuts either (a) collapse the cut size
below 3 — the ring constructions — or (b) get flattened by the Closure
Corollary, which forces overlapping size-3 cuts to be comparable rather than
genuinely crossing.

## 4b. The exact class boundary

Two nested targets should be kept distinct:

- **Size-3-pure class:** DAGs with τ=3 in which *every* inclusion-minimal dicut
  has size **exactly 3**. Here the Reduction Theorem is an *iff*: 3 disjoint
  dijoins ⇔ conflict graph is 3-colorable. A counterexample in this class is
  *exactly* a realizable conflict graph with χ≥4.
- **General τ=3:** minimal dicuts may have size >3. A size-`s` minimal dicut
  imposes only the weaker constraint "contains all 3 colors" (a 3-uniform-style
  *covering* condition, not a rainbow triangle). The clean graph-coloring
  reduction weakens to a **hypergraph** condition: partial-3-color the arcs so
  every minimal dicut is colorful. Larger cuts are *easier* to satisfy (more
  arcs, more slack), so intuition and all data say they only help; but the exact
  ⇔ with graph 3-colorability holds only in the size-3-pure class. Our SAT/ILP
  packer is exact for both and shows no failure anywhere.

The structural theorems (K4, hub-wheel) live in the size-3-pure class; the
exhaustive/random searches cover general τ=3 (all cut-size profiles).

## 5. Honest assessment

- **Ruled out (proven, size-independent):** the **K4** obstruction and the
  **hub-centered odd wheel** W₅, W₇, … — the two natural χ=4 witnesses (with and
  without a 4-clique). Both proofs rest only on the Modularity Lemma (a clean,
  verified identity) + a chain-contiguity count.
- **Ruled out (exhaustive, n≤7):** *every* χ≥4 conflict graph — 387,032 τ≥3
  DAGs, ω(conflict) ≤ 3 throughout, and **0 induced odd holes AND 0 odd
  antiholes** across 147,978 conflict graphs (≥5 verts) ⇒ all **perfect** (SPGT)
  ⇒ χ = ω ≤ 3. Plus 0 χ≥4 in ~660k targeted/random simple+multigraph DAGs to
  n=13. Zero packing failures anywhere; 0 SAT/ILP disagreements.
- **Residual correctly scoped (§3c):** the only opening for χ≥4 in the
  size-3-pure class is an induced **odd wheel** mediated by auxiliary third-arcs
  in its rim/spoke cuts (bare odd holes are χ=3, harmless, and empirically absent
  anyway). The Barrier Proposition shows those auxiliary arcs are *forced* and
  spawn further cuts that must close up without ever creating a rim chord, a
  K4-pattern, or a hub slice — an over-constrained fixed point we could neither
  realize nor yet refute.
- **Abstract SAT decision (§3d):** a sound necessary-only relaxation (validated
  by reproducing the K4 and hub-wheel no-gos as UNSAT) finds the auxiliary-arc W5
  UNSAT for all lattices with ≤5 join-irreducibles. But join-irreducibles = DAG
  vertices, so this is vertex-*bounded* (k≤5, below exhaustive n≤7), a cross-check
  rather than a new theorem; modularity alone cannot be decoupled from vertex
  count. The vertex-independent jackpot was **not** achieved by this route.
- **Strengthened conjecture (well supported):** the size-3 min-cut conflict
  graph is **perfect**. Perfection ⇒ χ = ω ≤ 3 ⇒ Woodall for the entire
  size-3-pure class. A proof of perfection (or directly, no realizable odd wheel)
  via the modular-closure lattice structure would settle the class.
- **Sole remaining gap:** an induced odd wheel whose *rim* edges are realized by
  min-cuts **not** through the hub (`{rᵢ,rᵢ₊₁,g}`, g≠H). The hub-wheel theorem
  closes the through-hub case; this residual is the only opening left, and no
  instance of it survived any search.

**Bottom line.** τ=3 Woodall reduces cleanly to: *is every realizable size-3
min-cut conflict graph 3-colorable?* The realizability constraint is the
**distributive-lattice modularity** of dicuts (cut function is modular, not just
submodular, on crossing down-sets). That constraint **provably** destroys both
the K4 and the hub-centered odd-wheel obstructions, empirically destroys *every*
χ≥4 obstruction to n=7 (ω≤3, and every conflict graph perfect: no odd hole, no
odd antihole) and in ~660k targeted instances to n=13, and reduces the open part
to one sharply-scoped case: an auxiliary-arc-mediated odd wheel whose forced
extra cuts must close up without ever spawning a rim chord, a K4-pattern, or a
hub slice. The natural finish is a proof that the conflict graph is always
perfect — the first infinite slice of τ=3 settled by structure rather than
search. **No counterexample found; the conjecture stands, now with a structural
mechanism — modular closure — explaining why τ=3 resists refutation, and the
open part compressed to a single over-constrained fixed-point condition.**

## Files
- `verifier.py` — SAT (Glucose) + ILP (CBC) packer, 33/33 self-tests (unchanged).
- `tau3_theory.py` — minimal dicuts, conflict graph, 3-colorability, K4 detector,
  reduction validator (`analyze`, `exhaustive_analyze`).
- `tau3_hunt.py` — random/multigraph hunt for χ≥4 / K4 realizations.
- `tau3_wheel.py` — hub-biased odd-wheel hunt; conflict-graph ω, χ, arc cut-degree.
- `tau3_bigwheel.py` — heavy targeted odd-wheel search n=8–13 (auxiliary-arc structure).
- `tau3_abstract.py` — abstract modular-cut-family SAT decision (§3d); validated by
  reproducing K4 → UNSAT and hub-wheel → UNSAT; independent modularity re-check.
- `perf_check.py` — induced-odd-hole detector over all n≤7 τ=3 conflict graphs.
- `residual_census.py` — odd hole + odd antihole + χ census (perfection test) n≤7.
- `verify_hub.py` — verifies the hub-case modularity split (share-exactly-1-arc).
- `results/tau3_n7.log` — exhaustive n=7 sweep (387,032 τ≥3; all clean).
- `results/residual_census.log` — 147,978 conflict graphs: 0 odd holes, 0 odd
  antiholes, 0 χ≥4 (all perfect).
- `results/tau3_rand_s*.log`, `results/tau3_multi_s*.log`,
  `results/tau3_wheel_s*.log`, `results/tau3_bigwheel.log` — random / targeted sweeps.

## Verified structural facts (this session)
- Modularity identity `δ⁺(A)⊎δ⁺(B)=δ⁺(A∩B)⊎δ⁺(A∪B)`: 0 violations / 97,233 crossing pairs.
- Closure collapse (share ≥2 arcs ⇒ comparable): 16/16, 0 violations.
- Hub split (share exactly 1 arc ⇒ two size-3 H-cuts partitioning the other 4): 33/33.
- Reduction `pack3(SAT) ⇔ 3-colorable`: holds on all 387,032 τ≥3 DAGs at n≤7.
- ω(conflict) ≤ 3; **0 odd holes, 0 odd antiholes ⇒ perfect** across n≤7 (147,978 graphs).
