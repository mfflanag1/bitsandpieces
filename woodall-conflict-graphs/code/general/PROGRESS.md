# General (mixed-size) τ=3 Woodall — progress

Work dir: `woodall/general/`. Crash-resilient log; final deliverable SendMessage to `main`.

## Established facts (with sources)

**Frontier is size-3-purity, then ρ.** Size-3-pure τ=3 is fully solved two ways
(paper §sec:ghs Cor ghs-woodall via GHS 2022; §sec:acz Cor acz via ACZ ρ=0).
The open case is τ=3 **not** size-3-pure (paper Remark acz-scope).

**ACZ exact reach (arXiv:2202.00392, verified from PDF pages 1–3, results P1–P4):**
- P1: w=1 ⟹ a dijoin and a disjoint (τ−1)-dijoin (unconditional).
- P2: ρ∈{0,1} ⟹ equitable packing of size τ.
- P3: ρ=2 ⟹ packing of size τ.  (unit weights, τ=3 ⟹ 3 disjoint dijoins)
- P4: ρ=3, τ=3, w=**1** ⟹ three pairwise disjoint dijoins.
- "Best possible": P3 fails for ρ≥3 with general w; P4 fails for general w.
  But for UNIT weights P4 covers ρ=3.

ρ(3,D) = (1/3)Σ_v (β_v mod 3), β_v = outdeg−indeg; nonneg integer.

### FRONTIER THEOREM (clean assembly of ACZ):
**Unit-weight Woodall at τ=3 is open precisely for ρ(3,D) ≥ 4.** Equivalently a
minimum counterexample to unit Woodall at τ=3 has ρ ≥ 4. (P2 kills ρ≤1, P3 kills
ρ=2, P4 kills ρ=3; all for w=1.) Necessarily non-size-3-pure, since size-3-pure
⟹ every β_v ≡0 mod 3 ⟹ ρ=0 (paper Cor rho0). This SHARPENS the paper's
Remark acz-scope ("ρ need not vanish") to the exact layer ρ≥4.

## Polychromatic reduction — VERDICT: correct, but = GHS Remark 5.1 (not novel)

Claim: 3 disjoint dijoins ⟺ minimal-dicut hypergraph is polychromatically
3-colorable (every minimal dicut sees all 3 colors).
- Subtlety resolved: every non-empty dicut ⊇ some dibond (minimal dicut) —
  trivially, the non-empty dicuts under ⊆ are finite so each dominates a minimal
  one. So a coloring making every MINIMAL dicut polychromatic makes every dicut
  polychromatic ⟹ each color class hits every dicut ⟹ is a dijoin. Converse:
  color arc by which of 3 disjoint dijoins holds it (else arbitrary); each
  dijoin meets each minimal dicut ⟹ polychromatic. ✓ VERIFIED.
- Novelty audit: this is exactly GHS 2022 Remark 5.1 ("disjoint dijoins = a
  colouring in which every size-τ dicut is colourful"), already cited in the
  paper (§Packing as a partial colouring). The campaign's size-3 CONFLICT-GRAPH
  form (proper 3-coloring) is the size-3-pure specialisation. The mixed-size
  hypergraph (polychromatic) form is the natural general statement but NOT new.
  It is the correct lens; the value is connecting to cover-decomposition, not the
  restatement itself.

## Obstruction localization (NEW, clean)
For EVERY τ=3 digraph the minimum-dicut conflict graph is 3-colorable (paper Cor
ghs3col, from GHS). So in any τ=3 counterexample the obstruction lives ENTIRELY
in the size-≥4 minimal dicuts failing to be polychromatic — never in the size-3
structure. A minimum counterexample has: τ=3, ν=2, a minimal dicut of size ≥4,
and ρ ≥ 4.

## Augmentation angle (angle 1) — RESOLVED as a coupling phenomenon
- Clean sufficient condition (PROVEN, aug.py): if size-≥4 minimal dicuts are
  pairwise arc-disjoint and each has ≥3 arcs in no minimum dicut, GHS extends.
  BUT this is VACUOUS: 0/1182 mixed τ=3 instances satisfy it — large minimal
  dicuts overlap densely. So naive augmentation has ~zero coverage.
- Coupling test (couple.py): fix a GHS core coloring (rainbow on every size-3
  dicut), try to extend with free arcs to make large dicuts polychromatic.
  589/590 instances: EVERY sampled core coloring extends. 1/590: some proper
  core colorings do NOT extend (3 dijoins still exist via a different choice).
  Rigorous witness (n=9, m=17, τ=3, 3 dijoins exist): of 40 distinct proper GHS
  core-colorings only 14 extend, 26 FAIL (3 free arcs shared among 11 large
  dicuts). => "every GHS transversal triple extends" is FALSE; the choice of GHS
  transversals is COUPLED to large-dicut coverage. This is the precise reason a
  two-stage (GHS-then-extend) proof cannot work; the correct object is the
  coupled polychromatic 3-coloring of the FULL minimal-dicut hypergraph.

## ρ=4 THEOREM ATTEMPT (continuation)

### Literature novelty check (done FIRST): ρ=4 is genuinely open
ACZ sequels found — none proves exact unit τ=3 beyond ρ=3:
- "Approximately Packing Dijoins via Nowhere-Zero Flows" (Combinatorica 2025): 6-approx, not exact.
- "Dyadic Packing of Dijoins" (SIAM J Discrete Math): dyadic (1/2^k), not integral-disjoint.
- "A Min-Max Relation ... Weighted Chordal Digraphs" (arXiv:2501.10918, 2025): chordal underlying graph restriction.
- Abdi-Cornuéjols-Liu-Silina 2025 "Strongly..." : not ρ≥4 for general τ=3.
"prior to [ACZ] it was not even known whether 3 disjoint dijoins exist in an arbitrary digraph." So ρ=4, τ=3 unit is the open frontier. Attempt is novel.

### DIAGNOSIS: where ρ≤3 is used in ACZ, and what breaks at ρ=4
ACZ machinery (PDF pp.5-11, 1.2 + outline): reduce (Decompose-Lift-Reduce) to
sink-regular weighted (τ,τ+1)-bipartite digraphs. There are **τ·ρ sources of
weighted degree τ+1** ("excess" sources). Two matroids M0, M1 on ground set =
these τ·ρ excess sources, EACH OF RANK ρ(τ,D,w). Packing of size τ ⟸ ground set
partitions into τ common bases of M0, M1. M0 is strongly base orderable (SBO);
M1 may not be.
- P2 (ρ≤1): rank ≤1 matroids — trivial.
- P3 (ρ=2, any τ): rank-2 matroids; Stage 3 via Brualdi symmetric exchange + SBO of M0 (S1/admissible sets).
- P4 (ρ=3, τ=3): **rank-3 matroid M1 on τ·ρ = 9 elements.** Proof (Stage 4)
  studies M(K4)-restrictions in rank-3 matroids with ≤9 elements (Brualdi),
  proving the S2 decomposition (ground set = 1-admissible ⊔ (τ−1)-admissible with
  SBO restriction). The τ=3 hypothesis is what bounds the ground set to 9.
- **BREAK at ρ=4, τ=3: M1 becomes rank-4 on τ·ρ = 12 elements.** The finite
  rank-3/≤9-element M(K4)-restriction analysis no longer applies; the obstruction
  family grows (rank-4 non-SBO matroids, e.g. M(K5)-type / larger). This is the
  precise wall.

### SHARP diagnosis (from ACZ §6, pp.31-36) — the exact reduction P4 uses
P4's whole proof (Thm 6.8→6.9→6.10) reduces to **Lemma 6.7**: a matroid M on 9
elements whose ground set is partitioned into 3 rank-3 bases Q1,Q2,Q3 can be
RE-partitioned so that M|(Qi∪Qj) ≇ M(K4) for some pair. Then **Brualdi Lemma 6.6:
M(K4) is the UNIQUE matroid on ≤6 elements that is not strongly base orderable
(SBO)** ⟹ M|(Q1∪Q2) is SBO ⟹ Q1∪Q2 is a 2-admissible set with SBO M1-restriction,
Q3 admissible ⟹ **S2 (Thm 6.5)** gives 3 disjoint dijoins.
- **Why τ=3 specifically:** S2 splits active vertices into 1 admissible + (τ−1)
  admissible; the SBO chunk here is exactly Q1∪Q2 = 2 bases, so we need τ−1 = 2,
  i.e. τ=3. (For τ>3, ρ=3, leftover bases Q3..Qτ are not covered by this split.)
- **Exact ρ=4 wall:** with ρ=4 the bases have size 4, so M1|(Qi∪Qj) is a rank-4
  matroid on **8 elements**. SBO now fails for MANY matroids there (any with an
  M(K4)-minor, plus larger excluded minors — SBO is minor-closed but NOT
  M(K4)-minor-free-equivalent beyond 6 elements). Brualdi 6.6 classifies only
  ≤6-element non-SBO. So the needed "rank-4 Lemma 6.7" (choose the 3 bases of the
  12-element M1 so some pair-union restriction is SBO) is UNPROVEN and is exactly
  the missing step. This is the precise, localized obstruction.

### ρ=4 TARGET (concrete): Woodall for unit τ=3, ρ=4 holds iff every M1 arising
from a sink-regular (3,4)-bipartite digraph with 12 excess sources (rank-4
matroid on 12 elements, with SBO partner M0) admits a partition of its 12-element
ground set into 3 common bases of M0 and M1 (equivalently the S2 decomposition).
Attack: generate the canonical hard class (sink-regular (3,4)-bipartite, ρ=4)
and stress-test packing + inspect M1 for the rank-4 obstruction. [bipartite.py]

### Imbalance-profile case analysis (brief's angle 2) — COLLAPSES under reduction
The brief suggested case-analyzing ρ=4 imbalance profiles (Σ m_v=12 with m_v∈{0,1,2}:
2·6, 2·5+1·2, ...). Key observation: after Decompose-Lift-Reduce to the
sink-regular (τ,τ+1)-bipartite form, EVERY excess source has out-degree τ+1=4 so
m_v = (τ+1) mod τ = 1, and there are exactly τ·ρ = 12 of them. So the pre-reduction
profile freedom is HOMOGENIZED: all ρ=4 instances reduce to the SAME canonical
profile (12 excess sources, each m_v=1). The remaining degree of freedom is purely
the isomorphism type of the rank-4 matroid M1 on 12 elements. Profile case analysis
is therefore a red herring; the entire ρ=4 difficulty is the matroid M1.

### ρ=4 canonical-hard-class compute — 0 failures
bipartite.py (bipartite-specific dicut enumeration over source subsets, 2^#src not
2^n): 977 sink-regular (3,4)-bipartite ρ=4 instances (nsrc 12-14, 16-18 sinks,
~1000-1900 minimal dicuts each, max dicut size 23-24), all τ=3 verified, SAT-tested
for 3 disjoint dijoins: **0 Woodall failures.** This is direct evidence in the exact
ACZ-reduced class where the rank-4 M1 obstruction would live.

### ρ=4 attempt — honest outcome
Did NOT prove the ρ=4 theorem. Delivered instead: (a) confirmed novelty (open); (b)
reduced it EXACTLY to a rank-4 analog of ACZ Lemma 6.7 (choose 3 bases of the
12-element M1 so some pair-union M1|(Qi∪Qj) is SBO), the single missing step; (c)
identified the wall (Brualdi 6.6 classifies only ≤6-element non-SBO = {M(K4)};
rank-4-on-8 has a larger non-SBO family); (d) showed profile analysis collapses; (e)
0 failures over 977 canonical hard instances. Full proof needs the non-SBO rank-4
matroid classification on ≤8 elements — a bounded but real matroid project.

## Compute results (all runs clean; SAT+ILP verifier)
- Reduction cross-check: poly3(minimal dicuts) == pack3(all dicuts) on 637 τ=3
  instances (628 mixed-size, profiles up to sizes {3..32}), 0 disagreements.
  Validates the polychromatic reduction for MIXED sizes (campaign had only the
  size-3-pure conflict-graph form).
- Frontier: smallest τ=3 DAG with ρ=4 is n=7 for BOTH simple and multigraph =>
  campaign's exhaustive simple-DAG n≤7 census (387,032 τ≥3, 0 fails) already
  covers the entire ρ=4 layer at its minimum vertex count. ρ≥4 up to ρ=6,
  hundreds of instances (random + multigraph-biased), 0 Woodall failures.
- Files: gen.py, search.py, aug.py, couple.py; logs *_out.log.
