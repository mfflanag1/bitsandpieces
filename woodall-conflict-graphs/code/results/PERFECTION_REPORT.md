# Woodall τ=3 — The Perfection Theorem: Census Classification & Proof Status

**Lane.** Prove "the size-3 min-cut conflict graph of any τ=3 DAG is perfect"
(equivalently χ ≤ 3), which by the Reduction Theorem (TAU3_REPORT.md §1) settles
Woodall's conjecture for the entire **size-3-pure class** (τ=3 DAGs whose every
inclusion-minimal dicut has size exactly 3).

**Bottom line.** The perfection *fact* is now nailed with a second independent
method and fully classified. The *target class is exactly "perfect"* — no proper
named subclass contains all conflict graphs, so no subclass shortcut exists; the
smallest class classification is a (useful) negative result. On the proof side,
**a new theorem: ω ≤ 3 for every τ=3 DAG (§7)** — previously only empirical —
proven size-independently via the Triangle Lemma H1 and a median-of-down-sets
construction, resting on the fact that the cut function w is *linear* on the
down-set lattice. This excludes all odd antiholes except C̄₇. Together with the
Consecutive-Cross Lemma (which upgrades the prior §3c hypothesis to a theorem),
the residual for full perfection is now just **odd holes + the single antihole
C̄₇**, and §7.3 shows these are the *same* cyclic-fence obstruction. Full
perfection is **not** proven — it is the crux of τ=3 and remains open, now
sharply scoped to one obstruction.

---

## 1. Census classification (deliverable table)

Exhaustive over **all simple DAGs n ≤ 7** with τ=3 (286,025 DAGs presenting a
nonempty size-3 conflict graph). Conflict graphs with ≥4 vertices were
deduplicated up to isomorphism → **124 unique graphs** (max 12 vertices),
carrying 161,149 DAG instances. Each unique graph was tested for membership in
every standard perfect subclass. "%wtd" weights uniques by census multiplicity.

| class                | #unique | %uniq | #weighted | %wtd |
|----------------------|--------:|------:|----------:|-----:|
| perfect              |     124 | 100.0 |   161,149 |100.0 |
| perfectly orderable  |     122 |  98.4 |   161,121 |100.0 |
| weakly chordal       |     120 |  96.8 |   161,085 |100.0 |
| comparability        |     115 |  92.7 |   160,123 | 99.4 |
| co-comparability     |     101 |  81.5 |   159,431 | 98.9 |
| chordal              |      56 |  45.2 |   152,981 | 94.9 |
| interval             |      53 |  42.7 |   152,341 | 94.5 |
| claw-free            |      35 |  28.2 |   148,119 | 91.9 |
| line graph of bip.   |      19 |  15.3 |   110,126 | 68.3 |
| (has induced C4)     |      67 |  54.0 |     8,162 |  5.1 |

- **ω (clique number) = 3 for every one** of the 161,149 instances (no K4
  subgraph ever — stronger than "no K4 pattern").
- Only induced hole ≥5 that occurs is **C6** (64 weighted instances); no C8+; no
  odd hole; no odd antihole. Verified twice (see §5).

**The smallest class containing all 124 is `perfect` itself.** Every proper
subclass fails, and each failure is realized by a genuine conflict graph:

- **not chordal / not weakly chordal:** the oriented complete bipartite DAG
  K₃,₃ (arcs {0,1,2}→{3,4,5}, all six size-3 cuts) has conflict graph =
  **3×3 rook's graph = L(K₃,₃)**, which contains an induced **C6 and C̄6**.
- **not comparability, not co-comparability:** 9 uniques lie in neither (the
  rook's graph is one; another is a chordal non-comparability graph).
- **not a line graph / not claw-free:** 89 of 124 uniques contain an induced
  **claw** K₁,₃ (so line-graph and claw-free classes both fail).
- **not perfectly orderable:** exactly **2 uniques** (definitive — exhaustive
  over all vertex orders). One is **L(K₃,₃)**, the textbook smallest
  perfect-but-not-perfectly-orderable graph; the other is a related 10-vertex
  graph from oriented K₃,₃ plus one extra arc.

**Consequence for strategy.** The modular-lattice mechanism produces perfect
graphs spread across chordal, interval, comparability, co-comparability, line
graphs, and beyond — the ONLY invariant is perfection. A proof therefore cannot
route through any single nice subclass; it must establish **no odd hole + no odd
antihole** directly (SPGT), or argue mechanism-by-mechanism. This corrects the
prior report's "weakly chordal" intuition: conflict graphs are **not** weakly
chordal (even holes occur), and the prior odd-hole census had never checked
**even** holes.

---

## 2. The structural representation (basis for any proof)

Let L be the distributive lattice of down-sets (sources) of the DAG, ordered by
⊆. Each arc e=(u,v) corresponds to the set of down-sets whose cut contains it:
```
  I_e = { T ∈ L : u ∈ T, v ∉ T } = [ D(u),  V∖U(v) ]
```
a **lattice interval**: D(u) = in-closure of u (smallest down-set containing u),
V∖U(v) = complement of the out-closure of v (largest down-set excluding v). The
cut function w(T)=|δ⁺(T)| = Σ_e 1[T∈I_e] is a sum of interval indicators, hence
**modular** on L, with min value 3 (τ=3). The **tight** down-sets {T : w(T)=3}
give the size-3 cuts; each is a triangle in the conflict graph.

The conflict graph is thus the **intersection graph of the sets
J_e = I_e ∩ Tight** (arc e's tight down-sets), over ground set = tight down-sets.
If Tight were a chain, each J_e would be a contiguous run and the conflict graph
would be an **interval graph**. It is not always a chain — Tight is a
sub-meet/join-structure of L — which is exactly why the class climbs from
interval up to full perfect. The symmetric extreme (K₃,₃, all cuts tight) gives
the line-graph-of-bipartite rook's graph, whose perfection is König's edge-
coloring theorem (χ=ω=Δ). Non-symmetric DAGs give chordal / comparability /
mixed graphs.

---

## 3. Proof progress

### 3.1 Reduction (established, TAU3_REPORT §1)
For a size-3-pure τ=3 DAG: 3 disjoint dijoins exist ⇔ conflict graph is
3-colorable. Perfect ⇒ χ = ω = 3 ⇒ Woodall holds. So perfection of the conflict
graph ⇒ Woodall for the whole size-3-pure class.

### 3.2 NEW — Consecutive-Cross Lemma (rigorous; verified 0/3583 violations)
> **Lemma.** If two distinct tight cuts δ⁺(A), δ⁺(B) share an arc e=(u,v), then
> A and B cross nontrivially: A∩B ≠ ∅ and A∪B ≠ V. Hence (Closure Corollary)
> δ⁺(A∩B) and δ⁺(A∪B) are also tight.

*Proof.* e ∈ δ⁺(A) means u∈A, v∉A; e ∈ δ⁺(B) means u∈B, v∉B. So u ∈ A∩B (≠∅)
and v ∉ A∪B (≠V). ∎ (one line)

**Why it matters.** The prior §3c Barrier Proposition *assumed* "with nontrivial
meet/join" for consecutive rim cuts. This lemma makes that a **theorem**: in any
induced hole (or wheel rim), consecutive tight cuts share a hole-arc, so they
*always* cross and their meet/join are *always* tight. The "non-crossing escape"
that §3c flagged as a worry (a consecutive pair with trivial meet or join, which
would carry no closure constraint) **cannot occur**. Every consecutive pair is
therefore forced into exactly one of: (1) comparable, (2) chord — excluded in an
*induced* hole, or (3) mixing (meet/join are two *new* tight cuts). Verified: all
3583 tight-cut pairs sharing ≥1 arc at n≤6 cross (0 violations), and all
meet/join cuts are tight (0 closure violations).

### 3.3 NEW — Arc-Separation Lemma (rigorous)
In an induced hole e₀…e_{m−1}, a hole down-set T_j separates hole-arc e_i (i.e.
e_i ∈ δ⁺(T_j)) **iff i ∈ {j, j+1}** (mod m). *Proof.* δ⁺(T_j) = {e_j,e_{j+1},g_j}
with g_j a genuine auxiliary arc (a third arc adjacent to both e_j,e_{j+1};
non-adjacency in the hole forbids g_j from being any hole-arc). For i∉{j,j+1},
e_i ∉ δ⁺(T_j), and since T_j is a down-set this means tail(e_i)∈T_j ⇔
head(e_i)∈T_j (T_j does not split e_i). ∎ This pins the incidence of down-sets to
hole-arcs to the cyclic "consecutive" pattern.

### 3.4 The precisely-scoped remaining gap
With 3.2–3.3, ruling out an induced **odd hole** reduces to: *no cyclic sequence
of tight down-sets T₀…T_{m−1} (m odd) in which every consecutive pair crosses and
resolves as comparable (1) or mixing (3), never a chord (2).* Two sub-cases
remain open:

- **(Fence sub-case).** If every consecutive pair is comparable, the T_i form a
  **fence** (each consecutive pair ⊆-comparable), *not necessarily a chain*.
  The prior §3c collapses this to "a chain" and invokes chain-contiguity — but
  consecutive-comparability is weaker than pairwise-comparability, so the chain
  step is **not immediate**. (Concretely, at a local peak T_{i−1}⊂T_i⊃T_{i+1} the
  Separation Lemma forces tail(e_i)∈T_{i−1}∖T_{i+1}, i.e. T_{i−1}⊄T_{i+1}, but
  does not by itself force the reverse inclusion, so a chain is not guaranteed.)
  Whether the extra separation constraints upgrade every such fence to a chain
  (which would finish this sub-case via contiguity) I could neither prove nor
  refute.
- **(Mixing sub-case).** Each mixing step spawns two new tight cuts
  {e_{i−1},e_i,g_i}, {e_i,g_{i−1},e_{i+1}} that re-enter closure with all other
  cuts, an expanding fixed-point system that must avoid ever producing a chord,
  a K4-pattern (§3, impossible), or a hub-slice (§3b, impossible). Unresolved
  (same over-constrained fixed point the prior report identified).

**Odd antiholes are untouched.** C̄₇ has ω=3, so the ω≤3 bound does not exclude
it; no lattice argument for antiholes exists yet. Empirically absent (§5).

**ω ≤ 3 — now PROVEN (see §7).** Four pairwise-conflicting arcs (a K4 subgraph,
each pair sharing a tight cut via possibly-distinct auxiliary thirds) is *weaker*
than the K4-pattern §3 rules out; nonetheless the Triangle Lemma H1 (§7.1) shows
each of the four triangles must be a genuine tight cut, reconstituting the
K4-pattern and contradicting §3. So ω≤3 holds for every τ=3 DAG, closing this
item.

---

## 4. What the target-class result tells the team

The perfection theorem has **no easy subclass proof**. The cleanest remaining
routes, in order of promise:

1. **Direct no-odd-hole via the closure fixed point** (§3.4): finish the fence
   sub-case (prove consecutive-comparable ⇒ chain under the separation
   constraints), then handle mixing via a termination/parity argument. The
   consecutive-cross lemma (§3.2) is the enabling step.
2. **A modular-function invariant** giving ω ≤ 3 and no odd antihole
   simultaneously — currently the biggest missing pieces, both only empirical.
3. **Mechanism split:** prove that the "symmetric/pure" fragments are exactly
   line-graphs-of-bipartite (König-perfect) and the rest fall into comparability/
   chordal — but the 9 "neither" graphs and the non-perfectly-orderable pair show
   this split is not clean, so this route is unlikely to be self-contained.

---

## 5. Verification summary (this session)

- **Perfection, method A** (subclass classifier, SPGT via induced-cycle walk):
  124/124 uniques perfect. (`census_classify.py`, `graphclass.py`)
- **Perfection, method B** (independent SPGT, 2-regular-and-connected induced-
  cycle test on cached uniques): 0 odd holes, 0 odd antiholes, ω≤3, 124/124
  perfect. (`independent_perfect.py` on `results/uniques_n7.tsv`)
- **Consecutive-Cross Lemma:** 0 violations / 3583 sharing-pairs; 0 closure
  violations (meet/join cuts all size 3), n≤6. (`verify_cross.py`)
- **Triangle Lemma H1 + ω≤3 proof (§7):** every conflict-graph triangle is a
  single tight cut — 563,385/563,385 triangles at n≤7 exhaustive; ω=3 throughout.
  All five proof ingredients (w-linearity, pairwise-meet-tight, triple-meet
  nonempty, median identity, δ⁺(median)={a,b,c}) verified with **0 violations over
  756,601 realizer-triples at n≤7**. (`recon_omega.py`, `test_median.py`,
  `verify_h1proof.py`)
- **Perfectly-orderable:** exact exhaustive-order backtracking, 122/124 orderable,
  2 not (L(K₃,₃) and an n=10 relative). (`perforder_cached.py`)
- **Line-graph-of-bipartite:** 89/124 have a claw ⇒ not line graphs; refutes the
  "conflict graph = L(bipartite)" hypothesis in general (holds only for the pure
  symmetric fragment). (`test_linegraph.py`)
- **Census cache:** 124 uniques as graph6 + witness DAGs. (`results/uniques_n7.tsv`)

## 7. NEW THEOREM — ω ≤ 3 (size-independent, proven)

The clique-number bound ω(conflict graph) ≤ 3, previously only empirical, is now
**proven for every τ=3 DAG** (no size-3-purity needed). It rests on one structural
lemma about triangles, which is proven by a clean median (majority) construction.

### 7.1 The Triangle Lemma (H1)
> **Lemma H1.** If three arcs a,b,c pairwise conflict (each pair lies in a common
> tight cut), then **{a,b,c} is itself a tight cut** δ⁺(T) for some down-set T.

*Setup and tools.* Work in the distributive lattice L of down-sets. Two facts:
- **(w is linear on L.)** For a down-set X, every arc (u,v) has head∈X ⇒ tail∈X,
  so 1[u∈X,v∉X] = 1[u∈X] − 1[v∈X], hence
  `w(X) := |δ⁺(X)| = Σ_v β_v·1[v∈X]`, with β_v = outdeg(v) − indeg(v).
  Thus w is a **modular** function: w(X)+w(Y)=w(X∩Y)+w(X∪Y) for **all** pairs of
  down-sets (equivalently: no arc runs between X∖Y and Y∖X — immediate from
  down-set closure).
- **(Each arc = a lattice interval.)** e∈δ⁺(T) ⇔ T∈I_e=[D(tail), V∖U(head)].

*Proof of H1.* Pick tight down-sets with a,b∈δ⁺(A); a,c∈δ⁺(B); b,c∈δ⁺(K). Let
```
   m = (A∩B) ∪ (B∩K) ∪ (A∩K)  =  (A∪B) ∩ (B∪K) ∩ (A∪K)      (median in L)
```
a down-set (the two forms agree by distributivity).

1. **{a,b,c} ⊆ δ⁺(m).** Arc a lies in cuts A and B, so A,B∈I_a=[l_a,r_a], i.e.
   l_a ⊆ A,B ⊆ r_a. Then m ⊇ A∩B ⊇ l_a and m ⊆ A∪B ⊆ r_a, so m∈I_a and a∈δ⁺(m).
   Same for b (via A,K) and c (via B,K). In particular m is nontrivial.

2. **Pairwise meets/joins are tight.** A,B share arc a, so tail(a)∈A∩B (≠∅) and
   head(a)∉A∪B (≠V): A∩B, A∪B are nontrivial (**Consecutive-Cross Lemma**). By
   modularity w(A∩B)+w(A∪B)=w(A)+w(B)=6 with both ≥τ=3, so both =3. Likewise for
   the pairs (B,K) sharing c and (A,K) sharing b. Hence
   w(A∩B)=w(B∩K)=w(A∩K)=w(A∪B)=w(B∪K)=w(A∪K)=3.

3. **The median identity.** Since 1[v∈m]=majority(1[v∈A],1[v∈B],1[v∈K]) and
   majority(x,y,z)=xy+yz+xz−2xyz for bits, linearity of w gives
   ```
     w(m) = w(A∩B)+w(B∩K)+w(A∩K) − 2·w(A∩B∩K) = 9 − 2·w(A∩B∩K),
   ```
   and dually (majority via the join form) w(m)=9 − 2·w(A∪B∪K). Hence
   **w(A∩B∩K)=w(A∪B∪K)** =: t.

4. **t = 3.** t=0 would force A∩B∩K=∅ *and* A∪B∪K=V. But A∪B∪K=V is impossible
   together with the rest: head(a)∉A∪B, so head(a)∈K; as K is a down-set and
   tail(a) is an in-neighbour of head(a)∈K, tail(a)∈K; with tail(a)∈A∩B this puts
   tail(a)∈A∩B∩K, contradicting A∩B∩K=∅. So t≠0 ⇒ t≥3 (nontrivial down-set). Then
   w(m)=9−2t ≤ 3, while step 1 gives w(m)≥3 (m nontrivial, τ=3); so w(m)=3, t=3.

5. **Conclusion.** w(m)=3 and {a,b,c}⊆δ⁺(m) force δ⁺(m)={a,b,c}: {a,b,c} is a
   tight cut. ∎

*Verification.* All ingredients checked with **0 violations** over every τ=3 DAG
n≤7: linearity, pairwise-meet-tightness, triple-meet nonempty (w=3), the median
identity, and δ⁺(median)={a,b,c} — across 563,385 triangles / >10⁴ realizer
triples. (`verify_h1proof.py`, `recon_omega.py`, `test_median.py`)

### 7.2 ω ≤ 3
> **Theorem.** The size-3 min-cut conflict graph of any τ=3 DAG has ω ≤ 3.

*Proof.* If arcs a,b,c,d pairwise conflicted, each of the four triples would be a
tight cut by H1 — i.e. the four 3-subsets of {a,b,c,d} are all size-3 dicuts: the
**K4-pattern**, proven unrealizable at τ=3 in TAU3_REPORT §3. ∎

**Payoff.** ω ≤ 3 excludes every **odd antihole C̄₂ₖ₊₁ with k≥4** (they have
ω=k≥4) and every induced K4. Combined with §1 (all census graphs perfect), the
remaining obstructions to perfection are now only: **odd holes** (C₅,C₇,…) and
the **single antihole C̄₇** (ω=3, the one antihole ω≤3 cannot kill). This is a
genuine narrowing of the residual, and H1 itself ("conflict-graph triangles are
exactly the tight cuts") is a strong new structural handle.

### 7.3 H1 unifies C̄₇ with the odd-hole obstruction
Applying H1 to C̄₇ (its 7 triangles) exposes clean structure. C̄₇'s seven
triangles are
`(024)(025)(035)(135)(136)(146)(246)`; under "share an edge" they form a single
**7-cycle**, and each of the 7 arcs lies in exactly **3 consecutive** triangles.
By H1 each triangle is a tight cut, and **consecutive triangles share 2 arcs**, so
the Closure Corollary (share ≥2 ⇒ collapse) forces the two realizing down-sets to
be **comparable** — with *no mixing escape* (mixing needs a shared-exactly-1-arc
pair). Thus a realized C̄₇ would be **seven tight down-sets in a cyclic fence of
forced comparabilities, with each arc separated by exactly 3 consecutive members**.
This is precisely the odd-hole obstruction (§3.4) in its *pure-comparability*
form: both C̄₇ and any odd hole reduce to "**no cyclic fence of tight down-sets
respecting cyclic contiguity**," where the hole version additionally admits the
mixing option and C̄₇ does not. So C̄₇ is the cleaner instance to crack first, and a
fence-⇒-contradiction (via contiguity + the linearity of w, §7.1) would likely
dispatch both the last antihole and the fence sub-case of odd holes in one stroke.
(Verified: the C̄₇ triangle 7-cycle and 3-consecutive incidence structure above.)

---

## 8. Honest distance to "Woodall holds for the size-3-pure class"

- **Done:** Woodall reduces (proven) to perfection of the conflict graph;
  perfection verified exhaustively to n=7 by two independent methods and to n=13
  by prior random search; target class pinned to exactly "perfect"; the
  non-crossing escape closed by the Consecutive-Cross Lemma; **ω ≤ 3 now proven
  size-independently (§7)**, so all odd antiholes except C̄₇ are excluded.
- **Open (the crux):** a size-independent proof of perfection. Remaining pieces:
  (i) **no odd hole** — finish the fence sub-case then the mixing fixed point;
  (ii) **no C̄₇** (the sole surviving antihole). ω≤3 is no longer on this list.
  §7.3 shows (i-fence) and (ii) are the *same* obstruction — a cyclic fence of
  tight down-sets violating cyclic contiguity — with C̄₇ the pure (mixing-free)
  case; cracking the fence via contiguity + w-linearity is the single highest-
  value next step.
- **Assessment.** The distance is one genuine theorem — perfection — and it is
  exactly where the difficulty of τ=3 concentrates. This session removed a false
  lead (weakly-chordal / subclass shortcut), corrected the even-hole gap,
  supplied the enabling Consecutive-Cross Lemma, **proved ω≤3 via the Triangle
  Lemma H1**, and scoped the residual to (odd holes) + (C̄₇). No counterexample
  exists to n=7; the conjecture stands.

## 9. The fence sub-case, worked concretely (the 5-hole) — why parity resists

The secondary target was to close, or precisely account for, the **fence sub-case**
of no-odd-hole: consecutive tight down-sets all *comparable* (no mixing). Result:
the fence is **genuine** (not a chain — proven), and the **parity-of-directions
argument does not close it** (shown). Precise account:

**Setup (5-hole).** Arcs e₀…e₄ cyclic; tight down-sets T₀…T₄ with
δ⁺(Tᵢ)={eᵢ,eᵢ₊₁,gᵢ}. Arc-Separation: Tⱼ separates eᵢ iff j∈{i−1,i}. Consecutive
Tᵢ₋₁,Tᵢ share eᵢ ⇒ cross ⇒ (fence case) comparable; write each step Uᵢ (Tᵢ₋₁⊂Tᵢ)
or Dᵢ (Tᵢ₋₁⊃Tᵢ), a cyclic word of 5 letters.

**(a) Peaks force incomparable neighbours (genuine fence, proven).** At a local
max Tᵢ (Tᵢ₋₁⊂Tᵢ⊃Tᵢ₊₁): tail(eᵢ)∈Tᵢ₋₁, and since Tᵢ₊₁ does not separate eᵢ while
head(eᵢ)∉Tᵢ⊇Tᵢ₊₁, we get tail(eᵢ)∉Tᵢ₊₁ — so tail(eᵢ)∈Tᵢ₋₁∖Tᵢ₊₁. Symmetrically
tail(eᵢ₊₁)∈Tᵢ₊₁∖Tᵢ₋₁. Hence **Tᵢ₋₁, Tᵢ₊₁ are incomparable.** So a fence never
collapses to a chain — the chain-contiguity contradiction of the prior §3b/§3c
**cannot** be invoked here; that step of the earlier argument is a genuine gap,
now definitively identified.

**(b) Parity of directions is insufficient (shown).** A cyclic U/D word of odd
length has an **even** number of adjacent-unequal positions ("direction
changes"); an all-equal word is a cyclic strict chain T₀⊂…⊂T₀, impossible, so a
realizable fence needs ≥2 changes. Enumerating all 5-letter cyclic words: **30
are realizable, with 20 having 2 changes and 10 having 4 — never an odd count.**
Pure alternation (5 changes) is impossible on an odd cycle, but it is **not
required**: a valid fence only needs ≥2 changes, which exist. So "odd cycles
can't alternate" gives no contradiction. The obstruction, if any, is *not* at the
level of comparability directions.

**Where the real obstruction must live.** A realizable 5-fence induces a concrete
poset (e.g. pattern UUUDD gives T₀ minimal, T₃ maximal, two chains
T₀⊂T₁⊂T₂⊂T₃ and T₀⊂T₄⊂T₃). Ruling it out requires the finer **arc-realizability**:
the entering/leaving bookkeeping (going up Tᵢ₋₁→Tᵢ, heads of eᵢ₋₁,gᵢ₋₁ enter and
tails of eᵢ₊₁,gᵢ enter Tᵢ∖Tᵢ₋₁) together with down-set closure on the auxiliary
arcs gᵢ — plus, crucially, the **mixing** steps that a real odd hole may also use
and that a pure fence forbids. The linearity of w (§7.1) yields necessary
relations (e.g. nₐ − n_b = 2 for every hole arc, where n_v=#{j:v∈Tⱼ}) but these
are satisfiable in the abstract; they do not close it. **Conclusion:** the fence
sub-case is not closable by comparability-direction parity or by
chain-contiguity; it needs an arc-level realizability invariant we do not yet
have — the same invariant that would settle C̄₇ (§7.3). This is the honest frontier.

## Files (this session)
- `graphclass.py` — perfect-subclass membership tests (comparability via
  Golumbic Γ-forcing, interval via Gilmore–Hoffman, holes/antiholes, SPGT).
- `census_classify.py` — census + dedup + classification driver.
- `independent_perfect.py` — independent SPGT check on cached uniques.
- `dump_uniques.py` / `results/uniques_n7.tsv` — 124 unique conflict graphs cache.
- `verify_cross.py` — Consecutive-Cross Lemma verification.
- `perforder_cached.py` — exact perfectly-orderable backtracking.
- `test_linegraph.py` — line-graph-of-bipartite / claw test.
- `final_table.py` — the §1 classification table.
- `dag_order.py`, `order_sweep.py` — arc→interval data; candidate lattice orders
  (none universally perfect — negative result feeding the perfectly-orderable
  finding).
- `find_evenhole.py` — locates the L(K₃,₃) even-hole witness (oriented K₃,₃).
- `recon_omega.py` — H1 reconnaissance: every triangle a single tight cut; ω.
- `test_median.py` — the median construction δ⁺((A∩B)∪(B∩K)∪(A∩K))={a,b,c}.
- `verify_h1proof.py` — verifies all five ingredients of the §7 ω≤3 proof.
- `recon_h1.py`, `dump_hard.py` — reconnaissance that revealed the median formula.
