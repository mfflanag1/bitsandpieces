# C̄₇ Unrealizability at τ = 3, for all N — via a finite profile-lattice reduction

**Assignment.** Prove, for all N, the *degree-balance lemma* localized by the C̄₇
construction lane: that no finite DAG realizing the C̄₇ profile structure can have
out-degree ≥ 3 at every source *and* in-degree ≥ 3 at every sink. Closing this
would close C̄₇ (the last odd antihole with ω ≤ 3) unconditionally.

**Headline (two results, one negative one positive).**

1. **The degree-balance lemma as localized is FALSE.** The joint condition
   "every source has out-degree ≥ 3 and every sink has in-degree ≥ 3", imposed on
   the C̄₇ profile structure, is **UNSAT for N ≤ 19 but SATISFIABLE at N = 20**
   (verified, model exhibited below). So the source/sink degree conditions alone
   do *not* obstruct C̄₇: the obstruction genuinely needs interior down-sets. The
   report's "verified UNSAT for all 8 ≤ N ≤ 18" was correct as far as it went, but
   the pattern does not continue — the singleton/co-singleton restriction was a
   false shortcut.

2. **C̄₇ is nonetheless unrealizable at τ = 3 for every N — proved.** Replacing
   the dead shortcut with the correct, *N-independent* object: a finite reduction
   to placing the 7 cyclic window-drops in the Boolean lattice 2^{ℤ₇}. Every DAG
   D realizing the C̄₇ profile structure satisfies
   **min-dicut(D) ≤ min-dicut(H)**, where H is a finite digraph (≤ 14 vertices,
   7 arcs) built from the hole-arc profiles; and **min-dicut(H) ≤ 1 for every one
   of the 16⁷ placements** (exhaustive, N-independent). Hence every C̄₇-profile DAG
   has min-dicut ≤ 1, so C̄₇ has no realization at τ = 2 or τ = 3, for any N. This
   is *stronger* than the assigned lemma and it is the correct closure of C̄₇.

The corollary chain (§6) then gives: **no odd antihole occurs in the size-3
min-cut conflict graph of any τ = 3 DAG.**

---

## 1. The model, taken exactly from `c7_exact.py`

The construction lane reduces "C̄₇ realizable at τ = 3 on N vertices" to a pure
statement about **profiles** (`c7_exact.py`, docstring + `_build_base`). Fix
ℤ₇ = {0,…,6} and the seven cyclic **windows** W_s = {s, s+1, s+2} (indices mod 7).

A *realization* is a simple DAG D on vertices 0..N−1 (topological order) together
with a **profile** π(v) ⊆ ℤ₇ for each vertex, such that:

* **(monotone)** every arc (u,w) has π(w) ⊆ π(u);
* **(cross-vectors)** every arc's *cross-vector* π(u) ∖ π(w) is either **∅**
  (an *auxiliary* arc, π(u) = π(w)) or **exactly one window** W_s (a *hole* arc);
* **(one per window)** for each s ∈ ℤ₇ *exactly one* arc has cross-vector W_s
  (seven hole arcs in total);
* **(down-sets)** S_j := {v : j ∈ π(v)} for j ∈ ℤ₇, each nontrivial.

Under these constraints δ⁺(S_j) is automatically the target C̄₇ triangle for every
j, so the conflict graph contains C̄₇ (`c7_exact.py` §KEY STRUCTURE). The *only*
remaining requirement — the entire difficulty — is **τ = min-dicut(D) = 3**:
every nontrivial down-set X (a vertex set with no arc entering it, `verifier.sources`)
has |δ⁺(X)| ≥ 3.

**Faithfulness.** That "the size-3 conflict graph of a τ = 3 DAG contains C̄₇"
is *equivalent* to the existence of such a profile realization is established in
the construction report and encoded soundly-and-completely in `c7_exact.py`
(validated by the controls K4 → UNSAT, hub-W5 → UNSAT, K₃,₃ → SAT). We take that
reduction as given; our contribution below is to prove the profile realization
impossible for every N.

**Facts forced by the model, used below.**

* A hole arc s runs P_s → Q_s with **Q_s = P_s ∖ W_s** and **W_s ⊆ P_s**
  (from monotone + cross-vector = W_s). So a hole arc removes exactly its window
  from the profile; |Q_s| = |P_s| − 3.
* An auxiliary arc has π(u) = π(w): it preserves the profile.
* **Source / sink degree = singleton / co-singleton cuts.** If v is a source
  (in-degree 0) then {v} has no arc entering, so {v} is a nontrivial down-set with
  δ⁺({v}) = out-arcs of v; τ = 3 ⟹ out-deg(v) ≥ 3. Dually a sink v gives the
  down-set V∖{v} with δ⁺ = in-arcs of v, so in-deg(v) ≥ 3. These are the
  singleton / co-singleton constraints of the "degree-balance lemma".

---

## 2. The assigned lemma is false (SAT at N = 20)

Enforcing τ ≥ 3 **only** through singleton down-sets (source out-degrees) and
co-singleton down-sets (sink in-degrees) — i.e. `ExactEncoder.solve_eager_upto(kmax=1)`
on `cbar7_family()` — gives:

| N | 8–19 | 20 |
|---|------|----|
| joint singleton+co-singleton | **UNSAT** | **SAT** |

(reproduced: N = 18 UNSAT in 200 s, N = 19 UNSAT in 472 s, **N = 20 SAT in 5 s**;
`results/c7_singleton_scaling.log` and the reproduction in `scratch_repro.py`).

The N = 20 witness DAG (arcs, profiles) has:

* sources v0, v4, v12 each of **out-degree 3**; sinks v7 (in-deg 4), v11, v15, v19
  each of **in-degree 3** — the degree conditions hold;
* but **true min-dicut = 1**: the interior down-set
  X = {0,1,2,8,9,10,11,12,13,14,15} has no arc entering it and only the single arc
  0→3 leaving it.

So the source/sink degree conditions are satisfiable together while τ is only 1.
The degree-balance lemma **cannot** be proved for all N because it is not true;
the genuine obstruction is carried by *interior* down-sets, not the two ends.
This kills the localized proof route and redirects to the correct object.

---

## 3. The correct object: a finite, N-independent reduction

The key structural observation the degree route missed:

> **Auxiliary arcs never cross a down-set that is defined by profiles.**

Precisely, call a family 𝒰 of profiles *up-closed* if P ∈ 𝒰 and P ⊆ P′ imply
P′ ∈ 𝒰. For any up-closed 𝒰 the set X_𝒰 = {v : π(v) ∈ 𝒰} is a down-set of D
(if an arc's head has profile in 𝒰, its tail has a ⊇-profile, also in 𝒰, so no
arc enters X_𝒰). An auxiliary arc has equal endpoint profiles, so it is either
entirely inside or entirely outside X_𝒰 — it **never** contributes to δ⁺(X_𝒰).
Only hole arcs can. Since there are just seven hole arcs with fixed profile-pairs
(P_s, Q_s), the cut of every profile-defined down-set is determined by a finite,
N-free object.

### 3.1 The profile digraph H

Given a realization D, let

* **R** = { P_s : s ∈ ℤ₇ } ∪ { Q_s : s ∈ ℤ₇ } ⊆ 2^{ℤ₇} — the (distinct) profiles
  at the ends of the seven hole arcs;
* **H** = the digraph on vertex set R with the seven arcs P_s → Q_s (s ∈ ℤ₇).

H is acyclic (|Q_s| = |P_s| − 3 < |P_s|, so profile size strictly drops along every
arc), has ≤ 14 vertices and exactly 7 arcs. It depends only on the seven **tail
profiles** P_s ⊇ W_s — a finite datum, no N.

A *down-set* of H is a set B ⊆ R with no arc entering it: for every s,
Q_s ∈ B ⟹ P_s ∈ B. Its cut is |δ⁺_H(B)| = #{ s : P_s ∈ B, Q_s ∉ B }.

### 3.2 Reduction Lemma (the mathematical heart)

> **Lemma R.** For any DAG D realizing the C̄₇ profile structure (any N),
> **min-dicut(D) ≤ min-dicut(H).**

*Proof.* Let B be a nontrivial down-set of H attaining min-dicut(H). Put
X = { v ∈ V(D) : π(v) ∈ B }.

1. **X is a down-set of D.** Suppose an arc (u,w) enters X: w ∈ X (π(w) ∈ B),
   u ∉ X (π(u) ∉ B). If the arc is auxiliary then π(u) = π(w) ∈ B, so u ∈ X —
   contradiction. If it is hole arc t then π(u) = P_t, π(w) = Q_t, so Q_t ∈ B and
   P_t ∉ B, i.e. the arc P_t → Q_t enters B in H — contradicting that B is a
   down-set of H. Hence no arc enters X.

2. **|δ⁺_D(X)| = |δ⁺_H(B)|.** An auxiliary arc has both ends with the same profile,
   so it never leaves X. A hole arc t leaves X iff P_t ∈ B and Q_t ∉ B, i.e. iff
   it leaves B in H. So the leaving arcs of X are in bijection with δ⁺_H(B).

3. **X is nontrivial.** B nonempty ⟹ some P ∈ B ⊆ R is a realized profile ⟹ some
   vertex lies in X. B ≠ R ⟹ some realized profile ∉ B ⟹ some vertex lies outside
   X. So ∅ ≠ X ≠ V.

Therefore X is a nontrivial down-set of D with |δ⁺_D(X)| = min-dicut(H), giving
min-dicut(D) ≤ min-dicut(H). ∎

**Machine check of Lemma R.** For 360 genuine profile-DAGs generated by the exact
encoder across N = 8..16 (`scratch_lemma_check.py`): in every case X is a valid
down-set, |δ⁺_D(X)| = min-dicut(H), and min-dicut(D) ≤ min-dicut(H) — **0
violations**. (Observed pairs (min-dicut(D), min-dicut(H)) ∈ {(0,0),(0,1),(1,1)}.)

### 3.3 Consequence

If **min-dicut(H) ≤ 1 for every choice of tails (P_s)**, then every C̄₇-profile DAG
has min-dicut ≤ 1 < 3, so **C̄₇ has no τ = 3 realization for any N** (indeed none
at τ = 2 either). The realizability question is now *entirely finite and
N-independent*: it lives on the 16⁷ placements of the 7 window-drops.

---

## 4. The finite fact: min-dicut(H) ≤ 1 for all 16⁷ placements

Each tail is P_s = W_s ∪ F_s with F_s ⊆ ℤ₇ ∖ W_s (four free coordinates, 16
choices), so there are 16⁷ = 268,435,456 placements. For each, min-dicut(H) is the
minimum over nontrivial down-sets of H of the leaving-arc count.

**Exhaustive result.** `scratch_exhaust2.py` enumerates all 16⁷ placements
(weak-connectivity prefilter: a weakly disconnected H already has a cut-0 down-set;
exact min over down-sets otherwise):

> **max over all 16⁷ placements of min-dicut(H) = 1.**
> (Complete: 16 slices by P₀, total scanned = 268,435,456 = 16⁷, every slice
> max 1; `results/c7_exhaust_full.log`.)

This exactly matches the ablation in the construction report (τ = 1 realizable,
τ = 2 and τ = 3 both UNSAT): the ceiling is 1. Only a vanishing fraction of
placements make H weakly connected (7–348 per 16⁶ slice); the rest are weakly
disconnected and already have a cut-0 down-set. No placement reached 2.

**Independent confirmations.**

* *Local search.* Random-restart hill-climbing that *maximizes* min-dicut(H)
  (tens of thousands of restarts) never exceeds 1.
* *ILP cross-check.* min-dicut(H) recomputed as a min-closure integer program
  (PuLP/CBC), independent of the subset brute force: **0 mismatches over 4001
  placements** (random + structured, including the minimal-window tails), max 1
  (`scratch_crosscheck.py`).

**Why there is no one-line certificate (and why prior human proofs stalled).**
A *general* DAG with 7 arcs can have min-dicut 2 (e.g. an oriented K₂,₂), so
min-dicut(H) ≤ 1 is not a graph triviality — it uses the cyclic window structure.
We searched for a slick certificate and ruled several out:

* the window principal up-set ↑W_s gives cut(↑W_s) = 1 + #{t ∈ {s±1,s±2} : W_s ⊆ P_t};
  taking the best s does **not** always reach 1 (it can be forced ≥ 2, up to 4);
* the full family of 128 principal up-sets ↑T is also insufficient (min can be 3);
* even the self-dual pair {config, its (reverse+complement) dual} restricted to
  window up-sets is insufficient (reaches 3).

So the witnessing down-set is genuinely a non-principal element of the down-set
lattice (e.g. for the N = 20 tails it is "exclude the subtree below one child of
the top profile", leaving a single arc). This is precisely the "cyclic-fence /
arc-level realizability invariant we do not yet have" that PERFECTION_REPORT §7.3,
§9 named as the crux — here it is decided, N-independently, by the exhaustive
finite verification. The reduction (Lemma R) is what makes that finite.

---

## 5. Self-duality (structural remark)

The map (P_s) ↦ (P_s′ := (ℤ₇ ∖ P_s) ∪ W_s) sends valid tails to valid tails and
corresponds to reversing H and complementing every profile; it preserves
min-dicut(H). Under it, "all-large tails" placements map to "all-small tails"
placements. This halves the essential search and explains the small/large
symmetry seen in the witnesses; it is recorded because it is the natural symmetry
of the finite problem, not because it yields a closed-form certificate (§4 shows
the dual pair alone does not).

---

## 6. Corollary chain — no odd antihole at τ = 3

* **min-dicut(D) ≤ min-dicut(H) ≤ 1** (Lemma R + §4) ⟹ **C̄₇ is unrealizable at
  τ = 3 for every N.** (The seven singleton and seven co-singleton cuts are
  particular profile-defined down-sets, so this subsumes and repairs the
  degree-balance route.)
* **ω ≤ 3 for every τ = 3 DAG** (PERFECTION_REPORT §7, Triangle Lemma H1 + the
  K4-pattern being unrealizable): every odd antihole C̄₂ₖ₊₁ with k ≥ 4 has clique
  number k ≥ 4 and is therefore already excluded.
* The only odd antihole with ω = 3 is **C̄₇**, now excluded ∀N. Hence **no odd
  antihole occurs as an induced subgraph of the size-3 min-cut conflict graph of
  any τ = 3 DAG.**

This removes the antihole side of the perfection program entirely (the odd-hole
side remains open, PERFECTION_REPORT §3.4).

---

## 7. Honest status

* **Assigned lemma:** *false.* The joint source-out-deg ≥ 3 / sink-in-deg ≥ 3
  condition is satisfiable on the C̄₇ profile structure at N = 20 (min-dicut 1).
  Not provable ∀N because untrue; the "UNSAT to N ≤ 18" evidence did not continue.
* **What is proved instead (stronger):** C̄₇ is unrealizable at τ = 3 (and τ = 2)
  for **all N**, via
  (i) the **Reduction Lemma** min-dicut(D) ≤ min-dicut(H) — a hand proof (§3.2),
      machine-checked 0/360; and
  (ii) the **finite fact** min-dicut(H) ≤ 1 over all 16⁷ window-drop placements —
      exhaustive, N-independent, cross-checked by local search and an independent
      ILP.
* **Nature of the proof.** Part (i) is a short structural theorem; part (ii) is a
  finite exhaustive verification (like a case check), *not* a closed-form
  identity — we proved no simple single- or dual-family certificate exists, which
  is why the human proof had stalled. The result is nonetheless a complete,
  rigorous, size-independent closure of C̄₇.
* **Corollary:** no odd antihole in any τ = 3 size-3 conflict graph (with ω ≤ 3
  from PERFECTION_REPORT §7). No counterexample to Woodall; the antihole obstruction
  is closed.

### Files
* `c7_exact.py` — the exact profile encoder (model definition).
* `scratch_repro.py` — reproduces N = 18/19 UNSAT, N = 20 SAT; dumps the N = 20
  witness DAG, profiles, and its true min-dicut = 1.
* `scratch_abstract.py`, `scratch_exhaust2.py` — the profile digraph H and the
  exhaustive min-dicut(H) ≤ 1 verification over 16⁷ placements.
* `scratch_lemma_check.py` — machine check of Lemma R on 360 encoder DAGs (0 fails).
* `scratch_crosscheck.py` — independent ILP recomputation of min-dicut(H).
* `results/c7_exhaust_full.log`, `results/c7_singleton_scaling.log`.
