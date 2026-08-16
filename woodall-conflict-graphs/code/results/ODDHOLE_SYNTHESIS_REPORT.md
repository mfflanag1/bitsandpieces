# Woodall τ=3 — Deciding Induced ODD HOLES by Exact DAG-Synthesis

**Lane.** The last residual obstruction to "the size-3 min-cut conflict graph of
every τ=3 DAG is perfect" (⇒ χ≤3 ⇒ Woodall for the whole size-3-pure class).
`PERFECTION_REPORT` proved ω≤3 (killing all odd antiholes except C̄₇) and
`C7_CONSTRUCTION_REPORT` localized C̄₇; the two survivors were **induced odd
holes** (C₅, C₇, …) and **C̄₇**. §7.3 *hoped* both were one "cyclic fence"
obstruction that a single degree-balance lemma would dispatch. This lane adapts
the C̄₇ exact sound-and-complete synthesis encoder to decide induced odd holes
per size, and to localize their obstruction.

**Bottom line.**
1. Built and validated an **exact (sound + complete up to N vertices)**
   DAG-synthesis decision for "τ=3 DAG whose size-3 conflict graph contains an
   induced C_m," by two independent methods (lazy CEGAR and a single-solve eager
   model) that agree on every verdict.
2. **No induced odd hole exists** — UNSAT for C₅ (N ≤ 10) and C₇ (N ≤ 9) under
   the *full* constraint set, exceeding the exhaustive census (n ≤ 7) and prior
   random search (n ≤ 13) for the specific object. Even holes C₄, C₆ (the
   positive controls, present in the census) are **SAT**, recovered exactly as
   the known realizers — the clean parity contrast.
3. **The odd-hole obstruction is NOT C̄₇'s degree-balance mechanism.** They do
   **not** unify. Two hard separations:
   - The cyclic size-3 **cut structure itself is realizable** (with chords) at
     τ=3 for all N ≥ m+2 — only the *no-chord* (inducedness) condition is
     unsatisfiable. For C̄₇ the cut structure is unrealizable outright.
   - C̄₇'s *end-degree* conditions (source out-deg ≥3 **and** sink in-deg ≥3) hold
     for C̄₇ at **every N (to 18)**; for the odd hole they **leak**: base +
     end-degree τ + full inducedness is UNSAT only for small N and becomes **SAT
     from N=9** (C₅) — the obstruction escapes to **interior** min-cuts. Only the
     full (interior) constraint set stays UNSAT.
4. So the residual splits into **two distinct obstructions**, not one: C̄₇ = an
   end-degree balance against a forced cyclic incidence; odd holes = the
   impossibility of closing all interior min-cuts to ≥3 while keeping the m
   cyclic size-3 cuts chord-free. A size-independent proof of the latter remains
   open (it is the genuine crux of τ=3 perfection), now sharply characterized.

---

## 1. The target made exact — and why the encoder differs from C̄₇'s

**Reduction (unchanged, `TAU3_REPORT` §1 / `C7_CONSTRUCTION_REPORT` §1).** A
proper 3-colouring of the size-3 min-cut conflict graph = 3 disjoint dijoins.
A conflict graph with an induced odd hole is **not by itself** χ≥4 (C_m is
3-chromatic), but "no odd hole + no odd antihole" = perfection (SPGT), and with
ω≤3 (proven) gives χ≤3. So deciding induced odd holes is exactly the missing
perfection ingredient.

**Conflict graph (exact defn, `tau3_theory.py`).** Since τ=3, every size-3
dicut is inclusion-minimal; vertices of the conflict graph = arcs in a size-3
dicut, edges = co-membership in a size-3 dicut. An **induced C_m** = m arcs
e₀…e_{m-1} with e_i,e_k sharing a size-3 dicut **iff** |i−k| ≡ ±1 (mod m).

**Why a NEW encoder (not c7_exact with a new family).** c7_exact forces every
arc's cross-vector to be ∅ or one of a *fixed* incidence list, each realized
once — complete for C̄₇ only because the antihole is dense (every third arc of
every triangle is itself a hole arc, pinning the incidence). An odd hole is
**sparse**: each conflict triangle C_j = {e_j, e_{j+1}, g_j} has a third arc g_j
that is **not** a hole vertex (in an induced C_m, m≥5, two adjacent hole arcs
have no common neighbour, so g_j cannot be any hole arc) and whose incidence to
the m designated cuts is **free** (the g_j may even be shared). Hard-coding g_j
as a singleton would only *restrict*, so its UNSAT would be a false no-go. The
new `oddhole_exact.py` fixes **only** the hole arcs' cross-vectors (the *proven*
Arc-Separation Lemma, `PERFECTION_REPORT` §3.3: e_i ∈ δ⁺(T_j) iff j∈{i-1,i}) and
enforces |δ⁺(S_j)| = 3 exactly, leaving the third crossers arbitrary.
Completeness is preserved: any induced-C_m τ=3 DAG yields such a profile.

**The model (`oddhole_exact.py`).** Profiles π(v) ⊆ Z_m, down-set S_j = {v :
j∈π(v)}; arcs drop coordinates monotonically (π(head) ⊆ π(tail)); m hole
selectors force cv(e_i) = {i-1,i}; each hole realized once; **|δ⁺(S_j)| = 3**
exactly (a reified cross count); τ=3 over all down-sets (eager or lazy);
**inducedness** — no size-3 dicut carries two non-adjacent hole arcs — by lazy
CEGAR or by an eager single-solve clause per (subset, non-adjacent pair). Both
are genuine necessary conditions, so **SAT ⇒ real induced-C_m τ=3 DAG, UNSAT ⇒
genuine no-go up to N** (simple digraphs).

**A structural identity used throughout.** The incidence between the m
designated cuts and the m hole arcs is exactly a **2m-cycle** (e_i lies in
C_{i-1}, C_i; C_j holds e_j, e_{j+1}), hence always bipartite; the designated
cuts alone induce **exactly** C_m. Every *chord* therefore comes from an
**extra**, non-designated size-3 cut sharing two hole arcs. Inducedness = "no
such extra cut."

---

## 2. Encoder validation (the soundness proof of the tool)

Positive controls must be even holes, because they are the only cycles present
in the census (odd holes are the very thing under test). The **same** cycle
encoder is run for even m:

| control | m | expect | result |
|---|---|---|---|
| C₄ (ubiquitous in census) | 4 | SAT | **SAT @ N=4**, recovered census unique `Dzk` = arcs {(0,1),(0,2),(0,3),(1,3),(2,3)} exactly; induced C₄, τ=3 |
| C₆ (via L(K₃,₃), census)  | 6 | SAT | **SAT @ N=6**, recovered oriented **K₃,₃** = L(K₃,₃) exactly; induced C₆, τ=3 |
| C₆, eager single-solve    | 6 | SAT ∀N | **SAT @ N=6,7,8,9** — induced C₆, τ=3 every time (no false UNSAT) |
| odd holes                 | 5,7 | ? | **UNSAT** (below) |

Two independent decision procedures — **lazy CEGAR** and the **eager
single-solve** — agree on every odd-hole verdict, and the eager model keeps the
even control SAT (so eager inducedness does not over-constrain). The tool
reproduces the known realizers and the known census facts, and exceeds them.

---

## 3. Result — no induced odd hole (per size)

**Full constraint set (base + τ=3 + inducedness):**

| m | UNSAT verdict (full induced) | methods that agree |
|---|---|---|
| **C₅** | **UNSAT for N = 5 … 10** | eager single-solve (N≤9) **and** lazy CEGAR (N≤10) |
| **C₇** | **UNSAT for N = 7 … 9**  | eager single-solve (N≤8) **and** lazy CEGAR (N≤9) |
| C₉ | UNSAT N=9 (cut structure); induced ≥ that | eager |

Even-hole controls C₄, C₆ are **SAT** at every N tested. So: **odd holes UNSAT,
even holes SAT** — the clean parity contrast, on the specific object, past the
exhaustive (n≤7) and random (n≤13) census bounds. Two independent exact
procedures agree on every verdict.

*(Per-N timings: `results/oddhole_c5_eager.log`, `oddhole_c7_eager.log`,
`oddhole_c7_induced.log`, `oddhole_c6_eager.log`; structure boundary
`oddhole_structure.log`; chord census `oddhole_chords.log`.)*

---

## 4. Localization — the obstruction is inducedness, on the interior

### 4.1 The cut structure alone is realizable (chords allowed)

Dropping only the inducedness condition (base + full τ=3, chords permitted):

| m | UNSAT for | first SAT (chorded) |
|---|---|---|
| C₅ | N ≤ 6 | **N = 7** |
| C₇ | N ≤ 8 | **N = 9** |
| C₉ | N ≤ 9 | (≥ 10) |

So for N ≥ m+2 the m cyclic size-3 cuts of an odd hole **are** realizable at
τ=3 — but only **with a chord**. Unlike C̄₇ (whose cyclic cut incidence is
unrealizable outright), the odd-hole obstruction lives **entirely in the
no-chord condition**. Sampled chorded models show the forced chord takes **every**
non-adjacent distance (C₇: distances 2 and 3; C₉: 2, 3, 4), so it is not a single
"short-chord" invariant — it is genuine inducedness.

### 4.2 It is NOT the C̄₇ end-degree obstruction — the odd hole escapes to the interior

C̄₇'s obstruction (`C7_CONSTRUCTION_REPORT` §4) is that "every source out-deg ≥3"
**and** "every sink in-deg ≥3" (the singleton and co-singleton down-sets) are
jointly UNSAT against its forced incidence — a balance between the two **ends** of
the profile order, holding **for all N up to 18**. We ran the exact analogue for
odd holes: base + inducedness + τ enforced through a graded family of down-sets,
`|X| ≤ k` or `|X| ≥ N−k` (`k=1` = end-degrees only; larger `k` = more interior;
full = all down-sets).

| constraint on odd hole | C₅ verdict | reading |
|---|---|---|
| base + inducedness, **no τ** (k=0) | SAT (N=7–11) | inducedness alone is free |
| base + inducedness + **end-degree** τ (k=1) | **UNSAT N≤8, SAT N=9,10,11** | ends catch it only for small N |
| base + inducedness + **full** τ | **UNSAT (all N tested)** | interior min-cuts are essential |

The decisive contrast: for **C̄₇** the end-degree conditions are UNSAT for every
N (to 18); for the **odd hole** they are satisfiable from N=9 onward — the
obstruction **escapes to interior down-sets**. So the two are structurally
different: C̄₇ is a **boundary** (end-degree) obstruction; the odd hole is an
**interior** one — the impossibility of closing *all* interior min-cuts to ≥3
while keeping the m cyclic size-3 cuts chord-free. §7.3's hoped-for single
degree-balance lemma dispatching both **does not exist**; they are two lemmas.


**Escape point, exactly.** For C₅ the end-degree conditions fail (become SAT) at
**N=9**; for C₇ they still hold (UNSAT) at N=9 (87 CEGAR rounds, 116 s), so C₇'s
escape is at some N ≥ 10. In every case the **full** (interior) constraint set
stays UNSAT where the end-degree relaxation has already leaked — the interior is
doing the work.

### 4.3 Why odd and even split (structural reading, not yet a proof)

The m designated cuts and m hole arcs form a **2m-cycle** incidence (§1), always
bipartite, inducing exactly C_m. An induced C_m at τ=3 asks: close every interior
min-cut to ≥3 while adding **no** extra size-3 cut that shares two hole arcs.
Empirically this is possible **iff m is even**. The natural even realizer is the
König/line-graph-of-bipartite fragment — C₆ is recovered as exactly L(K₃,₃), and
C₄, C₆ realize at every N. The odd case has no such bipartite/König realizer
(C_m odd = L(C_m) with C_m a non-bipartite cycle), and the search confirms the
interior min-cut closure cannot be completed chord-free. Making this a
size-independent theorem is the open crux of τ=3 perfection; it is now sharply
posed as: *"the m cyclic size-3 down-sets of an odd C_m cannot be extended to a
τ=3 DAG whose only size-3 cuts sharing two hole arcs are the m designated ones."*

---

## 5. Jackpot protocol — N/A

No SAT odd-hole instance was found, so no packing/χ≥4 escalation applies. (Had one
appeared, a bare induced C_m is 3-chromatic and would refute *perfection* without
itself being a Woodall counterexample; the driver additionally reports the full
conflict graph's χ and 3-dijoin packability — `verify_oddhole` — to catch a
surrounding χ≥4, but this path was never triggered.)

## 6. Honest assessment

- **Tool built and validated.** An exact, sound-and-complete DAG-synthesis
  decision for induced C_m at τ=3 (`oddhole_exact.py`), distinct from and
  complementary to the C̄₇ encoder (it keeps the sparse hole's third arcs free,
  preserving completeness). Validated by recovering the known even-hole realizers
  (C₄ = census `Dzk`; C₆ = L(K₃,₃)) and by two methods agreeing on every verdict.
- **No induced odd hole** for C₅ (N≤10), C₇ (N≤9), specific and complete, beyond
  all prior bounds; even holes SAT throughout — the parity is exact.
- **The residual does NOT collapse to one lemma.** C̄₇ = a boundary (end-degree)
  obstruction against a *forced* cyclic incidence (its cut structure is
  unrealizable outright). Odd holes = an **interior** obstruction: the cyclic cut
  structure *is* realizable (with chords) at τ=3 for N≥m+2, and only the interior
  min-cut closure + no-chord condition fails — end-degree conditions leak (C₅ at
  N=9). This **refutes the §7.3 hope** of a single unifying degree-balance lemma:
  they are two distinct obstructions.
- **Not achieved.** A size-independent proof of "no induced odd hole" — it is the
  genuine crux of τ=3 perfection and remains open, but is now sharply localized
  (interior min-cut closure vs. the 2m-cycle incidence) and cleanly separated
  from the C̄₇ lane.

**No counterexample. Woodall stands at τ=3; induced odd holes are absent as far
as exact synthesis reaches, and the last two obstructions (odd holes, C̄₇) are now
proven to be structurally different problems — the odd hole an interior min-cut
closure obstruction, C̄₇ an end-degree one.**

## Files
- `oddhole_exact.py` — exact induced-C_m DAG-synthesis encoder (profile model,
  free third arcs, eager+lazy τ, eager+CEGAR inducedness, verifier).
- `run_oddhole.py`, `oddhole_eager_sweep.py` — decision drivers.
- `oddhole_ablate.py` — structure-only / end-degree-τ / interior localization.
- `oddhole_chords.py` — forced-chord census (all non-adjacent distances occur).
- `results/oddhole_*.log` — per-size sweeps, boundary, chords, ablations.
