# perfection2 — closing the odd-hole residual

Working notes, appended as results land.

## Task 1 — the CEGAR soundness adjudication

### The two clause schemas, extracted from the code

`scratch_profile_relax.py` runs `OddHoleEncoder` (base clauses only — note it does
**not** call `build_eager_tau`) and in each round adds, for concrete vertex sets `X`
that are *profile-defined* in the current model:

* `OddHoleEncoder._tau_clauses(X)` (oddhole_exact.py:192) —
  `E_X ∨ |leave(X)| ≥ 3`, where `E_X ⟺ ⋁{arc(u,w) : w∈X, u∉X}`.
  Semantics: **"X is not a down-set, or at least 3 arcs leave X."**
* `OddHoleEncoder._induced_clauses(X,i,k)` (oddhole_exact.py:236) —
  `E_X ∨ ¬L_iX ∨ ¬L_kX ∨ |leave(X)| ≥ 4`, where `L_iX ⟺ ⋁{he(u,w,i) : u∈X, w∉X}`.
  Semantics: **"X is not a down-set, or e_i does not leave X, or e_k does not
  leave X, or at least 4 arcs leave X."**

Both are over `arc(·)` and `he(·)` variables **only**. Neither mentions `p(v,j)`.
`E_X` and `L_iX` are full biconditional reifications (both directions present:
oddhole_exact.py:174-185, 223-234), auxiliary `CardEnc` variables are fresh per
call from a shared `IDPool`. So the *index* `X` is a concrete vertex subset and
the *content* is a fact about the arc/hole-label variables at that fixed `X`.
Profile-definedness is used **only to choose which X to separate on**; it does
not appear in the clause.

### Machine-check A (semantic, exhaustive over the whole clause universe)

`check_schema.py` evaluates both schemas at **every** `X ⊆ V` (not merely the X's
some run happened to produce) against genuine, independently verified realizers.

| realizer | τ-schema instances | violations | chord-schema instances | violations | encoded CNF |
|---|---|---|---|---|---|
| C4 N=4 | 14 | 0 | 28 | 0 | SAT |
| C4 N=5 | 30 | 0 | 60 | 0 | SAT |
| C6 N=6 | 62 | 0 | 558 | 0 | SAT |
| C6 N=7 | 126 | 0 | 1134 | 0 | SAT |
| C6 N=8 | 254 | 0 | 2286 | 0 | SAT |
| C8 N=8 | 254 | 0 | 5080 | 0 | SAT |
| C8 N=9 | 510 | 0 | 10200 | 0 | SAT |

**Total schema violations: 0 / 19 546.**

### Machine-check B (syntactic, on the encoded CNF)

Pin every primary variable (`arc`, `p`, `he`, `cross`) of each realizer as unit
clauses, add the base clauses **plus the eager/complete τ and inducedness clause
families** — i.e. every clause the CEGAR could ever learn, instantiated at once —
and solve. All 7 realizers: **SAT**. The encoded clauses, auxiliary variables and
all, admit the genuine realizer's true assignment.

**Conclusion of A+B: the internal audit's claim is CORRECT.** Every learned clause
is a model-independent necessary condition of a genuine τ=3 realization. Hence

> CEGAR-UNSAT at N ⟹ no genuine τ=3 simple digraph on N vertices has an induced
> C_m in its size-3 conflict graph.

This is a sound **per-N** exclusion.

### But that is not what the ∀N chain needs

The ∀N chain is: `relaxation UNSAT at N=2m+1` ⟹ (Lemma suffbound) `P_m infeasible`
⟹ (Lemma oddreduction) no induced C_m at any N. The *first* step is about the
**profile-relaxation**, whose constraint at a set X is

    X profile-defined ∧ X a down-set  ⟹  |δ⁺(X)| ≥ 3        (conditional)

whereas the learned clause asserts

    X a down-set  ⟹  |δ⁺(X)| ≥ 3                            (unconditional).

The learned clause is **strictly stronger**. So the CEGAR decides a system
strictly stronger than the relaxation, and UNSAT of a stronger system does not
give UNSAT of the weaker one. **The external review is also correct**, and the
withdrawal of the C₅ ∀N claim stands: the archived triple-guarded N=11 UNSAT does
**not** resurrect the theorem by this route.

The two positions were never in conflict — they are about different propositions.
See VERDICT section in the final report.

### Machine-check C (constructive strictness witness) — `strictness_witness.py`

The gap above is not hypothetical. Build M′ exactly as Lemma `lem:monotone`
prescribes — pad a genuine realizer with a duplicate-profile vertex v′ fed by one
auxiliary arc — and check it against the sets a **real CEGAR run** separates on.

* C₈, genuine realizer on N=8 padded to N=9, all 8 choices of v:
  every M′ is a **legitimate profile-relaxation model** (min profile-defined cut
  = 3, no profile-defined chord), `X₀ = V∖{v′}` is a down-set with
  **|δ⁺(X₀)| = 1**, and in **8/8** cases the actual CEGAR run at N=9 *did* learn
  the τ-clause for that exact `X₀`.
* C₆, N=6 padded to N=7: same picture, **3/6** killed by clauses the real run
  learned.

So the CEGAR's accumulated clause set at N=9 demonstrably excludes eight distinct
legitimate profile-relaxation models. The two systems are provably different, and
the difference is realised by real runs. **The review's objection is confirmed
with an explicit witness.**

### The fix: decide P_m directly

`P_m` is a *finite, N-independent* object. The relaxation was only ever a proxy
for it. `pm_sat.py` / `pm_enum.py` decide `P_m` by exhausting its own placement
space, so the relaxation, its monotonicity, and the sufficiency bound are all
bypassed.

## The P_m deciders

* `pm_enum.py` — pure brute force over the whole placement space; no solver.
  Validated: P_3 FEASIBLE, P_4 FEASIBLE.
* `pm_sat.py` — static CNF of *proven necessary* conditions indexed by
  coordinate sets `S ⊆ Z_m` (a FIXED universe), + exact verification of every
  model over **all** down-sets of H_m, + learned clauses indexed by families
  `F ⊆ 2^{Z_m}` (again the fixed universe, not model vertex sets). Sound and
  complete. Agrees with `pm_enum.py` on m=3,4.

## VERDICTS

`pm_sat.py` with `gen_order='mod'` — the static family is the coordinate
down-sets `B_S` (S ⊆ Z_m) together with the pairwise joins `B_j ∪ B_k`, i.e.
**exactly the modularity-forced sublattice of Lemma lem:Hmodular** — plus exact
verification of every model over all down-sets of H_m.

| m | verdict | how |
|---|---|---|
| 3 | FEASIBLE | witness; agrees with `pm_enum.py` and `pm_brute.c` |
| 4 | FEASIBLE | witness; agrees with `pm_enum.py` and `pm_brute.c` |
| **5** | **INFEASIBLE** | all 12 D₅-inequivalent g-partitions UNSAT, **0 models reached the exact checker**, 1.3 s; re-confirmed over all **52** partitions with NO symmetry reduction (26 s) |
| 6 | FEASIBLE | witness at blocks {0,3},{1,4},{2,5} |
| **7** | **INFEASIBLE** | all 93 D₇-inequivalent g-partitions UNSAT, 242 s; re-confirmed under CaDiCaL and over all **877** partitions with no symmetry reduction (3,162 s) |
| 8 | FEASIBLE | certified by exhibition: the genuine C₈ realizer's configuration passes the exact checker |
| **9** | **INFEASIBLE** | all 1,350 D₉-orbit representatives UNSAT in 42,685 s; unlike m=5,7 this depends on the quotient of Bell(9) = 21,147 partitions, certified separately by `dedup_sound.py` |

**P9 replay status (2026-08-01).** `p9_mod.log` is the completed historical
modular-family run, but its short-lived driver was not retained and the log
does not record its invocation or source hashes. `run_modular_sweep.py` is now
the explicit, resumable, fail-closed replay path; P5/P6 controls pass, while a
clean provenance-complete P9 replay remains pending. See `P9_STATUS.md`.
[Update 26 Nov 2026: that replay finished on 16 Aug 2026, 1,350/1,350 INFEASIBLE with matching source hashes; see `p9_checked/` and the top of `P9_STATUS.md`.]

Consequences, via the paper's already-proven Odd-hole Reduction Lemma
(`lem:oddreduction`: a genuine τ=3 realizer of an induced C_m at *any* N forces
P_m feasible):

> **P₅ infeasible ⟹ no τ=3 conflict graph contains an induced C₅, for all N.**
> **P₇ infeasible ⟹ no τ=3 conflict graph contains an induced C₇, for all N.**
> **P₉ infeasible ⟹ no τ=3 conflict graph contains an induced C₉, for all N.**

Since C̄₅ ≅ C₅, the smallest odd antihole goes with it. **None of these three
statements uses the profile-relaxation, its Monotonicity Lemma, or the
sufficiency bound.** The
disputed CEGAR is not on the critical path at all.

### Why the verdicts are trustworthy

* **Positive controls**: P₃, P₄, P₆ FEASIBLE, each with an explicit witness that
  the exact checker independently confirms.
* **Encoder control** (`validate_encoder.py`): the P_m configurations that
  *genuine* C₄/C₆/C₈ realizers actually realise are pinned into the static CNF —
  **SAT in every case**, at `gen_order` 1, 2 and `'mod'`. The static conditions
  provably do not over-constrain.
* **Symmetry control**: P₅ and P₇ were re-decided with the dihedral
  reduction switched off, over all 52 and 877 g-partitions respectively. P₉
  was not; its 1,350-representative verdict depends on the D₉ quotient. The
  quotient is certified by `dedup_sound.py`: Bell(9) = 21,147 partitions form
  exactly 1,350 canonical fibres, each fibre is exactly one explicit D₉ orbit,
  and coordinate relabelling gives a bijection preserving profiles, heads,
  down-sets, cut sizes and hole-chord adjacency.
* **Independent implementation**: `pm_brute.c` — a C brute force with no SAT
  solver and no shared code — reproduces `pm_enum.py`'s leaf and survivor counts
  exactly for m=3 (288/249) and m=4 (242536/65534), and completes m=5 over all
  2,352,161,439 placements with 0 feasible configurations.
* **Second solver**: P₅ (all 52 partitions, 19 s) and P₇ (93 partitions, 359 s)
  re-decided under **CaDiCaL153** instead of Glucose3 — both INFEASIBLE.
* **Negative control**: with the chord condition (B) switched off, the static
  system becomes **SATISFIABLE** for both m=5 and m=7 (0.1 s / 1.2 s). So the
  CNF is not vacuously unsatisfiable, and the UNSAT is driven by (B). The m=5
  witness re-checked *with* (B) fails with `reason='chord'` at τ=3.

### The obstruction is where the paper conjectured it

P₅ and P₇ are already UNSAT at the *static* level with **zero** models reaching
the exact checker, using only `B_S` and the pairwise joins `B_j ∪ B_k`. That is
precisely the "sufficient condition sharper than the conjecture" of main.tex
§(after lem:Hmodular): *whenever τ(H_m) ≥ 3, the modularity-forced family of
size-3 cuts already contains a cut carrying two non-adjacent hole arcs.* Now
confirmed for m = 5 and m = 7.

## The even-m structure (ground truth from genuine realizers)

`extract_Hm.py` recovers the P_m configuration realized by each even realizer.
For C₆ and C₈ the answer is the same and is completely rigid. With
`E = {even coordinates}`, `O = {odd coordinates}`:

* profiles: `R = {E ∪ {o} : o ∈ O} ∪ {E ∖ {e} : e ∈ E}` — exactly m of them;
* hole arc `e_i`, `cv = {i-1, i}` (one even, one odd):
  tail `E ∪ {odd(cv)}`, head `E ∖ {even(cv)}`;
* g-blocks are m/2 pairs {one odd, one even} — a **perfect matching between O and
  E**; g-arc with block {o,e}: tail `E ∪ {o}`, head `E ∖ {e}`.

So H_m is a **3-regular bipartite DAG**, sources `E∪{o}` (out-degree 3), sinks
`E∖{e}` (in-degree 3), m + m/2 arcs. The construction consumes a proper
2-colouring of the cycle C_m — available exactly when m is even.

## Task 3 — the parity lemma: proved modulo one structural hypothesis

**(STAR-H).** There is a set `E ⊆ Z_m` such that every endpoint profile of a
**hole** arc lies within Hamming distance 1 of `E`.

**Parity Lemma. (STAR-H) ⟹ m is even.** *Proof.* Fix i. `{i-1,i} ⊆ T_i` and
`head_i = T_i ∖ {i-1,i}`, so `|T_i| - |head_i| = 2`. Both sizes lie in
`{|E|-1, |E|, |E|+1}`, forcing `|T_i| = |E|+1` and `|head_i| = |E|-1`; with
distance ≤ 1 this gives `T_i = E ∪ {x}` (x ∉ E) and `head_i = E ∖ {y}` (y ∈ E).
Now `head_i = (E ∪ {x}) ∖ {i-1,i} ⊆ E`, and x ∉ E, so `x ∈ {i-1,i}`; removing
`{i-1,i}` from `E ∪ {x}` then leaves `E` minus the other element of `{i-1,i}`,
so that other element is y ∈ E. Hence **exactly one of i-1, i lies in E, for
every i** — i.e. (E, Z_m∖E) is a proper 2-colouring of the cycle C_m, which
exists iff m is even. ∎

**Machine check (`parity.py`).** Exhaustive enumeration of *every* P_m-feasible
configuration:

* **m = 6: 30 feasible configurations in total** (exhaustive over all 37
  D₆-inequivalent g-partitions). **(STAR-H) holds for 30/30**, and every centre
  found is one of exactly the two parity classes `{0,2,4}`, `{1,3,5}` — 0
  centres that are not proper colour classes.
* The *unrestricted* star hypothesis (all arcs, not just hole arcs) holds for only
  8/30 — g-arcs with singleton blocks build chains that wander further from the
  centre — so restricting to hole arcs is essential, and it is exactly what the
  proof above uses.
* **m = 4: (STAR-H) FAILS for 172 of 192 feasible configurations.**

### The obstacle, precisely

(STAR-H) is therefore **not** a consequence of (A)+(B) for all m — m=4 refutes
that. m=4 is degenerate (only 2 non-adjacent hole pairs, versus 9 for m=6, so
condition (B) is nearly vacuous), and the natural repair is that (STAR-H) holds
for m ≥ 5 or m ≥ 6. That is currently supported by one exhaustive data point
(m=6) plus the m=8 realizer. **Proving (STAR-H) for m ≥ 5 would, with the Parity
Lemma above, make Conjecture conj:oddm — and hence the Perfection Conjecture — a
theorem.** It is not proved here, and the m=4 counterexamples show it needs a
genuine use of the chord condition's strength at larger m.

## Paper edit (applied)

`paper/main.tex` rewritten around these results; compiles clean (0 undefined
references, 0 errors), **32 → 35 pages**. Backup at `paper/main.tex.bak`.

* **New Theorem 8.9** (`thm:c5c7`): no τ=3 conflict graph contains an induced C₅ or
  an induced C₇, at any N; hence also no C̄₅. Proof = Odd-hole Reduction Lemma +
  Observation 8.8. Registered as *computer-assisted* in the intro's epistemic list.
* **New Observation 8.8** (`obs:pmdecide`) + new §8.3 "Deciding P_m exhaustively":
  the static (N1)/(N2) conditions over the fixed universe of up-closed families, the
  decision procedure, and the six controls.
* **`lem:monotone` and `lem:suffbound` deleted**, replaced by
  Remark 8.7 (`rem:relaxation`) recording the superseded route and the two-sided
  soundness adjudication with its machine-check numbers.
* **`rem:c5open` deleted**; §8.5 now records the history (`rem:c5history`) and the
  fact that the obstruction sits in the modularity-forced sublattice (`rem:modloc`).
* **New Lemma 8.15 (Parity)** + Observation `obs:star`: (S) ⟹ m even, proved;
  (S) verified 30/30 at m=6, fails 172/192 at m=4.
* **Conjecture `conj:oddm`** restricted in that paper edit to odd m ≥ 9. The
  subsequent certified P₉ result closes its first case, so the live residual is
  now odd m ≥ 11; the paper text has not yet been revised for that later run. [Update 26 Nov 2026: the shipped `paper/main.tex` already states odd m ≥ 11.]
* Methods §: the CEGAR paragraph rewritten as the adjudication (sound at N,
  unsound for the transfer, both machine-checked); new paragraph on the P_m decider.
* Abstract, intro item (ii), epistemic paragraph, `thm:conditional` corollary
  (then: perfection ⟺ no induced odd hole of length ≥ 9), and conclusion all
  updated. The later P₉ certificate strengthens the live threshold to 11.

### Both outstanding controls have now landed
* `p7_nodedup.log`: **P₇ INFEASIBLE over all 877 partitions**, D₇ reduction OFF (3162 s).
* `pm_brute5.log`: the independent C brute force visits all **2,352,161,439**
  placements over all 52 partitions of Z₅, **96,838,829** pass the necessary
  conditions, **0 feasible**. P₅ INFEASIBLE confirmed with no SAT solver involved.
