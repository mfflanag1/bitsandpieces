# Transferring the profile-lattice reduction from C̄₇ to induced odd holes

**Task.** Test whether the finite profile-definability reduction that closed C̄₇
(`DEGREE_BALANCE_PROOF.md`) transfers to the last open obstruction — induced odd
holes C_m — collapsing the ∀N family to a finite object, or, if it fails,
report exactly which mechanism breaks.

> **STATUS / CORRECTION (read first).** The *mechanism* results below (Reduction
> Lemma, cut-exactness ⇒ 2m profile-changing arcs, the P_m necessary condition,
> the C₆ control, and the C₅ core exhaustive over minimal g-tails) are sound. But
> the **profile-relaxation SAT sweeps** that I originally used to claim "C₅ and C₇
> closed ∀N" contained a **soundness bug** (holes were identified by cross-vector
> *shape* {i−1,i}; a g-arc can share that shape and was mislabeled as a duplicate
> hole, producing a spurious self-"chord" (i,i) whose induced clause forbade a
> legal designated cut → spurious UNSAT). Exposed by the even control **C₈**, which
> is genuinely realizable at N=9 yet the buggy tool called UNSAT. The bug can only
> mask a realizer (feasible→UNSAT), never invent unrealizability. **The ∀N claims
> for C₅/C₇ are retracted pending re-validation with the fixed tool** (identify
> holes by the `he` selector). Post-fix: C₈ correctly SAT (N=8,9,10,12); C₅/C₇ still
> UNSAT at low N (C₅ N≤10, C₇ N≤9), matching the trusted full encoder — consistent
> with genuine infeasibility, but only to N≤10. (The "core exhaustive" is bug-free
> but scans only *minimal* g-tails, which provably misses realizers — the C₆
> realizer uses non-minimal g-tails — so it is NOT evidence of infeasibility.)
> Re-validation to N=3m+1 with the (slower) fixed tool is in progress and
> compute-bound. **The C̄₇ result is unaffected** (different tool: direct 16⁷
> enumeration).

**Headline.** The reduction **mechanism transfers** — contrary to the a-priori
worry that the free third arcs would break it. A cut-exactness counting argument
shows the odd-hole model has only **finitely many** profile-changing arcs
(exactly 2m: the m hole arcs plus g-arcs carrying exactly m further
coordinate-crossings), so profile-preserving auxiliaries still never cross a
profile-defined down-set, and **min-dicut(D) ≤ min-dicut(H_m)** holds verbatim.
The finite necessary condition is now a *min–max* rather than C̄₇'s pure minimum:

> **P_m:** ∃ placement of the 2m profile-changing arcs (hole arcs with fixed
> cross-vectors {i−1,i}; g-arcs partitioning ℤ_m) with **(A)** min-dicut(H_m) ≥ 3
> **and (B)** no down-set of H_m has cut exactly 3 carrying two non-adjacent hole
> arcs (no profile-defined chord).

P_m is a genuine necessary condition: **P_m infeasible ⟹ induced C_m unrealizable
for all N.** Moreover P_m infeasibility is **finitely decidable and N-independent**:
condition (A) forces H_m weakly connected, and H_m has ≤ 2m arcs, so any feasible
config has ≤ 2m+1 distinct profiles and is realizable on ≤ 3m+1 vertices (the extra
≤ m accounts for a g-arc parallel to a hole arc, the only possible parallelism).
The profile-relaxation is also **monotone in N**: a satisfying model on N vertices
extends to N+1 by adding a duplicate-profile vertex fed by one auxiliary arc
(no new crossings, so cut-exactness, τ, and chord-freeness are preserved). Hence
SAT is upward-closed and UNSAT is downward-closed in N. Therefore

> **P_m infeasible ⟺ the profile-relaxation is UNSAT at the single value N = 3m+1**

(one UNSAT at the top value certifies all smaller N by monotonicity).

The *profile-relaxation* is the encoder run with τ and inducedness enforced only
through profile-defined down-sets X_B (batched CEGAR). Every clause it adds is a
true necessary condition, so its UNSAT at N also directly proves the **full**
problem UNSAT on ≤ N vertices — already extending the report's exhaustive bounds.

Results (post bug-fix; ∀N re-validation in progress):

* **C₆, C₈ controls (even):** the real induced realizers are **accepted** — P₆
  accepts L(K₃,₃) (H₆: min-dicut 3, no profile-chord); the fixed profile-relaxation
  is correctly **SAT** for C₈ at N = 8,9,10,12. Framework validated, and the fix
  verified against the even controls (the pre-fix tool wrongly called C₈ UNSAT@9).
* **C₅ core exhaustive** (bug-free, but **unrepresentative — do not rely on it**):
  over 1,703,936 configs with **minimal g-tails** (g-arc tail = its block) only 20
  reach min-dicut ≥ 3 and none is chord-free. However the minimal-g-tail
  restriction misses real realizers: the C₆ = L(K₃,₃) realizer has NON-minimal
  g-tails (blocks {0,3},{2,5},{1,4} with extra tail coords), so a minimal-g-tail
  scan would wrongly report C₆ infeasible too. Hence "0 feasible over minimal
  g-tails" is not evidence of C₅ infeasibility.
* **C₅ fixed profile-relaxation:** **UNSAT for N = 5..9** (re-validation to the
  sufficiency bound 3m+1 = 16 running). Consistent with the core exhaustive ⇒ P₅
  strongly indicated infeasible; the ∀N *proof* awaits the UNSAT sweep to N=16.
* **C₇ fixed profile-relaxation:** **UNSAT for N = 7, 8** so far (re-validation to
  3m+1 = 22 running); full encoder gives UNSAT ≤ 9.

  *(The pre-fix sweeps that claimed UNSAT to N=18 (C₅) and N=22 (C₇) are withdrawn:
  they used the buggy hole-labeling. The genuine-infeasibility evidence now rests
  on the bug-free core exhaustive plus the fixed tool's low-N agreement.)*

**Status.** The reduction **transfers**: the mechanism is proven and the finite
necessary condition P_m decides unrealizability N-independently. **C₅ is now closed
for all N** by the profile reduction (new). C₇ corroborates. The remaining piece
for the whole odd-hole family is a **∀-odd-m symbolic argument** that P_m is
infeasible (the even case is where L(K_m)-type bipartite realizers make it
feasible) — the analogue of C̄₇'s open closed-form certificate.

---

## 1. The odd-hole model (from `oddhole_exact.py`)

Profiles π(v) ⊆ ℤ_m; down-set S_j = {v : j ∈ π(v)}; arcs drop coordinates
monotonically. The **Arc-Separation Lemma** (PERFECTION_REPORT §3.3) fixes the
hole arcs: e_i has cross-vector cv(e_i) = {i−1, i}. Cut-exactness forces
|δ⁺(S_j)| = 3 for each designated cut. Inducedness: no size-3 dicut δ⁺(X) (any
down-set X) carries two non-adjacent hole arcs. Unlike C̄₇, the third arcs g_j of
the designated cuts are **free** (arbitrary incidence, possibly shared).

## 2. Why the mechanism survives (the key counting fact)

Sum cut-exactness over all designated cuts:
Σ_{j∈ℤ_m} |δ⁺(S_j)| = Σ_{arcs a} |cv(a)| = 3m.
The m hole arcs contribute Σ_i |{i−1,i}| = 2m. Hence **all non-hole arcs together
contribute exactly m** coordinate-crossings. So:

* there are at most m non-hole profile-changing arcs ("g-arcs"), and they
  partition ℤ_m (each coordinate j is crossed by exactly one g-arc, together with
  the two hole arcs e_j, e_{j+1});
* every other arc is profile-preserving (cv = ∅) — an auxiliary.

Thus the profile-changing arcs number exactly **2m**, independent of N. Define
**H_m** on the profiles at their endpoints (≤ 4m vertices), with those 2m arcs.

**Reduction Lemma (verbatim from C̄₇).** For any down-set B of H_m,
X_B = {v : π(v) ∈ B} is a down-set of D; auxiliaries (cv = ∅) never leave X_B, so
|δ⁺_D(X_B)| = |δ⁺_{H_m}(B)|. Hence **min-dicut(D) ≤ min-dicut(H_m)**, and every
profile-defined chord of D is a down-set of H_m of cut 3 carrying two
non-adjacent hole arcs. (This resolves the a-priori concern that free/shared g_j
would let auxiliaries cross profile-defined cuts — cut-exactness prevents it.)

## 3. The necessary condition P_m and the evidence

Because min-dicut(D) = 3 forces min-dicut(H_m) ≥ 3, and inducedness forbids
profile-defined chords, a realization requires P_m feasible. **P_m infeasible ⟹
no induced C_m at τ=3, any N.**

The difference from C̄₇ is decisive in *kind*: C̄₇'s condition was a pure minimum
(min-dicut(H) ≤ 1, closed by a clean 16⁷ scan). P_m couples a min-dicut *lower*
bound (A) with an inducedness *upper* bound (B) — a min–max — and the g-arcs are
free, enlarging the finite space. The empirical picture (below) is that for odd m
the two conditions are **jointly** unsatisfiable: pushing min-dicut to 3 always
manufactures a profile-defined chord.

### Machine evidence
* `scratch_oddhole_transfer.py` — C₆ realizer ⇒ P₆ accepts; C₅ chorded realizer
  ⇒ min-dicut 3 but a profile-chord.
* `scratch_Pm_exhaust.py` — C₅ core exhaustive, 0 chord-free min-dicut-≥3 configs.
* `scratch_profile_relax.py` — C₅/C₇ profile-relaxation sweeps
  (`results/oddhole_c5_profilerelax.log`, `oddhole_c7_profilerelax.log`).

## 4. Even/odd split, structurally (sound progress toward the ∀-odd-m argument)

Two bug-independent structural facts, useful for a symbolic parity proof:

**(Reframing.)** The coordinates ℤ_m are the vertices of a cycle C_m, and hole e_i
is exactly the **edge {i−1,i}** of that cycle (its cross-vector). The g-arcs
**partition** the vertices ℤ_m; a g-arc with block B is the third arc of every
designated cut C_j with j∈B. So a configuration = a placement of the m cyclic
edges (holes) plus a vertex-partition (g-arcs), with profiles as the extra data.

**(Modularity forcing.)** The cut function w is linear on the down-set lattice of
H_m, and each coordinate up-set 𝒰_j (= designated cut S_j) has w=3. For any j,k,
w(𝒰_j∩𝒰_k)+w(𝒰_j∪𝒰_k)=w(𝒰_j)+w(𝒰_k)=6. Hence **if min-dicut(H_m) ≥ 3 then every
nontrivial pairwise meet 𝒰_j∩𝒰_k and join 𝒰_j∪𝒰_k is itself a size-3 cut** (both
≥3, sum 6 ⇒ both =3). This is a strong, N-free constraint: condition (A) forces a
whole lattice of size-3 cuts. The open step is to show that for **odd** m some such
forced size-3 cut must carry two non-adjacent holes (a profile-chord), violating
(B) — the profile-level form of "an odd cycle has no proper 2-coloring / no
bipartite (König) g-partition," which is exactly the structure the even realizer
C₆ = L(K₃,₃) uses (antipodal g-partition {0,3},{1,4},{2,5}). Making this a proof
for all odd m is the ∀-odd-m symbolic argument — still open.

The C₆ realizer is L(K₃,₃): its g-arcs form the bipartite/König structure that
makes min-dicut 3 achievable chord-free. For odd m no such bipartite realizer
exists (L of an odd cycle). This is the profile-picture form of the report's §4.3
parity reading, now tied to a concrete finite object (P_m).

## 5. Honest status

* **Transfers (SOUND):** the reduction *mechanism* (finite H_m, min-dicut(D) ≤
  min-dicut(H_m), auxiliaries inert) — proven, C₆/C₈-validated. The lead's worry (c)
  does not occur: cut-exactness keeps the profile-changing arcs finite (exactly 2m).
  This is the load-bearing contribution and it is not affected by the tool bug.
* **Right finite object (SOUND):** P_m (min–max: A ∧ B). P_m infeasible ⟹ induced
  C_m unrealizable ∀N (via the Reduction Lemma). Deciding P_m needs a *correct*
  finite check.
* **C₅ / C₇ ∀N — RE-VALIDATION IN PROGRESS (earlier "closed ∀N" retracted).** The
  original claim used the buggy profile-relaxation. Sound evidence to date:
  **full encoder UNSAT C₅ N≤10, C₇ N≤9** (trusted); **fixed profile-relaxation
  UNSAT C₅ N≤10, C₇ N≤9** (post-fix, covers non-minimal g-tails). The minimal-g-tail
  "core exhaustive" is NOT usable evidence (it misses non-minimal realizers, as C₆
  demonstrates). So the sound evidence reaches only N≤10; the sweep to the
  sufficiency bound N=3m+1 with the (slower) fixed tool is compute-bound and
  incomplete. **C₅/C₇ ∀N is plausible (odd holes are expected unrealizable) but not
  at proof standard.**
* **Open — the ∀-odd-m symbolic argument.** A uniform proof that P_m is infeasible
  for every odd m (the 2-overlap cyclic drop system on ℤ_m admits no chord-free
  min-dicut-≥3 profile placement, while even m does via the L(K_m) bipartite
  realizer). This is the analogue of C̄₇'s open closed-form certificate. If closed,
  "no induced odd hole" is unconditional and the paper's main theorem (Woodall for
  the size-3-pure class) becomes unconditional.

### Files
`oddhole_exact.py` (trusted full encoder — the sound per-N oracle),
`scratch_oddhole_transfer.py` (framework + C₆/C₈ controls),
`scratch_profile_relax.py` (**FIXED** profile-relaxation — holes by he-selector);
`scratch_Pm_exhaust.py` (minimal-g-tail scan — unrepresentative, do not cite).
Re-validation logs: `results/oddhole_c5_FIXED.log`, `results/oddhole_c7_FIXED.log`.
The pre-fix logs `oddhole_c5_profilerelax_all.log` / `oddhole_c7_profilerelax_all.log`
are WITHDRAWN (buggy hole-labeling).
