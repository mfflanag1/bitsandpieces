# C₅ closed for all N — the sufficiency-bound reduction 3m+1 → 2m+1, and the N=11 UNSAT

**Result.** The size-3 min-cut conflict graph of a τ=3 digraph contains **no
induced C₅**, for every number of vertices N. Since C̄₅ ≅ C₅, this also excludes
the smallest odd **antihole**. So C₅ — the smallest member of *both* the odd-hole
and the odd-antihole families, and the smallest open case of the perfection
conjecture — is settled unconditionally.

This upgrades the trusted status from "C₅ UNSAT for N ≤ 10 (compute-bound)" to
"C₅ excluded ∀N", via a rigorous reduction of the sufficiency bound to **N = 2m+1**
(= 11 for m=5) plus the profile-relaxation UNSAT verdict at exactly that N.

---

## 1. The two ingredients

Write H_m for the finite profile digraph of the odd-hole model
(`ODDHOLE_PROFILE_REDUCTION.md` §1–2): profiles ⊆ ℤ_m, the m **hole arcs** e_i
with fixed cross-vector cv(e_i)={i−1,i} (Arc-Separation Lemma), and the **g-arcs**
whose cross-vectors **partition** ℤ_m. A *P_m-feasible configuration* is a placement
of these ≤2m profile-changing arcs (choice of tail profiles) with
**(A)** min-dicut(H_m) ≥ 3 and **(B)** no profile-defined chord (no down-set of
H_m of cut 3 carrying two non-adjacent hole arcs).

**Ingredient 1 (Necessity — the Reduction Lemma, established).** Any τ=3 digraph D
whose conflict graph has an induced C_m yields a P_m-feasible configuration:
min-dicut(D) ≤ min-dicut(H_m) so 3 ≤ min-dicut(H_m) [(A)], and inducedness gives
(B). (Same mechanism as C̄₇'s Lemma R, `DEGREE_BALANCE_PROOF.md` §3.2; auxiliaries
are inert — machine-checked there 0/360, and the counting that bounds the
profile-changing arcs to ≤2m is `ODDHOLE_PROFILE_REDUCTION.md` §2.) Hence

> induced C_m at τ=3 (any N) ⟹ P_m feasible.  Contrapositive:
> **P_m infeasible ⟹ no induced C_m at τ=3 for any N.**

**Ingredient 2 (Sufficiency — NEW, proven in §2 below).**

> **P_m feasible ⟹ the profile-relaxation encoder is SAT at N = 2m+1.**
> Contrapositive: **profile-relaxation UNSAT at N=2m+1 ⟹ P_m infeasible.**

Chaining the two contrapositives: **profile-relaxation UNSAT at N=2m+1 ⟹ no
induced C_m for any N.** For m=5 the target N is **11**, and §3 records the UNSAT.

---

## 2. The sufficiency bound is 2m+1 (rigorous)

We show every P_m-feasible configuration is realized by the encoder — a simple DAG
meeting all base constraints and with every profile-defined down-set of cut ≥3 and
chord-free — on at most **2m+1** vertices. (The prior report's 3m+1 double-counted:
it took V ≤ 2m+1 distinct profiles *and* added +m for splits, but those are
mutually exclusive extremes.)

**Notation.** Let the configuration have r g-arcs, so m+r profile-changing arcs
(m ≤ r+m ≤ 2m, since r ≤ m). Let V = #distinct profiles appearing among their
endpoints, and let k = #g-arcs that are **parallel** to a hole arc (share the same
ordered (tail-profile, head-profile) pair). All arcs strictly drop profile-size
(cv ⊆ tail, head = tail∖cv), so every arc goes large→small; there are no directed
2-cycles and no anti-parallel pairs.

**(i) H_m is weakly connected.** If not, a whole weak component B is a nontrivial
down-set with no arc entering *or* leaving, so min-dicut(H_m)=0 < 3, contradicting
(A). ∎

**(ii) The only possible multi-edges are g∥hole, and each saves one undirected
edge.** Two profile-changing arcs coincide as an ordered profile-pair iff they have
equal tails and equal heads, hence equal cross-vectors. Distinct hole arcs have
distinct windows; distinct g-arcs have disjoint (hence distinct) blocks; so the
only coincidences are between a hole arc e_i (cv={i−1,i}) and a g-arc whose block
is exactly {i−1,i} — a parallel pair. There are k of them. In the underlying
undirected multigraph each parallel pair is two arcs on one edge, so the number of
**distinct** undirected edges is E = (m+r) − k.

**(iii) Vertex count.** A connected graph on V vertices has ≥ V−1 distinct edges,
so by (i)+(ii): V ≤ E + 1 = (m+r) − k + 1. Realize the configuration with **one
vertex per distinct profile** (V vertices), then **split each parallel pair** by
adding one duplicate-profile vertex so the two coincident arcs get distinct heads
(u→w for the hole, u→w′ for the g-arc, π(w)=π(w′)); k splits, +k vertices. Total

> V + k ≤ (m+r) − k + 1 + k = **m + r + 1 ≤ 2m + 1.**   ∎

**(iv) The realization is a valid encoder solution.** Order vertices by profile
size descending (a valid topological order, since arcs drop size; ties — equal
profiles from splits — arbitrary). Subset ⟹ lex-greater, so this order also
satisfies the encoder's lexicographic profile symmetry-breaking. Each non-parallel
arc sits on a distinct vertex pair; each split makes the parallel pair's two arcs
distinct — a **simple** DAG. Every coordinate j is crossed by exactly {e_j, e_{j+1},
its unique g-arc}=3 arcs (splitting preserves this: both u→w and u→w′ still cross
{i−1,i}), so cut-exactness holds and the hole selectors carry cv(e_i)={i−1,i}.
Finally, profile-defined down-sets X_𝒰 of D correspond exactly to down-sets of H_m
(auxiliaries inert), so their cuts equal H_m's cuts ≥3 [(A)] and are chord-free
[(B)]. Thus the encoder is SAT at N = V+k ≤ 2m+1; padding up with duplicate-profile
vertices (monotonicity, `ODDHOLE_PROFILE_REDUCTION.md`) gives SAT at exactly 2m+1. ∎

**Machine check (even oracles).** Extracting H_m from genuine induced realizers and
computing (V, r, k, connectivity, min-dicut(H_m)) — `scratch_suffbound_check.py`:

| control | V | r (g-arcs) | k (parallel) | weakly conn. | min-dicut(H_m) | V+k | 2m+1 |
|---|---|---|---|---|---|---|---|
| C₆ (=L(K₃,₃)) | 6 | 3 | 0 | yes | 3 | 6 | 13 |
| C₈            | 8 | 4 | 0 | yes | 3 | 8 | 17 |

Both satisfy V+k ≤ 2m+1 with room to spare. Note the even realizers use **antipodal
(non-adjacent) size-2 g-blocks** (C₆: {0,3},{1,4},{2,5} — the König/bipartite
structure), which are structurally never parallel to the adjacent hole windows, so
k=0. (The bound tolerates k>0 anyway via (iii).)

---

## 3. The computation and the C₅ theorem

**Tool trust.** The profile-relaxation (`scratch_profile_relax.py`) identifies hole
arcs by the **he-selector** (the fix for the withdrawn shape-based bug). Validated
against the even control **C₈**: correctly **SAT at N=9,10** (genuine realizability)
— confirming the fix. (The stale `results/oddhole_c8_oracle.log` C₈-UNSAT verdicts
and `oddhole_c5_profilerelax_all.log`'s "UNSAT to 18" are the **old buggy** tool and
must not be cited.) Every clause the relaxation adds is a genuine necessary
condition (tau≥3 on an actual down-set, or no-chord), so an UNSAT verdict is sound:
no induced C₅ on ≤N vertices.

**Verdict.** C₅ profile-relaxation at **N = 11 = 2·5+1 : UNSAT**, triple-guarded:

> - Glucose3, 171 CEGAR rounds, 1118 s — `results/c5_close_run.log`.
> - **Independent solver** cadical153, 169 rounds, 1541 s — `results/c5_reverify_cadical.log`.
>   (Different backend, same sound clause generation; agrees.)
> - **Symmetry-breaking guard**: with the lex symmetry-breaking **disabled**, C₅ is
>   still UNSAT at N=7 (199 rounds) — `results/c5_symbreak_check.log`. So the UNSAT
>   is not an artifact of over-pruning. (N=8 symbreak-off exceeds budget, as
>   expected without pruning; not needed.)

Since 11 = 2·5 + 1, §2 gives P₅ infeasible, and §1 gives:

> **Theorem.** No τ=3 digraph has an induced C₅ in its size-3 min-cut conflict
> graph, for any N. Equivalently (C̄₅≅C₅) no induced C̄₅. ∎

By the reduction to Woodall (`TAU3_REPORT` §1), this removes C₅/C̄₅ from the
perfection residual permanently; the surviving obstructions are the **larger odd
holes C₇, C₉, …** (their 2m+1 targets are 15, 19, … — beyond current compute) and
nothing else on the antihole side (ω≤3 + C̄₇ already closed).

---

## 4. Why GHS's 3 disjoint transversals do NOT close the odd holes (negative result)

GHS Thm 4 gives, at τ=3, three disjoint **B_min-dijoins** (transversals meeting
every *minimum* dicut). Each size-3 minimum dicut is hit once by each ⟹ a global
**rainbow 3-colouring** c: every minimum dicut's three arcs get colours {1,2,3}.

Restricted to a hypothetical induced C_m, cut C_i={e_i,e_{i+1},g_i} rainbow forces
only: c(e_i)≠c(e_{i+1}) (a **proper 3-colouring of the cycle**), with c(g_i) the
complementary third colour, = 6−c(e_i)−c(e_{i+1}). For **odd** m this system is
**satisfiable** (χ(C_odd)=3): no contradiction.

The reason it *cannot* work, cleanly: this colouring exists for a bare induced C_m
in **any** graph (an odd cycle is 3-colourable), so it is a **consequence** of a
realization and can never be an **obstruction** to one. Strengthening with
corner-closure (modularity forces the meets S_j∩S_k to be extra size-3 rainbow
cuts) does not help: δ⁺(S_j∩S_k) = {e_i : i∈{j,j+1,k,k+1}, {j,k}⊆π(tail e_i)} ∪
g-arcs, and whether it carries two non-adjacent holes (a chord) depends on profile
membership facts the colouring does not pin. The g_i can moreover all be **private**
(singleton blocks), so even "shared-g forces equal colours" yields nothing.

**Conclusion.** The odd-hole obstruction is genuinely **arc-level** — the no-chord /
interior-min-cut-closure condition = P_m infeasibility, precisely what §1–3 attack —
and GHS's transversal machinery supplies only the modular closure the profile lane
already uses. This retires the transversal-colouring lever with a proof.

## Files
- `scratch_profile_relax.py` — fixed profile-relaxation (holes by he-selector).
- `scratch_c5_close.py` / `results/c5_close_run.log` — C₅ N=11 UNSAT.
- `scratch_c5_reverify.py` / `results/c5_reverify_cadical.log` — independent-solver re-verify.
- `scratch_suffbound_check.py` — the (V,r,k,connectivity,min-dicut(H_m)) counting check on even oracles.
