# Hostile statement review: TreeCycle Gaps (16 main theorems)

Scope: do the definitions in `TreeCycle/Gaps/Defs{Real,Simplex,Graph}.lean` and the 16
statements in `TreeCycle/Gaps/Main.lean` (namespace `TriMarket.Gaps.Main`) say what
`tree_cycle_p1_p7_anor/manuscript.tex` says? Proofs and axioms not reviewed (already audited).
No build was run. Pilot review: `PILOT/STATEMENT_REVIEW.md`.

**Verdict: YES-WITH-STATED-GAPS.** No mismatches. Every statement is FAITHFUL or STRONGER.
The remaining gaps: the lower bound of thm:class(c); prop:simplex only over ℚ; and the pilot's
Lemma B.1 gaps (ℚ only, "fully substitutable"), plus the C.2 paragraph and rem:fractional.
None of these was in scope.

## 1. Definitions

| Lean | Paper | Verdict |
|---|---|---|
| `coreOf v` | core(M) = {p ∈ ℝ^N : p(N) = T, p(S) ≥ v(S) ∀ S} (l. 276–280) | FAITHFUL (ℝ; S = ∅ harmless) |
| `IsCoreMaxIn K i h` | H_i = max{p_i : p ∈ core} | FAITHFUL (attained max) |
| `ProtectedR H θ p` | p_i ≥ θ H_i ∀ i | FAITHFUL |
| `LexLtR`, `upR`, `sortedUpR` | lexicographic order, nondecreasing rearrangement | FAITHFUL (`Tuple.sort` gives a monotone rearrangement) |
| `IsLeximinR K x` | the core point with lex-largest sorted vector, all Km coordinates (l. 305–311) | FAITHFUL on convex sets: strict lex-dominance of every other point is equivalent to "lex-largest" once uniqueness holds, and uniqueness on convex K is the paper's own midpoint argument (L14/L17). Every enumeration is quantified, so no ordering artefact |
| `Market.vR`, `coreR` | v(S) over ℝ, real core of the triangle markets | FAITHFUL; matrices stay the pilot's integer-valued ℚ data, which is the paper's market; `vR_eq` proves vR = ↑v |
| `SubsidyFeasibleR` | feasible set of eq:subsidy over ℝ (l. 1125) | FAITHFUL |
| `toParams` | p ↦ (α, l₀, d_s, r_s, e_s, f_s) (l. 523–545) | FAITHFUL. Checked: α = p(a_{L₀}), l₀ = p(c_{L₀}), d_s = p(b_{O_s}) = `p (1, O k)`, r_s = p(c_{R_s}), e_s = o_s − l_{s−1} uses `L ⟨k⟩` = L_{s−1}, f_s uses `L ⟨k+1⟩` = L_s. h is eliminated; `Params.Feasible` encodes h ≥ 0 as Σ ≤ 1 |
| `Params.Agree`, `SIdx`, `paramsOf`, `coordsOf` | coordinates ((q+1)α, l₀, (d,r,e,f)_s, h) (l. 593–595) | FAITHFUL; |SIdx q| = 4q+3 |
| `GMarket`, `worth`, `gmembers`, `GIsMatching`, `gmatchingsIn`, `v`, `core` | model l. 249–297 | FAITHFUL. One matrix per ordered pair; paper's edge matrix is A u v + (A v u)ᵀ, so worths agree and the two models are interconvertible. Matching = pairwise disjoint teams. Empty matching gives v ≥ 0 |
| `OnGraph M G` | market with sector graph G | FAITHFUL (requires each ordered-pair matrix ≥ 0, slightly stronger than ≥ 0 for the edge sum; harmless, since it only appears in existential conclusions). Loops impossible (`G.Adj` irreflexive) |
| `Admissible` | T > 0, core nonempty (l. 281) | FAITHFUL |
| `Dcol`, `cycE`, `Mcyc` | M_{G,q} (l. 669–758) | FAITHFUL. Orientation checked: the subdivision puts B on v₁–v_new and diag D on v_new–v_old, so the final cycle is v₁ –A– v₂ –C– v₃ –D– v₄ … v_ℓ –B– v₁; Lean has c0→c1 A, c1→c2 C, c k→c(k+1) diag D (2 ≤ k ≤ n+1), c(n+2)→c0 Bᵀ, giving the term B(t_{c0}, t_{c(n+2)}). For n = 0 this is the pilot's triangle worth A t₁t₂ + B t₁t₃ + C t₂t₃. D = column maxima of B (2 on O_s, L_s, s ≥ 1). Other sectors and chords get 0. `c` is injective (L53), so no ordered pair is hit twice |
| `cycLift`, `Pq`, `cycExt`, `cycP` | (z, D, …), P_q, P′ | FAITHFUL (internal to proofs) |
| `oneTeam u₀ v₀` | one player per sector, value one on one edge (l. 974–979) | FAITHFUL |

## 2. Main theorems

| Lean | Paper | Verdict |
|---|---|---|
| `triangle_T_eqR` | lem:triangle, T = 6q+1 | FAITHFUL |
| `triangle_diag_optimalR` | lem:triangle, diagonal optimal | FAITHFUL |
| `triangle_phi_psi_memR` | lem:triangle, φ, ψ ∈ core (ℝ) | FAITHFUL |
| `triangle_phi_geR` | lem:triangle, φ ≥ τ | FAITHFUL |
| `triangle_core_maxR` | eq:ideals over the real core | FAITHFUL |
| `triangle_targetR` | prop:target: H_{c_{L₀}} = 1, leximin exists, x_{c_{L₀}} = 1/(3(q+1)) | FAITHFUL (no hypothesis; pilot gap 2 closed) |
| `triangle_rho_eqR` | prop:rho-triangle, thm:class(b): ρ = 1/(2q+3), positive protected allocation | FAITHFUL (with `triangle_core_maxR` identifying H) |
| `subsidy_T_eqR` | eq:familyvalues, T = 3(2ℓ+1) | FAITHFUL |
| `subsidy_core_maxR` | eq:familyvalues, H_i = 3 (ℝ) | FAITHFUL |
| `subsidy_admissibleR` | prop:family, admissible (ℝ) | FAITHFUL |
| `subsidy_valueR` | s(M^ℓ) = 2ℓ over ℝ, H any real core-max vector | FAITHFUL (hH satisfiable by `subsidy_core_maxR`) |
| `subsidy_omegaR` | prop:family: ω = 2ℓ, k = ℓ+1, equality in eq:integral | FAITHFUL (as pilot: k via |U| = 3(ℓ+1); P being a matching is pilot L27) |
| `triangle_simplex` | prop:simplex: bijection, inverse eq:diagonal-triangle + eq:recursion, affinely isomorphic to a simplex of dim 4q+2 | FAITHFUL over ℚ; WEAKER than the paper in that the core is the ℚ-core (real core not parametrised). Part 3 (affine Φ injective on {Σw = 1}, Φ '' stdSimplex = core, 4q+3 vertices) is exactly an affine isomorphism of a (4q+2)-simplex onto the core |
| `class_a` | thm:class(a), the "more precisely" sentence | FAITHFUL / STRONGER: G need not be connected, q = 0 included. All clauses present: M ∈ MM(G) (`OnGraph` ∧ `Admissible`), 3q+1 labels, edge pair values in {0,1,2}, a positive core allocation, core maxima exist, ρ ≤ 1/(2q+2) for every core-max vector, a player with H = 1, leximin exists, leximin payoff 1/(K(q+1)), K = `Fintype.card V` |
| `class_a_zero` | thm:class(a), c(G) = R(G) = 0 | FAITHFUL. Note: on its own it states the ρ bound and the leximin bound as "for every core-max vector H / every leximin x", without existence; existence for the same market is in `class_a` (and L03/L15 hold for every core here), so it is not vacuous. Player i has H_i = 1 > 0, so i ∈ N₊ and min_{N₊} x/H ≤ ε |
| `class_c_example` | thm:class(c), example half: a market in MM(G) with ρ = 1/K, uniform leximin; c(G) ≤ R(G) ≤ 1/K | FAITHFUL / STRONGER (any connected G with K ≥ 2, not only trees). The lower bound c(G) ≥ 1/K is not stated |

## 3. Skeleton writer's faithfulness notes

1. Rational data for M_q, M^ℓ: agreed, the paper's matrices are integer; `vR` is defined
   over ℝ, not as a cast. Not a gap.
2. Real core maxima proved directly: confirmed from the statements of L27, L28, L32 and
   `triangle_core_maxR`/`subsidy_core_maxR` (they quantify over the real core).
3. ℚ-leximin: correct. `Pilot.Main.triangle_target` still has the leximin hypothesis; the
   README must cite `triangle_targetR`, not the ℚ theorem.
4. prop:simplex over ℚ only: real residual gap; must be stated. `Agree` on k < q is correct
   (indices ≥ q are dead).
5. General model with ordered pairs: sound (see §1).
6. Closed form of M_{G,q}: I checked it against l. 669–758 (orientation above); the Sanity
   4-cycle checks agree. The one-step positive shift (L65) gives the same bound
   1/(K(q+1)) as the paper; the statement does not depend on the proof route.
7. ρ as a bound plus existence of core maxima: fine; ρ is a max over θ ≥ 0 always attained.
8. Leximin uniqueness built in: fine (L15 existence on compact convex sets, L17 uniqueness).
9. thm:class(c) lower bound not stated: confirmed, must be in the gap list.

## 4. Traps

- **ℚ vs ℝ.** All M_q/M^ℓ main theorems are over ℝ with ∀-parts re-proved over ℝ (no density
  argument). Remaining ℚ: `triangle_simplex` and the pilot's Lemma B.1.
- **Fin off-by-one.** `toParams` (k vs s = k+1, L_{s−1} = `L ⟨k⟩`), `cycE` index ranges
  (k = 0, 1, n+2, else 2..n+1), `(c 2, L 0)` = c_{L₀} in sector v₃, `finRotate` closing edge:
  all correct.
- **≤ vs <.** θ ≤ bounds, 0 < p i, 0 < T, 2 ≤ K: correct directions.
- **Missing constraints.** None: core nonnegativity follows from singletons; `Feasible`
  includes h ≥ 0.
- **Vacuous hypotheses.** `class_a`: `Sanity.top3_not_acyclic`. `class_c_example`:
  `Sanity.top2_connected`. `subsidy_valueR`/`subsidy_omegaR`: `H := fun _ => 3` via
  `subsidy_core_maxR`. `triangle_simplex`, all triangle theorems: no hypotheses.
- **Cited theorems as hypotheses.** None; Vazirani's leximin existence is now proved (L15).

## 5. The pilot's five gaps

| Pilot gap | Status |
|---|---|
| 1. Everything over ℚ | CLOSED for M_q and M^ℓ (all 14 statements over ℝ). OPEN for Lemma B.1 (rational P, w, path matrices) and for prop:simplex (ℚ-core) |
| 2. Leximin existence | CLOSED (`triangle_targetR`, and in general for nonempty compact convex sets) |
| 3. Lemma B.1(a) "fully substitutable" | OPEN (out of scope) |
| 4. prop:simplex | CLOSED over ℚ (both directions, inverse, affine isomorphism onto a (4q+2)-simplex); real core not done |
| 5. Not covered: thm:class(a) beyond the triangle, thm:class(c), C.2 paragraph, rem:fractional | thm:class(a) CLOSED (every graph with a cycle, incl. c = R = 0). thm:class(c) example half CLOSED (c(G) ≤ R(G) ≤ 1/K); lower bound OPEN. C.2 paragraph, rem:fractional beyond ℓ = 1: OPEN |

## 6. README gap wording (whole tree-cycle Lean: Pilot + Gaps)

> Lean-certified (TreeCycle/Pilot and TreeCycle/Gaps), for all q, ℓ ≥ 0 and over ℝ:
> lem:triangle; prop:target, including existence of the leximin allocation;
> prop:rho-triangle with eq:ideals and thm:class(b); prop:family with eq:familyvalues;
> thm:class(a) for every finite graph that contains a cycle (connectedness not needed),
> including c(G) = R(G) = 0; the example half of thm:class(c), c(G) ≤ R(G) ≤ 1/K, for every
> connected G with K ≥ 2; prop:simplex over ℚ; Lemma B.1 (lem:network). Values ρ and s are
> stated as an attaining point plus a bound valid for every core-maximum vector. Gaps:
> 1. thm:class(c), lower bound: that on a tree the leximin allocation is 1/K-protected
>    (prop:leximin, with lem:tree-core, lem:cut, lem:clip, prop:sector), and hence
>    c(G) = R(G) = 1/K, is not formalized.
> 2. prop:simplex is certified for the rational core of M_q (both directions, the inverse,
>    and an affine isomorphism onto a simplex of dimension 4q+2); the real core is not
>    parametrised in Lean.
> 3. Lemma B.1 is certified only for rational P, pair values w and path matrices.
> 4. Lemma B.1(a): Lean proves the exchange inequality (eq:exchange), i.e. M♮-concavity of
>    g(Z) = u(Z∩X, Y\Z) and of Z ↦ g(E\Z), for all three valuation types. The step to "fully
>    substitutable" (Hatfield–Kojima–Kominers Def. C.1, via Fujishige–Yang 2003 and the
>    demand correspondence) is cited, not formalized.
> 5. Not covered: the "Application of Proposition C.2" paragraph and Remark rem:fractional
>    beyond ℓ = 1.
>
> The rational pilot theorem `Pilot.Main.triangle_target` keeps a leximin-existence
> hypothesis; cite `Gaps.Main.triangle_targetR` instead.
