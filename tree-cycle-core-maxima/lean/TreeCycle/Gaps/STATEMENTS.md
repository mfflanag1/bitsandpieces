# Gaps skeleton: closing the pilot's stated gaps (tree–cycle paper)

Paper: `publication_wave_2026-11-09/tree_cycle_p1_p7_anor/manuscript.tex` (line numbers below
refer to that file). Gap list: `PILOT/STATEMENT_REVIEW.md` §3 and §5. Lean 4.32.1 + Mathlib,
library `TreeCycle`, directory `TreeCycle/Gaps/`, namespace `TriMarket.Gaps` (main theorems in
`TriMarket.Gaps.Main`). The pilot (`TreeCycle/Pilot/`, all 58 lemmas proved) is not changed and
is imported.

## Layout and workflow

| File | Role | Frozen? |
|---|---|---|
| `DefsReal.lean`, `DefsSimplex.lean`, `DefsGraph.lean` | definitions only (plus the one-line `gempty_mem`) | yes (hash) |
| `L01_…` – `L76_…` | one lemma per file, proof `sorry` (L59 `chain_ineq` proved as the worked example) | statement frozen |
| `Main.lean` | the main theorems, assembled from the lemmas and the pilot's main theorems; no `sorry` | yes (hash) |
| `Sanity.lean` | fully proved checks (see below) | yes (hash) |

* `lake build TreeCycle.Gaps.Main` builds everything; the only warnings from `TreeCycle/Gaps/`
  are `declaration uses 'sorry'` in the 75 unproved lemma files (the pilot's own linter
  warnings are replayed too).
* `GAPS/check_lemma.sh TreeCycle/Gaps/LNN_name.lean [--deps-may-sorry]` checks one lemma
  (same six checks as the pilot's script: frozen hashes, forbidden tokens, statement equal to
  `GAPS/frozen/LNN_name.stmt`, module builds, frozen statement re-elaborates to the lemma's
  type, `#print axioms` within {propext, Classical.choice, Quot.sound}; `--deps-may-sorry` gives
  a CONDITIONAL PASS when `sorryAx` only comes from unfinished upstream Gaps lemmas).
  `GAPS/frozen/HASHES.sha256` covers the three Defs files, `Main`, `Sanity`, every file of the
  pilot (`TreeCycle/Pilot/*.lean`), the base library files (`TreeCycle/*.lean`),
  `GAPS/lemma_tools.py` and `GAPS/MANIFEST.json`.
* `GAPS/MANIFEST.json`: per lemma `file, lemma_name, full_name, group, depends_on,
  difficulty_guess, hint`. Groups `realgen` (17), `realtri` (17), `simplex` (10), `graph` (8),
  `cycle` (19), `oneteam` (5) can run as waves in dependency order.
* `PILOT/` is the pilot's own check folder and is untouched; the Gaps check folder is `GAPS/`
  (not `PILOT/`), so that the pilot's frozen hash list keeps working.

## Scope

| Gap (review §5) | Status here |
|---|---|
| 1. ℚ → ℝ for `M_q` and `M^ℓ` | **In scope, directly.** All 14 `M_q`/`M^ℓ` main theorems restated over ℝ (real cores, real core maxima, real protection, real subsidy). `∃`-parts transfer by casting (L19); `∀`-parts are re-proved over ℝ (L21–L33, real copies of the pilot's L02, L13–L18, L25, L26, L36, L38). No density / LP-exactness argument is used. |
| 2. Leximin existence | **In scope.** General theorem (L15): every nonempty compact convex `K ⊆ ℝ^N` has a (unique, L17) leximin point; the core is compact and convex (L01, L02). `triangle_targetR` has no hypothesis. The `ℚ` statement `Pilot.Main.triangle_target` keeps its hypothesis (see "Faithfulness" 3). |
| 3. `prop:simplex` | **In scope, over ℚ** (the pilot's `Params`, `alloc` are rational): both directions, the bijection, and "affinely isomorphic to a simplex of dimension `4q+2`" as an affine map from `ℚ^(4q+3)` injective on `Σ w = 1` that maps the standard simplex onto the core. |
| 4a. `thm:class`(a) for every graph with a cycle | **In scope.** New general model (markets on an arbitrary sector graph, L45–L52), the market `M_(G,q)` in closed form, all claims of (a), and `c(G) = R(G) = 0`. |
| 4c. `thm:class`(c) | **Partly.** In scope: the example half (`c(G) ≤ R(G) ≤ 1/K`: the one-team market on any connected `G` with `K ≥ 2` has `ρ = 1/K`, uniform leximin). **Out of scope:** the lower bound (`prop:leximin`: on a tree the leximin allocation is `1/K`-protected, via `lem:tree-core`, `lem:cut`, `lem:clip`, `prop:sector`). It is elementary but not finite: it needs rooted orientations of an arbitrary tree, subtree cut coordinates, re-rooting with relabelling invariance of the leximin point, and the existence of maximum-weight perfect matchings on every edge; that is a separate project of its own (estimated 40+ lemmas, several hard), not a gap-closing step. |
| B.1(a) "fully substitutable" | Out of scope, as instructed. |

## Definitions

| Lean | Paper | Notes |
|---|---|---|
| `coreOf v` (`DefsReal`) | `core(M) = {p ∈ ℝ^N : p(N) = T, p(S) ≥ v(S)}` (l. 276–280) | generic real TU game |
| `IsCoreMaxIn K i h` | `H_i = max{p_i : p ∈ core}` (l. 300–302) | attained max, real copy of `IsCoreMax` |
| `ProtectedR H θ p` | `p_i ≥ θ H_i` (l. 306–307) | real copy of `Protected` |
| `LexLtR`, `upR`, `sortedUpR`, `IsLeximinR` | leximin allocation (l. 305–311) | real copies of `LexCore.LexLt/up/sortedUp/IsLeximin`, same shape (all `Km` coordinates, every enumeration, uniqueness built in) |
| `Market.vR`, `Market.coreR`, `payR` | `v(S)`, core over ℝ | the pilot's `Market` keeps its rational matrices (the paper's `M_q`, `M^ℓ` have integer entries); `vR` is the max over matchings of the worths computed in ℝ, and `vR_eq` (L18) shows it equals the cast of `v` |
| `SubsidyFeasibleR M H y` | feasible set of (`eq:subsidy`) over ℝ (l. 1125–1128) | |
| `sumUR`, `castR` | `p(U_q)` (`eq:unmatched`, l. 505–508); cast `ℚ^N → ℝ^N` | |
| `toParams q p` (`DefsSimplex`) | `p ↦ (α, l₀, d_s, r_s, e_s, f_s)` (l. 523–545) | `e_s = o_s − l_(s−1)`, `f_s = l_s − α − r_s − d_s − o_s`; `h` is implicit in the pilot's `Params` (it is `1 − (q+1)α − l₀ − Σ(…)`) |
| `Params.Agree q` | equality of parameter vectors | the pilot's `Params` has `ℕ`-indexed families; only `k < q` matter |
| `SIdx q`, `paramsOf`, `coordsOf` | the coordinates `((q+1)α, l₀, (d,r,e,f)_s, h)` of l. 593–595 | `SIdx q = Unit ⊕ Unit ⊕ (Fin q × Fin 4) ⊕ Unit`, `4q+3` elements |
| `GMarket V J`, `worth`, `gmembers`, `gpay`, `GIsMatching`, `gmatchingsIn`, `v`, `core` (`DefsGraph`) | markets on a sector graph (l. 249–297) | sectors `V`, labels `J`, one real matrix `A u v` per ordered pair; `w(t) = Σ_u Σ_v A u v (t u) (t v)`. The paper's edge `uv` carries `A u v + (A v u)ᵀ` |
| `GMarket.OnGraph M G` | "`M` is a market with sector graph `G`" (l. 252–255, 281–285) | matrices nonnegative and zero off the edges of `G` (zero matrices on edges allowed, as in the paper) |
| `GMarket.Admissible` | admissible: `T > 0`, core nonempty (l. 281) | |
| `Dcol`, `cycE`, `Mcyc q n c` | `M_(G,q)` (l. 669–685, 739–758) | closed form of `M_q` after `n = ℓ − 3` subdivisions of the `B`-edge with `D` = column maxima of `B` (`2` on `O_s, L_s`, `s ≥ 1`) and zero sectors: cycle edges `c0→c1: A`, `c1→c2: C`, `c k→c (k+1): diag D` (`2 ≤ k ≤ n+1`), `c (n+2)→c0: Bᵀ`; all other pairs zero. `Sanity` checks this on the 4-cycle |
| `cycLift q n c z` | `(z, D, …, D, 0, …, 0)` of `lem:transfer`(a) | |
| `Pq`, `cycExt`, `cycP` | `P_q` (l. 491–503) and its extension `P'` (`lem:transfer`(c)) | extension by the sector-3 label `t_v` in every new sector |
| `oneTeam u₀ v₀` | the one-team market of the proof of `thm:class`(c) (l. 974–979) | `J = Unit` |

## Main theorems (`TreeCycle/Gaps/Main.lean`)

### (1) Gap 1 and 2: `M_q` and `M^ℓ` over ℝ

| Lean | Paper | Statement | Verdict |
|---|---|---|---|
| `triangle_T_eqR` | `lem:triangle` (l. 434), `T = 6q+1` | `(Mq q).vR univ = 6q+1` | faithful |
| `triangle_diag_optimalR` | `lem:triangle` | diagonal is a matching of worth `vR univ` | faithful |
| `triangle_phi_psi_memR` | `lem:triangle` | `φ, ψ ∈ coreR` | faithful |
| `triangle_phi_geR` | `lem:triangle` | `φ ≥ 1/(3(q+1))` | faithful |
| `triangle_core_maxR` | `prop:rho-triangle`, `eq:ideals` (l. 598–606) | `∀ i, IsCoreMaxIn coreR i (H q i)` | faithful (max over the real core) |
| `triangle_targetR` | `prop:target` (l. 510–519) | `c_(L_0)` has real core maximum 1, **a leximin point of the real core exists**, and every leximin point pays `1/(3(q+1))` | faithful; the pilot's leximin-existence gap is closed |
| `triangle_rho_eqR` | `prop:rho-triangle`, `thm:class`(b) | `p*` real core, `1/(2q+3)`-protected w.r.t. `H`, positive; every real `θ`-protected core point has `θ ≤ 1/(2q+3)` | faithful (with `triangle_core_maxR` identifying `H`) |
| `subsidy_T_eqR`, `subsidy_core_maxR`, `subsidy_admissibleR` | `prop:family`, `eq:familyvalues` (l. 1389–1394) | `T = 3(2ℓ+1)`, `H_i = 3` over ℝ, admissible over ℝ | faithful |
| `subsidy_valueR` | `eq:familyvalues`, `s(M^ℓ) = 2ℓ` | for any real core-max vector `H`: `ystar` feasible with `y(N) − T = 2ℓ`, every real feasible `y` has `y(N) − T ≥ 2ℓ` | faithful |
| `subsidy_omegaR` | `prop:family`, `ω = 2ℓ`, `k = ℓ+1`, equality in `eq:integral` | as the pilot's `subsidy_omega`, with real `H` | faithful |

### (2) Gap 3: `prop:simplex` (l. 551–596)

`triangle_simplex q`:
1. every `p ∈ core(M_q)` gives a solution of (`eq:simplex`) and `alloc q (toParams q p) = p`;
2. every solution `π` gives `alloc q π ∈ core` and `toParams q (alloc q π)` agrees with `π`;
3. there is an affine map `Φ : ℚ^(SIdx q) →ᵃ ℚ^N`, injective on `{Σ w = 1}`, with
   `Φ '' stdSimplex = core(M_q)`, and `|SIdx q| = 4q+3`.

Verdict: faithful over ℚ. (1)+(2) are the bijection with inverse (`eq:diagonal-triangle`,
`eq:recursion`); (3) is "affinely isomorphic to a simplex of dimension `4q+2`" (an injective
affine image of the standard simplex on `4q+3` vertices; `Φ` uses the coordinate `(q+1)α`, as
the paper does in l. 593). **Not over ℝ**: the pilot's `Params`/`alloc` are rational and were
not duplicated; the real core of `M_q` is not parametrised.

### (3) Gap 4a: `thm:class`(a) (l. 357–366, proof l. 739–783)

`class_a G hG q` for every finite sector set `V` and every `G : SimpleGraph V` with
`¬ G.IsAcyclic`, every `q`: there is `M : GMarket V (Lab q)` with
`M.OnGraph G`, `M.Admissible`, `|Lab q| = 3q+1` players per sector, all pair values
`A u v i j + A v u j i ∈ {0,1,2}`, a core allocation with all coordinates positive, core maxima
exist, `ρ(M) ≤ 1/(2q+2)` (for every core-max vector `H`, every `θ`-protected core point has
`θ ≤ 1/(2q+2)`), and a player (`c_(L_0)`, i.e. `(c 2, L 0)`) with core maximum `1`, an existing
leximin point, and leximin payoff `1/(K(q+1))`, `K = |V|`.

`class_a_zero`: for every `ε > 0` there is such a market with `ρ ≤ ε` and a player of core
maximum 1 whose leximin payoff is `≤ ε`; i.e. `R(G) = c(G) = 0`.

Verdict: faithful. Stronger than the paper in two harmless ways: connectedness of `G` is not
assumed, and `q = 0` is included.

### (4) Gap 4c, example half: `thm:class`(c) (l. 367–370, proof l. 972–981)

`class_c_example G hG hK`: for every connected `G` on `K ≥ 2` sectors, the one-team market
is a market on `G`, admissible, every core maximum is 1, the uniform vector is a
`1/K`-protected core allocation, no core allocation is more than `1/K`-protected, and the
leximin point exists and is uniform. This is `c(G) ≤ R(G) ≤ 1/K` and "there is a market in
`MM(G)` with `ρ(M) = 1/K`". It holds for every connected `G`, not only trees. The lower bound
`c(G) ≥ 1/K` for trees is **not** stated (out of scope, see above).

## Lemma groups

| Group | Lemmas | Content |
|---|---|---|
| realgen | L01–L17 | compactness, convexity of `coreOf`; existence of core maxima; continuity and enumeration-independence of the sorted vector; lexicographic maximisation on compact sets; uniqueness via the midpoint; existence of the leximin point; real `min_ge`; uniqueness |
| realtri | L18–L34 | `vR = ↑v`; casting rational core points; real `lem:core`, diagonal tightness; real copies of the pilot's L13–L18, L25, L26, L36, L38 |
| simplex | L35–L44 | `toParams` and its inverse `alloc`; simplex coordinates; injectivity; affinity; card |
| graph | L45–L52 | `lem:core`, `lem:partial`(i),(iii), diagonal tightness and sector-constant shifts for a general sector graph |
| cycle | L53–L71 | a cycle from `¬ IsAcyclic`; worth and lift formulas; iterated `lem:transfer`(a)–(d); matching `P'`, unmatched count `K(q+1)`; leximin payoff; core maxima; `ρ` bound |
| oneteam | L72–L76 | the one-team market |

Difficulty mix: 26 easy, 42 medium, 8 hard (L09 `exists_lexMax_prefix`, L14 `lexLtR_midpoint`,
L43 `simp_affine`, L53 `cycle_of_not_acyclic`, L60 `cyc_lift_covers`, L64 `cyc_pair_values`,
L66 `cyc_matching`, L67 `cyc_unmatched`). Most of the hard ones are bookkeeping (Fin index
arithmetic, sums over `Fin (n+3)` and `SIdx q`, Mathlib's walk API), not mathematics. About a
dozen `realtri` lemmas are near-verbatim real copies of proved pilot lemmas (named in their
hints).

## Faithfulness notes, weakenings and strengthenings

1. **Data stay rational for `M_q`, `M^ℓ`.** Over ℝ the allocations, protection levels, core
   maxima and subsidies are real; the pair-value matrices are the pilot's `ℚ` (integer) ones.
   This is the paper's market. `vR` is defined over ℝ from the matchings and proved equal to
   the cast of `v` (L18), so no rational coalition function hides in the real statements.
2. **Real core maxima are proved, not transferred.** `triangle_core_maxR` and
   `subsidy_core_maxR` bound every real core allocation directly (L27, L28, L32).
3. **`ℚ`-leximin.** The pilot's `ℚ` theorem `triangle_target` is unchanged and keeps its
   hypothesis. Its non-vacuity would need the real leximin point to be rational (successive
   LPs with rational data); that is not formalized. The real statement `triangle_targetR`
   needs no hypothesis and is the one to cite.
4. **`prop:simplex` over ℚ only** (see (2)). The bijection is stated with `Params.Agree`
   (equality on the indices `k < q`) because `Params` carries `ℕ`-indexed families.
   "Dimension `4q+2`" is an injective affine image of the standard simplex on `4q+3` vertices.
5. **General model.** One matrix per ordered pair of sectors; the paper's edge matrix is
   `A u v + (A v u)ᵀ`. `OnGraph` forces `A u u = 0` (graphs are loopless). Pair values are
   stated for the edge matrix. Players outside every team of a matching are counted exactly as
   in the paper (`univ \ P.biUnion gmembers`).
6. **`M_(G,q)` is given in closed form**, not by iterating the two operations of
   `lem:transfer`. It is the market those operations produce (subdividing the `B`-edge `n`
   times with the column maxima `D`, then zero sectors and zero matrices on all other edges,
   including chords); `Sanity` checks the edge matrices on the 4-cycle. The proof follows the
   paper's iterated `lem:transfer`(a)–(d) (lemmas L60–L71), except that the positive allocation
   is produced in one sector-constant shift (L65) instead of `K − 3` successive shifts; both
   give coordinates `≥ 1/(K(q+1))`.
7. **`ρ` is stated as a bound for every core-max vector `H`**, together with existence of
   core maxima (so the bound is not vacuous); `ρ(M)` itself is not defined as a number.
8. **Leximin points.** `IsLeximinR` has uniqueness built in; existence (L15) is proved for any
   nonempty compact convex set, which covers every core in this skeleton.
9. **`thm:class`(c) lower bound not stated.** No Lean statement claims that on a tree the
   leximin allocation is `1/K`-protected.

## Sanity (`Sanity.lean`, fully proved)

* `top3_not_acyclic`: `⊤` on `Fin 3` is not acyclic (so `class_a` applies); `cycle_hyps`,
  `cycle4_hyps`: explicit injective cycles satisfying the hypotheses of the cycle lemmas;
  `top2_connected`: hypotheses of `class_c_example`.
* `mcyc_edge01/12/23/30`, `mcyc_reverse_and_chords`: on the 4-cycle (`q = 1`, `n = 1`)
  the edges carry `A`, `C`, `diag D`, `Bᵀ`, and reversed pairs and the chords `0-2`, `1-3`
  carry zero. `dcol_colmax`, `dcol_values`: `D` is the column maximum of `B`. `pq1`: `P_1`.
* `phi1_coords`, `phi1_recovered`, `pstar1_coords`, `pstar1_recovered`,
  `pstar1_coords_values`: for `q = 1`, `φ` and `p*` (Table `tab:small-protection`) have
  simplex coordinates in the standard simplex, `Φ` recovers them, and `p*` has coordinates
  `(q+1)α = l₀ = h = 1/5` as in the proof of `prop:rho-triangle`.
