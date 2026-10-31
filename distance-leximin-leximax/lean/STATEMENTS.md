# Lean statements: the distance between the leximin and leximax core allocations

Lean 4 (v4.32.1) with Mathlib (tag `v4.32.1`). Library `DistanceLeximin`.
No `sorry`, `admit`, `native_decide` or new axioms. Every theorem listed below
depends only on `propext`, `Classical.choice`, `Quot.sound` (see `AXIOMS.txt`,
produced by `lake env lean AxiomCheckDistance.lean`). Some finite checks use
`decide +kernel`, which is checked by the kernel and adds no axioms.

Reproduce: in this folder, with Mathlib available through Lake,
`lake build` and then `lake env lean AxiomCheckDistance.lean`. Once Mathlib is
built, the library builds in a few minutes.

Status: the statements below are machine-checked. The upper bounds
`s_5 ≤ 1/2` and `s_6 ≤ 2/3` (Theorem `thm:upper56`) are **not** formalized.

## Definitions (`DistanceLeximin/Leximin.lean`)

| Lean | Mathematics |
|---|---|
| `LexCore.LexLt a b` | strict lexicographic order on `Fin n → ℚ` |
| `LexCore.up f`, `LexCore.down f` | nondecreasing / nonincreasing rearrangement (`Tuple.sort`) |
| `LexCore.sortedUp e y`, `sortedDown e y` | the same for `y : ι → ℚ` through an enumeration `e : ι ≃ Fin n` |
| `LexCore.IsLeximin K x` | `x ∈ K` and every `y ∈ K`, `y ≠ x`, has `y↑ <lex x↑` (for every enumeration). So `x = Lmin(K)`, including uniqueness |
| `LexCore.IsLeximax K z` | `z ∈ K` and every `y ∈ K`, `y ≠ z`, has `z↓ <lex y↓`. So `z = Lmax(K)` |
| `LexCore.core v` | `{y : y(N) = v(N), y(S) ≥ v(S) for all S}` |
| `LexCore.IsExact v` | every `v(S)` is attained by some core allocation |
| `LexCore.minGame u` | the game `S ↦ min_j u^j(S)` (minimum of additive games) |
| `LexCore.l1dist x z` | `‖x − z‖₁` |

`ρ(v)` is stated as `l1dist x z / v univ` with `x`, `z` the certified leximin and
leximax allocations.

General lemmas:

| Lean | Mathematics |
|---|---|
| `lexLt_up_of_threshold`, `lexLt_sortedUp_of_threshold` | level-set criterion: if `x` and `y` agree on every coordinate below `t` (in either vector) and `y` has more coordinates `≤ t`, then `y↑ <lex x↑` |
| `lexLt_down_of_threshold`, `lexLt_sortedDown_of_threshold` | the mirror criterion for `↓` |
| `down_eq_neg_up_neg` | `f↓ = −((−f)↑)` |
| `IsLeximin.min_ge` | a leximin point maximizes the smallest coordinate |
| `minGame_univ`, `gen_mem_core`, `minGame_exact`, `minGame_singleton`, `core_nonneg`, `comb_mem_core`, `core_convex` | Section `sec:exact` opening remark: for generators with a common total `T`, every generator and every convex combination of generators is a core allocation, `v(N) = T`, the game is exact, and singleton worths vanish when every player has a zero coordinate |

## Lemma `lem:overlap` (`DistanceLeximin/Overlap.lean`)

| Lean | Mathematics |
|---|---|
| `IsMaximin K x`, `IsMinimax K z` | `x` maximizes `min_i x_i`, `z` minimizes `max_i z_i` over `K` |
| `exists_argmin_not_increase` | for convex `K`, some minimal coordinate of a maximin point does not increase towards any other point of `K` |
| `overlap_bound` | convex `K ⊆ Δ_T`, `n ≥ 2`: `T ≤ (n−1)·Σ min(x_i, z_i)` |
| `l1dist_eq_overlap` | `‖x−z‖₁ = 2T − 2 O(x,z)` |
| `rho_le` | `‖x−z‖₁ / T ≤ 2 − 2/(n−1)` |
| `IsLeximin.isMaximin` | a leximin point is a maximin point |

## Proposition `prop:lower56` (`DistanceLeximin/Distance56.lean`)

Players are `0, …, n−1`; the paper numbers the five players `1, …, 5`.

| Lean | Mathematics |
|---|---|
| `v5 = minGame ![g5, h5]` | (a) `v = min(g, h)`, `g = (1,0,0,1,2)`, `h = (0,1,3,0,0)` |
| `v5_total`, `v5_exact`, `v5_singleton` | `T = 4`, `v` exact, zero singleton worths |
| `x5_leximin` | `Lmin(v) = (1/2, 1/2, 5/4, 1/2, 5/4)` |
| `z5_leximax` | `Lmax(v) = (1, 0, 1, 1, 1)` |
| `dist5`, `rho5` | `‖x−z‖₁ = 2`, `ρ(v) = 1/2`, hence `s_5 ≥ 1/2` |
| `v6 = minGame ![g6, h6]` | (b) `g = (4,1,1,0,0,0)`, `h = (0,0,0,2,2,2)` |
| `v6_total`, `v6_exact`, `v6_singleton` | `T = 6`, exact, zero singleton worths |
| `x6_leximin` | `Lmin(v) = (8/3, 2/3, 2/3, 2/3, 2/3, 2/3)` |
| `z6_leximax` | `Lmax(v) = (4/3, 1/3, 1/3, 4/3, 4/3, 4/3)` |
| `dist6`, `rho6` | `‖x−z‖₁ = 4`, `ρ(v) = 2/3`, hence `s_6 ≥ 2/3` |

The proofs follow the paper's argument: core membership is checked over all
coalitions by `decide +kernel`; the leximin/leximax claims use the coalition
inequalities of the paper and the threshold lemmas.

## Proposition `prop:moderate`(a): the family `v_m = H_m` (`DistanceLeximin/DistanceHm.lean`)

Players `Fin m ⊕ Fin 6` = `W ⊕ {b, c, d, e, e', g}`; `n = m + 6`, `T = 9m + 4`; all
statements for every natural `m ≥ 1`.

| Lean | Mathematics |
|---|---|
| `X, P, Q, R`, `vH m = minGame ![X, P, Q, R]` | the four generators and `v_m` |
| `vH_total`, `vH_exact`, `vH_singleton` | `T = 9m+4`, exact, zero singleton worths |
| `coreH_facts` | the coalition values `v(Wcde) = v(Wcde') = 6m+2`, `v(bcdee') = 8m+3`, `v(cdg) = v(cde') = 5m+2`, `v(beg) = v(be'g) = 3m+2`, `v(cee'g) = 5m+3` (as lower bounds on core allocations) |
| `X_leximin` | `Lmin(v_m) = X` |
| `zH_eq`, `zH_mem` | `z = αX + βP + γR` with the paper's `α, β, γ`; `z` is a core allocation |
| `zH_leximax` | `Lmax(v_m) = (1/(5m), …; 3/5, L; L, L, L, (5m+4)/5)`, `L = (10m+3)/5` |
| `distH` | `‖X − z‖₁ = 14(5m−1)/5` |
| `rhoH` | `ρ(v_m) = 14(5m−1)/(5(9m+4))` |
| `rhoH7` | the seven-player game `H_7 = v_1`: `ρ = 56/65` |
| `rhoH_table` | Remark `rem:moderate`: `56/65, 63/55, 196/155, 133/100, 48/35, 7/5, 476/335` for `n = 7, …, 13` |
| `family_summary` | all of the above for `n = m+6` players; with `m = n−6` this is `s_n ≥ 14(5n−31)/(5(9n−50))` |

## Proposition `prop:moderate`(b): the family `w_{m,r} = K_{m,r}` (`DistanceLeximin/DistanceKmr.lean`)

Players `Fin m ⊕ Fin r ⊕ Fin 4` = `W ⊕ E ⊕ {b, c, d, g}`; `n = m + r + 4`,
`T = 2mr + m + r + 1`; all statements for every `m ≥ 2`, `r ≥ 3`.

| Lean | Mathematics |
|---|---|
| `X, P, Q`, `wK m r = minGame ![X, P, Q]` | the generators and `w_{m,r}` |
| `wK_total`, `wK_exact`, `wK_singleton` | `T`, exactness, zero singleton worths |
| `coreK_facts` | the coalition values used in the proof (`N∖W`, `bcdE`, `WcE`, `(W∖w)cdE`, `bdg`, `beg`, `wbg`, `c(E∖e)g`) |
| `X_leximin` | `Lmin(w_{m,r}) = X` |
| `lam_facts` | `0 < λ < 1` and the identities used for `μ = λY` |
| `zK_mem`, `zK_leximax` | `Lmax(w_{m,r}) = λX + (1−λ)P`, `λ = (2m+1)/(m(2r+1))` |
| `distK`, `rhoK` | `‖X − z‖₁ = 2(2mr−m−1)`, `ρ = 2(2mr−m−1)/(2mr+m+r+1)` |
| `rhoK_4_6` | `n = 14`, `(m,r) = (4,6)`: `ρ = 86/59` |
| `family_summary` | all of the above for `n = m+r+4` players |

## Not formalized

- Theorem `thm:upper56` (`s_5 ≤ 1/2`, `s_6 ≤ 2/3`): computer-assisted, 15 + 2961
  SMT systems with external proof certificates. Porting them is out of scope.
- The existence part of Lemma `lem:unique` for general compact convex sets. Not
  needed here: the theorems above exhibit the leximin and leximax points of each
  game and prove that they are unique.
- Sections 3–5 (matching games, three-sided assignment games, Fibonacci and segment
  games) and the exact comparison claimed in Remark `rem:moderate` across all
  families for `7 ≤ n ≤ 127`. Only the values of family (a) for `n ≤ 13` and of
  family (b) at `(4,6)` are checked.

Prepared with AI assistance (Claude) under the author's direction. This is a
formal check of the statements listed. It is not a referee review.
