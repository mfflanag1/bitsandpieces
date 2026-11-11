# Lean statements: protecting individual core maxima (cycles, trees, subsidies)

Lean 4 (v4.32.1) with Mathlib (tag `v4.32.1`). Library `TreeCycle`.
No `sorry`, `admit`, `native_decide` or new axioms. Every theorem listed below
depends only on `propext`, `Classical.choice`, `Quot.sound` (see `AXIOMS.txt`,
produced by `lake env lean AxiomCheckTreeCycle.lean`). Finite checks over all
teams use `decide +kernel`, which is checked by the kernel and adds no axioms.

Reproduce: `lake build`, then `lake env lean AxiomCheckTreeCycle.lean`. Allow a
few minutes; `TriangleQ3` (30 players, 1000 teams) takes about two minutes on
its own.

Scope: the finite certificates of the paper for **three sectors** and **small
parameters**. The instances `M_q` (q = 1, 2, 3) and `M^ℓ` (ℓ = 1, 2, 3) are
checked one at a time. The general-`q` and general-`ℓ` statements are not
formalized.

## Model (`TreeCycle/TriMarket.lean`)

| Lean | Mathematics |
|---|---|
| `Market J` (`A`, `B`, `C`) | a market on the triangle with label set `J`: `A = A₁₂`, `B = A₁₃`, `C = A₂₃` (zero matrices allowed, so three-sector paths are included) |
| `Player J = Fin 3 × J`, `Team J = J × J × J` | players `(sector, label)`; sectors `0,1,2` here are `1,2,3` in the paper |
| `Market.worth t` | `w(t) = A(t₁,t₂) + B(t₁,t₃) + C(t₂,t₃)` |
| `IsMatching P` | pairwise disjoint teams |
| `Market.v S` | `v(S)` = largest worth of a matching inside `S` (the empty matching has worth 0) |
| `Market.core` | `{p : p(N) = v(N), p(S) ≥ v(S) for all S ⊆ N}` |
| `Market.Covers p` | `p ≥ 0` and `p(t) ≥ w(t)` for every team |
| `IsCoreMax M i h` | `h = H_i = max{p_i : p ∈ core}` (attained, and an upper bound) |
| `Protected H θ p` | `p_i ≥ θ H_i` for all `i` |

| Lean | Mathematics |
|---|---|
| `mem_core_iff` | **Lemma `lem:core`**: `core = {p ≥ 0 : p(N) = T, p(t) ≥ w(t) for every team}` |
| `v_le_of_covers` | a nonnegative cover dominates every `v(S)` |
| `v_univ_eq_of_cover` | a nonnegative cover of total `W` plus a matching of worth `W` gives `T = W` and puts the cover in the core |
| `unmatched_le` | **Lemma `lem:partial`(i)**: `p(U) ≤ T − w(P)` for the players `U` unmatched by `P` |

`IsLeximin` (strict lexicographic maximality of the nondecreasing rearrangement,
with uniqueness) and `IsLeximin.min_ge` come from `TreeCycle/Leximin.lean`. That
file is shared with the distance-paper formalization.

## The triangle market `M_q` (Section 3), q = 1, 2, 3 (`TreeCycle/TriangleQ{1,2,3}.lean`)

Labels are indexed `L0, O1, L1, R1, O2, L2, R2, …`. The pair values are those of
Table `tab:entries`. In each namespace `TriMarket.TriangleQq`:

| Lean | Mathematics |
|---|---|
| `M` | the market `M_q` (`3q+1` labels, `3(3q+1)` players) |
| `T_eq`, `diag_matching`, `diag_worth` | **Lemma `lem:triangle`**: `T = 6q+1`, the diagonal matching is optimal |
| `phi_mem`, `psi_mem`, `phi_ge` | `φ, ψ ∈ core(M_q)` and `φ ≥ τ = 1/(3(q+1))` coordinatewise (a positive core allocation) |
| `worth_le_five` | every team has worth at most 5 |
| `Pq_matching`, `Pq_worth`, `unmatched` | the matching `P_q = {N_s, E_s}` has worth `T − 1`; its `3q+3` unmatched players receive at most `1` in total |
| `vert_*_mem` | simplex vertices of Proposition `prop:simplex` (`α = 1/(q+1)`, `h = 1`, `l₀ = 1`, `d_s = 1`, `r_s = 1`) are core allocations |
| `core_max` | **(`eq:ideals`)**: every player's core maximum: `H = 1/(q+1)` for weak sector-1 players, `4` for `a_{O_s}`, `1` in sectors 2 and 3. Upper bounds use LP certificates (a few team inequalities each, found offline, checked by `linarith`) |
| `target` | **Proposition `prop:target`**: `H_{c_{L0}} = 1` and every leximin core allocation pays `c_{L0}` exactly `1/(3(q+1))` |
| `rho_eq` | **Proposition `prop:rho-triangle`** / Theorem `thm:class`(b): `ρ(M_q) = 1/(2q+3)`. The allocation `pstar` (built from the paper's parameters) is a positive `1/(2q+3)`-protected core allocation, and no core allocation is `θ`-protected for `θ > 1/(2q+3)`. For `q = 1` this is Example `ex:q1` (Table `tab:small-protection`) |

With `K = 3` this gives, for `q ≤ 3`, the triangle case of Theorem `thm:class`(a):
a positive core allocation exists, `ρ ≤ 1/(2q+2)`, and a player has core maximum 1
and leximin payoff `1/(K(q+1))`.

## The subsidy family `M^ℓ` (Section 6.4), ℓ = 1, 2, 3 (`TreeCycle/SubsidyL{1,2,3}.lean`)

| Lean | Mathematics |
|---|---|
| `M` | the market `M^ℓ` of (`eq:family`), labels `0, …, 2ℓ` |
| `T_eq` | `T = 3(2ℓ+1)` |
| `wit`, `wit_mem`, `core_max` | the colouring witnesses (`eq:colorwitness`) are core allocations, and `H_i = 3` for every player |
| `Feasible`, `subsidy` | **Proposition `prop:family`**: the protected subsidy `s(M^ℓ) = min{y(N) − T : y_i ≥ H_i/3, y covers every team} = 2ℓ`, attained by `ystar` (for ℓ = 1, Table `tab:small-subsidy`: total 11, `s = 2 = (2/9)T`) |
| `omega_eq` | equality case of Theorem `thm:integral`: for the matching of special teams, `3(ℓ+1)` players are unmatched (`k = ℓ+1` per sector) and `ω(M^ℓ, P) = 2ℓ` |
| `SubsidyL1.fractional` | Remark `rem:fractional`: weight 1/2 on the three diagonal teams and the special team is a fractional matching with `W = 7`, `S = 9`, `W + S/3 − T = 1` |

## Example `ex:partial` (`TreeCycle/PathExample.lean`)

The path `1 — 2 — 3`, one player per sector, both edge values 1: `T = 2`
(`T_eq`), the core is the simplex `{p ≥ 0, p₁+p₂+p₃ = 2}` (`core_eq`), every
core maximum is 2 (`core_max`), and `ρ = 1/3` (`rho_eq`). This is also the
`K = 3` market showing that `1/K` in Theorem `thm:class`(c) cannot be improved.

## Generators (`gen/`)

`gen/gen_triangle.py q` and `gen/gen_subsidy.py ℓ` write the instance files. They
recompute the data in exact rationals, and the triangle generator calls SciPy's
`linprog` only to choose which team inequalities to give `linarith`. Lean checks
everything independently, so the scripts are not trusted.

## Not formalized

- General `q` (Lemma `lem:triangle`, Propositions `prop:target`, `prop:simplex`,
  `prop:rho-triangle` for all `q`), and general `ℓ` in Proposition `prop:family`.
  Only `q, ℓ ≤ 3` are checked.
- Longer cycles and general cyclic graphs (Lemma `lem:transfer`, Theorem
  `thm:class`(a) beyond the triangle).
- Trees (Section 4: cut coordinates, clipping, sector-optimal allocations, the
  leximin `1/K` guarantee), the path entry theorem (Section 5, Appendix A), the
  upper bound `s(M) < T/3` (Theorem `thm:subsidy`, Lemma `lem:dual`), and the
  inequality of Theorem `thm:integral`.
- Appendix B, Lemma `lem:network` (M♮-concavity of the penalised valuations). It
  is elementary but is a case analysis on set functions, not a finite
  certificate, and it would need its own development.
- Existence of the leximin core allocation. `target` is stated for every leximin
  allocation; existence and uniqueness are the standard fact the paper cites.

Prepared with AI assistance (Claude) under the author's direction. This is a
formal check of the statements listed. It is not a referee review.
