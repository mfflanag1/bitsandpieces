# Lean statements

These files were built with Lean 4.32.2 and Mathlib v4.32.2. Build with `lake build`; print the axioms with `lake env lean AxiomCheck.lean`.

- No `sorry`, no `admit`, no `native_decide`, and no new axioms.
- Every theorem listed in `AxiomCheck.lean` depends only on `propext`, `Classical.choice` and `Quot.sound` (see `axioms_output.txt`).

## Model (`ResultsNash/Rounding.lean`)

| Lean | Mathematics |
|---|---|
| `V`, `E` (finite types), `tail head : E → V` | finite directed multigraph; loops and parallel arcs allowed |
| `owner : V → Fin 2` | which player controls each vertex (ignored at terminals) |
| `c : Fin 2 → E → ℝ` | each player's cost for each arc |
| `IsTerm tail v` | `v` has no outgoing arc. BEGV define terminals this way. |
| `Valid tail σ` | `σ : V → E` picks an outgoing arc at every nonterminal: a pure stationary profile |
| `Follows tail head σ v l` | the play of `σ` from `v` is the finite arc list `l`, ending at a terminal |
| `Walk`, `Reach v` | a walk from `v` to a terminal; `v` can reach a terminal ("live") |
| `deviate owner i σ' σ` | player `i` switches to `σ'`; the other player keeps `σ` |
| `pathCost c i l` | player `i`'s cost of arc list `l` |
| `IsTerminalNE tail head owner c s σ` | the play of `σ` from `s` reaches a terminal, and for each player `i` and each valid `σ'`, if the deviation's play from `s` terminates, it costs `i` at least as much. A play that does not terminate costs `+∞` (BEGV), so it never improves. |
| `rc c φ i e` | reduced cost `c i e + φ i (head e) − φ i (tail e)` |

## Theorems

| Lean name | Statement |
|---|---|
| `Follows.unique`, `Follows.nodup` | the play of a stationary profile is unique; a terminating play never repeats an arc |
| `Walk.telescope` | if `φ i = 0` on terminals, cost of a walk to a terminal = sum of reduced costs + `φ i (start)` |
| `RoundingData` (structure) | hypotheses of the rounding lemma, at live vertices: costs positive; `φ = 0` on terminals; (L1) the owner's reduced cost is `≥ 0` on every arc into the live set; (L2) some arc into the live set has both reduced costs `≤ 0`; (L3′) some arc has the non-owner's reduced cost `≥ 0`. This is BEGV Lemma 9 with (L3) weakened from `= 0` to `≥ 0`. |
| `rounding` | **Lemma 4 of the note.** `[Nonempty E]`, `RoundingData` ⇒ for every live `s`, `∃ σ, IsTerminalNE … s σ` |
| `LimitData` (structure) | a behavioural profile `p` (nonnegative, supported on arcs into the live set, summing to 1 at live nonterminals) and potentials `φ` satisfying (3) `φ i v = Σ_{tail e = v} p e (c i e + φ i (head e))` for both players and (4) `φ_o(tail e) ≤ c_o e + φ_o(head e)` for the owner `o`, at live vertices; `φ = 0` on terminals |
| `LimitData.toRoundingData` | averaging step (a)–(b): (3)–(4) ⇒ `RoundingData` |
| `exists_terminalNE_of_limit` | (3)–(4) ⇒ terminal NE from every live start |

## Discounted part (`ResultsNash/Limit.lean`)

| Lean name | Statement |
|---|---|
| `DiscEq tail head owner c γ p W` | `p` is a stationary behavioural equilibrium of the `γ`-discounted game restricted to the live vertices: (1) `W` solves the discounted first-step equations for both players (for `γ < 1` this makes `W` the discounted cost of `p`); (2) the owner's Bellman inequality holds on every arc into the live set; `W = 0` on terminals |
| `DiscEq.nonneg` | `W ≥ 0` on live vertices (minimum principle) |
| `DiscEq.compare` | `W_j ≤ K · W_i` on live vertices whenever `c_j ≤ K c_i` arc by arc (maximum principle) |
| `DiscEq.bound` | along any walk `l` to a terminal, `W_j(start) ≤ walkBound K C l`, independent of `γ` (Lemma 3 of the note) |
| `uniform_bound` | one bound `M` valid for all `γ ∈ (0,1)` and all vertices (after setting `W` to 0 off the live set) |
| `limitData_of_discounted` | if `DiscEq` solutions exist for every `γ ∈ (0,1)`, then some `LimitData` exists. Proof: compactness and a subsequence `γ → 1`. |
| `main` | **Theorem 1 of the note, conditional.** Assumes `[Nonempty E]`, positive costs and `hfix : ∀ γ, 0 < γ → γ < 1 → ∃ p W, DiscEq … γ p W`. Concludes that every live `s` has a pure stationary terminal NE. |

## Unconditional entry point and remaining gaps

`TerminatingNash.main_unconditional` in `ResultsNash/Unconditional.lean` discharges `hfix`. A fixed point of a joint map on local probabilities and bounded discounted values supplies the exact `DiscEq` fields. The domain is nonempty, compact and convex; its self-map and reduction to the game result are kernel-checked in `ResultsNash/JointFixed.lean`. The last step uses `brouwer_fixed_point` from the MIT-licensed [pinned harfe library](https://github.com/harfe/fixed-point-theorems-lean4/tree/9571dd7e0ff0af9c9e9becb2738a309cf48387c1). Its proof and the application are compiled together. The conclusion is for a profile depending on the specified live start, not a single profile valid as an equilibrium from every start.

## Legacy conditional interface

`hfix` is the classical existence of stationary equilibria in finite discounted stochastic games (Fink 1964; Takahashi 1964), applied to the game restricted to live vertices. It remains an explicit hypothesis of the original `main` for compatibility, but not of `main_unconditional`.

Everything after it is checked:

- the γ-independent bound;
- the limit;
- the averaging step;
- the rounding;
- the Nash property against every stationary deviation.

The note's Step 0 (restriction to live vertices) is built into the statements: every condition is required only at live vertices.

`[Nonempty E]` excludes only the degenerate graph with no arcs, where every vertex is terminal.

The Bi-SP form (Corollary 2) and Remarks 6–7 are not formalized.
