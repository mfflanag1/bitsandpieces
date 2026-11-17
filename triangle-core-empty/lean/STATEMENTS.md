# Lean statements: triangle-core-empty

`TriangleCore.lean` was built with Lean 4.32.1 and Mathlib (tag v4.32.1). `BUILD_AND_AXIOMS.txt` has the build result and the axiom report. There is no `sorry`, `admit`, `native_decide` or new axiom, and every `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.

## Scope

The main theorem is probabilistic and asymptotic, and none of it is formalised here. What is formalised is the deterministic link between the core and the linear programme. The main theorem relies on this link to turn "the LP gap is positive with high probability" into "the core is empty with high probability". The link is §2 of the paper ("The model"): Lemma `lem:model-coreform`, Proposition `prop:model-core` and the remark on blocking teams that follows it.

All of it holds for every realisation and for arbitrary team values `v(e) ≥ 0`. The pair-additive random values are a special case. A Lean check here makes the reduction itself certain. It says nothing about the probability estimates.

## Objects

| Lean | Mathematics |
|---|---|
| `Team q = Fin q × Fin q × Fin q` | a team (a, b, c) |
| `Agent q = Fin 3 × Fin q` | an agent: sector A, B or C, and an index |
| `members e`, `pe p e` | the three agents of a team; `p(e) = p_a + p_b + p_c` |
| `IsPacking P` | a set of pairwise agent-disjoint teams |
| `IsPerfect P` | a packing of q teams (a perfect assignment) |
| `T v` | `T_q`, the largest value of a perfect assignment |
| `InCore v p` | `Σ p = T_q`, and `Σ_{i∈S} p_i ≥` the value of every packing inside S. This is the core of the game in which S is worth its best packing; `packing_le_T` shows the grand coalition is worth `T_q`. |
| `IsFrac x`, `lpValue v x` | a fractional assignment (nonnegative weights, unit load at every agent) and its objective |

## Results

| Lean | Paper | Notes |
|---|---|---|
| `extend_packing`, `packing_le_T` | §2.3: "a set of disjoint teams extends to a perfect assignment without loss of value", so `v(I) = T_q` | Needs `v ≥ 0`. |
| `core_iff` | **Lemma `lem:model-coreform`**: p is in the core iff `p ≥ 0`, `p(e) ≥ v(e)` for every team, and `Σ p = T_q` | Both directions. |
| `lp_le_dual` | weak duality for eq. `model-dual` | |
| `lp_le_T_of_core`, `core_empty_of_gap` | **Prop. `prop:model-core`**, the direction the main theorem uses: if the core is nonempty, every fractional assignment has value at most `T_q`. So `D_q = LP_q − T_q > 0` implies an empty core. | |
| `exists_blocking_team` | the remark after Prop. `prop:model-core`: some team has `v(e) − p(e) ≥ D_q/q` | Needs `q ≥ 1`, any p with `Σ p = T_q`, and any fractional x. |
| `normalise_spec` | the normalisation in the proof of Prop. `prop:model-core` | `p_i = u_i − m_X + s/3` is nonnegative, has `p(e) = u(e)` and keeps the total. |
| `core_nonempty_iff_dual` | Prop. `prop:model-core`, the other direction, up to LP duality | The core is nonempty iff some dual-feasible u has `Σ u ≤ T_q`. |

**Weakening.**
- **Strong duality.** LP strong duality (the dual minimum is attained and equals `LP_q`) is not formalised. So "the core is nonempty iff `D_q = 0`" is proved in the form `core_empty_of_gap` plus `core_nonempty_iff_dual`.
- **Subsidy reading.** The reading of `D_q` as the minimum subsidy (q ≥ 2) is not formalised.

## Considered and not done

| Candidate | Why not |
|---|---|
| Rotation construction (Prop. `prop:variance-assignment`, Step 3) | Deterministic and finite, and it could be checked. But it is an explicit index construction in a high-probability argument, and a Lean proof would add little beyond a careful read. |
| Exact count (Lemma `lem:iid-count`) | A counting identity over configurations. Formalising it means building the configuration model; this is days of work. |
| Interval-arithmetic certificates (2.30224586; 2.2519) | Floating-point enclosures of special-function integrals. A kernel check needs verified interval arithmetic for exp and log in Lean, which does not exist and is not achievable in a day without `native_decide`. |
| Small-q exact enumerations | The theorem is asymptotic, and the paper stresses that finite q is pre-asymptotic. An enumeration would certify nothing the proof uses. |
