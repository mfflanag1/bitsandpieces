import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L09_tri_alloc_mem_core

/-!
# Pilot lemma L23: `tri_pstar_mem`

Group: triangle. Difficulty guess: easy. Uses: `tri_alloc_mem_core` (L09_tri_alloc_mem_core).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L23_tri_pstar_mem.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:rho-triangle`: the parameters `α = θ/(q+1)`, `l₀ = h = d_s = r_s = θ`, `e_s = f_s = 0` satisfy (`eq:simplex`).

**Proof hint.** `pstar q = alloc q (pstarParams q)` by definition (`unfold pstar`). Feasibility: all parameters
≥ 0 (`positivity`), and `(q+1)·θ/(q+1) + θ + Σ_(k<q)(θ+θ+0+0) = (2q+2)θ ≤ 1` with
`θ = 1/(2q+3)` (`simp [Params.Feasible, pstarParams, Finset.sum_const]`, `field_simp`, `linarith`).
Then `tri_alloc_mem_core`. -/
theorem tri_pstar_mem (q : ℕ) : pstar q ∈ (Mq q).core := by
  unfold pstar
  refine (tri_alloc_mem_core q).2 (pstarParams q) ?_
  unfold Params.Feasible
  have hq : (0:ℚ) ≤ q := by positivity
  simp only [pstarParams]
  refine ⟨by positivity, by positivity, fun k _ => by simp; positivity, ?_⟩
  have h1 : ((q:ℚ) + 1) * (1 / (2 * (q:ℚ) + 3) / ((q:ℚ) + 1)) = 1 / (2 * (q:ℚ) + 3) := by
    field_simp
  rw [h1, Finset.sum_const, Finset.card_range]
  simp only [nsmul_eq_mul]
  rw [← sub_nonneg]
  field_simp
  nlinarith

end TriMarket.Pilot
