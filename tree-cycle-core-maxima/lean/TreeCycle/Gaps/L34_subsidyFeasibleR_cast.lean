import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-! # Lemma L34: `subsidyFeasibleR_cast` -/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- A rational feasible point of (`eq:subsidy`) is real feasible.

**Proof hint.** `obtain ⟨h1, h2⟩ := h`; `simp only [SubsidyFeasibleR, castR, payR]`; `exact_mod_cast` of `h1 i` and of `h2 t` (unfold `pay`; `push_cast`). -/
theorem subsidyFeasibleR_cast {J : Type*} [Fintype J] [DecidableEq J] (M : Market J)
    {H y : Player J → ℚ} (h : Pilot.SubsidyFeasible M H y) :
    SubsidyFeasibleR M (castR H) (castR y) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i => ?_, fun t => ?_⟩
  · simp only [castR]
    exact_mod_cast h1 i
  · simp only [payR, castR]
    have := h2 t
    unfold TriMarket.pay at this
    exact_mod_cast this

end TriMarket.Gaps
