import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L18_vR_eq

/-! # Lemma L19: `coreR_of_core` -/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- A rational core allocation is a real core allocation (the `∃`-parts transfer from `ℚ` to `ℝ`).

**Proof hint.** `obtain ⟨htot, hS⟩ := hp`; `refine ⟨?_, fun S => ?_⟩`; `simp only [castR, vR_eq]`; `exact_mod_cast htot` and `exact_mod_cast hS S` (after `push_cast`, `Rat.cast_sum`). -/
theorem coreR_of_core {J : Type*} [Fintype J] [DecidableEq J] (M : Market J)
    {p : Player J → ℚ} (hp : p ∈ M.core) : castR p ∈ M.coreR := by
  unfold Market.coreR coreOf
  obtain ⟨htot, hS⟩ := hp
  refine ⟨?_, fun S => ?_⟩
  · simp only [castR, vR_eq]
    exact_mod_cast htot
  · simp only [castR, vR_eq]
    exact_mod_cast hS S

end TriMarket.Gaps
