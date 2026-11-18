import ResultsEfx.Chores410.Main

/-!
# The four-agent, ten-chore instance with costs at most 12

Agents 0,1 have type I and agents 2,3 type II. Chores g0–g2 (H) cost 12 to everyone, g3–g5 (B)
cost 1 to type I and 8 to type II, g6–g8 (C) cost 8 to type I and 1 to type II, and g9 (D)
costs 7 to everyone.
-/

namespace ResultsEfx

/-- No allocation is `α`-EFX for any `α < 15/14` (checked over all `4^10` allocations). -/
theorem chores410_no_alphaEFX_below :
    ∀ α : ℚ, α < 15 / 14 → ∀ A : Fin 10 → Fin 4, ¬ IsAlphaEFXChores MChores410 α A := by
  intro α hα A
  have h := forall_of_all_codes (choresBad 15 14 VChores410 4) all_bad_Chores410 A
  refine choresBad_sound MChores410 VChores410 rowsChores410 15 14 (by norm_num) A h α ?_
  norm_num
  exact hα

/-- The instance has no EFX allocation. -/
theorem chores410_no_EFX : ∀ A : Fin 10 → Fin 4, ¬ IsEFXChores MChores410 A := by
  intro A hA
  refine chores410_no_alphaEFX_below 1 (by norm_num) A ?_
  intro i j hij e he
  have := hA i j hij e he
  rw [one_mul]
  exact_mod_cast this

/-- The allocation of the hand argument: type-I agents get {B,C,D} and {H,B,B}, each type-II
agent gets {H,C}. -/
def A0Chores410 : Fin 10 → Fin 4 := ![1, 2, 3, 0, 1, 1, 0, 2, 3, 0]

/-- It is `15/14`-EFX, so `15/14` is the optimal EFX approximation factor of the instance. -/
theorem chores410_alphaEFX_attained : IsAlphaEFXChores MChores410 (15 / 14) A0Chores410 := by
  have h := choresOK_sound MChores410 VChores410 rowsChores410 15 14 (by norm_num) A0Chores410
    (by decide +kernel)
  norm_num at h
  exact h

/-- All costs are positive and at most 12. -/
theorem chores410_costs : ∀ i g, 0 < MChores410 i g ∧ MChores410 i g ≤ 12 := by decide

end ResultsEfx
