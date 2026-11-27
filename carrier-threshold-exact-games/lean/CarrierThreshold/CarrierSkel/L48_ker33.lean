import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases

/-!
# Lemma L48: `ker33`

Group: maps. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Kernel of the `3+3` quotient `x ↦ x|_P` (one zero floor `z`): `x|_P = 0` puts `x` in `span{1_S,
e_q}` = `ℝ^S`.

**Proof hint.** `∑ j, (coef33 p r j : ℝ) * x j = x (p r)` (`coef33`, `Int.cast_ite`, `ite_mul`,
`Finset.sum_ite_eq'`). So `x (p r) = 0` for `r = 0, 1, 2`, i.e. `x = 0` off `S` (`hp`). Take `a
= x z`; for `j ∈ S` with `wt j = 0`, `j = z` by `hz`. -/
theorem ker33 {S : Finset (Fin 6)} {wt : Fin 6 → ℝ} {p : Fin 3 → Fin 6} (hp : ∀ j, j ∉ S ↔ j = p 0 ∨ j = p 1 ∨ j = p 2)
    {z : Fin 6} (hz : ∀ j ∈ S, wt j = 0 → j = z) : KerProp S wt (coef33 p) := by
  intro x hx
  have hxp : ∀ r, x (p r) = 0 := by
    intro r
    have h := hx r
    have e : ∑ j, ((coef33 p r j : ℤ) : ℝ) * x j = x (p r) := by
      simp [coef33, Finset.sum_ite_eq']
    rw [e] at h
    exact h
  have hxS : ∀ j, j ∉ S → x j = 0 := by
    intro j hj
    rcases (hp j).mp hj with h | h | h
    · rw [h]
      exact hxp 0
    · rw [h]
      exact hxp 1
    · rw [h]
      exact hxp 2
  exact ⟨x z, fun j => ⟨hxS j, fun hjS hw0 => by rw [hz j hjS hw0]⟩⟩

end CarrierSkel
