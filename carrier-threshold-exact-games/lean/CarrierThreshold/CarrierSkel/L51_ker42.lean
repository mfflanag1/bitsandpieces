import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases

/-!
# Lemma L51: `ker42`

Group: maps. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Kernel of the `4+2` quotient `x ↦ (x_{z₁} - x_{z₂}, x_{p₁}, x_{p₂})` when the zero floors are
among `z₁, z₂` (note.md l. 106).

**Proof hint.** The three coordinate sums are `x z₁ - x z₂`, `x p₁`, `x p₂` (`coef42`, `Matrix.cons_val_zero`,
`Matrix.cons_val_one`, `Matrix.cons_val_two`, `Int.cast_sub`, `sub_mul`,
`Finset.sum_sub_distrib`, `Finset.sum_ite_eq'`). Take `a = x z₁`; off `S`, `j = p₁ ∨ j = p₂`; on
zero floors, `j = z₁` or `j = z₂` with `x z₂ = x z₁`. -/
theorem ker42 {S : Finset (Fin 6)} {wt : Fin 6 → ℝ} {z₁ z₂ p₁ p₂ : Fin 6} (hp : ∀ j, j ∉ S ↔ j = p₁ ∨ j = p₂)
    (hz : ∀ j ∈ S, wt j = 0 → j = z₁ ∨ j = z₂) : KerProp S wt (coef42 z₁ z₂ p₁ p₂) := by
  intro x hx
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  simp [coef42, sub_mul, Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_eq'] at h0 h1 h2
  refine ⟨x z₁, fun j => ⟨fun hj => ?_, fun hjS hw => ?_⟩⟩
  · rcases (hp j).1 hj with h | h
    · rw [h]; exact h1
    · rw [h]; exact h2
  · rcases hz j hjS hw with h | h
    · rw [h]
    · rw [h]; linarith

end CarrierSkel
