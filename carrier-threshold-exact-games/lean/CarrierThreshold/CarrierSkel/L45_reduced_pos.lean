import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases

/-!
# Lemma L45: `reduced_pos`

Group: quotient. Difficulty guess: easy. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Reduced weights are positive on the reduced support.

**Proof hint.** `a = idx T` with `lam T ≠ 0`, so `lam T > 0`; `zetaOf` is a sum of nonnegative terms containing
`lam T / β > 0` (`Finset.single_lt_sum` or `Finset.sum_pos'`). -/
theorem reduced_pos {n L : ℕ} {lam : Finset (Fin n) → ℝ} {β : ℝ} (hβ : 0 < β)
    (hlam : ∀ T, 0 ≤ lam T) (idx : Finset (Fin n) → Fin L) :
    ∀ a ∈ selOf idx lam, 0 < zetaOf idx lam β a := by
  intro a ha
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ha
  have hT0 : lam T ≠ 0 := by
    unfold suppOf at hT
    simpa using hT
  have hpos : 0 < lam T / β := div_pos (lt_of_le_of_ne (hlam T) (Ne.symm hT0)) hβ
  unfold zetaOf
  apply Finset.sum_pos'
  · intro U _
    exact div_nonneg (hlam U) hβ.le
  · exact ⟨T, Finset.mem_filter.mpr ⟨hT, rfl⟩, hpos⟩

end CarrierSkel
