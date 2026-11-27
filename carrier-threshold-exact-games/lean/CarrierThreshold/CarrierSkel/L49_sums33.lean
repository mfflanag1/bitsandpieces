import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases

/-!
# Lemma L49: `sums33`

Group: maps. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- The `3+3` quotient kills `1_S` and `w`, and sends `1_N` to `(1,1,1)`.

**Proof hint.** Each sum collapses to the term `j = p r` (`coef33`, `Finset.sum_ite_eq'`): `p r ∉ S` (`hp`), `wt
(p r) = 0`, and `1 = c33 r` (`fin_cases r <;> rfl`). -/
theorem sums33 {S : Finset (Fin 6)} {wt : Fin 6 → ℝ} {p : Fin 3 → Fin 6} (hp : ∀ j, j ∉ S ↔ j = p 0 ∨ j = p 1 ∨ j = p 2)
    (hwt : ∀ i, i ∉ S → wt i = 0) :
    (∀ r, ∑ j ∈ S, (coef33 p r j : ℝ) = 0) ∧ (∀ r, ∑ j, (coef33 p r j : ℝ) * wt j = 0) ∧
      ∀ r, ∑ j, (coef33 p r j : ℝ) = c33 r := by
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
  · have hnot : p r ∉ S := (hp (p r)).2 (by fin_cases r <;> simp)
    simp [coef33, hnot]
  · have hnot : p r ∉ S := (hp (p r)).2 (by fin_cases r <;> simp)
    simp [coef33, hwt _ hnot]
  · fin_cases r <;> simp [coef33, c33]

end CarrierSkel
