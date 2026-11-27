import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases

/-!
# Lemma L52: `sums42`

Group: maps. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- The `4+2` quotient kills `1_S` and `w` (zero floors `z₁, z₂`), and sends `1_N` to `(0,1,1)`.

**Proof hint.** `fin_cases r` and collapse with `Finset.sum_ite_eq'`/`Finset.sum_ite_mem` as in `ker42`: row 0
gives `1 - 1 = 0` over `S` (`hz₁`, `hz₂`), `wt z₁ - wt z₂ = 0`, `1 - 1 = 0 = c42 0`; rows 1, 2
give `0` over `S` (`p ∉ S` by `hp`), `wt p = 0`, and `1`. -/
theorem sums42 {S : Finset (Fin 6)} {wt : Fin 6 → ℝ} {z₁ z₂ p₁ p₂ : Fin 6} (hp : ∀ j, j ∉ S ↔ j = p₁ ∨ j = p₂)
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) (hwt : ∀ i, i ∉ S → wt i = 0) (hw₁ : wt z₁ = 0)
    (hw₂ : wt z₂ = 0) :
    (∀ r, ∑ j ∈ S, (coef42 z₁ z₂ p₁ p₂ r j : ℝ) = 0) ∧
      (∀ r, ∑ j, (coef42 z₁ z₂ p₁ p₂ r j : ℝ) * wt j = 0) ∧
      ∀ r, ∑ j, (coef42 z₁ z₂ p₁ p₂ r j : ℝ) = c42 r := by
  have hn1 : p₁ ∉ S := (hp p₁).2 (Or.inl rfl)
  have hn2 : p₂ ∉ S := (hp p₂).2 (Or.inr rfl)
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
  · fin_cases r <;> simp [coef42, Finset.sum_sub_distrib, Finset.sum_ite_eq', hz₁, hz₂, hn1, hn2]
  · fin_cases r <;> simp [coef42, sub_mul, Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_eq', hw₁, hw₂,
      hwt p₁ hn1, hwt p₂ hn2]
  · fin_cases r <;> simp [coef42, c42, Finset.sum_sub_distrib, Finset.sum_ite_eq']

end CarrierSkel
