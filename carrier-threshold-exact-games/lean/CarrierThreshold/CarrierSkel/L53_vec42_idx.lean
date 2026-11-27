import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases

/-!
# Lemma L53: `vec42_idx`

Group: maps. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- `vec42 (idx42 … T) = (1[z₁∈T] - 1[z₂∈T], 1[p₁∈T], 1[p₂∈T]) = π(1_T)`.

**Proof hint.** `intro T r`; compute the right side as in `ker42`. Split on `z₁ ∈ T`, `z₂ ∈ T`, `p₁ ∈ T`, `p₂ ∈
T` and `fin_cases r`; `simp [vec42, idx42]` and `norm_num`/`decide` on the numerals (e.g. `(4 *
2 + 1 + 2) / 4 = 2`). This holds also when `z₁ = z₂`. -/
theorem vec42_idx (z₁ z₂ p₁ p₂ : Fin 6) : VecProp vec42 (idx42 z₁ z₂ p₁ p₂) (coef42 z₁ z₂ p₁ p₂) := by
  intro T r
  fin_cases r <;> by_cases hz1 : z₁ ∈ T <;> by_cases hz2 : z₂ ∈ T <;> by_cases hp1 : p₁ ∈ T <;>
    by_cases hp2 : p₂ ∈ T <;>
    simp [vec42, idx42, coef42, Finset.sum_sub_distrib, Finset.sum_ite_eq', hz1, hz2, hp1, hp2]

end CarrierSkel
