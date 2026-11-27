import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases

/-!
# Lemma L50: `vec33_idx`

Group: maps. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- `vec33 (idx33 p T) = (1[p 0 ∈ T], 1[p 1 ∈ T], 1[p 2 ∈ T]) = π(1_T)`.

**Proof hint.** `intro T r`; the right side is `if p r ∈ T then 1 else 0` (`coef33`, `Finset.sum_ite_eq'`).
Split on the three memberships `p 0 ∈ T`, `p 1 ∈ T`, `p 2 ∈ T` and on `r` (`fin_cases r`), then
`simp [vec33, idx33]` / `decide` on the resulting numerals. -/
theorem vec33_idx (p : Fin 3 → Fin 6) : VecProp vec33 (idx33 p) (coef33 p) := by
  intro T r
  fin_cases r <;> by_cases h0 : p 0 ∈ T <;> by_cases h1 : p 1 ∈ T <;> by_cases h2 : p 2 ∈ T <;>
    simp [vec33, idx33, coef33, Finset.sum_ite_eq', h0, h1, h2]

end CarrierSkel
