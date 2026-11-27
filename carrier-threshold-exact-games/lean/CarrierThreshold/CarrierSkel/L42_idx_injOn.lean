import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases
import CarrierThreshold.CarrierSkel.L41_kernel_transfer

/-!
# Lemma L42: `idx_injOn`

Group: quotient. Difficulty guess: medium. Uses: `kernel_transfer` (L41_kernel_transfer).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Distinct residual columns have distinct quotient images.

**Proof hint.** Let `T ≠ T'` in the support with `idx T = idx T'`. Apply `kernel_transfer` to `y U = (if U = T
then 1 else 0) - (if U = T' then 1 else 0)`: it vanishes off the support, and `∑ U, y U *
π(1_U)_r = π(1_T)_r - π(1_T')_r = vec (idx T) r - vec (idx T') r = 0` (`Finset.sum_sub_distrib`,
`Finset.sum_ite_eq'`, `hvec`). Then `y T = 1 = 0`. (`suppOf`, `Finset.mem_filter`,
`Finset.mem_coe`.) -/
theorem idx_injOn {n L : ℕ} {S : Finset (Fin n)} {lam : Finset (Fin n) → ℝ} {wt : Fin n → ℝ}
    (hind : IndepCols S lam wt) (coef : Fin 3 → Fin n → ℤ) (hker : KerProp S wt coef)
    (vec : Fin L → Fin 3 → ℤ) (idx : Finset (Fin n) → Fin L) (hvec : VecProp vec idx coef) :
    Set.InjOn idx (suppOf lam : Set (Finset (Fin n))) := by
  intro T hT T' hT' hTT'
  by_contra hne
  have hmem : ∀ U ∈ suppOf lam, lam U ≠ 0 := by
    intro U hU
    unfold suppOf at hU
    simpa using hU
  have hT0 := hmem T (Finset.mem_coe.mp hT)
  have hT0' := hmem T' (Finset.mem_coe.mp hT')
  have hy : ∀ U, lam U = 0 →
      ((if U = T then (1 : ℝ) else 0) - (if U = T' then (1 : ℝ) else 0)) = 0 := by
    intro U hU
    have h1 : U ≠ T := fun h => hT0 (h ▸ hU)
    have h2 : U ≠ T' := fun h => hT0' (h ▸ hU)
    simp [h1, h2]
  have h0 : ∀ r, ∑ U, ((if U = T then (1 : ℝ) else 0) - (if U = T' then (1 : ℝ) else 0))
      * ∑ j ∈ U, (coef r j : ℝ) = 0 := by
    intro r
    have e1 := hvec T r
    have e2 := hvec T' r
    rw [hTT'] at e1
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    linarith
  have key := kernel_transfer hind coef hker
    (fun U => (if U = T then (1 : ℝ) else 0) - (if U = T' then (1 : ℝ) else 0)) hy h0 T
  simp [hne] at key

end CarrierSkel
