import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases
import CarrierThreshold.CarrierSkel.L43_zeta_idx

/-!
# Lemma L47: `reduced_heights`

Group: quotient. Difficulty guess: medium. Uses: `zeta_idx` (L43_zeta_idx).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Row heights are subset sums of reduced weights: `∑_{a ∈ J_j} ζ_a = ∑_{T ∋ j} λ_T / β`, with `J_j
⊆` the reduced support.

**Proof hint.** `⊆`: `Finset.image_subset_image (Finset.filter_subset _ _)`. Sum: `Finset.sum_image` (injective
on the filtered support, from `hinj`), then `zeta_idx` termwise (`Finset.sum_congr`). -/
theorem reduced_heights {n L : ℕ} (idx : Finset (Fin n) → Fin L) (lam : Finset (Fin n) → ℝ) (β : ℝ)
    (hinj : Set.InjOn idx (suppOf lam : Set (Finset (Fin n)))) (j : Fin n) :
    Jof idx lam j ⊆ selOf idx lam ∧
      ∑ a ∈ Jof idx lam j, zetaOf idx lam β a =
        ∑ T ∈ (suppOf lam).filter (fun T => j ∈ T), lam T / β := by
  constructor
  · unfold Jof selOf
    exact Finset.image_subset_image (Finset.filter_subset _ _)
  · unfold Jof
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun T hT => zeta_idx idx lam β hinj T (Finset.mem_filter.mp hT).1
    · intro x hx y hy hxy
      exact hinj (Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1) hxy

end CarrierSkel
