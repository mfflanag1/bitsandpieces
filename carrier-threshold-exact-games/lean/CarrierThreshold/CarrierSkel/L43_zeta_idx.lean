import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases

/-!
# Lemma L43: `zeta_idx`

Group: quotient. Difficulty guess: easy. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- With an injective index map, the reduced weight of `idx T` is `λ_T / β`.

**Proof hint.** The fibre `(suppOf lam).filter (fun U => idx U = idx T)` is `{T}` (`Finset.ext`, `hinj`), so
`zetaOf` is a single term (`Finset.sum_singleton`). -/
theorem zeta_idx {n L : ℕ} (idx : Finset (Fin n) → Fin L) (lam : Finset (Fin n) → ℝ) (β : ℝ)
    (hinj : Set.InjOn idx (suppOf lam : Set (Finset (Fin n)))) :
    ∀ T ∈ suppOf lam, zetaOf idx lam β (idx T) = lam T / β := by
  intro T hT
  have hf : (suppOf lam).filter (fun U => idx U = idx T) = {T} := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hU, hUT⟩
      exact hinj (Finset.mem_coe.mpr hU) (Finset.mem_coe.mpr hT) hUT
    · rintro rfl
      exact ⟨hT, rfl⟩
  unfold zetaOf
  rw [hf, Finset.sum_singleton]

end CarrierSkel
