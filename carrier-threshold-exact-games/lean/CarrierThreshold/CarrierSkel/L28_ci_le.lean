import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L28: `ci_le`

Group: game. Difficulty guess: easy. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- (CI) in existential form gives `γ_S(ψ) ≤ η_S(ψ)` whenever both extrema exist.

**Proof hint.** `obtain ⟨t, ht, g, hg, hgt⟩ := h`; `hγ.2 hg : γ ≤ g`, `hη.2 ht : t ≤ η`. -/
theorem ci_le {n : ℕ} {w : Finset (Fin n) → ℝ} {ψ : Fin n → ℝ} {S : Finset (Fin n)}
    (h : CI w ψ S) {γ η : ℝ} (hγ : IsLeast (carrierDiffs w ψ S) γ)
    (hη : IsGreatest (etaSet w ψ S) η) : γ ≤ η := by
  obtain ⟨t, ht, g, hg, hgt⟩ := h
  exact (hγ.2 hg).trans (hgt.trans (hη.2 ht))

end CarrierSkel
