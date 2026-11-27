import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L17: `ci_of_nonpos`

Group: game. Difficulty guess: easy. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- If `γ_S(ψ) ≤ 0`, (CI) is trivial: `ψ` itself is feasible (note.md Lemma 1, l. 77).

**Proof hint.** `refine ⟨0, ⟨ψ, hψ, fun i _ => le_rfl, by simp⟩, _, ⟨C₀, hC, hne, hCS, rfl⟩, h⟩` (unfold `CI`,
`etaSet`, `carrierDiffs`). -/
theorem ci_of_nonpos {n : ℕ} {w : Finset (Fin n) → ℝ} {ψ : Fin n → ℝ} (hψ : ψ ∈ Core w)
    {S C₀ : Finset (Fin n)} (hC : C₀ ⊆ S) (hne : C₀.Nonempty) (hCS : C₀ ≠ S)
    (h : slack w ψ (Sᶜ ∪ C₀) - slack w ψ C₀ ≤ 0) : CI w ψ S := by
  exact ⟨0, ⟨ψ, hψ, fun i _ => le_rfl, by simp⟩, _, ⟨C₀, hC, hne, hCS, rfl⟩, h⟩

end CarrierSkel
