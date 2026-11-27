import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L15: `slack_facts`

Group: game. Difficulty guess: easy. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Basic slack facts for an exact game and a core point (note.md l. 7–15, 75).

**Proof hint.** `hw ∅` gives `x` with `∑ i ∈ ∅, x i = w ∅`, so `w ∅ = 0` (`Finset.sum_empty`). `slack w ψ T = ∑
i ∈ T, ψ i - w T ≥ 0` by `hψ.2 T`; `slack ∅ = 0 - w ∅`; `slack univ = 0` by `hψ.1`. Unfold
`slack`, `Core`. -/
theorem slack_facts {n : ℕ} {w : Finset (Fin n) → ℝ} (hw : Exact w) {ψ : Fin n → ℝ}
    (hψ : ψ ∈ Core w) :
    w ∅ = 0 ∧ (∀ T, 0 ≤ slack w ψ T) ∧ slack w ψ ∅ = 0 ∧ slack w ψ univ = 0 := by
  have hψ' : ∑ i, ψ i = w univ ∧ ∀ T : Finset (Fin n), w T ≤ ∑ i ∈ T, ψ i := hψ
  have h0 : w ∅ = 0 := by
    obtain ⟨x, _, hx⟩ := hw ∅
    rw [Finset.sum_empty] at hx
    exact hx.symm
  refine ⟨h0, fun T => ?_, ?_, ?_⟩
  · unfold slack
    linarith [hψ'.2 T]
  · unfold slack
    rw [Finset.sum_empty, h0]
    ring
  · unfold slack
    linarith [hψ'.1]

end CarrierSkel
