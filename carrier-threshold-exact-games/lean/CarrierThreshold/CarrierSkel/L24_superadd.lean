import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L24: `superadd`

Group: game. Difficulty guess: easy. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Exact games are superadditive (note.md Lemma 4(b), l. 88).

**Proof hint.** Take `x` tight at `A ∪ B` (`hw (A ∪ B)`); `Finset.sum_union hAB` and `hx.2 A`, `hx.2 B`. -/
theorem superadd {n : ℕ} {w : Finset (Fin n) → ℝ} (hw : Exact w) {A B : Finset (Fin n)}
    (hAB : Disjoint A B) : w A + w B ≤ w (A ∪ B) := by
  obtain ⟨x, hxC, hx⟩ := hw (A ∪ B)
  have hc : ∑ i, x i = w univ ∧ ∀ T : Finset (Fin n), w T ≤ ∑ i ∈ T, x i := hxC
  rw [Finset.sum_union hAB] at hx
  linarith [hc.2 A, hc.2 B]

end CarrierSkel
