import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L38: `levels_data`

Group: quotient. Difficulty guess: easy. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Three levels with a zero floor give two positive, distinct floors (note.md l. 104: `q ≥ 2`).

**Proof hint.** Of three pairwise distinct nonnegative values at most one is `0`; the other two are positive
(`lt_of_le_of_ne`). Case on which of `wt i`, `wt j`, `wt k` is zero. -/
theorem levels_data {n : ℕ} {S : Finset (Fin n)} {wt : Fin n → ℝ} (hwt : ∀ i, 0 ≤ wt i)
    (h3 : ThreeLevels S wt) :
    ∃ q₁ ∈ S, ∃ q₂ ∈ S, 0 < wt q₁ ∧ 0 < wt q₂ ∧ wt q₁ ≠ wt q₂ := by
  obtain ⟨i, hi, j, hj, k, hk, hij, hjk, hik⟩ := h3
  have pos : ∀ x, 0 ≤ wt x → wt x ≠ 0 → 0 < wt x := fun x h0 hne => lt_of_le_of_ne h0 (Ne.symm hne)
  by_cases hi0 : wt i = 0
  · exact ⟨j, hj, k, hk, pos _ (hwt j) (fun h => hij (hi0.trans h.symm)),
      pos _ (hwt k) (fun h => hik (hi0.trans h.symm)), hjk⟩
  · by_cases hj0 : wt j = 0
    · exact ⟨i, hi, k, hk, pos _ (hwt i) hi0, pos _ (hwt k) (fun h => hjk (hj0.trans h.symm)), hik⟩
    · exact ⟨i, hi, j, hj, pos _ (hwt i) hi0, pos _ (hwt j) hj0, hij⟩

end CarrierSkel
