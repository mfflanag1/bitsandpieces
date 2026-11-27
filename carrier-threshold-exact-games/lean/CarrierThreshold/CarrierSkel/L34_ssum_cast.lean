import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsReduced

/-!
# Lemma L34: `ssum_cast`

Group: reduced. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Real subset sums over a subset of the support `{i, j, k}` are casts of the rational `ssum`
selected by the membership bits.

**Proof hint.** Membership: `a ∈ J` gives `inSel i j k a` (`hJ`), i.e. `a = i ∨ a = j ∨ a = k`, and then the
corresponding `decide (· ∈ J) = true`; conversely each disjunct of `inBits` gives `a ∈ J`
(`decide_eq_true_iff`, `inBits`, `inSel`). Sum: `∑ a ∈ J, ζ a = ∑ a, if a ∈ J then ζ a else 0`
(`Finset.sum_ite_mem`, `Finset.univ_inter`); rewrite the condition by the first part and `ζ` by
`hζ` (inside the `if`), unfold `ssum`, `push_cast` (`Rat.cast_sum`, `Rat.cast_ite`). -/
theorem ssum_cast {L : ℕ} (i j k : Fin L) (z : List ℚ) (ζ : Fin L → ℝ)
    (hζ : ∀ a, inSel i j k a → ζ a = (lget z a : ℝ)) (J : Finset (Fin L))
    (hJ : ∀ a ∈ J, inSel i j k a) :
    (∀ a, a ∈ J ↔ inBits i j k (decide (i ∈ J)) (decide (j ∈ J)) (decide (k ∈ J)) a) ∧
      ∑ a ∈ J, ζ a = (ssum (lget z) i j k (decide (i ∈ J)) (decide (j ∈ J)) (decide (k ∈ J)) : ℝ) := by
  have hpart : ∀ a, a ∈ J ↔
      inBits i j k (decide (i ∈ J)) (decide (j ∈ J)) (decide (k ∈ J)) a := by
    intro a
    constructor
    · intro ha
      rcases hJ a ha with h | h | h
      · exact Or.inl ⟨decide_eq_true (by rw [← h]; exact ha), h⟩
      · exact Or.inr (Or.inl ⟨decide_eq_true (by rw [← h]; exact ha), h⟩)
      · exact Or.inr (Or.inr ⟨decide_eq_true (by rw [← h]; exact ha), h⟩)
    · rintro (⟨hi, h⟩ | ⟨hj', h⟩ | ⟨hk, h⟩)
      · rw [h]; exact of_decide_eq_true hi
      · rw [h]; exact of_decide_eq_true hj'
      · rw [h]; exact of_decide_eq_true hk
  refine ⟨hpart, ?_⟩
  have hsum1 : ∑ a ∈ J, ζ a = ∑ a, if a ∈ J then ζ a else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum1, ssum]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a ∈ J
  · rw [if_pos h, if_pos ((hpart a).1 h), hζ a (hJ a h)]
  · rw [if_neg h, if_neg (fun h' => h ((hpart a).2 h')), Rat.cast_zero]

end CarrierSkel
