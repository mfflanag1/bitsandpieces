import MonotoneSelector.Selector.Defs

/-!
# Lemma L08: `ofMask_ne`

Group: mask. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- proper nonempty coalitions are the masks `1..30`.

**Proof hint.** Finite check: `∀ S : Fin 31, 1 ≤ S.val → (ofMask S ≠ ∅ ∧ ofMask S ≠ univ)` by `decide`, applied to `⟨S, by omega⟩`; or `interval_cases S <;> decide`. -/
theorem ofMask_ne (S : ℕ) (h1 : 1 ≤ S) (h2 : S ≤ 30) : ofMask S ≠ ∅ ∧ ofMask S ≠ univ := by
  have key : ∀ S : Fin 31, 1 ≤ S.val → (ofMask S.val ≠ ∅ ∧ ofMask S.val ≠ univ) := by
    decide +kernel
  exact key ⟨S, by omega⟩ h1

end Selector
