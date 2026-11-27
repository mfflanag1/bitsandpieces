import MonotoneSelector.Selector.Defs

/-!
# Lemma L43: `balanced_empty`

Group: C. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- a balanced (TU) game has `v(∅) ≤ 0`.

**Proof hint.** `obtain ⟨x, -, hx⟩ := h`; `simpa using hx ∅`. -/
theorem balanced_empty {n : ℕ} (w : Finset (Fin n) → ℝ) (h : Balanced w) : w ∅ ≤ 0 := by
  obtain ⟨x, -, hx⟩ := h
  simpa using hx ∅

end Selector
