import MonotoneSelector.Selector.Defs

/-!
# Lemma L44: `exact_balanced`

Group: C. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- Section 1: exact games are balanced (totally balanced, in fact).

**Proof hint.** `obtain ⟨x, hx, -⟩ := h univ`; `exact ⟨x, hx⟩`. -/
theorem exact_balanced {n : ℕ} (w : Finset (Fin n) → ℝ) (h : Exact w) : Balanced w := by
  obtain ⟨x, hx, -⟩ := h univ
  exact ⟨x, hx⟩

end Selector
