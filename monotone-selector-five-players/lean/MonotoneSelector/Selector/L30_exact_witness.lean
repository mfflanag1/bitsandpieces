import MonotoneSelector.Selector.Defs

/-!
# Lemma L30: `exact_witness`

Group: case. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1, "The cone": exactness supplies `x^{a,S}`.

**Proof hint.** `choose x hx hS using fun S : ℕ => h (ofMask S)`; `exact ⟨x, fun S => ⟨hx S, hS S⟩⟩`. -/
theorem exact_witness (w : Finset (Fin 5) → ℝ) (h : Exact w) :
    ∃ x : ℕ → Fin 5 → ℝ, ∀ S, x S ∈ Core w ∧ ∑ p ∈ ofMask S, x S p = w (ofMask S) := by
  choose x hx hS using fun S : ℕ => h (ofMask S)
  exact ⟨x, fun S => ⟨hx S, hS S⟩⟩

end Selector
