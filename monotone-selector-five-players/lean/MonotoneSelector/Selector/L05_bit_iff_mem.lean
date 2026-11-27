import MonotoneSelector.Selector.Defs

/-!
# Lemma L05: `bit_iff_mem`

Group: mask. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- Section 3.4: `p ∈ S` iff bit `p` of the mask is set.

**Proof hint.** `simp [bit, ofMask]`. -/
theorem bit_iff_mem (m p : ℕ) (hp : p < 5) : bit m p = true ↔ (⟨p, hp⟩ : Fin 5) ∈ ofMask m := by
  simp [bit, ofMask]

end Selector
