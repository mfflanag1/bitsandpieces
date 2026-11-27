import MonotoneSelector.Selector.Defs

/-!
# Lemma L06: `supMask_iff`

Group: mask. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- Section 3.4 (masks); `U ⊇ B` test of `verify_certs_strict.py`.

**Proof hint.** A finite check: prove `∀ U B : Fin 32, (supMask U B = true ↔ ofMask B ⊆ ofMask U)` by `decide +kernel` (or `decide`), then apply it to `⟨U, hU⟩`, `⟨Bm, hB⟩`. If `decide` is slow, `interval_cases` is an alternative. -/
theorem supMask_iff (U Bm : ℕ) (hU : U < 32) (hB : Bm < 32) :
    supMask U Bm = true ↔ ofMask Bm ⊆ ofMask U := by
  have key : ∀ U B : Fin 32, (supMask U.val B.val = true ↔ ofMask B.val ⊆ ofMask U.val) := by
    decide +kernel
  exact key ⟨U, hU⟩ ⟨Bm, hB⟩

end Selector
