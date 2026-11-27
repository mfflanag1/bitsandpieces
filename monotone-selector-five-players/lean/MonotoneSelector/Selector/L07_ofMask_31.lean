import MonotoneSelector.Selector.Defs

/-!
# Lemma L07: `ofMask_31`

Group: mask. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- `N = 31`.

**Proof hint.** `decide` (or `ext p; fin_cases p <;> simp [ofMask]`). -/
theorem ofMask_31 : ofMask 31 = univ := by
  decide +kernel

end Selector
