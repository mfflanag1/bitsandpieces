import MonotoneSelector.Selector.Defs

/-!
# Lemma L42: `gmin_le`

Group: C. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- Theorems C, C*: `g = min_k G_k ≤ G_k`.

**Proof hint.** `Finset.inf'_le _ (Finset.mem_univ k)`. -/
theorem gmin_le {n : ℕ} {ι E : Type*} [Fintype ι] [Nonempty ι] (F : BlockFamily n ι E) (k : ι) :
    F.gmin ≤ F.G k := by
  exact Finset.inf'_le _ (Finset.mem_univ k)

end Selector
