import MonotoneSelector.Selector.Defs

/-!
# Lemma L45: `P1_grand`

Group: C. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- (P1) at `U = N`: `G_s ≤ G_t` (Definition `def:family`).

**Proof hint.** `hP1 e univ (subset_univ _)`. -/
theorem P1_grand {n : ℕ} {ι E : Type*} (F : BlockFamily n ι E) (hP1 : F.P1) (e : E) :
    F.G (F.src e) ≤ F.G (F.tgt e) := by
  exact hP1 e univ (subset_univ _)

end Selector
