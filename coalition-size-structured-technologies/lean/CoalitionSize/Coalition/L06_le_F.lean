import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L05_F_bdd

/-!
# Coalition skeleton lemma L06: `le_F`

-/

namespace Coalition

open Finset Filter Topology

/-- Weak packing bound: the value of any feasible packing is at most `F c`.

**Proof hint.** `le_csSup (F_bdd c) ⟨x, hx, rfl⟩` (unfold `F`). -/
theorem le_F {c x : Fin 7 → ℝ} (hx : Feasible c x) : ∑ l, x l ≤ F c := by
  unfold F
  exact le_csSup (F_bdd c) ⟨x, hx, rfl⟩

end Coalition
