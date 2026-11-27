import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L05_F_bdd

/-!
# Coalition skeleton lemma L06: `le_F`

Group: geom. Difficulty guess: easy. Uses: F_bdd.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L06_le_F.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- Weak packing bound: the value of any feasible packing is at most `F c`.

**Proof hint.** `le_csSup (F_bdd c) ⟨x, hx, rfl⟩` (unfold `F`). -/
theorem le_F {c x : Fin 7 → ℝ} (hx : Feasible c x) : ∑ l, x l ≤ F c := by
  unfold F
  exact le_csSup (F_bdd c) ⟨x, hx, rfl⟩

end Coalition
