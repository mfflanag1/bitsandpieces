import CoalitionSize.Coalition.Defs

/-!
# Coalition skeleton lemma L04: `load_sum`

Group: geom. Difficulty guess: easy. Uses: none. **Proved (worked example).**

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L04_load_sum.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- Every Fano line has three points, so the total load is three times the total activity.

**Proof hint.** `simp only [load, Fin.sum_univ_seven, FanoK3.onLine]` then `simp` and `ring` (the 49 `if`s are decided by `simp` on the explicit matrix). Alternatively `Finset.sum_comm` and the fact that each row of `onLine` has three `true` entries. -/
theorem load_sum (x : Fin 7 → ℝ) : ∑ r, load x r = 3 * ∑ l, x l := by
  simp only [load, Fin.sum_univ_seven, FanoK3.onLine]
  simp
  ring

end Coalition
