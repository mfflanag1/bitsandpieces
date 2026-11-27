import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L54: `lab_card`

Group: cycle. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L54_lab_card.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `M_q` has `3q+1` labels (players per sector).

**Proof hint.** `simp [Lab, Fintype.card_sum]`; `ring`/`omega`. -/
theorem lab_card (q : ℕ) : Fintype.card (Lab q) = 3 * q + 1 := by
  simp [Lab, Fintype.card_sum]
  ring

end TriMarket.Gaps
