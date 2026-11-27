import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L44: `simp_card`

Group: simplex. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L44_simp_card.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- The simplex has `4q+3` vertices, i.e. dimension `4q+2`.

**Proof hint.** `simp [SIdx, Fintype.card_sum, Fintype.card_prod]`; `ring`/`omega`. -/
theorem simp_card (q : ℕ) : Fintype.card (SIdx q) = 4 * q + 3 := by
  simp [SIdx, Fintype.card_sum, Fintype.card_prod]
  ring

end TriMarket.Gaps
