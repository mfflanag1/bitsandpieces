import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-! # Lemma L44: `simp_card` -/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- The simplex has `4q+3` vertices, i.e. dimension `4q+2`.

**Proof hint.** `simp [SIdx, Fintype.card_sum, Fintype.card_prod]`; `ring`/`omega`. -/
theorem simp_card (q : ℕ) : Fintype.card (SIdx q) = 4 * q + 3 := by
  simp [SIdx, Fintype.card_sum, Fintype.card_prod]
  ring

end TriMarket.Gaps
