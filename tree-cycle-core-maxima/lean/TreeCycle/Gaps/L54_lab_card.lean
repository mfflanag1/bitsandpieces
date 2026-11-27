import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-! # Lemma L54: `lab_card` -/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `M_q` has `3q+1` labels (players per sector).

**Proof hint.** `simp [Lab, Fintype.card_sum]`; `ring`/`omega`. -/
theorem lab_card (q : ℕ) : Fintype.card (Lab q) = 3 * q + 1 := by
  simp [Lab, Fintype.card_sum]
  ring

end TriMarket.Gaps
