import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L72: `exists_adj_of_connected`

Group: oneteam. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L72_exists_adj_of_connected.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- A connected graph on at least two sectors has an edge.

**Proof hint.** `Fintype.one_lt_card_iff.mp` gives `a ≠ b`; `hG.preconnected a b` is `Reachable`, i.e. a walk `w : G.Walk a b`; `cases w` — `nil` contradicts `a ≠ b`, `cons h _` gives `G.Adj a _`. -/
theorem exists_adj_of_connected {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (hK : 2 ≤ Fintype.card V) : ∃ u v, G.Adj u v := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨w⟩ := hG.preconnected a b
  cases w with
  | nil => exact absurd rfl hab
  | cons h _ => exact ⟨_, _, h⟩

end TriMarket.Gaps
