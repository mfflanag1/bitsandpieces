import TreeCycle.Pilot.DefsTriangle

/-!
# Pilot lemma L12: `tri_worth_le_five`

Group: triangle. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L12_tri_worth_le_five.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Lemma `lem:triangle`: every team has worth at most 5.

**Proof hint.** Every entry of `A` and `B` is at most 2 and every entry of `C` at most 1. Prove three
one-line bounds `triA x y ≤ 2`, `triB x y ≤ 2`, `triC x y ≤ 1` by
`rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> simp [triA] <;> split_ifs <;> norm_num`,
then `simp only [Market.worth, Mq]; linarith`. -/
theorem tri_worth_le_five (q : ℕ) (t : Team (Lab q)) : (Mq q).worth t ≤ 5 := by
  have hA : ∀ x y : Lab q, triA x y ≤ 2 := by
    intro x y
    rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> simp [triA] <;> split_ifs <;> norm_num
  have hB : ∀ x y : Lab q, triB x y ≤ 2 := by
    intro x y
    rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> simp [triB] <;> split_ifs <;> norm_num
  have hC : ∀ x y : Lab q, triC x y ≤ 1 := by
    intro x y
    rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> simp [triC] <;> split_ifs <;> norm_num
  simp only [Market.worth, Mq]
  linarith [hA t.1 t.2.1, hB t.1 t.2.2, hC t.2.1 t.2.2]

end TriMarket.Pilot
