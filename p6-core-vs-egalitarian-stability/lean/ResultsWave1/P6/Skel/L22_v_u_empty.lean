import ResultsWave1.P6.Skel.Defs

/-!
# Skeleton lemma L22: `v_u_empty`

Group: cor. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L22_v_u_empty.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- The witness games are games in the sense of the paper: `v(∅) = 0` and `u(∅) = 0`.

**Proof hint.** `simp [v, u, gen2, xs]`. -/
theorem v_u_empty : v ∅ = 0 ∧ u ∅ = 0 := by
  simp [v, u, gen2, xs]

end P6.Skel
