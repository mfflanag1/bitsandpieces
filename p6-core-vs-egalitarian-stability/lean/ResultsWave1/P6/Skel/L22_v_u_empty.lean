import ResultsWave1.P6.Skel.Defs

/-! # Lemma L22: `v_u_empty` -/

namespace P6.Skel

open Finset P6

/-- The witness games are games in the sense of the paper: `v(∅) = 0` and `u(∅) = 0`.

**Proof hint.** `simp [v, u, gen2, xs]`. -/
theorem v_u_empty : v ∅ = 0 ∧ u ∅ = 0 := by
  simp [v, u, gen2, xs]

end P6.Skel
