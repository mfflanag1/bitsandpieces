import ResultsWave1.P6.Skel.Defs

/-!
# Skeleton lemma L21: `ray_gap_algebra`

Group: ray. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L21_ray_gap_algebra.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- Proposition 3, proof (l. 520–521): `γ̂(t)(N) - v_t(N)` equals `t`, `1 - t/2`, `1/2` on the three ranges (algebra only).

**Proof hint.** `simp [Fin.sum_univ_six, rayF1, rayF2, rayF3]` then `refine ⟨by ring, by ring, by ring⟩` (or `ring_nf` per part). -/
theorem ray_gap_algebra (t : ℝ) :
    ∑ i, rayF1 t i - (4 + 2 * t) = t ∧ ∑ i, rayF2 t i - (4 + 2 * t) = 1 - t / 2 ∧
    ∑ i, rayF3 t i - (4 + 2 * t) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_six, rayF1, rayF2, rayF3] <;> ring

end P6.Skel
