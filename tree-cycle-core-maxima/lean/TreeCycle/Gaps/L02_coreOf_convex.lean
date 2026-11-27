import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L02: `coreOf_convex`

Group: realgen. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L02_coreOf_convex.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- The core of a real game is convex.

**Proof hint.** `intro p hp p' hp' a b ha hb hab`; `simp only [coreOf, Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]`; sums split with `Finset.sum_add_distrib` and `Finset.mul_sum`; then `v S = a • v S + b • v S` by `hab`, and `nlinarith`/`linarith` with `mul_le_mul_of_nonneg_left`. -/
theorem coreOf_convex {ι : Type*} [Fintype ι] (v : Finset ι → ℝ) : Convex ℝ (coreOf v) := by
  intro p hp p' hp' a b ha hb hab
  simp only [coreOf, Set.mem_setOf_eq] at hp hp' ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, fun S => ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.1, hp'.1, ← add_mul, hab,
      one_mul]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hv : v S = a * v S + b * v S := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hp.2 S) ha, mul_le_mul_of_nonneg_left (hp'.2 S) hb]

end TriMarket.Gaps
