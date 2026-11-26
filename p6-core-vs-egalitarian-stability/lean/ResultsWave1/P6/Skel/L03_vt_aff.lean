import ResultsWave1.P6.Skel.Defs

/-!
# Skeleton lemma L03: `vt_aff`

Group: ray. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L03_vt_aff.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- Proposition 3, proof (l. 512): `v_t(S) = w(S) + t·|S ∩ {1,5}|`, an affine function of `t`.

**Proof hint.** `vt t S = min (∑ i ∈ S, (Uq i + ct t i)) (∑ i ∈ S, (Vq i + ct t i))` (`simp only [vt, gen2, xs]`). Split the sums (`Finset.sum_add_distrib`), use `min_add_add_right`, and `wq S = min (∑ Uq) (∑ Vq)` cast to `ℝ` (`Rat.cast_min`, `Rat.cast_sum`). For the `c(t)` part: `ct t i = (cq i : ℝ) * t` with `cq = ![1,0,0,0,1,0] : Fin 6 → ℚ` (`funext i; fin_cases i <;> simp [ct]`), and `∀ S : Finset (Fin 6), ∑ i ∈ S, cq i = ((S ∩ {0,4}).card : ℚ)` by `decide +kernel` (after `revert S` / as a closed statement). Then `Finset.sum_mul` and `push_cast`. -/
theorem vt_aff (t : ℝ) (S : Finset (Fin 6)) : vt t S = Aff.eval (vAff S) t := by
  have hcq : ∀ S : Finset (Fin 6),
      ∑ i ∈ S, (![1, 0, 0, 0, 1, 0] : Fin 6 → ℚ) i = ((S ∩ {0, 4}).card : ℚ) := by
    decide +kernel
  have hct : ∀ i, ct t i = ((![1, 0, 0, 0, 1, 0] : Fin 6 → ℚ) i : ℝ) * t := by
    intro i; fin_cases i <;> simp [ct]
  have hsum : ∑ i ∈ S, ct t i = ((S ∩ {0, 4}).card : ℝ) * t := by
    simp only [hct, ← Finset.sum_mul]
    rw [← Rat.cast_sum, hcq]
    simp
  have hw : ((wq S : ℚ) : ℝ) = min (∑ i ∈ S, (Uq i : ℝ)) (∑ i ∈ S, (Vq i : ℝ)) := by
    unfold wq; rw [Rat.cast_min]; push_cast; rfl
  simp only [vt, gen2, xs]
  rw [sum_add_distrib, sum_add_distrib, hsum, min_add_add_right, ← hw]
  simp [vAff, Aff.eval]

end P6.Skel
