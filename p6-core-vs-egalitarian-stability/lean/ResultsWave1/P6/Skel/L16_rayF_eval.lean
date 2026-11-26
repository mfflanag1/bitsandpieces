import ResultsWave1.P6.Skel.Defs

/-!
# Skeleton lemma L16: `rayF_eval`

Group: ray. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L16_rayF_eval.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- The symbolic formula vectors `F1a`, `F2a`, `F3a` evaluate to the paper's claims vectors.

**Proof hint.** `fin_cases i <;> simp [Aff.eval, F1a, F2a, F3a, rayF1, rayF2, rayF3] <;> norm_num <;> ring_nf` (each entry is a linear identity in `t`). -/
theorem rayF_eval (t : ℝ) (i : Fin 6) :
    Aff.eval (F1a i) t = rayF1 t i ∧ Aff.eval (F2a i) t = rayF2 t i ∧
    Aff.eval (F3a i) t = rayF3 t i := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [Aff.eval, F1a, F2a, F3a, rayF1, rayF2, rayF3] <;> push_cast <;> ring

end P6.Skel
