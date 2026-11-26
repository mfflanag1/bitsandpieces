import ResultsWave1.P6.Skel.Defs

/-!
# Skeleton lemma L07: `eqOn_sound`

Group: ray. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L07_eqOn_sound.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- Soundness of `eqOn`.

**Proof hint.** `cases I` with `simp [eqOn, Itv.Mem] at h ht`. Point: `subst ht`, `Aff.eval f q = ((Aff.at f q : ℚ) : ℝ)` by `simp [Aff.eval, Aff.at]`; use `h` and `exact_mod_cast`. Interval and ray: `h : f = g`, so `subst h; rfl`. -/
theorem eqOn_sound {I : Itv} {f g : Aff} {t : ℝ} (h : eqOn I f g = true)
    (ht : I.Mem t) : Aff.eval f t = Aff.eval g t := by
  cases I with
  | pt q =>
    simp only [eqOn, decide_eq_true_eq] at h
    simp only [Itv.Mem] at ht
    subst ht
    have h' : ((Aff.at f q : ℚ) : ℝ) = ((Aff.at g q : ℚ) : ℝ) := by rw [h]
    simp only [Aff.at, Rat.cast_add, Rat.cast_mul] at h'
    simp only [Aff.eval]
    exact h'
  | opn _ _ =>
    simp only [eqOn, decide_eq_true_eq] at h
    rw [h]
  | ray _ =>
    simp only [eqOn, decide_eq_true_eq] at h
    rw [h]

end P6.Skel
