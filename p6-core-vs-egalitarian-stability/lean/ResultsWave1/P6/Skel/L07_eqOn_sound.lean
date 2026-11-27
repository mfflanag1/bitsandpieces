import ResultsWave1.P6.Skel.Defs

/-! # Lemma L07: `eqOn_sound` -/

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
