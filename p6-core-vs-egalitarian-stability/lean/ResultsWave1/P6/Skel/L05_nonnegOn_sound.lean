import ResultsWave1.P6.Skel.Defs

/-!
# Skeleton lemma L05: `nonnegOn_sound`

Group: ray. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L05_nonnegOn_sound.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- Soundness of the endpoint test `nonnegOn`.

**Proof hint.** PROVED (worked example): split on the interval; on `(lb, ub)` use
`(ub - lb) f(t) = (ub - t) f(lb) + (t - lb) f(ub)`; on `(lb, ∞)` use `f(t) = f(lb) + b (t - lb)`. -/
theorem nonnegOn_sound {I : Itv} {f : Aff} {t : ℝ} (h : nonnegOn I f = true)
    (ht : I.Mem t) : 0 ≤ Aff.eval f t := by
  obtain ⟨a, b⟩ := f
  cases I with
  | pt q =>
    simp only [nonnegOn, Aff.at, decide_eq_true_eq] at h
    simp only [Itv.Mem] at ht
    subst ht
    have h' : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) * (q : ℝ) := by exact_mod_cast h
    simpa [Aff.eval] using h'
  | opn lb ub =>
    simp only [nonnegOn, Aff.at, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Itv.Mem] at ht
    have h1 : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) * (lb : ℝ) := by exact_mod_cast h.1
    have h2 : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) * (ub : ℝ) := by exact_mod_cast h.2
    have key : ((ub : ℝ) - lb) * ((a : ℝ) + (b : ℝ) * t) =
        ((ub : ℝ) - t) * ((a : ℝ) + (b : ℝ) * lb) + (t - lb) * ((a : ℝ) + (b : ℝ) * ub) := by
      ring
    have hprod : 0 ≤ ((ub : ℝ) - lb) * ((a : ℝ) + (b : ℝ) * t) := by
      rw [key]
      exact add_nonneg (mul_nonneg (by linarith [ht.2]) h1) (mul_nonneg (by linarith [ht.1]) h2)
    simp only [Aff.eval]
    nlinarith [ht.1, ht.2]
  | ray lb =>
    simp only [nonnegOn, Aff.at, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Itv.Mem] at ht
    have h1 : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) * (lb : ℝ) := by exact_mod_cast h.1
    have h2 : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h.2
    simp only [Aff.eval]
    nlinarith [mul_nonneg h2 (sub_nonneg.mpr ht.le)]

end P6.Skel
