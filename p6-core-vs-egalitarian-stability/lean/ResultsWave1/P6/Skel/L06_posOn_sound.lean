import ResultsWave1.P6.Skel.Defs

/-!
# Skeleton lemma L06: `posOn_sound`

Group: ray. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L06_posOn_sound.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- Soundness of the endpoint test `posOn` (strict positivity on the interval).

**Proof hint.** As in `nonnegOn_sound` (L05, proved): `cases I`, `simp [posOn, nonnegOn, Aff.at, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h`, `simp only [Itv.Mem] at ht`, cast the rational endpoint inequalities to `ℝ` (`exact_mod_cast`). For `.opn lb ub` write `f(t)` as the convex combination `((ub - t) f(lb) + (t - lb) f(ub)) / (ub - lb)` of the endpoint values: with `f(lb), f(ub) ≥ 0` and one of them `> 0`, `nlinarith` (or `positivity` after the identity) gives `0 < f(t)`; multiply out: `(ub - lb) * f(t) = (ub - t) * f(lb) + (t - lb) * f(ub)` is a ring identity. For `.ray lb`: `f(t) = f(lb) + b (t - lb)` with `b ≥ 0`, and either `f(lb) > 0` or `b > 0`. -/
theorem posOn_sound {I : Itv} {f : Aff} {t : ℝ} (h : posOn I f = true)
    (ht : I.Mem t) : 0 < Aff.eval f t := by
  obtain ⟨a, b⟩ := f
  cases I with
  | pt q =>
    simp only [posOn, Aff.at, decide_eq_true_eq] at h
    simp only [Itv.Mem] at ht
    subst ht
    have h' : (0 : ℝ) < (a : ℝ) + (b : ℝ) * (q : ℝ) := by exact_mod_cast h
    simpa [Aff.eval] using h'
  | opn lb ub =>
    simp only [posOn, nonnegOn, Aff.at, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨h1', h2'⟩, hpos⟩ := h
    simp only [Itv.Mem] at ht
    have h1 : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) * (lb : ℝ) := by exact_mod_cast h1'
    have h2 : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) * (ub : ℝ) := by exact_mod_cast h2'
    have hlt : (0 : ℝ) < (ub : ℝ) - lb := by linarith [ht.1, ht.2]
    have key : ((ub : ℝ) - lb) * ((a : ℝ) + (b : ℝ) * t) =
        ((ub : ℝ) - t) * ((a : ℝ) + (b : ℝ) * lb) + (t - lb) * ((a : ℝ) + (b : ℝ) * ub) := by
      ring
    have hprod : 0 < ((ub : ℝ) - lb) * ((a : ℝ) + (b : ℝ) * t) := by
      rw [key]
      rcases hpos with hp | hp
      · have hp' : (0 : ℝ) < (a : ℝ) + (b : ℝ) * (lb : ℝ) := by exact_mod_cast hp
        have e1 := mul_pos (by linarith [ht.2] : (0 : ℝ) < (ub : ℝ) - t) hp'
        have e2 := mul_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ t - lb) h2
        linarith
      · have hp' : (0 : ℝ) < (a : ℝ) + (b : ℝ) * (ub : ℝ) := by exact_mod_cast hp
        have e1 := mul_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ (ub : ℝ) - t) h1
        have e2 := mul_pos (by linarith [ht.1] : (0 : ℝ) < t - lb) hp'
        linarith
    simp only [Aff.eval]
    nlinarith [hprod, hlt]
  | ray lb =>
    simp only [posOn, nonnegOn, Aff.at, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨h1', h2'⟩, hpos⟩ := h
    simp only [Itv.Mem] at ht
    have h1 : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) * (lb : ℝ) := by exact_mod_cast h1'
    have h2 : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h2'
    have ht' : (0 : ℝ) ≤ t - lb := by linarith
    simp only [Aff.eval]
    rcases hpos with hp | hp
    · have hp' : (0 : ℝ) < (a : ℝ) + (b : ℝ) * (lb : ℝ) := by exact_mod_cast hp
      nlinarith [mul_nonneg h2 ht']
    · have hp' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hp
      nlinarith [mul_pos hp' (show (0 : ℝ) < t - lb by linarith)]

end P6.Skel
