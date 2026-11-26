import ResultsWave1.P6.Skel.Defs

/-!
# Skeleton lemma L15: `itv_meets`

Group: ray. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L15_itv_meets.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- If `t ∈ I` and `t ≤ c` (resp. `≥`, `<`, `>`), then the corresponding Boolean `meets` test is true.

**Proof hint.** `cases I <;> simp only [Itv.Mem] at ht <;> simp [Itv.meetsLe, Itv.meetsGe, Itv.meetsLt, Itv.meetsGt]` and then each case is a rational inequality obtained from real ones by `exact_mod_cast` after `linarith` (e.g. `.opn lb ub`, `t ≤ c`: `(lb : ℝ) < c` by `linarith`, then `exact_mod_cast`). Point case: `subst ht`. -/
theorem itv_meets (I : Itv) (c : ℚ) {t : ℝ} (ht : I.Mem t) :
    (t ≤ c → I.meetsLe c = true) ∧ (c ≤ t → I.meetsGe c = true) ∧
    (t < c → I.meetsLt c = true) ∧ (c < t → I.meetsGt c = true) := by
  cases I with
  | pt q =>
    simp only [Itv.Mem] at ht
    subst ht
    simp only [Itv.meetsLe, Itv.meetsGe, Itv.meetsLt, Itv.meetsGt, decide_eq_true_eq]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h,
      fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  | opn lb ub =>
    simp only [Itv.Mem] at ht
    obtain ⟨h1, h2⟩ := ht
    simp only [Itv.meetsLe, Itv.meetsGe, Itv.meetsLt, Itv.meetsGt, decide_eq_true_eq]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact_mod_cast (show ((lb : ℚ) : ℝ) < (c : ℝ) by linarith)
    · exact_mod_cast (show ((c : ℚ) : ℝ) < (ub : ℝ) by linarith)
    · exact_mod_cast (show ((lb : ℚ) : ℝ) < (c : ℝ) by linarith)
    · exact_mod_cast (show ((c : ℚ) : ℝ) < (ub : ℝ) by linarith)
  | ray lb =>
    simp only [Itv.Mem] at ht
    simp only [Itv.meetsLe, Itv.meetsLt, decide_eq_true_eq]
    refine ⟨fun h => ?_, fun _ => rfl, fun h => ?_, fun _ => rfl⟩
    · exact_mod_cast (show ((lb : ℚ) : ℝ) < (c : ℝ) by linarith)
    · exact_mod_cast (show ((lb : ℚ) : ℝ) < (c : ℝ) by linarith)

end P6.Skel
