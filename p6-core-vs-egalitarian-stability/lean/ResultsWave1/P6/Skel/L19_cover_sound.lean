import ResultsWave1.P6.Skel.Defs

/-!
# Skeleton lemma L19: `cover_sound`

Group: ray. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L19_cover_sound.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- The pieces `{lb}, (lb,b₁), {b₁}, …, (bₘ,∞)` of strictly increasing breakpoints cover `[lb, ∞)`.

**Proof hint.** `induction bs generalizing lb with`. Nil: `itvsOf lb [] = [.pt lb, .ray lb]`; `rcases ht.eq_or_lt` (`(lb:ℝ) = t` or `<`) and pick the point or the ray (`simp [itvsOf, Itv.Mem]`). Cons `b :: bs`: from `h` (`simp [sortedFrom] at h`) get `lb < b` and `sortedFrom b bs = true`. Cases: `t = lb` (point), `lb < t < b` (open interval), `b ≤ t` (use the IH at `b` and `List.mem_cons_of_mem` twice). -/
theorem cover_sound {lb : ℚ} {bs : List ℚ} {t : ℝ} (h : sortedFrom lb bs = true)
    (ht : (lb : ℝ) ≤ t) : ∃ I ∈ itvsOf lb bs, I.Mem t := by
  induction bs generalizing lb with
  | nil =>
    rcases ht.eq_or_lt with h1 | h1
    · exact ⟨.pt lb, by simp [itvsOf], by unfold Itv.Mem; exact h1.symm⟩
    · exact ⟨.ray lb, by simp [itvsOf], by unfold Itv.Mem; exact h1⟩
  | cons b bs ih =>
    simp only [sortedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlb, hs⟩ := h
    rcases ht.eq_or_lt with h1 | h1
    · exact ⟨.pt lb, by simp [itvsOf], by unfold Itv.Mem; exact h1.symm⟩
    · by_cases hb : (b : ℝ) ≤ t
      · obtain ⟨I, hI, hmem⟩ := ih hs hb
        exact ⟨I, by simp [itvsOf, hI], hmem⟩
      · push_neg at hb
        exact ⟨.opn lb b, by simp [itvsOf], by unfold Itv.Mem; exact ⟨h1, hb⟩⟩

end P6.Skel
