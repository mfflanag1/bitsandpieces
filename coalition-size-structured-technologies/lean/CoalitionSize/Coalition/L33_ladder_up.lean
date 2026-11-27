import CoalitionSize.Coalition.DefsLadder

/-!
# Coalition skeleton lemma L33: `ladder_up`

Group: ladder. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L33_ladder_up.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- The ladder bound increases with the length up to `M = s`.

**Proof hint.** It suffices (`Nat.le_induction` towards `s`) that `ladderVal M s ≤ ladderVal (M+1) s` for `1 ≤ M`, `M+1 ≤ s`. With `a = lad s (M+1) = min(s-1, 2M) ≥ M` and `P = ladP M s ≥ 0`: `ladP (M+1) s = P * a/(a+1)` (`Finset.prod_Icc_succ_top`) and `M * a/(a+1) ≥ M * M/(M+1) ≥ M - 1`. `simp only [ladderVal]`, `push_cast`, `gcongr`/`nlinarith`. -/
private lemma ladder_step (s M : ℕ) (hM : 1 ≤ M) (hMs : M + 1 ≤ s) :
    ladderVal M s ≤ ladderVal (M + 1) s := by
  have hP : ladP (M + 1) s = ladP M s * ((lad s (M + 1) : ℚ) / (lad s (M + 1) + 1)) := by
    unfold ladP
    rw [prod_Icc_succ_top (by omega)]
  have haM : M ≤ lad s (M + 1) := by
    unfold lad
    apply le_min
    · omega
    · omega
  have haM' : (M : ℚ) ≤ (lad s (M + 1) : ℚ) := by exact_mod_cast haM
  have hP0 : 0 ≤ ladP M s := by
    unfold ladP
    exact prod_nonneg (fun m _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
  set x : ℚ := (lad s (M + 1) : ℚ) with hx
  have hq : (M : ℚ) - 1 ≤ (M : ℚ) * (x / (x + 1)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith
  unfold ladderVal
  rw [hP]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hq hP0]

theorem ladder_up (s M : ℕ) (hM : 1 ≤ M) (hMs : M ≤ s) : ladderVal M s ≤ ladderVal s s := by
  have key : ∀ k, M + k ≤ s → ladderVal M s ≤ ladderVal (M + k) s := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := ladder_step s (M + k) (by omega) (by omega)
      rw [show M + (k + 1) = M + k + 1 by ring]
      linarith
  have := key (s - M) (by omega)
  rwa [show M + (s - M) = s by omega] at this

end Coalition
