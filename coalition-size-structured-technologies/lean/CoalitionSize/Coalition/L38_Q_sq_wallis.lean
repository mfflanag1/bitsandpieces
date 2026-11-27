import CoalitionSize.Coalition.DefsLadder

/-!
# Coalition skeleton lemma L38: `Q_sq_wallis`

Group: asym. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L38_Q_sq_wallis.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

private lemma Q_succ_real (k : ℕ) (hk : 1 ≤ k) :
    ((Q (k + 1) : ℚ) : ℝ) = ((Q k : ℚ) : ℝ) * (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) := by
  have h : Q (k + 1) = Q k * ((2 * ((k : ℚ) + 1)) / (2 * ((k : ℚ) + 1) - 1)) := by
    unfold Q
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ k + 1)]
    push_cast
    ring
  rw [h]
  push_cast
  have hk1 : (2 * ((k : ℝ) + 1) - 1) = 2 * (k : ℝ) + 1 := by ring
  rw [hk1]
  ring

/-- Link to Wallis: `Q_k^2 = W_k (2k+1)/4` with `W_k` = `Real.Wallis.W k`.

**Proof hint.** Induction on `k ≥ 1`: base `W 1 = 2·2/(1·3) = 4/3` (`simp [Real.Wallis.W]; norm_num`), `Q 1 = 1`. Step: `Real.Wallis.W_succ` and `Q (k+1) = Q k * (2k+2)/(2k+1)` (`Finset.prod_Icc_succ_top`, `push_cast`); `field_simp`, `ring`. -/
theorem Q_sq_wallis (k : ℕ) (hk : 1 ≤ k) : ((Q k : ℝ)) ^ 2 = Real.Wallis.W k * (2 * k + 1) / 4 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : Q 1 = 1 := by simp [Q]
    rw [h1]
    simp [Real.Wallis.W]
    norm_num
  | succ n hn ih =>
    rw [Q_succ_real n hn, Real.Wallis.W_succ]
    have hpos1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hpos3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    push_cast
    rw [div_pow, mul_pow, ih]
    field_simp
    ring

end Coalition
