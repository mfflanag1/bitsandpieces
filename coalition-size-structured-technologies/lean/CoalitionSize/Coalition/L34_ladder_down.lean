import CoalitionSize.Coalition.DefsLadder

/-!
# Coalition skeleton lemma L34: `ladder_down`

Group: ladder. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L34_ladder_down.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- The ladder bound decreases with the length from `M = s` on.

**Proof hint.** Induction on `M ≥ s` (`Nat.le_induction`): for `M ≥ s ≥ 1`, `lad s (M+1) = s - 1` (`2M ≥ s-1`), so `ladP (M+1) s = P * (s-1)/s` and `M (s-1)/s ≤ M - 1` (⇔ `s ≤ M`), with `P ≥ 0`. Hence `ladderVal (M+1) s ≤ ladderVal M s`; chain with the induction hypothesis. -/
private lemma ladder_step_down (s M : ℕ) (hs : 1 ≤ s) (hsM : s ≤ M) :
    ladderVal (M + 1) s ≤ ladderVal M s := by
  have hl : lad s (M + 1) = s - 1 := by
    unfold lad
    apply min_eq_left
    omega
  have hs1 : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := by
    rw [Nat.cast_sub hs]
    simp
  have hs0 : (s : ℚ) - 1 + 1 = (s : ℚ) := by ring
  have hP : ladP (M + 1) s = ladP M s * (((s : ℚ) - 1) / s) := by
    unfold ladP
    rw [prod_Icc_succ_top (by omega), hl, hs1, hs0]
  have hP0 : 0 ≤ ladP M s := by
    unfold ladP
    exact prod_nonneg (fun m _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
  have hspos : (0 : ℚ) < s := by exact_mod_cast (show 0 < s by omega)
  have hsM' : (s : ℚ) ≤ M := by exact_mod_cast hsM
  have hc : (M : ℚ) * (((s : ℚ) - 1) / s) ≤ (M : ℚ) - 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hspos]
    nlinarith
  unfold ladderVal
  rw [hP]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hc hP0]

theorem ladder_down (s M : ℕ) (hs : 1 ≤ s) (hsM : s ≤ M) : ladderVal M s ≤ ladderVal s s := by
  have key : ∀ k, ladderVal (s + k) s ≤ ladderVal s s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := ladder_step_down s (s + k) hs (by omega)
      rw [show s + (k + 1) = s + k + 1 by ring]
      linarith
  have := key (M - s)
  rwa [show s + (M - s) = M by omega] at this

end Coalition
