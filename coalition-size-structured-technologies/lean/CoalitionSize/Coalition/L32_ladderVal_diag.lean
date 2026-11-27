import CoalitionSize.Coalition.DefsLadder
import CoalitionSize.Coalition.L31_prod_head

/-!
# Coalition skeleton lemma L32: `ladderVal_diag`

Group: ladder. Difficulty guess: medium. Uses: prod_head.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L32_ladderVal_diag.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- At ladder length `M = s` the ladder bound is exactly `B_s` (note.tex l. 206, 225).

**Proof hint.** With `h = (s+1)/2`: split `Icc 2 s` at `h` (`Finset.prod_Ico_consecutive` after `Icc a b = Ico a (b+1)`, or `Finset.prod_union` of `Icc 2 h` and `Icc (h+1) s`). For `m ≤ h`, `lad s m = 2(m-1)` (`2(m-1) ≤ s-1`, `omega`), giving `Q h / h` by `prod_head`; for `h < m ≤ s`, `lad s m = s-1`, a constant factor `(s-1)/s` (cast `s - 1 + 1 = s`), `Finset.prod_const`, `Nat.card_Icc` = `s - h`. Then `simp only [ladderVal, B]` and `ring`. -/
theorem ladderVal_diag (s : ℕ) (hs : 1 ≤ s) : ladderVal s s = B s := by
  have hh1 : 1 ≤ (s + 1) / 2 := by omega
  have hsplit : Icc 2 s = Icc 2 ((s + 1) / 2) ∪ Icc ((s + 1) / 2 + 1) s := by
    ext m
    simp only [mem_union, mem_Icc]
    omega
  have hdisj : Disjoint (Icc 2 ((s + 1) / 2)) (Icc ((s + 1) / 2 + 1) s) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [mem_Icc] at hm1 hm2
    omega
  have hP : ladP s s = Q ((s + 1) / 2) / (((s + 1) / 2 : ℕ) : ℚ) * (((s : ℚ) - 1) / s) ^ (s - (s + 1) / 2) := by
    unfold ladP
    rw [hsplit, prod_union hdisj]
    congr 1
    · refine Eq.trans ?_ (prod_head ((s + 1) / 2) hh1)
      apply prod_congr rfl
      intro m hm
      simp only [mem_Icc] at hm
      have hl : lad s m = 2 * (m - 1) := by
        unfold lad
        apply min_eq_right
        omega
      rw [hl]
    · have hterm : ∀ m ∈ Icc ((s + 1) / 2 + 1) s, (lad s m : ℚ) / (lad s m + 1) = ((s : ℚ) - 1) / s := by
        intro m hm
        simp only [mem_Icc] at hm
        have hl : lad s m = s - 1 := by
          unfold lad
          apply min_eq_left
          omega
        have hs1 : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := by
          rw [Nat.cast_sub hs]
          simp
        have hs0 : ((s - 1 : ℕ) : ℚ) + 1 = (s : ℚ) := by
          rw [hs1]
          ring
        rw [hl, hs0, hs1]
      rw [prod_congr rfl hterm, prod_const, Nat.card_Icc, show s + 1 - ((s + 1) / 2 + 1) = s - (s + 1) / 2 by omega]
  unfold ladderVal B
  rw [hP]
  ring

end Coalition
