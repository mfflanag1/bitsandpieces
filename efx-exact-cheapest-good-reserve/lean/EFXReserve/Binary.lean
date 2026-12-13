import Mathlib.Tactic

namespace BitsAndPieces.EFXReserve
set_option maxHeartbeats 2000000

/-- Both the cut and number of Boolean evaluations. A valid calling
invariant has ok(lo), not ok(hi), and lo < hi. -/
def binaryCut (ok : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  if lo+1 < hi then
    let pivot := lo + (hi-lo)/2
    let picked := if ok pivot then binaryCut ok pivot hi else binaryCut ok lo pivot
    (picked.1, picked.2 + 1)
  else (lo,0)
termination_by hi-lo
decreasing_by all_goals omega

theorem binaryCut_correct (ok : ℕ → Bool) (lo hi : ℕ)
    (hlo : ok lo = true) (hhi : ok hi = false) (hlt : lo < hi) :
    lo ≤ (binaryCut ok lo hi).1 ∧ (binaryCut ok lo hi).1 < hi ∧
      ok (binaryCut ok lo hi).1 = true ∧ ok ((binaryCut ok lo hi).1 + 1) = false := by
  rw [binaryCut]
  split
  · rename_i h
    let m := lo + (hi-lo)/2
    have hmL : lo < m := by dsimp [m]; omega
    have hmH : m < hi := by dsimp [m]; omega
    change lo ≤ (if ok m then binaryCut ok m hi else binaryCut ok lo m).1 ∧
      (if ok m then binaryCut ok m hi else binaryCut ok lo m).1 < hi ∧
      ok (if ok m then binaryCut ok m hi else binaryCut ok lo m).1 = true ∧
      ok ((if ok m then binaryCut ok m hi else binaryCut ok lo m).1 + 1) = false
    cases hm : ok m
    · simp only [Bool.false_eq_true,if_false]
      obtain ⟨hl,hr,hy,hn⟩ := binaryCut_correct ok lo m hlo hm hmL
      exact ⟨hl,hr.trans hmH,hy,hn⟩
    · simp only [if_true]
      obtain ⟨hl,hr,hy,hn⟩ := binaryCut_correct ok m hi hm hhi hmH
      exact ⟨hmL.le.trans hl,hr,hy,hn⟩
  · rename_i h
    have he : lo+1 = hi := by omega
    exact ⟨le_rfl,hlt,hlo,he.symm ▸ hhi⟩
termination_by hi-lo
decreasing_by all_goals omega

/-- Every call halves the interval up to rounding. An interval of width
at most 2^n therefore needs at most n Boolean evaluations. -/
theorem binaryCut_evaluations (ok : ℕ → Bool) (n lo hi : ℕ) (hspan : hi-lo ≤ 2^n) :
    (binaryCut ok lo hi).2 ≤ n := by
  induction n generalizing lo hi with
  | zero =>
    simp only [pow_zero] at hspan
    rw [binaryCut, if_neg (show ¬lo+1 < hi by omega)]
  | succ n ih =>
    rw [binaryCut]
    split
    · rename_i h
      let m := lo + (hi-lo)/2
      change (if ok m then binaryCut ok m hi else binaryCut ok lo m).2 + 1 ≤ n+1
      have hspan' : hi-lo ≤ 2^n * 2 := by simpa only [pow_succ] using hspan
      have hL : m-lo ≤ 2^n := by dsimp [m]; omega
      have hH : hi-m ≤ 2^n := by dsimp [m]; omega
      split
      · exact Nat.add_le_add_right (ih m hi hH) 1
      · exact Nat.add_le_add_right (ih lo m hL) 1
    · exact Nat.zero_le _

end BitsAndPieces.EFXReserve
#print axioms BitsAndPieces.EFXReserve.binaryCut_correct
#print axioms BitsAndPieces.EFXReserve.binaryCut_evaluations
