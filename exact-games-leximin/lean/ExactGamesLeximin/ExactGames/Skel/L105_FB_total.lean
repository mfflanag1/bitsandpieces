import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L105: `FB_total`

Group: famB. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 7.6 (l. 1214–1215): the four rows have total `3q - 1`.

**Proof hint.** `fin_cases j`; `Finset.sum_add_distrib`, `Finset.sum_ite`; filters of `range (q+3)`: `Iic q`-type (`q + 1` elements), `{1}`, `{2}`, `{q+1}`, `{q+2}`, `{0}`, and `{k ≤ q, k ≠ 2}` (`q` elements). -/
theorem FB_total (q : ℕ) (hq : 3 ≤ q) : ∀ j, ∑ k ∈ range (q + 3), FB.gen q j k = 3 * (q : ℝ) - 1 := by
  intro j
  have e : ∀ F : ℕ → ℝ, ∑ k ∈ range (q + 3), F k = ∑ k ∈ range (q + 1), F k + F (q + 1) + F (q + 2) := by
    intro F; rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have m1 : 1 ∈ range (q + 1) := by simp; omega
  have m2 : 2 ∈ range (q + 1) := by simp; omega
  show ∑ k ∈ range (q + 3), ![FB.B0 q, FB.B1 q, FB.B2 q, FB.B3 q] j k = _
  fin_cases j
  · show ∑ k ∈ range (q + 3), FB.B0 q k = _
    rw [e, Finset.sum_congr rfl (fun k hk => (by
      have := Finset.mem_range.mp hk
      unfold FB.B0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega : FB.B0 q k = 1))]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    unfold FB.B0; split_ifs <;> first | (push_cast; ring_nf; done) | (exfalso; omega) | (push_cast; ring)
  · show ∑ k ∈ range (q + 3), FB.B1 q k = _
    rw [e, Finset.sum_congr rfl (fun k hk => (by
      have := Finset.mem_range.mp hk
      unfold FB.B1; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega :
        FB.B1 q k = (if k = 1 then (q : ℝ) else 0) + (if k = 2 then (q : ℝ) - 1 else 0)))]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos m1, if_pos m2]
    unfold FB.B1; split_ifs <;> first | (push_cast; ring_nf; done) | (exfalso; omega) | (push_cast; ring)
  · show ∑ k ∈ range (q + 3), FB.B2 q k = _
    rw [e, Finset.sum_congr rfl (fun k hk => (by
      have := Finset.mem_range.mp hk
      unfold FB.B2; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega :
        FB.B2 q k = (if k = 0 then (q : ℝ) else 0) + (if k = 2 then (q : ℝ) - 1 else 0)))]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (by simp), if_pos m2]
    unfold FB.B2; split_ifs <;> first | (push_cast; ring_nf; done) | (exfalso; omega) | (push_cast; ring)
  · show ∑ k ∈ range (q + 3), FB.B3 q k = _
    rw [e, Finset.sum_congr rfl (fun k hk => (by
      have := Finset.mem_range.mp hk
      unfold FB.B3; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega :
        FB.B3 q k = 1 - (if k = 2 then (1 : ℝ) else 0)))]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos m2]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    unfold FB.B3; split_ifs <;> first | (push_cast; ring_nf; done) | (exfalso; omega) | (push_cast; ring)

end ExactGames.Skel
