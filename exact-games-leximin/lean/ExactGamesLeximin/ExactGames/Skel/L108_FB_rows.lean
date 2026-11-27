import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L108: `FB_rows`

Group: famB. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 7.6 (l. 1216–1225): `B_a + B_f = q`, `B(Q) + B_g = 2q - 1`, `max B(Q ∖ {y₁}) = q - 1`, `max (B_a + B(Q ∖ {y₂})) = q`, and `B_f + B_g ≥ q` with equality at `B₁`.

**Proof hint.** `fin_cases j`; sums over `Icc 1 q`, `Icc 2 q` and `(Icc 1 q).erase 2` with `Finset.sum_ite` and filter cards (`omega`). Values: `B(Q ∖ {y₁})`: `q-1, q-1, q-1, q-2`; `B_a + B(Q ∖ {y₂})`: `q` in all rows; `B_f + B_g`: `2q-2, q, q, 2q-1`. -/
theorem FB_rows (q : ℕ) (hq : 3 ≤ q) :
    (∀ j, FB.gen q j 0 + FB.gen q j (q + 1) = q) ∧
    (∀ j, ∑ k ∈ Icc 1 q, FB.gen q j k + FB.gen q j (q + 2) = 2 * (q : ℝ) - 1) ∧
    (∀ j, ∑ k ∈ Icc 2 q, FB.gen q j k ≤ (q : ℝ) - 1) ∧
    (∀ j, FB.gen q j 0 + ∑ k ∈ (Icc 1 q).erase 2, FB.gen q j k ≤ q) ∧
    (∀ j, (q : ℝ) ≤ FB.gen q j (q + 1) + FB.gen q j (q + 2)) ∧
    FB.gen q 1 (q + 1) + FB.gen q 1 (q + 2) = q := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hI1 : Icc 1 q = insert 1 (insert 2 (Icc 3 q)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hI2 : Icc 2 q = insert 2 (Icc 3 q) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hI3 : (Icc 1 q).erase 2 = insert 1 (Icc 3 q) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
  have n2 : 2 ∉ Icc 3 q := by simp
  have n1 : 1 ∉ insert 2 (Icc 3 q) := by simp
  have n1' : 1 ∉ Icc 3 q := by simp
  have hs1 : ∀ F : ℕ → ℝ, ∑ k ∈ Icc 1 q, F k = F 1 + F 2 + ∑ k ∈ Icc 3 q, F k := by
    intro F; rw [hI1, Finset.sum_insert n1, Finset.sum_insert n2]; ring
  have hs2 : ∀ F : ℕ → ℝ, ∑ k ∈ Icc 2 q, F k = F 2 + ∑ k ∈ Icc 3 q, F k := by
    intro F; rw [hI2, Finset.sum_insert n2]
  have hs3 : ∀ F : ℕ → ℝ, ∑ k ∈ (Icc 1 q).erase 2, F k = F 1 + ∑ k ∈ Icc 3 q, F k := by
    intro F; rw [hI3, Finset.sum_insert n1']
  have hc : ((Icc 3 q).card : ℝ) = q - 2 := by
    rw [Nat.card_Icc, show q + 1 - 3 = q - 2 by omega, Nat.cast_sub (by omega)]; norm_num
  have tc : ∀ F : ℕ → ℝ, ∀ c : ℝ, (∀ k ∈ Icc 3 q, F k = c) → ∑ k ∈ Icc 3 q, F k = c * (q - 2) := by
    intro F c h
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, hc]; ring
  have t0 : ∑ k ∈ Icc 3 q, FB.B0 q k = 1 * (q - 2) := tc _ _ (fun k hk => by
    have := Finset.mem_Icc.mp hk
    unfold FB.B0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega)
  have t1 : ∑ k ∈ Icc 3 q, FB.B1 q k = 0 * (q - 2) := tc _ _ (fun k hk => by
    have := Finset.mem_Icc.mp hk
    unfold FB.B1; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega)
  have t2 : ∑ k ∈ Icc 3 q, FB.B2 q k = 0 * (q - 2) := tc _ _ (fun k hk => by
    have := Finset.mem_Icc.mp hk
    unfold FB.B2; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega)
  have t3 : ∑ k ∈ Icc 3 q, FB.B3 q k = 1 * (q - 2) := tc _ _ (fun k hk => by
    have := Finset.mem_Icc.mp hk
    unfold FB.B3; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega)
  have vB0_0 : FB.B0 q (0) = 1 := by
    unfold FB.B0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB0_1 : FB.B0 q (1) = 1 := by
    unfold FB.B0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB0_2 : FB.B0 q (2) = 1 := by
    unfold FB.B0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB0_3 : FB.B0 q (q + 1) = (q:ℝ)-1 := by
    unfold FB.B0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB0_4 : FB.B0 q (q + 2) = (q:ℝ)-1 := by
    unfold FB.B0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB1_0 : FB.B1 q (0) = 0 := by
    unfold FB.B1; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB1_1 : FB.B1 q (1) = (q:ℝ) := by
    unfold FB.B1; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB1_2 : FB.B1 q (2) = (q:ℝ)-1 := by
    unfold FB.B1; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB1_3 : FB.B1 q (q + 1) = (q:ℝ) := by
    unfold FB.B1; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB1_4 : FB.B1 q (q + 2) = 0 := by
    unfold FB.B1; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB2_0 : FB.B2 q (0) = (q:ℝ) := by
    unfold FB.B2; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB2_1 : FB.B2 q (1) = 0 := by
    unfold FB.B2; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB2_2 : FB.B2 q (2) = (q:ℝ)-1 := by
    unfold FB.B2; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB2_3 : FB.B2 q (q + 1) = 0 := by
    unfold FB.B2; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB2_4 : FB.B2 q (q + 2) = (q:ℝ) := by
    unfold FB.B2; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB3_0 : FB.B3 q (0) = 1 := by
    unfold FB.B3; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB3_1 : FB.B3 q (1) = 1 := by
    unfold FB.B3; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB3_2 : FB.B3 q (2) = 0 := by
    unfold FB.B3; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB3_3 : FB.B3 q (q + 1) = (q:ℝ)-1 := by
    unfold FB.B3; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have vB3_4 : FB.B3 q (q + 2) = (q:ℝ) := by
    unfold FB.B3; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; simp_all) | (push_cast; ring)
  have g0 : FB.gen q 0 = FB.B0 q := rfl
  have g1 : FB.gen q 1 = FB.B1 q := rfl
  have g2 : FB.gen q 2 = FB.B2 q := rfl
  have g3 : FB.gen q 3 = FB.B3 q := rfl
  have hj : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases hj j with rfl | rfl | rfl | rfl
    · simp only [g0, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
    · simp only [g1, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
    · simp only [g2, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
    · simp only [g3, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
  · intro j
    rcases hj j with rfl | rfl | rfl | rfl
    · simp only [g0, hs1, t0, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
    · simp only [g1, hs1, t1, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
    · simp only [g2, hs1, t2, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
    · simp only [g3, hs1, t3, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
  · intro j
    rcases hj j with rfl | rfl | rfl | rfl
    · simp only [g0, hs2, t0, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
    · simp only [g1, hs2, t1, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
    · simp only [g2, hs2, t2, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
    · simp only [g3, hs2, t3, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
  · intro j
    rcases hj j with rfl | rfl | rfl | rfl
    · simp only [g0, hs3, t0, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
    · simp only [g1, hs3, t1, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
    · simp only [g2, hs3, t2, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
    · simp only [g3, hs3, t3, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
  · intro j
    rcases hj j with rfl | rfl | rfl | rfl
    · simp only [g0, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
    · simp only [g1, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
    · simp only [g2, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
    · simp only [g3, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
      linarith
  · simp only [g1, vB0_0, vB0_1, vB0_2, vB0_3, vB0_4, vB1_0, vB1_1, vB1_2, vB1_3, vB1_4, vB2_0, vB2_1, vB2_2, vB2_3, vB2_4, vB3_0, vB3_1, vB3_2, vB3_3, vB3_4]
    linarith

end ExactGames.Skel
