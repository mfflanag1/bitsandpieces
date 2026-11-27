import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L101: `FA_rows`

Group: famA. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 7.5 (l. 1178–1187): every row has `A(P) + A_f = p + 2` and `A(Q) + A_g = q + 2`, `A_{y₁} + A_{x_i} ≤ 2`, and `A_f ≤ A_g` (equality in `A₀`); `A₂` vanishes on `{f, g}`.

**Proof hint.** Row by row (`rcases j`, `fin_cases`, `split_ifs`): block sums as in `FA_total` over `range p` and `Ico p (p+q)`. `A_{y₁} = 0` except in `A₀` (`1`), and `A_{x_i} ≤ 2`. -/
private lemma fa_pi_sum (p : ℕ) (hp : 2 ≤ p) : ∑ k ∈ range p, FA.pi p k = (p : ℝ) + 2 := by
  unfold FA.pi
  rw [Finset.sum_add_distrib]
  have h1 : ∑ k ∈ range p, (if k < 2 then (2 : ℝ) else 0) = 4 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have : (range p).filter (fun k => k < 2) = {0, 1} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [this]; norm_num
  have h2 : ∑ k ∈ range p, (if 2 ≤ k ∧ k < p then (1 : ℝ) else 0) = (p : ℝ) - 2 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have : (range p).filter (fun k => 2 ≤ k ∧ k < p) = Ico 2 p := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [this, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]
    norm_num
  rw [h1, h2]; ring

private lemma fa_int_sum (a b lo hi : ℕ) (h1 : a ≤ lo + 1) (h2 : hi ≤ b) (h3 : lo + 1 ≤ hi) :
    ∑ k ∈ Ico a b, (if lo < k ∧ k < hi then (1 : ℝ) else 0) = (hi : ℝ) - lo - 1 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have : (Ico a b).filter (fun k => lo < k ∧ k < hi) = Ioo lo hi := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioo]; omega
  rw [this, Nat.card_Ioo, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

private lemma fa_pt_sum (a b c : ℕ) (hc : c ∈ Ico a b) (v : ℝ) :
    ∑ k ∈ Ico a b, (if k = c then v else 0) = v := by
  rw [Finset.sum_ite_eq']; simp [hc]

private lemma fa_A3_sum (p q i : ℕ) (hp : 2 ≤ p) (hi : i < p) :
    ∑ k ∈ range p, FA.A3 p q i k = (p : ℝ) := by
  have hoth : FA.oth i ≠ i := by unfold FA.oth; split_ifs <;> omega
  have hothp : FA.oth i < p := by unfold FA.oth; split_ifs <;> omega
  have pw : ∀ k ∈ Ico 0 p, FA.A3 p q i k = 1 - (if k = i then (1 : ℝ) else 0) +
      (if k = FA.oth i then (1 : ℝ) else 0) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    unfold FA.A3 FA.sig
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  rw [Finset.range_eq_Ico, Finset.sum_congr rfl pw]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
    fa_pt_sum 0 p i (Finset.mem_Ico.mpr ⟨by omega, hi⟩) 1,
    fa_pt_sum 0 p (FA.oth i) (Finset.mem_Ico.mpr ⟨by omega, hothp⟩) 1]
  simp

theorem FA_rows (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (∀ j, ∑ k ∈ range p, FA.gen p q j k + FA.gen p q j (p + q) = p + 2) ∧
    (∀ j, ∑ k ∈ Ico p (p + q), FA.gen p q j k + FA.gen p q j (p + q + 1) = q + 2) ∧
    (∀ j, ∀ i < p, FA.gen p q j p + FA.gen p q j i ≤ 2) ∧
    (∀ j, FA.gen p q j (p + q) ≤ FA.gen p q j (p + q + 1)) ∧
    FA.gen p q (.inl 2) (p + q) + FA.gen p q (.inl 2) (p + q + 1) = 0 := by
  -- generator routing
  have g3 : ∀ j : Fin (p + q + 2), j.val < p → ∀ k, FA.gen p q (Sum.inr j) k = FA.A3 p q j.val k := by
    intro j hj k; simp only [FA.gen]; rw [if_pos hj]
  have g4 : ∀ j : Fin (p + q + 2), ¬ j.val < p → p + 1 ≤ j.val → j.val < p + q →
      ∀ k, FA.gen p q (Sum.inr j) k = FA.A4 p q j.val k := by
    intro j hj hj1 hj2 k; simp only [FA.gen]; rw [if_neg hj, if_pos ⟨hj1, hj2⟩]
  have g0 : ∀ j : Fin (p + q + 2), ¬ j.val < p → ¬ (p + 1 ≤ j.val ∧ j.val < p + q) →
      ∀ k, FA.gen p q (Sum.inr j) k = FA.A0 p q k := by
    intro j hj hj' k; simp only [FA.gen]; rw [if_neg hj, if_neg hj']
  -- values at the block points
  have vA0p : FA.A0 p q p = 1 := by unfold FA.A0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA0a : FA.A0 p q (p + q) = 2 := by unfold FA.A0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA0b : FA.A0 p q (p + q + 1) = 2 := by unfold FA.A0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA0lt : ∀ k, k < p + q → FA.A0 p q k = 1 := by
    intro k hk; unfold FA.A0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA1p : FA.A1 p q p = 0 := by unfold FA.A1 FA.pi FA.sig; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA1a : FA.A1 p q (p + q) = 0 := by unfold FA.A1 FA.pi FA.sig; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA1b : FA.A1 p q (p + q + 1) = 2 := by unfold FA.A1 FA.pi FA.sig; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA2p : FA.A2 p q p = 0 := by unfold FA.A2 FA.pi FA.sig'; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA2a : FA.A2 p q (p + q) = 0 := by unfold FA.A2 FA.pi FA.sig'; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA2b : FA.A2 p q (p + q + 1) = 0 := by unfold FA.A2 FA.pi FA.sig'; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vpi : ∀ k, k < p → FA.pi p k ≤ 2 := by
    intro k hk; unfold FA.pi; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vpi0 : ∀ k, p ≤ k → FA.pi p k = 0 := by
    intro k hk; unfold FA.pi; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA1lt : ∀ k, k < p → FA.A1 p q k = FA.pi p k := by
    intro k hk; unfold FA.A1 FA.sig; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA2lt : ∀ k, k < p → FA.A2 p q k = FA.pi p k := by
    intro k hk; unfold FA.A2 FA.sig'; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA1I : ∀ k ∈ Ico p (p + q), FA.A1 p q k = FA.sig p q k := by
    intro k hk; have := Finset.mem_Ico.mp hk
    unfold FA.A1; rw [vpi0 k this.1]; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA2I : ∀ k ∈ Ico p (p + q), FA.A2 p q k = FA.sig' p q k := by
    intro k hk; have := Finset.mem_Ico.mp hk
    unfold FA.A2; rw [vpi0 k this.1]; norm_num
  have vA3p : ∀ j, FA.A3 p q j p = 0 := by
    intro j; unfold FA.A3 FA.sig; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA3a : ∀ j, FA.A3 p q j (p + q) = 2 := by
    intro j; unfold FA.A3 FA.sig; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA3b : ∀ j, FA.A3 p q j (p + q + 1) = 2 := by
    intro j; unfold FA.A3 FA.sig; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA3lt : ∀ j k, k < p → FA.A3 p q j k ≤ 2 := by
    intro j k hk; unfold FA.A3 FA.sig; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA3I : ∀ j k, k ∈ Ico p (p + q) → FA.A3 p q j k = FA.sig p q k := by
    intro j k hk; have := Finset.mem_Ico.mp hk
    unfold FA.A3; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA4p : ∀ j, FA.A4 p q j p = 0 := by
    intro j; unfold FA.A4 FA.pi; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA4a : ∀ j, FA.A4 p q j (p + q) = 0 := by
    intro j; unfold FA.A4 FA.pi; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA4b : ∀ j, FA.A4 p q j (p + q + 1) = 4 := by
    intro j; unfold FA.A4 FA.pi; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA4lt : ∀ j k, k < p → FA.A4 p q j k = FA.pi p k := by
    intro j k hk; unfold FA.A4; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vA4I : ∀ j, p + 1 ≤ j → j < p + q → ∀ k ∈ Ico p (p + q),
      FA.A4 p q j k = (if p < k ∧ k < p + q then (1 : ℝ) else 0) - (if k = j then 1 else 0) := by
    intro j hj1 hj2 k hk; have := Finset.mem_Ico.mp hk
    unfold FA.A4; rw [vpi0 k this.1]; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have vsig : ∀ k ∈ Ico p (p + q), FA.sig p q k = (if k = p + 1 then (2 : ℝ) else 0) +
      (if p + 1 < k ∧ k < p + q then 1 else 0) := fun k _ => rfl
  have vsig' : ∀ k ∈ Ico p (p + q), FA.sig' p q k = (if k = p + 1 then (4 : ℝ) else 0) +
      (if p + 1 < k ∧ k < p + q then 1 else 0) := fun k _ => rfl
  have sumsig : ∑ k ∈ Ico p (p + q), FA.sig p q k = (q : ℝ) := by
    rw [Finset.sum_congr rfl vsig, Finset.sum_add_distrib,
      fa_pt_sum p (p + q) (p + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) 2,
      fa_int_sum p (p + q) (p + 1) (p + q) (by omega) (by omega) (by omega)]
    push_cast; ring
  have sumsig' : ∑ k ∈ Ico p (p + q), FA.sig' p q k = (q : ℝ) + 2 := by
    rw [Finset.sum_congr rfl vsig', Finset.sum_add_distrib,
      fa_pt_sum p (p + q) (p + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) 4,
      fa_int_sum p (p + q) (p + 1) (p + q) (by omega) (by omega) (by omega)]
    push_cast; ring
  have sumA0I : ∑ k ∈ Ico p (p + q), FA.A0 p q k = (q : ℝ) := by
    rw [Finset.sum_congr rfl (fun k hk => vA0lt k (Finset.mem_Ico.mp hk).2), Finset.sum_const,
      Nat.card_Ico]
    simp
  have sumA4I : ∀ j, p + 1 ≤ j → j < p + q → ∑ k ∈ Ico p (p + q), FA.A4 p q j k = (q : ℝ) - 2 := by
    intro j hj1 hj2
    rw [Finset.sum_congr rfl (vA4I j hj1 hj2), Finset.sum_sub_distrib,
      fa_int_sum p (p + q) p (p + q) (by omega) (by omega) (by omega),
      fa_pt_sum p (p + q) j (Finset.mem_Ico.mpr ⟨by omega, hj2⟩) 1]
    push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- row sums over the x-block
    intro j
    rcases j with i | j
    · fin_cases i
      · show ∑ k ∈ range p, FA.A0 p q k + FA.A0 p q (p + q) = (p : ℝ) + 2
        rw [Finset.sum_congr rfl (fun k hk => vA0lt k (by have := Finset.mem_range.mp hk; omega)),
          Finset.sum_const, Finset.card_range, vA0a, nsmul_eq_mul, mul_one] <;> ring
      · show ∑ k ∈ range p, FA.A1 p q k + FA.A1 p q (p + q) = (p : ℝ) + 2
        rw [Finset.sum_congr rfl (fun k hk => vA1lt k (Finset.mem_range.mp hk)), fa_pi_sum p hp,
          vA1a] <;> ring
      · show ∑ k ∈ range p, FA.A2 p q k + FA.A2 p q (p + q) = (p : ℝ) + 2
        rw [Finset.sum_congr rfl (fun k hk => vA2lt k (Finset.mem_range.mp hk)), fa_pi_sum p hp,
          vA2a] <;> ring
    · by_cases hj3 : j.val < p
      · simp only [g3 j hj3]
        rw [fa_A3_sum p q j.val hp hj3, vA3a] <;> ring
      · by_cases hj4 : p + 1 ≤ j.val ∧ j.val < p + q
        · simp only [g4 j hj3 hj4.1 hj4.2]
          rw [Finset.sum_congr rfl (fun k hk => vA4lt j.val k (Finset.mem_range.mp hk)),
            fa_pi_sum p hp, vA4a] <;> ring
        · simp only [g0 j hj3 hj4]
          rw [Finset.sum_congr rfl (fun k hk => vA0lt k (by have := Finset.mem_range.mp hk; omega)),
            Finset.sum_const, Finset.card_range, vA0a, nsmul_eq_mul, mul_one] <;> ring
  · -- row sums over the y-block
    intro j
    rcases j with i | j
    · fin_cases i
      · show ∑ k ∈ Ico p (p + q), FA.A0 p q k + FA.A0 p q (p + q + 1) = (q : ℝ) + 2
        rw [sumA0I, vA0b] <;> ring
      · show ∑ k ∈ Ico p (p + q), FA.A1 p q k + FA.A1 p q (p + q + 1) = (q : ℝ) + 2
        rw [Finset.sum_congr rfl vA1I, sumsig, vA1b] <;> ring
      · show ∑ k ∈ Ico p (p + q), FA.A2 p q k + FA.A2 p q (p + q + 1) = (q : ℝ) + 2
        rw [Finset.sum_congr rfl vA2I, sumsig', vA2b] <;> ring
    · by_cases hj3 : j.val < p
      · simp only [g3 j hj3]
        rw [Finset.sum_congr rfl (fun k hk => vA3I j.val k hk), sumsig, vA3b] <;> ring
      · by_cases hj4 : p + 1 ≤ j.val ∧ j.val < p + q
        · simp only [g4 j hj3 hj4.1 hj4.2]
          rw [sumA4I j.val hj4.1 hj4.2, vA4b] <;> ring
        · simp only [g0 j hj3 hj4]
          rw [sumA0I, vA0b] <;> ring
  · -- entries below the p-th coordinate
    intro j i hi
    rcases j with a | j
    · fin_cases a
      · show FA.A0 p q p + FA.A0 p q i ≤ 2
        rw [vA0p, vA0lt i (by omega)] <;> norm_num
      · show FA.A1 p q p + FA.A1 p q i ≤ 2
        rw [vA1p, vA1lt i hi] <;> linarith [vpi i hi]
      · show FA.A2 p q p + FA.A2 p q i ≤ 2
        rw [vA2p, vA2lt i hi] <;> linarith [vpi i hi]
    · by_cases hj3 : j.val < p
      · simp only [g3 j hj3]
        rw [vA3p j] <;> linarith [vA3lt j.val i hi]
      · by_cases hj4 : p + 1 ≤ j.val ∧ j.val < p + q
        · simp only [g4 j hj3 hj4.1 hj4.2]
          rw [vA4p j, vA4lt j.val i hi] <;> linarith [vpi i hi]
        · simp only [g0 j hj3 hj4]
          rw [vA0p, vA0lt i (by omega)] <;> norm_num
  · -- the last two coordinates
    intro j
    rcases j with a | j
    · fin_cases a
      · show FA.A0 p q (p + q) ≤ FA.A0 p q (p + q + 1)
        rw [vA0a, vA0b] <;> norm_num
      · show FA.A1 p q (p + q) ≤ FA.A1 p q (p + q + 1)
        rw [vA1a, vA1b] <;> norm_num
      · show FA.A2 p q (p + q) ≤ FA.A2 p q (p + q + 1)
        rw [vA2a, vA2b] <;> norm_num
    · by_cases hj3 : j.val < p
      · simp only [g3 j hj3]
        rw [vA3a j, vA3b j] <;> norm_num
      · by_cases hj4 : p + 1 ≤ j.val ∧ j.val < p + q
        · simp only [g4 j hj3 hj4.1 hj4.2]
          rw [vA4a j, vA4b j] <;> norm_num
        · simp only [g0 j hj3 hj4]
          rw [vA0a, vA0b] <;> norm_num
  · show FA.A2 p q (p + q) + FA.A2 p q (p + q + 1) = 0
    rw [vA2a, vA2b] <;> norm_num

end ExactGames.Skel
