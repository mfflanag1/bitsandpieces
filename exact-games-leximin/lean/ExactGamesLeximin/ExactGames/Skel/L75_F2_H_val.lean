import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L75: `F2_H_val`

Group: fam2. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.2 (l. 921–922): `v(H) = 2D(h-1)`, attained at `z` (lower bound for every row, equality at `z`).

**Proof hint.** Sums over `H = Ico m (m+h) = insert m (insert (m+1) K)`: `u`: `6D + ρ(2ρ-1)(ρ-1)`; `z`: `2ρ(ρ²-1) = 2D(h-1)`; `w^κ`: `6D + (ρ-1)ρ(2ρ-1)`; `φ`, `q^j`: `2Dh`. Each `≥ 2D(h-1)` (`nlinarith`). -/
theorem F2_H_val (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) :
    (∀ j, 2 * F2.D h * ((h : ℝ) - 1) ≤ ∑ k ∈ F2.H m h, F2.gen m h j k) ∧
      ∑ k ∈ F2.H m h, F2.z m h k = 2 * F2.D h * ((h : ℝ) - 1) := by
  have hh' : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hA : (0 : ℝ) ≤ ((h : ℝ) - 2) * ((h : ℝ) - 3) := by nlinarith
  have hB : (0 : ℝ) ≤ ((h : ℝ) - 2) * ((h : ℝ) - 4) := by nlinarith
  have hC : (0 : ℝ) ≤ (h : ℝ) - 2 := by linarith
  have hcardK : ((F2.K m h).card : ℝ) = F2.rho h := by
    have : (F2.K m h).card = h - 2 := by simp only [F2.K, Nat.card_Ico]; omega
    rw [this, Nat.cast_sub (by omega)]; unfold F2.rho; norm_num
  have hKmem : ∀ k ∈ F2.K m h, m + 2 ≤ k ∧ k < m + h := by
    intro k hk; simp only [F2.K, Finset.mem_Ico] at hk; exact hk
  have hnK1 : m + 1 ∉ F2.K m h := by simp only [F2.K, Finset.mem_Ico]; omega
  have hnK0 : m ∉ F2.K m h := by simp only [F2.K, Finset.mem_Ico]; omega
  have hnQ1 : m + 1 ∉ F2.Q m := by simp only [F2.Q, Finset.mem_Ico]; omega
  have hnQ0 : m ∉ F2.Q m := by simp only [F2.Q, Finset.mem_Ico]; omega
  have hnP1 : m + 1 ∉ F2.P m := by simp only [F2.P, Finset.mem_range]; omega
  have hnP0 : m ∉ F2.P m := by simp only [F2.P, Finset.mem_range]; omega
  have hH1 : m + 1 ∈ F2.H m h := by simp only [F2.H, Finset.mem_Ico]; omega
  have hH0 : m ∈ F2.H m h := by simp only [F2.H, Finset.mem_Ico]; omega
  have f1 : m + 1 ≠ 0 := by omega
  have f1' : m + 1 ≠ 1 := by omega
  have f0 : m ≠ 0 := by omega
  have f0' : m ≠ 1 := by omega
  -- values on K
  have hu_K : ∀ k ∈ F2.K m h, F2.u m h k = (2 * F2.rho h - 1) * (F2.rho h - 1) := by
    intro k hk
    obtain ⟨h1, h2⟩ := hKmem k hk
    have e1 : k ≠ 1 := by omega
    have e2 : k ∉ F2.Q m := by simp only [F2.Q, Finset.mem_Ico]; omega
    have e3 : ¬ (k = m ∨ k = m + 1) := by omega
    simp [F2.u, e1, e2, e3, hk]
  have hz_K : ∀ k ∈ F2.K m h, F2.z m h k = 2 * (F2.rho h ^ 2 - 1) := by
    intro k hk
    obtain ⟨h1, h2⟩ := hKmem k hk
    have e0 : k ≠ 0 := by omega
    have e2 : k ∉ F2.Q m := by simp only [F2.Q, Finset.mem_Ico]; omega
    simp [F2.z, e0, e2, hk]
  have hphi_K : ∀ k ∈ F2.K m h, F2.phi m h k = 2 * F2.D h := by
    intro k hk
    obtain ⟨h1, h2⟩ := hKmem k hk
    have e1 : k ∉ F2.P m := by simp only [F2.P, Finset.mem_range]; omega
    have e2 : k ∈ F2.H m h := by simp only [F2.H, Finset.mem_Ico]; omega
    simp [F2.phi, e1, e2]
  have hq_K : ∀ j ∈ F2.Q m, ∀ k ∈ F2.K m h, F2.q m h j k = 2 * F2.D h := by
    intro j hj k hk
    obtain ⟨h1, h2⟩ := hKmem k hk
    have hjm : j < m := by simp only [F2.Q, Finset.mem_Ico] at hj; omega
    have e0 : k ≠ 0 := by omega
    have ej : k ≠ j := by omega
    have := hphi_K k hk
    simp only [F2.q, if_neg e0, if_neg ej, this]; ring
  have hw_K : ∀ κ k, k ∈ F2.K m h → F2.w m h κ k =
      (if k = κ then 0 else F2.rho h * (2 * F2.rho h - 1)) := by
    intro κ k hk
    obtain ⟨h1, h2⟩ := hKmem k hk
    have e0 : k ≠ 0 := by omega
    have e2 : k ∉ F2.Q m := by simp only [F2.Q, Finset.mem_Ico]; omega
    have e3 : ¬ (k = m ∨ k = m + 1) := by omega
    by_cases hkκ : k = κ
    · subst hkκ
      simp [F2.w, e0, e2, e3]
    · simp [F2.w, e0, e2, e3, hkκ, hk]
  -- sums over K
  have hsum_const : ∀ c : ℝ, ∑ _k ∈ F2.K m h, c = F2.rho h * c := by
    intro c; rw [Finset.sum_const, nsmul_eq_mul, hcardK]
  have sK_u : ∑ k ∈ F2.K m h, F2.u m h k = F2.rho h * ((2 * F2.rho h - 1) * (F2.rho h - 1)) := by
    rw [Finset.sum_congr rfl hu_K, hsum_const]
  have sK_z : ∑ k ∈ F2.K m h, F2.z m h k = F2.rho h * (2 * (F2.rho h ^ 2 - 1)) := by
    rw [Finset.sum_congr rfl hz_K, hsum_const]
  have sK_phi : ∑ k ∈ F2.K m h, F2.phi m h k = F2.rho h * (2 * F2.D h) := by
    rw [Finset.sum_congr rfl hphi_K, hsum_const]
  have sK_q : ∀ j ∈ F2.Q m, ∑ k ∈ F2.K m h, F2.q m h j k = F2.rho h * (2 * F2.D h) := by
    intro j hj
    rw [Finset.sum_congr rfl (hq_K j hj), hsum_const]
  have sK_w : ∀ κ ∈ F2.K m h, ∑ k ∈ F2.K m h, F2.w m h κ k =
      (F2.rho h - 1) * (F2.rho h * (2 * F2.rho h - 1)) := by
    intro κ hκ
    have step : ∀ k ∈ F2.K m h, F2.w m h κ k =
        F2.rho h * (2 * F2.rho h - 1) - (if k = κ then F2.rho h * (2 * F2.rho h - 1) else 0) := by
      intro k hk
      rw [hw_K κ k hk]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl step, Finset.sum_sub_distrib, hsum_const]
    simp only [Finset.sum_ite_eq', if_pos hκ]
    ring
  -- values at m+1 and m
  have hu1 : F2.u m h (m + 1) = 3 * F2.D h := by simp [F2.u, f1', f0, f0', hnQ1, hnK1] <;> ring
  have hu0 : F2.u m h m = 3 * F2.D h := by simp [F2.u, f0', f0, f1, hnQ0, hnK0] <;> ring
  have hz1 : F2.z m h (m + 1) = 0 := by simp [F2.z, f1, f0, hnQ1, hnK1]
  have hz0 : F2.z m h m = 0 := by simp [F2.z, f0, f1, hnQ0, hnK0]
  have hw1 : ∀ κ, F2.w m h κ (m + 1) = 3 * F2.D h := by
    intro κ
    simp [F2.w, f1, f0, f1', hnQ1, hnK1, Finset.mem_erase] <;> ring
  have hw0 : ∀ κ, F2.w m h κ m = 3 * F2.D h := by
    intro κ
    simp [F2.w, f0, f1, f0', hnQ0, hnK0, Finset.mem_erase] <;> ring
  have hphi1 : F2.phi m h (m + 1) = 2 * F2.D h := by simp [F2.phi, hnP1, hH1, f0] <;> ring
  have hphi0 : F2.phi m h m = 2 * F2.D h := by simp [F2.phi, hnP0, hH0, f0] <;> ring
  have hq1 : ∀ j ∈ F2.Q m, F2.q m h j (m + 1) = 2 * F2.D h := by
    intro j hj
    have hjm : j < m := by simp only [F2.Q, Finset.mem_Ico] at hj; omega
    have ej : m + 1 ≠ j := by omega
    simp only [F2.q, if_neg f1, if_neg ej, hphi1]; ring
  have hq0 : ∀ j ∈ F2.Q m, F2.q m h j m = 2 * F2.D h := by
    intro j hj
    have hjm : j < m := by simp only [F2.Q, Finset.mem_Ico] at hj; omega
    have ej : m ≠ j := by omega
    simp only [F2.q, if_neg f0, if_neg ej, hphi0]; ring
  have hH : F2.H m h = insert m (insert (m + 1) (F2.K m h)) := by
    ext k; simp only [F2.H, F2.K, Finset.mem_Ico, Finset.mem_insert]; omega
  have hmnot : m ∉ insert (m + 1) (F2.K m h) := by
    simp only [Finset.mem_insert]
    intro hx; rcases hx with hx | hx
    · omega
    · exact hnK0 hx
  rw [hH]
  constructor
  · intro j
    rw [Finset.sum_insert hmnot, Finset.sum_insert hnK1]
    rcases j with a | j
    · fin_cases a
      · show 2 * F2.D h * ((h : ℝ) - 1) ≤ F2.u m h m + (F2.u m h (m + 1) + ∑ k ∈ F2.K m h, F2.u m h k)
        rw [hu0, hu1, sK_u]
        unfold F2.D F2.rho
        nlinarith [hA, hB, hC, mul_nonneg hA hC, mul_nonneg hB hC]
      · show 2 * F2.D h * ((h : ℝ) - 1) ≤ F2.z m h m + (F2.z m h (m + 1) + ∑ k ∈ F2.K m h, F2.z m h k)
        rw [hz0, hz1, sK_z]
        unfold F2.D F2.rho
        nlinarith [hA, hB, hC, mul_nonneg hA hC, mul_nonneg hB hC]
      · show 2 * F2.D h * ((h : ℝ) - 1) ≤ F2.phi m h m + (F2.phi m h (m + 1) + ∑ k ∈ F2.K m h, F2.phi m h k)
        rw [hphi0, hphi1, sK_phi]
        unfold F2.D F2.rho
        nlinarith [hA, hB, hC, mul_nonneg hA hC, mul_nonneg hB hC]
    · by_cases hK : j.val ∈ F2.K m h
      · simp only [F2.gen, hK, if_true]
        rw [hw0 j.val, hw1 j.val, sK_w j.val hK]
        unfold F2.D F2.rho
        nlinarith [hA, hB, hC, mul_nonneg hA hC, mul_nonneg hB hC]
      · by_cases hQ : j.val ∈ F2.Q m
        · simp only [F2.gen, hK, hQ, if_true, if_false]
          rw [hq0 j.val hQ, hq1 j.val hQ, sK_q j.val hQ]
          unfold F2.D F2.rho
          nlinarith [hA, hB, hC, mul_nonneg hA hC, mul_nonneg hB hC]
        · simp only [F2.gen, hK, hQ, if_false]
          rw [hphi0, hphi1, sK_phi]
          unfold F2.D F2.rho
          nlinarith [hA, hB, hC, mul_nonneg hA hC, mul_nonneg hB hC]
  · rw [Finset.sum_insert hmnot, Finset.sum_insert hnK1, hz0, hz1, sK_z]
    unfold F2.D F2.rho
    nlinarith [hA, hB, hC, mul_nonneg hA hC, mul_nonneg hB hC]

end ExactGames.Skel
