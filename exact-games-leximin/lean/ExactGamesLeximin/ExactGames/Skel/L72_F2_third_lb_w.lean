import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L72: `F2_third_lb_w`

Group: fam2. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.2 (l. 920, 922–925): the rows `w^{κ'}` on `{p₁, a, b} ∪ (K ∖ {κ})`: `≥ D(2h-1)` (larger by `3D` if `κ' = κ`, by `ρ(ρ-2)` otherwise).

**Proof hint.** Sum over `third m h κ = insert 0 (insert m (insert (m+1) (K.erase κ)))` (`Finset.sum_insert`, all distinct): `D + 3D + 3D + ρ(2ρ-1)·|(K.erase κ).erase κ'|`; the last set has `ρ - 1` elements if `κ' = κ` and `ρ - 2` otherwise (`Finset.card_erase_of_mem`). With `D = ρ(ρ-1)`, `h = ρ + 2`: `nlinarith`. -/
theorem F2_third_lb_w (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) :
    ∀ κ ∈ F2.K m h, ∀ κ' ∈ F2.K m h,
      F2.D h * (2 * (h : ℝ) - 1) ≤ ∑ k ∈ F2.third m h κ, F2.w m h κ' k := by
  have hh' : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hcardK : ((F2.K m h).card : ℝ) = F2.rho h := by
    have : (F2.K m h).card = h - 2 := by simp only [F2.K, Nat.card_Ico]; omega
    rw [this, Nat.cast_sub (by omega)]; unfold F2.rho; norm_num
  have hnK1 : m + 1 ∉ F2.K m h := by simp only [F2.K, Finset.mem_Ico]; omega
  have hnK0 : m ∉ F2.K m h := by simp only [F2.K, Finset.mem_Ico]; omega
  have hnK00 : 0 ∉ F2.K m h := by simp only [F2.K, Finset.mem_Ico]; omega
  have hnQ0 : (0 : ℕ) ∉ F2.Q m := by simp only [F2.Q, Finset.mem_Ico]; omega
  have hnQm : m ∉ F2.Q m := by simp only [F2.Q, Finset.mem_Ico]; omega
  have hnQm1 : m + 1 ∉ F2.Q m := by simp only [F2.Q, Finset.mem_Ico]; omega
  have hKmem : ∀ k ∈ F2.K m h, m + 2 ≤ k ∧ k < m + h := by
    intro k hk; simp only [F2.K, Finset.mem_Ico] at hk; exact hk
  have f1 : m + 1 ≠ 0 := by omega
  have f1' : m + 1 ≠ 1 := by omega
  have f0 : m ≠ 0 := by omega
  have f0' : m ≠ 1 := by omega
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
  have hw0 : ∀ κ, F2.w m h κ 0 = F2.D h := by
    intro κ
    simp [F2.w, hnQ0, hnK00, f0.symm]
  have hwm : ∀ κ, F2.w m h κ m = 3 * F2.D h := by
    intro κ
    simp [F2.w, f0, hnK0, hnQm, Finset.mem_erase] <;> ring
  have hwm1 : ∀ κ, F2.w m h κ (m + 1) = 3 * F2.D h := by
    intro κ
    simp [F2.w, f1, hnK1, hnQm1, Finset.mem_erase] <;> ring
  have hc : ∀ κ ∈ F2.K m h, ((F2.K m h).erase κ).card = h - 3 := by
    intro κ hκ
    rw [Finset.card_erase_of_mem hκ]
    simp only [F2.K, Nat.card_Ico]; omega
  have hcR : ∀ κ ∈ F2.K m h, (((F2.K m h).erase κ).card : ℝ) = F2.rho h - 1 := by
    intro κ hκ
    rw [hc κ hκ, Nat.cast_sub (by omega)]
    unfold F2.rho; push_cast; ring
  intro κ hκ κ' hκ'
  have step : ∀ k ∈ F2.K m h, F2.w m h κ' k =
      F2.rho h * (2 * F2.rho h - 1) - (if k = κ' then F2.rho h * (2 * F2.rho h - 1) else 0) := by
    intro k hk
    rw [hw_K κ' k hk]
    split_ifs <;> ring
  have hS_sum : ∑ k ∈ (F2.K m h).erase κ, F2.w m h κ' k =
      (F2.rho h - 1) * (F2.rho h * (2 * F2.rho h - 1)) -
        (if κ' ∈ (F2.K m h).erase κ then F2.rho h * (2 * F2.rho h - 1) else 0) := by
    rw [Finset.sum_congr rfl (fun k hk => step k (Finset.mem_of_mem_erase hk)),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcR κ hκ,
      Finset.sum_ite_eq']
  have h0 : (0 : ℕ) ∉ insert m (insert (m + 1) ((F2.K m h).erase κ)) := by
    simp only [Finset.mem_insert, Finset.mem_erase, hnK00, and_false, or_false]; omega
  have hm' : m ∉ insert (m + 1) ((F2.K m h).erase κ) := by
    simp only [Finset.mem_insert, Finset.mem_erase]
    intro hx; rcases hx with hx | hx
    · omega
    · exact hnK0 hx.2
  have hm1' : m + 1 ∉ (F2.K m h).erase κ := fun hx => hnK1 (Finset.mem_of_mem_erase hx)
  unfold F2.third
  rw [Finset.sum_insert h0, Finset.sum_insert hm', Finset.sum_insert hm1', hw0, hwm, hwm1, hS_sum]
  unfold F2.D F2.rho at *
  split_ifs with hmem
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (h:ℝ) - 2) (by linarith : (0:ℝ) ≤ (h:ℝ) - 4)]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (h:ℝ) - 2) (by linarith : (0:ℝ) ≤ (h:ℝ) - 4)]

end ExactGames.Skel
