import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L73: `F2_third_lb_rest`

Group: fam2. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.2 (l. 920, 922–925): rows `u, z, φ, q^j` on `{p₁, a, b} ∪ (K ∖ {κ})`: `φ` gives exactly `D(2h-1)`, `u` is larger by `ρ - 1`, `z` by `(ρ-1)(ρ-2)`, `q^j` by `D`.

**Proof hint.** As `F2_third_lb_w`: `Finset.sum_insert`; on `K.erase κ` the rows are constant (`(2ρ-1)(ρ-1)`, `2(ρ²-1)`, `2D`, `2D`) with `ρ - 1` terms; `q^j` gets `+D` at `p₁ = 0` and nothing at `j ∈ Q` (not in the set). `nlinarith [ρ ≥ 2]`. -/
theorem F2_third_lb_rest (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) :
    ∀ κ ∈ F2.K m h,
      F2.D h * (2 * (h : ℝ) - 1) ≤ ∑ k ∈ F2.third m h κ, F2.u m h k ∧
      F2.D h * (2 * (h : ℝ) - 1) ≤ ∑ k ∈ F2.third m h κ, F2.z m h k ∧
      F2.D h * (2 * (h : ℝ) - 1) ≤ ∑ k ∈ F2.third m h κ, F2.phi m h k ∧
      ∀ j ∈ F2.Q m, F2.D h * (2 * (h : ℝ) - 1) ≤ ∑ k ∈ F2.third m h κ, F2.q m h j k := by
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
  have hnP1 : m + 1 ∉ F2.P m := by simp only [F2.P, Finset.mem_range]; omega
  have hnP0 : m ∉ F2.P m := by simp only [F2.P, Finset.mem_range]; omega
  have hH1 : m + 1 ∈ F2.H m h := by simp only [F2.H, Finset.mem_Ico]; omega
  have hH0 : m ∈ F2.H m h := by simp only [F2.H, Finset.mem_Ico]; omega
  have hP0 : (0 : ℕ) ∈ F2.P m := by simp only [F2.P, Finset.mem_range]; omega
  have hnH0 : (0 : ℕ) ∉ F2.H m h := by simp only [F2.H, Finset.mem_Ico]; omega
  have hKmem : ∀ k ∈ F2.K m h, m + 2 ≤ k ∧ k < m + h := by
    intro k hk; simp only [F2.K, Finset.mem_Ico] at hk; exact hk
  have f1 : m + 1 ≠ 0 := by omega
  have f1' : m + 1 ≠ 1 := by omega
  have f0 : m ≠ 0 := by omega
  have f0' : m ≠ 1 := by omega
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
  have hcR : ∀ κ ∈ F2.K m h, (((F2.K m h).erase κ).card : ℝ) = F2.rho h - 1 := by
    intro κ hκ
    rw [Finset.card_erase_of_mem hκ, Nat.cast_sub (Finset.card_pos.mpr ⟨κ, hκ⟩), hcardK]
    norm_num
  -- values at 0, m, m+1
  have hu0 : F2.u m h 0 = 0 := by simp [F2.u, hnQ0, hnK00, f0.symm, f1.symm]
  have hum : F2.u m h m = 3 * F2.D h := by simp [F2.u, f0', f0, hnQm, hnK0] <;> ring
  have hum1 : F2.u m h (m + 1) = 3 * F2.D h := by simp [F2.u, f1', f0, f1, hnQm1, hnK1] <;> ring
  have hz0 : F2.z m h 0 = 4 * F2.D h := by simp [F2.z, hnQ0, hnK00, f0.symm] <;> ring
  have hzm : F2.z m h m = 0 := by simp [F2.z, f0, hnQm, hnK0]
  have hzm1 : F2.z m h (m + 1) = 0 := by simp [F2.z, f1, hnQm1, hnK1]
  have hphi0 : F2.phi m h 0 = F2.D h := by simp [F2.phi, hP0, hnH0, f0.symm] <;> ring
  have hphim : F2.phi m h m = 2 * F2.D h := by simp [F2.phi, hnP0, hH0, f0] <;> ring
  have hphim1 : F2.phi m h (m + 1) = 2 * F2.D h := by simp [F2.phi, hnP1, hH1, f0] <;> ring
  have hq0 : ∀ j ∈ F2.Q m, F2.q m h j 0 = 2 * F2.D h := by
    intro j hj
    have hjm : j ≠ 0 := by simp only [F2.Q, Finset.mem_Ico] at hj; omega
    simp [F2.q, hphi0, hjm, hjm.symm] <;> ring
  have hqm : ∀ j ∈ F2.Q m, F2.q m h j m = 2 * F2.D h := by
    intro j hj
    have hjm : j < m := by simp only [F2.Q, Finset.mem_Ico] at hj; omega
    have e0 : m ≠ 0 := f0
    have ej : m ≠ j := by omega
    simp only [F2.q, if_neg e0, if_neg ej, hphim]; ring
  have hqm1 : ∀ j ∈ F2.Q m, F2.q m h j (m + 1) = 2 * F2.D h := by
    intro j hj
    have hjm : j < m := by simp only [F2.Q, Finset.mem_Ico] at hj; omega
    have ej : m + 1 ≠ j := by omega
    simp only [F2.q, if_neg f1, if_neg ej, hphim1]; ring
  intro κ hκ
  have h0 : (0 : ℕ) ∉ insert m (insert (m + 1) ((F2.K m h).erase κ)) := by
    simp only [Finset.mem_insert, Finset.mem_erase, hnK00, and_false, or_false]; omega
  have hm' : m ∉ insert (m + 1) ((F2.K m h).erase κ) := by
    simp only [Finset.mem_insert, Finset.mem_erase]
    intro hx; rcases hx with hx | hx
    · omega
    · exact hnK0 hx.2
  have hm1' : m + 1 ∉ (F2.K m h).erase κ := fun hx => hnK1 (Finset.mem_of_mem_erase hx)
  have hsplit : ∀ f : ℕ → ℝ, ∑ k ∈ F2.third m h κ, f k =
      f 0 + (f m + (f (m + 1) + ∑ k ∈ (F2.K m h).erase κ, f k)) := by
    intro f
    unfold F2.third
    rw [Finset.sum_insert h0, Finset.sum_insert hm', Finset.sum_insert hm1']
  have hSmem : ∀ f : ℕ → ℝ, ∀ c : ℝ, (∀ k ∈ F2.K m h, f k = c) →
      ∑ k ∈ (F2.K m h).erase κ, f k = (F2.rho h - 1) * c := by
    intro f c hf
    rw [Finset.sum_congr rfl (fun k hk => hf k (Finset.mem_of_mem_erase hk)),
      Finset.sum_const, nsmul_eq_mul, hcR κ hκ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsplit, hu0, hum, hum1, hSmem _ _ hu_K]
    unfold F2.D F2.rho
    nlinarith
  · rw [hsplit, hz0, hzm, hzm1, hSmem _ _ hz_K]
    unfold F2.D F2.rho
    nlinarith
  · rw [hsplit, hphi0, hphim, hphim1, hSmem _ _ hphi_K]
    unfold F2.D F2.rho
    nlinarith
  · intro j hj
    rw [hsplit, hq0 j hj, hqm j hj, hqm1 j hj, hSmem _ _ (hq_K j hj)]
    unfold F2.D F2.rho
    nlinarith

end ExactGames.Skel
