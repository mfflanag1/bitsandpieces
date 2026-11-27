import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L68: `F2_basic`

Group: fam2. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.2 (l. 913–917): nonnegative integral generators; every coordinate vanishes in one of them (`p₁` in `u`; `p₂, a, b` in `z`; `k` in `w^k`; `j` in `q^j`).

**Proof hint.** `ρ = h - 2 ≥ 2`, `D = ρ(ρ-1) ≥ 2`, `(2ρ-1)(ρ-1) ≥ 0`, `ρ² - 1 ≥ 0`, `ρ(2ρ-1) ≥ 0` (`nlinarith`). `q^j k ≥ 0`: `φ k ≥ D` when `k = j ∈ Q` (`j < m`). Zeros: for `k ∈ K` use `.inr ⟨k, _⟩` (`F2.gen`: `w m h k k = 0`), for `k ∈ Q` use `.inr ⟨k, _⟩` (`q m h k k = D + 0 - D = 0` as `k ≠ 0`). Integrality: every coefficient is a polynomial in `h` with integer coefficients (`⟨((h:ℤ)-2)*((h:ℤ)-3), by push_cast; ring⟩` etc.); `rcases j` and `split_ifs`. -/
theorem F2_basic (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) :
    (∀ j k, 0 ≤ F2.gen m h j k) ∧ (∀ k < m + h, ∃ j, F2.gen m h j k = 0) ∧
      (∀ j k, ∃ z : ℤ, F2.gen m h j k = z) := by
  have hR : (2 : ℝ) ≤ F2.rho h := by
    unfold F2.rho
    have : (4 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have hD : (0 : ℝ) ≤ F2.D h := by
    unfold F2.D
    nlinarith
  have hA : (0 : ℝ) ≤ (2 * F2.rho h - 1) * (F2.rho h - 1) := by nlinarith
  have hB : (0 : ℝ) ≤ F2.rho h * (2 * F2.rho h - 1) := by nlinarith
  have hC : (0 : ℝ) ≤ F2.rho h ^ 2 - 1 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rintro (a | j) k
    · fin_cases a <;> simp [F2.gen, F2.u, F2.z, F2.phi, F2.P, F2.Q, F2.K, F2.H,
        Finset.mem_Ico, Finset.mem_range] <;> split_ifs <;> first | (norm_num; done) | linarith | (exfalso; omega)
    · simp only [F2.gen]
      split_ifs <;> simp only [F2.w, F2.q, F2.phi, F2.P, F2.Q, F2.K, F2.H, Finset.mem_Ico,
        Finset.mem_range, Finset.mem_erase, F2.D] <;> (try split_ifs) <;> first | linarith | (exfalso; omega) | (norm_num; done)
  · intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ (2 ≤ k ∧ k < m) ∨ k = m ∨ k = m + 1 ∨ m + 2 ≤ k by omega)
      with h0 | h1 | hq | hm1 | hm2 | hK
    · exact ⟨Sum.inl 0, by simp [F2.gen, F2.u, F2.P, F2.Q, F2.K, F2.H, Finset.mem_Ico, Finset.mem_range, h0] <;> (try split_ifs) <;> (try intro hc) <;> first | (norm_num; done) | (exfalso; omega) | linarith⟩
    · exact ⟨Sum.inl 1, by simp [F2.gen, F2.z, F2.P, F2.Q, F2.K, F2.H, Finset.mem_Ico, Finset.mem_range, h1] <;> (try split_ifs) <;> (try intro hc) <;> first | (norm_num; done) | (exfalso; omega) | linarith⟩
    · refine ⟨Sum.inr ⟨k, hk⟩, ?_⟩
      have hKn : ¬ (k ∈ F2.K m h) := by simp only [F2.K, Finset.mem_Ico]; omega
      have hQy : k ∈ F2.Q m := by simp only [F2.Q, Finset.mem_Ico]; omega
      have hnH : ¬ (k ∈ F2.H m h) := by simp only [F2.H, Finset.mem_Ico]; omega
      have hP : k ∈ F2.P m := by simp only [F2.P, Finset.mem_range]; omega
      have hk0 : k ≠ 0 := by omega
      simp [F2.gen, F2.q, F2.phi, hKn, hQy, hnH, hP, hk0]
    · exact ⟨Sum.inl 1, by simp [F2.gen, F2.z, F2.P, F2.Q, F2.K, F2.H, Finset.mem_Ico, Finset.mem_range, hm1] <;> (try split_ifs) <;> (try intro hc) <;> first | (norm_num; done) | (exfalso; omega) | linarith⟩
    · exact ⟨Sum.inl 1, by simp [F2.gen, F2.z, F2.P, F2.Q, F2.K, F2.H, Finset.mem_Ico, Finset.mem_range, hm2] <;> (try split_ifs) <;> (try intro hc) <;> first | (norm_num; done) | (exfalso; omega) | linarith⟩
    · refine ⟨Sum.inr ⟨k, hk⟩, ?_⟩
      have hKy : k ∈ F2.K m h := by simp only [F2.K, Finset.mem_Ico]; omega
      have hnQ : ¬ (k ∈ F2.Q m) := by simp only [F2.Q, Finset.mem_Ico]; omega
      have hk0 : k ≠ 0 := by omega
      have hk1 : ¬ (k = m ∨ k = m + 1) := by omega
      simp [F2.gen, F2.w, hKy, hnQ, hk0, hk1]
  · rintro (a | j) k
    · fin_cases a
      · refine ⟨(if k = 1 then ((h:ℤ)-2)*((h:ℤ)-3) else 0) + (if k ∈ F2.Q m then ((h:ℤ)-2)*((h:ℤ)-3) else 0) + (if k = m ∨ k = m + 1 then 3 * (((h:ℤ)-2)*((h:ℤ)-3)) else 0) + (if k ∈ F2.K m h then (2*((h:ℤ)-2)-1)*(((h:ℤ)-2)-1) else 0), ?_⟩
        simp [F2.gen, F2.u, F2.D, F2.rho] <;> (try split_ifs) <;> push_cast <;> ring
      · refine ⟨(if k = 0 then 4 * (((h:ℤ)-2)*((h:ℤ)-3)) else 0) + (if k ∈ F2.Q m then ((h:ℤ)-2)*((h:ℤ)-3) else 0) + (if k ∈ F2.K m h then 2*(((h:ℤ)-2)^2-1) else 0), ?_⟩
        simp [F2.gen, F2.z, F2.D, F2.rho] <;> (try split_ifs) <;> push_cast <;> ring
      · refine ⟨(if k ∈ F2.P m then ((h:ℤ)-2)*((h:ℤ)-3) else 0) + (if k ∈ F2.H m h then 2*(((h:ℤ)-2)*((h:ℤ)-3)) else 0), ?_⟩
        simp [F2.gen, F2.phi, F2.D, F2.rho] <;> (try split_ifs) <;> push_cast <;> ring
    · by_cases hKj : (j : ℕ) ∈ F2.K m h
      · refine ⟨(if k = 0 then ((h:ℤ)-2)*((h:ℤ)-3) else 0) + (if k ∈ F2.Q m then ((h:ℤ)-2)*((h:ℤ)-3) else 0) + (if k = m ∨ k = m + 1 then 3 * (((h:ℤ)-2)*((h:ℤ)-3)) else 0) + (if k ∈ (F2.K m h).erase (j : ℕ) then ((h:ℤ)-2)*(2*((h:ℤ)-2)-1) else 0), ?_⟩
        simp only [F2.gen, if_pos hKj]
        simp [F2.w, F2.D, F2.rho] <;> (try split_ifs) <;> push_cast <;> ring
      · by_cases hQj : (j : ℕ) ∈ F2.Q m
        · refine ⟨(if k ∈ F2.P m then ((h:ℤ)-2)*((h:ℤ)-3) else 0) + (if k ∈ F2.H m h then 2*(((h:ℤ)-2)*((h:ℤ)-3)) else 0) + (if k = 0 then ((h:ℤ)-2)*((h:ℤ)-3) else 0) - (if k = (j : ℕ) then ((h:ℤ)-2)*((h:ℤ)-3) else 0), ?_⟩
          simp only [F2.gen, if_neg hKj, if_pos hQj]
          simp [F2.q, F2.phi, F2.D, F2.rho] <;> (try split_ifs) <;> push_cast <;> ring
        · refine ⟨(if k ∈ F2.P m then ((h:ℤ)-2)*((h:ℤ)-3) else 0) + (if k ∈ F2.H m h then 2*(((h:ℤ)-2)*((h:ℤ)-3)) else 0), ?_⟩
          simp only [F2.gen, if_neg hKj, if_neg hQj]
          simp [F2.phi, F2.D, F2.rho] <;> (try split_ifs) <;> push_cast <;> ring

end ExactGames.Skel
