import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L82: `F2_pair_lb`

Group: fam2. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.2, Indecomposability (l. 945–947): `v({p₁, i}) ≥ D` for every other player `i`.

**Proof hint.** Each row: `u₀ = 0` and `u_i ≥ D` (`(2ρ-1)(ρ-1) ≥ ρ(ρ-1)`); `z₀ = 4D`; `w₀ = D`; `φ₀ = D`; `q^j₀ = 2D`; all entries `≥ 0`. `rcases j`, `split_ifs`, `nlinarith`. -/
theorem F2_pair_lb (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) :
    ∀ j, ∀ i, 1 ≤ i → i < m + h → F2.D h ≤ F2.gen m h j 0 + F2.gen m h j i := by
  have hρ : (2 : ℝ) ≤ F2.rho h := by
    unfold F2.rho
    have : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  have hDdef : F2.D h = F2.rho h * (F2.rho h - 1) := rfl
  have hD0 : 0 ≤ F2.D h := by rw [hDdef]; nlinarith
  have hKb : ∀ k, k ∈ F2.K m h ↔ m + 2 ≤ k ∧ k < m + h := fun k => by
    simp only [F2.K, Finset.mem_Ico]
  have hQb : ∀ k, k ∈ F2.Q m ↔ 2 ≤ k ∧ k < m := fun k => by
    simp only [F2.Q, Finset.mem_Ico]
  have hPb : ∀ k, k ∈ F2.P m ↔ k < m := fun k => by
    simp only [F2.P, Finset.mem_range]
  have hHb : ∀ k, k ∈ F2.H m h ↔ m ≤ k ∧ k < m + h := fun k => by
    simp only [F2.H, Finset.mem_Ico]
  intro j i hi1 hi2
  rcases j with a | j
  · have hcD : F2.D h ≤ (2 * F2.rho h - 1) * (F2.rho h - 1) := by
      have key : (2 * F2.rho h - 1) * (F2.rho h - 1) - F2.rho h * (F2.rho h - 1)
          = (F2.rho h - 1) ^ 2 := by ring
      rw [hDdef]
      linarith [sq_nonneg (F2.rho h - 1)]
    have hzc : 0 ≤ F2.rho h ^ 2 - 1 := by
      have hmul : 2 * 2 ≤ F2.rho h * F2.rho h := mul_le_mul hρ hρ (by norm_num) (by linarith)
      have sq : F2.rho h ^ 2 = F2.rho h * F2.rho h := by ring
      linarith
    have hphinn' : ∀ k, 0 ≤ F2.phi m h k := by
      intro k; unfold F2.phi; split_ifs <;> linarith
    fin_cases a
    · show F2.D h ≤ F2.u m h 0 + F2.u m h i
      simp only [F2.u, hQb, hKb]
      split_ifs <;> first | omega | linarith
    · show F2.D h ≤ F2.z m h 0 + F2.z m h i
      simp only [F2.z, hQb, hKb]
      split_ifs <;> first | omega | linarith
    · show F2.D h ≤ F2.phi m h 0 + F2.phi m h i
      simp only [F2.phi, hPb, hHb]
      split_ifs <;> first | omega | linarith
  · have hc0 : 0 ≤ F2.rho h * (2 * F2.rho h - 1) := by nlinarith
    have hwnn : ∀ κ k, 0 ≤ F2.w m h κ k := by
      intro κ k; unfold F2.w; split_ifs <;> linarith
    have hw0 : ∀ κ, F2.w m h κ 0 = F2.D h := by
      intro κ
      have n1 : ¬ ((0 : ℕ) ∈ F2.Q m) := by rw [hQb]; omega
      have n2 : ¬ ((0 : ℕ) = m ∨ (0 : ℕ) = m + 1) := by omega
      have n3 : ¬ ((0 : ℕ) ∈ (F2.K m h).erase κ) := by
        rw [Finset.mem_erase, hKb]; omega
      unfold F2.w
      rw [if_pos (rfl : (0 : ℕ) = 0), if_neg n1, if_neg n2, if_neg n3]
      ring
    have hphinn : ∀ k, 0 ≤ F2.phi m h k := by
      intro k; unfold F2.phi; split_ifs <;> linarith
    have hphi0 : F2.phi m h 0 = F2.D h := by
      unfold F2.phi
      simp only [hPb, hHb]
      split_ifs <;> first | omega | simp
    have hqlow : ∀ κ k, -F2.D h ≤ F2.q m h κ k := by
      intro κ k; unfold F2.q
      have := hphinn k
      split_ifs <;> linarith
    have hq0 : ∀ κ, 2 ≤ κ → κ < m → F2.q m h κ 0 = 2 * F2.D h := by
      intro κ h1 h2
      have h0κ : (0 : ℕ) ≠ κ := by omega
      unfold F2.q
      simp [hphi0, h0κ] <;> ring
    · by_cases hK : j.val ∈ F2.K m h
      · simp only [F2.gen, hK, if_true]
        rw [hw0 j.val]
        linarith [hwnn j.val i]
      · by_cases hQ : j.val ∈ F2.Q m
        · simp only [F2.gen, hK, hQ, if_true, if_false]
          rw [hQb] at hQ
          rw [hq0 j.val hQ.1 hQ.2]
          linarith [hqlow j.val i]
        · simp only [F2.gen, hK, hQ, if_false]
          rw [hphi0]
          linarith [hphinn i]
end ExactGames.Skel
