import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L70: `F2_p2_ub`

Group: fam2. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.2 (l. 918): `max_g g_{p₂} = D` (upper bound).

**Proof hint.** `rcases j`, `fin_cases`/`split_ifs`, `simp [F2.gen, F2.u, F2.z, F2.w, F2.phi, F2.q, F2.Q, F2.K, F2.P, F2.H]`: the entries at index `1` are `D`, `0`, `0`, `D`, `D` (`1 ∉ Q`, `1 ≠ m, m+1`, `1 ∉ K`); `D ≥ 0`. -/
theorem F2_p2_ub (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) : ∀ j, F2.gen m h j 1 ≤ F2.D h := by
  have hh' : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hD : 0 ≤ F2.D h := by
    unfold F2.D F2.rho
    nlinarith
  have h1K : (1 : ℕ) ∉ F2.K m h := by
    simp only [F2.K, Finset.mem_Ico]; omega
  have h1Q : (1 : ℕ) ∉ F2.Q m := by
    simp only [F2.Q, Finset.mem_Ico]; omega
  have h1P : (1 : ℕ) ∈ F2.P m := by
    simp only [F2.P, Finset.mem_range]; omega
  have h1H : (1 : ℕ) ∉ F2.H m h := by
    simp only [F2.H, Finset.mem_Ico]; omega
  have hm1 : (1 : ℕ) ≠ m := by omega
  have hm2 : (1 : ℕ) ≠ m + 1 := by omega
  have hm0 : m ≠ 0 := by omega
  have hphi : F2.phi m h 1 = F2.D h := by
    simp [F2.phi, h1P, h1H]
  intro j
  rcases j with a | j
  · fin_cases a <;> simp [F2.gen, F2.u, F2.z, F2.phi, h1K, h1Q, h1P, h1H, hm1, hm0] <;> linarith
  · by_cases hK : j.val ∈ F2.K m h
    · simp [F2.gen, hK, F2.w, h1K, h1Q, hm1, hm0, hD]
    · by_cases hQ : j.val ∈ F2.Q m
      · simp only [F2.gen, hK, hQ, if_false, if_true, F2.q, hphi]
        split_ifs <;> first | contradiction | linarith | omega
      · simp [F2.gen, hK, hQ, hphi]

end ExactGames.Skel
