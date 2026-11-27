import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L88: `F3_Q_ub`

Group: fam3. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.3 (l. 975–976): `max_g g_j = 1` for `j ∈ Q`.

**Proof hint.** Entry `k ∈ Q` (`3 ≤ k < m`): `𝖺, 𝖻, 𝖼, φ` give `1`; `q^j` gives `1` or `0` (`k = j`). `simp [F3.gen, …]`, `split_ifs`, `omega`/`norm_num`. -/
theorem F3_Q_ub (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) : ∀ j, ∀ k ∈ F3.Q m, F3.gen m h j k ≤ 1 := by
  intro j k hk
  have h1 : 3 ≤ k := by simp only [F3.Q, Finset.mem_Ico] at hk; omega
  have h2 : k < m := by simp only [F3.Q, Finset.mem_Ico] at hk; omega
  have h3 : k ∉ F3.H m h := by simp only [F3.H, Finset.mem_Ico]; omega
  have hphi : F3.phi m h k = 1 := by
    unfold F3.phi
    simp [hk, h3, show ¬ k < 2 by omega, show k ≠ 2 by omega]
  rcases j with a | j
  · fin_cases a
    · show F3.a m h k ≤ 1
      unfold F3.a
      simp [hk, show k ≠ 0 by omega, show k ≠ 2 by omega, show k ≠ m by omega,
        show ¬ (m < k ∧ k < m + h - 1) by omega]
    · show F3.b m h k ≤ 1
      unfold F3.b
      simp [hk, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ m by omega,
        show ¬ (m < k ∧ k < m + h) by omega]
    · show F3.c m h k ≤ 1
      unfold F3.c
      simp [hk, show k ≠ m + h - 1 by omega]
    · show F3.phi m h k ≤ 1
      rw [hphi]
  · by_cases hj : j.val ∈ F3.Q m
    · simp only [F3.gen, hj, if_true, F3.q, hphi]
      split_ifs <;> first | linarith | (exfalso; omega)
    · simp only [F3.gen, hj, if_false]
      rw [hphi]

end ExactGames.Skel
