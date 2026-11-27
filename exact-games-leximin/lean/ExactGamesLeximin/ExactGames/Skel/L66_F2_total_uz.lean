import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L66: `F2_total_uz`

Group: fam2. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.2 (l. 913–916): `u` and `z` have total `D(m + 2h)`.

**Proof hint.** `Finset.sum_add_distrib` and `Finset.sum_ite`; the filters of `range (m+h)` are `{1}`, `Q = Ico 2 m` (card `m - 2`), `{m, m+1}`, `K = Ico (m+2) (m+h)` (card `h - 2`), `{0}` (`ext; simp [F2.Q, F2.K]; omega`). Push casts (`Nat.cast_sub`), unfold `F2.D`, `F2.rho`, `ring`. -/
theorem F2_total_uz (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) :
    ∑ k ∈ range (m + h), F2.u m h k = F2.D h * (m + 2 * h) ∧
      ∑ k ∈ range (m + h), F2.z m h k = F2.D h * (m + 2 * h) := by
  have hQ : (range (m + h)).filter (fun k => k ∈ F2.Q m) = F2.Q m := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, F2.Q, Finset.mem_Ico]; omega
  have hK : (range (m + h)).filter (fun k => k ∈ F2.K m h) = F2.K m h := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, F2.K, Finset.mem_Ico]; omega
  have hpair : (range (m + h)).filter (fun x => x = m ∨ x = m + 1) = {m, m + 1} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
  have hQc : ((F2.Q m).card : ℝ) = (m : ℝ) - 2 := by
    simp only [F2.Q, Nat.card_Ico]
    rw [Nat.cast_sub (by omega : 2 ≤ m)]
    norm_num
  have hKc : ((F2.K m h).card : ℝ) = (h : ℝ) - 2 := by
    simp only [F2.K, Nat.card_Ico]
    rw [show m + h - (m + 2) = h - 2 by omega, Nat.cast_sub (by omega : 2 ≤ h)]
    norm_num
  have hsQ : ∀ c : ℝ, ∑ x ∈ range (m + h), (if x ∈ F2.Q m then c else 0) = ((m : ℝ) - 2) * c := by
    intro c
    rw [← Finset.sum_filter, hQ, Finset.sum_const, nsmul_eq_mul, hQc]
  have hsK : ∀ c : ℝ, ∑ x ∈ range (m + h), (if x ∈ F2.K m h then c else 0) = ((h : ℝ) - 2) * c := by
    intro c
    rw [← Finset.sum_filter, hK, Finset.sum_const, nsmul_eq_mul, hKc]
  have hpairsum : ∀ c : ℝ, ∑ x ∈ range (m + h), (if x = m ∨ x = m + 1 then c else 0) = 2 * c := by
    intro c
    rw [← Finset.sum_filter, hpair, Finset.sum_pair (by omega : m ≠ m + 1)]
    ring
  have hsingle0 : ∀ c : ℝ, ∑ x ∈ range (m + h), (if x = 0 then c else 0) = c := by
    intro c
    rw [Finset.sum_ite_eq']
    simp [show (0 : ℕ) < m + h by omega]
  have hsingle1 : ∀ c : ℝ, ∑ x ∈ range (m + h), (if x = 1 then c else 0) = c := by
    intro c
    rw [Finset.sum_ite_eq']
    simp [show (1 : ℕ) < m + h by omega]
  constructor
  · simp only [F2.u, Finset.sum_add_distrib]
    rw [hsingle1, hsQ, hpairsum, hsK]
    simp only [F2.D, F2.rho]
    ring
  · simp only [F2.z, Finset.sum_add_distrib]
    rw [hsingle0, hsQ, hsK]
    simp only [F2.D, F2.rho]
    ring

end ExactGames.Skel
