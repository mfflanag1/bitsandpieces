import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L84: `F3_total_abc`

Group: fam3. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

private lemma sumite (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (c : ℝ) :
    ∑ k ∈ range n, (if P k then c else 0) = c * ((range n).filter P).card := by
  rw [← Finset.sum_filter]; simp [mul_comm]

private lemma cQ (m h : ℕ) (hm : 3 ≤ m) :
    (((range (m + h)).filter (fun k => k ∈ F3.Q m)).card : ℝ) = (m : ℝ) - 3 := by
  have : (range (m + h)).filter (fun k => k ∈ F3.Q m) = Ico 3 m := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, F3.Q, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico, Nat.cast_sub hm]; norm_num

private lemma c2 (m h : ℕ) (hh : 2 ≤ h) :
    (((range (m + h)).filter (fun k => m < k ∧ k < m + h - 1)).card : ℝ) = (h : ℝ) - 2 := by
  have : (range (m + h)).filter (fun k => m < k ∧ k < m + h - 1) = Ioo m (m + h - 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]; omega
  rw [this, Nat.card_Ioo, show m + h - 1 - m - 1 = h - 2 by omega, Nat.cast_sub hh]; norm_num

private lemma c3 (m h : ℕ) (hh : 2 ≤ h) :
    (((range (m + h)).filter (fun k => m < k ∧ k < m + h)).card : ℝ) = (h : ℝ) - 1 := by
  have : (range (m + h)).filter (fun k => m < k ∧ k < m + h) = Ioo m (m + h) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]; omega
  rw [this, Nat.card_Ioo, show m + h - m - 1 = h - 1 by omega, Nat.cast_sub (by omega)]; norm_num

private lemma cH (m h : ℕ) :
    (((range (m + h)).filter (fun k => k ∈ F3.H m h)).card : ℝ) = (h : ℝ) := by
  have : (range (m + h)).filter (fun k => k ∈ F3.H m h) = Ico m (m + h) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, F3.H, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]; simp

private lemma c01 (m h : ℕ) (hm : 3 ≤ m) :
    (((range (m + h)).filter (fun k => k < 2)).card : ℝ) = 2 := by
  have : (range (m + h)).filter (fun k => k < 2) = range 2 := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this]; simp

/-- Proposition 6.3 (l. 972–973): `𝖺, 𝖻, 𝖼` have total `m + 3h + 1`.

**Proof hint.** `Finset.sum_add_distrib`, `Finset.sum_ite`; filters of `range (m+h)`: `{0}`, `{1}`, `{2}`, `Q = Ico 3 m` (`m - 3`), `{m}`, `Ioo m (m+h-1)` (`h - 2`), `Ioo m (m+h)` (`h - 1`), `{m+h-1}`. `Nat.cast_sub`, `ring`. -/
theorem F3_total_abc (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) :
    ∑ k ∈ range (m + h), F3.a m h k = m + 3 * h + 1 ∧
      ∑ k ∈ range (m + h), F3.b m h k = m + 3 * h + 1 ∧
      ∑ k ∈ range (m + h), F3.c m h k = m + 3 * h + 1 := by
  have hm' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hQ := cQ m h hm
  have h2 := c2 m h hh
  have h3 := c3 m h hh
  have hm0 : (m : ℕ) ≠ 0 := by omega
  have hmh : m + h - 1 < m + h := by omega
  have hq : 3 ≠ 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [F3.a, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, sumite, hQ, h2]
    simp [show 0 < m by omega, show 2 < m by omega, show 2 < m + h by omega, show m < m + h by omega]
    ring
  · simp only [F3.b, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, sumite, hQ, h3]
    simp [show 1 < m by omega, show 2 < m by omega, show 1 < m + h by omega, show 2 < m + h by omega, show m < m + h by omega]
    ring
  · simp only [F3.c, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, sumite, hQ]
    simp [hmh]
    ring

end ExactGames.Skel
