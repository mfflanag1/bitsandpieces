import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L85: `F3_total_pq`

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


/-- Proposition 6.3: `φ` and `q^j` (`j ∈ Q`) have total `m + 3h + 1`.

**Proof hint.** As `F3_total_abc`; `∑ q^j = ∑ φ + 1 - 1` (`Finset.sum_ite_eq'`). -/
theorem F3_total_pq (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) :
    ∑ k ∈ range (m + h), F3.phi m h k = m + 3 * h + 1 ∧
      ∀ j ∈ F3.Q m, ∑ k ∈ range (m + h), F3.q m h j k = m + 3 * h + 1 := by
  have hQ := cQ m h hm
  have hH := cH m h
  have h01 := c01 m h hm
  have hphi : ∑ k ∈ range (m + h), F3.phi m h k = m + 3 * h + 1 := by
    simp only [F3.phi, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, sumite, hQ, hH, h01]
    simp [show 2 < m + h by omega]
    ring
  refine ⟨hphi, ?_⟩
  intro j hj
  have hjm : j < m + h := by simp only [F3.Q, Finset.mem_Ico] at hj; omega
  simp only [F3.q, Finset.sum_sub_distrib, Finset.sum_add_distrib, hphi, Finset.sum_ite_eq',
    Finset.mem_range, show 0 < m + h by omega, hjm, if_true]
  ring

end ExactGames.Skel
