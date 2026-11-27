import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L67: `F2_total_wpq`

Group: fam2. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.2 (l. 913–916): `w^κ` (`κ ∈ K`), `φ` and `q^j` (`j ∈ Q`) have total `D(m + 2h)`.

**Proof hint.** As `F2_total_uz`; for `w^κ` the last filter is `(K m h).erase κ` (card `h - 3`, `Finset.card_erase_of_mem`); for `q^j`, `∑ q^j = ∑ φ + D - D` (`Finset.sum_ite_eq'`, `0, j ∈ range (m+h)`). -/
theorem F2_total_wpq (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) :
    (∀ κ ∈ F2.K m h, ∑ k ∈ range (m + h), F2.w m h κ k = F2.D h * (m + 2 * h)) ∧
    ∑ k ∈ range (m + h), F2.phi m h k = F2.D h * (m + 2 * h) ∧
    (∀ j ∈ F2.Q m, ∑ k ∈ range (m + h), F2.q m h j k = F2.D h * (m + 2 * h)) := by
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
  have hP : ∀ c : ℝ, ∑ x ∈ range (m + h), (if x ∈ F2.P m then c else 0) = (m : ℝ) * c := by
    intro c
    rw [← Finset.sum_filter]
    have hf : (range (m + h)).filter (fun k => k ∈ F2.P m) = F2.P m := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, F2.P]; omega
    rw [hf, Finset.sum_const, nsmul_eq_mul]
    simp [F2.P]
  have hH : ∀ c : ℝ, ∑ x ∈ range (m + h), (if x ∈ F2.H m h then c else 0) = (h : ℝ) * c := by
    intro c
    rw [← Finset.sum_filter]
    have hf : (range (m + h)).filter (fun k => k ∈ F2.H m h) = F2.H m h := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, F2.H, Finset.mem_Ico]; omega
    rw [hf, Finset.sum_const, nsmul_eq_mul]
    simp only [F2.H, Nat.card_Ico]
    rw [show m + h - m = h by omega]
  have hE : ∀ κ ∈ F2.K m h, ∀ c : ℝ,
      ∑ x ∈ range (m + h), (if x ∈ (F2.K m h).erase κ then c else 0) =
        (((F2.K m h).card : ℝ) - 1) * c := by
    intro κ hκ c
    have hκ' : m + 2 ≤ κ ∧ κ < m + h := by simpa only [F2.K, Finset.mem_Ico] using hκ
    have hf : (range (m + h)).filter (fun k => k ∈ (F2.K m h).erase κ) = (F2.K m h).erase κ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, F2.K, Finset.mem_Ico]
      omega
    have hc1 : 1 ≤ (F2.K m h).card := Finset.card_pos.mpr ⟨κ, hκ⟩
    rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hκ,
      Nat.cast_sub hc1, Nat.cast_one]
  have hsj : ∀ j : ℕ, j < m + h → ∀ c : ℝ, ∑ x ∈ range (m + h), (if x = j then c else 0) = c := by
    intro j hj c
    rw [Finset.sum_ite_eq']
    simp [hj]
  constructor
  · intro κ hκ
    simp only [F2.w, Finset.sum_add_distrib]
    rw [hsingle0, hsQ, hpairsum, hE κ hκ, hKc]
    simp only [F2.D, F2.rho]
    ring
  constructor
  · simp only [F2.phi, Finset.sum_add_distrib]
    rw [hP, hH]
    ring
  · intro j hj
    have hjQ : 2 ≤ j ∧ j < m := by simpa only [F2.Q, Finset.mem_Ico] using hj
    simp only [F2.q, F2.phi, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hP, hH, hsingle0, hsj j (by omega)]
    ring

end ExactGames.Skel
