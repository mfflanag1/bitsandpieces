import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier
import WithholdingNetworks.Skel.L41_piW_sum

/-!
# Lemma L51: `Tcal_le`

Group: hier. Difficulty guess: medium. Uses: `piW_sum` (L41_piW_sum).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Eq. (`eq:weighted-bound`): `m ≤ 𝒯 ≤ m[1 + d0 e^{-k p_0}]`.

**Proof hint.** `p_h ≥ 0`, `Σ_{h ≤ d0} p_h = 1` (unfold `ph`, `Zsum`, `sum_div`, `div_self`). For `r ≥ 1`, `0 ≤ Σ_{h=r}^{d0} p_h ≤ 1 - p_0` (`Finset.sum_le_sum_of_subset_of_nonneg`, `Icc r d0 ⊆ Icc 1 d0`, `range` splits as `{0} ∪ Icc 1 d0`), and `(1-p_0)^k ≤ e^{-kp_0}` (`Real.add_one_le_exp`, `pow_le_pow_left`, `Real.exp_nat_mul`). The sum has `d0` terms (`Nat.card_Icc`); `m - 1 ≤ m`. -/
theorem Tcal_le {k : ℕ} (d0 m : ℕ) (hm : d0 < m) (lam : ℝ) (hlam : 0 < lam) :
    (m : ℝ) ≤ Tcal d0 m k lam ∧
      Tcal d0 m k lam ≤ m * (1 + d0 * Real.exp (-((k : ℝ) * ph d0 lam 0))) := by
  have hZ : 0 < Zsum d0 lam :=
    Finset.sum_pos (fun h _ => div_pos (pow_pos hlam h) (by exact_mod_cast Nat.factorial_pos h))
      ⟨0, by simp⟩
  have hph : ∀ h, 0 ≤ ph d0 lam h := fun h =>
    div_nonneg (div_nonneg (pow_nonneg hlam.le h) (Nat.cast_nonneg _)) hZ.le
  have hone : ∑ h ∈ range (d0 + 1), ph d0 lam h = 1 := by
    unfold ph
    rw [← Finset.sum_div]
    unfold Zsum
    exact div_self hZ.ne'
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have htail : ∀ r ∈ Icc 1 d0, 0 ≤ ∑ h ∈ Icc r d0, ph d0 lam h ∧
      ∑ h ∈ Icc r d0, ph d0 lam h ≤ 1 - ph d0 lam 0 := by
    intro r hr
    obtain ⟨hr1, hrd⟩ := Finset.mem_Icc.1 hr
    have hdec : ∑ h ∈ range r, ph d0 lam h + ∑ h ∈ Icc r d0, ph d0 lam h = 1 := by
      have h0 := Finset.sum_range_add_sum_Ico (ph d0 lam) (show r ≤ d0 + 1 by omega)
      have hI : Icc r d0 = Ico r (d0 + 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [hI, h0]
      exact hone
    have h00 : ph d0 lam 0 ≤ ∑ h ∈ range r, ph d0 lam h :=
      Finset.single_le_sum (fun h _ => hph h) (Finset.mem_range.2 (by omega))
    exact ⟨Finset.sum_nonneg fun h _ => hph h, by linarith⟩
  have hE : ∀ r ∈ Icc 1 d0, (∑ h ∈ Icc r d0, ph d0 lam h) ^ k ≤
      Real.exp (-((k : ℝ) * ph d0 lam 0)) := by
    intro r hr
    obtain ⟨h0, h1⟩ := htail r hr
    have hexp : 1 - ph d0 lam 0 ≤ Real.exp (-ph d0 lam 0) := by
      have := Real.add_one_le_exp (-ph d0 lam 0)
      linarith
    calc (∑ h ∈ Icc r d0, ph d0 lam h) ^ k ≤ (1 - ph d0 lam 0) ^ k :=
          pow_le_pow_left₀ h0 h1 k
      _ ≤ (Real.exp (-ph d0 lam 0)) ^ k :=
          pow_le_pow_left₀ (le_trans h0 h1) hexp k
      _ = Real.exp (-((k : ℝ) * ph d0 lam 0)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hS0 : 0 ≤ ∑ r ∈ Icc 1 d0, (∑ h ∈ Icc r d0, ph d0 lam h) ^ k :=
    Finset.sum_nonneg fun r hr => pow_nonneg (htail r hr).1 k
  have hS1 : ∑ r ∈ Icc 1 d0, (∑ h ∈ Icc r d0, ph d0 lam h) ^ k ≤
      d0 * Real.exp (-((k : ℝ) * ph d0 lam 0)) := by
    calc ∑ r ∈ Icc 1 d0, (∑ h ∈ Icc r d0, ph d0 lam h) ^ k
        ≤ ∑ _r ∈ Icc 1 d0, Real.exp (-((k : ℝ) * ph d0 lam 0)) :=
          Finset.sum_le_sum hE
      _ = d0 * Real.exp (-((k : ℝ) * ph d0 lam 0)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp
  have hm0 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hd0 : (0 : ℝ) ≤ d0 * Real.exp (-((k : ℝ) * ph d0 lam 0)) := by positivity
  unfold Tcal
  constructor
  · have := mul_nonneg hm0 hS0
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hS1 hm0
    have h2 := mul_le_mul_of_nonneg_right (show (m : ℝ) - 1 ≤ m by linarith) hd0
    have h3 : (m : ℝ) * (1 + d0 * Real.exp (-((k : ℝ) * ph d0 lam 0))) =
        m + m * (d0 * Real.exp (-((k : ℝ) * ph d0 lam 0))) := by ring
    linarith

end Withholding.Skel
