import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier
import WithholdingNetworks.Skel.L60_exp_neg_one_le

/-!
# Lemma L61: `Tcal_le_cert`

Group: table. Difficulty guess: medium. Uses: `exp_neg_one_le` (L60_exp_neg_one_le).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Certificate bound for `𝒯`: if `n1 ≤ k p_0` and `nb ≤ k (p_0 + p_1)` then `𝒯 ≤ m + (m-1)(c^{n1} + (d0-1)c^{nb})`, `c = 0.36788`.

**Proof hint.** For `r = 1`: `Σ_{h≥1} p_h = 1 - p_0`; for `r ≥ 2`: `Σ_{h≥r} p_h ≤ 1 - p_0 - p_1` (`p_h ≥ 0`, `Σ p_h = 1`). `(1-x)^k ≤ e^{-kx}` (`Real.add_one_le_exp`, `pow_le_pow_left`, `← Real.exp_nat_mul`), `e^{-kx} ≤ e^{-N} = (e^{-1})^N ≤ c^N` (`Real.exp_le_exp`, `Real.exp_nat_mul`, `exp_neg_one_le`, `pow_le_pow_left`). There are `d0 - 1` indices `r ∈ [2, d0]`. `m ≥ 1`. -/
theorem Tcal_le_cert {k : ℕ} (d0 m : ℕ) (hd0 : 1 ≤ d0) (hm : d0 < m) (lam : ℝ) (hlam : 0 < lam)
    (n1 nb : ℕ) (h1 : (n1 : ℝ) ≤ k * ph d0 lam 0) (h2 : (nb : ℝ) ≤ k * (ph d0 lam 0 + ph d0 lam 1)) :
    Tcal d0 m k lam ≤ m + ((m : ℝ) - 1) *
      ((36788 / 100000 : ℝ) ^ n1 + ((d0 : ℝ) - 1) * (36788 / 100000 : ℝ) ^ nb) := by
  have hkey : ∀ (x : ℝ) (n : ℕ), 0 ≤ x → x ≤ 1 → (n : ℝ) ≤ k * x →
      (1 - x) ^ k ≤ (36788 / 100000 : ℝ) ^ n := by
    intro x n hx0 hx1 hn
    have a1 : (1 - x) ^ k ≤ (Real.exp (-x)) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) k
    have a2 : (Real.exp (-x)) ^ k = Real.exp (-((k : ℝ) * x)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have a3 : Real.exp (-((k : ℝ) * x)) ≤ Real.exp (-(n : ℝ)) :=
      Real.exp_le_exp.2 (by linarith)
    have a4 : Real.exp (-(n : ℝ)) = (Real.exp (-1)) ^ n := by
      rw [← Real.exp_nat_mul]; ring_nf
    have a5 : (Real.exp (-1)) ^ n ≤ (36788 / 100000 : ℝ) ^ n :=
      pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le n
    linarith
  have hZ : 0 < Zsum d0 lam :=
    Finset.sum_pos (fun h _ => by positivity) ⟨0, by simp⟩
  have hnn : ∀ h, 0 ≤ ph d0 lam h := fun h => by
    unfold ph
    exact div_nonneg (div_nonneg (pow_nonneg hlam.le _) (Nat.cast_nonneg _)) hZ.le
  have hsumP : ∑ h ∈ range (d0 + 1), ph d0 lam h = 1 := by
    unfold ph
    rw [← Finset.sum_div, div_eq_one_iff_eq hZ.ne']
    rfl
  have hle : ∀ h, h < d0 + 1 → ph d0 lam h ≤ 1 := fun h hh => by
    have := Finset.single_le_sum (f := ph d0 lam) (fun i _ => hnn i) (mem_range.2 hh)
    rw [hsumP] at this
    exact this
  have hdec : ∀ r, r ≤ d0 + 1 → ∑ h ∈ Icc r d0, ph d0 lam h = 1 - ∑ h ∈ Ico 0 r, ph d0 lam h := by
    intro r hr
    have e1 : Icc r d0 = Ico r (d0 + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
    have e2 := Finset.sum_Ico_consecutive (ph d0 lam) (Nat.zero_le r) hr
    have e3 : ∑ h ∈ Ico 0 (d0 + 1), ph d0 lam h = 1 := by
      rw [← Finset.range_eq_Ico]; exact hsumP
    rw [e1]
    linarith
  have h02 : ∑ h ∈ Ico 0 2, ph d0 lam h = ph d0 lam 0 + ph d0 lam 1 := by
    rw [← Finset.range_eq_Ico]
    simp [Finset.sum_range_succ]
  have hS1 : ∑ h ∈ Ico 0 1, ph d0 lam h = ph d0 lam 0 := by
    simp
  have hpair : ph d0 lam 0 + ph d0 lam 1 ≤ 1 := by
    have h := hdec 2 (by omega)
    have hnonneg : 0 ≤ ∑ h ∈ Icc 2 d0, ph d0 lam h := Finset.sum_nonneg (fun h _ => hnn h)
    rw [h02] at h
    linarith
  have hg1 : (∑ h ∈ Icc 1 d0, ph d0 lam h) ^ k ≤ (36788 / 100000 : ℝ) ^ n1 := by
    rw [hdec 1 (by omega), hS1]
    exact hkey (ph d0 lam 0) n1 (hnn 0) (by linarith [hnn 1]) h1
  have hgr : ∀ r ∈ Ico 2 (d0 + 1), (∑ h ∈ Icc r d0, ph d0 lam h) ^ k ≤ (36788 / 100000 : ℝ) ^ nb := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hS0 : 0 ≤ ∑ h ∈ Icc r d0, ph d0 lam h := Finset.sum_nonneg (fun h _ => hnn h)
    have hsub : ∑ h ∈ Ico 0 2, ph d0 lam h ≤ ∑ h ∈ Ico 0 r, ph d0 lam h :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hr.1) (fun i _ _ => hnn i)
    rw [h02] at hsub
    have hSle : ∑ h ∈ Icc r d0, ph d0 lam h ≤ 1 - (ph d0 lam 0 + ph d0 lam 1) := by
      rw [hdec r (by omega)]
      linarith
    calc (∑ h ∈ Icc r d0, ph d0 lam h) ^ k ≤ (1 - (ph d0 lam 0 + ph d0 lam 1)) ^ k :=
          pow_le_pow_left₀ hS0 hSle k
      _ ≤ (36788 / 100000 : ℝ) ^ nb :=
          hkey _ nb (by linarith [hnn 0, hnn 1]) hpair h2
  have hsumle : ∑ r ∈ Icc 1 d0, (∑ h ∈ Icc r d0, ph d0 lam h) ^ k
      ≤ (36788 / 100000 : ℝ) ^ n1 + ((d0 : ℝ) - 1) * (36788 / 100000 : ℝ) ^ nb := by
    have e : Icc 1 d0 = Ico 1 (d0 + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
    rw [e, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < d0 + 1)]
    have hcnt : ∑ r ∈ Ico (1 + 1) (d0 + 1), (36788 / 100000 : ℝ) ^ nb
        = ((d0 : ℝ) - 1) * (36788 / 100000 : ℝ) ^ nb := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        show d0 + 1 - (1 + 1) = d0 - 1 by omega, Nat.cast_sub hd0, Nat.cast_one]
    calc _ ≤ (36788 / 100000 : ℝ) ^ n1 + ∑ r ∈ Ico (1 + 1) (d0 + 1), (36788 / 100000 : ℝ) ^ nb :=
          add_le_add hg1 (Finset.sum_le_sum hgr)
      _ = _ := by rw [hcnt]
  unfold Tcal
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  linarith [mul_le_mul_of_nonneg_left hsumle hm1]

end Withholding.Skel
