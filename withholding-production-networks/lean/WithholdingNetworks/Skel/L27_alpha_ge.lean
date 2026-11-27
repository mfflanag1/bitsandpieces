import WithholdingNetworks.Skel.DefsForms

/-!
# Lemma L27: `alpha_ge`

Group: forms. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Choice `λ = 2 log j`: for `q ≤ 1/j`, `α ≥ α_j > 0` (paper l. 891–894).

**Proof hint.** `exp(-(2 log j)) = 1/j²` (`Real.exp_neg`, `Real.exp_mul`/`Real.exp_log`). `β = q + (1-q)/j²` is nondecreasing in `q`, so `β ≤ 1/j + (1-1/j)/j² = (j²+j-1)/j³`. Then `-log β ≥ -log((j²+j-1)/j³) = log(j³/(j²+j-1)) = α_j` (`Real.log_le_log`, `Real.log_inv`/`Real.log_div`). Positivity: `j³ > j² + j - 1 > 0` for `j ≥ 2` (`Real.log_pos`, `one_lt_div`; `nlinarith`). -/
theorem alpha_ge (j : ℕ) (hj : 2 ≤ j) (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 1 / (j : ℝ)) :
    0 < alphaJ j ∧
      alphaJ j ≤ -Real.log (q + (1 - q) * Real.exp (-(2 * Real.log j))) := by
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hjpos : (0:ℝ) < j := by linarith
  have hden : (0:ℝ) < (j:ℝ) ^ 2 + j - 1 := by nlinarith
  have hlt : (j:ℝ) ^ 2 + j - 1 < (j:ℝ) ^ 3 := by nlinarith
  have hR0 : (0:ℝ) < (j:ℝ) ^ 3 / ((j:ℝ) ^ 2 + j - 1) := div_pos (by positivity) hden
  have hR1 : 1 < (j:ℝ) ^ 3 / ((j:ℝ) ^ 2 + j - 1) := (one_lt_div hden).2 hlt
  have hE : Real.exp (-(2 * Real.log j)) = 1 / (j:ℝ) ^ 2 := by
    rw [show -(2 * Real.log j) = -(Real.log ((j:ℝ) ^ 2)) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_neg, Real.exp_log (pow_pos hjpos 2), one_div]
  have hAp : 0 < q + (1 - q) * Real.exp (-(2 * Real.log j)) := by
    rw [hE]
    have h1 : 0 ≤ 1 - q := by
      have : q ≤ 1 := le_trans hq (by rw [div_le_one hjpos]; linarith)
      linarith
    have hc0 : 0 < 1 / (j:ℝ) ^ 2 := by positivity
    have hc1 : 1 / (j:ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hjpos 2)]; nlinarith
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 hc1)]
  have hA : q + (1 - q) * Real.exp (-(2 * Real.log j)) ≤ ((j:ℝ) ^ 2 + j - 1) / (j:ℝ) ^ 3 := by
    rw [hE]
    have hq' : q ≤ 1 / (j:ℝ) := hq
    have hsq : (1:ℝ) ≤ (j:ℝ) ^ 2 := by nlinarith
    have hinv : 1 / (j:ℝ) ^ 2 ≤ 1 := by rw [div_le_one (pow_pos hjpos 2)]; exact hsq
    have hp : 0 ≤ (1 / (j:ℝ) - q) * (1 - 1 / (j:ℝ) ^ 2) := mul_nonneg (by linarith) (by linarith)
    have key : q + (1 - q) * (1 / (j:ℝ) ^ 2) - ((j:ℝ) ^ 2 + j - 1) / (j:ℝ) ^ 3 =
        -((1 / (j:ℝ) - q) * (1 - 1 / (j:ℝ) ^ 2)) := by
      field_simp
      ring
    linarith
  refine ⟨?_, ?_⟩
  · unfold alphaJ
    exact Real.log_pos hR1
  · unfold alphaJ
    rw [← Real.log_inv]
    apply Real.log_le_log hR0
    rw [inv_eq_one_div, le_div_iff₀ hAp]
    have hne : (j:ℝ) ^ 2 + j - 1 ≠ 0 := hden.ne'
    have hne3 : (j:ℝ) ^ 3 ≠ 0 := (pow_pos hjpos 3).ne'
    calc (j:ℝ) ^ 3 / ((j:ℝ) ^ 2 + j - 1) * (q + (1 - q) * Real.exp (-(2 * Real.log j)))
        ≤ (j:ℝ) ^ 3 / ((j:ℝ) ^ 2 + j - 1) * (((j:ℝ) ^ 2 + j - 1) / (j:ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hA hR0.le
      _ = 1 := by
          rw [div_mul_div_comm, mul_comm ((j:ℝ) ^ 3), div_self (mul_ne_zero hne hne3)]

end Withholding.Skel
