import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset

namespace SemiprimeFermat

/-- The large-gcd lattice count, including both orientations and omitting primality. -/
theorem large_grid_bound (X G : ℕ) (hG : 1 ≤ G) (hGX : G ≤ X) :
    (∑ g ∈ Ioc G X, ∑ u ∈ Icc 1 X, (↑(X / (g ^ 2 * u)) : ℝ)) ≤
      (X : ℝ) * (1 + Real.log X) / G := by
  have hsum : (∑ u ∈ Icc 1 X, (u : ℝ)⁻¹) ≤ 1 + Real.log X := by
    simpa [harmonic_eq_sum_Icc, Rat.cast_sum] using harmonic_le_one_add_log X
  have htail : (∑ g ∈ Ioc G X, ((g : ℝ) ^ 2)⁻¹) ≤ (G : ℝ)⁻¹ := by
    exact (sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega) hGX).trans
      (sub_le_self _ (by positivity))
  have hfac : 0 ≤ (X : ℝ) * (1 + Real.log X) := by
    have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hG.trans hGX
    positivity [Real.log_nonneg hx]
  calc
    _ ≤ ∑ g ∈ Ioc G X, ((g : ℝ) ^ 2)⁻¹ * ((X : ℝ) * (1 + Real.log X)) := by
      apply sum_le_sum
      intro g _
      calc
        _ ≤ ∑ u ∈ Icc 1 X, (((g : ℝ) ^ 2)⁻¹ * X) * (u : ℝ)⁻¹ := by
          apply sum_le_sum
          intro u _
          calc
            _ ≤ (X : ℝ) / (↑(g ^ 2 * u) : ℝ) := Nat.cast_div_le
            _ = _ := by push_cast; rw [div_eq_mul_inv, mul_inv_rev]; ring
        _ = (((g : ℝ) ^ 2)⁻¹ * X) * ∑ u ∈ Icc 1 X, (u : ℝ)⁻¹ := by rw [mul_sum]
        _ ≤ (((g : ℝ) ^ 2)⁻¹ * X) * (1 + Real.log X) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := mul_assoc _ _ _
    _ = (∑ g ∈ Ioc G X, ((g : ℝ) ^ 2)⁻¹) * ((X : ℝ) * (1 + Real.log X)) := by
      rw [sum_mul]
    _ ≤ (G : ℝ)⁻¹ * ((X : ℝ) * (1 + Real.log X)) := mul_le_mul_of_nonneg_right htail hfac
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

/-- For a cut above the search limit the outer interval is empty. -/
theorem large_grid_bound_all (X G : ℕ) (hG : 1 ≤ G) :
    (∑ g ∈ Ioc G X, ∑ u ∈ Icc 1 X, (↑(X / (g ^ 2 * u)) : ℝ)) ≤
      (X : ℝ) * (1 + Real.log X) / G := by
  by_cases hGX : G ≤ X
  · exact large_grid_bound X G hG hGX
  · rw [Finset.Ioc_eq_empty_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hGX)), Finset.sum_empty]
    rcases X with _ | x
    · simp
    · have hx : 1 ≤ (↑(x + 1) : ℝ) := by exact_mod_cast Nat.succ_pos x
      positivity [Real.log_nonneg hx]

end SemiprimeFermat
