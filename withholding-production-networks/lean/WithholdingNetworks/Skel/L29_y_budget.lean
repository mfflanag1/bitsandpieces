import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L21_integral_budget
import WithholdingNetworks.Skel.L28_Z_le
import WithholdingNetworks.Skel.L13_r_cont

/-!
# Lemma L29: `y_budget`

Group: forms. Difficulty guess: medium. Uses: `integral_budget` (L21_integral_budget), `Z_le` (L28_Z_le), `r_cont` (L13_r_cont).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Theorem 4.1, the factor: `Σ_i y_i ≤ κ_j(K) T`.

**Proof hint.** `Σ_i y_i = j ∫_0^{1/j} Σ_i r_i` (`mul_sum`, `intervalIntegral.integral_finsetSum`, `r_cont`). `integral_budget` with `η = 1/j ∈ (0,1]`, then `intervalIntegral.integral_mono_on` with `Z_le` and `integral_const`: `∫_0^{1/j} Z ≤ (1/j) T c`, `c = (log K + 2log j + 1)/α_j`. So `Σ y ≤ j((1/j)Tc + T) = T(c + j) = κ_j(K) T`. -/
theorem y_budget {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) (j : ℕ) (hj : 2 ≤ j) :
    ∑ i, yForms φ j b i ≤ kappaJ j φ.K * Tg φ b := by
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hjpos : (0:ℝ) < j := by linarith
  have hξ0 : (0:ℝ) < 1 / (j:ℝ) := by positivity
  have hξ1 : 1 / (j:ℝ) ≤ 1 := by rw [div_le_one hjpos]; linarith
  have hzc : Continuous (fun q => ∑ i, zq φ b i q) :=
    continuous_finset_sum _ fun i _ => (r_cont φ b i).2.1
  have hsumY : ∑ i, yForms φ j b i = (j:ℝ) * ∫ q in (0:ℝ)..(1 / (j:ℝ)), ∑ i, rq φ b i q := by
    unfold yForms
    rw [← Finset.mul_sum, intervalIntegral.integral_finset_sum]
    intro i _
    exact (r_cont φ b i).1.intervalIntegrable _ _
  have hbud := integral_budget φ hb (1 / (j:ℝ)) hξ0 hξ1
  have hzle : ∫ q in (0:ℝ)..(1 / (j:ℝ)), ∑ i, zq φ b i q ≤
      ∫ _q in (0:ℝ)..(1 / (j:ℝ)), Tg φ b * ((Real.log φ.K + 2 * Real.log j + 1) / alphaJ j) := by
    apply intervalIntegral.integral_mono_on hξ0.le (hzc.intervalIntegrable _ _)
      intervalIntegrable_const
    intro q hq
    exact Z_le φ hb j hj q hq.1 hq.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hzle
  rw [hsumY]
  unfold kappaJ
  have h1 := mul_le_mul_of_nonneg_left hbud hjpos.le
  have h2 := mul_le_mul_of_nonneg_left hzle hjpos.le
  have h3 : (j:ℝ) * ((1 / (j:ℝ) - 0) * (Tg φ b * ((Real.log φ.K + 2 * Real.log j + 1) / alphaJ j))) =
      Tg φ b * ((Real.log φ.K + 2 * Real.log j + 1) / alphaJ j) := by
    rw [sub_zero]
    field_simp
  nlinarith [h1, h2, h3]

end Withholding.Skel
