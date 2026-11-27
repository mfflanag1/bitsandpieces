import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L09_r_ge_z
import WithholdingNetworks.Skel.L10_z_cover
import WithholdingNetworks.Skel.L11_r_nonneg
import WithholdingNetworks.Skel.L12_r_mono
import WithholdingNetworks.Skel.L13_r_cont

/-!
# Lemma L14: `y_admissible`

Group: forms. Difficulty guess: medium. Uses: `r_ge_z` (L09_r_ge_z), `z_cover` (L10_z_cover), `r_nonneg` (L11_r_nonneg), `r_mono` (L12_r_mono), `r_cont` (L13_r_cont).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Theorem 4.1: the rule (`prod:payment`) is admissible.

**Proof hint.** Integrals over `[0, 1/j] ⊆ [0,1]` (`j ≥ 2`). Nonnegativity: `intervalIntegral.integral_nonneg` with `r_nonneg`. Coverage: `Σ_{i∈S} y_i = j ∫ Σ_{i∈S} r_i` (`intervalIntegral.integral_finsetSum`, integrability from `r_cont`, `Continuous.intervalIntegrable`) `≥ j ∫ Fm(b_S) = Fm(b_S)` by `intervalIntegral.integral_mono_on` with `r_ge_z` and `z_cover`, `intervalIntegral.integral_const`, `j * (1/j) = 1`. DP: `integral_mono_on` with `r_mono`. -/
theorem y_admissible {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d) (j : ℕ)
    (hj : 2 ≤ j) : AdmissibleU (Fm φ) (yForms (ι := ι) φ j) := by
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hjne : (j : ℝ) ≠ 0 := hj0.ne'
  have hinv1 : 1 / (j : ℝ) ≤ 1 := by rw [div_le_one hj0]; linarith
  have hinv0 : (0 : ℝ) ≤ 1 / (j : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro b hb i
    unfold yForms
    exact mul_nonneg hj0.le (intervalIntegral.integral_nonneg hinv0 fun q hq =>
      r_nonneg φ hb i q hq.1 (hq.2.trans hinv1))
  · intro b hb S
    show Fm φ (aggS b S) ≤ ∑ i ∈ S, (j : ℝ) * ∫ q in (0 : ℝ)..(1 / (j : ℝ)), rq φ b i q
    rw [← Finset.mul_sum]
    have hsumint : ∑ i ∈ S, ∫ q in (0 : ℝ)..(1 / (j : ℝ)), rq φ b i q
        = ∫ q in (0 : ℝ)..(1 / (j : ℝ)), ∑ i ∈ S, rq φ b i q :=
      (intervalIntegral.integral_finset_sum
        (fun i _ => (r_cont φ b i).1.intervalIntegrable _ _)).symm
    rw [hsumint]
    have hint : ∫ q in (0 : ℝ)..(1 / (j : ℝ)), Fm φ (aggS b S)
        ≤ ∫ q in (0 : ℝ)..(1 / (j : ℝ)), ∑ i ∈ S, rq φ b i q := by
      refine intervalIntegral.integral_mono_on hinv0 ?_ ?_ ?_
      · exact (continuous_const).intervalIntegrable _ _
      · exact (continuous_finset_sum _ fun i _ => (r_cont φ b i).1).intervalIntegrable _ _
      · intro q hq
        calc Fm φ (aggS b S) ≤ ∑ i ∈ S, zq φ b i q :=
              z_cover φ hb S q hq.1 (hq.2.trans hinv1)
          _ ≤ ∑ i ∈ S, rq φ b i q :=
              sum_le_sum fun i _ => r_ge_z φ b i q hq.1 (hq.2.trans hinv1)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    have hjmul : (j : ℝ) * (1 / (j : ℝ) * Fm φ (aggS b S)) = Fm φ (aggS b S) := by
      rw [← mul_assoc, mul_one_div_cancel hjne, one_mul]
    have := mul_le_mul_of_nonneg_left hint hj0.le
    rw [hjmul] at this
    exact this
  · intro b hb i a ha hab
    unfold yForms
    refine mul_le_mul_of_nonneg_left ?_ hj0.le
    refine intervalIntegral.integral_mono_on hinv0 ?_ ?_ ?_
    · exact (r_cont φ (Function.update b i a) i).1.intervalIntegrable _ _
    · exact (r_cont φ b i).1.intervalIntegrable _ _
    · intro q hq
      exact r_mono φ hb i a ha hab q hq.1 (hq.2.trans hinv1)

end Withholding.Skel
