import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L26_Z_le_log
import WithholdingNetworks.Skel.L27_alpha_ge
import WithholdingNetworks.Skel.L04_cap_facts

/-!
# Lemma L28: `Z_le`

Group: forms. Difficulty guess: medium. Uses: `Z_le_log` (L26_Z_le_log), `alpha_ge` (L27_alpha_ge), `cap_facts` (L04_cap_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- For `q ∈ [0, 1/j]`: `Z(q) ≤ T (log K + 2 log j + 1)/α_j`.

**Proof hint.** If `T = 0`, every `capC = 0` (`cap_facts`) so `zq = 0` and both sides are `0`. If `T > 0`: `Z_le_log` with `λ = 2 log j ≥ 0` gives `α Z ≤ T (log K + 2 log j)`; `α ≥ α_j > 0` (`alpha_ge`), `Z ≥ 0`; so `Z ≤ T(log K + 2 log j)/α_j ≤ T(log K + 2 log j + 1)/α_j` (`div_le_div_of_nonneg_right`, `le_div_iff₀`). `q ≤ 1/2 < 1`. -/
theorem Z_le {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) (j : ℕ) (hj : 2 ≤ j) (q : ℝ) (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / (j : ℝ)) :
    ∑ i, zq φ b i q ≤ Tg φ b * ((Real.log φ.K + 2 * Real.log j + 1) / alphaJ j) := by
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hjpos : (0:ℝ) < j := by linarith
  have hq1 : q ≤ 1 := le_trans hq (by rw [div_le_one hjpos]; linarith)
  have hwt : ∀ P : Finset ι, 0 ≤ wt univ P q := fun P => (wt_facts univ q hq0 hq1).1 P
  have hS : 0 ≤ ∑ i, zq φ b i q := by
    unfold zq
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun P _ =>
      mul_nonneg (hwt P) (cap_facts φ hb (Wsel φ b P) i).1
  have hT0 : 0 ≤ Tg φ b := F_nonneg φ.toTech (fun e => by
    simp only [agg, Finset.sum_apply]; exact Finset.sum_nonneg fun i _ => hb i e)
  by_cases hT : 0 < Tg φ b
  · have hα := alpha_ge j hj q hq0 hq
    have hlog : 0 ≤ Real.log (j:ℝ) := Real.log_nonneg (by linarith)
    have hZ := Z_le_log φ hb hT q (2 * Real.log j) hq0 hq1 (by linarith)
    rw [← mul_div_assoc, le_div_iff₀ hα.1]
    calc (∑ i, zq φ b i q) * alphaJ j ≤ (∑ i, zq φ b i q) * (-Real.log (q + (1 - q) * Real.exp (-(2 * Real.log j)))) :=
          mul_le_mul_of_nonneg_left hα.2 hS
      _ = -Real.log (q + (1 - q) * Real.exp (-(2 * Real.log j))) * ∑ i, zq φ b i q := mul_comm _ _
      _ ≤ Tg φ b * (Real.log φ.K + 2 * Real.log j) := hZ
      _ ≤ Tg φ b * (Real.log φ.K + 2 * Real.log j + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hT0
  · have hT' : Tg φ b = 0 := le_antisymm (not_lt.1 hT) hT0
    have hz : ∀ i, zq φ b i q = 0 := by
      intro i
      unfold zq
      refine Finset.sum_eq_zero fun P _ => ?_
      have h0 : capC φ b (Wsel φ b P) i = 0 := by
        have := cap_facts φ hb (Wsel φ b P) i
        linarith [this.1, this.2.1]
      rw [h0, mul_zero]
    simp [hz, hT']

end Withholding.Skel
