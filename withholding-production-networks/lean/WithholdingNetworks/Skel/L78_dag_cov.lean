import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.L76_dag_cov1
import WithholdingNetworks.Skel.L77_dag_cov2

/-!
# Lemma L78: `dag_cov`

Group: dag. Difficulty guess: easy. Uses: `dag_cov1` (L76_dag_cov1), `dag_cov2` (L77_dag_cov2).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Eq. (`dag:coalitions`).

**Proof hint.** As `leo_cov`: multiply `dag_cov1` by `m - d0` and `dag_cov2` by `d0`, add; the `Q` coefficients add to `m/R`. -/
theorem dag_cov {k m R : ℕ} (hk : 0 < k) (d0 : ℕ) (hd0 : 1 ≤ d0) (hm : d0 < m) (hR : 1 ≤ R)
    (y : (DE k m R → ℝ) → DE k m R → ℝ) (hy : AdmissibleS dagWorth y) (H : Cfg k m)
    (hH : ∀ i, (H i).card ≤ d0) :
    Aval d0 m ≤ Aval d0 m * ∑ i ∈ univ.filter (fun i => (H i).card < d0),
        lowS (midPay y H i) (H i) / ((m : ℝ) - (H i).card) +
      ∑ i ∈ univ.filter (fun i => (H i).card = d0),
        (lowS (midPay y H i) (H i) + highS (midPay y H i) (H i)) +
      (m : ℝ) / R * auxPay y H := by
  have h1 := dag_cov1 hk d0 hm hR y hy H hH
  have h2 := dag_cov2 hk d0 hd0 hm hR y hy H hH
  have hdm : (d0 : ℝ) < m := by exact_mod_cast hm
  have hd0R : (1 : ℝ) ≤ d0 := by exact_mod_cast hd0
  have hm0 : (0 : ℝ) ≤ (m : ℝ) - d0 := by linarith
  have hd0ne : (d0 : ℝ) ≠ 0 := by positivity
  have hfilt : univ.filter (fun i => ¬ (H i).card < d0) = univ.filter (fun i => (H i).card = d0) :=
    Finset.filter_congr (fun i _ => by have := hH i; omega)
  have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun i => (H i).card < d0)
    (fun i => lowS (midPay y H i) (H i) / ((m : ℝ) - (H i).card))
  rw [hfilt] at hsplit
  have heq_low : ∀ i ∈ univ.filter (fun i => (H i).card = d0),
      ((m : ℝ) - d0) * (lowS (midPay y H i) (H i) / ((m : ℝ) - (H i).card)) =
        lowS (midPay y H i) (H i) := by
    intro i hi
    have hc : (H i).card = d0 := (Finset.mem_filter.1 hi).2
    rw [hc]
    have hne : (m : ℝ) - d0 ≠ 0 := by linarith
    field_simp
  have hA1 : ((m : ℝ) - d0) * (∑ i, lowS (midPay y H i) (H i) / ((m : ℝ) - (H i).card)) =
      ((m : ℝ) - d0) * (∑ i ∈ univ.filter (fun i => (H i).card < d0),
        lowS (midPay y H i) (H i) / ((m : ℝ) - (H i).card)) +
        ∑ i ∈ univ.filter (fun i => (H i).card = d0), lowS (midPay y H i) (H i) := by
    rw [← hsplit, mul_add, ← Finset.sum_congr rfl heq_low, ← Finset.mul_sum]
  have hE : (d0 : ℝ) * (∑ i ∈ univ.filter (fun i => (H i).card = d0),
      highS (midPay y H i) (H i) / d0) = ∑ i ∈ univ.filter (fun i => (H i).card = d0),
      highS (midPay y H i) (H i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_div_cancel₀ _ hd0ne)
  have h1' := mul_le_mul_of_nonneg_left h1 hm0
  have h2' := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ d0)
  unfold Aval
  rw [Finset.sum_add_distrib]
  have e2 : ((m : ℝ) - d0) * ((∑ i, lowS (midPay y H i) (H i) / ((m : ℝ) - (H i).card)) +
        auxPay y H / R) + (d0 : ℝ) * ((∑ i ∈ univ.filter (fun i => (H i).card < d0),
          lowS (midPay y H i) (H i) / ((m : ℝ) - (H i).card)) *
          (((m : ℝ) - d0 + 1)) +
        (∑ i ∈ univ.filter (fun i => (H i).card = d0), highS (midPay y H i) (H i) / d0) +
        auxPay y H / R) =
      (((d0 : ℝ) + 1) * m - (d0 : ℝ) ^ 2) * (∑ i ∈ univ.filter (fun i => (H i).card < d0),
          lowS (midPay y H i) (H i) / ((m : ℝ) - (H i).card)) +
        (∑ i ∈ univ.filter (fun i => (H i).card = d0), lowS (midPay y H i) (H i) +
          ∑ i ∈ univ.filter (fun i => (H i).card = d0), highS (midPay y H i) (H i)) +
        (m : ℝ) / R * auxPay y H := by
    linear_combination hA1 + hE + (0 : ℝ) * hA1
  linarith [h1', h2', e2]

end Withholding.Skel
