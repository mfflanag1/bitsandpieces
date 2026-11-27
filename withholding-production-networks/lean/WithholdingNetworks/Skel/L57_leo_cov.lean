import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier
import WithholdingNetworks.Skel.L55_leo_cov1
import WithholdingNetworks.Skel.L56_leo_cov2

/-!
# Lemma L57: `leo_cov`

Group: leo. Difficulty guess: easy. Uses: `leo_cov1` (L55_leo_cov1), `leo_cov2` (L56_leo_cov2).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Eq. (`eq:weighted-cover`) for a configuration: multiply the two coalition inequalities by `m-d0` and `d0` and add.

**Proof hint.** Split the sum in `leo_cov1` into types `< d0` and `= d0` (`Finset.sum_filter_add_sum_filter_not`; types are `≤ d0`). Multiply `leo_cov1` by `m - d0 ≥ 1` and `leo_cov2` by `d0`; for type `d0`, `(m-d0) lowS/(m-d0) = lowS` and `d0 · highS/d0 = highS`; `A = (m-d0) + d0(m-d0+1)`. `nlinarith`/`linarith` after `field_simp` on the type-`d0` terms. -/
theorem leo_cov {k m : ℕ} [NeZero k] (d0 : ℕ) (hd0 : 1 ≤ d0) (hm : d0 < m)
    (y : (Fin k × Fin m → ℝ) → Fin k × Fin m → ℝ) (hy : AdmissibleS leoS y) (H : Cfg k m)
    (hH : ∀ j, (H j).card ≤ d0) :
    Aval d0 m ≤ Aval d0 m * ∑ j ∈ univ.filter (fun j => (H j).card < d0),
        lowS (fun o => y (cfgProf H) (j, o)) (H j) / ((m : ℝ) - (H j).card) +
      ∑ j ∈ univ.filter (fun j => (H j).card = d0),
        (lowS (fun o => y (cfgProf H) (j, o)) (H j) + highS (fun o => y (cfgProf H) (j, o)) (H j)) := by
  have h55 := leo_cov1 d0 hm y hy H hH
  have h56 := leo_cov2 d0 hd0 hm y hy H hH
  have hdm : (0:ℝ) < (m:ℝ) - d0 := by
    have : (d0:ℝ) < m := by exact_mod_cast hm
    linarith
  have hd0r : (0:ℝ) < d0 := by exact_mod_cast (by omega : 0 < d0)
  have hcover : ∀ f : Fin k → ℝ, ∑ j, f j = ∑ j ∈ univ.filter (fun j => (H j).card < d0), f j
      + ∑ j ∈ univ.filter (fun j => (H j).card = d0), f j := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => (H j).card < d0)]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [mem_filter, mem_univ, true_and]
    have := hH j
    constructor <;> intro hh <;> omega
  rw [hcover] at h55
  have hE : ((m : ℝ) - d0) * ∑ j ∈ univ.filter (fun j => (H j).card = d0),
      lowS (fun o => y (cfgProf H) (j, o)) (H j) / ((m : ℝ) - (H j).card)
      = ∑ j ∈ univ.filter (fun j => (H j).card = d0), lowS (fun o => y (cfgProf H) (j, o)) (H j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : (H j).card = d0 := (mem_filter.1 hj).2
    rw [hj']
    have hne : (m : ℝ) - d0 ≠ 0 := hdm.ne'
    field_simp
  have hD : (d0 : ℝ) * ∑ j ∈ univ.filter (fun j => (H j).card = d0),
      highS (fun o => y (cfgProf H) (j, o)) (H j) / d0
      = ∑ j ∈ univ.filter (fun j => (H j).card = d0), highS (fun o => y (cfgProf H) (j, o)) (H j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hne : (d0 : ℝ) ≠ 0 := hd0r.ne'
    field_simp
  have h1 := mul_le_mul_of_nonneg_left h55 hdm.le
  have h2 := mul_le_mul_of_nonneg_left h56 hd0r.le
  rw [Finset.sum_add_distrib]
  unfold Aval
  linarith [h1, h2, hE, hD]

end Withholding.Skel
