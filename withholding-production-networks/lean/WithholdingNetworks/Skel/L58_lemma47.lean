import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier
import WithholdingNetworks.Skel.L47_hierarchy
import WithholdingNetworks.Skel.L57_leo_cov
import WithholdingNetworks.Skel.L52_cfgProf_raise
import WithholdingNetworks.Skel.L53_leoS_cfg
import WithholdingNetworks.Skel.L50_ET_eq
import WithholdingNetworks.Skel.L51_Tcal_le

/-!
# Lemma L58: `lemma47`

Group: leo. Difficulty guess: medium. Uses: `hierarchy` (L47_hierarchy), `leo_cov` (L57_leo_cov), `cfgProf_raise` (L52_cfgProf_raise), `leoS_cfg` (L53_leoS_cfg), `ET_eq` (L50_ET_eq), `Tcal_le` (L51_Tcal_le).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- **Lemma 4.7** (`lem:weighted-hierarchy`, l. 1112–1128): every admissible rule for the Leontief technology on `k` resources with `m` single-resource owners per resource has factor `κ ≥ A/((1+α)𝒯)`, and `𝒯 ≤ m[1 + d0 e^{-kp_0}]`.

**Proof hint.** Apply `hierarchy` with `x H j o = y (cfgProf H) (j,o)`, `Q = 0`, `c = 0`, `Tf = Tv`. Coverage: `leo_cov` (add `0 * 0`). DP: `cfgProf_raise` and `hy.dp` with `a = 1 ≤ m`. Budget: `Fintype.sum_prod_type` and `hf` with `leoS_cfg`. `max (1+α) 0 = 1+α`, `ET_eq`, then divide by `(1+α)𝒯 > 0` (`Tcal_le`, `div_le_iff₀`). The second claim is `Tcal_le`. -/
theorem lemma47 {k m : ℕ} [NeZero k] (d0 : ℕ) (hd0 : 1 ≤ d0) (hm : d0 < m) (hk : 2 ≤ k) (α : ℝ)
    (hα : 0 < α) (y : (Fin k × Fin m → ℝ) → Fin k × Fin m → ℝ) (κ : ℝ)
    (hy : AdmissibleS leoS y) (hf : FactorS leoS y κ) :
    Aval d0 m / ((1 + α) * Tcal d0 m k (Aval d0 m / α)) ≤ κ ∧
      Tcal d0 m k (Aval d0 m / α) ≤ m * (1 + d0 * Real.exp (-((k : ℝ) * ph d0 (Aval d0 m / α) 0))) := by
  have hm1 : 1 ≤ m := by omega
  have hnn : ∀ G : Cfg k m, ∀ p, 0 ≤ cfgProf G p := fun G p => by
    unfold cfgProf; split_ifs <;> positivity
  have hA : 0 < Aval d0 m := by
    unfold Aval
    have h1 : (d0 : ℝ) + 1 ≤ m := by exact_mod_cast hm
    have h2 : (0 : ℝ) ≤ d0 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ d0 + 1)]
  have hlam : 0 < Aval d0 m / α := div_pos hA hα
  have hcovH : ∀ H : Cfg k m, (∀ j, (H j).card ≤ d0) →
      Aval d0 m ≤ Aval d0 m * ∑ j ∈ univ.filter (fun j => (H j).card < d0),
          lowS ((fun H j o => y (cfgProf H) (j, o)) H j) (H j) / ((m : ℝ) - (H j).card) +
        ∑ j ∈ univ.filter (fun j => (H j).card = d0),
          (lowS ((fun H j o => y (cfgProf H) (j, o)) H j) (H j)
            + highS ((fun H j o => y (cfgProf H) (j, o)) H j) (H j)) + 0 * (fun _ => (0 : ℝ)) H := by
    intro H hH
    have h := leo_cov d0 hd0 hm y hy H hH
    simp only [zero_mul, add_zero]
    exact h
  have hdp : ∀ (H : Cfg k m) (j : Fin k) (o : Fin m), o ∉ H j →
      (fun H j o => y (cfgProf H) (j, o)) H j o ≤ (fun H j o => y (cfgProf H) (j, o)) (raise H j o) j o := by
    intro H j o ho
    show y (cfgProf H) (j, o) ≤ y (cfgProf (raise H j o)) (j, o)
    have hmain := cfgProf_raise hm1 H j o ho
    have hval : cfgProf (raise H j o) (j, o) = (m : ℝ) := by simp [cfgProf, raise]
    have h1 : (1 : ℝ) ≤ cfgProf (raise H j o) (j, o) := by
      rw [hval]; exact_mod_cast hm1
    have := hy.dp (cfgProf (raise H j o)) (hnn _) (j, o) 1 zero_le_one h1
    rw [hmain.2]
    exact this
  have hbud : ∀ H : Cfg k m, (∀ j, (H j).card ≤ d0) →
      ∑ j, ∑ o, (fun H j o => y (cfgProf H) (j, o)) H j o + (fun _ => (0 : ℝ)) H ≤ κ * Tv H := by
    intro H _
    show ∑ j, ∑ o, y (cfgProf H) (j, o) + 0 ≤ κ * Tv H
    rw [add_zero, ← Fintype.sum_prod_type]
    have h := hf (cfgProf H) (hnn H)
    rw [leoS_cfg hm1 H] at h
    exact h
  have hH := hierarchy d0 m hm α hα (fun H j o => y (cfgProf H) (j, o)) (fun _ => (0 : ℝ))
    (Tv (k := k) (m := m)) 0 κ le_rfl (fun H j o => hy.nonneg (cfgProf H) (hnn H) (j, o))
    (fun _ => le_rfl) hcovH hdp hbud
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 + α), ET_eq d0 m hm _ hlam] at hH
  have hTpos : 0 < Tcal d0 m k (Aval d0 m / α) := by
    have := (Tcal_le (k := k) d0 m hm _ hlam).1
    have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    linarith
  refine ⟨?_, (Tcal_le (k := k) d0 m hm _ hlam).2⟩
  rw [div_le_iff₀ (mul_pos (by linarith) hTpos)]
  linarith [hH]

end Withholding.Skel
