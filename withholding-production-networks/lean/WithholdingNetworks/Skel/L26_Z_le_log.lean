import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L25_mgf_bound
import WithholdingNetworks.Skel.L03_wt_facts
import WithholdingNetworks.Skel.L04_cap_facts

/-!
# Lemma L26: `Z_le_log`

Group: forms. Difficulty guess: medium. Uses: `mgf_bound` (L25_mgf_bound), `wt_facts` (L03_wt_facts), `cap_facts` (L04_cap_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Eq. (`prod:chernoff`) in the sharper form `α Z(q) ≤ T (log K + λ)` (the paper's `+1` from integrating the tail is not needed).

**Proof hint.** `Σ_i zq_i = T · Σ_P wt P ρ_P` with `ρ_P = Σ_i capC (Wsel P) i / T` (`sum_comm`, `mul_sum`, `T > 0`). Jensen for `exp` (`ConvexOn.map_sum_le convexOn_exp`, weights `wt_facts`): `exp(α Σ_P wt P ρ_P) ≤ Σ_P wt P exp(α ρ_P) ≤ K e^λ` (`mgf_bound`). Take logs (`Real.le_log_iff_exp_le` / `Real.log_le_log`, `Real.log_mul`, `Real.log_exp`). `K ≥ 1`. -/
theorem Z_le_log {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) (hT : 0 < Tg φ b) (q lam : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hlam : 0 ≤ lam) :
    -Real.log (q + (1 - q) * Real.exp (-lam)) * ∑ i, zq φ b i q ≤
      Tg φ b * (Real.log φ.K + lam) := by
  have hβpos : 0 < q + (1 - q) * Real.exp (-lam) := by
    rcases lt_or_eq_of_le hq1 with h | h
    · have := mul_pos (by linarith : (0:ℝ) < 1 - q) (Real.exp_pos (-lam))
      linarith
    · rw [h]; norm_num
  have hK : (0:ℝ) < φ.K := by exact_mod_cast φ.pos
  have hwt : ∀ P : Finset ι, 0 ≤ wt univ P q := fun P => (wt_facts univ q hq0 hq1).1 P
  have hw1 : ∑ P ∈ (univ : Finset ι).powerset, wt univ P q = 1 := (wt_facts univ q hq0 hq1).2
  have hT0 : Tg φ b ≠ 0 := hT.ne'
  have hzsum : ∑ i, zq φ b i q = Tg φ b * ∑ P ∈ (univ : Finset ι).powerset,
      wt univ P q * ∑ i, capC φ b (Wsel φ b P) i / Tg φ b := by
    unfold zq
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [← Finset.sum_div, ← Finset.mul_sum]
    field_simp
  have hJ : Real.exp (-Real.log (q + (1 - q) * Real.exp (-lam)) *
      ∑ P ∈ (univ : Finset ι).powerset, wt univ P q * ∑ i, capC φ b (Wsel φ b P) i / Tg φ b) ≤
      ∑ P ∈ (univ : Finset ι).powerset, wt univ P q *
        Real.exp (-Real.log (q + (1 - q) * Real.exp (-lam)) * ∑ i, capC φ b (Wsel φ b P) i / Tg φ b) := by
    have h := (convexOn_exp).map_sum_le (t := (univ : Finset ι).powerset)
      (w := fun P => wt univ P q)
      (p := fun P => -Real.log (q + (1 - q) * Real.exp (-lam)) * ∑ i, capC φ b (Wsel φ b P) i / Tg φ b)
      (fun P _ => hwt P) hw1 (fun P _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h
    have e1 : ∑ P ∈ (univ : Finset ι).powerset, wt univ P q *
        (-Real.log (q + (1 - q) * Real.exp (-lam)) * ∑ i, capC φ b (Wsel φ b P) i / Tg φ b) =
        -Real.log (q + (1 - q) * Real.exp (-lam)) *
          ∑ P ∈ (univ : Finset ι).powerset, wt univ P q * ∑ i, capC φ b (Wsel φ b P) i / Tg φ b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [← e1]
    exact h
  have hX : -Real.log (q + (1 - q) * Real.exp (-lam)) *
      ∑ P ∈ (univ : Finset ι).powerset, wt univ P q * ∑ i, capC φ b (Wsel φ b P) i / Tg φ b ≤
      Real.log (φ.K * Real.exp lam) :=
    (Real.le_log_iff_exp_le (mul_pos hK (Real.exp_pos _))).2 (le_trans hJ (mgf_bound φ hb hT q lam hq0 hq1 hlam))
  rw [Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp] at hX
  rw [hzsum]
  calc -Real.log (q + (1 - q) * Real.exp (-lam)) * (Tg φ b *
        ∑ P ∈ (univ : Finset ι).powerset, wt univ P q * ∑ i, capC φ b (Wsel φ b P) i / Tg φ b)
      = Tg φ b * (-Real.log (q + (1 - q) * Real.exp (-lam)) *
        ∑ P ∈ (univ : Finset ι).powerset, wt univ P q * ∑ i, capC φ b (Wsel φ b P) i / Tg φ b) := by ring
    _ ≤ Tg φ b * (Real.log φ.K + lam) := mul_le_mul_of_nonneg_left hX hT.le

end Withholding.Skel
