import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L15_sum_qp
import WithholdingNetworks.Skel.L19_g_hasDeriv
import WithholdingNetworks.Skel.L20_g_facts
import WithholdingNetworks.Skel.L13_r_cont

/-!
# Lemma L21: `integral_budget`

Group: forms. Difficulty guess: hard. Uses: `sum_qp` (L15_sum_qp), `g_hasDeriv` (L19_g_hasDeriv), `g_facts` (L20_g_facts), `r_cont` (L13_r_cont).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Eq. (`prod:integral`): `∫_0^η Σ_i r_i^q dq ≤ ∫_0^η Z dq + T`.

**Proof hint.** Paper l. 866–871. Pointwise `Σ_i r_i = Σ_i q p_i + (1-q) Σ_i m_i = (Z - g) + (1-q)Σ m` (`sum_qp`, `sum_add_distrib`, `mul_sum`). With `G q = (1-q) g q`, `HasDerivAt G (-g q - (1-q) Σ_i m_i) q` (`g_hasDeriv`, `HasDerivAt.mul`), so `Σ r = Z - 2g - G'`. Integrate: `intervalIntegral.integral_eq_sub_of_hasDerivAt` gives `∫ G' = G η - G 0 = (1-η) g η - T` (`g_facts`). Hence `∫ Σ r = ∫ Z - 2∫ g + T - (1-η) g η ≤ ∫ Z + T` since `g ≥ 0` on `[0,η]` (`intervalIntegral.integral_nonneg`). Integrability from `r_cont` (`Continuous.intervalIntegrable`; `continuous_finset_sum`). -/
theorem integral_budget {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∫ q in (0 : ℝ)..η, ∑ i, rq φ b i q ≤ (∫ q in (0 : ℝ)..η, ∑ i, zq φ b i q) + Tg φ b := by
  have hg0 := (g_facts φ hb).1
  have hgnn := (g_facts φ hb).2
  have hwt : ∀ s S : Finset ι, Continuous (fun q : ℝ => wt s S q) := fun s S => by
    unfold wt
    fun_prop
  have hgc : Continuous (gq φ b) := by
    unfold gq
    exact continuous_finset_sum _ fun P _ => (hwt _ P).mul continuous_const
  have hMc : Continuous (fun x => ∑ i, mq φ b i x) :=
    continuous_finset_sum _ fun i _ => (r_cont φ b i).2.2.2.1
  have hZc : Continuous (fun x => ∑ i, zq φ b i x) :=
    continuous_finset_sum _ fun i _ => (r_cont φ b i).2.1
  have hcf : Continuous (fun x => -(gq φ b x) - (1 - x) * ∑ i, mq φ b i x) :=
    hgc.neg.sub ((continuous_const.sub continuous_id).mul hMc)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) η,
      HasDerivAt (fun x => (1 - x) * gq φ b x) (-(gq φ b x) - (1 - x) * ∑ i, mq φ b i x) x := by
    intro x _
    have h := ((hasDerivAt_id' x).const_sub 1).mul (g_hasDeriv φ b x)
    refine h.congr_deriv ?_
    ring
  have iZ : IntervalIntegrable (fun x => ∑ i, zq φ b i x) MeasureTheory.volume 0 η := hZc.intervalIntegrable _ _
  have ig : IntervalIntegrable (fun x => gq φ b x) MeasureTheory.volume 0 η := hgc.intervalIntegrable _ _
  have ifp : IntervalIntegrable (fun x => -(gq φ b x) - (1 - x) * ∑ i, mq φ b i x) MeasureTheory.volume 0 η :=
    hcf.intervalIntegrable _ _
  have iZg : IntervalIntegrable (fun x => ∑ i, zq φ b i x - 2 * gq φ b x) MeasureTheory.volume 0 η :=
    iZ.sub (ig.const_mul 2)
  have hFTC : ∫ x in (0 : ℝ)..η, (-(gq φ b x) - (1 - x) * ∑ i, mq φ b i x)
      = (1 - η) * gq φ b η - (1 - 0) * gq φ b 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ifp
  rw [hg0] at hFTC
  have hpt : ∀ x : ℝ, ∑ i, rq φ b i x
      = ∑ i, zq φ b i x - 2 * gq φ b x - (-(gq φ b x) - (1 - x) * ∑ i, mq φ b i x) := by
    intro x
    have hs := sum_qp φ hb x
    have hsplit : ∑ i, rq φ b i x = (∑ i, x * pq φ b i x) + (1 - x) * ∑ i, mq φ b i x := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold rq
      ring
    rw [hsplit, hs]
    ring
  have hint_eq : ∫ x in (0 : ℝ)..η, ∑ i, rq φ b i x
      = ∫ x in (0 : ℝ)..η, (∑ i, zq φ b i x - 2 * gq φ b x - (-(gq φ b x) - (1 - x) * ∑ i, mq φ b i x)) :=
    intervalIntegral.integral_congr fun x _ => hpt x
  have hsplit : ∫ x in (0 : ℝ)..η, (∑ i, zq φ b i x - 2 * gq φ b x - (-(gq φ b x) - (1 - x) * ∑ i, mq φ b i x))
      = (∫ x in (0 : ℝ)..η, ∑ i, zq φ b i x) - 2 * (∫ x in (0 : ℝ)..η, gq φ b x)
        - ∫ x in (0 : ℝ)..η, (-(gq φ b x) - (1 - x) * ∑ i, mq φ b i x) := by
    rw [intervalIntegral.integral_sub iZg ifp, intervalIntegral.integral_sub iZ (ig.const_mul 2),
      intervalIntegral.integral_const_mul]
  have hG : 0 ≤ ∫ x in (0 : ℝ)..η, gq φ b x :=
    intervalIntegral.integral_nonneg hη0.le (fun x hx => hgnn x hx.1 (hx.2.trans hη1))
  have hge : 0 ≤ (1 - η) * gq φ b η := mul_nonneg (by linarith) (hgnn η hη0.le hη1)
  rw [hint_eq, hsplit, hFTC]
  linarith

end Withholding.Skel
