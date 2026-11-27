import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L04_cap_facts

/-!
# Lemma L30: `y_zero`

Group: forms. Difficulty guess: easy. Uses: `cap_facts` (L04_cap_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Theorem 4.1: profiles with `T = 0` receive zero.

**Proof hint.** With `T = 0`, `capC = min (dot ..) 0 = 0` (`cap_facts`), and `Fm(b_S + b_i) ≤ Fm(agg b) = 0` with `Fm ≥ 0` (`F_mono`, `F_nonneg`), so every marginal term vanishes. Hence `rq ≡ 0` (`Finset.sum_eq_zero`) and the integral is `0` (`intervalIntegral.integral_zero` after `funext`). -/
theorem y_zero {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) (j : ℕ) (hT : Tg φ b = 0) (i : ι) :
    yForms φ j b i = 0 := by
  have hcap0 : ∀ k : Fin φ.K, capC φ b k i = 0 := fun k =>
    le_antisymm ((cap_facts φ hb k i).2.1.trans hT.le) (cap_facts φ hb k i).1
  have hsub : ∀ S : Finset ι, S ⊆ univ.erase i → ∀ e, (aggS b S + b i) e ≤ agg b e := by
    intro S hS e
    have hi : i ∉ S := fun h => (Finset.mem_erase.1 (hS h)).1 rfl
    have heq : aggS b S + b i = aggS b (insert i S) := by
      unfold aggS; rw [Finset.sum_insert hi, add_comm]
    rw [heq]
    exact le_agg hb (insert i S) e
  have hx : ∀ S : Finset ι, S ⊆ univ.erase i → Fm φ (aggS b S + b i) = 0 := by
    intro S hS
    have h1 : Fm φ (aggS b S + b i) ≤ Tg φ b := F_mono φ.toTech (hsub S hS)
    have h0 : 0 ≤ Fm φ (aggS b S + b i) := F_nonneg φ.toTech (fun e => by
      simp only [aggS, Finset.sum_apply, Pi.add_apply]
      exact add_nonneg (Finset.sum_nonneg fun h _ => hb h e) (hb i e))
    exact le_antisymm (h1.trans hT.le) h0
  have hy : ∀ S : Finset ι, S ⊆ univ.erase i → Fm φ (aggS b S) = 0 := by
    intro S hS
    have h1 : Fm φ (aggS b S) ≤ Tg φ b := F_mono φ.toTech (le_agg hb S)
    have h0 : 0 ≤ Fm φ (aggS b S) := F_nonneg φ.toTech (fun e => by
      simp only [aggS, Finset.sum_apply]
      exact Finset.sum_nonneg fun h _ => hb h e)
    exact le_antisymm (h1.trans hT.le) h0
  have hp : ∀ q : ℝ, pq φ b i q = 0 := fun q =>
    Finset.sum_eq_zero fun S _ => by rw [hcap0, mul_zero]
  have hm : ∀ q : ℝ, mq φ b i q = 0 := fun q =>
    Finset.sum_eq_zero fun S hS => by
      rw [hx S (Finset.mem_powerset.1 hS), hy S (Finset.mem_powerset.1 hS)]
      ring
  have hrq : ∀ q : ℝ, rq φ b i q = 0 := fun q => by
    unfold rq; rw [hp q, hm q]; ring
  unfold yForms
  simp only [hrq, intervalIntegral.integral_zero, mul_zero]

end Withholding.Skel
