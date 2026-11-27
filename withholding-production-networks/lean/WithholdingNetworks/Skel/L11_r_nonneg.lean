import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L04_cap_facts
import WithholdingNetworks.Skel.L03_wt_facts

/-!
# Lemma L11: `r_nonneg`

Group: forms. Difficulty guess: easy. Uses: `cap_facts` (L04_cap_facts), `wt_facts` (L03_wt_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- `r_i^q ≥ 0` for `q ∈ [0,1]`.

**Proof hint.** Every summand of `pq` and `mq` is a nonnegative weight times a nonnegative number: `capC ≥ 0` (`cap_facts`) and `Fm(b_S + b_i) - Fm(b_S) ≥ 0` (`F_mono`, `b i ≥ 0`). -/
theorem r_nonneg {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) (i : ι) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ rq φ b i q := by
  have hwt : ∀ S : Finset ι, 0 ≤ wt (univ.erase i) S q := fun S => by
    unfold wt
    exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)
  have hT0 : 0 ≤ Tg φ b := by
    unfold Tg
    exact F_nonneg φ.toTech (fun e => by
      simp only [agg, Finset.sum_apply]
      exact sum_nonneg fun h _ => hb h e)
  have hcap : ∀ S j, 0 ≤ capC φ b (Wsel φ b S) j := fun S j =>
    le_min (by unfold dot; exact sum_nonneg fun e _ => mul_nonneg (φ.nonneg _ e) (hb j e)) hT0
  have hpq : 0 ≤ pq φ b i q := by
    unfold pq
    exact sum_nonneg fun S _ => mul_nonneg (hwt S) (hcap S i)
  have hmq : 0 ≤ mq φ b i q := by
    unfold mq
    refine sum_nonneg fun S _ => mul_nonneg (hwt S) ?_
    have h1 : Fm φ (aggS b S) ≤ Fm φ (aggS b S + b i) :=
      F_mono φ.toTech (x := aggS b S) (y := aggS b S + b i)
        (fun e => by simp only [aggS, Finset.sum_apply, Pi.add_apply]; linarith [hb i e])
    linarith
  unfold rq
  exact add_nonneg (mul_nonneg hq0 hpq) (mul_nonneg (by linarith) hmq)

end Withholding.Skel
