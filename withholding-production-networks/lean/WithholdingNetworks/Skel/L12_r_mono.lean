import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L03_wt_facts

/-!
# Lemma L12: `r_mono`

Group: forms. Difficulty guess: medium. Uses: `wt_facts` (L03_wt_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Proof of Theorem 4.1, admissibility: `r_i^q` is nondecreasing in the owner's own bundle.

**Proof hint.** Paper l. 834–839. For `S ⊆ univ.erase i`, `aggS (update b i a) S = aggS b S` (`Function.update_of_ne`), so `Wsel` is unchanged. `dot w a ≤ dot w (b i)` (`dot_mono`), `Tg (update b i a) ≤ Tg b` (`F_mono`; `agg (update b i a) = agg b - b i + a`, `agg_update'`), so `min` is monotone (`min_le_min`). `Fm(b_S + a) ≤ Fm(b_S + b_i)` by `F_mono`. Combine termwise with nonnegative weights. -/
theorem r_mono {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) (i : ι) (a : Fin d → ℝ) (ha : ∀ e, 0 ≤ a e)
    (hab : ∀ e, a e ≤ b i e) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    rq φ (Function.update b i a) i q ≤ rq φ b i q := by
  have hwt : ∀ S : Finset ι, 0 ≤ wt (univ.erase i) S q := fun S => by
    unfold wt
    exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)
  have hagg : ∀ S ∈ (univ.erase i).powerset,
      aggS (Function.update b i a) S = aggS b S := fun S hS =>
    Finset.sum_congr rfl fun h hh =>
      Function.update_of_ne (mem_erase.1 (mem_powerset.1 hS hh)).1 _ _
  have hwsel : ∀ S ∈ (univ.erase i).powerset,
      Wsel φ (Function.update b i a) S = Wsel φ b S := fun S hS => by
    unfold Wsel
    rw [hagg S hS]
  have hpt : ∀ e, agg (Function.update b i a) e ≤ agg b e := by
    intro e
    simp only [agg, Finset.sum_apply]
    apply Finset.sum_le_sum
    intro h _
    rcases eq_or_ne h i with rfl | hne
    · simpa using hab e
    · simp [Function.update_of_ne hne]
  have hTg : Tg φ (Function.update b i a) ≤ Tg φ b := F_mono φ.toTech hpt
  have hpq : pq φ (Function.update b i a) i q ≤ pq φ b i q := by
    unfold pq
    apply Finset.sum_le_sum
    intro S hS
    rw [hwsel S hS]
    refine mul_le_mul_of_nonneg_left ?_ (hwt S)
    unfold capC
    apply min_le_min
    · exact dot_mono (φ.nonneg _) (fun e => by simpa using hab e)
    · exact hTg
  have hmq : mq φ (Function.update b i a) i q ≤ mq φ b i q := by
    unfold mq
    apply Finset.sum_le_sum
    intro S hS
    rw [hagg S hS]
    refine mul_le_mul_of_nonneg_left ?_ (hwt S)
    have h1 : Fm φ (aggS b S + Function.update b i a i) ≤ Fm φ (aggS b S + b i) :=
      F_mono φ.toTech (fun e => by simp [hab e])
    linarith
  unfold rq
  exact add_le_add (mul_le_mul_of_nonneg_left hpq hq0) (mul_le_mul_of_nonneg_left hmq (by linarith))

end Withholding.Skel
