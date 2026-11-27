import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L08_z_split
import WithholdingNetworks.Skel.L07_endpoint
import WithholdingNetworks.Skel.L03_wt_facts

/-!
# Lemma L09: `r_ge_z`

Group: forms. Difficulty guess: easy. Uses: `z_split` (L08_z_split), `endpoint` (L07_endpoint), `wt_facts` (L03_wt_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- `r_i^q ≥ z_i^q` (paper l. 857).

**Proof hint.** Rewrite `zq` by `z_split`; unfold `rq pq mq` and combine into one sum (`mul_sum`, `← sum_add_distrib`). Compare termwise (`sum_le_sum`): weights `≥ 0` (`wt_facts`), `1 - q ≥ 0`, and `endpoint` for `S ∌ i` (`mem_powerset`, `subset_erase` gives `i ∉ S`). -/
theorem r_ge_z {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    (b : ι → Fin d → ℝ) (i : ι) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    zq φ b i q ≤ rq φ b i q := by
  have hterm : ∀ S ∈ (univ.erase i).powerset,
      wt (univ.erase i) S q * (q * capC φ b (Wsel φ b S) i + (1 - q) * capC φ b (Wsel φ b (insert i S)) i)
        ≤ wt (univ.erase i) S q * (q * capC φ b (Wsel φ b S) i
            + (1 - q) * (Fm φ (aggS b S + b i) - Fm φ (aggS b S))) := by
    intro S hS
    have hiS : i ∉ S := fun h => (mem_erase.1 (mem_powerset.1 hS h)).1 rfl
    have hwt : 0 ≤ wt (univ.erase i) S q := by
      unfold wt
      exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)
    have h1q : 0 ≤ 1 - q := by linarith
    have hE := mul_le_mul_of_nonneg_left (endpoint φ b i S hiS) h1q
    exact mul_le_mul_of_nonneg_left (by linarith) hwt
  rw [z_split φ b i q]
  refine le_trans (sum_le_sum hterm) (le_of_eq ?_)
  unfold rq pq mq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  ring

end Withholding.Skel
