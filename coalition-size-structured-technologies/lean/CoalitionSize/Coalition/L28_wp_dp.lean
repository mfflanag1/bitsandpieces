import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L08_F_nonneg

/-!
# Coalition skeleton lemma L28: `wp_dp`

-/

namespace Coalition

open Finset Filter Topology

/-- Withholding-proofness implies destruction-proofness (note.tex l. 136), since `F(δ_S) ≥ 0`.

**Proof hint.** `intro b δ S hb hS hδ hout`; `have := h b δ S hb hS hδ hout`; `F_nonneg (fun r => Finset.sum_nonneg fun i _ => (hδ i r).1)` (unfold `agg`); `linarith`. -/
theorem wp_dp {s : ℕ} {y : RProfile → Fin 5 → ℝ} (h : WP s y) : DP s y := by
  intro b δ S hb hS hδ hout
  have h1 := h b δ S hb hS hδ hout
  have h2 : 0 ≤ F (agg δ S) :=
    F_nonneg (fun r => Finset.sum_nonneg fun i _ => (hδ i r).1)
  linarith

end Coalition
