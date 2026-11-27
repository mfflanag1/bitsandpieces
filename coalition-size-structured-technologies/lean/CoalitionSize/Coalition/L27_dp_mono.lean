import CoalitionSize.Coalition.Defs

/-!
# Coalition skeleton lemma L27: `dp_mono`

Group: bridge. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L27_dp_mono.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- `t`-destruction-proofness implies `s`-destruction-proofness for `s ≤ t`.

**Proof hint.** `fun b δ S hb hS => h b δ S hb (hS.trans hst)`. -/
theorem dp_mono {s t : ℕ} (hst : s ≤ t) {y : RProfile → Fin 5 → ℝ} (h : DP t y) : DP s y := by
  intro b δ S hb hS hδ hout
  exact h b δ S hb (hS.trans hst) hδ hout

end Coalition
