import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L13_ract_facts
import CoalitionSize.Coalition.L15_sum_symAvg
import CoalitionSize.Coalition.L11_symGroup_card_pos

/-!
# Coalition skeleton lemma L17: `symAvg_dp`

Group: sym. Difficulty guess: medium. Uses: ract_facts, sum_symAvg, symGroup_card_pos.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L17_symAvg_dp.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

set_option linter.constructorNameAsVariable false

/-- P9 Lemma 5.2, second part: averaging preserves `s`-destruction-proofness.

**Proof hint.** As the `dp` field of `avg_admissible` in withholding `FiniteObstruction.lean`: `rw [sum_symAvg, sum_symAvg, mul_le_mul_iff_right₀ (inv_pos.2 (Nat.cast_pos.2 symGroup_card_pos))]`, `Finset.sum_le_sum`; for each `p` use `(ract_facts ..).2` to write `ract (b - δ) = ract b - ract δ` and apply `h` with coalition `S.map p.2.symm.toEmbedding` (`Finset.card_map`), withdrawals `ract p.1 p.2 δ` (zero outside the mapped coalition: `Finset.mem_map`, `σ.symm (σ j) = j`). -/
theorem symAvg_dp {s : ℕ} {y : RProfile → Fin 5 → ℝ} (h : DP s y) : DP s (symAvg y) := by
  intro b δ S hb hS hδ hout
  rw [sum_symAvg, sum_symAvg, mul_le_mul_iff_right₀ (inv_pos.2 (Nat.cast_pos.2 symGroup_card_pos))]
  apply Finset.sum_le_sum
  intro p _
  rw [(ract_facts p.1 p.2 b δ).2]
  exact h _ _ _ ((ract_facts p.1 p.2 b 0).1 hb) (by rw [Finset.card_map]; exact hS)
    (fun i r => hδ _ _)
    (fun i hi r => hout (p.2 i) (fun hmem => hi (Finset.mem_map.2 ⟨p.2 i, hmem, by simp⟩)) (p.1.symm r))

end Coalition
