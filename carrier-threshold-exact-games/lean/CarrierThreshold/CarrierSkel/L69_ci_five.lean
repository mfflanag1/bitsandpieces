import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsPad
import CarrierThreshold.CarrierSkel.DefsCases
import CarrierThreshold.CarrierSkel.L60_ci_six_hard
import CarrierThreshold.CarrierSkel.L15_slack_facts
import CarrierThreshold.CarrierSkel.L64_padAlloc_mem_core
import CarrierThreshold.CarrierSkel.L65_exact_padGame
import CarrierThreshold.CarrierSkel.L66_carrierDiffs_pad
import CarrierThreshold.CarrierSkel.L67_etaSet_pad
import CarrierThreshold.CarrierSkel.L68_padSet_facts

/-!
# Lemma L69: `ci_five`

Group: pad. Difficulty guess: medium. Uses: `ci_six_hard` (L60_ci_six_hard), `slack_facts` (L15_slack_facts), `padAlloc_mem_core` (L64_padAlloc_mem_core), `exact_padGame` (L65_exact_padGame), `carrierDiffs_pad` (L66_carrierDiffs_pad), `etaSet_pad` (L67_etaSet_pad), `padSet_facts` (L68_padSet_facts).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Theorem 1 for five players, split `(3,2)`: pad one null player into `P` and use the `(3,3)` case
(note.md Assembly, l. 110–112).

**Proof hint.** Let `h : 5 ≤ 6`. `ci_six_hard` applies to `padGame h w` (`exact_padGame`), `padAlloc ψ`
(`padAlloc_mem_core`, `w ∅ = 0` by `slack_facts`) and `padSet h S` (card `3`, `padSet_facts`).
Rewrite with `carrierDiffs_pad` and `etaSet_pad` (`unfold CI`). -/
theorem ci_five {w : Finset (Fin 5) → ℝ} (hw : Exact w) {ψ : Fin 5 → ℝ} (hψ : ψ ∈ Core w)
    {S : Finset (Fin 5)} (hS : S.card = 3) : CI w ψ S := by
  have h56 : (5 : ℕ) ≤ 6 := by norm_num
  have hw0 : w ∅ = 0 := by
    obtain ⟨x0, -, h0⟩ := hw ∅
    rw [← h0]
    simp
  have h6 := ci_six_hard (exact_padGame h56 hw) ((padAlloc_mem_core h56 hw0 ψ).2 hψ)
    (Or.inl ((padSet_facts h56 S).1.trans hS))
  unfold CI at h6 ⊢
  rw [etaSet_pad h56 hw0, carrierDiffs_pad] at h6
  exact h6

end CarrierSkel
