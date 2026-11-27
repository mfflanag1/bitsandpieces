import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L21_mem_coreR_iff
import TreeCycle.Gaps.L23_tri_core_diagR
import TreeCycle.Gaps.L25_tri_stepR

/-!
# Gaps lemma L28: `tri_ub12R`

Group: realtri. Difficulty guess: easy. Uses: `mem_coreR_iff` (L21_mem_coreR_iff), `tri_core_diagR` (L23_tri_core_diagR), `tri_stepR` (L25_tri_stepR).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L28_tri_ub12R.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Upper bounds of `prop:rho-triangle`, sectors 2 and 3, over `ℝ` (real copy of `tri_ub12`).

**Proof hint.** Copy the proof of `tri_ub12` (L18) with the `R` lemmas. -/
theorem tri_ub12R {q : ℕ} {p : Player (Lab q) → ℝ} (hp : p ∈ (Mq q).coreR) (t : Lab q) :
    p (1, t) ≤ 1 ∧ p (2, t) ≤ 1 := by
  have hnn := ((mem_coreR_iff _ p).mp hp).1
  obtain ⟨hL, hR, -⟩ := tri_core_diagR hp
  rcases t with s | k | k
  · have h := hL s
    constructor <;> linarith [hnn (0, Lab.L s), hnn (1, Lab.L s), hnn (2, Lab.L s)]
  · have hs := (tri_stepR hp k).2
    have h := hL k.succ
    constructor <;> linarith [hnn (0, Lab.L k.succ), hnn (1, Lab.L k.succ), hnn (2, Lab.L k.succ),
      hnn (0, Lab.L 0), hnn (2, Lab.R k), hnn (1, Lab.O k), hnn (2, Lab.O k)]
  · have h := hR k
    constructor <;> linarith [hnn (0, Lab.R k), hnn (1, Lab.R k), hnn (2, Lab.R k)]

end TriMarket.Gaps
