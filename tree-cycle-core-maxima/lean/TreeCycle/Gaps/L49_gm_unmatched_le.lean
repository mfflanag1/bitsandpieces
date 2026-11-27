import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L45_gm_sum_biUnion
import TreeCycle.Gaps.L47_gm_mem_core_iff

/-!
# Gaps lemma L49: `gm_unmatched_le`

Group: graph. Difficulty guess: easy. Uses: `gm_sum_biUnion` (L45_gm_sum_biUnion), `gm_mem_core_iff` (L47_gm_mem_core_iff).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L49_gm_unmatched_le.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Lemma `lem:partial`(i) (paper l. 333–354): unmatched players receive at most the shortfall.

**Proof hint.** Mirror `TriMarket.unmatched_le`: `Finset.sum_sdiff`, `gm_sum_biUnion` (2), and `worth t ≤ gpay p t` (`gm_mem_core_iff`). -/
theorem gm_unmatched_le {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] (M : GMarket V J) {P : Finset (V → J)} (hP : GIsMatching P)
    {p : V × J → ℝ} (hp : p ∈ M.core) :
    ∑ i ∈ univ \ P.biUnion gmembers, p i ≤ M.v univ - ∑ t ∈ P, M.worth t := by
  classical
  obtain ⟨_, hw, hsum⟩ := (gm_mem_core_iff M p).1 hp
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _), hsum, (gm_sum_biUnion p).2 P hP]
  have := Finset.sum_le_sum (fun t (_ : t ∈ P) => hw t)
  linarith

end TriMarket.Gaps
