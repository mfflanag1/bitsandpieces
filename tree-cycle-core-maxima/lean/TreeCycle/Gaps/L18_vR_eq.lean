import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L18: `vR_eq`

Group: realtri. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L18_vR_eq.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- The real coalition function of a rational market is the cast of the rational one.

**Proof hint.** `unfold Market.vR Market.v`; `Finset.comp_sup'_eq_sup'_comp` (alias of `Finset.apply_sup'_eq_sup'_comp`) with `f = (Rat.cast : ℚ → ℝ)` and `Rat.cast_max` (cast is monotone: `Rat.cast_mono.map_max`), and `Rat.cast_sum` (`push_cast`). -/
theorem vR_eq {J : Type*} [Fintype J] [DecidableEq J] (M : Market J) (S : Finset (Player J)) :
    M.vR S = (M.v S : ℝ) := by
  classical
  unfold Market.vR Market.v
  have h := Finset.apply_sup'_eq_sup'_comp (s := matchingsIn S) ⟨∅, empty_mem_matchingsIn S⟩
    (f := fun P : Finset (Team J) => ∑ t ∈ P, M.worth t)
    (fun x : ℚ => (x : ℝ)) (fun x y => Rat.cast_max x y)
  rw [h]
  simp only [Function.comp_def, Rat.cast_sum]

end TriMarket.Gaps
