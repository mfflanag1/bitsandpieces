import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L08: `sortedUpR_indep`

Group: realgen. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L08_sortedUpR_indep.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- The sorted vector does not depend on the enumeration of the players.

**Proof hint.** Put `g = y ∘ e.symm`, `σ = e.trans e'.symm` as a permutation of `Fin n` (`Equiv.Perm`), so `y ∘ e'.symm = g ∘ σ'` for `σ' := e'.symm.trans e` (check with `funext`, `Equiv.apply_symm_apply`). Then `upR (y ∘ e'.symm) = g ∘ (σ' * Tuple.sort (g ∘ σ'))` and `upR g = g ∘ Tuple.sort g` are both monotone (`Tuple.monotone_sort`), so they are equal by `Tuple.unique_monotone`. -/
theorem sortedUpR_indep {ι : Type*} [Fintype ι] {n : ℕ} (e e' : ι ≃ Fin n) (y : ι → ℝ) :
    sortedUpR e y = sortedUpR e' y := by
  -- g = y ∘ e.symm; the sorted vector of y ∘ e'.symm is g ∘ π for a permutation π
  set π : Equiv.Perm (Fin n) := (Tuple.sort (y ∘ e'.symm)).trans (e'.symm.trans e) with hπ
  have hA : upR (y ∘ e'.symm) = (y ∘ e.symm) ∘ ⇑π := by
    funext j
    simp [upR, hπ]
  have hmono : Monotone ((y ∘ e.symm) ∘ ⇑π) := by
    rw [← hA]; exact Tuple.monotone_sort _
  have hmono' : Monotone ((y ∘ e.symm) ∘ ⇑(Tuple.sort (y ∘ e.symm))) := Tuple.monotone_sort _
  show upR (y ∘ e.symm) = upR (y ∘ e'.symm)
  rw [hA]
  exact Tuple.unique_monotone hmono' hmono

end TriMarket.Gaps
