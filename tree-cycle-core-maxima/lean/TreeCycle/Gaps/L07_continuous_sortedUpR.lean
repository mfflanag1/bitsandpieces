import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L06_upR_lipschitz

/-!
# Gaps lemma L07: `continuous_sortedUpR`

Group: realgen. Difficulty guess: medium. Uses: `upR_lipschitz` (L06_upR_lipschitz).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L07_continuous_sortedUpR.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Each coordinate of the sorted vector is a continuous function of the payoff vector.

**Proof hint.** Use `Metric.continuous_iff` (or `LipschitzWith.continuous` with `LipschitzWith.of_dist_le_mul`): for `y y'`, `|y (e.symm i) - y' (e.symm i)| ≤ dist y y'` (`dist_le_pi_dist`, `Real.dist_eq`), so `upR_lipschitz` with `ε = dist y y'` gives `dist (sortedUpR e y k) (sortedUpR e y' k) ≤ dist y y'` (`sortedUpR` unfolds to `upR (y ∘ e.symm)`). -/
theorem continuous_sortedUpR {ι : Type*} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n) (k : Fin n) :
    Continuous fun y : ι → ℝ => sortedUpR e y k := by
  refine Metric.continuous_iff.2 fun b ε hε => ⟨ε, hε, fun a hab => ?_⟩
  have hlip : dist (sortedUpR e a k) (sortedUpR e b k) ≤ dist a b := by
    rw [Real.dist_eq]
    apply upR_lipschitz (ε := dist a b)
    intro i
    have := dist_le_pi_dist a b (e.symm i)
    rwa [Real.dist_eq] at this
  exact lt_of_le_of_lt hlip hab

end TriMarket.Gaps
