import CoalitionSize.Coalition.Defs

/-!
# Coalition skeleton lemma L15: `sum_symAvg`

Group: sym. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L15_sum_symAvg.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- Coalition payments of the averaged rule are averages of coalition payments of relabelled profiles.

**Proof hint.** As `sum_avg` in withholding `FiniteObstruction.lean`: `simp only [symAvg, ← Finset.mul_sum]`, `congr 1`, `Finset.sum_comm`, then for each `p` `Finset.sum_map` (the sum over `S.map σ⁻¹` of `f j` is the sum over `S` of `f (σ⁻¹ i)`). -/
theorem sum_symAvg (y : RProfile → Fin 5 → ℝ) (b : RProfile) (S : Finset (Fin 5)) :
    ∑ i ∈ S, symAvg y b i =
      (symGroup.card : ℝ)⁻¹ * ∑ p ∈ symGroup, ∑ j ∈ S.map p.2.symm.toEmbedding, y (ract p.1 p.2 b) j := by
  unfold symAvg
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (fun t : ℝ => (symGroup.card : ℝ)⁻¹ * t) ?_
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finset.sum_map, Equiv.coe_toEmbedding]

end Coalition
