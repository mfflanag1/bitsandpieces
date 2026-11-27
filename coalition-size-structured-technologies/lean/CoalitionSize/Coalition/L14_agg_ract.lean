import CoalitionSize.Coalition.Defs

/-!
# Coalition skeleton lemma L14: `agg_ract`

-/

namespace Coalition

open Finset Filter Topology

/-- The coalition `σ⁻¹(S)` at the relabelled profile holds the relabelled aggregate of `S`.

**Proof hint.** `funext r; simp [agg, ract, Finset.sum_map]` (`σ (σ.symm i) = i`). -/
theorem agg_ract (g : Equiv.Perm (Fin 7)) (σ : Equiv.Perm (Fin 5)) (b : RProfile) (S : Finset (Fin 5)) :
    agg (ract g σ b) (S.map σ.symm.toEmbedding) = fun r => agg b S (g.symm r) := by
  funext r
  simp [agg, ract, Finset.sum_map]

end Coalition
