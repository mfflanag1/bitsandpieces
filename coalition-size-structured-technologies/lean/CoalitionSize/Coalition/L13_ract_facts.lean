import CoalitionSize.Coalition.Defs

/-!
# Coalition skeleton lemma L13: `ract_facts`

-/

namespace Coalition

open Finset Filter Topology

/-- Relabelling preserves the box domain and commutes with subtraction.

**Proof hint.** (1) `fun i r => hb _ _` after `unfold ract`. (2) `rfl` (or `funext i r; rfl`). -/
theorem ract_facts (g : Equiv.Perm (Fin 7)) (σ : Equiv.Perm (Fin 5)) (b δ : RProfile) :
    (InBox b → InBox (ract g σ b)) ∧ ract g σ (b - δ) = ract g σ b - ract g σ δ :=
  ⟨fun hb i r => hb (σ i) (g.symm r), rfl⟩

end Coalition
