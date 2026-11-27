import CoalitionSize.Coalition.Defs

/-!
# Coalition skeleton lemma L13: `ract_facts`

Group: sym. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L13_ract_facts.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- Relabelling preserves the box domain and commutes with subtraction.

**Proof hint.** (1) `fun i r => hb _ _` after `unfold ract`. (2) `rfl` (or `funext i r; rfl`). -/
theorem ract_facts (g : Equiv.Perm (Fin 7)) (σ : Equiv.Perm (Fin 5)) (b δ : RProfile) :
    (InBox b → InBox (ract g σ b)) ∧ ract g σ (b - δ) = ract g σ b - ract g σ δ :=
  ⟨fun hb i r => hb (σ i) (g.symm r), rfl⟩

end Coalition
