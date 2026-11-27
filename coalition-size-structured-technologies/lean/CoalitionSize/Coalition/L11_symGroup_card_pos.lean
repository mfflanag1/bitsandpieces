import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L03_coll_one_mul

/-!
# Coalition skeleton lemma L11: `symGroup_card_pos`

-/

namespace Coalition

open Finset Filter Topology

/-- The relabelling group is nonempty.

**Proof hint.** `Finset.card_pos.mpr ⟨(1, 1), _⟩`; membership: `Finset.mem_product`, `collSet`, `Finset.mem_filter`, `coll_one_mul.1` (`1 ∈ collSet` is also `by decide`; do not `decide` membership in `symGroup` itself: it enumerates `Equiv.Perm (Fin 5)` and times out). -/
theorem symGroup_card_pos : 0 < symGroup.card := by
  apply Finset.card_pos.mpr
  refine ⟨(1, 1), ?_⟩
  unfold symGroup collSet
  rw [mem_product, mem_filter]
  exact ⟨⟨mem_univ _, coll_one_mul.1⟩, mem_univ _⟩

end Coalition
