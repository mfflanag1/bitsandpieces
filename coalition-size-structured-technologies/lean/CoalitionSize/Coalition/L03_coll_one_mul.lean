import CoalitionSize.Coalition.Defs

/-!
# Coalition skeleton lemma L03: `coll_one_mul`

-/

namespace Coalition

open Finset Filter Topology

/-- The identity is a collineation and collineations are closed under composition.

**Proof hint.** (1) `decide` (or `fun l => ⟨l, fun r => rfl⟩`). (2) For `l`, `hh l` gives `l₁` with `onLine l₁ (h r) = onLine l r`; `hg l₁` gives `l₂` with `onLine l₂ (g r') = onLine l₁ r'`; then `onLine l₂ ((g * h) r) = onLine l₂ (g (h r)) = onLine l₁ (h r) = onLine l r` (`Equiv.Perm.mul_apply`). -/
theorem coll_one_mul : FanoK3.IsColl 1 ∧
    ∀ g h : Equiv.Perm (Fin 7), FanoK3.IsColl g → FanoK3.IsColl h → FanoK3.IsColl (g * h) := by
    refine ⟨fun l => ⟨l, fun r => rfl⟩, ?_⟩
    intro g h hg hh l
    obtain ⟨l₁, hl₁⟩ := hh l
    obtain ⟨l₂, hl₂⟩ := hg l₁
    refine ⟨l₂, fun r => ?_⟩
    rw [Equiv.Perm.mul_apply, hl₂, hl₁]

end Coalition
