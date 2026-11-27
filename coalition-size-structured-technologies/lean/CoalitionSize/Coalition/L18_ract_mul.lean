import CoalitionSize.Coalition.Defs

/-!
# Coalition skeleton lemma L18: `ract_mul`

-/

namespace Coalition

open Finset Filter Topology

/-- Relabelling twice is relabelling by the product.

**Proof hint.** (1) `funext j r; simp [ract, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]` (`(g * h).symm r = h.symm (g.symm r)`). (2) `rfl` or `simp [Equiv.Perm.mul_def]`. -/
theorem ract_mul (g h : Equiv.Perm (Fin 7)) (σ τ : Equiv.Perm (Fin 5)) (b : RProfile) (i : Fin 5) :
    ract g σ (ract h τ b) = ract (g * h) (τ * σ) b ∧ σ.symm (τ.symm i) = (τ * σ).symm i := by
  refine ⟨?_, rfl⟩
  funext j r
  rfl

end Coalition
