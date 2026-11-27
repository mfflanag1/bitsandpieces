import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-! # Lemma L04: `coreMaxIn_unique` -/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- The core maximum of a player is unique.

**Proof hint.** Take the witness of `h₁` and the bound of `h₂`, and vice versa; `le_antisymm`. -/
theorem coreMaxIn_unique {ι : Type*} {K : Set (ι → ℝ)} {i : ι} {h h' : ℝ}
    (h₁ : IsCoreMaxIn K i h) (h₂ : IsCoreMaxIn K i h') : h = h' := by
  obtain ⟨⟨p, hp, hpi⟩, hle⟩ := h₁
  obtain ⟨⟨q, hq, hqi⟩, hle'⟩ := h₂
  have a := hle' p hp
  have b := hle q hq
  rw [hpi] at a
  rw [hqi] at b
  exact le_antisymm a b

end TriMarket.Gaps
