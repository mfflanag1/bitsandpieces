import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-! # Lemma L03: `exists_coreMax` -/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Core maxima exist on a nonempty compact set (paper l. 300–301: `H_i = max{p_i : p ∈ core}`).

**Proof hint.** `obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne (continuous_apply i).continuousOn`; take `h = p i`; `hmax : IsMaxOn _ K p` unfolds (`isMaxOn_iff`) to `∀ y ∈ K, y i ≤ p i`. -/
theorem exists_coreMax {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} (hK : IsCompact K)
    (hne : K.Nonempty) (i : ι) : ∃ h, IsCoreMaxIn K i h := by
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne (continuous_apply i).continuousOn
  exact ⟨p i, ⟨p, hp, rfl⟩, fun y hy => isMaxOn_iff.mp hmax y hy⟩

end TriMarket.Gaps
