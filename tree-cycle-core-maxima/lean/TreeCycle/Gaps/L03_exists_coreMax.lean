import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L03: `exists_coreMax`

Group: realgen. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L03_exists_coreMax.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Core maxima exist on a nonempty compact set (paper l. 300–301: `H_i = max{p_i : p ∈ core}`).

**Proof hint.** `obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne (continuous_apply i).continuousOn`; take `h = p i`; `hmax : IsMaxOn _ K p` unfolds (`isMaxOn_iff`) to `∀ y ∈ K, y i ≤ p i`. -/
theorem exists_coreMax {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} (hK : IsCompact K)
    (hne : K.Nonempty) (i : ι) : ∃ h, IsCoreMaxIn K i h := by
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne (continuous_apply i).continuousOn
  exact ⟨p i, ⟨p, hp, rfl⟩, fun y hy => isMaxOn_iff.mp hmax y hy⟩

end TriMarket.Gaps
