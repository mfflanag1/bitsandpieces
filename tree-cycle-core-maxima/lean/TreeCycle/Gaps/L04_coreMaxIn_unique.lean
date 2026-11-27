import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L04: `coreMaxIn_unique`

Group: realgen. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L04_coreMaxIn_unique.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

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
