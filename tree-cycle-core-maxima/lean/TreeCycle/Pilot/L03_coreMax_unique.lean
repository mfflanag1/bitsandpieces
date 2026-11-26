import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L03: `coreMax_unique`

Group: common. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L03_coreMax_unique.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- The core maximum of a player is unique.

**Proof hint.** `IsCoreMax M i h` is `(∃ p ∈ M.core, p i = h) ∧ ∀ p ∈ M.core, p i ≤ h`. Take the witness
`p` of `h₁` and apply the bound of `h₂`, and vice versa; `le_antisymm`. -/
theorem coreMax_unique {J : Type*} [Fintype J] [DecidableEq J] (M : Market J)
    {i : Player J} {h h' : ℚ} (h₁ : IsCoreMax M i h) (h₂ : IsCoreMax M i h') : h = h' := by
  obtain ⟨⟨p, hp, hpi⟩, hle₁⟩ := h₁
  obtain ⟨⟨q, hq, hqi⟩, hle₂⟩ := h₂
  apply le_antisymm
  · rw [← hpi]; exact hle₂ p hp
  · rw [← hqi]; exact hle₁ q hq

end TriMarket.Pilot
