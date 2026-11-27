import MonotoneSelector.Selector.Defs

/-!
# Lemma L10: `fin5_facts`

Group: mask. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- index conventions: games `0..4` = `r_0, r_1, q_0, q_1, q_2`.

**Proof hint.** Each part: `decide` (all are finite), or `intro a; ext; simp [fin5, r, q, Fin.rev] <;> omega`. -/
theorem fin5_facts :
    (∀ a : Fin 5, fin5 a.val = a) ∧ (∀ j : Fin 2, fin5 j.val = r j) ∧
    (∀ k : Fin 3, fin5 (2 + k.val) = q k) ∧ (∀ j : Fin 2, fin5 (1 - j.val) = r j.rev) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a; ext; simp [fin5] <;> omega
  · intro j; ext; simp [fin5, r] <;> omega
  · intro k; ext; simp [fin5, q] <;> omega
  · intro j; ext; simp [fin5, r, Fin.rev] <;> omega

end Selector
