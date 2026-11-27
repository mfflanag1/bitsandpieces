import MonotoneSelector.Selector.Defs

/-!
# Lemma L24: `mem_prodLists`

Group: walk. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- verifier step (3): the required cases are the product of the undominated lists.

**Proof hint.** Induction on `h`. `prodLists [] = [[]]`; `prodLists (l :: ls) = l.flatMap (fun a => (prodLists ls).map (a :: ·))`: `List.mem_flatMap`, `List.mem_map`. -/
theorem mem_prodLists (xs : List ℕ) (ls : List (List ℕ)) (h : List.Forall₂ (· ∈ ·) xs ls) :
    xs ∈ prodLists ls := by
  induction h with
  | nil => simp [prodLists]
  | cons hx hxs ih =>
    simp only [prodLists, List.mem_flatMap, List.mem_map]
    exact ⟨_, hx, _, ih, rfl⟩

end Selector
