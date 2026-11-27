import MonotoneSelector.Selector.Defs

/-!
# Lemma L09: `blk_lt`

Group: mask. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- block masks are coalitions.

**Proof hint.** `unfold blk`; `List.getD_eq_getElem?_getD`; if the index is in range the value is an element of `Bm` (`List.getElem_mem`), else it is `0`. -/
theorem blk_lt (Bm : List ℕ) (hB : ∀ m ∈ Bm, m < 32) (s k : ℕ) : blk Bm s k < 32 := by
  unfold blk
  rw [List.getD_eq_getElem?_getD]
  cases h : Bm[3 * s + k]? with
  | none => simp
  | some m =>
    simp only [Option.getD_some]
    exact hB m (List.mem_of_getElem? h)

end Selector
