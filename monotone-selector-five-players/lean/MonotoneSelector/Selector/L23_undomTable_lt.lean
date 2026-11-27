import MonotoneSelector.Selector.Defs

/-!
# Lemma L23: `undomTable_lt`

Group: dom. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- undominated games are games `0..4`.

**Proof hint.** `unfold undomTable at h`; `List.getD_eq_getElem?_getD`, `List.getElem?_map`; if `S < 32` the entry is `undom Bm istar j S`, a filter of `List.range 5` (`List.mem_filter`, `List.mem_range`); otherwise `getD` gives `[]`. -/
theorem undomTable_lt (Bm : List ℕ) (istar j S a : ℕ)
    (h : a ∈ (undomTable Bm istar j).getD S []) : a < 5 := by
  unfold undomTable at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at h
  by_cases hS : S < 32
  · rw [List.getElem?_range hS] at h
    simp only [Option.map_some, Option.getD_some] at h
    unfold undom at h
    rw [List.mem_filter, List.mem_range] at h
    exact h.1
  · rw [List.getElem?_eq_none (by simpa using hS)] at h
    simp at h

end Selector
