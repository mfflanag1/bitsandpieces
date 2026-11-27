import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L05_bit_iff_mem

/-!
# Lemma L11: `evalF_xsum`

Group: mask. Uses: `bit_iff_mem` (L05_bit_iff_mem).
-/

namespace Selector

open Finset PaddingHC

/-- rows E1, E2, W of the cone (`x^{a,S}(U)`).

**Proof hint.** `unfold xsum evalF`; `List.map_map`; the list is `List.range 5` filtered by `bit U`. Rewrite the right side with `ofMask`, `Finset.sum_filter`, `Fin.sum_univ_five`, and the left with `List.range_succ` (or `decide`-able `List.range 5 = [0,1,2,3,4]`), `List.filter_cons`; then `by_cases` on the five bits and `simp [*]; ring`. `Finset.mul_sum` helps. -/
theorem evalF_xsum (val : ℕ → ℝ) (a S U : ℕ) (c : ℤ) :
    evalF val (xsum a S U c) = c * ∑ p ∈ ofMask U, val (xkey a S p.val) := by
  unfold xsum evalF ofMask
  rw [Finset.sum_filter, Fin.sum_univ_five]
  have hr : List.range 5 = [0, 1, 2, 3, 4] := by decide
  rw [hr]
  simp only [List.filter_cons, List.filter_nil, bit]
  by_cases h0 : Nat.testBit U 0 = true <;> by_cases h1 : Nat.testBit U 1 = true <;>
    by_cases h2 : Nat.testBit U 2 = true <;> by_cases h3 : Nat.testBit U 3 = true <;>
    by_cases h4 : Nat.testBit U 4 = true <;>
    simp [h0, h1, h2, h3, h4] <;> ring

end Selector
