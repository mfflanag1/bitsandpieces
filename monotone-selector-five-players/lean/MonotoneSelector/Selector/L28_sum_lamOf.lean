import MonotoneSelector.Selector.Defs

/-!
# Lemma L28: `sum_lamOf`

Group: vertex. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- a vertex as a weight vector `λ` on `2^N`.

**Proof hint.** Induction on `l`. `lamOf [] S = 0`; `lamOf (e :: l) S = (if ofMask e.1 = S then num/den else 0) + lamOf l S` (`List.filter_cons`, split). Then `add_mul`, `Finset.sum_add_distrib`, `ite_mul`, `Finset.sum_ite_eq'` (`S = ofMask e.1` picks one term). -/
theorem sum_lamOf (l : List (ℕ × ℕ × ℕ)) (f : Finset (Fin 5) → ℝ) :
    ∑ S, lamOf l S * f S = (l.map (fun e => (e.2.1 : ℝ) / e.2.2 * f (ofMask e.1))).sum := by
  induction l with
  | nil => simp [lamOf]
  | cons e l ih =>
    have key : ∀ S, lamOf (e :: l) S =
        (if ofMask e.1 = S then (e.2.1 : ℝ) / e.2.2 else 0) + lamOf l S := by
      intro S
      unfold lamOf
      simp only [List.filter_cons]
      by_cases hS : ofMask e.1 = S <;> simp [hS]
    simp only [key, add_mul, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    simp [ite_mul, Finset.sum_ite_eq]

end Selector
