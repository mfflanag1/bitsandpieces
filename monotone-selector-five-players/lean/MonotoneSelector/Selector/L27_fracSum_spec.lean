import MonotoneSelector.Selector.Defs

/-!
# Lemma L27: `fracSum_spec`

Group: vertex. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- exact rational column sums (verifier step (1)).

**Proof hint.** Induction on `l`. `fracSum ((a, b) :: l) = (a * r.2 + r.1 * b, b * r.2)` with `r = fracSum l`; positivity by `Nat.mul_pos`; the value: `push_cast; field_simp; ring` using the IH (`r.2 ≠ 0`, `b ≠ 0` as reals). -/
theorem fracSum_spec (l : List (ℕ × ℕ)) (h : ∀ e ∈ l, 0 < e.2) :
    0 < (fracSum l).2 ∧
      ((fracSum l).1 : ℝ) / (fracSum l).2 = (l.map (fun e => (e.1 : ℝ) / e.2)).sum := by
  induction l with
  | nil => simp [fracSum]
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    have hb : 0 < b := h _ (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [fracSum]
    refine ⟨Nat.mul_pos hb h1, ?_⟩
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hr : ((fracSum l).2 : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
    rw [List.map_cons, List.sum_cons, ← h2]
    push_cast
    field_simp

end Selector
