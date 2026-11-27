import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L11: `lexLtR_trichotomy`

Group: realgen. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L11_lexLtR_trichotomy.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- The lexicographic order is total.

**Proof hint.** If `a ≠ b`, the set `D = univ.filter (fun j => a j ≠ b j)` is nonempty (`funext`); let `k = D.min' _`. Below `k` the vectors agree (`Finset.min'_le`), and at `k` they differ, so `lt_or_gt_of_ne` gives `LexLtR a b` or `LexLtR b a` (same pattern as in `LexCore.lexLt_up_of_threshold`). -/
theorem lexLtR_trichotomy {n : ℕ} (a b : Fin n → ℝ) : a = b ∨ LexLtR a b ∨ LexLtR b a := by
  by_cases h : a = b
  · exact Or.inl h
  obtain ⟨j0, hj0⟩ := Function.ne_iff.1 h
  have hD : (univ.filter fun j => a j ≠ b j).Nonempty := ⟨j0, by simpa using hj0⟩
  set k := (univ.filter fun j => a j ≠ b j).min' hD with hk
  have hkmem : a k ≠ b k := by
    have := (univ.filter fun j => a j ≠ b j).min'_mem hD
    simpa using this
  have hbefore : ∀ j, j < k → a j = b j := by
    intro j hj
    by_contra hne
    have : k ≤ j := (univ.filter fun i => a i ≠ b i).min'_le j (by simpa using hne)
    exact absurd hj (not_lt.mpr this)
  rcases lt_or_gt_of_ne hkmem with hlt | hlt
  · exact Or.inr (Or.inl ⟨k, hbefore, hlt⟩)
  · exact Or.inr (Or.inr ⟨k, fun j hj => (hbefore j hj).symm, hlt⟩)

end TriMarket.Gaps
