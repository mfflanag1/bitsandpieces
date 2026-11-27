import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L17: `isLeximinR_unique`

Group: realgen. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L17_isLeximinR_unique.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- The leximin point is unique.

**Proof hint.** If `x ≠ x'`, with `e = Fintype.equivFin ι`, `hx.2 x' hx'.1` and `hx'.2 x hx.1` give `LexLtR a b` and `LexLtR b a`. These are incompatible: with witnesses `k, k'`, compare `k` and `k'` (`lt_trichotomy`) and use the agreement below the smaller one; `lt_asymm` / `lt_irrefl`. -/
theorem isLeximinR_unique {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {x x' : ι → ℝ}
    (hx : IsLeximinR K x) (hx' : IsLeximinR K x') : x = x' := by
  by_contra hne
  obtain ⟨k, hk1, hk2⟩ := hx.2 x' hx'.1 (Ne.symm hne) (Fintype.equivFin ι)
  obtain ⟨k', hk1', hk2'⟩ := hx'.2 x hx.1 hne (Fintype.equivFin ι)
  rcases lt_trichotomy k k' with h | h | h
  · have := hk1' k h
    linarith
  · subst h
    linarith
  · have := hk1 k' h
    linarith

end TriMarket.Gaps
