import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L16: `isLeximinR_min_ge`

Group: realgen. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L16_isLeximinR_min_ge.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

private lemma upR_zero_le {n : ℕ} [NeZero n] (f : Fin n → ℝ) (j : Fin n) :
    upR f 0 ≤ f j := by
  have h := Tuple.monotone_sort f (show (0 : Fin n) ≤ (Tuple.sort f).symm j from Fin.zero_le _)
  simpa [upR] using h

/-- A leximin point maximises the smallest coordinate (real copy of `LexCore.IsLeximin.min_ge`).

**Proof hint.** Copy the proof of `LexCore.IsLeximin.min_ge` and of `LexCore.sortedUp_zero_le` (`TreeCycle/Leximin.lean`) with `ℚ` → `ℝ`, `sortedUp` → `sortedUpR`, `up` → `upR`, `LexLt` → `LexLtR`. -/
theorem isLeximinR_min_ge {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {x : ι → ℝ}
    (hx : IsLeximinR K x) {p : ι → ℝ} (hp : p ∈ K) {c : ℝ} (hc : ∀ i, c ≤ p i) (i : ι) :
    c ≤ x i := by
  by_contra hlt
  rw [not_le] at hlt
  have hne : p ≠ x := fun h => by
    have := hc i
    rw [h] at this
    linarith
  obtain ⟨k, hk1, hk2⟩ := hx.2 p hp hne (Fintype.equivFin ι)
  haveI : NeZero (Fintype.card ι) := ⟨by have := k.isLt; omega⟩
  have hA : ∀ j, c ≤ sortedUpR (Fintype.equivFin ι) p j := fun j => hc _
  have hB : sortedUpR (Fintype.equivFin ι) x 0 ≤ x i := by
    have := upR_zero_le (x ∘ (Fintype.equivFin ι).symm) (Fintype.equivFin ι i)
    simpa [sortedUpR] using this
  by_cases hk0 : k = 0
  · subst hk0
    linarith [hA 0]
  · have h0 := hk1 0 (Fin.pos_iff_ne_zero.mpr hk0)
    linarith [hA 0]

end TriMarket.Gaps
