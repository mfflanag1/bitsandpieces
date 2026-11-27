import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L05_upR_le_iff

/-!
# Gaps lemma L06: `upR_lipschitz`

Group: realgen. Difficulty guess: medium. Uses: `upR_le_iff` (L05_upR_le_iff).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L06_upR_lipschitz.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Sorting is 1-Lipschitz in the sup norm (used for continuity of the sorted vector).

**Proof hint.** By symmetry it suffices to show `upR g k ≤ upR f k + ε`. By `upR_le_iff` (→) for `f` at `s = upR f k`, `k < #{i | f i ≤ upR f k}`; this set is contained in `{i | g i ≤ upR f k + ε}` (`|f i - g i| ≤ ε`, `abs_le`), so `k < #{i | g i ≤ upR f k + ε}` (`Finset.card_le_card`), and `upR_le_iff` (←) for `g`. Finish with `abs_sub_le_iff`. -/
theorem upR_lipschitz {n : ℕ} (f g : Fin n → ℝ) (ε : ℝ) (h : ∀ i, |f i - g i| ≤ ε) (k : Fin n) :
    |upR f k - upR g k| ≤ ε := by
  have key : ∀ f g : Fin n → ℝ, (∀ i, |f i - g i| ≤ ε) → upR g k ≤ upR f k + ε := by
    intro f g hfg
    rw [upR_le_iff]
    have h1 : #{i | f i ≤ upR f k} ≤ #{i | g i ≤ upR f k + ε} := by
      apply Finset.card_le_card
      intro i hi
      rw [mem_filter] at hi ⊢
      have := abs_le.1 (hfg i)
      exact ⟨mem_univ _, by linarith [hi.2, this.2]⟩
    exact lt_of_lt_of_le ((upR_le_iff f k (upR f k)).1 le_rfl) h1
  have h1 := key f g h
  have h2 := key g f (fun i => by rw [abs_sub_comm]; exact h i)
  rw [abs_le]
  constructor <;> linarith

end TriMarket.Gaps
