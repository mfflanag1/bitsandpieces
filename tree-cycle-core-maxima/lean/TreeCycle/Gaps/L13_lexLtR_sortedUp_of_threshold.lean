import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L12_lexLtR_up_of_threshold

/-!
# Gaps lemma L13: `lexLtR_sortedUp_of_threshold`

Group: realgen. Difficulty guess: easy. Uses: `lexLtR_up_of_threshold` (L12_lexLtR_up_of_threshold).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L13_lexLtR_sortedUp_of_threshold.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Threshold lemma (leximin form), real copy of `LexCore.lexLt_sortedUp_of_threshold`.

**Proof hint.** Copy the proof of `LexCore.lexLt_sortedUp_of_threshold` (`TreeCycle/Leximin.lean`): apply `lexLtR_up_of_threshold`, transport the counts along `e.symm` (`Finset.card_equiv`), and use `Finset.card_lt_card` with `Finset.ssubset_iff_of_subset` and the witness `j`. -/
theorem lexLtR_sortedUp_of_threshold {ι : Type*} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n)
    (x y : ι → ℝ) (t : ℝ)
    (hx : ∀ i, x i < t → y i = x i) (hy : ∀ i, y i < t → x i = y i)
    (hsub : ∀ i, x i ≤ t → y i ≤ t) (j : ι) (hjy : y j ≤ t) (hjx : t < x j) :
    LexLtR (sortedUpR e y) (sortedUpR e x) := by
  classical
  have card_equiv_l13 : ∀ (p : ℝ → Prop) [DecidablePred p] (y' : ι → ℝ),
      #{j | p (y' (e.symm j))} = #{i | p (y' i)} :=
    fun p _ y' => (Finset.card_equiv e.symm (by simp)).trans rfl
  apply lexLtR_up_of_threshold _ _ t (fun i hi => hx _ hi) (fun i hi => hy _ hi)
  have h1 := card_equiv_l13 (· ≤ t) x
  have h2 := card_equiv_l13 (· ≤ t) y
  rw [h1, h2]
  apply card_lt_card
  refine Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.mpr ⟨j, ?_, ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hsub i hi
  · simpa using hjy
  · simpa using hjx

end TriMarket.Gaps
