import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L40: `simp_paramsOf_feasible`

Group: simplex. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L40_simp_paramsOf_feasible.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `prop:simplex`: points of the standard simplex give solutions of (`eq:simplex`) (with `(q+1)α = w₀`).

**Proof hint.** `obtain ⟨hnn, hsum⟩ := hw`. Nonnegativity: `div_nonneg`, and `dif_pos` for `k < q`. Sum: `∑ w = w₀ + w₁ + ∑_(k : Fin q) ∑_(i : Fin 4) w (k,i) + w_h` (`Fintype.sum_sum_type`, `Fintype.sum_prod_type`, `Fin.sum_univ_four`), and `∑_(k ∈ range q) (dite …) = ∑_(k : Fin q) …` (`Finset.sum_range` / `Fin.sum_univ_eq_sum_range` with `dif_pos k.isLt`). `(q+1) * (w₀/(q+1)) = w₀` (`field_simp`). Then `linarith [hnn w_h]`. -/
theorem simp_paramsOf_feasible {q : ℕ} {w : SIdx q → ℚ} (hw : w ∈ stdSimplex ℚ (SIdx q)) :
    (paramsOf q w).Feasible q := by
  obtain ⟨hnn, hsum⟩ := hw
  simp only [SIdx, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type] at hsum
  change w (Sum.inl ()) + (w (Sum.inr (Sum.inl ())) +
    ((∑ x : Fin q, ∑ i : Fin 4, w (Sum.inr (Sum.inr (Sum.inl (x, i))))) +
      w (Sum.inr (Sum.inr (Sum.inr ()))))) = 1 at hsum
  have hS : ∑ k ∈ range q, ((paramsOf q w).d k + (paramsOf q w).r k + (paramsOf q w).e k +
      (paramsOf q w).f k) =
      ∑ k : Fin q, ∑ i : Fin 4, w (Sum.inr (Sum.inr (Sum.inl (k, i)))) := by
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro k _
    simp [paramsOf, k.isLt, Fin.sum_univ_four]
  unfold Params.Feasible
  refine ⟨div_nonneg (hnn _) (by positivity), hnn _, ?_, ?_⟩
  · intro k hk
    simp only [paramsOf, hk, ↓reduceDIte]
    exact ⟨hnn _, hnn _, hnn _, hnn _⟩
  · rw [hS]
    have hα : ((q : ℚ) + 1) * (paramsOf q w).α = w (Sum.inl ()) := by
      simp only [paramsOf]
      field_simp
    rw [hα]
    simp only [paramsOf]
    linarith [hnn (Sum.inr (Sum.inr (Sum.inr ())))]

end TriMarket.Gaps
