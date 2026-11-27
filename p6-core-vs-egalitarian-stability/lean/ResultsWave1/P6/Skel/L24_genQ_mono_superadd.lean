import ResultsWave1.P6.Skel.Defs

/-! # Lemma L24: `genQ_mono_superadd` -/

namespace P6.Skel

open Finset P6

/-- **Lemma 3** (l. 278–279, 285–288), general finite `Q`: nonnegative generators give a monotone and superadditive game.

**Proof hint.** Monotone: `Finset.le_inf'` and, for each `q`, `Finset.inf'_le` composed with `Finset.sum_le_sum_of_subset_of_nonneg hST (fun i _ _ => h0 q hq i)`. Superadditive: `Finset.le_inf'`; for each `q`, `xs q (S ∪ T) = xs q S + xs q T` (`Finset.sum_union hST`) `≥ genQ S + genQ T` by `add_le_add (Finset.inf'_le _ hq) (Finset.inf'_le _ hq)`. -/
theorem genQ_mono_superadd {n : ℕ} (Q : Finset (Fin n → ℝ)) (hQ : Q.Nonempty)
    (h0 : ∀ q ∈ Q, 0 ≤ q) : IsMonotone (genQ Q hQ) ∧ IsSuperadditive (genQ Q hQ) := by
  refine ⟨?_, ?_⟩
  · intro S T hST
    exact Finset.le_inf' hQ _ (fun q hq =>
      (Finset.inf'_le (fun q => xs q S) hq).trans
        (sum_le_sum_of_subset_of_nonneg hST fun i _ _ => h0 q hq i))
  · intro S T hST
    show Q.inf' hQ (fun q => xs q S) + Q.inf' hQ (fun q => xs q T) ≤
      Q.inf' hQ (fun q => xs q (S ∪ T))
    refine Finset.le_inf' hQ _ (fun q hq => ?_)
    have h1 := Finset.inf'_le (fun q => xs q S) hq
    have h2 := Finset.inf'_le (fun q => xs q T) hq
    have h3 : xs q (S ∪ T) = xs q S + xs q T := Finset.sum_union hST
    rw [h3]
    exact add_le_add h1 h2

end P6.Skel
