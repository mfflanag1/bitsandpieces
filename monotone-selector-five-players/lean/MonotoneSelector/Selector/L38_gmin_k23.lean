import MonotoneSelector.Selector.Defs

/-!
# Lemma L38: `gmin_k23`

Group: env. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- Section 3.3, after Theorem C: "(P1) gives `g = min_j G_{r_j}`".

**Proof hint.** `le_antisymm`: `Finset.inf'_le` at `r j`; `Finset.le_inf'`: for every node `a : Fin 5`, `G_{r_j} ≤ G_a`: `fin_cases a`; sources `r 0, r 1` (one is `r j`, the other `r j.rev`, use `hG`; `fin_cases j`), sinks `q k` by `hP1 (j, k) univ (subset_univ _)`. `BlockFamily.G` is `v a univ`. -/
theorem gmin_k23 (v : Fin 5 → Finset (Fin 5) → ℝ) (Bl : Fin 2 → Fin 3 → Finset (Fin 5))
    (hP1 : (k23 v Bl).P1) (j : Fin 2) (hG : v (r j) univ ≤ v (r j.rev) univ) :
    (k23 v Bl).gmin = v (r j) univ := by
  have hk : ∀ a : Fin 5, v (r j) univ ≤ v a univ := by
    intro a
    fin_cases a
    · fin_cases j
      · exact le_refl _
      · simpa [r] using hG
    · fin_cases j
      · simpa [r] using hG
      · exact le_refl _
    · exact hP1 (j, 0) univ (subset_univ _)
    · exact hP1 (j, 1) univ (subset_univ _)
    · exact hP1 (j, 2) univ (subset_univ _)
  apply le_antisymm
  · exact Finset.inf'_le _ (Finset.mem_univ (r j)) |>.trans (le_refl _)
  · exact Finset.le_inf' _ _ (fun a _ => hk a)

end Selector
