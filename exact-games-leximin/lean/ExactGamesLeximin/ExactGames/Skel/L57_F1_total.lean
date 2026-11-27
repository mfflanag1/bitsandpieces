import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L57: `F1_total`

Group: fam1. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.1 (l. 868–873): the four generators have total `2m - 2`.

**Proof hint.** `fin_cases j` and `simp only [F1.gen, Matrix.cons_val_…]`. Each sum: `Finset.sum_add_distrib`, `Finset.sum_ite` (or `Finset.sum_ite_eq'`), and compute the filters: `(range (m+1)).filter (· < m) = range m`, `filter (· = m) = {m}`, `filter (· < 3) = range 3`, `filter (fun k => k = 4 ∧ 4 < m) = if 4 < m then {4} else ∅` (`ext; simp; omega`). Split `4 < m` vs `m = 4` and `push_cast; ring`. -/
theorem F1_total (m : ℕ) (hm : 4 ≤ m) :
    ∀ j, ∑ k ∈ range (m + 1), F1.gen m j k = 2 * (m : ℝ) - 2 := by
  intro j
  have h2 : 2 ≤ m := by omega
  have h3 : 3 ≤ m := by omega
  have hf3 : (range (m + 1)).filter (fun k => k < 3) = range 3 := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hfm : (range (m + 1)).filter (fun k => k < m) = range m := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  by_cases h4 : 4 < m
  · have h5 : 4 < m + 1 := by omega
    fin_cases j <;> simp [F1.gen, F1.g1, F1.g2, F1.g3, F1.phi, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_boole, Finset.mem_range, hf3, hfm, h2, h3, h4, h5] <;> ring
  · obtain rfl : m = 4 := by omega
    fin_cases j <;> simp [F1.gen, F1.g1, F1.g2, F1.g3, F1.phi, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_boole, Finset.mem_range, hf3, hfm] <;> norm_num

end ExactGames.Skel
