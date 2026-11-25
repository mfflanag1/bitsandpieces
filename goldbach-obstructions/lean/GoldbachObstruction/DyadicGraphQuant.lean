import GoldbachObstruction.DyadicGraph

/-!
# Quantitative form of the two dyadic graph obstructions

Reviewer module (2026-11-25), added in a private copy of `formal-obstruction/`.  No existing
definition is changed.  `DyadicGraph.lean` proves only non-vanishing at `N = 2^23, 2^24`
(`graph_obstruction8388608`, `graph_obstruction16777216`: some row has `K ≠ 0`).  Here the same
twelve rows are shown to force `max |K| ≥ 1/17` at `2^23` and `max |K| ≥ 1/15` at `2^24`, for
every real coefficient family with `c 1 = 1`, and both constants are attained.

The row evaluations `K N c t = c 1 + …` are the private lemmas `row8388608_i`, `row16777216_i`
of `DyadicGraph.lean`, reused unchanged through `open private`.
-/

namespace GoldbachObstruction.EightRow

open private row8388608_0 row8388608_1 row8388608_2 row8388608_3 row8388608_4 row8388608_5
  row8388608_6 row8388608_7 row8388608_8 row8388608_9 row8388608_10 row8388608_11
  row16777216_0 row16777216_1 row16777216_2 row16777216_3 row16777216_4 row16777216_5
  row16777216_6 row16777216_7 row16777216_8 row16777216_9 row16777216_10 row16777216_11
  from GoldbachObstruction.DyadicGraph

/-! ### `N = 2^23` -/

/-- **Quantitative obstruction at `N = 2^23`.** Every real `c` with `c 1 = 1` has
`|K(t)| ≥ 1/17` on one of the twelve rows.  (Dual multipliers, in row order:
`-5/2, -1/2, 9/2, -1, -1, -1, -3/2, -1/2, 1, 1, 3/2, 1`; absolute sum `17`.) -/
theorem graph_quant8388608 (c : ℕ → ℝ) (h1 : c 1 = 1) :
    ∃ t ∈ graphRows8388608, (1 : ℝ) / 17 ≤ |K 8388608 c t| := by
  by_contra! h
  have v0 := abs_lt.mp (h 2099959 (by decide))
  have v1 := abs_lt.mp (h 2105599 (by decide))
  have v2 := abs_lt.mp (h 2097439 (by decide))
  have v3 := abs_lt.mp (h 2503297 (by decide))
  have v4 := abs_lt.mp (h 3211099 (by decide))
  have v5 := abs_lt.mp (h 2153191 (by decide))
  have v6 := abs_lt.mp (h 2149051 (by decide))
  have v7 := abs_lt.mp (h 2215951 (by decide))
  have v8 := abs_lt.mp (h 3248887 (by decide))
  have v9 := abs_lt.mp (h 3970069 (by decide))
  have v10 := abs_lt.mp (h 3725329 (by decide))
  have v11 := abs_lt.mp (h 3387217 (by decide))
  rw [row8388608_0] at v0
  rw [row8388608_1] at v1
  rw [row8388608_2] at v2
  rw [row8388608_3] at v3
  rw [row8388608_4] at v4
  rw [row8388608_5] at v5
  rw [row8388608_6] at v6
  rw [row8388608_7] at v7
  rw [row8388608_8] at v8
  rw [row8388608_9] at v9
  rw [row8388608_10] at v10
  rw [row8388608_11] at v11
  linarith only [h1, v0.1, v1.1, v2.2, v3.1, v4.1, v5.1, v6.1, v7.1, v8.2, v9.2, v10.2, v11.2]

/-- Extremal coefficients at `N = 2^23`. -/
noncomputable def graphSharpCoeff8388608 : ℕ → ℝ := fun d =>
  if d = 1 then 1 else if d = 17 ∨ d = 19 then -18 / 17 else if d = 23 then -16 / 17
  else if d = 127 ∨ d = 149 then -6 / 17 else if d = 179 then -4 / 17
  else if d = 223 then -2 / 17 else if d = 523 then 2 / 17
  else if d = 857 ∨ d = 937 then 4 / 17 else 0

/-- **Sharpness at `N = 2^23`.** Some `c` with `c 1 = 1` has `|K(t)| = 1/17` on all twelve rows. -/
theorem graph_sharp8388608 : graphSharpCoeff8388608 1 = 1 ∧
    ∀ t ∈ graphRows8388608, |K 8388608 graphSharpCoeff8388608 t| = 1 / 17 := by
  refine ⟨by norm_num [graphSharpCoeff8388608], ?_⟩
  intro t ht
  simp only [graphRows8388608, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [row8388608_0, row8388608_1, row8388608_2, row8388608_3, row8388608_4, row8388608_5,
      row8388608_6, row8388608_7, row8388608_8, row8388608_9, row8388608_10, row8388608_11,
      graphSharpCoeff8388608, abs_of_neg, abs_of_pos]

/-! ### `N = 2^24` -/

/-- **Quantitative obstruction at `N = 2^24`.** Every real `c` with `c 1 = 1` has
`|K(t)| ≥ 1/15` on one of the twelve rows.  (Dual multipliers, in row order:
`-5/2, 4, -1, -1, -1, -1/2, 1/2, -1, 1, 1, 1/2, 1`; absolute sum `15`.) -/
theorem graph_quant16777216 (c : ℕ → ℝ) (h1 : c 1 = 1) :
    ∃ t ∈ graphRows16777216, (1 : ℝ) / 15 ≤ |K 16777216 c t| := by
  by_contra! h
  have v0 := abs_lt.mp (h 4195379 (by decide))
  have v1 := abs_lt.mp (h 4201607 (by decide))
  have v2 := abs_lt.mp (h 5331563 (by decide))
  have v3 := abs_lt.mp (h 5535317 (by decide))
  have v4 := abs_lt.mp (h 4292957 (by decide))
  have v5 := abs_lt.mp (h 4428329 (by decide))
  have v6 := abs_lt.mp (h 7458713 (by decide))
  have v7 := abs_lt.mp (h 4363427 (by decide))
  have v8 := abs_lt.mp (h 7544753 (by decide))
  have v9 := abs_lt.mp (h 7903079 (by decide))
  have v10 := abs_lt.mp (h 6902969 (by decide))
  have v11 := abs_lt.mp (h 4580789 (by decide))
  rw [row16777216_0] at v0
  rw [row16777216_1] at v1
  rw [row16777216_2] at v2
  rw [row16777216_3] at v3
  rw [row16777216_4] at v4
  rw [row16777216_5] at v5
  rw [row16777216_6] at v6
  rw [row16777216_7] at v7
  rw [row16777216_8] at v8
  rw [row16777216_9] at v9
  rw [row16777216_10] at v10
  rw [row16777216_11] at v11
  linarith only [h1, v0.1, v1.2, v2.1, v3.1, v4.1, v5.1, v6.2, v7.1, v8.2, v9.2, v10.2, v11.2]

/-- Extremal coefficients at `N = 2^24`. -/
noncomputable def graphSharpCoeff16777216 : ℕ → ℝ := fun d =>
  if d = 1 then 1 else if d = 17 then -16 / 15 else if d = 29 then -14 / 15
  else if d = 157 ∨ d = 163 then -1 / 3 else if d = 179 then -4 / 15
  else if d = 311 then -2 / 15 else if d = 379 ∨ d = 397 then -1 / 15
  else if d = 827 then 2 / 15 else if d = 1171 then 1 / 5 else 0

/-- **Sharpness at `N = 2^24`.** Some `c` with `c 1 = 1` has `|K(t)| = 1/15` on all twelve rows. -/
theorem graph_sharp16777216 : graphSharpCoeff16777216 1 = 1 ∧
    ∀ t ∈ graphRows16777216, |K 16777216 graphSharpCoeff16777216 t| = 1 / 15 := by
  refine ⟨by norm_num [graphSharpCoeff16777216], ?_⟩
  intro t ht
  simp only [graphRows16777216, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [row16777216_0, row16777216_1, row16777216_2, row16777216_3, row16777216_4,
      row16777216_5, row16777216_6, row16777216_7, row16777216_8, row16777216_9, row16777216_10,
      row16777216_11, graphSharpCoeff16777216, abs_of_neg, abs_of_pos]

end GoldbachObstruction.EightRow
