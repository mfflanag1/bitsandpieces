import ResultsEfx.Basic

set_option maxRecDepth 100000

namespace ResultsEfx

/-- Matrix of the `4 × 9` instance as a function. -/
def MGoods49 : Fin 4 → Fin 9 → ℕ := ![![1, 57, 58, 6, 60, 7, 19, 14, 15], ![1, 57, 11, 12, 4, 12, 1, 21, 10], ![4, 59, 60, 2, 23, 3, 28, 8, 12], ![8, 48, 57, 1, 58, 34, 1, 1, 3]]

/-- The same matrix as a list of rows (for kernel evaluation). -/
def VGoods49 : List (List ℕ) := [[1, 57, 58, 6, 60, 7, 19, 14, 15], [1, 57, 11, 12, 4, 12, 1, 21, 10], [4, 59, 60, 2, 23, 3, 28, 8, 12], [8, 48, 57, 1, 58, 34, 1, 1, 3]]

theorem rowsGoods49 : RowsMatch VGoods49 MGoods49 := by
  intro i; fin_cases i <;> rfl

end ResultsEfx
