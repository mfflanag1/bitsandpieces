import ResultsEfx.Basic

set_option maxRecDepth 100000

namespace ResultsEfx

/-- Matrix of the `4 × 10` instance as a function. -/
def MGoods410 : Fin 4 → Fin 10 → ℕ := ![![17, 57, 58, 3, 47, 1, 6, 23, 3, 1], ![2, 51, 57, 5, 58, 11, 12, 1, 10, 10], ![1, 75, 15, 8, 25, 13, 19, 6, 12, 16], ![10, 58, 59, 8, 60, 2, 8, 7, 22, 6]]

/-- The same matrix as a list of rows (for kernel evaluation). -/
def VGoods410 : List (List ℕ) := [[17, 57, 58, 3, 47, 1, 6, 23, 3, 1], [2, 51, 57, 5, 58, 11, 12, 1, 10, 10], [1, 75, 15, 8, 25, 13, 19, 6, 12, 16], [10, 58, 59, 8, 60, 2, 8, 7, 22, 6]]

theorem rowsGoods410 : RowsMatch VGoods410 MGoods410 := by
  intro i; fin_cases i <;> rfl

end ResultsEfx
