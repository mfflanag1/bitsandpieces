import ResultsEfx.Basic

set_option maxRecDepth 100000

namespace ResultsEfx

/-- Matrix of the `4 × 8` instance as a function. -/
def MGoods48 : Fin 4 → Fin 8 → ℕ := ![![11, 8, 20, 1, 4, 1, 16, 1], ![16, 49, 32, 2, 16, 2, 60, 1], ![28, 28, 59, 1, 60, 7, 46, 8], ![10, 12, 24, 1, 59, 1, 17, 1]]

/-- The same matrix as a list of rows (for kernel evaluation). -/
def VGoods48 : List (List ℕ) := [[11, 8, 20, 1, 4, 1, 16, 1], [16, 49, 32, 2, 16, 2, 60, 1], [28, 28, 59, 1, 60, 7, 46, 8], [10, 12, 24, 1, 59, 1, 17, 1]]

theorem rowsGoods48 : RowsMatch VGoods48 MGoods48 := by
  intro i; fin_cases i <;> rfl

end ResultsEfx
