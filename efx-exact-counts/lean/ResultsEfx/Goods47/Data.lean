import ResultsEfx.Basic

set_option maxRecDepth 100000

namespace ResultsEfx

/-- Matrix of the `4 × 7` instance as a function. -/
def MGoods47 : Fin 4 → Fin 7 → ℕ := ![![30, 66, 69, 9, 21, 19, 63], ![12, 56, 58, 9, 10, 24, 52], ![12, 33, 45, 20, 24, 8, 64], ![11, 60, 1, 18, 2, 6, 41]]

/-- The same matrix as a list of rows (for kernel evaluation). -/
def VGoods47 : List (List ℕ) := [[30, 66, 69, 9, 21, 19, 63], [12, 56, 58, 9, 10, 24, 52], [12, 33, 45, 20, 24, 8, 64], [11, 60, 1, 18, 2, 6, 41]]

theorem rowsGoods47 : RowsMatch VGoods47 MGoods47 := by
  intro i; fin_cases i <;> rfl

end ResultsEfx
