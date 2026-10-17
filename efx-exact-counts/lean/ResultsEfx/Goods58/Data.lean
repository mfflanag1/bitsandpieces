import ResultsEfx.Basic

set_option maxRecDepth 100000

namespace ResultsEfx

/-- Matrix of the `5 × 8` instance as a function. -/
def MGoods58 : Fin 5 → Fin 8 → ℕ := ![![32, 4, 10, 60, 8, 3, 16, 11], ![42, 3, 57, 50, 51, 1, 5, 10], ![54, 12, 4, 27, 3, 20, 18, 11], ![33, 9, 31, 42, 45, 10, 13, 5], ![45, 13, 52, 47, 49, 21, 2, 21]]

/-- The same matrix as a list of rows (for kernel evaluation). -/
def VGoods58 : List (List ℕ) := [[32, 4, 10, 60, 8, 3, 16, 11], [42, 3, 57, 50, 51, 1, 5, 10], [54, 12, 4, 27, 3, 20, 18, 11], [33, 9, 31, 42, 45, 10, 13, 5], [45, 13, 52, 47, 49, 21, 2, 21]]

theorem rowsGoods58 : RowsMatch VGoods58 MGoods58 := by
  intro i; fin_cases i <;> rfl

end ResultsEfx
