import ResultsEfx.Basic

set_option maxRecDepth 100000

namespace ResultsEfx

/-- Matrix of the `4 × 10` instance as a function. -/
def MChores410 : Fin 4 → Fin 10 → ℕ := ![![12, 12, 12, 1, 1, 1, 8, 8, 8, 7], ![12, 12, 12, 1, 1, 1, 8, 8, 8, 7], ![12, 12, 12, 8, 8, 8, 1, 1, 1, 7], ![12, 12, 12, 8, 8, 8, 1, 1, 1, 7]]

/-- The same matrix as a list of rows (for kernel evaluation). -/
def VChores410 : List (List ℕ) := [[12, 12, 12, 1, 1, 1, 8, 8, 8, 7], [12, 12, 12, 1, 1, 1, 8, 8, 8, 7], [12, 12, 12, 8, 8, 8, 1, 1, 1, 7], [12, 12, 12, 8, 8, 8, 1, 1, 1, 7]]

theorem rowsChores410 : RowsMatch VChores410 MChores410 := by
  intro i; fin_cases i <;> rfl

end ResultsEfx
