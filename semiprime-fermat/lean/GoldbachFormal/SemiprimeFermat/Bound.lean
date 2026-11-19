import GoldbachFormal.SemiprimeFermat.Finite
import GoldbachFormal.SemiprimeFermat.Grid

/-! # A uniform finite upper bound for semiprime Fermat pseudoprimes -/

open Finset
namespace SemiprimeFermat

/-- The square term counts possible prime squares. For each small common divisor
the binomial counts unordered distinct prime divisors of a single integer.
The final term covers all larger common divisors. -/
theorem exceptional_card_le (X B G : ℕ) (hB : 2 ≤ B) (hG : 0 < G) :
    ((exceptional B X).card : ℝ) ≤ (Nat.sqrt X : ℝ) +
      ((∑ g ∈ Icc 1 G, (g * Nat.clog 2 B).choose 2 : ℕ) : ℝ) +
      (X : ℝ) * (1 + Real.log X) / G := by
  have h := exceptional_card_le_grid X B G hB
  have hcast : ((exceptional B X).card : ℝ) ≤ (Nat.sqrt X : ℝ) +
      ((∑ g ∈ Icc 1 G, (g * Nat.clog 2 B).choose 2 : ℕ) : ℝ) +
      ∑ g ∈ Ioc G X, ∑ u ∈ Icc 1 X, (↑(X / (g^2*u)) : ℝ) := by
    exact_mod_cast h
  exact hcast.trans (add_le_add_right (large_grid_bound_all X G hG) _)

end SemiprimeFermat
