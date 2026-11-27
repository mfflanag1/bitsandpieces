import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier

/-!
# Lemma L62: `headN_cast`

Group: table. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- The natural-number partial sums of the certificate are `d0!` times the partial sums of `Z`.

**Proof hint.** Induction on `n` (`headN`, `Finset.sum_range_succ`); for `h ≤ d0`, `(d0!/h! : ℕ)` casts to `d0!/h!` (`Nat.factorial_dvd_factorial`, `Nat.cast_div`, `Nat.factorial_pos`). -/
theorem headN_cast (d0 lam n : ℕ) (hn : n ≤ d0 + 1) :
    (headN d0 lam n : ℝ) = (d0.factorial : ℝ) * ∑ h ∈ range n, (lam : ℝ) ^ h / (h.factorial : ℝ) := by
  revert hn
  induction n with
  | zero => intro _; simp [headN]
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have hdiv : ((d0.factorial / n.factorial : ℕ) : ℝ) = (d0.factorial : ℝ) / (n.factorial : ℝ) := by
      rw [Nat.cast_div (Nat.factorial_dvd_factorial (by omega : n ≤ d0)) (by positivity)]
    rw [headN, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hdiv, ih', Finset.sum_range_succ]
    ring

end Withholding.Skel
