import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L12: `theta_lt_of_raise`

Group: lex. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Leximin comparison (the step used in Lemmas 3.3 and 4.1): if `x` raises the coordinate `c` above `φ_c` and every changed coordinate of `x` is at least `x_c`, then `θ(φ) <_lex θ(x)`.

**Proof hint.** `theta_lt_of_drop` (`Staged.lean`) with its `x := φ`, `ψ := x`, `μ := x c`, `c := c`: `hlow`: if `x k < x c` then `x k = φ k` (else `h k` gives `x c ≤ x k`), so `φ k = x k`; `hc1 := le_rfl`; `hc2 := hc`. -/
theorem theta_lt_of_raise {n : ℕ} {φ x : Fin n → ℝ} {c : Fin n} (hc : φ c < x c)
    (h : ∀ k, x k ≠ φ k → x c ≤ x k) : theta φ < theta x := by
  refine theta_lt_of_drop (x := φ) (ψ := x) (μ := x c) (fun i hi => ?_) (c := c) le_rfl hc
  by_contra hne
  exact absurd (h i (Ne.symm hne)) (not_le.mpr hi)

end ExactGames.Skel
