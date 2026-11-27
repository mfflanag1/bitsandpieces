import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L52: `sum_theta`

Group: lm. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- The entries of `θ(x)` sum to `x(N)`.

**Proof hint.** `(theta_perm x).sum_eq` and `List.sum_ofFn`. -/
theorem sum_theta {n : ℕ} (x : Fin n → ℝ) : (theta x).sum = xs x univ := by
  rw [(theta_perm x).sum_eq, List.sum_ofFn]

end ExactGames.Skel
