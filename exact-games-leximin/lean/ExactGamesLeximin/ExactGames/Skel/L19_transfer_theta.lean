import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L12_theta_lt_of_raise

/-!
# Lemma L19: `transfer_theta`

Group: lex. Uses: `theta_lt_of_raise` (L12_theta_lt_of_raise).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Egalitarian core property, second step: a small transfer from a richer to a poorer player raises `θ` lexicographically.

**Proof hint.** `theta_lt_of_raise` at `c = i`: `shift φ i j ε i = φ i + ε > φ i`. A changed coordinate is `i` (value `φ i + ε`) or `j` (value `φ j - ε ≥ φ i + ε` by `h2`). `simp [shift, hij, hij.symm]`, `linarith`. -/
theorem transfer_theta {n : ℕ} {φ : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j) {ε : ℝ} (hε : 0 < ε)
    (h2 : 2 * ε ≤ φ j - φ i) : theta φ < theta (shift φ i j ε) := by
  have hi : shift φ i j ε i = φ i + ε := by simp [shift, hij]
  have hj : shift φ i j ε j = φ j - ε := by simp [shift, hij.symm]
  refine theta_lt_of_raise (c := i) (by rw [hi]; linarith) ?_
  intro k hk
  by_cases hkj : k = j
  · rw [hi, hkj, hj]
    linarith
  · by_cases hki : k = i
    · exact le_of_eq (by rw [hki, hi])
    · exfalso
      apply hk
      simp [shift, hki, hkj]

end ExactGames.Skel
