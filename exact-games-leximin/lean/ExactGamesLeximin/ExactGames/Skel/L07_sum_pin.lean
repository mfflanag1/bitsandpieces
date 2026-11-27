import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L07: `sum_pin`

Group: common. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- If `x ≥ f` on `S` and `x(S) ≤ f(S)` then `x = f` on `S` (used in every leximin stage of Sections 6–7).

**Proof hint.** `(Finset.sum_eq_sum_iff_of_le hge).mp (le_antisymm (Finset.sum_le_sum hge) hle)` gives `∀ i ∈ S, f i = x i`. -/
theorem sum_pin {n : ℕ} (x f : Fin n → ℝ) (S : Finset (Fin n)) (hge : ∀ i ∈ S, f i ≤ x i)
    (hle : ∑ i ∈ S, x i ≤ ∑ i ∈ S, f i) : ∀ i ∈ S, x i = f i := by
  have h := (Finset.sum_eq_sum_iff_of_le hge).mp (le_antisymm (Finset.sum_le_sum hge) hle)
  intro i hi
  exact (h i hi).symm

end ExactGames.Skel
