import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L60: `F1_pair_lb`

Group: fam1. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.1, Leximin (l. 876): `v({3, r}) = v({4, r}) = m - 1` (lower bounds; paper players `3, 4, r` are indices `2, 3, m`).

**Proof hint.** `fin_cases j`; `simp [F1.gen, F1.g1, F1.g2, F1.g3, F1.phi]` with `m ≠ 2, 3, 4`-type facts from `hm` (`omega`); the `if` conditions on `m` itself need `m = 4` vs `4 < m` in `g³`. `linarith`. -/
theorem F1_pair_lb (m : ℕ) (hm : 4 ≤ m) :
    ∀ j, (m : ℝ) - 1 ≤ F1.gen m j 2 + F1.gen m j m ∧ (m : ℝ) - 1 ≤ F1.gen m j 3 + F1.gen m j m := by
  intro j
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  constructor <;> fin_cases j <;> simp [F1.gen, F1.g1, F1.g2, F1.g3, F1.phi] <;> split_ifs <;> first | linarith | (exfalso; omega)

end ExactGames.Skel
