import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L98_FA_total
import ExactGamesLeximin.ExactGames.Skel.L99_FA_basic
import ExactGamesLeximin.ExactGames.Skel.L02_envOf_core_exact
import ExactGamesLeximin.ExactGames.Skel.L03_envOf_zero_int

/-!
# Lemma L100: `FA_core`

Group: famA. Uses: `FA_total` (L98_FA_total), `FA_basic` (L99_FA_basic), `envOf_core_exact` (L02_envOf_core_exact), `envOf_zero_int` (L03_envOf_zero_int).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 7.5: Lemma 3.1 applies.

**Proof hint.** `Fin.sum_univ_eq_sum_range`, `FA_total`, `envOf_core_exact`, `envOf_zero_int`. -/
theorem FA_core (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (∀ j, FA.G p q j ∈ Core (FA.game p q)) ∧ IsExact (FA.game p q) ∧
      ZeroNormalized (FA.game p q) ∧ IntegerValued (FA.game p q) := by
  obtain ⟨hB1, hB2, hB3⟩ := FA_basic p q hp hq
  have hτ : ∀ j, xs (FA.G p q j) univ = (p : ℝ) + q + 4 := by
    intro j
    show ∑ i : Fin (p + q + 2), FA.gen p q j i.val = _
    rw [Fin.sum_univ_eq_sum_range (fun k => FA.gen p q j k) (p + q + 2)]
    exact FA_total p q hp hq j
  obtain ⟨hcore, hex⟩ := envOf_core_exact (FA.G p q) hτ
  have hzero := (envOf_zero_int (FA.G p q)).1 (fun j i => hB1 j i.val)
    (fun i => by obtain ⟨j, hj⟩ := hB2 i.val i.isLt; exact ⟨j, hj⟩)
  have hint := (envOf_zero_int (FA.G p q)).2 (fun j i => hB3 j i.val)
  exact ⟨hcore, hex, hzero, hint⟩

end ExactGames.Skel
