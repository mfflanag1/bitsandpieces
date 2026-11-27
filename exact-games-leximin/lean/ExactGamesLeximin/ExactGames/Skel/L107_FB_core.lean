import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L105_FB_total
import ExactGamesLeximin.ExactGames.Skel.L106_FB_basic
import ExactGamesLeximin.ExactGames.Skel.L02_envOf_core_exact
import ExactGamesLeximin.ExactGames.Skel.L03_envOf_zero_int

/-!
# Lemma L107: `FB_core`

Group: famB. Uses: `FB_total` (L105_FB_total), `FB_basic` (L106_FB_basic), `envOf_core_exact` (L02_envOf_core_exact), `envOf_zero_int` (L03_envOf_zero_int).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 7.6: Lemma 3.1 applies.

**Proof hint.** `Fin.sum_univ_eq_sum_range`, `FB_total`, `envOf_core_exact`, `envOf_zero_int`. -/
theorem FB_core (q : ℕ) (hq : 3 ≤ q) :
    (∀ j, FB.G q j ∈ Core (FB.game q)) ∧ IsExact (FB.game q) ∧ ZeroNormalized (FB.game q) ∧
      IntegerValued (FB.game q) := by
  obtain ⟨hB1, hB2, hB3⟩ := FB_basic q hq
  have hτ : ∀ j, xs (FB.G q j) univ = 3 * (q : ℝ) - 1 := by
    intro j
    show ∑ i : Fin (q + 3), FB.gen q j i.val = _
    rw [Fin.sum_univ_eq_sum_range (fun k => FB.gen q j k) (q + 3)]
    exact FB_total q hq j
  obtain ⟨hcore, hex⟩ := envOf_core_exact (FB.G q) hτ
  have hzero := (envOf_zero_int (FB.G q)).1 (fun j i => hB1 j i.val)
    (fun i => by obtain ⟨j, hj⟩ := hB2 i.val i.isLt; exact ⟨j, hj⟩)
  have hint := (envOf_zero_int (FB.G q)).2 (fun j i => hB3 j i.val)
  exact ⟨hcore, hex, hzero, hint⟩

end ExactGames.Skel
