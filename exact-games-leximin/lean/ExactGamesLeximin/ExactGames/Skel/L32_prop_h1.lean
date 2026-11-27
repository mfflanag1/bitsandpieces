import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L28_h1_small
import ExactGamesLeximin.ExactGames.Skel.L31_h1_three

/-!
# Lemma L32: `prop_h1`

Group: sec5. Uses: `h1_small` (L28_h1_small), `h1_three` (L31_h1_three).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Proposition 5.2** (l. 743–761): if `(L, {r})` is a cut of `φ = Lmin(v)`, then `|L| ≥ 4`.

**Proof hint.** `L.card ≥ 1` (`hcut.1`, `Finset.card_pos`); `h1_small` and `h1_three` exclude `1, 2, 3`; `omega`. -/
theorem prop_h1 {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hv : IsExact v)
    (hz : ZeroNormalized v) (hφ : IsLmin v φ) {L : Finset (Fin n)} {r : Fin n}
    (hcut : IsCut φ L {r}) : 4 ≤ L.card := by
  obtain ⟨h1a, h1b⟩ := h1_small hv hz hφ hcut
  have h3 := h1_three hv hz hφ hcut
  have hpos := Finset.card_pos.mpr hcut.1
  omega

end ExactGames.Skel
