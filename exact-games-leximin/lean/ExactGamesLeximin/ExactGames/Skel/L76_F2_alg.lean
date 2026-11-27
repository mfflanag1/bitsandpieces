import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L76: `F2_alg`

Group: fam2. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.2, Leximin (l. 929–942), the algebra: with `y = x - D`, `E = y(Q)`, `t = y(K)`: `t + ρE ≤ ρD` and `y_{p₁} + E ≤ t - ρD ≤ -ρE` force `y_{p₁} = E = 0`.

**Proof hint.** `x1 = D` by `le_antisymm`. `subst hh`. Put `E = XQ - (m-2)D ≥ 0`, `y0 = x0 - D ≥ 0`. From `htot` and `hthird` (multiply `htot` by `ρ`): `(XK - ρD) + ρE ≤ ρD`; from `ha + hb` and `htot`: `y0 + E ≤ (XK - ρD) - ρD`; so `y0 + (1+ρ)E ≤ 0`, hence `E = 0`, `y0 = 0` (`nlinarith`). A worked proof exists (about 15 lines, `nlinarith` at each step). -/
theorem F2_alg (ρ D m h x0 x1 XQ xa xb XK : ℝ) (hρ : 2 ≤ ρ) (hh : h = ρ + 2)
    (htot : x0 + x1 + XQ + xa + xb + XK = D * (m + 2 * h))
    (h0 : D ≤ x0) (h1 : D ≤ x1) (hQ : (m - 2) * D ≤ XQ) (h1u : x1 ≤ D)
    (ha : 2 * D * (h - 1) ≤ xb + XK) (hb : 2 * D * (h - 1) ≤ xa + XK)
    (hthird : ρ * (D * (2 * h - 1)) ≤ ρ * (x0 + xa + xb + XK) - XK) :
    x0 = D ∧ x1 = D ∧ XQ = (m - 2) * D := by
  have e1 : x1 = D := le_antisymm h1u h1
  subst hh
  set E := XQ - (m - 2) * D with hE
  set y0 := x0 - D with hy0def
  have hE0 : 0 ≤ E := by simp only [hE]; linarith
  have hy0 : 0 ≤ y0 := by simp only [hy0def]; linarith
  have key1 : (XK - ρ * D) + ρ * E ≤ ρ * D := by
    have : ρ * (x0 + xa + xb + XK) = ρ * (D * (m + 2 * (ρ + 2)) - x1 - XQ) := by
      rw [← htot]; ring
    nlinarith
  have key2 : y0 + E ≤ (XK - ρ * D) - ρ * D := by simp only [hy0def, hE]; nlinarith
  have key3 : y0 + (1 + ρ) * E ≤ 0 := by nlinarith
  have hE' : E = 0 := by nlinarith
  have hy' : y0 = 0 := by nlinarith
  refine ⟨?_, e1, ?_⟩
  · simp only [hy0def] at hy'; linarith
  · simp only [hE] at hE'; linarith

end ExactGames.Skel
