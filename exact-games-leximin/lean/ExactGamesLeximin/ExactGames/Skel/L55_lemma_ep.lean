import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L53_bottom_of_lorenz
import ExactGamesLeximin.ExactGames.Skel.L54_lex_of_prefix

/-!
# Lemma L55: `lemma_ep`

Group: lm. Uses: `bottom_of_lorenz` (L53_bottom_of_lorenz), `lex_of_prefix` (L54_lex_of_prefix).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Lemma 2.3**, first assertion (l. 235–251), from Theorem 2.2 as the hypothesis `hLM`: a core allocation with the exact partition property is `Lmin(v)`.

**Proof hint.** `⟨hx, fun y hy hne => _⟩`; `hLM n v x hv0 hx hep y hy hne : LorenzDominates x y`; `bottom_of_lorenz`; `lex_of_prefix (theta x) (theta y)` (lengths by `theta_length`). -/
theorem lemma_ep {n : ℕ} (hLM : LlerenaMauriLorenz) {v : Finset (Fin n) → ℝ} (hv0 : v ∅ = 0)
    {x : Fin n → ℝ} (hx : x ∈ Core v) (hep : ExactPartition v x) : IsLmin v x := by
  refine ⟨hx, fun y hy hne => ?_⟩
  obtain ⟨hb1, hb2⟩ := bottom_of_lorenz (hLM n v x hv0 hx hep y hy hne)
  exact lex_of_prefix (theta x) (theta y) (by rw [theta_length, theta_length]) hb1 hb2

end ExactGames.Skel
