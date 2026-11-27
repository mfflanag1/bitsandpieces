import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L55_lemma_ep

/-!
# Lemma L56: `ep_game_iff`

Group: lm. Uses: `lemma_ep` (L55_lemma_ep).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Lemma 2.3**, second assertion (l. 238–239): `v` is an exact partition game iff every cut of `Lmin(v)` is tight.

**Proof hint.** `→`: from `⟨x, hx, hep⟩`, `lemma_ep` gives `IsLmin v x`, and `IsLmin.unique` gives `x = ψ`. `←`: `⟨ψ, hψ.1, h⟩`. -/
theorem ep_game_iff {n : ℕ} (hLM : LlerenaMauriLorenz) {v : Finset (Fin n) → ℝ} (hv0 : v ∅ = 0)
    {ψ : Fin n → ℝ} (hψ : IsLmin v ψ) : IsEPGame v ↔ ExactPartition v ψ := by
  constructor
  · rintro ⟨x, hx, hep⟩
    have hxmin := lemma_ep hLM hv0 hx hep
    have heq : x = ψ := hxmin.unique hψ
    rw [← heq]
    exact hep
  · intro h
    exact ⟨ψ, hψ.1, h⟩

end ExactGames.Skel
