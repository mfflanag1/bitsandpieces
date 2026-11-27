import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L05: `cf_facts`

Group: common. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Sums and cardinalities over `cf n K` (the players with index in `K`) when every index in `K` is a player.

**Proof hint.** `Finset.sum_nbij'` / `Finset.card_nbij'` with `i ↦ i.val` and `k ↦ if h : k < n then ⟨k, h⟩ else ⟨0, _⟩` (nonemptiness of `Fin n` follows from any `k ∈ K`); or show `(cf n K).map Fin.valEmbedding = K` (`Finset.ext`, `simp [cf]`) and use `Finset.sum_map`, `Finset.card_map`. -/
theorem cf_facts {n : ℕ} (K : Finset ℕ) (hK : ∀ k ∈ K, k < n) :
    (∀ g : ℕ → ℝ, ∑ i ∈ cf n K, g i.val = ∑ k ∈ K, g k) ∧ (cf n K).card = K.card := by
  have hmap : (cf n K).map Fin.valEmbedding = K := by
    ext k
    simp only [cf, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hk
      exact ⟨⟨k, hK k hk⟩, hk, rfl⟩
  refine ⟨fun g => ?_, ?_⟩
  · conv_rhs => rw [← hmap]
    rw [Finset.sum_map]
    rfl
  · have h := congrArg Finset.card hmap
    rw [Finset.card_map] at h
    exact h

end ExactGames.Skel
