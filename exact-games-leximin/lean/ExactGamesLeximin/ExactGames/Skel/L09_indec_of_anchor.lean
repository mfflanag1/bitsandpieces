import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L09: `indec_of_anchor`

Group: common. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Indecomposability (l. 852–856): it suffices that every part of a decomposition containing an anchor player contains everybody.

**Proof hint.** From `⟨N1, h1, h2, hadd⟩`: if `a ∈ N1`, `h N1 hadd` gives `N1 = univ`, contradicting `N1ᶜ.Nonempty`. Else `a ∈ N1ᶜ`; `hadd` for `N1ᶜ` follows from `hadd S` by `compl_compl` and `add_comm`; then `N1ᶜ = univ` contradicts `N1.Nonempty`. -/
theorem indec_of_anchor {n : ℕ} {v : Finset (Fin n) → ℝ} (a : Fin n)
    (h : ∀ A : Finset (Fin n), (∀ S, v S = v (S ∩ A) + v (S ∩ Aᶜ)) → a ∈ A → ∀ j, j ∈ A) :
    ¬ Decomposable v := by
  rintro ⟨N1, ⟨b, hb⟩, ⟨c, hc⟩, hadd⟩
  by_cases ha : a ∈ N1
  · exact (Finset.mem_compl.mp hc) (h N1 hadd ha c)
  · have hadd' : ∀ S, v S = v (S ∩ N1ᶜ) + v (S ∩ N1ᶜᶜ) := by
      intro S
      rw [compl_compl, add_comm]
      exact hadd S
    exact (Finset.mem_compl.mp (h N1ᶜ hadd' (Finset.mem_compl.mpr ha) b)) hb

end ExactGames.Skel
