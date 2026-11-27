import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L06: `cf_set_facts`

Group: common. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Set algebra of `cf`.

**Proof hint.** Every part: `ext i; simp [cf]` (plus `Fin.ext_iff`, `omega` where needed: `i.val < n` is `i.isLt`). Disjointness: `Finset.disjoint_left` and `Finset.disjoint_left.mp`. -/
theorem cf_set_facts {n : ℕ} (K K' : Finset ℕ) :
    cf n (range n) = univ ∧ (cf n K)ᶜ = cf n (range n \ K) ∧ cf n (K ∪ K') = cf n K ∪ cf n K' ∧
    (Disjoint K K' → Disjoint (cf n K) (cf n K')) ∧ (∀ i : Fin n, i ∈ cf n K ↔ i.val ∈ K) ∧
    (∀ i : Fin n, cf n (insert i.val K) = insert i (cf n K)) ∧ (∀ i : Fin n, cf n {i.val} = {i}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    simp [cf, i.isLt]
  · ext i
    simp [cf, i.isLt]
  · ext i
    simp [cf]
  · intro hd
    rw [Finset.disjoint_left] at hd ⊢
    intro i hi hi'
    simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact hd hi hi'
  · intro i
    simp [cf]
  · intro i
    ext j
    simp [cf, Fin.ext_iff]
  · intro i
    ext j
    simp [cf, Fin.ext_iff]

end ExactGames.Skel
