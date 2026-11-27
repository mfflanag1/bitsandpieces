import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L36_split_basic

/-!
# Lemma L38: `split_pq1`

Group: sec7. Uses: `split_basic` (L36_split_basic).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Proposition 7.1** (l. 1032–1039) at a tight split: `p ≥ 1` and `q ≥ 1`.

**Proof hint.** If `P = ∅` then `insert f P = {f}` is tight (`hs.tight1`), contradicting `split_basic` (or `prop_pq1`); same for `Q`. `Finset.card_pos`, `Finset.nonempty_iff_ne_empty`. -/
theorem split_pq1 {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) : 1 ≤ P.card ∧ 1 ≤ Q.card := by
  obtain ⟨-, -, -, -, -, -, hnf, hng, -⟩ := split_basic hs
  have hP : P ≠ ∅ := by
    intro hP
    have h1 : insert f P = {f} := by simp [hP]
    have ht := hs.tight1
    rw [h1] at ht
    exact hnf ht
  have hQ : Q ≠ ∅ := by
    intro hQ
    have h1 : insert g Q = {g} := by simp [hQ]
    have ht := hs.tight2
    rw [h1] at ht
    exact hng ht
  exact ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP),
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hQ)⟩

end ExactGames.Skel
