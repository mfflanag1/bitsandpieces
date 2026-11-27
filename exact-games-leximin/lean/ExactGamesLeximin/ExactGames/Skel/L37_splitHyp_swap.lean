import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L37: `splitHyp_swap`

Group: sec7. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- The symmetry `(P, f) ↔ (Q, g)` used in Propositions 7.1, 7.4 and Theorem 2.5 ('the case `p = 0` is symmetric', 'by symmetry').

**Proof hint.** Field by field: `fg := hs.fg.symm`; `{g, f} = {f, g}` (`Finset.pair_comm`) for `cut` and `slack`; `disj := hs.disj.symm`; `union`: `Finset.union_comm`; swap `tight1`/`tight2`. -/
theorem splitHyp_swap {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) : SplitHyp v φ L Q P g f := by
  exact ⟨hs.exact, hs.zero, hs.lmin, hs.fg.symm, by rw [Finset.pair_comm]; exact hs.cut,
    by rw [Finset.pair_comm]; exact hs.slack, hs.disj.symm, by rw [Finset.union_comm]; exact hs.union,
    hs.tight2, hs.tight1⟩

end ExactGames.Skel
